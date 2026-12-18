import CppStd.Threads.Part01.Timing

/-!
# [thread.req.lockable] Requirements for Lockable types

A lockable object is modeled by an abstract state type `S` together with a
family `held : S → Agent → LockKind → Bool` saying which execution agent
holds which kind of lock on the object. The requirements of
[thread.req.lockable] are classes over such states: each operation is a
function from the calling agent and the pre-state to an `OutcomeS`, and
the Effects, Preconditions and Returns elements are fields relating pre-
and post-state.
-/

namespace CppStd.Threads.Part01

/-! ## [thread.req.lockable.general]/4: kinds of lock -/

/-- Kinds of lock of [thread.req.lockable.general]/4. -/
inductive LockKind where
  /-- Acquired by `lock`, `try_lock`, `try_lock_for` or `try_lock_until`. -/
  | nonShared
  /-- Acquired by `lock_shared`, `try_lock_shared`, `try_lock_shared_for` or
  `try_lock_shared_until`. -/
  | shared
  deriving Repr, DecidableEq, Inhabited

/-- The lock-acquiring expressions of a lockable object `m` ([thread.req.lockable]). -/
inductive LockOp where
  | lock
  | tryLock
  | tryLockFor
  | tryLockUntil
  | lockShared
  | tryLockShared
  | tryLockSharedFor
  | tryLockSharedUntil
  deriving Repr, DecidableEq, Inhabited

/-- [thread.req.lockable.general]/4: a lock on `m` is a *non-shared lock* if
acquired by `lock`, `try_lock`, `try_lock_for` or `try_lock_until` on `m`,
and a *shared lock* if acquired by `lock_shared`, `try_lock_shared`,
`try_lock_shared_for` or `try_lock_shared_until` on `m`. Only the method of
acquisition is considered. -/
def LockOp.lockKind : LockOp → LockKind
  | .lock | .tryLock | .tryLockFor | .tryLockUntil => .nonShared
  | .lockShared | .tryLockShared | .tryLockSharedFor | .tryLockSharedUntil => .shared

theorem LockOp.lockKind_lockKind (op : LockOp) :
    op.lockKind = .nonShared ↔ op = .lock ∨ op = .tryLock ∨ op = .tryLockFor ∨ op = .tryLockUntil := by
  cases op <;> decide

/-! ## Effects of lock operations -/

/-- Acquisition of a lock of kind `k` by agent `a`: afterwards `a` holds a
lock of that kind and every other holding is unchanged. -/
def Acquires (held : S → Agent → LockKind → Bool) (s s' : S) (a : Agent) (k : LockKind) : Prop :=
  held s' a k = true ∧ ∀ a' k', (a', k') ≠ (a, k) → held s' a' k' = held s a' k'

/-- Release of a lock of kind `k` held by agent `a`: afterwards `a` holds
no lock of that kind and every other holding is unchanged. -/
def Releases (held : S → Agent → LockKind → Bool) (s s' : S) (a : Agent) (k : LockKind) : Prop :=
  held s' a k = false ∧ ∀ a' k', (a', k') ≠ (a, k) → held s' a' k' = held s a' k'

/-- No lock of kind `k` is held by `a` in state `s`. -/
def NotAcquired (held : S → Agent → LockKind → Bool) (s : S) (a : Agent) (k : LockKind) : Prop :=
  held s a k = false

/-- A blocking acquisition (`lock`, `lock_shared`): "Blocks until a lock can
be acquired for the current execution agent. If an exception is thrown then
a lock shall not have been acquired for the current execution agent." -/
structure BlockLock (S : Type) (held : S → Agent → LockKind → Bool) (k : LockKind) where
  /-- The operation `m.lock()` / `m.lock_shared()`. -/
  block : Agent → S → OutcomeS S Unit
  /-- On normal return the calling agent has acquired a lock of kind `k`
  (nothing else changes). -/
  acquires : ∀ a s s', block a s = .ok s' () → Acquires held s s' a k
  /-- If an exception is thrown, no lock was acquired. -/
  throws_noLock : ∀ a s s' e, block a s = .throws s' e → NotAcquired held s' a k

/-- A non-blocking attempt (`try_lock`, `try_lock_shared`): "Attempts to
acquire a lock for the current execution agent without blocking. If an
exception is thrown then a lock shall not have been acquired ... Returns
`true` if the lock was acquired, otherwise `false`." Return type `bool`
([thread.req.lockable.req]/2). -/
structure TryLock (S : Type) (held : S → Agent → LockKind → Bool) (k : LockKind) where
  /-- The operation `m.try_lock()` / `m.try_lock_shared()`, returning `bool`. -/
  tryLock : Agent → S → OutcomeS S Bool
  /-- `true` means the lock was acquired. -/
  acquires : ∀ a s s', tryLock a s = .ok s' true → Acquires held s s' a k
  /-- `false` means it was not. -/
  fails : ∀ a s s', tryLock a s = .ok s' false → NotAcquired held s' a k
  /-- If an exception is thrown, no lock was acquired. -/
  throws_noLock : ∀ a s s' e, tryLock a s = .throws s' e → NotAcquired held s' a k

/-- The operation `m.try_lock_for(rel_time)`: "Attempts to acquire a lock for
the current execution agent within the relative timeout specified by
`rel_time`. The function will not return within the timeout specified by
`rel_time` unless it has obtained a lock on `m` for the current execution
agent. If an exception is thrown then a lock has not been acquired for the
current execution agent." The result carries the time `t'` of the return. -/
structure TryLockFor (S : Type) (held : S → Agent → LockKind → Bool) (k : LockKind) where
  /-- Arguments: agent, time of the call, `rel_time`, pre-state; the
  result is the return value and the return time. -/
  tryLockFor : Agent → Int → Int → S → OutcomeS S (Bool × Int)
  /-- `true` means the lock was acquired. -/
  acquires : ∀ a t rel s s' t', tryLockFor a t rel s = .ok s' (true, t') → Acquires held s s' a k
  /-- `false` is not returned before the timeout has elapsed, and then no
  lock has been acquired. -/
  fails : ∀ a t rel s s' t', tryLockFor a t rel s = .ok s' (false, t') →
    NotAcquired held s' a k ∧ t + rel ≤ t'
  /-- If an exception is thrown, no lock was acquired. -/
  throws_noLock : ∀ a t rel s s' e, tryLockFor a t rel s = .throws s' e → NotAcquired held s' a k

/-- The operation `m.try_lock_until(abs_time)`: "Attempts to acquire a lock
for the current execution agent before the absolute timeout specified by
`abs_time`. The function will not return before the timeout specified by
`abs_time` unless it has obtained a lock on `m` for the current execution
agent." The time is that of the clock of `abs_time`, with the delays and
clock adjustment of [thread.req.timing]/4. -/
structure TryLockUntil (S : Type) (held : S → Agent → LockKind → Bool) (k : LockKind) where
  /-- Arguments: agent, clock adjustment during the wait, the time point
  `abs_time` (`Ct`), pre-state; result: return value and clock time of
  return. -/
  tryLockUntil : Agent → ClockAdjustment → Int → S → OutcomeS S (Bool × Int)
  delays : TimingDelays
  /-- `true` means the lock was acquired. -/
  acquires : ∀ a adj ct s s' t', tryLockUntil a adj ct s = .ok s' (true, t') → Acquires held s s' a k
  /-- `false` is not returned before the wake-up time of [thread.req.timing]/4,
  and then no lock has been acquired. -/
  fails : ∀ a adj ct s s' t', tryLockUntil a adj ct s = .ok s' (false, t') →
    NotAcquired held s' a k ∧ untilWakeTime ct delays.di delays.dm adj ≤ t'
  /-- If an exception is thrown, no lock was acquired. -/
  throws_noLock : ∀ a adj ct s s' e, tryLockUntil a adj ct s = .throws s' e → NotAcquired held s' a k

/-! ## [thread.req.lockable.general]/1-3 -/

/-- [thread.req.lockable.general]/2: a lockable object is *agent oblivious* if
it does not determine or store the agent's identity: whether a lock is held
depends only on the state, not on the agent. -/
def AgentOblivious (held : S → Agent → LockKind → Bool) : Prop :=
  ∃ f : S → LockKind → Bool, ∀ s a k, held s a k = f s k

/-- [thread.req.lockable.general]/3: the standard library templates that
operate on user-supplied lockable objects. -/
def lockableUsers : List String :=
  ["unique_lock", "shared_lock", "scoped_lock", "lock_guard", "lock", "try_lock", "condition_variable_any"]

/-- [thread.req.lockable.general]/3: the five sets of requirements imposed by
the library types, in the order they are listed. -/
inductive LockableRequirement where
  /-- [thread.req.lockable.basic] -/
  | basicLockable
  /-- [thread.req.lockable.req] -/
  | lockable
  /-- [thread.req.lockable.timed] -/
  | timedLockable
  /-- [thread.req.lockable.shared] -/
  | sharedLockable
  /-- [thread.req.lockable.shared.timed] -/
  | sharedTimedLockable
  deriving Repr, DecidableEq, Inhabited

def lockableRequirements : List LockableRequirement :=
  [.basicLockable, .lockable, .timedLockable, .sharedLockable, .sharedTimedLockable]

/-! ## [thread.req.lockable.basic] BasicLockable -/

/-- [thread.req.lockable.basic]/1-5: a type `L` meets the *BasicLockable*
requirements if it has an abstract state `S` with these operations and
semantics (`m` denotes a value of type `L`). -/
class BasicLockable (S : Type) where
  /-- Which agent holds which kind of lock on `m`. -/
  held : S → Agent → LockKind → Bool
  /-- `m.lock()`, [thread.req.lockable.basic]/2: blocks until a lock can be acquired for the current
  execution agent; if an exception is thrown then a lock shall not have been
  acquired. -/
  lockOp : BlockLock S held .nonShared
  /-- `m.unlock()`, [thread.req.lockable.basic]/3 to /5. -/
  unlock : Agent → S → OutcomeS S Unit
  /-- [thread.req.lockable.basic]/3 Precondition: the current execution agent
  holds a non-shared lock on `m`; /4 Effects: releases it; /5 Throws: nothing. -/
  unlock_spec : ∀ a s, held s a .nonShared = true →
    ∃ s', unlock a s = .ok s' () ∧ Releases held s s' a .nonShared

/-! ## [thread.req.lockable.req] Lockable -/

/-- [thread.req.lockable.req]/1-4: a type `L` meets the *Lockable* requirements
if it meets the BasicLockable requirements and `m.try_lock()`, [thread.req.lockable.req]/2 to /4 is
well-formed with the specified semantics. -/
class Lockable (S : Type) extends BasicLockable S where
  /-- `m.try_lock()`: attempts to acquire a lock without blocking; returns
  `true` if the lock was acquired, otherwise `false`. -/
  tryLockOp : TryLock S held .nonShared

/-! ## [thread.req.lockable.timed] TimedLockable -/

/-- [thread.req.lockable.timed]/1-7: a type `L` meets the *TimedLockable*
requirements if it meets the Lockable requirements and `m.try_lock_for(rel_time)`,
[thread.req.lockable.timed]/2 to /4 and `m.try_lock_until(abs_time)`, /5 to /7 are well-formed with the
specified semantics. -/
class TimedLockable (S : Type) extends Lockable S where
  tryLockForOp : TryLockFor S held .nonShared
  tryLockUntilOp : TryLockUntil S held .nonShared

/-! ## [thread.req.lockable.shared] SharedLockable -/

/-- [thread.req.lockable.shared]/1-7: a type `L` meets the *SharedLockable*
requirements if `m.lock_shared()`, `m.try_lock_shared()` (of type `bool`) and
`m.unlock_shared()` are well-formed with the specified semantics. -/
class SharedLockable (S : Type) where
  /-- Which agent holds which kind of lock on `m`. -/
  held : S → Agent → LockKind → Bool
  /-- `m.lock_shared()`. -/
  lockSharedOp : BlockLock S held .shared
  /-- `m.try_lock_shared()`; the expression has type `bool`. -/
  tryLockSharedOp : TryLock S held .shared
  /-- `m.unlock_shared()`. -/
  unlockShared : Agent → S → OutcomeS S Unit
  /-- /6 Precondition: the current execution agent holds a shared lock on
  `m`; /7 Effects: releases it; Throws: nothing. -/
  unlockShared_spec : ∀ a s, held s a .shared = true →
    ∃ s', unlockShared a s = .ok s' () ∧ Releases held s s' a .shared

/-! ## [thread.req.lockable.shared.timed] SharedTimedLockable -/

/-- [thread.req.lockable.shared.timed]/1-5: a type `L` meets the
*SharedTimedLockable* requirements if it meets the SharedLockable requirements
and `m.try_lock_shared_for(rel_time)` and `m.try_lock_shared_until(abs_time)`
are well-formed, have type `bool`, and have the specified semantics. -/
class SharedTimedLockable (S : Type) extends SharedLockable S where
  tryLockSharedForOp : TryLockFor S held .shared
  tryLockSharedUntilOp : TryLockUntil S held .shared

/-! ## Consequences -/

/-- A type meeting the TimedLockable requirements also meets the Lockable and
BasicLockable requirements ([thread.req.lockable.timed]/1). -/
instance (S : Type) [TimedLockable S] : Lockable S := @TimedLockable.toLockable S inferInstance
instance (S : Type) [Lockable S] : BasicLockable S := @Lockable.toBasicLockable S inferInstance

/-- A type meeting the SharedTimedLockable requirements also meets the
SharedLockable requirements ([thread.req.lockable.shared.timed]/1). -/
instance (S : Type) [SharedTimedLockable S] : SharedLockable S := @SharedTimedLockable.toSharedLockable S inferInstance

/-- A lock acquired through a timed attempt with result `true` is held. -/
theorem TimedLockable.try_lock_for_acquired (S : Type) [TimedLockable S] (a : Agent) (t rel : Int) (s s' : S)
    (t' : Int) (h : TimedLockable.tryLockForOp.tryLockFor a t rel s = .ok s' (true, t')) :
    (BasicLockable.held (S := S) s' a .nonShared) = true :=
  (TimedLockable.tryLockForOp.acquires a t rel s s' t' h).1

/-- A timed attempt that threw leaves the agent without a lock. -/
theorem TimedLockable.try_lock_until_notAcquired (S : Type) [TimedLockable S] (a : Agent) (adj : ClockAdjustment)
    (ct : Int) (s s' : S) (e : Exception)
    (h : TimedLockable.tryLockUntilOp.tryLockUntil a adj ct s = .throws s' e) :
    (BasicLockable.held (S := S) s' a .nonShared) = false :=
  TimedLockable.tryLockUntilOp.throws_noLock a adj ct s s' e h

end CppStd.Threads.Part01
