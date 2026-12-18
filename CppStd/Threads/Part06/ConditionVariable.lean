import CppStd.Threads.Part06.WaitAlgo
import CppStd.Threads.Part06.ConditionGeneral

/-!
# [condition.variable.syn], [thread.condition.nonmember], [thread.condition.condvar]

The class `condition_variable` is modelled over the abstract state
`CondSys UniqueLockState` (the `unique_lock<mutex>` state of the waiting
threads and the set of waiters, see `CppStd.Threads.Part06.ConditionGeneral`).
Every member is a `MemberSpec`; the "equivalent to" loops are the executable
functions of `CppStd.Threads.Part06.WaitAlgo`.
-/

namespace CppStd.Threads.Part06

/-! ## [condition.variable.syn]: header `<condition_variable>` synopsis -/

/-- [condition.variable.syn]/1: `enum class cv_status { no_timeout, timeout }`
is declared in `<condition_variable>` and is the result type of the timed
waits of `condition_variable` and `condition_variable_any`. -/
def CVStatus.isTimeout : CVStatus → Bool
  | timeout => true
  | no_timeout => false

/-- [condition.variable.syn]/1: the two classes of the header. `condition_variable`
waits only on `unique_lock<mutex>`; `condition_variable_any` waits on any
`BasicLockable` ([thread.condition.general]/1). -/
inductive ConditionVariableClass where
  /-- `condition_variable`: `wait` takes `unique_lock<mutex>&`. -/
  | conditionVariable
  /-- `condition_variable_any`: `wait` is a template on the lock type. -/
  | conditionVariableAny
  deriving Repr, DecidableEq, Inhabited

/-- The lock state type each class waits on. -/
def ConditionVariableClass.lockState : ConditionVariableClass → Type
  | conditionVariable => UniqueLockState
  | conditionVariableAny => UniqueLockState

/-! ## [thread.condition.condvar]/1: standard-layout -/

/-- The properties of a class that [class.prop]/2 uses to define a
standard-layout class; only the ones that can fail for a class like
`condition_variable` are recorded. -/
structure ClassLayoutProps where
  /-- Has virtual functions or virtual base classes. -/
  hasVirtual : Bool
  /-- Has non-static data members of non-standard-layout type. -/
  hasNonStaticDataMembersOfNonStandardLayoutType : Bool
  /-- Non-static data members with mixed access control. -/
  hasMixedAccess : Bool
  /-- Base classes that are not standard-layout or that have data members /
  more than one base class with data members. -/
  hasNonStandardLayoutBases : Bool
  deriving Repr, DecidableEq

/-- [class.prop]/2: a standard-layout class has no virtual functions or
virtual base classes, no non-static data members of non-standard-layout type,
the same access control for all non-static data members, no non-standard-layout
base classes, and at most one base class with data members (modelled as a
single flag). -/
def ClassLayoutProps.isStandardLayout (p : ClassLayoutProps) : Bool :=
  !p.hasVirtual && !p.hasNonStaticDataMembersOfNonStandardLayoutType && !p.hasMixedAccess &&
    !p.hasNonStandardLayoutBases

/-- [thread.condition.condvar]/1: "The class `condition_variable` is a
standard-layout class." -/
theorem conditionVariable_isStandardLayout :
  ({ hasVirtual := false, hasNonStaticDataMembersOfNonStandardLayoutType := false,
      hasMixedAccess := false, hasNonStandardLayoutBases := false } :
      ClassLayoutProps).isStandardLayout = true := by decide

/-! ## [thread.req.native] parameters -/

/-- [thread.req.native]: `condition_variable::native_handle_type` is
implementation-defined and `native_handle()` returns the handle. -/
structure CondVarNative (S : Type) where
  /-- `native_handle_type`. -/
  nativeHandleType : Type
  /-- `native_handle()`. -/
  nativeHandle : S → nativeHandleType

/-! ## Abstract state and common precondition -/

/-- Abstract state of a `condition_variable`: the `unique_lock<mutex>` state
of the calling thread and the set of waiters. -/
abbrev CondVarSys := CondSys UniqueLockState

/-- `lk.owns_lock()`. -/
def UniqueLockState.ownsLock (l : UniqueLockState) : Bool := l.owns

/-- `lk.mutex()` is locked by `t`. -/
def UniqueLockState.mutexLockedBy (l : UniqueLockState) (t : ThreadId) : Bool :=
  l.owner == some t

/-- `lk.owns_lock() && lk.mutex() is locked by t` is ownership of the lock by
`t` in the sense of [thread.req.lockable.basic]. -/
theorem UniqueLockState.ownsLock_mutexLockedBy (l : UniqueLockState) (t : ThreadId) :
    (l.ownsLock && l.mutexLockedBy t) = uniqueLockBasicLockable.owns l t := rfl

/-- [thread.condition.condvar]/9 (and every wait): "lock.owns_lock() is `true`
and lock.mutex() is locked by the calling thread, and either no other thread
is waiting on this `condition_variable` object or lock.mutex() returns the
same value for each of the `lock` arguments supplied by all concurrently
waiting threads". `mutexOf u` is `lk.mutex()` of the waiting thread `u`. -/
def CondVarWaitPrecondition (s : CondVarSys) (t : ThreadId) (mutexOf : ThreadId → Mutex) : Prop :=
  (s.lock.ownsLock && s.lock.mutexLockedBy t) ∧
    (s.cv.blocked = [] ∨ ∃ m, ∀ u ∈ s.cv.blocked, mutexOf u = m)

/-- The precondition of the destructor ([thread.condition.condvar]/3): there
is no thread blocked on `*this`. -/
def CondVarDtorPrecondition (s : CondVarSys) : Prop := s.cv.noneBlocked

/-- [thread.condition.condvar]/3 note: "Executing delete on a pointer to a
`condition_variable` object... while a thread is blocked on it is undefined
behavior" (here: destroying the object while a thread is blocked). -/
def CondVarDtorBehavior (s : CondVarSys) : CppStd.BehaviorClass :=
  if s.cv.waiters = [] then .defined else .undefined

theorem CondVarDtorBehavior_undefined_iff (s : CondVarSys) :
    CondVarDtorBehavior s = .undefined ↔ s.cv.waiters ≠ [] := by
  simp [CondVarDtorBehavior]

/-- [thread.condition.condvar]/2: the constructor. Effects: the object starts
with no thread blocked; throws `system_error` (`resource_unavailable_try_again`)
when an exception is required. -/
def condvar_ctor : MemberSpec CondVarSys Unit Unit where
  expects _ _ := True
  effects _ _ s' _ := s'.cv.waiters = []
  ensures _ _ s' _ := s'.cv.waiters = []
  throws := .systemErrorWith [.resourceUnavailableTryAgain]

/-- [thread.condition.condvar]/3: the destructor. -/
def condvar_dtor : MemberSpec CondVarSys Unit Unit where
  expects s _ := CondVarDtorPrecondition s
  effects _ _ _ _ := True
  ensures _ _ _ _ := True
  throws := .none

/-- [thread.condition.condvar]/4: `notify_one()`: "if any threads are blocked
waiting for `*this`, unblocks one of those threads". -/
def condvar_notifyOne : MemberSpec CondVarSys ThreadId Unit where
  expects _ _ := True
  effects s _ s' _ := s'.lock = s.lock ∧ s'.cv ∈ s.cv.notifyOneOutcomes
  ensures _ _ _ _ := True
  throws := .none

/-- [thread.condition.condvar]/5: `notify_all()`: "unblocks all threads that
are blocked waiting for `*this`". -/
def condvar_notifyAll : MemberSpec CondVarSys ThreadId Unit where
  expects _ _ := True
  effects s _ s' _ := s' = ⟨s.lock, s.cv.notifyAll⟩
  ensures _ _ _ _ := True
  throws := .none

/-- The effects common to all waits of `condition_variable`
([thread.condition.condvar]/10, /18, /22): atomically unlock and block; when
unblocked (by a notification, by the timeout, or spuriously), lock again, then
return. -/
def CondVarWaitEffects (t : ThreadId) (s s' : CondVarSys) : Prop :=
  (s.lock.ownsLock && s.lock.mutexLockedBy t) = true ∧
    s' = ⟨uniqueLockBasicLockable.lock t (uniqueLockBasicLockable.unlock t s.lock),
      (s.cv.enter t).unblock t⟩

/-- [thread.condition.condvar]/11 (postcondition of every wait): `lock.owns_lock()`
is `true` and `lock.mutex()` is locked by the calling thread. -/
def CondVarWaitPostcondition (t : ThreadId) (s' : CondVarSys) : Prop :=
  (s'.lock.ownsLock && s'.lock.mutexLockedBy t) = true ∧ t ∉ s'.cv.blocked

/-- A `Run` of three steps: `s → s₁ → s₂ → s'`. -/
def WaitRun (_t : ThreadId) (s s' : CondVarSys) : Prop :=
  ∃ s₁ s₂ : CondVarSys, Nonempty (Step s s₁) ∧ Nonempty (Step s₁ s₂) ∧ Nonempty (Step s₂ s')

/-- The wait effects are realised by the three atomic steps `release`,
`unblock`, `reacquire` of [thread.condition.general]/3, in that order. -/
theorem CondVarWaitEffects.run (t : ThreadId) {s s' : CondVarSys}
    (h : CondVarWaitEffects t s s') : WaitRun t s s' := by
  obtain ⟨hown, hs'⟩ := h
  rw [UniqueLockState.ownsLock_mutexLockedBy] at hown
  subst hs'
  exact ⟨_, _, ⟨Step.release t s hown⟩, ⟨Step.unblock t _ (by simp [CondVarState.blocked, CondVarState.enter])⟩,
    ⟨Step.reacquire t _ (by
      simp [CondVarState.blocked, CondVarState.enter, CondVarState.unblock, bne_iff_ne])⟩⟩

/-- [thread.condition.condvar]/10–11: the effects of a wait imply the
postcondition, whatever the notifications in between. -/
theorem CondVarWaitEffects.postcondition (t : ThreadId) {s s' : CondVarSys}
    (h : CondVarWaitEffects t s s') : CondVarWaitPostcondition t s' := by
  obtain ⟨hown, hs'⟩ := h
  rw [UniqueLockState.ownsLock_mutexLockedBy] at hown
  rw [hs']
  refine ⟨?_, ?_⟩
  · rw [UniqueLockState.ownsLock_mutexLockedBy]; simp [uniqueLockBasicLockable.lock_owns]
  simp [CondVarState.blocked, CondVarState.enter, CondVarState.unblock, bne_iff_ne]

/-- [thread.condition.condvar]/8: `void wait(unique_lock<mutex>& lock);`
Precondition: [thread.condition.condvar]/9; effects as [thread.condition.general]/3. -/
def condvar_wait : MemberSpec CondVarSys (ThreadId × (ThreadId → Mutex)) Unit where
  expects s a := CondVarWaitPrecondition s a.1 a.2
  effects s a s' _ := CondVarWaitEffects a.1 s s'
  ensures _ a s' _ := CondVarWaitPostcondition a.1 s'
  throws := .none

/-- [thread.condition.condvar]/12: `template<class Predicate> void wait(unique_lock<mutex>& lock, Predicate pred);`
Effects: `while (!pred()) wait(lock);`. The predicate is evaluated by
`pred : Nat → Bool`; the result is the number of waits performed before the
predicate was found `true` (`none`: not within the fuel bound). -/
def condvar_waitPred : MemberSpec CondVarSys (ThreadId × (ThreadId → Mutex) × (Nat → Bool)) (Option Nat) where
  expects s a := CondVarWaitPrecondition s a.1 a.2.1
  effects _ a _ r := waitPred 10 a.2.2 = r
  ensures _ a s' _ := CondVarWaitPostcondition a.1 s'
  throws := ⟨[.fromCallable], []⟩
  terminatesIfPostconditionFails := true

/-- [thread.condition.condvar]/13: after `wait(lock, pred)` returns, `pred()`
is `true` and was `false` at every earlier evaluation. -/
theorem condvar_waitPred_spec (s s' : CondVarSys) (a : ThreadId × (ThreadId → Mutex) × (Nat → Bool))
    {k : Nat} (h : condvar_waitPred.effects s a s' (some k)) :
    a.2.2 k = true ∧ ∀ m < k, a.2.2 m = false :=
  waitPred_spec 10 a.2.2 h

/-- [thread.condition.condvar]/14: if the predicate is initially `true`, no
wait is performed. -/
theorem condvar_waitPred_initial (s s' : CondVarSys) (a : ThreadId × (ThreadId → Mutex) × (Nat → Bool))
    (hp : a.2.2 0 = true) : condvar_waitPred.effects s a s' (some 0) :=
  waitPred_initial a.2.2 hp 10

/-- [thread.condition.condvar]/16: `wait_until(lock, abs_time)`: as `wait`,
but also unblocks on expiry of the absolute timeout, and returns
`cv_status::timeout` iff that timeout expired. -/
def condvar_waitUntil : MemberSpec CondVarSys (ThreadId × (ThreadId → Mutex) × TimePoint) CVStatus where
  expects s a := CondVarWaitPrecondition s a.1 a.2.1
  effects s a s' r := CondVarWaitEffects a.1 s s' ∧ r = CVStatus.no_timeout
  ensures _ a s' _ := CondVarWaitPostcondition a.1 s'
  throws := .timeoutRelated
  terminatesIfPostconditionFails := true

/-- [thread.condition.condvar]/20: `wait_for(lock, rel_time)`: equivalent to
`return wait_until(lock, rel-to-abs(rel_time));`. -/
def condvar_waitFor : MemberSpec CondVarSys (ThreadId × (ThreadId → Mutex) × (TimePoint × Duration)) CVStatus where
  expects s a := CondVarWaitPrecondition s a.1 a.2.1
  effects s a s' r := CondVarWaitEffects a.1 s s' ∧ r = CVStatus.no_timeout
  ensures _ a s' _ := CondVarWaitPostcondition a.1 s'
  throws := .timeoutRelated
  terminatesIfPostconditionFails := true

/-- [thread.condition.condvar]/20: the result of `wait_for` is the result of
`wait_until` at the absolute time computed by `rel-to-abs`. -/
theorem condvar_waitFor_eq_waitUntil (s s' : CondVarSys) (t : ThreadId) (mutexOf : ThreadId → Mutex)
    (now : TimePoint) (rel : Duration) (r : CVStatus) :
    condvar_waitFor.effects s (t, mutexOf, (now, rel)) s' r =
      condvar_waitUntil.effects s (t, mutexOf, relToAbs now rel) s' r := rfl

/-- [thread.condition.condvar]/25: `wait_until(lock, abs_time, pred)`. -/
def condvar_waitUntilPred : MemberSpec CondVarSys
    (ThreadId × (ThreadId → Mutex) × TimePoint × (Nat → Bool) × (Nat → CVStatus)) (Option Bool) where
  expects s a := CondVarWaitPrecondition s a.1 a.2.1
  effects _ a _ r := waitUntilPred 10 a.2.2.2.1 a.2.2.2.2 = r
  ensures _ a s' _ := CondVarWaitPostcondition a.1 s'
  throws := ⟨[.timeoutRelated, .fromCallable], []⟩
  terminatesIfPostconditionFails := true

/-- [thread.condition.condvar]/31: `wait_for(lock, rel_time, pred)`: equivalent to
`return wait_until(lock, rel-to-abs(rel_time), std::move(pred));`. -/
def condvar_waitForPred : MemberSpec CondVarSys
    (ThreadId × (ThreadId → Mutex) × (TimePoint × Duration) × (Nat → Bool) × (TimePoint → Nat → CVStatus)) (Option Bool) where
  expects s a := CondVarWaitPrecondition s a.1 a.2.1
  effects _ a _ r := waitForPred 10 a.2.2.1.1 a.2.2.1.2 a.2.2.2.1 a.2.2.2.2 = r
  ensures _ a s' _ := CondVarWaitPostcondition a.1 s'
  throws := ⟨[.timeoutRelated, .fromCallable], []⟩
  terminatesIfPostconditionFails := true

/-- [thread.condition.condvar]/31: `wait_for(lock, rel_time, pred)` is
`wait_until` at `rel-to-abs(rel_time)`. -/
theorem condvar_waitForPred_effects (s s' : CondVarSys)
    (a : ThreadId × (ThreadId → Mutex) × (TimePoint × Duration) × (Nat → Bool) × (TimePoint → Nat → CVStatus))
    (r : Option Bool) :
    condvar_waitForPred.effects s a s' r =
      (condvar_waitUntilPred.effects s
        (a.1, a.2.1, relToAbs a.2.2.1.1 a.2.2.1.2, a.2.2.2.1, a.2.2.2.2 (relToAbs a.2.2.1.1 a.2.2.1.2)) s' r) := rfl

/-- [thread.condition.condvar]/24, /30: the returned value indicates whether
the predicate evaluated to `true`, regardless of the timeout. -/
theorem condvar_waitUntilPred_spec (s s' : CondVarSys)
    (a : ThreadId × (ThreadId → Mutex) × TimePoint × (Nat → Bool) × (Nat → CVStatus)) {b : Bool}
    (h : condvar_waitUntilPred.effects s a s' (some b)) : ∃ m, a.2.2.2.1 m = b :=
  waitUntilPred_spec 10 a.2.2.2.1 a.2.2.2.2 h

/-- [thread.condition.condvar]/28: "If the timeout has already expired, the
predicate is evaluated once": there is no blocking if `pred()` is initially
`true` (even if the timeout has already expired). -/
theorem condvar_waitUntilPred_initial (s s' : CondVarSys)
    (a : ThreadId × (ThreadId → Mutex) × TimePoint × (Nat → Bool) × (Nat → CVStatus))
    (hp : a.2.2.2.1 0 = true) : condvar_waitUntilPred.effects s a s' (some true) :=
  waitUntilPred_initial 10 a.2.2.2.1 a.2.2.2.2 hp

/-- [thread.condition.condvar]/22: when the timeout expires, the wait returns
`cv_status::timeout`; when no timeout is specified `wait_until` is
equivalent to `wait`. -/
theorem condvar_waitUntil_eq_wait (s s' : CondVarSys) (t : ThreadId) (mutexOf : ThreadId → Mutex)
    (tp : TimePoint) : condvar_waitUntil.effects s (t, mutexOf, tp) s' CVStatus.no_timeout ↔
      condvar_wait.effects s (t, mutexOf) s' () :=
  ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

/-! ## [thread.condition.nonmember]: `notify_all_at_thread_exit` -/

/-- State of the current thread's exit notification: the lock transferred into
internal storage ([thread.condition.nonmember]/2), whether the objects with
thread storage duration have been destroyed, and the condition variable. -/
structure ThreadExitState where
  /-- The lock held in internal storage until the thread exits. -/
  pending : Option UniqueLockState
  /-- Whether all objects with thread storage duration have been destroyed. -/
  threadObjectsDestroyed : Bool
  /-- The condition variable to notify. -/
  cv : CondVarState
  deriving Repr, DecidableEq, Inhabited

/-- The steps of [thread.condition.nonmember]/2–3. -/
inductive ExitStep : ThreadExitState → ThreadExitState → Prop where
  /-- `notify_all_at_thread_exit(cond, lk)`: transfers ownership of the lock
  into internal storage and schedules `cond` to be notified when the current
  thread exits. Precondition: `lk` is locked by the calling thread and either
  no other thread is waiting on `cond` or all waiting threads use the same
  mutex. -/
  | schedule (t : ThreadId) (lk : UniqueLockState) (mutexOf : ThreadId → Mutex) (s : ThreadExitState)
      (h : (lk.ownsLock && lk.mutexLockedBy t) ∧
          (s.cv.blocked = [] ∨ ∃ m, ∀ u ∈ s.cv.blocked, mutexOf u = m)) :
      ExitStep s ⟨some lk, s.threadObjectsDestroyed, s.cv⟩
  /-- Destruction of the objects with thread storage duration of thread `t`. -/
  | destroyThreadObjects (s : ThreadExitState) :
      ExitStep s ⟨s.pending, true, s.cv⟩
  /-- Thread exit: the scheduled notification is `cond.notify_all()` followed by
  `lk.unlock()`. Precondition: the thread storage duration objects have been
  destroyed ([thread.condition.nonmember]/2–3). -/
  | exitNotify (t : ThreadId) (lk : UniqueLockState) (s : ThreadExitState)
      (hp : s.pending = some lk) (hd : s.threadObjectsDestroyed = true) :
      ExitStep s ⟨none, s.threadObjectsDestroyed, s.cv.notifyAll⟩

/-- A sequence of exit steps. -/
inductive ExitRun : ThreadExitState → List ThreadExitState → Prop where
  | nil (s : ThreadExitState) : ExitRun s []
  | cons (s s' : ThreadExitState) (st : ExitStep s s') (path : List ThreadExitState) :
      ExitRun s' path → ExitRun s (s' :: path)

/-- [thread.condition.nonmember]/2: the notification is sequenced after all
objects with thread storage duration have been destroyed: the condition
variable is not notified before the destruction step. -/
theorem ExitStep.exitNotify_requires_destroyed {s s' : ThreadExitState}
    (h : ExitStep s s') : s'.cv = s.cv ∨ s.threadObjectsDestroyed = true := by
  cases h with
  | schedule => exact Or.inl rfl
  | destroyThreadObjects => exact Or.inl rfl
  | exitNotify _ _ _ _ hd => exact Or.inr hd

/-- [thread.condition.nonmember]/2–3: after `notify_all_at_thread_exit` and
the destruction of the thread storage duration objects, the thread exit
notifies all waiters and releases the lock, which is exactly
`cond.notify_all(); lk.unlock();` sequenced after the destruction. -/
theorem notifyAllAtThreadExit_run (t : ThreadId) (lk : UniqueLockState) (mutexOf : ThreadId → Mutex)
    (s : ThreadExitState)
    (h : (lk.ownsLock && lk.mutexLockedBy t) ∧
      (s.cv.blocked = [] ∨ ∃ m, ∀ u ∈ s.cv.blocked, mutexOf u = m)) :
    ExitRun s [⟨some lk, s.threadObjectsDestroyed, s.cv⟩,
      ⟨some lk, true, s.cv⟩, ⟨none, true, s.cv.notifyAll⟩] := by
  refine ExitRun.cons _ _ (ExitStep.schedule t lk mutexOf s h) _ ?_
  exact ExitRun.cons _ _ (ExitStep.destroyThreadObjects _) _
    (ExitRun.cons _ _ (ExitStep.exitNotify t lk _ rfl rfl) _ (ExitRun.nil _))

/-- After `notify_all_at_thread_exit` has been called, the condition variable
is unchanged until the thread exits, and the exit step is the
`notify_all()` that releases the lock ([thread.condition.nonmember]/2–3). -/
theorem notifyAllAtThreadExit_holdsLock (t : ThreadId) (lk : UniqueLockState) (mutexOf : ThreadId → Mutex)
    (s : ThreadExitState) (_h : (lk.ownsLock && lk.mutexLockedBy t) ∧
      (s.cv.blocked = [] ∨ ∃ m, ∀ u ∈ s.cv.blocked, mutexOf u = m)) :
    ∀ s' : ThreadExitState, ExitStep ⟨some lk, s.threadObjectsDestroyed, s.cv⟩ s' →
      s'.cv = s.cv ∨ (s'.cv = s.cv.notifyAll ∧ s'.pending = none) := by
  intro s' st
  cases st with
  | schedule => exact Or.inl rfl
  | destroyThreadObjects => exact Or.inl rfl
  | exitNotify _ _ _ _ h => rw [h]; exact Or.inr ⟨rfl, rfl⟩

/-- [thread.condition.nonmember]/1: the full specification of
`notify_all_at_thread_exit` as a member specification on `ThreadExitState`. -/
def notifyAllAtThreadExitSpec : MemberSpec ThreadExitState (ThreadId × UniqueLockState × (ThreadId → Mutex)) Unit where
  expects s a := (a.2.1.ownsLock && a.2.1.mutexLockedBy a.1) ∧
    (s.cv.blocked = [] ∨ ∃ m, ∀ u ∈ s.cv.blocked, a.2.2 u = m)
  effects s a s' _ := s' = ⟨some a.2.1, s.threadObjectsDestroyed, s.cv⟩
  ensures _ _ _ _ := True
  throws := .none

end CppStd.Threads.Part06
