import CppStd.Core

/-!
# [thread.condition], [thread.sema], [thread.coord]: shared vocabulary

Minimal local definitions of entities that are defined elsewhere in the draft
and are not in `CppStd.Core`: threads, mutexes, `unique_lock`, `stop_token`,
`chrono` durations and time points, exceptions. Each docstring names the
owning subclause label.
-/

namespace CppStd.Threads.Part06

/-! ## Threads, mutexes and locks ([intro.multithread], [thread.mutex], [thread.lock.unique]) -/

/-- Identity of a thread ([intro.multithread.general]/3). -/
abbrev ThreadId := Nat

/-- A mutex object ([thread.mutex.requirements.mutex]), identified by its
address; `lk.mutex()` "returns the same value" compares these identities. -/
structure Mutex where
  /-- Address of the mutex object. -/
  id : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Mutex

/-- Ownership state of a mutex: which thread holds it, if any
([thread.mutex.requirements.mutex]/2: "owns the mutex"). -/
abbrev Owner := Option ThreadId

end Mutex

/-! ### [thread.req.lockable.basic]: `BasicLockable` requirements -/

/-- The state of a lock object as seen by all threads. `L` is the shared
state of the lock; the members below are the `BasicLockable` operations
([thread.req.lockable.basic]/1–2) together with the properties the draft
states for them: `lock()` blocks until ownership is obtained, `unlock()`
releases ownership, and both have as precondition that the calling thread
holds the lock. -/
class BasicLockable (L : Type) where
  /-- `owns l t`: thread `t` currently owns the lock in state `l`. -/
  owns : L → ThreadId → Bool
  /-- Effect of `l.lock()` by thread `t`. -/
  lock : ThreadId → L → L
  /-- Effect of `l.unlock()` by thread `t`. -/
  unlock : ThreadId → L → L
  /-- After a successful `lock()`, the calling thread owns the lock
  ([thread.req.lockable.basic]/2.1). -/
  lock_owns : ∀ t l, owns (lock t l) t = true
  /-- After `unlock()`, the calling thread no longer owns the lock
  ([thread.req.lockable.basic]/2.2). -/
  unlock_not_owns : ∀ t l, owns (unlock t l) t = false
  /-- `unlock()` by a thread owning the lock does not change whether another
  thread owns the lock: the only ownership removed is that of the caller.
  (A `mutex` is owned by at most one thread, [thread.mutex.requirements.mutex].) -/
  unlock_other : ∀ t u l, owns l t = true → t ≠ u → owns (unlock t l) u = owns l u
  /-- `lock()` by `t` makes no other thread an owner ([thread.mutex.requirements.mutex]/4:
  a mutex is owned by at most one thread at a time). -/
  lock_not_other : ∀ t u l, t ≠ u → owns (lock t l) u = false

attribute [simp] BasicLockable.lock_owns BasicLockable.unlock_not_owns

/-! ### [thread.lock.unique]: `unique_lock<mutex>` -/

/-- Shared state of a `unique_lock<mutex>` object and its mutex
([thread.lock.unique]): whether the wrapper owns the lock (`owns_lock()`),
and the mutex ownership state. -/
structure UniqueLockState where
  /-- `lk.owns_lock()`. -/
  owns : Bool
  /-- Ownership of `*lk.mutex()` ([thread.mutex.requirements.mutex]). -/
  owner : Mutex.Owner
  deriving Repr, DecidableEq, Inhabited

/-- `unique_lock<mutex>` is `BasicLockable` ([thread.req.lockable.basic],
[thread.lock.unique]/3–5): `lock()` acquires the mutex for the calling
thread and sets `owns_lock()`; `unlock()` releases both. -/
instance uniqueLockBasicLockable : BasicLockable UniqueLockState where
  owns l t := l.owns && l.owner == some t
  lock t l := ⟨true, some t⟩
  unlock _ _ := ⟨false, none⟩
  lock_owns t l := by simp
  unlock_not_owns t l := by simp
  unlock_other t u l ht h := by
    cases l with | mk owns owner =>
    cases owner with
    | none => simp at ht
    | some o =>
      simp only [beq_iff_eq, Option.some.injEq, Bool.and_eq_true] at ht ⊢
      simp [ht.2, h]
  lock_not_other t u l h := by simp [h]

/-! ## Exceptions ([thread.req.exception], [system.err.errno], [thread.req.timing]) -/

/-- Error conditions that may be reported through `system_error`
([system.err.errno.errno]) by the members of this unit. -/
inductive ErrorCondition where
  /-- `resource_unavailable_try_again`. -/
  | resourceUnavailableTryAgain
  /-- `operation_not_permitted`. -/
  | operationNotPermitted
  /-- Any other error condition allowed for mutex types
  ([thread.mutex.requirements.mutex]/6). -/
  | mutexAllowed (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Kinds of exceptions ([except.throw]). -/
inductive ExceptionKind where
  /-- `system_error` ([system.err.errno.general]). -/
  | systemError
  /-- `std::bad_alloc` ([new.bad.alloc]). -/
  | badAlloc
  /-- A timeout-related exception ([thread.req.timing]/4). -/
  | timeoutRelated
  /-- An exception thrown by a user-supplied predicate or completion
  function. -/
  | fromCallable
  /-- An exception thrown by a move constructor ([cpp17.moveconstructible]). -/
  | fromMoveConstructor
  deriving Repr, DecidableEq, Inhabited

/-- The `\throws` and `\errors` clauses of a member: which exceptions may
escape and which error conditions they may report. -/
structure ExceptionSpec where
  /-- Kinds of exceptions that may escape; `[]` is "throws nothing". -/
  mayThrow : List ExceptionKind
  /-- Error conditions ([thread.req.exception]/2: `system_error` when "an
  exception is required"). -/
  errorConditions : List ErrorCondition
  deriving Repr, DecidableEq, Inhabited

/-- Throws nothing. -/
def ExceptionSpec.none : ExceptionSpec := ⟨[], []⟩

/-- `\throws` `system_error` when an exception is required, with the given
  error conditions ([thread.req.exception]). -/
def ExceptionSpec.systemErrorWith (errs : List ErrorCondition) : ExceptionSpec :=
  ⟨[.systemError], errs⟩

/-- `\throws` Timeout-related exceptions ([thread.req.timing]/4). -/
def ExceptionSpec.timeoutRelated : ExceptionSpec := ⟨[.timeoutRelated], []⟩

/-- The error conditions allowed for mutex types
([thread.mutex.requirements.mutex]/6): `operation_not_permitted`,
`resource_unavailable_try_again`, `resource_deadlock_would_occur`; modelled
as the three mutex-allowed conditions. -/
def mutexErrorConditions : List ErrorCondition :=
  [.operationNotPermitted, .resourceUnavailableTryAgain, .mutexAllowed 0]

/-! ### Member specification structure -/

/-- Abstract specification of a library member. `S` is the abstract state of the
object (and whatever other state the member touches), `A` the argument
tuple, `R` the return value. -/
structure MemberSpec (S A R : Type) where
  /-- `\expects`: preconditions on the state and arguments. -/
  expects : S → A → Prop
  /-- `\effects`: relation between the state before, the arguments, the state
  after and the result. -/
  effects : S → A → S → R → Prop
  /-- `\ensures`: postconditions on the state before, arguments, state after
  and result. -/
  ensures : S → A → S → R → Prop
  /-- `\throws` / `\errors`. -/
  throws : ExceptionSpec
  /-- `\remarks`: whether `terminate()` is invoked if the postcondition
  cannot be met ([except.terminate]). -/
  terminatesIfPostconditionFails : Bool := false

/-- A run of a member conforms to its specification. -/
def MemberSpec.Conforms (sp : MemberSpec S A R) (s : S) (a : A) (s' : S) (r : R) : Prop :=
  sp.expects s a → sp.effects s a s' r ∧ sp.ensures s a s' r

/-! ## `cv_status` ([condition.variable.syn]) -/

/-- `enum class cv_status { no_timeout, timeout }`
([condition.variable.syn]/1): result of a timed wait. -/
inductive CVStatus where
  /-- The timeout did not expire. -/
  | no_timeout
  /-- The timeout expired. -/
  | timeout
  deriving Repr, DecidableEq, Inhabited

/-! ## `stop_token` ([thread.stoptoken]) and `stop_source` -/

/-- Minimal model of a `stop_token` ([thread.stoptoken]/1): whether a stop
request has been made. A stop request is permanent
([thread.stoptoken.intro]/1), hence a `Bool`. -/
structure StopToken where
  /-- `stoken.stop_requested()`. -/
  stopRequested : Bool
  deriving Repr, DecidableEq, Inhabited

/-! ## `chrono` ([time.duration], [time.duration.cast], [time.point], [time.clock.steady]) -/

/-- `ratio<num, den>` with `num > 0`, `den > 0` ([ratio.ratio]/1). -/
structure Period where
  num : Int
  den : Int
  den_pos : 0 < den
  num_pos : 0 < num
  deriving Repr, DecidableEq

/-- A `ratio` with explicit nonzero proofs viewed as a `Period`. -/
def Period.ofNat (n d : Nat) (hd : 0 < d) (hn : 0 < n) : Period := ⟨n, d, by omega, by omega⟩

/-- `chrono::duration<Rep, Period>` ([time.duration]/1): a count of ticks
of a fixed period. -/
structure Duration where
  rep : Int
  period : Period
  deriving Repr, DecidableEq

/-- `a ≤ b` for durations of possibly different periods: compare the two
lengths of time `rep * num / den` ([time.duration]/1). -/
def Duration.le (a b : Duration) : Prop :=
  a.rep * (a.period.num * b.period.den) ≤ b.rep * (b.period.num * a.period.den)

instance : LE Duration := ⟨Duration.le⟩

/-- Reassociation and commutation of a product of four factors. -/
theorem mul_shuffle (p q r s : Int) : p * (q * r) * s = p * (q * s) * r := by
  rw [Int.mul_assoc p (q * r) s, Int.mul_assoc q r s, Int.mul_comm r s, ← Int.mul_assoc q s r,
    ← Int.mul_assoc p (q * s) r]

theorem Duration.le_refl (a : Duration) : a ≤ a := by
  show a.rep * (a.period.num * a.period.den) ≤ a.rep * (a.period.num * a.period.den)
  omega

/-- [time.duration]/3: comparison of durations is a total preorder: lengths
of time are compared as rationals. -/
theorem Duration.le_trans {a b c : Duration} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  change Duration.le a b at h₁
  change Duration.le b c at h₂
  change Duration.le a c
  simp only [Duration.le] at h₁ h₂ ⊢
  -- multiply the first inequality by `c.period.den` and the second by `a.period.den`
  have h₁' : a.rep * (a.period.num * b.period.den) * c.period.den ≤
      b.rep * (b.period.num * a.period.den) * c.period.den :=
    (Int.mul_le_mul_right (a := c.period.den) c.period.den_pos).mpr h₁
  have h₂' : b.rep * (b.period.num * c.period.den) * a.period.den ≤
      c.rep * (c.period.num * b.period.den) * a.period.den :=
    (Int.mul_le_mul_right (a := a.period.den) a.period.den_pos).mpr h₂
  have e₁ : b.rep * (b.period.num * a.period.den) * c.period.den =
      b.rep * (b.period.num * c.period.den) * a.period.den := mul_shuffle _ _ _ _
  have e₂ : a.rep * (a.period.num * b.period.den) * c.period.den =
      a.rep * (a.period.num * c.period.den) * b.period.den := mul_shuffle _ _ _ _
  have e₃ : c.rep * (c.period.num * b.period.den) * a.period.den =
      c.rep * (c.period.num * a.period.den) * b.period.den := mul_shuffle _ _ _ _
  rw [e₁, e₂] at h₁'
  rw [e₃] at h₂'
  -- cancel the positive `b.period.den`
  have h : a.rep * (a.period.num * c.period.den) * b.period.den ≤
      c.rep * (c.period.num * a.period.den) * b.period.den := by
    exact Int.le_trans h₁' h₂'
  rw [Int.mul_comm (a.rep * (a.period.num * c.period.den)) b.period.den,
    Int.mul_comm (c.rep * (c.period.num * a.period.den)) b.period.den] at h
  exact Int.le_of_mul_le_mul_left h b.period.den_pos

theorem Duration.le_antisymm {a b : Duration} (h₁ : a ≤ b) (h₂ : b ≤ a) (hp : a.period = b.period) :
    a = b := by
  change Duration.le a b at h₁
  change Duration.le b a at h₂
  simp only [Duration.le] at h₁ h₂
  have : a.rep * (a.period.num * b.period.den) = b.rep * (b.period.num * a.period.den) :=
    Int.le_antisymm h₁ h₂
  rw [hp] at h₁ h₂
  have hn : (0 : Int) < b.period.num * b.period.den := Int.mul_pos b.period.num_pos b.period.den_pos
  rw [hp] at this
  have := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hn) this
  cases a; cases b
  simp_all

/-- `a < b` for durations. -/
def Duration.lt (a b : Duration) : Prop := a ≤ b ∧ a ≠ b

instance : LT Duration := ⟨Duration.lt⟩

/-- Add two durations with the same period ([time.duration]/3
`operator+`). -/
def Duration.add (a b : Duration) : Duration := ⟨a.rep + b.rep, a.period⟩

instance : Add Duration := ⟨Duration.add⟩

/-- Ceiling division: the least integer `c` with `a ≤ b * c`, for `b > 0`
(the `ceil` of [time.duration.cast]/2 in units of the target period). -/
def ceilDiv (a b : Int) : Int := -((-a) / b)

/-- `chrono::ceil<To>(d)` ([time.duration.cast]/2): convert `d` to the period
  `to`, rounding towards positive infinity. -/
def Duration.ceil (to : Period) (d : Duration) : Duration :=
  ⟨ceilDiv (d.rep * (d.period.num * to.den)) (d.period.den * to.num), to⟩

/-- `chrono::steady_clock::time_point` ([time.point]): the duration since the
  clock's epoch ([time.clock.steady]/1). -/
structure TimePoint where
  /-- `time_since_epoch()`. -/
  sinceEpoch : Duration
  deriving Repr, DecidableEq

/-- `a < b` for time points ([time.point]/6 `operator<`). -/
instance : LT TimePoint := ⟨fun a b => a.sinceEpoch < b.sinceEpoch⟩
/-- `a <= b` for time points ([time.point]/6 `operator<=`). -/
instance : LE TimePoint := ⟨fun a b => a.sinceEpoch ≤ b.sinceEpoch⟩

/-- Add a duration to a time point ([time.point]/6.4 `operator+`). -/
def TimePoint.add (a : TimePoint) (d : Duration) : TimePoint := ⟨a.sinceEpoch.add d⟩

end CppStd.Threads.Part06
