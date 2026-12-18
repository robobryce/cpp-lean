import CppStd.Threads.Part06.ConditionVariable

/-!
# [thread.condition.condvarany.general], [thread.condvarany.wait], [thread.condvarany.intwait]

`condition_variable_any` is modelled generically over any `BasicLockable` lock
state `L` ([thread.condition.condvarany.general]/1); the system state is
`CondSys L`. The interruptible waits register the calling thread for the
duration of the call, so that a stop request notifies the condition variable
([thread.condvarany.intwait]/1).
-/

namespace CppStd.Threads.Part06

open BasicLockable

/-! ## [thread.condition.condvarany.general] -/

/-- [thread.condition.condvarany.general]/1: template arguments named `Lock`
shall meet the `BasicLockable` requirements. -/
theorem condvarany_lock_isBasicLockable (L : Type) [BL : BasicLockable L] :
    Nonempty (BasicLockable L) := ⟨BL⟩

/-- [thread.condition.condvarany.general]/1 note: all the standard mutex types
meet the `BasicLockable` requirements; so does a `unique_lock` wrapper for a
standard mutex type. -/
example : Nonempty (BasicLockable UniqueLockState) := ⟨uniqueLockBasicLockable⟩

/-- The system state of a `condition_variable_any` with lock type `L`:
the `Lock` state of the waiters and the waiters themselves. -/
abbrev CondVarAnySys (L : Type) [BasicLockable L] := CondSys L

/-- [thread.condition.condvarany.general]/3: the constructor throws
`bad_alloc` or `system_error` when an exception is required, with error
conditions `resource_unavailable_try_again` and `operation_not_permitted`. -/
def condvarany_ctor (L : Type) [BasicLockable L] : MemberSpec (CondVarAnySys L) Unit Unit where
  expects _ _ := True
  effects _ _ s' _ := s'.cv.waiters = []
  ensures _ _ s' _ := s'.cv.waiters = []
  throws := ⟨[.badAlloc, .systemError], [.resourceUnavailableTryAgain, .operationNotPermitted]⟩

/-- [thread.condition.condvarany.general]/4: the destructor requires that no
thread is blocked on `*this`. -/
def condvarany_dtor (L : Type) [BasicLockable L] : MemberSpec (CondVarAnySys L) Unit Unit where
  expects s _ := s.cv.noneBlocked
  effects _ _ _ _ := True
  ensures _ _ _ _ := True
  throws := .none

/-- [thread.condition.condvarany.general]/5: `notify_one()`. -/
def condvarany_notifyOne (L : Type) [BasicLockable L] : MemberSpec (CondVarAnySys L) ThreadId Unit where
  expects _ _ := True
  effects s _ s' _ := ∃ c' ∈ s.cv.notifyOneOutcomes, s' = ⟨s.lock, c'⟩
  ensures _ _ _ _ := True
  throws := .none

/-- [thread.condition.condvarany.general]/6: `notify_all()`. -/
def condvarany_notifyAll (L : Type) [BasicLockable L] : MemberSpec (CondVarAnySys L) ThreadId Unit where
  expects _ _ := True
  effects s _ s' _ := s' = ⟨s.lock, s.cv.notifyAll⟩
  ensures _ _ _ _ := True
  throws := .none

/-! ## Common effects and postcondition of the waits -/

/-- The effects of a plain wait of `condition_variable_any`
([thread.condvarany.wait]/1): atomically `lock.unlock()` and block; when
unblocked (by `notify_one()`, `notify_all()`, or spuriously), `lock.lock()`
and return. -/
def CondVarAnyWaitEffects {L : Type} [BL : BasicLockable L] (t : ThreadId) (s s' : CondVarAnySys L) :
    Prop :=
  BL.owns s.lock t = true ∧
    s' = ⟨BL.lock t (BL.unlock t s.lock), (s.cv.enter t).unblock t⟩

/-- [thread.condvarany.wait]/2: "lock is locked by the calling thread". -/
def CondVarAnyWaitPostcondition {L : Type} [BL : BasicLockable L] (t : ThreadId) (s' : CondVarAnySys L) :
    Prop := BL.owns s'.lock t = true ∧ t ∉ s'.cv.blocked

/-- A run of three steps, for any lock type. -/
def WaitRun' {L : Type} [BL : BasicLockable L] (_t : ThreadId) (s s' : CondSys L) : Prop :=
  ∃ s₁ s₂ : CondSys L, Nonempty (Step s s₁) ∧ Nonempty (Step s₁ s₂) ∧ Nonempty (Step s₂ s')

/-- The wait effects are realised by the three atomic steps of
[thread.condition.general]/3. -/
theorem CondVarAnyWaitEffects.run {L : Type} [BL : BasicLockable L] {t : ThreadId}
    {s s' : CondVarAnySys L} (h : CondVarAnyWaitEffects t s s') : WaitRun' t s s' := by
  obtain ⟨hown, hs'⟩ := h
  subst hs'
  refine ⟨_, _, ⟨Step.release t s hown⟩, ⟨Step.unblock t _ ?_⟩, ⟨Step.reacquire t _ ?_⟩⟩
  · simp [CondVarState.blocked, CondVarState.enter]
  · simp [CondVarState.blocked, CondVarState.enter, CondVarState.unblock, bne_iff_ne]

/-- [thread.condvarany.wait]/2 (and /8, /13, /17): the effects imply the
postcondition, so `terminate()` is never invoked when the effects hold
([thread.condvarany.wait]/4 remarks). -/
theorem CondVarAnyWaitEffects.postcondition {L : Type} [BL : BasicLockable L] {t : ThreadId}
    {s s' : CondVarAnySys L} (h : CondVarAnyWaitEffects t s s') :
    CondVarAnyWaitPostcondition t s' := by
  obtain ⟨hown, hs'⟩ := h
  subst hs'
  refine ⟨BL.lock_owns t _, ?_⟩
  simp [CondVarState.blocked, CondVarState.enter, CondVarState.unblock, bne_iff_ne]

/-! ## [thread.condvarany.wait]: noninterruptible waits -/

/-- [thread.condvarany.wait]/1–5: `template<class Lock> void wait(Lock& lock);`
Effects: as above. Throws nothing. If the postcondition fails, `terminate()`
is invoked. -/
def condvarany_wait {L : Type} [BasicLockable L] : MemberSpec (CondVarAnySys L) ThreadId Unit where
  expects _ _ := True
  effects s a s' _ := CondVarAnyWaitEffects a s s'
  ensures _ a s' _ := CondVarAnyWaitPostcondition a s'
  throws := .none
  terminatesIfPostconditionFails := true

/-- [thread.condvarany.wait]/6: `wait(lock, pred)` is equivalent to
`while (!pred()) wait(lock);`. -/
def condvarany_waitPred {L : Type} [BasicLockable L] :
    MemberSpec (CondVarAnySys L) (ThreadId × (Nat → Bool)) (Option Nat) where
  expects _ _ := True
  effects _ a _ r := waitPred 10 a.2 = r
  ensures _ a s' _ := CondVarAnyWaitPostcondition a.1 s'
  throws := ⟨[.fromCallable], []⟩
  terminatesIfPostconditionFails := true

/-- [thread.condvarany.wait]/6: after the loop, `pred()` is `true` and was
`false` at every earlier evaluation. -/
theorem condvarany_waitPred_spec {L : Type} [BasicLockable L] (s s' : CondVarAnySys L)
    (a : ThreadId × (Nat → Bool)) {k : Nat} (h : condvarany_waitPred.effects s a s' (some k)) :
    a.2 k = true ∧ ∀ m < k, a.2 m = false :=
  waitPred_spec 10 a.2 h

/-- [thread.condvarany.wait]/7: `wait_until(lock, abs_time)`: as `wait`, but
also unblocks on expiry of the absolute timeout; returns
`cv_status::timeout` iff the timeout expired. -/
def condvarany_waitUntil {L : Type} [BasicLockable L] :
    MemberSpec (CondVarAnySys L) (ThreadId × TimePoint) CVStatus where
  expects _ _ := True
  effects s a s' r := CondVarAnyWaitEffects a.1 s s' ∧ r = CVStatus.no_timeout
  ensures _ a s' _ := CondVarAnyWaitPostcondition a.1 s'
  throws := .timeoutRelated
  terminatesIfPostconditionFails := true

/-- [thread.condvarany.wait]/8: `wait_for(lock, rel_time)` is equivalent to
`return wait_until(lock, rel-to-abs(rel_time));`. -/
def condvarany_waitFor {L : Type} [BasicLockable L] :
    MemberSpec (CondVarAnySys L) (ThreadId × (TimePoint × Duration)) CVStatus where
  expects _ _ := True
  effects s a s' r := CondVarAnyWaitEffects a.1 s s' ∧ r = CVStatus.no_timeout
  ensures _ a s' _ := CondVarAnyWaitPostcondition a.1 s'
  throws := .timeoutRelated
  terminatesIfPostconditionFails := true

/-- [thread.condvarany.wait]/8: `wait_for` is `wait_until` at
`rel-to-abs(rel_time)`. -/
theorem condvarany_waitFor_eq_waitUntil {L : Type} [BasicLockable L] (s s' : CondVarAnySys L)
    (t : ThreadId) (now : TimePoint) (rel : Duration) (r : CVStatus) :
    condvarany_waitFor.effects s (t, (now, rel)) s' r =
      condvarany_waitUntil.effects s (t, relToAbs now rel) s' r := rfl

/-- [thread.condvarany.wait]/9: `wait_until(lock, abs_time, pred)`. -/
def condvarany_waitUntilPred {L : Type} [BasicLockable L] :
    MemberSpec (CondVarAnySys L) (ThreadId × TimePoint × (Nat → Bool) × (Nat → CVStatus)) (Option Bool) where
  expects _ _ := True
  effects _ a _ r := waitUntilPred 10 a.2.2.1 a.2.2.2 = r
  ensures _ a s' _ := CondVarAnyWaitPostcondition a.1 s'
  throws := ⟨[.timeoutRelated, .fromCallable], []⟩
  terminatesIfPostconditionFails := true

/-- [thread.condvarany.wait]/9: "The returned value indicates whether the
predicate evaluates to `true` regardless of whether the timeout was
triggered." -/
theorem condvarany_waitUntilPred_spec {L : Type} [BasicLockable L] (s s' : CondVarAnySys L)
    (a : ThreadId × TimePoint × (Nat → Bool) × (Nat → CVStatus)) {b : Bool}
    (h : condvarany_waitUntilPred.effects s a s' (some b)) : ∃ m, a.2.2.1 m = b :=
  waitUntilPred_spec 10 a.2.2.1 a.2.2.2 h

/-- [thread.condvarany.wait]/9: "There is no blocking if `pred()` is
initially `true`, or if the timeout has already expired." -/
theorem condvarany_waitUntilPred_initial {L : Type} [BasicLockable L] (s s' : CondVarAnySys L)
    (a : ThreadId × TimePoint × (Nat → Bool) × (Nat → CVStatus))
    (hp : a.2.2.1 0 = true) : condvarany_waitUntilPred.effects s a s' (some true) :=
  waitUntilPred_initial 10 a.2.2.1 a.2.2.2 hp

/-- [thread.condvarany.wait]/10: `wait_for(lock, rel_time, pred)` is equivalent to
`return wait_until(lock, rel-to-abs(rel_time), std::move(pred));`. -/
def condvarany_waitForPred {L : Type} [BasicLockable L] :
    MemberSpec (CondVarAnySys L)
      (ThreadId × (TimePoint × Duration) × (Nat → Bool) × (TimePoint → Nat → CVStatus)) (Option Bool) where
  expects _ _ := True
  effects _ a _ r := waitForPred 10 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2 = r
  ensures _ a s' _ := CondVarAnyWaitPostcondition a.1 s'
  throws := ⟨[.timeoutRelated, .fromCallable], []⟩
  terminatesIfPostconditionFails := true

/-- [thread.condvarany.wait]/10: `wait_for(lock, rel_time, pred)` is
`wait_until` at `rel-to-abs(rel_time)`. -/
theorem condvarany_waitForPred_effects {L : Type} [BasicLockable L] (s s' : CondVarAnySys L)
    (a : ThreadId × (TimePoint × Duration) × (Nat → Bool) × (TimePoint → Nat → CVStatus))
    (r : Option Bool) :
    condvarany_waitForPred.effects s a s' r =
      (condvarany_waitUntilPred.effects s
        (a.1, relToAbs a.2.1.1 a.2.1.2, a.2.2.1, a.2.2.2 (relToAbs a.2.1.1 a.2.1.2)) s' r) := rfl

/-! ## [thread.condvarany.intwait]: interruptible waits -/

section

variable {L : Type} [BasicLockable L]

/-- [thread.condvarany.intwait]/1: "The following wait functions will be
notified when there is a stop request on the passed `stop_token`. In that
case the functions return immediately, returning `false` if the predicate
evaluates to `false`." The registration of the calling thread for the
duration of the call. -/
structure IntWaitState (L : Type) [BasicLockable L] where
  /-- The underlying condition variable system. -/
  sys : CondSys L
  /-- Threads with an active stop callback registration on this object. -/
  registered : List ThreadId
  deriving Repr

/-- The steps of the interruptible waits: a `Step` of the underlying system,
plus the registration, a stop request (which notifies like `notify_all()` for
the registered waiters), and the deregistration at the end of the call. -/
inductive IntStep : IntWaitState L → IntWaitState L → Prop where
  /-- Register `t` for the duration of the call ([thread.condvarany.intwait]/2). -/
  | register (t : ThreadId) (s : IntWaitState L) : IntStep s ⟨s.sys, t :: s.registered⟩
  /-- A step of the underlying system. -/
  | sys (s : IntWaitState L) (u' : CondSys L) (st : Nonempty (Step s.sys u')) :
      IntStep s ⟨u', s.registered⟩
  /-- A stop request on a token whose callback is registered: the condition
  variable is notified for all registered waiters that are blocked. -/
  | stopRequest (s : IntWaitState L) (t : ThreadId) (ht : t ∈ s.registered)
      (hb : t ∈ s.sys.cv.blocked) : IntStep s ⟨⟨s.sys.lock, s.sys.cv.notifyAll⟩, s.registered⟩
  /-- Deregistration at the end of the call. -/
  | deregister (t : ThreadId) (s : IntWaitState L) : IntStep s ⟨s.sys, s.registered.erase t⟩

/-- [thread.condvarany.intwait]/2: the stop request notifies the condition
variable like `notify_all()`: every waiter is marked notified and can
thereafter perform its `unblock` step. -/
theorem IntStep.stopRequest_notifies {s : IntWaitState L} {t : ThreadId}
    (_ht : t ∈ s.registered) (_hb : t ∈ s.sys.cv.blocked) {s' : IntWaitState L}
    (_st : IntStep s s') (hcv : s'.sys.cv = s.sys.cv.notifyAll) :
    ∀ w ∈ s'.sys.cv.waiters, w.notified = true ∧
      ∀ u ∈ s'.sys.cv.blocked, Nonempty (Step s'.sys ⟨s'.sys.lock, s'.sys.cv.unblock u⟩) := by
  intro w hw
  rw [hcv] at hw
  simp only [CondVarState.notifyAll, List.mem_map] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  refine ⟨rfl, ?_⟩
  intro u hu
  exact ⟨Step.unblock u s'.sys hu⟩

end

/-- State of the stop token: whether a stop request has been made. -/
structure StopTokenState where
  /-- `stoken.stop_requested()`. -/
  stopRequested : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [thread.condvarany.intwait]/2: `wait(lock, stoken, pred)` is equivalent to
the loop modelled by `waitStop`. -/
def condvarany_waitStop {L : Type} [BasicLockable L] :
    MemberSpec (IntWaitState L) (ThreadId × (Nat → Bool) × (Nat → Bool)) (Option Bool) where
  expects _ _ := True
  effects _ a _ r := waitStop 10 a.2.1 a.2.2 = r
  ensures _ a s' _ := CondVarAnyWaitPostcondition a.1 s'.sys
  throws := ⟨[.fromCallable], []⟩
  terminatesIfPostconditionFails := true

/-- [thread.condvarany.intwait]/3: "The returned value indicates whether the
predicate evaluated to `true` regardless of whether there was a stop
request." -/
theorem condvarany_waitStop_spec {L : Type} [BasicLockable L] (s s' : IntWaitState L)
    (a : ThreadId × (Nat → Bool) × (Nat → Bool)) {b : Bool}
    (h : condvarany_waitStop.effects s a s' (some b)) : ∃ m, a.2.2 m = b :=
  waitStop_spec 10 a.2.1 a.2.2 h

/-- [thread.condvarany.intwait]/1: "In that case the functions return
immediately": if a stop request has already been made, the predicate is
evaluated once and no wait is performed. -/
theorem condvarany_waitStop_stop_immediately {L : Type} [BasicLockable L] (s s' : IntWaitState L)
    (a : ThreadId × (Nat → Bool) × (Nat → Bool)) (hs : a.2.1 0 = true) :
    condvarany_waitStop.effects s a s' (some (a.2.2 0)) :=
  waitStop_stop_immediately 10 a.2.1 a.2.2 hs

/-- [thread.condvarany.intwait]/4–7: `wait_until(lock, stoken, abs_time, pred)`
is equivalent to the loop modelled by `waitStopUntil`. -/
def condvarany_waitStopUntil {L : Type} [BasicLockable L] :
    MemberSpec (IntWaitState L) (ThreadId × (Nat → Bool) × (Nat → Bool) × (Nat → CVStatus)) (Option Bool) where
  expects _ _ := True
  effects _ a _ r := waitStopUntil 10 a.2.1 a.2.2.1 a.2.2.2 = r
  ensures _ a s' _ := CondVarAnyWaitPostcondition a.1 s'.sys
  throws := ⟨[.timeoutRelated, .fromCallable], []⟩
  terminatesIfPostconditionFails := true

/-- [thread.condvarany.intwait]/7: the returned value is the predicate's
value, regardless of the stop request or the timeout. -/
theorem condvarany_waitStopUntil_spec {L : Type} [BasicLockable L] (s s' : IntWaitState L)
    (a : ThreadId × (Nat → Bool) × (Nat → Bool) × (Nat → CVStatus)) {b : Bool}
    (h : condvarany_waitStopUntil.effects s a s' (some b)) : ∃ m, a.2.2.1 m = b :=
  waitStopUntil_spec 10 a.2.1 a.2.2.1 a.2.2.2 h

/-- [thread.condvarany.intwait]/6: "There is no blocking if `pred()` is
initially `true`, `stoken.stop_requested()` was already `true` or the timeout
has already expired." -/
theorem condvarany_waitStopUntil_initial {L : Type} [BasicLockable L] (s s' : IntWaitState L)
    (a : ThreadId × (Nat → Bool) × (Nat → Bool) × (Nat → CVStatus))
    (h : a.2.2.1 0 = true ∨ a.2.1 0 = true) :
    condvarany_waitStopUntil.effects s a s' (some (if a.2.1 0 = true then a.2.2.1 0 else true)) :=
  waitStopUntil_initial 9 a.2.1 a.2.2.1 a.2.2.2 h

/-- [thread.condvarany.intwait]/8: `wait_for(lock, stoken, rel_time, pred)` is
equivalent to `return wait_until(lock, stoken, rel-to-abs(rel_time), std::move(pred));`. -/
def condvarany_waitStopFor {L : Type} [BasicLockable L] :
    MemberSpec (IntWaitState L)
      (ThreadId × (TimePoint × Duration) × (Nat → Bool) × (Nat → Bool) × (TimePoint → Nat → CVStatus))
      (Option Bool) where
  expects _ _ := True
  effects _ a _ r := waitStopFor 10 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2.1 a.2.2.2.2 = r
  ensures _ a s' _ := CondVarAnyWaitPostcondition a.1 s'.sys
  throws := ⟨[.timeoutRelated, .fromCallable], []⟩
  terminatesIfPostconditionFails := true

/-- [thread.condvarany.intwait]/8: `wait_for(lock, stoken, rel_time, pred)` is
`wait_until` at `rel-to-abs(rel_time)`. -/
theorem condvarany_waitStopFor_effects {L : Type} [BasicLockable L] (s s' : IntWaitState L)
    (a : ThreadId × (TimePoint × Duration) × (Nat → Bool) × (Nat → Bool) × (TimePoint → Nat → CVStatus))
    (r : Option Bool) :
    condvarany_waitStopFor.effects s a s' r =
      (condvarany_waitStopUntil.effects s
        (a.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 (relToAbs a.2.1.1 a.2.1.2)) s' r) := rfl

/-- [thread.condvarany.intwait]/9: `wait_for` with a stop token is `wait_until`
at the absolute time computed by `rel-to-abs`. -/
theorem condvarany_waitStopFor_eq {L : Type} [BasicLockable L] (s s' : IntWaitState L)
    (a : ThreadId × (TimePoint × Duration) × (Nat → Bool) × (Nat → Bool) × (TimePoint → Nat → CVStatus))
    (r : Option Bool) (h : condvarany_waitStopFor.effects s a s' r) :
    condvarany_waitStopUntil.effects s
      (a.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2 (relToAbs a.2.1.1 a.2.1.2)) s' r :=
  (condvarany_waitStopFor_effects s s' a r).mp h

end CppStd.Threads.Part06
