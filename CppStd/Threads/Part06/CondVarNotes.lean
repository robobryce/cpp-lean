import CppStd.Threads.Part06.Lifetime

/-!
# [thread.condition.condvar]: the notes of the class `condition_variable`

The unblocking reasons of a wait (notification, timeout, spurious), the
`\returns` clauses of the timed waits, the exception guarantees of the
predicate overloads, the `terminate()` remarks and the implementation-defined
native handle, as content over the model of `ConditionVariable`.
-/

namespace CppStd.Threads.Part06

/-! ## Unblocking reasons ([thread.condition.condvar]/10, /18, /30) -/

/-- [thread.condition.condvar]/10 item 3: "The function will unblock when
signaled by a call to `notify_one()` or a call to `notify_all()`, or
spuriously"; /18 adds the expiration of the absolute timeout and /30 the
relative timeout. -/
inductive UnblockReason where
  /-- Selected by `notify_one()`. -/
  | notifyOne
  /-- Notified by `notify_all()`. -/
  | notifyAll
  /-- The timeout specified for the wait expired. -/
  | timeout
  /-- Spurious: no notification and no timeout. -/
  | spurious
  deriving Repr, DecidableEq, Inhabited

/-- Whether the reason is a notification by `notify_one` or `notify_all`. -/
def UnblockReason.isSignal : UnblockReason → Bool
  | notifyOne | notifyAll => true
  | timeout | spurious => false

/-- The threads that wait for a notification ([thread.condition.condvar]/3). -/
abbrev CondVarState.waitingForNotification := CondVarState.unnotified

/-- Whether thread `t`, blocked in a wait on the condition variable, can be
unblocked for the reason `r` in state `s`: it must be blocked, and a
notification can only unblock a thread that has been notified. A timeout or a
spurious wakeup can unblock any blocked thread, notified or not. -/
def UnblockReason.possible (s : CondVarSys) (t : ThreadId) (r : UnblockReason) : Prop :=
  t ∈ s.cv.blocked ∧ (r.isSignal = true → t ∉ s.cv.waitingForNotification)

/-- A thread waits for a notification iff it is blocked unnotified. -/
theorem CondVarState.mem_unnotified_iff (c : CondVarState) (t : ThreadId) :
    t ∈ c.unnotified ↔ ∃ a, (a ∈ c.waiters ∧ a.notified = false) ∧ a.thread = t := by
  simp [CondVarState.unnotified]

/-- Membership in the unnotified set from a filtered waiter. -/
theorem CondVarState.mem_unnotified_of_filter {c : CondVarState} {w : Waiter}
    (h : w ∈ c.waiters.filter fun w => !w.notified) : w.thread ∈ c.unnotified :=
  List.mem_map.mpr ⟨w, h, rfl⟩

/-- Every possible reason enables the unblocking step: the step relation of
[thread.condition.general]/3 does not distinguish reasons. -/
def UnblockReason.unblock_step {s : CondVarSys} {t : ThreadId} {r : UnblockReason}
    (h : r.possible s t) : Step s ⟨s.lock, s.cv.unblock t⟩ :=
  Step.unblock t s h.1

/-- A thread that has not been notified can be unblocked spuriously or by the
expiration of a timeout ([thread.condition.condvar]/10, /18). -/
theorem UnblockReason.spurious_timeout_possible (s : CondVarSys) {t : ThreadId}
    (h : t ∈ s.cv.waitingForNotification) :
    UnblockReason.spurious.possible s t ∧ UnblockReason.timeout.possible s t :=
  ⟨⟨CondVarState.mem_unnotified s.cv h, by simp [UnblockReason.isSignal]⟩,
   ⟨CondVarState.mem_unnotified s.cv h, by simp [UnblockReason.isSignal]⟩⟩

/-- No thread waits for a notification after `notify_all()`. -/
theorem CondVarState.not_waiting_after_notifyAll (c : CondVarState) (t : ThreadId) :
    t ∉ c.notifyAll.unnotified := by
  rw [CondVarState.notifyAll_unnotified]
  simp

/-- `notify_all()` unblocks every blocked thread: after it each blocked thread
can leave for the reason `notify_all` ([thread.condition.condvar]/6). -/
theorem UnblockReason.notifyAll_possible (t : ThreadId) (s : CondVarSys)
    (h : t ∈ s.cv.blocked) : UnblockReason.notifyAll.possible (⟨s.lock, s.cv.notifyAll⟩) t :=
  ⟨by rw [CondVarState.blocked_notifyAll]; exact h,
   by simp only [UnblockReason.isSignal, true_implies]
      exact CondVarState.not_waiting_after_notifyAll s.cv t⟩

/-- In the state produced by `notify_one()` selecting `t`, the selected
thread is notified. -/
theorem CondVarState.markNotified_notified (c : CondVarState) (t : ThreadId) {w : Waiter}
    (hw : w ∈ (c.markNotified t).waiters) (hwt : w.thread = t) : w.notified = true := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  by_cases hvt : v.thread = t
  · simp [CondVarState.markNotified, hvt]
  · simp only [CondVarState.markNotified, hvt, ite_false] at hwt ⊢

/-- `notify_one()` does not change the set of blocked threads. -/
theorem CondVarState.blocked_markNotified (c : CondVarState) (t : ThreadId) :
    (c.markNotified t).blocked = c.blocked := by
  simp only [CondVarState.blocked, CondVarState.markNotified, List.map_map]
  apply List.map_congr_left
  intro w hw
  by_cases hwt : w.thread = t <;> simp [hwt]

/-- The thread selected by `notify_one()` no longer waits for a notification. -/
theorem CondVarState.not_waiting_after_markNotified (c : CondVarState) (t : ThreadId) :
    t ∉ (c.markNotified t).unnotified := by
  intro hmem
  obtain ⟨w, ⟨hw, hn⟩, hwt⟩ := (CondVarState.mem_unnotified_iff _ _).mp hmem
  have h1 : w.thread = t := hwt
  have := CondVarState.markNotified_notified c t hw h1
  rw [this] at hn
  exact absurd hn (by simp)

/-- `notify_one()` unblocks the selected thread: in the state it produces, the
selected thread can leave for the reason `notify_one` ([thread.condition.condvar]/5). -/
theorem UnblockReason.notifyOne_possible (t : ThreadId) (s : CondVarSys)
    (h : t ∈ s.cv.blocked) : UnblockReason.notifyOne.possible (⟨s.lock, s.cv.markNotified t⟩) t :=
  ⟨by rw [CondVarState.blocked_markNotified]; exact h,
   by simp only [UnblockReason.isSignal, true_implies]
      exact CondVarState.not_waiting_after_markNotified s.cv t⟩

/-- [thread.condition.condvar]/13, /10 item 3: a spurious wakeup makes the
loop `while (!pred()) wait(lock);` wait again. The states of the execution:
`w` releases the lock (`spuriousS1`), is unblocked spuriously (`spuriousS2`,
nobody notifies), reacquires the lock (`spuriousS3`), waits again
(`spuriousS4`), is then notified by `t` (`spuriousS5`), unblocked
(`spuriousS6`) and completes its second wait (`spuriousS7`). -/
def spuriousS1 (w : ThreadId) (s : CondVarSys) : CondVarSys :=
  ⟨uniqueLockBasicLockable.unlock w s.lock, s.cv.enter w⟩

/-- After the spurious unblocking of the first wait. -/
def spuriousS2 (w : ThreadId) (s : CondVarSys) : CondVarSys :=
  ⟨(spuriousS1 w s).lock, (spuriousS1 w s).cv.unblock w⟩

/-- After the reacquisition of the lock ending the first wait. -/
def spuriousS3 (w : ThreadId) (s : CondVarSys) : CondVarSys :=
  ⟨uniqueLockBasicLockable.lock w (spuriousS1 w s).lock, (spuriousS2 w s).cv⟩

/-- After the release starting the second wait. -/
def spuriousS4 (w : ThreadId) (s : CondVarSys) : CondVarSys :=
  ⟨uniqueLockBasicLockable.unlock w (spuriousS3 w s).lock, (spuriousS2 w s).cv.enter w⟩

/-- After `notify_all()` by `t`. -/
def spuriousS5 (w : ThreadId) (s : CondVarSys) : CondVarSys :=
  ⟨(spuriousS4 w s).lock, (spuriousS4 w s).cv.notifyAll⟩

/-- After the unblocking of the second wait. -/
def spuriousS6 (w : ThreadId) (s : CondVarSys) : CondVarSys :=
  ⟨(spuriousS5 w s).lock, (spuriousS5 w s).cv.unblock w⟩

/-- After the reacquisition of the lock ending the second wait. -/
def spuriousS7 (w : ThreadId) (s : CondVarSys) : CondVarSys :=
  ⟨uniqueLockBasicLockable.lock w (spuriousS5 w s).lock, (spuriousS6 w s).cv⟩

/-- The execution of the spurious wakeup followed by a second wait. -/
def spuriousPath (w : ThreadId) (s : CondVarSys) : List CondVarSys :=
  [spuriousS1 w s, spuriousS2 w s, spuriousS3 w s, spuriousS4 w s, spuriousS5 w s, spuriousS6 w s,
    spuriousS7 w s]

theorem spurious_wakeup_rewait_run (w t : ThreadId) (s : CondVarSys)
    (hown : uniqueLockBasicLockable.owns s.lock w = true) : Run s (spuriousPath w s) := by
  refine Run.cons _ _ (Step.release w s hown) _ ?_
  refine Run.cons _ _ (Step.unblock w _ (by simp [spuriousS1, CondVarState.blocked_enter])) _ ?_
  refine Run.cons _ _ (Step.reacquire w _ (CondVarState.blocked_unblock _ w)) _ ?_
  refine Run.cons _ _ (Step.release w _ (uniqueLockBasicLockable.lock_owns w _)) _ ?_
  refine Run.cons _ _ (Step.notifyAll t (spuriousS4 w s)) _ ?_
  refine Run.cons _ _ (Step.unblock w _ (by
      simp only [spuriousS5]
      rw [CondVarState.blocked_notifyAll]
      simp [spuriousS4, spuriousS2, CondVarState.blocked_enter])) _ ?_
  exact Run.cons _ _ (Step.reacquire w _ (CondVarState.blocked_unblock _ w)) _ (Run.nil _)

/-- The first unblocking in the previous execution happens before any
notification: it is a spurious wakeup of a thread that still waits for a
notification. -/
theorem spurious_wakeup_rewait_first_is_spurious (w : ThreadId) (s : CondVarSys) :
    UnblockReason.spurious.possible (spuriousS1 w s) w :=
  ⟨by simp [spuriousS1, CondVarState.blocked_enter], by
    simp only [UnblockReason.isSignal, true_implies]
    simp [CondVarState.waitingForNotification, CondVarState.unnotified, spuriousS1, CondVarState.enter]⟩

/-- The last state of the spurious-wakeup execution: `w` owns the lock again,
as after any complete wait. -/
theorem spuriousPath_owns_lock (w : ThreadId) (s : CondVarSys) :
    uniqueLockBasicLockable.owns ((spuriousPath w s).getLast?.getD s).lock w = true := by
  simp [spuriousPath, spuriousS7, uniqueLockBasicLockable.lock_owns]

/-! ## The `\returns` clauses of the timed waits ([thread.condition.condvar]/20, /32) -/

/-- [thread.req.timing]: a timeout specified by an absolute time point has
expired when the clock's current time has reached it. -/
instance (a b : Duration) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.rep * (a.period.num * b.period.den) ≤
    b.rep * (b.period.num * a.period.den)))

/-- [thread.req.timing]: a timeout specified by an absolute time point has
expired when the clock's current time has reached it. -/
def TimePoint.reached (abs now : TimePoint) : Bool := decide (abs.sinceEpoch ≤ now.sinceEpoch)

/-- [thread.condition.condvar]/20: `cv_status::timeout` if the absolute timeout
expired, otherwise `cv_status::no_timeout`. -/
def CVStatus.ofExpired (expired : Bool) : CVStatus :=
  if expired then CVStatus.timeout else CVStatus.no_timeout

/-- [thread.condition.condvar]/20: the result of `wait_until` is determined by
whether the absolute timeout expired. -/
theorem condvar_waitUntil_returns (s s' : CondVarSys) (t : ThreadId) (mutexOf : ThreadId → Mutex)
    (abs now : TimePoint) (expired : Bool) :
    condvar_waitUntil.effects s (t, mutexOf, abs) s' (CVStatus.ofExpired expired) ↔
      CondVarWaitEffects t s s' ∧ expired = false := by
  cases expired
  · simp [condvar_waitUntil, CVStatus.ofExpired]
  · simp only [condvar_waitUntil, CVStatus.ofExpired, ite_true]
    constructor
    · intro h
      exact CVStatus.noConfusion h.2
    · intro h
      exact Bool.noConfusion h.2

/-- [thread.condition.condvar]/32: `wait_for` returns `cv_status::timeout` if
the relative timeout expired, i.e. if the absolute time `rel-to-abs(rel_time)`
has been reached; otherwise `no_timeout`. The result is that of `wait_until`
at that absolute time. -/
theorem condvar_waitFor_returns (s s' : CondVarSys) (t : ThreadId) (mutexOf : ThreadId → Mutex)
    (now₀ : TimePoint) (rel : Duration) (now₁ : TimePoint) :
    condvar_waitFor.effects s (t, mutexOf, (now₀, rel)) s'
        (CVStatus.ofExpired (TimePoint.reached (relToAbs now₀ rel) now₁)) ↔
      CondVarWaitEffects t s s' ∧ TimePoint.reached (relToAbs now₀ rel) now₁ = false := by
  cases h : TimePoint.reached (relToAbs now₀ rel) now₁
  · simp [condvar_waitFor, CVStatus.ofExpired, h]
  · simp only [condvar_waitFor, CVStatus.ofExpired, h, ite_true]
    constructor
    · intro hh
      exact CVStatus.noConfusion hh.2
    · intro hh
      exact Bool.noConfusion hh.2

/-- [thread.condition.condvar]/28: there is no blocking if `pred()` is
initially `true`, even if the timeout has already expired: the loop of
`wait_for(lock, rel_time, pred)` returns `true` without a wait. -/
theorem condvar_waitForPred_initial (s s' : CondVarSys)
    (a : ThreadId × (ThreadId → Mutex) × (TimePoint × Duration) × (Nat → Bool) × (TimePoint → Nat → CVStatus))
    (hp : a.2.2.2.1 0 = true) : condvar_waitForPred.effects s a s' (some true) := by
  show waitForPred 10 a.2.2.1.1 a.2.2.1.2 a.2.2.2.1 a.2.2.2.2 = some true
  rw [waitForPred_eq]
  exact waitUntilPred_initial 10 a.2.2.2.1 (a.2.2.2.2 (relToAbs a.2.2.1.1 a.2.2.1.2)) hp

/-- [thread.condition.condvar]/10: `wait` throws nothing. -/
theorem condvar_wait_throws_nothing : condvar_wait.throws = ExceptionSpec.none := rfl

/-- [thread.condition.condvar]/12, /14, /16, /21, /23, /25, /29, /34: `wait`
and `notify_one`/`notify_all` are `noexcept`; the predicate overloads may
throw what `pred` throws. -/
theorem condvar_predOverloads_throwPred :
    condvar_waitPred.throws.mayThrow = [ExceptionKind.fromCallable] ∧
    condvar_waitUntilPred.throws.mayThrow = [.timeoutRelated, .fromCallable] ∧
    condvar_waitForPred.throws.mayThrow = [.timeoutRelated, .fromCallable] := ⟨rfl, rfl, rfl⟩

/-! ## Exception guarantees of the predicate overloads ([thread.condition.condvar]/15, /27, /35) -/

/-- The result of one evaluation of `pred()`: a value, or an exception
(`none`). -/
abbrev PredEvaluation := Option Bool

/-- How an execution of `wait(lock, pred)` ends. -/
inductive WaitPredOutcome where
  /-- `pred()` evaluated to `true` at evaluation `k`, after `k` waits. -/
  | returned (k : Nat)
  /-- `pred()` threw at evaluation `k`, after `k` waits; the exception
  propagates out of the function ([thread.condition.condvar]/15). -/
  | threw (k : Nat)
  /-- Neither happened within the fuel bound. -/
  | diverged
  deriving Repr, DecidableEq

/-- [thread.condition.condvar]/13: `while (!pred()) wait(lock);` where the
predicate may throw. -/
def waitPredExn (fuel : Nat) (pred : Nat → PredEvaluation) : WaitPredOutcome :=
  go 0 fuel
where
  /-- `k` evaluations so far, `n` iterations left. -/
  go : Nat → Nat → WaitPredOutcome
    | k, 0 =>
        match pred k with
        | some true => .returned k
        | some false => .diverged
        | none => .threw k
    | k, n + 1 =>
        match pred k with
        | some true => .returned k
        | some false => go (k + 1) n
        | none => .threw k
  termination_by _ n => n
  decreasing_by simp_wf

/-- The evaluation `k` of a predicate that returns `b` up to `k` and throws at `k`. -/
def PredEvaluation.throwAt (k : Nat) (b : Bool) : Nat → PredEvaluation :=
  fun m => if m < k then some b else none

/-- [thread.condition.condvar]/15: the exception that propagates from
`wait(lock, pred)` is the one thrown by `pred()` at the `k`-th evaluation,
after `k` evaluations that returned `false`, i.e. after `k` complete waits. -/
theorem waitPredExn_go_threw (pred : Nat → PredEvaluation) (fuel k₀ : Nat) {k : Nat}
    (h : waitPredExn.go pred k₀ fuel = .threw k) :
    pred k = none ∧ ∀ m, k₀ ≤ m → m < k → pred m = some false := by
  induction fuel generalizing k₀ with
  | zero =>
      cases hk : pred k₀ with
      | none =>
          simp only [waitPredExn.go, hk] at h
          simp only [WaitPredOutcome.threw.injEq] at h
          subst h
          exact ⟨hk, fun m hm hlt => absurd hlt (Nat.not_lt.mpr hm)⟩
      | some b =>
          cases b <;> simp only [waitPredExn.go, hk] at h <;> exact WaitPredOutcome.noConfusion h
  | succ n ih =>
      cases hk : pred k₀ with
      | none =>
          simp only [waitPredExn.go, hk] at h
          simp only [WaitPredOutcome.threw.injEq] at h
          subst h
          exact ⟨hk, fun m hm hlt => absurd hlt (Nat.not_lt.mpr hm)⟩
      | some b =>
          cases b with
          | true =>
              simp only [waitPredExn.go, hk] at h
              exact WaitPredOutcome.noConfusion h
          | false =>
              simp only [waitPredExn.go, hk] at h
              obtain ⟨h1, h2⟩ := ih (k₀ + 1) h
              refine ⟨h1, fun m hm hlt => ?_⟩
              rcases Nat.eq_or_lt_of_le hm with heq | hlt'
              · subst heq
                exact hk
              · exact h2 m (by omega) hlt

/-- [thread.condition.condvar]/15: the exception that propagates from
`wait(lock, pred)` is the one thrown by `pred()`, after `k` complete waits. -/
theorem waitPredExn_threw (fuel : Nat) (pred : Nat → PredEvaluation) {k : Nat}
    (h : waitPredExn fuel pred = .threw k) : pred k = none ∧ ∀ m < k, pred m = some false :=
  ⟨(waitPredExn_go_threw pred fuel 0 (by simpa [waitPredExn] using h)).1,
    fun m hm => (waitPredExn_go_threw pred fuel 0 (by simpa [waitPredExn] using h)).2 m (Nat.zero_le m) hm⟩

/-- If `pred()` throws at evaluation `k` and returned `false` before, the
exception propagates after exactly `k` waits. -/
theorem waitPredExn_go_throws (fuel k : Nat) (hk : k ≤ fuel) :
    waitPredExn.go (PredEvaluation.throwAt k false) k fuel = .threw k := by
  induction fuel generalizing k with
  | zero => simp [waitPredExn.go, PredEvaluation.throwAt]
  | succ n ih => simp [waitPredExn.go, PredEvaluation.throwAt]

/-- The function returns when `pred()` evaluates to `true`; earlier evaluations
were all `false`. -/
theorem waitPredExn_go_returned (pred : Nat → PredEvaluation) (fuel k₀ : Nat) {k : Nat}
    (h : waitPredExn.go pred k₀ fuel = .returned k) :
    pred k = some true ∧ ∀ m, k₀ ≤ m → m < k → pred m = some false := by
  induction fuel generalizing k₀ with
  | zero =>
      cases hk : pred k₀ with
      | none => simp only [waitPredExn.go, hk] at h; exact WaitPredOutcome.noConfusion h
      | some b =>
          cases b <;> simp only [waitPredExn.go, hk] at h
          · exact WaitPredOutcome.noConfusion h
          · simp only [WaitPredOutcome.returned.injEq] at h
            exact ⟨by rw [← h]; exact hk, fun m hm hlt => by
              rw [h] at hm
              exact absurd hlt (Nat.not_lt.mpr hm)⟩
  | succ n ih =>
      cases hk : pred k₀ with
      | none => simp only [waitPredExn.go, hk] at h; exact WaitPredOutcome.noConfusion h
      | some b =>
          cases b with
          | false =>
              simp only [waitPredExn.go, hk] at h
              obtain ⟨h1, h2⟩ := ih (k₀ + 1) h
              refine ⟨h1, fun m hm hlt => ?_⟩
              rcases Nat.eq_or_lt_of_le hm with heq | _
              · subst heq
                exact hk
              · exact h2 m (by omega) hlt
          | true =>
              simp only [waitPredExn.go, hk] at h
              simp only [WaitPredOutcome.returned.injEq] at h
              exact ⟨by rw [← h]; exact hk, fun m hm hlt => by
                rw [h] at hm
                exact absurd hlt (Nat.not_lt.mpr hm)⟩

/-- [thread.condition.condvar]/13: the function returns when `pred()` evaluates
to `true`; earlier evaluations were all `false`. -/
theorem waitPredExn_returned (fuel : Nat) (pred : Nat → PredEvaluation) {k : Nat}
    (h : waitPredExn fuel pred = .returned k) : pred k = some true ∧ ∀ m < k, pred m = some false :=
  ⟨(waitPredExn_go_returned pred fuel 0 (by simpa [waitPredExn] using h)).1,
    fun m hm => (waitPredExn_go_returned pred fuel 0 (by simpa [waitPredExn] using h)).2 m (Nat.zero_le m) hm⟩

/-- The outcome of the untyped loop as a typed outcome. -/
def WaitPredOutcome.ofOption : Option Nat → WaitPredOutcome
  | some k => .returned k
  | none => .diverged

/-- A predicate that never throws is the predicate `waitPred` knows: the
typed model agrees with the untyped loop. -/
theorem waitPredExn_go_noThrow (pred : Nat → Bool) (fuel k : Nat) :
    waitPredExn.go (fun n => some (pred n)) k fuel = WaitPredOutcome.ofOption (waitPred.go pred k fuel) := by
  induction fuel generalizing k with
  | zero =>
      simp only [waitPredExn.go, waitPred.go]
      cases hb : pred k <;> simp [hb, WaitPredOutcome.ofOption]
  | succ n ih =>
      simp only [waitPredExn.go, waitPred.go]
      cases hb : pred k <;> simp [hb, WaitPredOutcome.ofOption, ih]

/-- A predicate that never throws: `waitPredExn` agrees with `waitPred`. -/
theorem waitPredExn_noThrow (fuel : Nat) (pred : Nat → Bool) :
    waitPredExn fuel (fun k => some (pred k)) = WaitPredOutcome.ofOption (waitPred fuel pred) :=
  waitPredExn_go_noThrow pred fuel 0

#guard waitPredExn 10 (PredEvaluation.throwAt 2 false) = .threw 2
#guard waitPredExn 1 (PredEvaluation.throwAt 2 false) = .diverged
#guard waitPredExn 10 (fun k => if k < 3 then some false else some true) = .returned 3

/-- A chain of `k` complete waits by thread `t`, each with the effects of
[thread.condition.condvar]/10 (so each ends with the reacquisition of the
lock). -/
inductive WaitChain (t : ThreadId) : CondVarSys → Nat → CondVarSys → Prop where
  /-- No wait. -/
  | nil (s : CondVarSys) : WaitChain t s 0 s
  /-- One wait followed by a chain. -/
  | cons (s s' : CondVarSys) (k : Nat) (u : CondVarSys) (h : CondVarWaitEffects t s s')
      (rest : WaitChain t s' k u) : WaitChain t s (k + 1) u

/-- [thread.condition.condvar]/9, /14, /17, /26 (and /13–15): the
postcondition `lock.owns_lock()` is `true` and `lock.mutex()` is locked by the
calling thread holds after every complete wait, in particular when the
exception thrown by `pred()` propagates out of `wait(lock, pred)`: the
predicate is evaluated with the lock held, after the reacquisition. -/
theorem WaitChain.postcondition {t : ThreadId} {s u : CondVarSys} {k : Nat}
    (h : WaitChain t s k u) (h0 : CondVarWaitPostcondition t s) : CondVarWaitPostcondition t u := by
  induction h with
  | nil s => exact h0
  | cons s s' k u hw rest ih => exact ih (CondVarWaitEffects.postcondition _ hw)

/-- [thread.condition.condvar]/15: when `pred()` throws at evaluation `k`, the
function exits through that exception after `k` complete waits, so the lock
is held when the exception propagates. -/
theorem waitPredExn_threw_postcondition (fuel : Nat) (pred : Nat → PredEvaluation) {k : Nat}
    (h : waitPredExn fuel pred = .threw k) {t : ThreadId} {s u : CondVarSys}
    (hc : WaitChain t s k u) (h0 : CondVarWaitPostcondition t s) :
    pred k = none ∧ CondVarWaitPostcondition t u :=
  ⟨(waitPredExn_threw fuel pred h).1, hc.postcondition h0⟩

/-- [thread.condition.condvar]/27: `wait_until(lock, abs_time, pred)` throws
timeout-related exceptions or any exception thrown by `pred`. -/
inductive WaitUntilPredOutcome where
  /-- `pred()` was `true` at evaluation `k`, after `k` timed waits. -/
  | returned (k : Nat)
  /-- `pred()` threw at evaluation `k`. -/
  | threwPred (k : Nat)
  /-- The `k`-th timed wait threw a timeout-related exception. -/
  | threwTimeoutRelated (k : Nat)
  /-- Returned `pred()` after the `k`-th wait timed out. -/
  | returnedAfterTimeout (k : Nat)
  /-- Neither happened within the fuel bound. -/
  | diverged
  deriving Repr, DecidableEq

/-- [thread.condition.condvar]/25: `while (!pred()) if (wait_until(lock,
abs_time) == cv_status::timeout) return pred(); return true;` with exceptions:
`pred : Nat → PredEvaluation`, `waitUntil : Nat → Option CVStatus` (`none`: the
timed wait threw a timeout-related exception). -/
def waitUntilPredExn (fuel : Nat) (pred : Nat → PredEvaluation)
    (waitUntil : Nat → Option CVStatus) : WaitUntilPredOutcome :=
  go 0 fuel
where
  /-- `k` evaluations so far, `n` iterations left. -/
  go : Nat → Nat → WaitUntilPredOutcome
    | k, 0 =>
        match pred k with
        | some true => .returned k
        | some false => .diverged
        | none => .threwPred k
    | k, n + 1 =>
        match pred k with
        | some true => .returned k
        | some false =>
            match waitUntil k with
            | some CVStatus.timeout => match pred (k + 1) with
              | some _ => .returnedAfterTimeout (k + 1)
              | none => .threwPred (k + 1)
            | some CVStatus.no_timeout => go (k + 1) n
            | none => .threwTimeoutRelated k
        | none => .threwPred k
  termination_by _ n => n
  decreasing_by simp_wf

/-- [thread.condition.condvar]/27: the exception that propagates from
`wait_until(lock, abs_time, pred)` is either thrown by `pred()` or is a
timeout-related exception of a timed wait, and it is thrown after `k`
evaluations of `pred()` that returned `false`; every wait but possibly the
last one returned without a timeout. -/
theorem waitUntilPredExn_go_threw (pred : Nat → PredEvaluation) (waitUntil : Nat → Option CVStatus)
    (fuel k₀ : Nat) {k : Nat}
    (h : waitUntilPredExn.go pred waitUntil k₀ fuel = .threwPred k ∨
      waitUntilPredExn.go pred waitUntil k₀ fuel = .threwTimeoutRelated k) :
    (∀ m, k₀ ≤ m → m < k → pred m = some false) ∧
      (∀ m, k₀ ≤ m → m + 1 < k → waitUntil m = some CVStatus.no_timeout) ∧
      (pred k = none ∨ waitUntil k = none) := by
  induction fuel generalizing k₀ with
  | zero =>
      cases hk : pred k₀ with
      | none =>
          simp only [waitUntilPredExn.go, hk] at h
          rcases h with h | h
          · simp only [WaitUntilPredOutcome.threwPred.injEq] at h
            subst h
            exact ⟨fun m hm hlt => absurd hlt (Nat.not_lt.mpr hm), fun m hm hlt => absurd hlt (Nat.not_lt.mpr (by omega : k₀ ≤ m + 1)), Or.inl hk⟩
          · exact WaitUntilPredOutcome.noConfusion h
      | some b =>
          cases b <;> simp only [waitUntilPredExn.go, hk] at h <;> rcases h with h | h <;> exact WaitUntilPredOutcome.noConfusion h
  | succ n ih =>
      cases hk : pred k₀ with
      | none =>
          simp only [waitUntilPredExn.go, hk] at h
          rcases h with h | h
          · simp only [WaitUntilPredOutcome.threwPred.injEq] at h
            subst h
            exact ⟨fun m hm hlt => absurd hlt (Nat.not_lt.mpr hm), fun m hm hlt => absurd hlt (Nat.not_lt.mpr (by omega : k₀ ≤ m + 1)), Or.inl hk⟩
          · exact WaitUntilPredOutcome.noConfusion h
      | some b =>
          cases b with
          | true =>
              simp only [waitUntilPredExn.go, hk] at h
              rcases h with h | h <;> exact WaitUntilPredOutcome.noConfusion h
          | false =>
              cases hw : waitUntil k₀ with
              | none =>
                  simp only [waitUntilPredExn.go, hk, hw] at h
                  rcases h with h | h
                  · rcases h with h | h <;> exact WaitUntilPredOutcome.noConfusion h
                  · simp only [WaitUntilPredOutcome.threwTimeoutRelated.injEq] at h
                    subst h
                    exact ⟨fun m hm hlt => absurd hlt (Nat.not_lt.mpr hm), fun m hm hlt => absurd hlt (Nat.not_lt.mpr (by omega : k₀ ≤ m + 1)), Or.inr hw⟩
              | some st =>
                  cases st with
                  | timeout =>
                      simp only [waitUntilPredExn.go, hk, hw] at h
                      cases hk1 : pred (k₀ + 1) with
                      | none =>
                          simp only [hk1] at h
                          rcases h with h | h
                          · simp only [WaitUntilPredOutcome.threwPred.injEq] at h
                            subst h
                            refine ⟨fun m hm hlt => ?_, fun m hm hlt => ?_, Or.inl hk1⟩
                            · rcases Nat.eq_or_lt_of_le hm with heq | _
                              · rw [← heq]
                                exact hk
                              · exact absurd hlt (Nat.not_lt.mpr (by omega : k₀ + 1 ≤ m))
                            · exact absurd hlt (Nat.not_lt.mpr (by omega : k₀ + 1 ≤ m + 1))
                          · exact WaitUntilPredOutcome.noConfusion h
                      | some b1 =>
                          simp only [hk1] at h
                          rcases h with h | h <;> exact WaitUntilPredOutcome.noConfusion h
                  | no_timeout =>
                      simp only [waitUntilPredExn.go, hk, hw] at h
                      obtain ⟨h1, h2, h3⟩ := ih (k₀ + 1) h
                      refine ⟨fun m hm hlt => ?_, fun m hm hlt => ?_, h3⟩
                      · rcases Nat.eq_or_lt_of_le hm with heq | _
                        · subst heq
                          exact hk
                        · exact h1 m (by omega : k₀ + 1 ≤ m) hlt
                      · rcases Nat.eq_or_lt_of_le hm with heq | _
                        · subst heq
                          exact hw
                        · exact h2 m (by omega : k₀ + 1 ≤ m) hlt

/-- [thread.condition.condvar]/27: the exception that propagates from
`wait_until(lock, abs_time, pred)` is thrown by `pred()` or is a
timeout-related exception, after `k` evaluations of `pred()` that returned
`false` and `k` timed waits that did not time out. -/
theorem waitUntilPredExn_threw (fuel : Nat) (pred : Nat → PredEvaluation)
    (waitUntil : Nat → Option CVStatus) {k : Nat}
    (h : waitUntilPredExn fuel pred waitUntil = .threwPred k ∨
      waitUntilPredExn fuel pred waitUntil = .threwTimeoutRelated k) :
    (∀ m < k, pred m = some false) ∧ (∀ m, m + 1 < k → waitUntil m = some CVStatus.no_timeout) ∧
      (pred k = none ∨ waitUntil k = none) :=
  let r := waitUntilPredExn_go_threw pred waitUntil fuel 0 (by simpa [waitUntilPredExn] using h)
  ⟨fun m hm => r.1 m (Nat.zero_le m) hm, fun m hm => r.2.1 m (Nat.zero_le m) hm, r.2.2⟩

#guard waitUntilPredExn 10 (fun _ => some false) (fun _ => none) = .threwTimeoutRelated 0
#guard waitUntilPredExn 10 (PredEvaluation.throwAt 2 false) (fun _ => some CVStatus.no_timeout) = .threwPred 2
#guard waitUntilPredExn 10 (fun _ => some false) (fun _ => some CVStatus.timeout) = .returnedAfterTimeout 1

/-! ## The `terminate()` remarks ([thread.condition.condvar]/12, /19, /31) -/

variable {L : Type} [BL : BasicLockable L]

/-- The reacquisition of the lock ([thread.condition.general]/3, part 3) as an
oracle: `lock.lock()` either returns a lock state or throws. -/
def RelockOracle (L : Type) := L → Option L

/-- A relock oracle is sound when every lock state it returns is owned by the
reacquiring thread ([thread.req.lockable.basic]/2.1). -/
def RelockOracle.Sound (relock : RelockOracle L) (t : ThreadId) : Prop :=
  ∀ l l', relock l = some l' → BL.owns l' t = true

/-- How a wait ends for the calling thread. -/
inductive WaitExitOutcome (L : Type) where
  /-- The lock was reacquired: the wait returns. -/
  | returned (lock : L)
  /-- `lock.lock()` threw, the postcondition cannot be met and `terminate()`
  is invoked ([thread.condition.condvar]/12). -/
  | terminated
  deriving Repr

/-- [thread.condition.general]/3, [thread.condition.condvar]/12: a wait of
thread `t` from a state in which `t` owns the lock: parts 1 and 2 (release,
unblock for whatever reason), then part 3 either reacquires the lock or
throws; in the latter case the function fails to meet the postcondition and
`terminate()` is invoked. -/
def waitExit (relock : RelockOracle L) (t : ThreadId) (s : CondSys L) : WaitExitOutcome L :=
  match relock (BL.unlock t s.lock) with
  | some l => .returned l
  | none => .terminated

/-- The lock state a returning wait has reacquired. -/
theorem waitExit_relock_eq (relock : RelockOracle L) (t : ThreadId) (s : CondSys L)
    {l : L} (h : waitExit relock t s = .returned l) : relock (BL.unlock t s.lock) = some l := by
  cases hr : relock (BL.unlock t s.lock) with
  | none => simp [waitExit, hr] at h
  | some l' =>
      simp only [waitExit, hr, WaitExitOutcome.returned.injEq] at h
      exact congrArg some h

/-- [thread.condition.condvar]/11: when the wait returns, the postcondition
holds: the lock is owned by the calling thread (and the thread is no longer
blocked, by the unblocking of part 2). -/
theorem waitExit_returned_postcondition (relock : RelockOracle L) (t : ThreadId)
    (hs : relock.Sound t) (s : CondSys L) {l : L} (h : waitExit relock t s = .returned l) :
    BL.owns l t = true ∧ t ∉ ((s.cv.enter t).unblock t).blocked :=
  ⟨hs _ _ (waitExit_relock_eq relock t s h), CondVarState.blocked_unblock _ t⟩

/-- [thread.condition.condvar]/12: the wait terminates iff the reacquisition
of the lock threw, which is the only way noted in which the postcondition can
fail; the function then does not return. -/
theorem waitExit_terminated_iff (relock : RelockOracle L) (t : ThreadId) (s : CondSys L) :
    waitExit relock t s = .terminated ↔ relock (BL.unlock t s.lock) = none := by
  cases hr : relock (BL.unlock t s.lock) <;> simp [waitExit, hr]

/-- [thread.condition.condvar]/12: a wait either returns with the lock owned
or terminates; in the latter case no lock state is returned. -/
theorem waitExit_returns_or_terminates (relock : RelockOracle L) (t : ThreadId) (s : CondSys L) :
    (∃ l, waitExit relock t s = .returned l) ∨ waitExit relock t s = .terminated := by
  simp only [waitExit]
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

/-- [thread.condition.condvar]/12 remark: `terminate()` is invoked exactly
when the postcondition fails, i.e. when the reacquisition of the mutex throws. -/
theorem waitExit_terminatesIfPostconditionFails (relock : RelockOracle L) (t : ThreadId)
    (hs : relock.Sound t) (s : CondSys L) :
    waitExit relock t s = .terminated ↔ ¬ ∃ l : L, BL.owns l t = true ∧
      waitExit relock t s = .returned l := by
  constructor
  · intro h
    intro ⟨l, _, hl⟩
    rw [h] at hl
    simp at hl
  · intro h
    rcases waitExit_returns_or_terminates relock t s with ⟨l, hl⟩ | hl
    · exact absurd ⟨l, (waitExit_returned_postcondition relock t hs s hl).1, hl⟩ h
    · exact hl

/-! ## `native_handle_type` ([thread.req.native]) -/

/-- [thread.req.native]/1: the presence and meaning of `native_handle_type`
and `native_handle()` are implementation-defined; here an explicit parameter
of the model of `condition_variable`. -/
structure CondVarNativeChoice (S : Type) where
  /-- Whether the members are present. -/
  present : Bool
  /-- `native_handle_type`. -/
  nativeHandleType : Type
  /-- `native_handle()`. -/
  nativeHandle : S → nativeHandleType

/-- [thread.req.native]/1 note: "Their names are specified to facilitate
portable compile-time detection": whether a specialization has the members. -/
def CondVarNativeChoice.hasNativeHandle (ch : CondVarNativeChoice S) : Bool := ch.present

/-- [thread.condition.condvar] synopsis, [thread.req.native]: `native_handle()`
gives access to the implementation detail; it has no effect on the
synchronisation state (the waiters and the lock state are untouched) and
returns the implementation-defined handle of the object's state. -/
def condvar_nativeHandle (ch : CondVarNativeChoice CondVarSys) :
    MemberSpec CondVarSys Unit ch.nativeHandleType where
  expects _ _ := True
  effects s _ s' r := s' = s ∧ r = ch.nativeHandle s
  ensures _ _ _ _ := True
  throws := .none

/-- `native_handle()` leaves the state unchanged: it introduces no
synchronization of its own, consistent with [thread.condition.general]/5. -/
theorem condvar_nativeHandle_effects (ch : CondVarNativeChoice CondVarSys) (s s' : CondVarSys)
    (r : ch.nativeHandleType) (h : (condvar_nativeHandle ch).effects s () s' r) :
    s' = s ∧ s'.cv.waiters = s.cv.waiters ∧ s'.lock = s.lock :=
  ⟨h.1, by rw [h.1], by rw [h.1]⟩

end CppStd.Threads.Part06
