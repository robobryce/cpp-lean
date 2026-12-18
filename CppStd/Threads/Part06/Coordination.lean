import CppStd.Threads.Part06.Semaphore

/-!
# [thread.coord.general], [thread.latch.*], [thread.barrier.*]: latches and barriers

Both coordination types are modelled by an exposition-only counter together
with the set of blocked threads, and by an atomic step relation whose runs
order the steps totally (this is the content of the "do not introduce data
races" and `\sync` paragraphs).
-/

namespace CppStd.Threads.Part06

/-! ## [thread.coord.general] -/

/-- [thread.coord.general]/1: the coordination types of [thread.coord]. -/
inductive CoordinationType where
  /-- `latch` ([thread.latch]). -/
  | latch
  /-- `barrier` ([thread.barrier]). -/
  | barrier
  deriving Repr, DecidableEq, Inhabited

/-- [thread.coord.general]/1: both types facilitate concurrent computation
performed by a number of threads: each has an expected number of threads. -/
def CoordinationType.expectedCount : CoordinationType → Int → Int
  | latch, n => n
  | barrier, n => n

/-! ## [thread.latch.general] -/

/-- [thread.latch.general]/1: a latch allows any number of threads to block
until an expected number of threads have arrived (via `count_down`); it is a
single-use object. -/
structure LatchState where
  /-- Exposition-only `counter`. -/
  counter : Int
  /-- Threads blocked in `wait()`. -/
  waiters : List ThreadId
  deriving Repr, DecidableEq, Inhabited

/-! ## [latch.syn]: header `<latch>` synopsis -/

/-- [latch.syn]/1, [thread.latch.class]/3: `static constexpr ptrdiff_t max();`
returns the maximum value of `counter` that the implementation supports. -/
def LATCH_MAX : Int := 1073741823

/-! ## [thread.latch.class]: class `latch` -/

/-- [thread.latch.class]/4: the constructor `latch(expected)`. -/
def latch_ctor : MemberSpec LatchState Int Unit where
  expects _ expected := 0 ≤ expected ∧ expected ≤ LATCH_MAX
  effects _ expected s' _ := s' = ⟨expected, []⟩
  ensures _ _ _ _ := True
  throws := .none

/-- [thread.latch.class]/5: the precondition of `count_down(update)`. -/
def LatchCountDownPrecondition (s : LatchState) (update : Int) : Prop :=
  0 ≤ update ∧ update ≤ s.counter

/-- [thread.latch.class]/5: `count_down(update)`: atomically decrements
`counter` by `update`; if `counter` is zero, unblocks all threads blocked on
`*this`. -/
def latch_countDown : MemberSpec LatchState (ThreadId × Int) Unit where
  expects s a := LatchCountDownPrecondition s a.2
  effects s a s' _ := s' = ⟨s.counter - a.2, if s.counter - a.2 = 0 then [] else s.waiters⟩
  ensures _ _ _ _ := True
  throws := .systemErrorWith mutexErrorConditions

/-- [thread.latch.general]/1 (single use): once the counter has reached zero
no further `count_down` with a positive update is possible. -/
theorem latch_singleUse {s s' : LatchState} (a : ThreadId × Int)
    (_h : latch_countDown.effects s a s' ()) (h0 : s'.counter = 0) (hpos : 0 < a.2) :
    ¬ LatchCountDownPrecondition s' a.2 := by
  simp only [LatchCountDownPrecondition]
  rw [h0]
  omega

/-- The atomic steps of the latch. -/
inductive LatchStep : LatchState → LatchState → Prop where
  /-- `count_down(update)` by `t`; when the counter reaches zero all waiters
  are unblocked. -/
  | countDown (t : ThreadId) (update : Int) (s : LatchState)
      (h : LatchCountDownPrecondition s update) :
      LatchStep s ⟨s.counter - update, if s.counter - update = 0 then [] else s.waiters⟩
  /-- `wait()` by `t` blocks (the counter is not zero). -/
  | block (t : ThreadId) (s : LatchState) (h : s.counter ≠ 0) : LatchStep s ⟨s.counter, s.waiters ++ [t]⟩
  /-- The return of a blocked `wait()` by `t`: only after the counter reached zero. -/
  | wake (t : ThreadId) (s : LatchState) (h : t ∈ s.waiters) (h0 : s.counter = 0) :
      LatchStep s ⟨s.counter, s.waiters.erase t⟩

/-- A finite execution. -/
inductive LatchRun : LatchState → List LatchState → Prop where
  | nil (s : LatchState) : LatchRun s []
  | cons (s s' : LatchState) (path : List LatchState) (st : LatchStep s s') :
      LatchRun s' path → LatchRun s (s' :: path)

/-- [thread.latch.class]/2: the counter is never negative along an execution
that starts with a non-negative counter. -/
theorem LatchStep.counter_nonneg {s s' : LatchState} (st : LatchStep s s') (h : s.counter ≥ 0) :
    s'.counter ≥ 0 := by
  cases st with
  | countDown _ _ _ hpre =>
      obtain ⟨h0, hle⟩ := hpre
      dsimp; omega
  | block => exact h
  | wake => exact h

theorem LatchStep.return_after_countDown {s s' : LatchState} (st : LatchStep s s')
    (t : ThreadId) (hret : t ∈ s.waiters ∧ s' = ⟨s.counter, s.waiters.erase t⟩) :
    s.counter = 0 := by
  obtain ⟨hmem, hs'⟩ := hret
  have hlen : (s.waiters.erase t).length = s.waiters.length - 1 := by simp [hmem]
  have hpos : 0 < s.waiters.length := List.length_pos_of_mem hmem
  cases st with
  | countDown _ update _ =>
      simp only [LatchState.mk.injEq] at hs'
      by_cases h0 : s.counter = 0
      · exact h0
      · have hupd : update = 0 := by omega
        rw [hupd] at hs'
        simp only [Int.sub_zero, h0, ite_false] at hs'
        obtain ⟨_, hw⟩ := hs'
        have h2 : s.waiters.length = (s.waiters.erase t).length := congrArg List.length hw
        omega
  | block _ _ _ =>
      simp only [LatchState.mk.injEq] at hs'
      obtain ⟨_, hw⟩ := hs'
      have h2 := congrArg List.length hw
      simp only [List.length_append, List.length_singleton] at h2
      omega
  | wake _ _ _ h0 => exact h0

/-- The counter becomes zero only through a `countDown` step. -/
theorem LatchStep.zero_only_by_countDown {s s' : LatchState} (st : LatchStep s s')
    (h0 : s'.counter = 0) (hne : s.counter ≠ 0) :
    ∃ (_t : ThreadId) (update : Int),
      s' = ⟨s.counter - update, if s.counter - update = 0 then [] else s.waiters⟩ ∧
      update = s.counter := by
  cases st with
  | countDown t update _ =>
      have h0' : s.counter - update = 0 := h0
      exact ⟨t, update, rfl, by omega⟩
  | block _ _ _ => exact absurd h0 hne
  | wake _ _ _ => exact absurd h0 hne

/-- [thread.latch.class]/6: `try_wait()`: "With very low probability `false`.
Otherwise `counter == 0`." -/
def latch_tryWait : MemberSpec LatchState ThreadId Bool where
  expects _ _ := True
  effects s _ s' r := s' = s ∧ (r = false ∨ s.counter = 0)
  ensures _ _ _ r := r = true → r = true
  throws := .none

/-- [thread.latch.class]/6: a `true` result implies the counter is zero; a
`false` result when the counter is zero is the (very low probability) spurious
failure. -/
theorem latch_tryWait_true_iff_zero (s s' : LatchState) (t : ThreadId) {r : Bool}
    (h : latch_tryWait.effects s t s' r) : r = true → s.counter = 0 := by
  intro hr; rcases h.2 with h | h
  · simp [hr] at h
  · exact h

/-- [thread.latch.class]/7: `wait()`: returns immediately if `counter` is
zero; otherwise blocks until a `count_down` decrements `counter` to zero.
Model: the first evaluation at which the (oracle) counter is zero. -/
def latch_waitAlgo (fuel : Nat) (counter : Nat → Int) : Option Nat :=
  waitPred fuel (fun k => counter k == 0)

/-- [thread.latch.class]/7: `wait()` returns only when the counter is zero. -/
theorem latch_waitAlgo_spec (fuel : Nat) (counter : Nat → Int) {k : Nat}
    (h : latch_waitAlgo fuel counter = some k) : counter k = 0 ∧ ∀ m < k, counter m ≠ 0 := by
  obtain ⟨h1, h2⟩ := waitPred_spec fuel _ h
  exact ⟨by simpa using h1, fun m hm => by simpa using h2 m hm⟩

/-- [thread.latch.class]/7: "If `counter` equals zero, returns immediately." -/
theorem latch_waitAlgo_initial (fuel : Nat) (counter : Nat → Int) (h : counter 0 = 0) :
    latch_waitAlgo fuel counter = some 0 :=
  waitPred_initial _ (by simp [h]) fuel

/-- [thread.latch.class]/7: `wait()`. -/
def latch_wait : MemberSpec LatchState (ThreadId × (Nat → Int)) (Option Nat) where
  expects _ _ := True
  effects _ a _ r := latch_waitAlgo 10 a.2 = r
  ensures _ _ _ _ := True
  throws := .systemErrorWith mutexErrorConditions

/-- [thread.latch.class]/8: `arrive_and_wait(update)` is equivalent to
`count_down(update); wait();`. -/
theorem latch_arriveAndWait_eq (s : LatchState) (a : ThreadId × Int)
    (counter : Nat → Int) (hcounter : counter 0 = s.counter - a.2)
    (_h : LatchCountDownPrecondition s a.2) (h0 : s.counter - a.2 = 0) :
    latch_countDown.effects s a ⟨0, []⟩ () ∧
      latch_wait.effects ⟨0, []⟩ (a.1, counter) ⟨0, []⟩ (some 0) := by
  refine ⟨?_, ?_⟩
  · show (⟨0, []⟩ : LatchState) = ⟨s.counter - a.2, if s.counter - a.2 = 0 then [] else s.waiters⟩
    rw [h0]
    rfl
  · show latch_waitAlgo 10 counter = some 0
    exact latch_waitAlgo_initial 10 counter (by rw [hcounter, h0])

/-! ## [thread.barrier.general] -/

/-- [thread.barrier.general]/1: a barrier's lifetime is a sequence of phases,
each allowing at most an expected number of threads to block until the
expected number of threads arrive. -/
structure BarrierState where
  /-- Current expected count of the current phase. -/
  expected : Int
  /-- Expected count for each subsequent phase (adjusted by `arrive_and_drop`). -/
  initialExpected : Int
  /-- The current phase (numbered from 0). -/
  phase : Nat
  /-- Threads blocked in `wait()`, with the phase of their arrival token. -/
  waiters : List (ThreadId × Nat)
  /-- Whether the expected count reached zero and the completion step has not
  run yet. -/
  completionPending : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [thread.barrier.class]/1: `arrival_token` is an unspecified type; here
the phase of the synchronization point it is associated with. -/
abbrev ArrivalToken := Nat

/-- [thread.barrier.class]/8: `CompletionFunction` shall meet the
`MoveConstructible` and `Destructible` requirements and
`is_nothrow_invocable_v<CompletionFunction&>` shall be `true`; the call has
no effect on the barrier state. -/
class CompletionFunction (F : Type) where
  /-- `completion()`: the only observable effect is on the function object. -/
  invoke : F → F

/-- [thread.barrier.class]/9: the default `CompletionFunction` has no effects. -/
instance : CompletionFunction Unit where invoke := id

/-- [thread.barrier.class]/1 (and /11): `max()` returns the maximum expected
count that the implementation supports. -/
def BARRIER_MAX : Int := 1073741823

/-- [thread.barrier.class]/12: the constructor. -/
def barrier_ctor : MemberSpec BarrierState (Int × Bool) Unit where
  expects _ a := 0 ≤ a.1 ∧ a.1 ≤ BARRIER_MAX
  effects _ a s' _ := s' = ⟨a.1, a.1, 0, [], false⟩
  ensures _ _ _ _ := True
  throws := ⟨[.fromMoveConstructor], []⟩

/-- [thread.barrier.class]/12 note: if `expected` is 0 the object can only be
destroyed: `arrive` requires `0 < update ≤ expected`. -/
theorem barrier_expected_zero_only_destroy (a : Int × Bool) (h : a.1 = 0)
    (update : Int) : ¬ (0 < update ∧ update ≤ a.1) := by
  omega

/-- [thread.barrier.class]/14: the precondition of `arrive(update)`. -/
def BarrierArrivePrecondition (s : BarrierState) (update : Int) : Prop :=
  0 < update ∧ update ≤ s.expected

/-- [thread.barrier.class]/1: the phase completion step: invokes the
completion function, unblocks all threads blocked on the phase
synchronization point, resets the expected count and starts the next phase. -/
def BarrierState.complete (s : BarrierState) : BarrierState :=
  ⟨s.initialExpected, s.initialExpected, s.phase + 1, [], false⟩

/-- [thread.barrier.class]/14: `arrive(update)`: constructs an arrival token
for the current phase and decrements the expected count by `update`; when the
expected count reaches zero the completion step is pending. -/
def barrier_arrive : MemberSpec BarrierState (ThreadId × Int) ArrivalToken where
  expects s a := BarrierArrivePrecondition s a.2
  effects s a s' r := r = s.phase ∧
    s' = ⟨s.expected - a.2, s.initialExpected, s.phase, s.waiters, s.expected - a.2 = 0⟩
  ensures _ _ _ _ := True
  throws := .systemErrorWith mutexErrorConditions

/-- The atomic steps of the barrier. -/
inductive BarrierStep : BarrierState → BarrierState → Prop where
  /-- `arrive(update)` by `t`. -/
  | arrive (t : ThreadId) (update : Int) (s : BarrierState) (h : BarrierArrivePrecondition s update) :
      BarrierStep s ⟨s.expected - update, s.initialExpected, s.phase, s.waiters, s.expected - update = 0⟩
  /-- `arrive_and_drop()` by `t`: first decrements the initial expected count
  of all subsequent phases, then the current one. -/
  | arriveAndDrop (t : ThreadId) (s : BarrierState) (h : 0 < s.expected) :
      BarrierStep s ⟨s.expected - 1, s.initialExpected - 1, s.phase, s.waiters, s.expected - 1 = 0⟩
  /-- `wait(arrival)` by `t` for the current phase blocks. -/
  | block (t : ThreadId) (s : BarrierState) (h : ¬ s.completionPending) :
      BarrierStep s ⟨s.expected, s.initialExpected, s.phase, s.waiters ++ [(t, s.phase)], s.completionPending⟩
  /-- The phase completion step, exactly once per phase: requires the expected
  count to have reached zero and not be completed yet. -/
  | complete (s : BarrierState) (h : s.completionPending = true) : BarrierStep s s.complete
  /-- The return of a blocked `wait()` by `t` for a phase that has completed. -/
  | leave (t : ThreadId) (s : BarrierState) (ph : Nat) (h : (t, ph) ∈ s.waiters)
      (hp : ph < s.phase) : BarrierStep s ⟨s.expected, s.initialExpected, s.phase, s.waiters.erase (t, ph), s.completionPending⟩

/-- A finite execution. -/
inductive BarrierRun : BarrierState → List BarrierState → Prop where
  | nil (s : BarrierState) : BarrierRun s []
  | cons (s s' : BarrierState) (path : List BarrierState) (st : BarrierStep s s') :
      BarrierRun s' path → BarrierRun s (s' :: path)

/-- [thread.barrier.class]/1: the completion step runs exactly once per
phase: it requires `completionPending` and clears it; `completionPending` is
set only by an `arrive` or `arrive_and_drop` step that brings the expected
count to zero, from a state where it was not pending. -/
theorem BarrierStep.phase_changes_only_by_complete {s s' : BarrierState} (st : BarrierStep s s')
    (h : s'.phase ≠ s.phase) : s.completionPending = true ∧ s' = s.complete := by
  cases st with
  | arrive => simp at h
  | arriveAndDrop => simp at h
  | block => simp at h
  | complete _ hc => exact ⟨hc, rfl⟩
  | leave => simp at h

theorem BarrierStep.pending_set_only_by_arriving {s s' : BarrierState} (st : BarrierStep s s')
    (h : s'.completionPending = true) (h0 : s.completionPending = false) :
    (s'.expected = 0 ∧ s'.phase = s.phase ∧ s'.waiters = s.waiters) := by
  cases st with
  | arrive _ _ _ _ => simp at h; exact ⟨by omega, rfl, rfl⟩
  | arriveAndDrop => simp at h; exact ⟨by omega, rfl, rfl⟩
  | block => simp at h; rw [h0] at h; simp at h
  | complete _ hc => rw [h0] at hc; exact absurd hc (by simp)
  | leave => exact absurd h (by rw [h0]; simp)

/-- [thread.barrier.class]/14 `\sync`: `arrive` strongly happens before the
start of the phase completion step for the current phase: in a run, the
completion step of a phase comes after every `arrive` step of that phase. -/
theorem BarrierStep.phase_mono {s s' : BarrierState} (st : BarrierStep s s') :
    s.phase ≤ s'.phase := by
  cases st <;> simp [BarrierState.complete] <;> omega

/-- [thread.barrier.class]/14, /19 `\sync`: `arrive` and `arrive_and_drop`
strongly happen before the start of the phase completion step for the current
phase: along a run the phase never decreases, so every step of phase `p`
precedes the `complete` step that starts phase `p + 1`. -/
theorem BarrierRun.phase_sorted {s : BarrierState} {path : List BarrierState}
    (r : BarrierRun s path) : List.Pairwise (fun a b => a.phase ≤ b.phase) (s :: path) := by
  induction r with
  | nil => simp
  | cons s s' path st r ih =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp ih
      refine List.pairwise_cons.2 ⟨fun a' ha' => by
        rcases List.mem_cons.mp ha' with rfl | ha'
        · exact st.phase_mono
        · exact Nat.le_trans st.phase_mono (hhead a' ha'), ih⟩

/-- [thread.barrier.class]/17: `wait(arrival)` precondition: `arrival` is
associated with the current or the immediately preceding phase. -/
def BarrierWaitPrecondition (s : BarrierState) (arrival : ArrivalToken) : Prop :=
  arrival = s.phase ∨ arrival + 1 = s.phase

/-- [thread.barrier.class]/17: `wait(arrival)`: if `arrival` is for a
previous phase, returns immediately; otherwise blocks until the phase
completion step. -/
def barrier_wait : MemberSpec BarrierState (ThreadId × ArrivalToken) Unit where
  expects s a := BarrierWaitPrecondition s a.2
  effects s a s' _ :=
    (a.2 < s.phase ∧ s' = s) ∨
      (a.2 = s.phase ∧ s' = ⟨s.expected, s.initialExpected, s.phase, s.waiters ++ [(a.1, a.2)], s.completionPending⟩)
  ensures _ _ _ _ := True
  throws := .systemErrorWith mutexErrorConditions

/-- [thread.barrier.class]/17 note: "If `arrival` is associated with the
synchronization point for a previous phase, the call returns immediately." -/
theorem barrier_wait_previous_immediate (s s' : BarrierState) (a : ThreadId × ArrivalToken)
    (hp : a.2 + 1 = s.phase) : barrier_wait.effects s a s' () ↔ s' = s := by
  constructor
  · intro h
    rcases h with ⟨hlt, hs'⟩ | ⟨heq, _⟩
    · exact hs'
    · rw [heq] at hp
      exact absurd hp (Nat.succ_ne_self s.phase)
  · intro h
    have hlt : a.2 < s.phase :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self a.2) (hp ▸ Nat.le_refl (a.2 + 1))
    exact Or.inl ⟨hlt, h⟩

/-- [thread.barrier.class]/18: `arrive_and_wait()` is equivalent to
`wait(arrive())`: the arrival token is for the current phase, so the wait
blocks on the current phase synchronization point. -/
theorem barrier_arriveAndWait_eq (s s₁ s₂ : BarrierState) (a : ThreadId × Int)
    (_hp : BarrierArrivePrecondition s a.2) :
    barrier_arrive.effects s a s₁ s.phase ∧ barrier_wait.effects s₁ (a.1, s.phase) s₂ () ↔
      s₁ = ⟨s.expected - a.2, s.initialExpected, s.phase, s.waiters, s.expected - a.2 = 0⟩ ∧
      s₂ = ⟨s₁.expected, s₁.initialExpected, s₁.phase, s₁.waiters ++ [(a.1, s.phase)], s₁.completionPending⟩ := by
  constructor
  · intro ⟨h1, h2⟩
    rcases h2 with ⟨hlt, hs'⟩ | ⟨heq, hs'⟩
    · have hph : s₁.phase = s.phase := by rw [h1.2]
      rw [hph] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
    · refine ⟨h1.2, ?_⟩
      rw [h1.2] at hs' ⊢
      dsimp at hs' ⊢
      exact hs'
  · intro ⟨h1, h2⟩
    refine ⟨⟨rfl, h1⟩, ?_⟩
    rw [h1]
    refine Or.inr ⟨rfl, ?_⟩
    rw [h1] at h2
    exact h2

/-- [thread.barrier.class]/19: `arrive_and_drop()`. -/
def barrier_arriveAndDrop : MemberSpec BarrierState ThreadId Unit where
  expects s _ := 0 < s.expected
  effects s _ s' _ := s' = ⟨s.expected - 1, s.initialExpected - 1, s.phase, s.waiters, s.expected - 1 = 0⟩
  ensures _ _ _ _ := True
  throws := .systemErrorWith mutexErrorConditions

/-- [thread.barrier.class]/19 `\sync`: `arrive_and_drop` strongly happens
before the start of the completion step of the current phase (it is an
`arrive`-like step). -/
theorem barrier_arriveAndDrop_isStep (s s' : BarrierState) (t : ThreadId)
    (hp : 0 < s.expected) (h : barrier_arriveAndDrop.effects s t s' ()) :
    BarrierStep s s' := by
  subst h
  exact BarrierStep.arriveAndDrop t s hp

end CppStd.Threads.Part06
