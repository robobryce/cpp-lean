import CppStd.Threads.Part06.Coordination

/-!
# [thread.barrier.class]/3: the phase completion step

The barrier phase of [thread.barrier.class]/3 as a transition system in which
the phase completion step has a beginning and an end: the implementation-defined
choice whether the step runs when no thread calls `wait`, the undefined
behaviour of calling members other than `wait` while the step is in progress,
and the sequencing of the end of the step before the returns it unblocks.
-/

namespace CppStd.Threads.Part06

/-- [thread.barrier.class]/3: the call during which a thread executes the
completion step: `arrive`, `arrive_and_drop` or `wait`. -/
inductive CompletionTrigger where
  /-- During a call to `arrive`. -/
  | inArrive
  /-- During a call to `arrive_and_drop`. -/
  | inArriveAndDrop
  /-- During a call to `wait`. -/
  | inWait
  deriving Repr, DecidableEq, Inhabited

/-- [thread.barrier.class]/3: the implementation-defined choice whether the
completion step executes if no thread calls `wait`. -/
structure BarrierImplDef where
  /-- Whether the completion step may execute (during the `arrive` or
  `arrive_and_drop` call that brings the expected count to zero) when no
  thread calls `wait`. -/
  completionWithoutWait : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [thread.barrier.class]/3: the completion step is executed during a call
to `arrive`, `arrive_and_drop` or `wait`; when the implementation does not run
it without a `wait`, only a call to `wait` can trigger it. -/
def BarrierImplDef.allows (impl : BarrierImplDef) (trig : CompletionTrigger) : Prop :=
  trig = CompletionTrigger.inWait ∨ impl.completionWithoutWait = true

/-- If the implementation does not complete without a `wait`, every trigger
is a `wait`. -/
theorem BarrierImplDef.allows_inWait {impl : BarrierImplDef} {trig : CompletionTrigger}
    (h : impl.allows trig) (hw : impl.completionWithoutWait = false) : trig = CompletionTrigger.inWait := by
  rcases h with h | h
  · exact h
  · rw [hw] at h
    exact absurd h (by simp)

/-- A barrier together with its completion function and whether the phase
completion step is in progress. -/
structure BarrierPhaseState (F : Type) where
  /-- The barrier state of [thread.barrier.class]. -/
  barrier : BarrierState
  /-- Exposition-only `completion`. -/
  completion : F
  /-- The phase completion step has started and not finished. -/
  completionInProgress : Bool
  deriving Repr

/-- [thread.barrier.class]/3: the atomic steps of a barrier phase. -/
inductive PhaseStep (impl : BarrierImplDef) [CompletionFunction F] :
    BarrierPhaseState F → BarrierPhaseState F → Prop where
  /-- `arrive(update)` by `t` (as `BarrierStep.arrive`); not possible while
  the completion step is in progress. -/
  | arrive (t : ThreadId) (update : Int) (s : BarrierPhaseState F)
      (h : BarrierArrivePrecondition s.barrier update) (hnp : ¬ s.completionInProgress) :
      PhaseStep impl s ⟨⟨s.barrier.expected - update, s.barrier.initialExpected, s.barrier.phase,
        s.barrier.waiters, s.barrier.expected - update = 0⟩, s.completion, false⟩
  /-- `arrive_and_drop()` by `t` (as `BarrierStep.arriveAndDrop`). -/
  | arriveAndDrop (t : ThreadId) (s : BarrierPhaseState F) (h : 0 < s.barrier.expected)
      (hnp : ¬ s.completionInProgress) :
      PhaseStep impl s ⟨⟨s.barrier.expected - 1, s.barrier.initialExpected - 1, s.barrier.phase,
        s.barrier.waiters, s.barrier.expected - 1 = 0⟩, s.completion, false⟩
  /-- `wait(arrival)` for the current phase blocks (as `BarrierStep.block`). -/
  | block (t : ThreadId) (s : BarrierPhaseState F) (h : ¬ s.barrier.completionPending)
      (hnp : ¬ s.completionInProgress) :
      PhaseStep impl s ⟨⟨s.barrier.expected, s.barrier.initialExpected, s.barrier.phase,
        s.barrier.waiters ++ [(t, s.barrier.phase)], s.barrier.completionPending⟩, s.completion, false⟩
  /-- The return of a blocked `wait()`: only for a phase that has completed. -/
  | leave (t : ThreadId) (s : BarrierPhaseState F) (ph : Nat) (h : (t, ph) ∈ s.barrier.waiters)
      (hp : ph < s.barrier.phase) (hnp : ¬ s.completionInProgress) :
      PhaseStep impl s ⟨⟨s.barrier.expected, s.barrier.initialExpected, s.barrier.phase,
        s.barrier.waiters.erase (t, ph), s.barrier.completionPending⟩, s.completion, false⟩
  /-- Start of the phase completion step ([thread.barrier.class]/3 item 2):
  exactly once after the expected count reached zero, during a call to
  `arrive`, `arrive_and_drop` or `wait`; invokes the completion function
  ([thread.barrier.class]/4 item 1). -/
  | beginCompletion (s : BarrierPhaseState F) (trig : CompletionTrigger)
      (h : s.barrier.completionPending = true) (hnp : ¬ s.completionInProgress)
      (ha : impl.allows trig) :
      PhaseStep impl s ⟨s.barrier, CompletionFunction.invoke s.completion, true⟩
  /-- End of the phase completion step: unblocks all threads blocked on the
  phase synchronization point, resets the expected count and starts the next
  phase ([thread.barrier.class]/3 item 3, /4). -/
  | endCompletion (s : BarrierPhaseState F) (h : s.completionInProgress = true) :
      PhaseStep impl s ⟨s.barrier.complete, s.completion, false⟩

/-- A finite execution. -/
inductive PhaseRun (impl : BarrierImplDef) [CompletionFunction F] :
    BarrierPhaseState F → List (BarrierPhaseState F) → Prop where
  /-- The empty execution. -/
  | nil (s : BarrierPhaseState F) : PhaseRun impl s []
  /-- One step followed by a further execution. -/
  | cons (s s' : BarrierPhaseState F) (path : List (BarrierPhaseState F))
      (st : PhaseStep impl s s') : PhaseRun impl s' path → PhaseRun impl s (s' :: path)

/-- Every atomic `BarrierStep` other than the (atomic) completion is a
`PhaseStep` when no completion step is in progress. -/
theorem PhaseStep.ofBarrierStep {impl : BarrierImplDef} [CompletionFunction F]
    {b b' : BarrierState} (st : BarrierStep b b') (h : b'.phase = b.phase) (f : F) :
    PhaseStep impl ⟨b, f, false⟩ ⟨b', f, false⟩ :=
  match st, h, f with
  | BarrierStep.arrive t update sb hp, _, f => PhaseStep.arrive t update ⟨sb, f, false⟩ hp (by simp)
  | BarrierStep.arriveAndDrop t sb hp, _, f => PhaseStep.arriveAndDrop t ⟨sb, f, false⟩ hp (by simp)
  | BarrierStep.block t sb hp, _, f => PhaseStep.block t ⟨sb, f, false⟩ hp (by simp)
  | BarrierStep.complete sb _, h, _ => absurd h (by simp [BarrierState.complete])
  | BarrierStep.leave t sb ph hp hlt, _, f => PhaseStep.leave t ⟨sb, f, false⟩ ph hp hlt (by simp)

/-- [thread.barrier.class]/3: the phase number increases by one exactly at the
end of the completion step, and at no other step. -/
theorem PhaseStep.phase_rel {impl : BarrierImplDef} [CompletionFunction F]
    {s s' : BarrierPhaseState F} (st : PhaseStep impl s s') :
    s'.barrier.phase = s.barrier.phase + (if s.completionInProgress then 1 else 0) := by
  cases st <;> simp_all [BarrierState.complete]

/-- [thread.barrier.class]/3 item 2: the completion step executes exactly once
per phase: it can only begin in a state with a pending completion, and while
it is in progress no other step is possible except its end. -/
theorem PhaseStep.only_end_while_inProgress {impl : BarrierImplDef} [CompletionFunction F]
    {s s' : BarrierPhaseState F} (st : PhaseStep impl s s') (h : s.completionInProgress = true) :
    s'.completionInProgress = false ∧ s'.barrier = s.barrier.complete := by
  cases st <;> simp_all

/-- A step that starts the completion step during a call to `wait`. -/
inductive PhaseStep.TriggeredInWait {impl : BarrierImplDef} [CompletionFunction F] :
    ∀ {s s' : BarrierPhaseState F}, PhaseStep impl s s' → Prop where
  /-- The step is a `wait`-triggered start of the completion step. -/
  | intro {s : BarrierPhaseState F} (h : s.barrier.completionPending = true)
      (hnp : ¬ s.completionInProgress) (ha : impl.allows CompletionTrigger.inWait) :
      PhaseStep.TriggeredInWait (PhaseStep.beginCompletion s CompletionTrigger.inWait h hnp ha)

/-- The reachable states satisfy: a pending completion means the expected count
has reached zero. -/
def BarrierPhaseState.PendingSound (s : BarrierPhaseState F) : Prop :=
  s.barrier.completionPending = true → s.barrier.expected = 0

/-- `PendingSound` is preserved by every step. -/
theorem PhaseStep.pendingSound {impl : BarrierImplDef} [CompletionFunction F]
    {s s' : BarrierPhaseState F} (st : PhaseStep impl s s') (h : s.PendingSound) : s'.PendingSound := by
  cases st
  case arrive => rename_i _ _ _ _ _; intro h'; simp at h'; exact h'
  case arriveAndDrop => rename_i _ _ _; intro h'; simp at h'; exact h'
  case block => intro h'; exact h h'
  case leave => intro h'; exact h h'
  case beginCompletion => intro h'; exact h h'
  case endCompletion => rename_i _ _; intro h'; simp [BarrierState.complete] at h'

/-- [thread.barrier.class]/3: the implementation-defined choice. If the
implementation does not execute the completion step without a `wait`, then a
step that is not a `wait`-triggered start of the completion step leaves a
pending phase untouched: the completion step does not execute. -/
theorem PhaseStep.noCompletionWithoutWait {impl : BarrierImplDef} [CompletionFunction F]
    {s s' : BarrierPhaseState F} (hw : impl.completionWithoutWait = false)
    (st : PhaseStep impl s s') (hnw : ¬ st.TriggeredInWait)
    (hs : s.PendingSound)
    (h : s.barrier.completionPending = true ∧ s.completionInProgress = false) :
    s'.barrier.completionPending = true ∧ s'.completionInProgress = false ∧
      s'.barrier.phase = s.barrier.phase := by
  cases st
  case arrive =>
      rename_i _ _ _ hp _
      have h0 : s.barrier.expected = 0 := hs h.1
      obtain ⟨hpos, hle⟩ := hp
      rw [h0] at hle
      omega
  case arriveAndDrop =>
      rename_i _ hp _
      have h0 : s.barrier.expected = 0 := hs h.1
      rw [h0] at hp
      exact absurd hp (by decide)
  case block =>
      rename_i _ hp _
      rw [h.1] at hp
      exact absurd hp (by simp)
  case leave => exact ⟨h.1, rfl, rfl⟩
  case beginCompletion =>
      rename_i _ trig h₁ hnp ha
      rcases h₁ with h₁ | h₁
      · subst h₁
        exact absurd (PhaseStep.TriggeredInWait.intro hnp ha (Or.inl rfl)) hnw
      · rw [hw] at h₁
        exact absurd h₁ (by simp)
  case endCompletion =>
      rename_i _ h'
      rw [h.2] at h'
      exact absurd h' (by simp)

theorem PhaseRun.noCompletionWithoutWait {impl : BarrierImplDef} [CompletionFunction F]
    (hw : impl.completionWithoutWait = false) {s : BarrierPhaseState F}
    {path : List (BarrierPhaseState F)} (h : PhaseRun impl s path)
    (hnw : ∀ a ∈ s :: path, ∀ b ∈ s :: path, ∀ st : PhaseStep impl a b, ¬ st.TriggeredInWait)
    (hs : s.PendingSound)
    (hp : s.barrier.completionPending = true ∧ s.completionInProgress = false) :
    ∀ s' ∈ s :: path, s'.barrier.completionPending = true ∧ s'.completionInProgress = false ∧
      s'.barrier.phase = s.barrier.phase := by
  revert hnw hs hp
  induction h with
  | nil s =>
      intro hnw hs hp s' hs'
      simp only [List.mem_singleton] at hs'
      subst hs'
      exact ⟨hp.1, hp.2, rfl⟩
  | cons a b path st _ ih =>
      intro hnw hs hp s' hs'
      have hstep := st.noCompletionWithoutWait hw (hnw a (by simp) b (by simp) st) hs hp
      rcases List.mem_cons.mp hs' with hs' | hs'
      · subst hs'
        exact ⟨hp.1, hp.2, rfl⟩
      · have htail : ∀ a' ∈ b :: path, ∀ b' ∈ b :: path, ∀ st' : PhaseStep impl a' b',
            ¬ st'.TriggeredInWait := by
          intro a' ha' b' hb' st'
          exact hnw a' (List.mem_cons_of_mem _ ha') b' (List.mem_cons_of_mem _ hb') st'
        have hr := ih htail (st.pendingSound hs) ⟨hstep.1, hstep.2.1⟩ s' hs'
        exact ⟨hr.1, hr.2.1, hstep.2.2 ▸ hr.2.2⟩

/-- [thread.barrier.class]/3: with the other choice the completion step may
run during the `arrive` call that brings the expected count to zero: a run
from a barrier with expected count 1 where a single `arrive()` completes the
phase without any `wait`. -/
theorem PhaseRun.completionWithoutWait (impl : BarrierImplDef) (hw : impl.completionWithoutWait = true)
    (f : F) [CompletionFunction F] :
    PhaseRun impl ⟨⟨1, 1, 0, [], false⟩, f, false⟩
      [⟨⟨0, 1, 0, [], true⟩, f, false⟩,
       ⟨⟨0, 1, 0, [], true⟩, CompletionFunction.invoke f, true⟩,
       ⟨⟨1, 1, 1, [], false⟩, CompletionFunction.invoke f, false⟩] := by
  refine PhaseRun.cons _ _ _ (PhaseStep.arrive 0 1 ⟨⟨1, 1, 0, [], false⟩, f, false⟩
    (show BarrierArrivePrecondition ⟨1, 1, 0, [], false⟩ 1 from ⟨by decide, by decide⟩) (by simp)) ?_
  refine PhaseRun.cons _ _ _ (PhaseStep.beginCompletion _ CompletionTrigger.inArrive rfl (by simp)
    (Or.inr hw)) ?_
  exact PhaseRun.cons _ _ _ (PhaseStep.endCompletion _ rfl) (PhaseRun.nil _)

/-! ## Members called during the completion step ([thread.barrier.class]/4) -/

/-- The member functions of `barrier`. -/
inductive BarrierMember where
  /-- The constructor. -/
  | ctor
  /-- The destructor. -/
  | dtor
  /-- `arrive`. -/
  | arrive
  /-- `wait`. -/
  | wait
  /-- `arrive_and_wait` (`wait(arrive())`, so it calls `arrive`). -/
  | arriveAndWait
  /-- `arrive_and_drop`. -/
  | arriveAndDrop
  deriving Repr, DecidableEq, Inhabited

/-- [thread.barrier.class]/4: the member functions "other than `wait`":
`arrive_and_wait` is `wait(arrive())` and therefore calls `arrive`. -/
def BarrierMember.isWait : BarrierMember → Bool
  | wait => true
  | ctor | dtor | arrive | arriveAndWait | arriveAndDrop => false

/-- [thread.barrier.class]/4: for specializations that do not have the default
value of the `CompletionFunction` template parameter, the behaviour of a
member other than `wait` called while the completion step is in progress is
undefined; with the default completion function it is defined, as is `wait`. -/
def BarrierMember.behavior (hasDefaultCompletion : Bool) (s : BarrierPhaseState F)
    (m : BarrierMember) : CppStd.BehaviorClass :=
  if s.completionInProgress = true then
    if m.isWait = true || hasDefaultCompletion = true then CppStd.BehaviorClass.defined
    else CppStd.BehaviorClass.undefined
  else CppStd.BehaviorClass.defined

/-- `wait` may be called while the completion step is in progress. -/
theorem BarrierMember.behavior_wait (hasDefaultCompletion : Bool) (s : BarrierPhaseState F)
    (h : s.completionInProgress = true) : BarrierMember.behavior hasDefaultCompletion s .wait = .defined := by
  unfold BarrierMember.behavior
  rw [h]
  simp [BarrierMember.isWait]

/-- With the default `CompletionFunction`, every member has defined behaviour
during the completion step. -/
theorem BarrierMember.behavior_defaultCompletion (s : BarrierPhaseState F)
    (m : BarrierMember) : BarrierMember.behavior true s m = .defined := by
  unfold BarrierMember.behavior
  split <;> simp [BarrierMember.isWait]

/-- [thread.barrier.class]/4: `arrive` during the completion step of a
non-default completion function is undefined behaviour. -/
theorem BarrierMember.behavior_arrive_undefined (s : BarrierPhaseState F)
    (h : s.completionInProgress = true) :
    BarrierMember.behavior false s .arrive = .undefined := by
  unfold BarrierMember.behavior
  rw [h]
  simp [BarrierMember.isWait]

/-- [thread.barrier.class]/4: `arrive_and_wait` calls `arrive`, so it is
"other than `wait`": undefined behaviour during the completion step of a
non-default completion function. -/
theorem BarrierMember.behavior_arriveAndWait_undefined (s : BarrierPhaseState F)
    (h : s.completionInProgress = true) :
    BarrierMember.behavior false s .arriveAndWait = .undefined := by
  unfold BarrierMember.behavior
  rw [h]
  simp [BarrierMember.isWait]

/-! ## Returns of unblocked calls ([thread.barrier.class]/4) -/

/-- Number of states of a list in which the completion step is in progress:
each such state is the source of exactly one end-of-completion step. -/
def phaseCountInProgress (l : List (BarrierPhaseState F)) : Nat :=
  (l.filter fun x => x.completionInProgress).length

theorem phaseCountInProgress_nil : phaseCountInProgress ([] : List (BarrierPhaseState F)) = 0 := rfl

theorem phaseCountInProgress_cons (a : BarrierPhaseState F) (l : List (BarrierPhaseState F)) :
    phaseCountInProgress (a :: l) =
      phaseCountInProgress l + (if a.completionInProgress then 1 else 0) := by
  simp only [phaseCountInProgress, List.filter_cons]
  cases a.completionInProgress <;> simp

theorem phaseCountInProgress_append_singleton (a : BarrierPhaseState F) (l : List (BarrierPhaseState F)) :
    phaseCountInProgress (l ++ [a]) =
      phaseCountInProgress l + (if a.completionInProgress then 1 else 0) := by
  induction l with
  | nil => rw [List.nil_append, phaseCountInProgress_cons, phaseCountInProgress_nil]
  | cons x xs ih => simp only [List.cons_append, phaseCountInProgress_cons, ih]; omega


/-- [thread.barrier.class]/3, /4: along a run, the phase number of a state is
the initial phase plus the number of completion steps that ended before it. -/
theorem PhaseRun.phase_prefix {impl : BarrierImplDef} [CompletionFunction F]
    {s : BarrierPhaseState F} {path : List (BarrierPhaseState F)} (h : PhaseRun impl s path)
    (pre rest : List (BarrierPhaseState F)) (s' : BarrierPhaseState F)
    (hsplit : s :: path = pre ++ s' :: rest) :
    s'.barrier.phase = s.barrier.phase + phaseCountInProgress pre := by
  induction h generalizing pre rest s' with
  | nil s =>
      cases pre with
      | nil =>
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hsplit
          obtain ⟨rfl, _⟩ := hsplit
          rw [phaseCountInProgress_nil, Nat.add_zero]
      | cons p₀ pre' =>
          have hl := congrArg List.length hsplit
          simp only [List.length_cons, List.length_append, List.length_nil] at hl
          cases pre' <;> omega
  | cons a b path st _ ih =>
      cases pre with
      | nil =>
          simp only [List.nil_append, List.cons.injEq, List.singleton_append] at hsplit
          obtain ⟨rfl, _, _⟩ := hsplit
          rfl
      | cons p₀ pre' =>
          simp only [List.cons_append, List.cons.injEq] at hsplit
          obtain ⟨rfl, hsplit⟩ := hsplit
          rw [ih pre' rest s' hsplit, st.phase_rel, phaseCountInProgress_cons]
          omega

/-- Two consecutive states in a run are joined by a step. -/
theorem PhaseRun.consecutive {impl : BarrierImplDef} [CompletionFunction F]
    {s : BarrierPhaseState F} {path : List (BarrierPhaseState F)} (h : PhaseRun impl s path)
    (a b : BarrierPhaseState F) (pre rest : List (BarrierPhaseState F))
    (hsplit : s :: path = pre ++ a :: b :: rest) : PhaseStep impl a b := by
  induction h generalizing pre rest with
  | nil s =>
      have hl := congrArg List.length hsplit
      simp only [List.length_cons, List.length_append, List.length_nil] at hl
      cases rest <;> omega
  | cons x y path st _ ih =>
      cases pre with
      | nil =>
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hsplit
          obtain ⟨rfl, rfl, _, _⟩ := hsplit
          exact st
      | cons p₀ pre' =>
          simp only [List.cons_append, List.cons.injEq] at hsplit
          obtain ⟨rfl, hsplit⟩ := hsplit
          exact ih pre' rest hsplit

/-- Reachable states: every blocked thread is blocked on a phase that has
already started (a thread blocks on the current phase). -/
def BarrierPhaseState.WaitersSound (s : BarrierPhaseState F) : Prop :=
  ∀ t ph, (t, ph) ∈ s.barrier.waiters → ph ≤ s.barrier.phase

/-- `WaitersSound` is preserved by every step. -/
theorem PhaseStep.waitersSound {impl : BarrierImplDef} [CompletionFunction F]
    {s s' : BarrierPhaseState F} (st : PhaseStep impl s s') (h : s.WaitersSound) : s'.WaitersSound := by
  cases st
  case arrive => intro t ph hm; exact h t ph hm
  case arriveAndDrop => intro t ph hm; exact h t ph hm
  case block =>
      rename_i _ t _ _
      intro t' ph' hm'
      rcases List.mem_append.mp hm' with hm' | hm'
      · exact h t' ph' hm'
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm'
        obtain ⟨rfl, rfl⟩ := hm'
        exact Nat.le_refl _
  case leave => intro t ph hm; exact h t ph (List.mem_of_mem_erase hm)
  case beginCompletion => intro t ph hm; exact h t ph hm
  case endCompletion => intro t ph hm; exact absurd hm (List.not_mem_nil)

/-- [thread.barrier.class]/4: a thread blocked on the phase synchronization
point of phase `ph` is unblocked only by the completion step of that phase:
after the step that removes it from the set of waiters the phase is strictly
greater than `ph`. -/
theorem PhaseStep.unblock_only_after_completion {impl : BarrierImplDef} [CompletionFunction F]
    {s s' : BarrierPhaseState F} (st : PhaseStep impl s s') (hsound : s.WaitersSound)
    (t : ThreadId) (ph : Nat)
    (hin : (t, ph) ∈ s.barrier.waiters) (hout : (t, ph) ∉ s'.barrier.waiters) :
    ph < s'.barrier.phase := by
  cases st
  case arrive => exact absurd hin hout
  case arriveAndDrop => exact absurd hin hout
  case block =>
      rename_i _ t _ _
      exact absurd (List.mem_append_left _ hin) hout
  case leave _ t' ph' hmem hlt _ =>
      by_cases heq : (t, ph) = (t', ph')
      · have hpp : ph = ph' := congrArg Prod.snd heq
        rw [hpp]
        exact hlt
      · exact absurd ((List.mem_erase_of_ne heq).mpr hin) hout
  case beginCompletion => exact absurd hin hout
  case endCompletion =>
      rename_i _ _ _
      simp only [BarrierState.complete, List.not_mem_nil] at hout
      show ph < s.barrier.phase + 1
      exact Nat.lt_succ_of_le (hsound t ph hin)

/-- `WaitersSound` holds in every state of a run whose initial state is sound. -/
theorem PhaseRun.waitersSound {impl : BarrierImplDef} [CompletionFunction F]
    {s : BarrierPhaseState F} {path : List (BarrierPhaseState F)} (h : PhaseRun impl s path)
    (hs : s.WaitersSound) : ∀ s' ∈ s :: path, s'.WaitersSound := by
  induction h with
  | nil s => intro s' hs'; simp only [List.mem_singleton] at hs'; subst hs'; exact hs
  | cons a b path st _ ih =>
      intro s' hs'
      rcases List.mem_cons.mp hs' with rfl | hs'
      · exact hs
      · exact ih (st.waitersSound hs) s' hs'

/-- [thread.barrier.class]/4: "The end of the completion step strongly happens
before the returns from all calls that were unblocked by the completion
step." In a run starting at phase 0, by the time a waiter of phase `ph` has
been removed from the set of waiters, at least `ph + 1` completion steps have
ended, in particular the completion step of its own phase has ended before. -/
theorem PhaseRun.returns_after_completion {impl : BarrierImplDef} [CompletionFunction F]
    {s : BarrierPhaseState F} {path : List (BarrierPhaseState F)} (h : PhaseRun impl s path)
    (h0 : s.barrier.phase = 0) (a b : BarrierPhaseState F) (t : ThreadId) (ph : Nat)
    (hin : (t, ph) ∈ a.barrier.waiters) (hout : (t, ph) ∉ b.barrier.waiters)
    (pre rest : List (BarrierPhaseState F))
    (hsplit : s :: path = pre ++ a :: b :: rest)
    (hsound : s.WaitersSound) : ph < phaseCountInProgress (pre ++ [a]) := by
  have hstep : PhaseStep impl a b := h.consecutive a b pre rest hsplit
  have hmem : a ∈ s :: path := by
    rw [hsplit]
    simp
  have h1 := hstep.unblock_only_after_completion (h.waitersSound hsound a hmem) t ph hin hout
  have h2 := h.phase_prefix (pre ++ [a]) rest b (by simp [hsplit])
  have h3 : ph + 1 ≤ b.barrier.phase := Nat.succ_le_of_lt h1
  rw [h2, h0, phaseCountInProgress_append_singleton] at h3
  split at h3 <;> omega

end CppStd.Threads.Part06
