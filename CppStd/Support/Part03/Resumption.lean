import CppStd.Support.Part03.Coroutine
import CppStd.Core

/-!
# Resumption preconditions and multi-step execution

Closes the remaining content of [coroutine.handle.resumption] (undefined
behavior when the precondition of `resume` / `destroy` is violated, and the
execution of a coroutine body over several suspend points) and of
[coroutine.handle.noop.address] (the `ptr` of a `noop_coroutine_handle` stays
valid, non-null and unchanged, for the whole duration of the program).
-/

namespace CppStd.Support.Part03

/-! ## [coroutine.handle.resumption] Preconditions -/

/-- [coroutine.handle.resumption]/2 *Preconditions* of `operator()` and
`resume()`: `*this` refers to a coroutine that is suspended and is not
suspended at its final suspend point. -/
def ResumptionPrecondition {P : Type} : CoroutineHandle P → Prop
  | none => False
  | some c => ∃ p : P, c.current = .suspended false p

/-- [coroutine.handle.resumption]/3 *Preconditions* of `destroy()`: `*this`
refers to a coroutine that is suspended (at its final suspend point or not). -/
def DestructionPrecondition {P : Type} : CoroutineHandle P → Prop
  | none => False
  | some c => ∃ (f : Bool) (p : P), c.current = .suspended f p

theorem resumptionPrecondition_suspended {P : Type} {c : Coroutine P} {p : P}
    (hc : c.current = .suspended false p) : ResumptionPrecondition (some c) := ⟨p, hc⟩

theorem resumptionPrecondition_default (P : Type) :
    ¬ ResumptionPrecondition (CoroutineHandle.default : CoroutineHandle P) := id

theorem resumptionPrecondition_final {P : Type} {c : Coroutine P} {p : P}
    (hc : c.current = .suspended true p) : ¬ ResumptionPrecondition (some c) := by
  rintro ⟨q, hq⟩
  rw [hc] at hq
  simp at hq

theorem resumptionPrecondition_done {P : Type} {c : Coroutine P} {p : P}
    (hc : c.current = .done p) : ¬ ResumptionPrecondition (some c) := by
  rintro ⟨q, hq⟩
  rw [hc] at hq
  simp at hq

theorem resumptionPrecondition_destroyed {P : Type} {c : Coroutine P}
    (hc : c.current = .destroyed) : ¬ ResumptionPrecondition (some c) := by
  rintro ⟨q, hq⟩
  rw [hc] at hq
  simp at hq

theorem destructionPrecondition_of_resumption {P : Type} {h : CoroutineHandle P}
    (hpre : ResumptionPrecondition h) : DestructionPrecondition h := by
  cases h with
  | none => exact absurd hpre id
  | some c =>
    obtain ⟨p, hp⟩ := hpre
    exact ⟨false, p, hp⟩

/-- [coroutine.handle.resumption]/2: the `done()` of a handle satisfying the
resumption precondition is `false`. -/
theorem done_of_resumptionPrecondition {P : Type} {h : CoroutineHandle P}
    (hpre : ResumptionPrecondition h) : h.done = false := by
  cases h with
  | none => exact absurd hpre id
  | some c =>
    obtain ⟨p, hp⟩ := hpre
    simp [CoroutineHandle.done, hp]

/-- Decidable restatement of `ResumptionPrecondition`. -/
def resumable {P : Type} : CoroutineHandle P → Bool
  | none => false
  | some c => match c.current with
    | .suspended false _ => true
    | _ => false

theorem resumable_iff {P : Type} (h : CoroutineHandle P) :
    resumable h = true ↔ ResumptionPrecondition h := by
  cases h with
  | none => simp [resumable, ResumptionPrecondition]
  | some c =>
    cases hc : c.current with
    | suspended f p =>
      cases f with
      | false => simp [resumable, ResumptionPrecondition, hc]
      | true => simp [resumable, ResumptionPrecondition, hc]
    | done p => simp [resumable, ResumptionPrecondition, hc]
    | destroyed => simp [resumable, ResumptionPrecondition, hc]

/-- [structure.specifications]/2 ([res.on.required]): "violation of any
preconditions results in undefined behavior". Together with
[coroutine.handle.resumption]/2, resuming a handle whose precondition holds
has defined behavior, and resuming any other handle (one that refers to no
coroutine, to a coroutine suspended at its final suspend point, to a
completed or to a destroyed coroutine) has undefined behavior. -/
def resumeBehavior {P : Type} (h : CoroutineHandle P) : BehaviorClass :=
  if resumable h then .defined else .undefined

/-- [coroutine.handle.resumption]/2: resuming a handle that satisfies the
precondition has defined behavior. -/
theorem resumeBehavior_of_precondition {P : Type} {h : CoroutineHandle P}
    (hpre : ResumptionPrecondition h) : resumeBehavior h = .defined := by
  simp only [resumeBehavior, (resumable_iff h).mpr hpre]
  rfl

/-- [coroutine.handle.resumption]/2: resuming a handle that violates the
precondition has undefined behavior. -/
theorem resumeBehavior_of_violation {P : Type} {h : CoroutineHandle P}
    (hv : ¬ ResumptionPrecondition h) : resumeBehavior h = .undefined := by
  have hb : resumable h = false := by
    cases hb : resumable h with
    | false => rfl
    | true => exact absurd ((resumable_iff h).mp hb) hv
  simp only [resumeBehavior, hb]
  rfl

/-- Resuming the default handle (which refers to no coroutine) has undefined
behavior. -/
theorem resumeBehavior_default (P : Type) :
    resumeBehavior (CoroutineHandle.default : CoroutineHandle P) = .undefined :=
  resumeBehavior_of_violation (resumptionPrecondition_default P)

/-- Resuming a coroutine suspended at its final suspend point has undefined
behavior. -/
theorem resumeBehavior_of_final {P : Type} {c : Coroutine P} {p : P}
    (hc : c.current = .suspended true p) : resumeBehavior (some c) = .undefined :=
  resumeBehavior_of_violation (resumptionPrecondition_final hc)

/-- Resuming a coroutine that has run to completion has undefined behavior. -/
theorem resumeBehavior_of_done {P : Type} {c : Coroutine P} {p : P}
    (hc : c.current = .done p) : resumeBehavior (some c) = .undefined :=
  resumeBehavior_of_violation (resumptionPrecondition_done hc)

/-- Resuming a destroyed coroutine has undefined behavior. -/
theorem resumeBehavior_of_destroyed {P : Type} {c : Coroutine P}
    (hc : c.current = .destroyed) : resumeBehavior (some c) = .undefined :=
  resumeBehavior_of_violation (resumptionPrecondition_destroyed hc)

/-- Decidable restatement of `DestructionPrecondition`. -/
def suspendable {P : Type} : CoroutineHandle P → Bool
  | none => false
  | some c => match c.current with
    | .suspended _ _ => true
    | _ => false

theorem suspendable_iff {P : Type} (h : CoroutineHandle P) :
    suspendable h = true ↔ DestructionPrecondition h := by
  cases h with
  | none => simp [suspendable, DestructionPrecondition]
  | some c =>
    cases hc : c.current with
    | suspended f p => simp [suspendable, DestructionPrecondition, hc]
    | done p => simp [suspendable, DestructionPrecondition, hc]
    | destroyed => simp [suspendable, DestructionPrecondition, hc]

/-- [coroutine.handle.resumption]/3: `destroy()` on a handle that satisfies
its precondition has defined behavior; otherwise ([structure.specifications]/2)
the behavior is undefined. -/
def destroyBehavior {P : Type} (h : CoroutineHandle P) : BehaviorClass :=
  if suspendable h then .defined else .undefined

theorem destroyBehavior_of_precondition {P : Type} {h : CoroutineHandle P}
    (hpre : DestructionPrecondition h) : destroyBehavior h = .defined := by
  simp only [destroyBehavior, (suspendable_iff h).mpr hpre]
  rfl

theorem destroyBehavior_of_violation {P : Type} {h : CoroutineHandle P}
    (hv : ¬ DestructionPrecondition h) : destroyBehavior h = .undefined := by
  have hb : suspendable h = false := by
    cases hb : suspendable h with
    | false => rfl
    | true => exact absurd ((suspendable_iff h).mp hb) hv
  simp only [destroyBehavior, hb]
  rfl

theorem destroyBehavior_iff {P : Type} (h : CoroutineHandle P) :
    destroyBehavior h = .defined ↔ DestructionPrecondition h :=
  ⟨fun hd => by
    refine Classical.byContradiction (fun hv => ?_)
    rw [destroyBehavior_of_violation hv] at hd
    simp at hd,
  destroyBehavior_of_precondition⟩

theorem destroyBehavior_of_suspended {P : Type} {c : Coroutine P} {f : Bool} {p : P}
    (hc : c.current = .suspended f p) : destroyBehavior (some c) = .defined :=
  destroyBehavior_of_precondition ⟨f, p, hc⟩

theorem destructionPrecondition_done {P : Type} {c : Coroutine P} {p : P}
    (hc : c.current = .done p) : ¬ DestructionPrecondition (some c) := by
  intro hpre
  obtain ⟨f, q, hq⟩ := hpre
  rw [hc] at hq
  simp at hq

/-- Destroying a coroutine that has run to completion has undefined behavior. -/
theorem destroyBehavior_of_done {P : Type} {c : Coroutine P} {p : P}
    (hc : c.current = .done p) : destroyBehavior (some c) = .undefined :=
  destroyBehavior_of_violation (destructionPrecondition_done hc)

/-- Destroying a destroyed coroutine (double destruction) has undefined behavior. -/
theorem destroyBehavior_of_destroyed {P : Type} {c : Coroutine P}
    (hc : c.current = .destroyed) : destroyBehavior (some c) = .undefined := by
  refine destroyBehavior_of_violation (fun hpre => ?_)
  obtain ⟨f, q, hq⟩ := hpre
  rw [hc] at hq
  simp at hq

/-! ## Multi-step execution of the body -/

/-- Resuming a coroutine `n` times: the execution of the body from suspend
point to suspend point ([coroutine.handle.resumption]/2). -/
def CoroutineHandle.resumeN {P : Type} : Nat → CoroutineHandle P → CoroutineHandle P
  | 0, h => h
  | n + 1, h => (h.resume).resumeN n

theorem CoroutineHandle.resumeN_zero {P : Type} (h : CoroutineHandle P) :
    h.resumeN 0 = h := rfl

theorem CoroutineHandle.resumeN_succ {P : Type} (n : Nat) (h : CoroutineHandle P) :
    h.resumeN (n + 1) = (h.resume).resumeN n := rfl

/-- Multi-step execution preserves the address of the handle. -/
theorem CoroutineHandle.resumeN_address {P : Type} (n : Nat) (h : CoroutineHandle P) :
    (h.resumeN n).address = h.address := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => rw [CoroutineHandle.resumeN_succ, ih, CoroutineHandle.resume_preserves_address]

/-- Multi-step execution keeps the resumption function of the coroutine. -/
theorem Coroutine.step_resumeN {P : Type} (n : Nat) (c : Coroutine P) :
    (CoroutineHandle.resumeN n (some c)).map Coroutine.step = some c.step := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [CoroutineHandle.resumeN_succ, CoroutineHandle.resume]
    simp only [Option.map_some]
    exact ih _

/-- A trace of `n` resumptions in which every resumption has defined
behavior ([structure.specifications]/2). -/
def ResumableTrace {P : Type} (n : Nat) (h : CoroutineHandle P) : Prop :=
  ∀ k, k < n → resumeBehavior (h.resumeN k) = .defined

theorem resumableTrace_zero {P : Type} (h : CoroutineHandle P) : ResumableTrace 0 h := by
  intro k hk
  omega

/-- Decomposition of a multi-step execution: `n + 1` defined resumptions are
one defined resumption followed by `n` defined resumptions of the resumed
coroutine. -/
theorem resumableTrace_succ {P : Type} (n : Nat) (h : CoroutineHandle P) :
    ResumableTrace (n + 1) h ↔ resumeBehavior h = .defined ∧ ResumableTrace n h.resume := by
  constructor
  · intro ht
    refine ⟨ht 0 (Nat.zero_lt_succ n), fun k hk => ?_⟩
    have hstep := ht (k + 1) (by omega)
    rw [CoroutineHandle.resumeN_succ] at hstep
    exact hstep
  · intro hboth k hk
    obtain ⟨h0, hr⟩ := hboth
    cases k with
    | zero => rw [CoroutineHandle.resumeN_zero]; exact h0
    | succ k =>
      rw [CoroutineHandle.resumeN_succ]
      exact hr k (by omega)

/-- A coroutine body with `n` non-final suspend points remaining: each
resumption runs the body from one suspend point to the next, and the last
resumption runs it to completion. Resuming at the final suspend point has
undefined behavior, so the step function may map it anywhere. -/
def countingStep : CorState Nat → CorState Nat
  | .suspended false k => if k = 0 then .done 0 else .suspended false (k - 1)
  | .suspended true _ => .done 0
  | s => s

def countingBody (n : Nat) : Coroutine Nat where
  current := .suspended false n
  step := countingStep
  step_suspended := by
    intro f p
    match f with
    | false =>
      cases p with
      | zero => exact ⟨0, Or.inr rfl⟩
      | succ p => exact ⟨p, Or.inl rfl⟩
    | true => exact ⟨0, Or.inr rfl⟩

theorem countingBody_step (n m : Nat) : (countingBody n).step = (countingBody m).step := rfl

theorem countingBody_current (n : Nat) : (countingBody n).current = .suspended false n := rfl

/-- One resumption of the counting body consumes one suspend point. -/
theorem resume_countingBody (n : Nat) (hn : n ≠ 0) :
    CoroutineHandle.resume (some (countingBody n)) = some (countingBody (n - 1)) := by
  simp only [CoroutineHandle.resume, Option.map_some]
  simp only [countingBody, countingStep, hn, reduceIte]

/-- The last resumption runs the body to completion. -/
theorem resume_countingBody_zero :
    (CoroutineHandle.resume (some (countingBody 0))).map Coroutine.current = some (.done 0) := by
  simp [CoroutineHandle.resume, countingBody, countingStep]

/-- Multi-step execution of the counting body: after `k ≤ n` resumptions it is
suspended with `n - k` suspend points remaining. -/
theorem resumeN_countingBody (n k : Nat) (h : k ≤ n) :
    CoroutineHandle.resumeN k (some (countingBody n)) = some (countingBody (n - k)) := by
  induction k generalizing n with
  | zero => rw [CoroutineHandle.resumeN_zero, Nat.sub_zero]
  | succ k ih =>
    have hn : n ≠ 0 := by omega
    rw [CoroutineHandle.resumeN_succ, resume_countingBody _ hn]
    rw [ih (n - 1) (Nat.le_sub_one_of_lt (Nat.lt_of_succ_le h))]
    have heq : n - 1 - k = n - (k + 1) := by omega
    rw [heq]

/-- The first `n + 1` resumptions of the counting body all have defined
behavior: the body has `n` non-final suspend points. -/
theorem resumableTrace_countingBody (n : Nat) : ResumableTrace (n + 1) (some (countingBody n)) := by
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => exact resumeBehavior_of_precondition ⟨0, countingBody_current 0⟩
    | succ k => omega
  | succ n ih =>
    rw [resumableTrace_succ]
    refine ⟨resumeBehavior_of_precondition ⟨n + 1, countingBody_current _⟩, ?_⟩
    rw [resume_countingBody _ (Nat.succ_ne_zero n), Nat.sub_succ, Nat.sub_zero]
    exact ih

/-- After `n + 1` resumptions the counting body has run to completion; a
further resumption has undefined behavior. -/
theorem resumeBehavior_countingBody_done (n : Nat) :
    resumeBehavior (CoroutineHandle.resumeN (n + 1) (some (countingBody n))) = .undefined := by
  induction n with
  | zero =>
    rw [CoroutineHandle.resumeN_succ, CoroutineHandle.resumeN_zero]
    exact resumeBehavior_of_done (p := 0) (by simp [countingBody, countingStep])
  | succ n ih =>
    rw [CoroutineHandle.resumeN_succ, resume_countingBody (n + 1) (Nat.succ_ne_zero n),
      Nat.add_sub_cancel]
    exact ih

/-- Resuming the counting body before it is complete has defined behavior. -/
theorem resumeBehavior_countingBody (n k : Nat) (h : k ≤ n) :
    resumeBehavior (CoroutineHandle.resumeN k (some (countingBody n))) = .defined := by
  rw [resumeN_countingBody _ _ h]
  exact resumeBehavior_of_precondition ⟨n - k, countingBody_current _⟩

/-- Example: a body with two suspend points is resumable twice, is suspended
after two resumptions, and resuming it a third time is undefined. -/
example : (CoroutineHandle.resumeN 2 (some (countingBody 2))).map Coroutine.current
    = some (CorState.suspended false 0) := rfl
example : resumeBehavior (CoroutineHandle.resumeN 3 (some (countingBody 2))) = .undefined := by
  decide
example : resumeBehavior (some (countingBody 2)) = .defined := by decide
example : resumeBehavior (CoroutineHandle.default : CoroutineHandle Nat) = .undefined := by
  decide
example : CoroutineHandle.resume (some (countingBody 2)) = some (countingBody 1) :=
  resume_countingBody 2 (by decide)

/-! ## [coroutine.handle.noop.address] Validity of the address -/

/-- Operations on a `noop_coroutine_handle` that may be performed during the
execution of a program; the observers (`operator bool`, `done()`, `promise()`)
and `address()` do not modify the handle. -/
inductive NoopOp where
  /-- `operator()` / `resume()`. -/
  | resume
  /-- `destroy()`. -/
  | destroy
  deriving Repr, DecidableEq

/-- Apply a sequence of operations (a trace of the program) to a handle. -/
def NoopOp.apply : NoopOp → noopCoroutineHandle → noopCoroutineHandle
  | .resume, h => h.resume
  | .destroy, h => h.destroy

/-- Run a trace of operations, in order, starting from `h`. -/
def runNoopOps (ops : List NoopOp) (h : noopCoroutineHandle) : noopCoroutineHandle :=
  ops.foldl (fun h op => op.apply h) h

/-- Running a trace amounts to applying its first operation and running the
rest on the result. -/
theorem runNoopOps_cons (op : NoopOp) (ops : List NoopOp) (h : noopCoroutineHandle) :
    runNoopOps (op :: ops) h = runNoopOps ops (op.apply h) := rfl

/-- Resumption and destruction never change the address of a
`coroutine_handle<noop_coroutine_promise>`: the address is invariant under
every trace of operations. -/
theorem runNoopOps_address (ops : List NoopOp) (h : noopCoroutineHandle) :
    (runNoopOps ops h).address = h.address := by
  induction ops generalizing h with
  | nil => rfl
  | cons op ops ih =>
    rw [runNoopOps_cons]
    cases op with
    | resume =>
      rw [NoopOp.apply, ih]
      exact CoroutineHandle.resume_preserves_address h
    | destroy =>
      rw [NoopOp.apply, ih]
      exact CoroutineHandle.destroy_preserves_address h

/-- [coroutine.handle.noop.address]/2: *Remarks*: a `noop_coroutine_handle`'s
`ptr` is always a non-null pointer value. Hence the address returned by
`address()` stays valid for the duration of the program: no sequence of
resumptions or destructions of the no-op coroutine changes its address, and
it is never null. -/
theorem noopCoroutine_address_run {ops : List NoopOp} :
    (runNoopOps ops noopCoroutine).address = noopCoroutine.address :=
  runNoopOps_address ops noopCoroutine

/-- The address of the no-op coroutine is non-null at every point of every
trace. -/
theorem noopCoroutine_address_ne_none_run {ops : List NoopOp} :
    (runNoopOps ops noopCoroutine).address ≠ none := by
  rw [noopCoroutine_address_run]
  exact noopCoroutine_address_ne_none

/-- The no-op coroutine keeps referring to a coroutine (its handle stays
non-empty) throughout a trace. -/
theorem noopCoroutine_toBool_run {ops : List NoopOp} :
    (runNoopOps ops noopCoroutine).toBool = true := by
  simp only [CoroutineHandle.toBool, noopCoroutine_address_run]
  exact noopCoroutine_toBool

/-- Destruction of the no-op coroutine, like its resumption, has no effect on
the address exported after conversion to `coroutine_handle<>`. -/
theorem noopCoroutine_toVoid_address_run {ops : List NoopOp} :
    ((runNoopOps ops noopCoroutine).toVoid).address = noopCoroutine.address := by
  rw [CoroutineHandle.address_toVoid, noopCoroutine_address_run]

/-- Every handle reached in a trace still refers to the same no-op coroutine
as measured by `operator==`. -/
theorem noopCoroutine_beq_run {ops : List NoopOp} :
    CoroutineHandle.beq (runNoopOps ops noopCoroutine) noopCoroutine = true := by
  simp only [CoroutineHandle.beq, noopCoroutine_address_run, beq_iff_eq]

end CppStd.Support.Part03
