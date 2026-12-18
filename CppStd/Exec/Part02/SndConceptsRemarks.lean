import CppStd.Exec.Part02.SndConcepts

/-!
# Remarks on the sender concepts

Content of [exec.snd.concepts]/1 that the synopsis leaves implicit (the
`try`/`catch` of `is-dependent-sender-helper`) and of the Remarks paragraph
[exec.snd.concepts]/4 (program-defined specializations of `enable_sender`).
-/

namespace CppStd.Exec.Part02

variable (ti : TypeInfo)

/-! ## `is-dependent-sender-helper` ([exec.snd.concepts]/1) -/

/-- [exec.snd.concepts]/1: `is-dependent-sender-helper<Sndr>()` is `consteval`
and its body is `try { get_completion_signatures<Sndr>(); return false; }
catch (dependent_sender_error&) { return true; }`. Only
`dependent_sender_error` is caught, so an `unspecified-exception` escapes the
function: the call is then not a constant expression and the concept
`dependent_sender<Sndr>` is ill-formed. -/
def dependentSenderHelper (fuel : Nat) (S : Ty) : Option Bool :=
  match getCompletionSignatures ti fuel S [] with
  | some (.sigs _) => some false
  | some .throwsDependent => some true
  | some .throwsUnspecified => none
  | none => none

theorem isDependentSenderHelper_eq (fuel : Nat) (S : Ty) :
    isDependentSenderHelper ti fuel S = (dependentSenderHelper ti fuel S).getD false := by
  cases h : getCompletionSignatures ti fuel S [] with
  | none => simp [isDependentSenderHelper, dependentSenderHelper, h]
  | some o =>
    cases o with
    | sigs cs => simp [isDependentSenderHelper, dependentSenderHelper, h]
    | throwsDependent => simp [isDependentSenderHelper, dependentSenderHelper, h]
    | throwsUnspecified => simp [isDependentSenderHelper, dependentSenderHelper, h]

/-- With an empty pack the constraints of `get_completion_signatures` are
satisfied, so it always returns an outcome ([exec.getcomplsigs]/2–3). -/
theorem getCompletionSignatures_ne_none (fuel : Nat) (S : Ty) :
    getCompletionSignatures ti fuel S [] ≠ none := by
  intro h
  simp only [getCompletionSignatures, List.length_nil, Nat.zero_le] at h
  repeat' split at h <;> simp_all

/-- [exec.snd.concepts]/1: `bool_constant<is-dependent-sender-helper<Sndr>()>`
is well-formed iff the helper returns; i.e. `get_completion_signatures<Sndr>()`
does not throw an unspecified exception. -/
def dependentSenderWellFormed (fuel : Nat) (S : Ty) : Bool :=
  (dependentSenderHelper ti fuel S).isSome

theorem dependentSenderWellFormed_of_sigs {fuel : Nat} {S : Ty} {cs : List Sig}
    (h : getCompletionSignatures ti fuel S [] = some (.sigs cs)) :
    dependentSenderWellFormed ti fuel S = true := by
  simp [dependentSenderWellFormed, dependentSenderHelper, h]

/-- When the helper's call throws an unspecified exception the concept
`dependent_sender<Sndr>` is ill-formed. -/
theorem dependentSender_illFormed_of_unspecified {fuel : Nat} {S : Ty}
    (h : getCompletionSignatures ti fuel S [] = some .throwsUnspecified) :
    dependentSenderWellFormed ti fuel S = false := by
  simp [dependentSenderWellFormed, dependentSenderHelper, h]

/-- A non-dependent sender whose concept is well-formed has a computable set
of completion signatures: the helper returned `false`, so
`get_completion_signatures<Sndr>()` returned a specialization of
`completion_signatures`. -/
theorem nonDependentSender_sigs {fuel : Nat} {S : Ty}
    (h : NonDependentSender ti fuel S) (hw : dependentSenderWellFormed ti fuel S = true) :
    ∃ cs, getCompletionSignatures ti fuel S [] = some (.sigs cs) := by
  simp only [nonDependentSender_iff] at h
  cases ho : getCompletionSignatures ti fuel S [] with
  | none => exact absurd ho (getCompletionSignatures_ne_none ti fuel S)
  | some o =>
    cases o with
    | sigs cs => exact ⟨cs, rfl⟩
    | throwsDependent =>
      have hd : isDependentSenderHelper ti fuel S = true := by
        simp only [isDependentSenderHelper, ho]; rfl
      rw [hd] at h; simp at h
    | throwsUnspecified =>
      rw [dependentSender_illFormed_of_unspecified ti ho] at hw
      simp at hw

/-- Conversely, a sender whose completion signatures are computable without
an environment is non-dependent. -/
theorem nonDependentSender_of_sigs {fuel : Nat} {S : Ty} {cs : List Sig}
    (hs : sender ti S = true)
    (h : getCompletionSignatures ti fuel S [] = some (.sigs cs)) :
    NonDependentSender ti fuel S := by
  exact ⟨hs, by simp [dependentSender, isDependentSenderHelper, h]⟩

/-! ## Remarks: program-defined specializations of `enable_sender` ([exec.snd.concepts]/4) -/

/-- [exec.snd.concepts]/4: the `enable_sender` specializations of a program,
with the predicate telling which types are program-defined
([namespace.std]). -/
structure EnableSenderProgram where
  /-- Whether a type is program-defined, so that `enable_sender` may be
  specialized for it. -/
  programDefined : Ty → Bool
  /-- The specializations declared by the program. -/
  specializations : List EnableSenderSpecialization

/-- [namespace.std], [exec.snd.concepts]/4: a program may only specialize
`enable_sender` for cv-unqualified program-defined types. -/
def EnableSenderProgram.validTarget (p : EnableSenderProgram) (T : Ty) : Prop :=
  T = T.removeCV ∧ p.programDefined T = true

/-- Every specialization of a well-formed program is for a valid target and
satisfies the "shall" (usable in constant expressions, type `const bool`). -/
def EnableSenderProgram.wellFormed (p : EnableSenderProgram) : Prop :=
  ∀ s ∈ p.specializations, p.validTarget s.T ∧ s.requirement

/-- The program adds no two specializations for the same type. -/
def EnableSenderProgram.unambiguous (p : EnableSenderProgram) : Prop :=
  ∀ s ∈ p.specializations, ∀ s' ∈ p.specializations, s.T = s'.T → s = s'

/-- The lookup of a specialization for a type. -/
def EnableSenderProgram.find? (p : EnableSenderProgram) (T : Ty) : Option EnableSenderSpecialization :=
  p.specializations.find? (·.T == T)

theorem EnableSenderProgram.find?_mem {p : EnableSenderProgram} {T : Ty} {s : EnableSenderSpecialization}
    (h : p.find? T = some s) : s ∈ p.specializations ∧ s.T = T := by
  simp only [EnableSenderProgram.find?] at h
  have hb := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, (decide_eq_true_iff).mp hb⟩

/-- The value of `enable_sender<T>` in a program: the specialization if there
is one, otherwise the exposition-only concept `enable-sender<T>`
([exec.snd.concepts]/1). -/
def EnableSenderProgram.enableSenderIn (p : EnableSenderProgram) (ti : TypeInfo) (T : Ty) : Bool :=
  match p.find? T with
  | some s => s.value
  | none => enableSenderConcept ti T

theorem EnableSenderProgram.enableSenderIn_default {p : EnableSenderProgram} {T : Ty}
    (h : p.find? T = none) : p.enableSenderIn ti T = enableSenderConcept ti T := by
  simp only [EnableSenderProgram.enableSenderIn, h]

/-- For an un-specialized type, `enable_sender<T>` is the concept's
`enable_sender<T>`. -/
theorem EnableSenderProgram.enableSenderIn_default' {p : EnableSenderProgram} {T : Ty}
    (h : p.find? T.decay = none) : p.enableSenderIn ti T.decay = enableSender ti T := by
  rw [EnableSenderProgram.enableSenderIn_default (ti := ti) h]
  rfl

theorem EnableSenderProgram.enableSenderIn_specialized {p : EnableSenderProgram} {T : Ty}
    {s : EnableSenderSpecialization} (h : p.find? T = some s) :
    p.enableSenderIn ti T = s.value := by
  simp only [EnableSenderProgram.enableSenderIn, h]

/-- `sender<T>` as evaluated in a program that declares specializations of
`enable_sender`: the syntactic requirements of [exec.snd.concepts]/1 with the
program's value of `enable_sender<remove_cvref_t<T>>`. -/
def EnableSenderProgram.senderIn (p : EnableSenderProgram) (ti : TypeInfo) (T : Ty) : Bool :=
  p.enableSenderIn ti T.decay && ti.senderSyntax T.decay

/-- For a type without a specialization the concept is the exposition-only
one: `enable-sender<remove_cvref_t<T>>` and the syntactic requirements. -/
theorem EnableSenderProgram.senderIn_unspecialized {p : EnableSenderProgram} {T : Ty}
    (h : p.find? T.decay = none) : p.senderIn ti T = CppStd.Exec.Part02.sender ti T := by
  simp only [EnableSenderProgram.senderIn, EnableSenderProgram.enableSenderIn_default' (ti := ti) h,
    CppStd.Exec.Part02.sender]

/-- [exec.snd.concepts]/4: a program that follows the Remarks specializes
`enable_sender` to `true` exactly for the program-defined types that model
`sender` and to `false` for those that do not; for such a specialization the
specialization and the concept agree, so `sender<T>` is unaffected by the
specialization. `s.T` is the cv-unqualified type the program specializes for,
hence not a reference type. -/
theorem EnableSenderProgram.senderIn_eq {p : EnableSenderProgram} {T : Ty}
    {s : EnableSenderSpecialization} (h : p.find? T.decay = some s)
    (hnd : Ty.decay s.T = s.T) (hperm : s.permitted ti) :
    p.senderIn ti T = CppStd.Exec.Part02.sender ti T := by
  have hT : s.T = T.decay := (EnableSenderProgram.find?_mem h).2
  rw [← hT] at h
  obtain ⟨hcv, htrue, hfalse⟩ := hperm
  have htrue' : s.value = true → (enableSenderConcept ti s.T && ti.senderSyntax s.T) = true := by
    intro hb
    rw [CppStd.Exec.Part02.sender, enableSender, hnd] at htrue
    exact htrue hb
  have hfalse' : s.value = false → (enableSenderConcept ti s.T && ti.senderSyntax s.T) = false := by
    intro hb
    rw [CppStd.Exec.Part02.sender, enableSender, hnd] at hfalse
    exact hfalse hb
  simp only [EnableSenderProgram.senderIn, CppStd.Exec.Part02.sender, enableSender,
    EnableSenderProgram.enableSenderIn_specialized (ti := ti) h, ← hT]
  cases hb : s.value with
  | true =>
    have h := Bool.and_eq_true_iff.mp (htrue' hb)
    simp [h.1, h.2]
  | false => exact (hfalse' hb).symm

end CppStd.Exec.Part02
