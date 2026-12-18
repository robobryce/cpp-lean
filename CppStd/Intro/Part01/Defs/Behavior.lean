import CppStd.Intro.Part01.Structure

/-!
# Behavior terms of [intro.defs]

conditionally-supported behavior is defined in `CppStd.Intro.Part01.Compliance`,
where the conformance requirements that give "not required to support" its
content live.
-/

namespace CppStd.Intro.Part01

/-! ## Descriptions of behavior -/

/-- Whether, and how, an implementation documents a behavior. -/
inductive DocumentationLevel where
  /-- Each implementation shall document the behavior. -/
  | required
  /-- The implementation is recommended to diagnose (document) the behavior. -/
  | recommended
  /-- The implementation is not required to document the behavior. -/
  | notRequired
  deriving Repr, DecidableEq, Inhabited

/-- How this document describes a behavior: the attributes the definitions of
[intro.defs] refer to. One such description for each behavior the document
describes. -/
structure BehaviorDescription where
  /-- The behavior is described for a well-formed program construct and
  correct data. -/
  forWellFormedProgram : Bool
  /-- This document imposes requirements on the behavior (it is defined). -/
  imposesRequirements : Bool
  /-- The behavior depends on the implementation. -/
  dependsOnImplementation : Bool
  /-- The behavior depends on local conventions of nationality, culture, and
  language. -/
  dependsOnLocale : Bool
  /-- The implementation is recommended to diagnose the behavior. -/
  recommendedToDiagnose : Bool
  /-- Documentation obligation of the implementation for this behavior. -/
  documentation : DocumentationLevel
  /-- The range of possible behaviors is delineated by this document. -/
  rangeDelineated : Bool
  deriving Repr, DecidableEq, Inhabited

namespace BehaviorDescription

/-- [defns.impl.prop] *property of the implementation*: behavior, for a
well-formed program construct and correct data, that depends on the
implementation. -/
def isPropertyOfImplementation (b : BehaviorDescription) : Prop :=
  b.forWellFormedProgram = true ∧ b.dependsOnImplementation = true

/-- [defns.undefined] *undefined behavior*: behavior for which this document
imposes no requirements. -/
def isUndefined (b : BehaviorDescription) : Prop := b.imposesRequirements = false

/-- Defined behavior: this document imposes requirements. -/
def isDefined (b : BehaviorDescription) : Prop := b.imposesRequirements = true

/-- [defns.erroneous] *erroneous behavior*: well-defined behavior that the
implementation is recommended to diagnose. -/
def isErroneous (b : BehaviorDescription) : Prop :=
  b.isDefined ∧ b.recommendedToDiagnose = true

/-- [defns.impl.defined] *implementation-defined behavior*: behavior, for a
well-formed program construct and correct data, that depends on the
implementation and that each implementation documents. -/
def isImplementationDefined (b : BehaviorDescription) : Prop :=
  b.isDefined ∧ b.isPropertyOfImplementation ∧ b.documentation = .required

/-- [defns.unspecified] *unspecified behavior*: behavior, for a well-formed
program construct and correct data, that depends on the implementation; the
implementation is not required to document which behavior occurs. -/
def isUnspecified (b : BehaviorDescription) : Prop :=
  b.isDefined ∧ b.isPropertyOfImplementation ∧ b.documentation = .notRequired

/-- [defns.locale.specific] *locale-specific behavior*: behavior that depends
on local conventions of nationality, culture, and language that each
implementation documents. -/
def isLocaleSpecific (b : BehaviorDescription) : Prop :=
  b.isDefined ∧ b.forWellFormedProgram = true ∧ b.dependsOnLocale = true ∧ b.documentation = .required

/-- Implementation-defined behavior is a property of the implementation. -/
theorem property_of_implementation_of_isImplementationDefined {b : BehaviorDescription}
    (h : b.isImplementationDefined) : b.isPropertyOfImplementation := h.2.1

/-- Implementation-defined behavior and unspecified behavior are disjoint: one
must be documented, the other need not be. -/
theorem not_isImplementationDefined_and_isUnspecified {b : BehaviorDescription}
    (h₁ : b.isImplementationDefined) (h₂ : b.isUnspecified) : False := by
  simp only [isUnspecified] at h₂
  rw [h₁.2.2] at h₂; exact absurd h₂.2.2 (by decide)

/-- Erroneous behavior is defined behavior. -/
theorem isDefined_of_isErroneous {b : BehaviorDescription} (h : b.isErroneous) :
    b.isDefined := h.1

/-- Undefined behavior is not erroneous: the latter is well-defined. -/
theorem not_isUndefined_and_isErroneous {b : BehaviorDescription}
    (h₁ : b.isUndefined) (h₂ : b.isErroneous) : False := by
  unfold isErroneous isDefined at h₂; rw [h₁] at h₂; exact absurd h₂.1 (by decide)

/-- Locale-specific behavior is not unspecified: it must be documented. -/
theorem not_isLocaleSpecific_and_isUnspecified {b : BehaviorDescription}
    (h₁ : b.isLocaleSpecific) (h₂ : b.isUnspecified) : False := by
  simp only [isUnspecified] at h₂
  rw [h₁.2.2.2] at h₂; exact absurd h₂.2.2 (by decide)

/-- Undefined behavior is disjoint from each defined class. -/
theorem not_isUndefined_and_isDefined {b : BehaviorDescription}
    (h₁ : b.isUndefined) (h₂ : b.isDefined) : False := by
  unfold isDefined at h₂; rw [h₁] at h₂; exact absurd h₂ (by decide)

/-- Unspecified behavior is defined behavior. -/
theorem isDefined_of_isUnspecified {b : BehaviorDescription} (h : b.isUnspecified) :
    b.isDefined := h.1

/-- The classification of a behavior description in the vocabulary of
`CppStd.BehaviorClass`. Undefined and erroneous take precedence, since a
behavior that imposes no requirements cannot be documented in the sense of the
other categories, and erroneous behavior is well-defined. -/
def classify (b : BehaviorDescription) : BehaviorClass :=
  cond (b.imposesRequirements == false) .undefined
    (cond b.recommendedToDiagnose .erroneous
      (cond (b.dependsOnLocale && b.documentation == .required) .localeSpecific
        (cond (b.forWellFormedProgram && b.dependsOnImplementation)
          (cond (b.documentation == .required) .implementationDefined .unspecified) .defined)))

theorem classify_of_isUndefined {b : BehaviorDescription} (h : b.isUndefined) :
    b.classify = .undefined := by
  simp only [classify, isDefined, isErroneous, isLocaleSpecific, isImplementationDefined,
    isUnspecified, isPropertyOfImplementation, isUndefined] at h ⊢
  cases b with
  | mk wf imp di dl rec doc rd =>
    cases wf <;> cases imp <;> cases di <;> cases dl <;> cases rec <;> cases doc <;> cases rd <;>
      simp_all

theorem classify_of_isErroneous {b : BehaviorDescription} (h : b.isErroneous) :
    b.classify = .erroneous := by
  simp only [classify, isDefined, isErroneous, isLocaleSpecific, isImplementationDefined,
    isUnspecified, isPropertyOfImplementation, isUndefined] at h ⊢
  cases b with
  | mk wf imp di dl rec doc rd =>
    cases wf <;> cases imp <;> cases di <;> cases dl <;> cases rec <;> cases doc <;> cases rd <;>
      simp_all

/-- A behavior that is locale-specific and not recommended to diagnose is
classified as locale-specific (erroneous behavior takes precedence). -/
theorem classify_of_isLocaleSpecific {b : BehaviorDescription} (h : b.isLocaleSpecific)
    (hd : b.recommendedToDiagnose = false) : b.classify = .localeSpecific := by
  simp only [classify, isDefined, isErroneous, isLocaleSpecific, isImplementationDefined,
    isUnspecified, isPropertyOfImplementation, isUndefined] at h ⊢
  cases b with
  | mk wf imp di dl rec doc rd =>
    cases wf <;> cases imp <;> cases di <;> cases dl <;> cases rec <;> cases doc <;> cases rd <;>
      simp_all

/-- A behavior that is implementation-defined and neither recommended to
diagnose nor locale-specific is classified as implementation-defined. -/
theorem classify_of_isImplementationDefined {b : BehaviorDescription}
    (h : b.isImplementationDefined) (hd : b.recommendedToDiagnose = false)
    (hl : b.dependsOnLocale = false) : b.classify = .implementationDefined := by
  simp only [classify, isDefined, isErroneous, isLocaleSpecific, isImplementationDefined,
    isUnspecified, isPropertyOfImplementation, isUndefined] at h ⊢
  cases b with
  | mk wf imp di dl rec doc rd =>
    cases wf <;> cases imp <;> cases di <;> cases dl <;> cases rec <;> cases doc <;> cases rd <;>
      simp_all

/-- A behavior that is unspecified and neither recommended to diagnose nor
locale-specific is classified as unspecified. -/
theorem classify_of_isUnspecified {b : BehaviorDescription} (h : b.isUnspecified)
    (hd : b.recommendedToDiagnose = false) (hl : b.dependsOnLocale = false) :
    b.classify = .unspecified := by
  simp only [classify, isDefined, isErroneous, isLocaleSpecific, isImplementationDefined,
    isUnspecified, isPropertyOfImplementation, isUndefined] at h ⊢
  cases b with
  | mk wf imp di dl rec doc rd =>
    cases wf <;> cases imp <;> cases di <;> cases dl <;> cases rec <;> cases doc <;> cases rd <;>
      simp_all

/-- Defined behavior is never classified as undefined. -/
theorem classify_ne_undefined_of_isDefined {b : BehaviorDescription} (h : b.isDefined) :
    b.classify ≠ .undefined := by
  simp only [classify, isDefined, isErroneous, isLocaleSpecific, isImplementationDefined,
    isUnspecified, isPropertyOfImplementation, isUndefined] at h ⊢
  cases b with
  | mk wf imp di dl rec doc rd =>
    cases wf <;> cases imp <;> cases di <;> cases dl <;> cases rec <;> cases doc <;> cases rd <;>
      simp_all

end BehaviorDescription

/-! ## Diagnostic messages -/

/-- A message output by an implementation. -/
structure OutputMessage where
  text : String
  /-- Whether the message was produced by the implementation (as opposed to
  being part of the program's output). -/
  fromImplementation : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The implementation-defined subset of the implementation's output messages
that are diagnostic messages. -/
structure DiagnosticMessages where
  /-- Membership in the subset. -/
  member : OutputMessage → Bool
  /-- The subset is a subset of the implementation's output messages. -/
  subset : ∀ m, member m → m.fromImplementation = true

/-- [defns.diagnostic] *diagnostic message*: message belonging to an
implementation-defined subset of the implementation's output messages. -/
def IsDiagnosticMessage (D : DiagnosticMessages) (m : OutputMessage) : Prop :=
  D.member m = true

theorem IsDiagnosticMessage.fromImplementation {D : DiagnosticMessages} {m : OutputMessage}
    (h : IsDiagnosticMessage D m) : m.fromImplementation = true := D.subset m h

/-- A message that is not the implementation's is not a diagnostic message. -/
theorem not_isDiagnosticMessage_of_not_fromImplementation {D : DiagnosticMessages}
    {m : OutputMessage} (h : m.fromImplementation = false) :
    ¬ IsDiagnosticMessage D m := fun hd => by rw [D.subset m hd] at h; exact absurd h (by decide)

/-- A program translation or execution is diagnosed if at least one diagnostic
message was issued. -/
def Diagnosed (D : DiagnosticMessages) (output : List OutputMessage) : Prop :=
  ∃ m ∈ output, IsDiagnosticMessage D m

/-- Output without any member of the diagnostic subset is not diagnosed. -/
theorem not_diagnosed_of_all_not_member {D : DiagnosticMessages} {output : List OutputMessage}
    (h : ∀ m ∈ output, D.member m = false) : ¬ Diagnosed D output := by
  rintro ⟨m, hm, hd⟩
  rw [IsDiagnosticMessage, h m hm] at hd; exact absurd hd (by decide)

/-! ## Implementation limits -/

/-- [defns.impl.limits] *implementation limit*: a restriction imposed upon
programs by the implementation: a bound on a quantity. -/
structure ImplementationLimit where
  quantity : Quantity
  /-- The largest value of the quantity the implementation can process. -/
  maximum : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A program exceeds an implementation limit when its measure of the limited
quantity is above the maximum. `measure q` is the amount of `q` in the program. -/
def ExceedsLimit (measure : Quantity → Nat) (l : ImplementationLimit) : Prop :=
  measure l.quantity > l.maximum

/-- A program within every limit of a list processes none in excess. -/
def WithinLimits (measure : Quantity → Nat) (ls : List ImplementationLimit) : Prop :=
  ∀ l ∈ ls, ¬ ExceedsLimit measure l

theorem withinLimits_of_le {measure : Quantity → Nat} {ls : List ImplementationLimit}
    (h : ∀ l ∈ ls, measure l.quantity ≤ l.maximum) : WithinLimits measure ls :=
  fun l hl => fun he => absurd he (Nat.not_lt.mpr (h l hl))

theorem exceedsLimit_of_lt {measure : Quantity → Nat} {ls : List ImplementationLimit}
    {l : ImplementationLimit} (hl : l ∈ ls) (h : l.maximum < measure l.quantity) :
    ¬ WithinLimits measure ls := fun hw => hw l hl h

/-- [intro.compliance.general]/9: an implementation is encouraged to document its
limits, if possible and where known. `none` means the limit is not known. -/
structure LimitsDocumentation where
  /-- The implementation's limit for each quantity, if known. -/
  limit : Quantity → Option Nat
  /-- Documented limits meet the recommended minimum of [implimits]: the
  recommendation of [intro.structure]/3. -/
  meetsMinimum : MeetsRecommendedCapacity limit

/-! ## Runtime-undefined behavior -/

/-- An effect produced by an operation of the abstract machine (an I/O
delivery, a write, ...). Effects are opaque here; the clauses that specify
operations give their meaning. -/
structure Effect where
  name : String
  deriving Repr, DecidableEq, Inhabited

/-- A step of an evaluation: an operation performed either during constant
evaluation or at run time. -/
structure Step (Op : Type) where
  operation : Op
  /-- Whether the step occurs as part of a constant evaluation
  ([defns.const.eval]). -/
  duringConstantEvaluation : Bool
  /-- Effects produced by the step. -/
  effects : List Effect

/-- The semantics of operations as far as [intro.defs] is concerned: which
operations this document specifies as undefined or erroneous, and which as
runtime-undefined. Parameterized by the set `Op` of operations of the abstract
machine, supplied by the clauses that specify them. -/
structure OperationClasses (Op : Type) where
  /-- Operations whose behavior is specified as erroneous; the second
  component is the label of the clause specifying them. -/
  erroneous : Op → Option String
  /-- Operations specified as having undefined behavior, with the label of the
  clause specifying them. -/
  undefined : Op → Option String
  /-- Operations with runtime-undefined behavior ([defns.undefined.runtime]). -/
  runtimeUndefined : Op → Bool
  /-- Runtime-undefined behavior is undefined behavior, restricted to happen
  outside constant evaluation. -/
  runtimeUndefined_isUndefined : ∀ op, runtimeUndefined op → undefined op ≠ none

/-- [defns.undefined.runtime] *runtime-undefined behavior*: behavior that is
undefined except when it occurs during constant evaluation. The note to the
definition specifies what happens instead during constant evaluation; a
semantics satisfies the note when, for a runtime-undefined operation evaluated
during constant evaluation, the operation has no effect, and whether the
enclosing expression is deemed non-constant is implementation-defined (the
parameter `deemsNonConstant`, constrained by [expr.const.core]: a deemed
non-constant expression is not a core constant expression). -/
structure RuntimeUndefinedSemantics (Op : Type) (C : OperationClasses Op) where
  /-- The implementation's choice: which evaluations of runtime-undefined
  operations make the enclosing expression non-constant. -/
  deemsNonConstant : Op → Bool
  /-- An expression containing such a deemed operation is not a core constant
  expression; `coreConstant` is owned by [expr.const.core]. -/
  coreConstant : List (Step Op) → Bool
  deemed_not_coreConstant : ∀ s : Step Op, C.runtimeUndefined s.operation →
    deemsNonConstant s.operation → ¬ coreConstant [s]
  /-- During constant evaluation a runtime-undefined operation has no other
  effect. -/
  noEffectDuringConstantEvaluation : ∀ op, C.runtimeUndefined op →
    ∀ s : Step Op, s.operation = op → s.duringConstantEvaluation = true → s.effects = []
  /-- Outside constant evaluation the behavior is undefined: no requirement. -/
  undefinedOutside : ∀ op, C.runtimeUndefined op → C.undefined op ≠ none

/-- An evaluation (a list of steps) *exhibits* a behavior class when one of
its steps performs an operation of that class. -/
def Exhibits (classes : Op → Option String) (steps : List (Step Op)) (l : String) : Prop :=
  ∃ s ∈ steps, classes s.operation = some l

/-- [defns.erroneous] and [defns.undefined], final sentences of the notes:
evaluation of a constant expression never exhibits behavior specified as
erroneous, or explicitly as undefined, in [intro] through [cpp] (the core
clauses). -/
def ConstantEvaluationNeverExhibitsCore (C : OperationClasses Op) (steps : List (Step Op)) : Prop :=
  ∀ s ∈ steps, s.duringConstantEvaluation = true →
    ∀ l, (C.erroneous s.operation = some l ∨ C.undefined s.operation = some l) → ¬ isCoreClause l

/-- Every step during constant evaluation in a compliant evaluation performs an
operation whose specification is outside the core clauses. -/
theorem not_exhibits_core_of_never {C : OperationClasses Op} {steps : List (Step Op)}
    (h : ConstantEvaluationNeverExhibitsCore C steps) {l : String} (hl : isCoreClause l = true)
    (hc : ∀ s ∈ steps, s.duringConstantEvaluation = true) :
    ¬ Exhibits C.erroneous steps l ∧ ¬ Exhibits C.undefined steps l := by
  constructor <;> rintro ⟨s, hs, he⟩
  · have := h s hs (hc s hs) l (Or.inl he); exact absurd hl this
  · have := h s hs (hc s hs) l (Or.inr he); exact absurd hl this

end CppStd.Intro.Part01
