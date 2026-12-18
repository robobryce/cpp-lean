import CppStd.Intro.Part01.Defs.Behavior
import CppStd.Intro.Part01.Structure
import CppStd.Intro.Part01.Defs.Core

/-!
# [intro.compliance], [intro.compliance.general]: implementation compliance
-/

namespace CppStd.Intro.Part01

/-! ## Diagnosable rules -/

/-- A syntactic or semantic rule of this document, as far as its diagnostic
requirements are concerned. -/
structure RuleKind where
  /-- Whether the rule is stated with ``no diagnostic is required''. -/
  noDiagnosticRequired : Bool
  /-- Whether violation is described as resulting in undefined behavior. -/
  resultsInUndefined : Bool
  /-- Whether the rule is stated for a conditionally-supported construct. -/
  conditionallySupported : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [intro.compliance.general] (1.1) *diagnosable rules*: all syntactic and
semantic rules in this document except those containing an explicit notation
that ``no diagnostic is required'' or which are described as resulting in
``undefined behavior''. -/
def RuleKind.isDiagnosable (k : RuleKind) : Bool :=
  !k.noDiagnosticRequired && !k.resultsInUndefined

/-- A rule with no diagnostic required is not diagnosable. -/
theorem not_isDiagnosable_of_noDiagnostic {k : RuleKind} (h : k.noDiagnosticRequired = true) :
    k.isDiagnosable = false := by simp [RuleKind.isDiagnosable, h]

/-- A rule describing undefined behavior is not diagnosable. -/
theorem not_isDiagnosable_of_undefined {k : RuleKind} (h : k.resultsInUndefined = true) :
    k.isDiagnosable = false := by simp [RuleKind.isDiagnosable, h]

/-- A plain rule is diagnosable. -/
theorem isDiagnosable_of_plain {k : RuleKind} (h₁ : k.noDiagnosticRequired = false)
    (h₂ : k.resultsInUndefined = false) : k.isDiagnosable = true := by
  simp [RuleKind.isDiagnosable, h₁, h₂]

/-- Every rule is either diagnosable or has no diagnostic required or results
in undefined behavior. -/
theorem isDiagnosable_or_excluded (k : RuleKind) :
    k.isDiagnosable = true ∨ k.noDiagnosticRequired = true ∨ k.resultsInUndefined = true := by
  cases h₁ : k.noDiagnosticRequired <;> cases h₂ : k.resultsInUndefined <;>
    simp [RuleKind.isDiagnosable, h₁, h₂]

/-- A violation of a rule by a program. -/
structure Violation where
  /-- The rule violated. -/
  kind : RuleKind
  /-- The clause the rule belongs to. -/
  clause : String
  deriving Repr, DecidableEq, Inhabited

/-- A violation of a diagnosable rule. -/
def Violation.isDiagnosable (v : Violation) : Bool := v.kind.isDiagnosable

/-! ## Requirements on programs -/

/-- The facts about a program that determine the implementation's obligations
([intro.compliance.general] (1.2)). -/
structure ProgramFacts where
  /-- Violations of the rules of [lex] through the library clauses and [depr]. -/
  violations : List Violation
  /-- A preprocessing translation unit contains a `#warning` directive. -/
  hasWarningDirective : Bool
  /-- An occurrence of a conditionally-supported construct the implementation
  does not support. -/
  hasUnsupportedConditional : Bool
  /-- A contract assertion evaluated with a checking semantic in a
  manifestly constant-evaluated context resulting in a contract violation. -/
  hasCheckingContractViolation : Bool
  /-- A preprocessing translation unit contains an `#error` directive. -/
  hasErrorDirective : Bool
  /-- A translation unit with a failing `static_assert-declaration`. -/
  hasFailingStaticAssert : Bool
  /-- A contract assertion evaluated with a terminating semantic in a
  manifestly constant-evaluated context resulting in a contract violation. -/
  hasTerminatingContractViolation : Bool
  /-- The implementation's limitations are exceeded. -/
  limitsExceeded : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A program containing no violation of the rules of [lex] through the
library clauses and [depr]. -/
def ProgramFacts.isClean (p : ProgramFacts) : Bool := decide (p.violations = [])

/-- The program contains a violation for which no diagnostic is required. -/
def ProgramFacts.hasNoDiagnosticViolation (p : ProgramFacts) : Bool :=
  p.violations.any (fun v => !v.isDiagnosable)

/-- The program contains a violation of a diagnosable rule. -/
def ProgramFacts.hasDiagnosableViolation (p : ProgramFacts) : Bool :=
  p.violations.any (fun v => v.isDiagnosable)

/-- The program falls under the ``otherwise'' case of [intro.compliance.general]
(1.2): a conforming implementation shall issue at least one diagnostic. -/
def ProgramFacts.diagnosticRequired (p : ProgramFacts) : Bool :=
  p.hasDiagnosableViolation || p.hasWarningDirective || p.hasUnsupportedConditional ||
    p.hasCheckingContractViolation

/-- The program falls under the ``shall not accept'' case. -/
def ProgramFacts.shallNotAccept (p : ProgramFacts) : Bool :=
  p.hasErrorDirective || p.hasFailingStaticAssert || p.hasTerminatingContractViolation

/-- A program that violates no rule: no diagnostic is required and it shall be
accepted. -/
def cleanProgram : ProgramFacts := default

example : cleanProgram.isClean = true := by decide
example : cleanProgram.diagnosticRequired = false := by decide
example : cleanProgram.shallNotAccept = false := by decide

/-- A clean program contains no violation of a diagnosable rule; together with
the absence of the special cases this means no diagnostic is required. -/
theorem not_hasDiagnosableViolation_of_isClean {p : ProgramFacts} (h : p.isClean = true) :
    p.hasDiagnosableViolation = false := by
  simp only [ProgramFacts.isClean, decide_eq_true_eq] at h
  simp only [ProgramFacts.hasDiagnosableViolation, h, List.any_nil]


/-- A violation of a diagnosable rule requires a diagnostic. -/
theorem diagnosticRequired_of_mem_diagnosable {p : ProgramFacts} {v : Violation}
    (hv : v.isDiagnosable = true) (hm : v ∈ p.violations) : p.diagnosticRequired = true := by
  simp only [ProgramFacts.diagnosticRequired, ProgramFacts.hasDiagnosableViolation]
  rw [List.any_eq_true.2 ⟨v, hm, hv⟩]
  rfl

/-- A `#warning` directive requires a diagnostic. -/
theorem diagnosticRequired_of_warning {p : ProgramFacts} (h : p.hasWarningDirective = true) :
    p.diagnosticRequired = true := by simp [ProgramFacts.diagnosticRequired, h]

/-- An unsupported conditionally-supported construct requires a diagnostic. -/
theorem diagnosticRequired_of_unsupported {p : ProgramFacts}
    (h : p.hasUnsupportedConditional = true) : p.diagnosticRequired = true := by
  simp [ProgramFacts.diagnosticRequired, h]

/-- A checking contract violation in a manifestly constant-evaluated context
requires a diagnostic. -/
theorem diagnosticRequired_of_checking {p : ProgramFacts}
    (h : p.hasCheckingContractViolation = true) : p.diagnosticRequired = true := by
  simp [ProgramFacts.diagnosticRequired, h]

/-- If no violation is diagnosable and no special case applies, no diagnostic
is required. -/
theorem not_diagnosticRequired {p : ProgramFacts} (h₁ : ¬ p.hasDiagnosableViolation)
    (h₂ : ¬ p.hasWarningDirective) (h₃ : ¬ p.hasUnsupportedConditional)
    (h₄ : ¬ p.hasCheckingContractViolation) : ¬ p.diagnosticRequired := by
  simp only [ProgramFacts.diagnosticRequired, Bool.or_eq_true, not_or]
  exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩

/-- An `#error` directive: shall not accept. -/
theorem shallNotAccept_of_error {p : ProgramFacts} (h : p.hasErrorDirective = true) :
    p.shallNotAccept = true := by simp [ProgramFacts.shallNotAccept, h]

/-- A failing `static_assert-declaration`: shall not accept. -/
theorem shallNotAccept_of_staticAssert {p : ProgramFacts} (h : p.hasFailingStaticAssert = true) :
    p.shallNotAccept = true := by simp [ProgramFacts.shallNotAccept, h]

/-- A terminating contract violation in a manifestly constant-evaluated
context: shall not accept. -/
theorem shallNotAccept_of_terminating {p : ProgramFacts}
    (h : p.hasTerminatingContractViolation = true) : p.shallNotAccept = true := by
  simp [ProgramFacts.shallNotAccept, h]

/-- If none of the three cases applies, the program is not in the ``shall not
accept'' category. -/
theorem not_shallNotAccept {p : ProgramFacts} (h₁ : ¬ p.hasErrorDirective)
    (h₂ : ¬ p.hasFailingStaticAssert) (h₃ : ¬ p.hasTerminatingContractViolation) :
    ¬ p.shallNotAccept := by
  simp only [ProgramFacts.shallNotAccept, Bool.or_eq_true, not_or]
  exact ⟨⟨h₁, h₂⟩, h₃⟩

/-- A clean program with no directive, unsupported construct or checking
contract violation requires no diagnostic. -/
theorem not_diagnosticRequired_of_isClean {p : ProgramFacts} (h : p.isClean = true)
    (h₁ : ¬ p.hasWarningDirective) (h₂ : ¬ p.hasUnsupportedConditional)
    (h₃ : ¬ p.hasCheckingContractViolation) : ¬ p.diagnosticRequired :=
  not_diagnosticRequired (fun hv => by
    rw [not_hasDiagnosableViolation_of_isClean h] at hv
    exact absurd hv (by decide)) h₁ h₂ h₃
/-- Note to [intro.compliance.general] (1.2): during template argument deduction

and substitution, certain constructs that in other contexts require a diagnostic
are treated differently ([temp.deduct]). -/
def deductionContext : String := "template argument deduction and substitution"

/-- Whether a violation is treated differently in a deduction context. -/
def Violation.inDeductionContext (v : Violation) : Bool := v.clause == deductionContext

/-- An implementation's reaction to a program. -/
structure Reaction where
  /-- Whether the implementation accepts the program. -/
  accepts : Bool
  /-- Number of diagnostic messages issued. -/
  diagnostics : Nat
  /-- Whether the program, if accepted, is correctly executed. -/
  correctlyExecutes : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [intro.compliance.general] (1.2): the reaction of a conforming implementation
to a program with the given facts. -/
abbrev Reaction.conformsTo (r : Reaction) (p : ProgramFacts) : Prop :=
  (p.isClean → r.accepts ∧ (¬ p.limitsExceeded → r.correctlyExecutes)) ∧
    (p.diagnosticRequired → 1 ≤ r.diagnostics) ∧
    (p.shallNotAccept → ¬ r.accepts)

/-- A clean program within limits is accepted and correctly executed. -/
theorem Reaction.accepts_of_conformsTo {r : Reaction} {p : ProgramFacts}
    (h : r.conformsTo p) (hc : p.isClean = true) (hl : p.limitsExceeded = false) :
    r.accepts ∧ r.correctlyExecutes := by
  have := h.1 hc
  exact ⟨this.1, this.2 (by simp [hl])⟩

/-- A program requiring a diagnostic gets at least one. -/
theorem Reaction.diagnostics_pos_of_conformsTo {r : Reaction} {p : ProgramFacts}
    (h : r.conformsTo p) (hd : p.diagnosticRequired = true) : 0 < r.diagnostics :=
  h.2.1 hd

/-- A program that shall not be accepted is not accepted. -/
theorem Reaction.not_accepts_of_conformsTo {r : Reaction} {p : ProgramFacts}
    (h : r.conformsTo p) (hn : p.shallNotAccept = true) : ¬ r.accepts := h.2.2 hn

/-- An implementation that issues no diagnostics is not conforming: a program
with a `#warning` directive requires one. -/
theorem not_conformsTo_of_noDiagnostics {r : Reaction} (h0 : r.diagnostics = 0) :
    ¬ r.conformsTo (ProgramFacts.mk [] true false false false false false false) := by
  intro hc
  rcases hc with ⟨_, h₂, _⟩
  have := h₂ (diagnosticRequired_of_warning rfl)
  omega

/-- An implementation that accepts everything is not conforming: a program
with an `#error` directive shall not be accepted. -/
theorem not_conformsTo_of_acceptsAll {r : Reaction} (h : r.accepts = true) :
    ¬ r.conformsTo (ProgramFacts.mk [] false false false true false false false) := by
  intro hc
  rcases hc with ⟨_, _, h₃⟩
  exact h₃ (shallNotAccept_of_error rfl) h


/-! ## Requirements on the library -/

/-- The kind of a library entity as specified in the library Clauses. -/
inductive LibSpecKind where
  /-- A class or class template: the Clauses specify partial definitions. -/
  | classLike
  /-- A function, function template, object or value: the Clauses specify
  declarations. -/
  | declarationLike
  deriving Repr, DecidableEq, Inhabited

/-- A library entity as specified and as supplied by the implementation. -/
structure LibSpecEntity where
  /-- Name of the entity. -/
  name : String
  /-- How the library Clauses specify it. -/
  spec : LibSpecKind
  /-- Private members supplied by the implementation. -/
  privateMembers : List String
  /-- Whether the implementation supplies a definition. -/
  definitionSupplied : Bool
  /-- Whether the supplied definition is consistent with the description. -/
  consistent : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [intro.compliance.general] (1.3), (1.4): each implementation supplies
private members to complete the definitions of classes and class templates,
and definitions consistent with the descriptions for functions, function
templates, objects and values. -/
def LibSpecEntity.completedByImplementation (e : LibSpecEntity) : Prop :=
  match e.spec with
  | .classLike => True
  | .declarationLike => e.definitionSupplied ∧ e.consistent

/-- A class-like entity is completed by supplying private members. -/
theorem completedByImplementation_of_supplied {e : LibSpecEntity}
    (h : e.spec = .classLike) : e.completedByImplementation := by
  simp only [LibSpecEntity.completedByImplementation, h]

/-- A declaration-like entity is completed only when a consistent definition
is supplied. -/
theorem completedByImplementation_iff {e : LibSpecEntity} (h : e.spec = .declarationLike) :
    e.completedByImplementation ↔ e.definitionSupplied ∧ e.consistent := by
  simp only [LibSpecEntity.completedByImplementation, h]


/-- A declaration-like entity without a definition is not completed. -/
theorem not_completedByImplementation_of_noDefinition {e : LibSpecEntity}
    (h : e.spec = .declarationLike) (hd : e.definitionSupplied = false) :
    ¬ e.completedByImplementation := by
  rw [completedByImplementation_iff h]
  intro hc; rw [hd] at hc; exact absurd hc.1 (by decide)

/-- A set of library entities is completed if each is completed. -/
def LibraryCompleted (L : List LibSpecEntity) : Prop := ∀ e ∈ L, e.completedByImplementation

/-- The empty library is completed. -/
theorem libraryCompleted_nil : LibraryCompleted [] := by simp [LibraryCompleted]

/-- A library is completed exactly when each entity is. -/
theorem libraryCompleted_iff_forall {L : List LibSpecEntity} :
    LibraryCompleted L ↔ ∀ e ∈ L, e.completedByImplementation := Iff.rfl

/-- A translation unit obtains access to the names defined in the library by
including the appropriate standard library header or importing the appropriate
standard library named header unit ([intro.compliance.general] (1.5)). -/
inductive LibraryAccess where
  /-- Inclusion of a standard library header. -/
  | header (name : String)
  /-- Import of a standard library named header unit. -/
  | namedHeaderUnit (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- The library entities have external linkage; the implementation provides
definitions for them while combining translation units to form a complete
program. -/
structure CompleteProgram where
  /-- Translation units with their library access. -/
  units : List (List LibraryAccess)
  /-- Entities provided when combining translation units. -/
  provided : List LibSpecEntity
  /-- Every accessed entity is provided with external linkage. -/
  provided_iff_accessed : ∀ n, (∃ u ∈ units, LibraryAccess.header n ∈ u ∨ LibraryAccess.namedHeaderUnit n ∈ u) →
    ∃ e ∈ provided, e.name = n

/-- An entity accessed through some translation unit is provided. -/
theorem CompleteProgram.provided_of_accessed {P : CompleteProgram} {n : String}
    (h : ∃ u ∈ P.units, LibraryAccess.header n ∈ u) : ∃ e ∈ P.provided, e.name = n :=
  P.provided_iff_accessed n (by obtain ⟨u, hu, hm⟩ := h; exact ⟨u, hu, Or.inl hm⟩)

/-- An entity accessed through a named header unit is provided. -/
theorem CompleteProgram.provided_of_namedHeaderUnit {P : CompleteProgram} {n : String}
    (h : ∃ u ∈ P.units, LibraryAccess.namedHeaderUnit n ∈ u) : ∃ e ∈ P.provided, e.name = n :=
  P.provided_iff_accessed n (by obtain ⟨u, hu, hm⟩ := h; exact ⟨u, hu, Or.inr hm⟩)

/-! ## Hosted and freestanding implementations -/

/-- [intro.compliance.general] (1.6): an implementation is either a hosted
implementation or a freestanding implementation. -/
inductive ImplementationKind where
  /-- Supports all the facilities described in this document. -/
  | hosted
  /-- Execution may take place without the benefit of an operating system. -/
  | freestanding
  deriving Repr, DecidableEq, Inhabited

/-- The facilities of this document. -/
inductive Facility where
  /-- The \Cpp language described in [lex] through the last core clause. -/
  | language
  /-- A library facility described in the library clauses. -/
  | library (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- Whether an implementation of the given kind supports a facility. -/
def ImplementationKind.supports (k : ImplementationKind) : Facility → Bool
  | .language => true
  | .library _ => k == .hosted

/-- A hosted implementation supports all the facilities. -/
theorem supports_of_hosted (f : Facility) : ImplementationKind.hosted.supports f = true := by
  cases f <;> simp [ImplementationKind.supports]

/-- A freestanding implementation supports the entire language. -/
theorem supports_language_freestanding :
    ImplementationKind.freestanding.supports .language = true := by
  simp [ImplementationKind.supports]

/-- The library facilities described in [compliance] (the subset a
freestanding implementation supports). -/
def complianceLibrarySubset : String := "compliance"

/-- A freestanding implementation supports the library subset described in
[compliance]; other library facilities are not required. -/
theorem not_supports_library_freestanding {n : String} (h : n ≠ complianceLibrarySubset) :
    ImplementationKind.freestanding.supports (.library n) = false := by
  simp [ImplementationKind.supports, h]

/-! ## Hardened implementations -/

/-- Whether the implementation is a hardened implementation is
implementation-defined ([intro.compliance.general] (1.7)). -/
structure HardenedStatus where
  /-- Whether the implementation is hardened. -/
  hardened : Bool
  /-- The choice is documented as implementation-defined. -/
  documented : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The outcome of violating a hardened precondition. -/
inductive PreconditionOutcome where
  /-- No requirement is violated. -/
  | none
  /-- A contract violation ([structure.specifications]). -/
  | contractViolation
  deriving Repr, DecidableEq, Inhabited

/-- If it is a hardened implementation, violating a hardened precondition
results in a contract violation. -/
def hardenedPreconditionOutcome (s : HardenedStatus) : PreconditionOutcome :=
  if s.hardened then .contractViolation else .none

/-- A hardened implementation turns a violated hardened precondition into a
contract violation. -/
theorem hardenedPreconditionOutcome_of_hardened {s : HardenedStatus} (h : s.hardened = true) :
    hardenedPreconditionOutcome s = .contractViolation := by simp [hardenedPreconditionOutcome, h]

/-- A non-hardened implementation does not. -/
theorem hardenedPreconditionOutcome_of_not_hardened {s : HardenedStatus}
    (h : s.hardened = false) : hardenedPreconditionOutcome s = .none := by
  simp [hardenedPreconditionOutcome, h]

/-! ## Limits, Unicode, extensions, documentation -/

/-- [intro.compliance.general] (1.8) is a recommendation: an implementation is
encouraged to document its limitations in the size or complexity of the
programs it can successfully process, if possible and where known. -/
structure LimitsRecommendation where
  /-- Quantities that can be subject to limitations ([implimits]). -/
  quantities : List Quantity
  /-- Whether the implementation documents its limitations. -/
  documented : Bool

/-- Versions compare lexicographically. -/
instance : LE (Nat × Nat × Nat) where
  le a b := a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)))

/-- [intro.compliance.general] (1.9): a conforming implementation may use an
implementation-defined version of the Unicode Standard that is later than the
one referenced in [intro.refs]. -/
def unicodeVersionAllowed (referenced later : Nat × Nat × Nat) : Prop :=
  referenced ≤ later

/-- The referenced version itself is allowed. -/
theorem unicodeVersionAllowed_self (v : Nat × Nat × Nat) : unicodeVersionAllowed v v :=
  Or.inr ⟨rfl, Or.inr ⟨rfl, Nat.le_refl _⟩⟩

/-- A later version is allowed. -/
theorem unicodeVersionAllowed_of_le {a b : Nat × Nat × Nat} (h : a ≤ b) :
    unicodeVersionAllowed a b := h

/-- [intro.compliance.general] (1.10): a conforming implementation may have
extensions (including additional library functions), provided they do not alter
the behavior of any well-formed program. -/
structure Extension where
  /-- Name of the extension. -/
  name : String
  /-- Whether the extension alters the behavior of some well-formed program. -/
  altersWellFormedProgram : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Extensions of a conforming implementation. -/
def ExtensionsConforming (E : List Extension) : Prop :=
  ∀ e ∈ E, e.altersWellFormedProgram = false

/-- An extension that alters the behavior of a well-formed program is not
allowed. -/
theorem not_extensionsConforming_of_alters {E : List Extension} {e : Extension}
    (he : e.altersWellFormedProgram = true) (hm : e ∈ E) : ¬ ExtensionsConforming E :=
  fun h => by rw [h e hm] at he; exact absurd he (by decide)

/-- Programs that use extensions that are ill-formed according to this document
are required to be diagnosed; having done so, the implementation can compile
and execute them. -/
theorem diagnostic_required_for_illFormedExtensionUse {p : ProgramFacts}
    (h : p.hasDiagnosableViolation = true) : p.diagnosticRequired = true := by
  simp only [ProgramFacts.diagnosticRequired, h, Bool.true_or]

/-- [intro.compliance.general] (1.11): each implementation shall include
documentation that identifies all conditionally-supported constructs it does
not support and defines all locale-specific characteristics. -/
structure ImplementationDocumentation where
  /-- Conditionally-supported constructs that are not supported. -/
  unsupportedConditional : List String
  /-- Locale-specific characteristics. -/
  localeSpecific : List String
  /-- Implementation-defined behavior ([intro.abstract] (2)). -/
  implementationDefined : List String
  deriving Repr, DecidableEq, Inhabited

/-- The documentation is complete for a construct that is conditionally
supported in this document. -/
def ImplementationDocumentation.identifies (d : ImplementationDocumentation)
    (c : String) (supported : Bool) : Prop :=
  supported ∨ c ∈ d.unsupportedConditional

/-- A supported construct needs no identification. -/
theorem identifies_of_supported {d : ImplementationDocumentation} {c : String} :
    d.identifies c true := Or.inl rfl

/-- An unsupported construct must be listed. -/
theorem identifies_iff_of_not_supported {d : ImplementationDocumentation} {c : String} :
    d.identifies c false ↔ c ∈ d.unsupportedConditional := by
  simp [ImplementationDocumentation.identifies]

/-- A construct that is unsupported and not listed is not identified. -/
theorem not_identifies_of_not_mem {d : ImplementationDocumentation} {c : String}
    (h : c ∉ d.unsupportedConditional) : ¬ d.identifies c false := by
  rw [identifies_iff_of_not_supported]; exact h
/-- [defns.cond.supp] *conditionally-supported*: program construct that an
implementation is not required to support. -/
structure ConditionalConstruct where
  /-- Name of the construct. -/
  name : String
  /-- Whether the implementation supports it. -/
  supported : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Each implementation documents all conditionally-supported constructs that
it does not support ([intro.compliance.general]). -/
theorem ConditionalConstruct.documented_iff_of_not_supported
    (d : ImplementationDocumentation) (c : ConditionalConstruct) :
    d.identifies c.name c.supported ↔ c.supported ∨ c.name ∈ d.unsupportedConditional := Iff.rfl

/-- A supported construct is identified by the documentation. -/
theorem ConditionalConstruct.identifies_of_supported (d : ImplementationDocumentation)
    (c : ConditionalConstruct) (h : c.supported = true) : d.identifies c.name c.supported := by
  simp [ImplementationDocumentation.identifies, h]


end CppStd.Intro.Part01
