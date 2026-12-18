import CppStd.Core

/-!
# Annex D ([depr]): the notion of a deprecated feature

This module holds the shared vocabulary of the Annex: what a *deprecated feature*
is ([depr.general]/2) and what the `deprecated` attribute may be used for in
the library ([depr.general]/2, [dcl.attr.deprecated]). Every subclause of the
Annex instantiates `DeprecatedFeature` with its own notion of "use" and proves
that a use is normative.

[depr.general]/1 ("This Annex describes features of this document that are
specified for compatibility with existing implementations") is a scope
statement with no formal content; the list of features is the set of
subclauses formalized in this unit.
-/

namespace CppStd.Future.Part01

/-- A *deprecated feature* ([depr.general]/2). `A` is the kind of program
construct the feature concerns (a literal spelling, a declaration, an
expression, ...). `isUse` identifies the uses of the feature. The feature is
*normative for the current revision*: a use is a well-formed construct, unless
some other rule of the draft (identified by `otherRule`) makes it ill-formed;
that other rule is never the deprecation itself. -/
structure DeprecatedFeature where
  /-- The kind of construct. -/
  A : Type
  /-- The uses of the feature. -/
  isUse : A → Bool
  /-- Conformance of a construct of kind `A` under all rules of the current
  revision ([intro.compliance]). -/
  conformance : A → Conformance
  /-- A use that is ill-formed by another, separately stated rule. -/
  otherRule : A → Prop
  /-- Normative for the current revision: a use is well-formed, or is
  ill-formed by the separately stated rule. -/
  normative : ∀ a, isUse a = true → conformance a = Conformance.wellFormed ∨ otherRule a

namespace DeprecatedFeature

variable {F : DeprecatedFeature}

/-- No diagnostic is required for a use that is not ill-formed by another
rule: deprecation itself never makes a program ill-formed. -/
theorem not_illFormedNDR (a : F.A) (h : F.isUse a = true) (ho : ¬ F.otherRule a) :
    F.conformance a ≠ Conformance.illFormedNDR ∧ F.conformance a ≠ Conformance.illFormed := by
  rcases F.normative a h with h' | h'
  · simp [h']
  · exact absurd h' ho

end DeprecatedFeature

/-! ## The `deprecated` attribute -/

/-- A library name or entity that an implementation may mark with the
`deprecated` attribute. -/
structure Deprecatable where
  /-- Spelling of the name, e.g. `std::rel_ops::operator!=`. -/
  name : String
  /-- The subclause of Annex D that describes the entity. -/
  annexSubclause : String
  deriving Repr, DecidableEq, Inhabited

/-- The use of a name marked with the attribute. -/
inductive Diagnostic where
  /-- A diagnostic that is not required: an implementation may issue a
  warning ([dcl.attr.deprecated]/2). -/
  | warning (name : String)
  deriving Repr, DecidableEq

/-- [depr.general]/2, last sentence, and [dcl.attr.deprecated]/1–2: an
implementation may declare library names and entities described in this Annex
with the `deprecated` attribute; using such a name is still allowed, and
implementations may issue warnings. -/
structure DeprecatedAttribute where
  /-- The names the implementation marks with the attribute. -/
  marked : Deprecatable → Bool
  /-- Only names described in Annex D may be marked. -/
  marked_in_annex : ∀ d, marked d = true → d.annexSubclause.take 4 = "depr"
  /-- Warnings issued for a list of uses; never an error. -/
  warning : Deprecatable → Bool

/-- Diagnostics an implementation produces for the names a program uses:
one warning per marked name it chooses to warn about. -/
def DeprecatedAttribute.diagnosticsFor (D : DeprecatedAttribute) (uses : List Deprecatable) :
    List Diagnostic :=
  (uses.filter fun d => D.marked d && D.warning d).map (fun d => Diagnostic.warning d.name)

theorem DeprecatedAttribute.mem_diagnosticsFor_iff (D : DeprecatedAttribute) (uses : List Deprecatable)
    (n : String) :
    Diagnostic.warning n ∈ D.diagnosticsFor uses ↔
      ∃ d, d ∈ uses ∧ D.marked d = true ∧ D.warning d = true ∧ n = d.name := by
  simp only [diagnosticsFor, List.mem_map, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨a, ⟨hmem, hm, hw⟩, heq⟩
    exact ⟨a, hmem, hm, hw, (Diagnostic.warning.inj heq).symm⟩
  · rintro ⟨a, hmem, hm, hw, rfl⟩
    exact ⟨a, ⟨hmem, hm, hw⟩, rfl⟩

/-- Using a deprecated library name never requires a diagnostic: the
diagnostics are warnings only, and only for marked names. -/
theorem DeprecatedAttribute.diagnosticsFor_spec (D : DeprecatedAttribute) (uses : List Deprecatable) :
    ∀ d ∈ D.diagnosticsFor uses, ∃ d', d' ∈ uses ∧ D.marked d' = true ∧ d = Diagnostic.warning d'.name := by
  intro d hd
  rcases List.mem_map.1 hd with ⟨d', hmem, rfl⟩
  have h := List.mem_filter.1 hmem
  simp only [Bool.and_eq_true] at h
  exact ⟨d', h.1, h.2.1, rfl⟩

/-- Every warning names an entity of Annex D. -/
theorem DeprecatedAttribute.marked_in_annex' (D : DeprecatedAttribute) (uses : List Deprecatable)
    (d : Diagnostic) (hd : d ∈ D.diagnosticsFor uses) : ∃ d', d' ∈ uses ∧ d'.annexSubclause.take 4 = "depr" := by
  obtain ⟨d', hmem, hmarked, rfl⟩ := D.diagnosticsFor_spec uses d hd
  exact ⟨d', hmem, D.marked_in_annex d' hmarked⟩

end CppStd.Future.Part01
