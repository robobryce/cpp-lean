import CppStd.Core

/-!
# [intro.scope] Scope and [intro.refs] Normative references
-/

namespace CppStd.Intro.Part01

/-! ## [intro.scope]/1 -/

/-- A rule of this document addressed to entities of type `α` (an
implementation, a program, ...): what it imposes on the entity. -/
structure Rule (α : Type) where
  /-- The subclause that states the rule. -/
  label : String
  /-- What the rule imposes. -/
  imposes : α → Prop
  deriving Inhabited

/-- Relaxation of a rule ([intro.scope]/1: "other requirements and relaxations
of the first requirement appear at various places within this document"): under
the condition `when`, the rule imposes nothing. -/
def Rule.relaxed (r : Rule α) (when : α → Prop) : Rule α :=
  { r with imposes := fun a => when a ∨ r.imposes a }

/-- The language rules: the rules of this document whose addressee is an
implementation of the language. -/
structure LanguageRules (Impl : Type) where
  rules : List (Rule Impl)

/-- The first requirement of this document: an implementation implements \Cpp.
This document defines the language as the conjunction of its language rules. -/
def LanguageRules.implementsLanguage (L : LanguageRules Impl) (I : Impl) : Prop :=
  ∀ r ∈ L.rules, r.imposes I

/-- A relaxation of the first requirement: the language rules apply unless the
relaxation's condition holds. -/
def LanguageRules.relaxed (L : LanguageRules Impl) (when : Impl → Prop) : LanguageRules Impl :=
  { rules := L.rules.map (·.relaxed when) }

theorem Rule.relaxed_imposes (r : Rule α) (when : α → Prop) (a : α) :
    (r.relaxed when).imposes a = (when a ∨ r.imposes a) := rfl

theorem Rule.mem_relaxed {L : LanguageRules Impl} (when : Impl → Prop) {r : Rule Impl} :
    r ∈ (L.relaxed when).rules ↔ ∃ r' ∈ L.rules, r = r'.relaxed when := by
  simp only [LanguageRules.relaxed, List.mem_map]
  exact ⟨fun ⟨a, ha, he⟩ => ⟨a, ha, he.symm⟩, fun ⟨a, ha, he⟩ => ⟨a, ha, he.symm⟩⟩

theorem LanguageRules.relaxed_iff {L : LanguageRules Impl} (when : Impl → Prop) (I : Impl) :
    (L.relaxed when).implementsLanguage I ↔ when I ∨ L.implementsLanguage I := by
  constructor
  · intro h
    rcases Classical.em (when I) with hw | hw
    · exact Or.inl hw
    · right
      intro r hr
      have h' := h (r.relaxed when) (Rule.mem_relaxed when |>.mpr ⟨r, hr, rfl⟩)
      rw [Rule.relaxed_imposes] at h'
      rcases h' with h1 | h2
      · exact absurd h1 hw
      · exact h2
  · intro hc
    rcases hc with hw | h
    · intro r hr
      rcases Rule.mem_relaxed when |>.mp hr with ⟨r', hr', rfl⟩
      rw [Rule.relaxed_imposes]
      exact Or.inl hw
    · intro r hr
      rcases Rule.mem_relaxed when |>.mp hr with ⟨r', hr', rfl⟩
      rw [Rule.relaxed_imposes]
      exact Or.inr (h r' hr')

/-- Relaxing weakens: an implementation that implements the language also
implements it under any relaxation. -/
theorem LanguageRules.implements_relaxed_of_implements {L : LanguageRules Impl}
    (when : Impl → Prop) {I : Impl} (h : L.implementsLanguage I) :
    (L.relaxed when).implementsLanguage I := by
  rw[relaxed_iff]; exact Or.inr h

/-- When the relaxation's condition holds for an implementation, the relaxed
requirement holds regardless of the language rules. -/
theorem LanguageRules.relaxed_of_condition {L : LanguageRules Impl}
    (when : Impl → Prop) {I : Impl} (h : when I) :
    (L.relaxed when).implementsLanguage I := by
  rw[relaxed_iff]; exact Or.inl h

/-- Under the false condition the relaxation is the original requirement. -/
theorem LanguageRules.relaxed_false {L : LanguageRules Impl} (I : Impl) :
    (L.relaxed fun _ => False).implementsLanguage I ↔ L.implementsLanguage I := by
  simp only [relaxed_iff, false_or]

/-- Relaxations compose, and the order of two relaxations does not matter. -/
theorem LanguageRules.relaxed_comm (L : LanguageRules Impl) (p q : Impl → Prop) :
    (L.relaxed p).relaxed q = (L.relaxed q).relaxed p := by
  have h : ∀ r : Rule Impl, (r.relaxed p).relaxed q = (r.relaxed q).relaxed p := by
    intro ⟨l, f⟩
    simp only [Rule.relaxed]
    congr 1
    funext a
    simp [or_left_comm]
  simp only [LanguageRules.relaxed, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  exact h r

/-! ## [intro.refs]/1 -/

/-- Whether a normative reference is dated (only the edition cited applies) or
undated (the latest edition, including any amendments, applies). -/
inductive Edition where
  /-- A dated reference: the cited edition is the one that applies. -/
  | dated (edition : String)
  /-- An undated reference: the latest edition including any amendments
  applies. -/
  | undated
  deriving Repr, DecidableEq, Inhabited

/-- An edition of an external document, with the amendments it includes. -/
structure ExternalEdition where
  identifier : String
  /-- Number of amendments included. -/
  amendments : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Which edition of a normative reference constitutes requirements of this
document. -/
def Edition.applicable (e : Edition) (ed : ExternalEdition) : Prop :=
  match e with
  | .dated d => ed.identifier = d
  | .undated => True

/-- A document referred to in the text such that some or all of its content
constitutes requirements of this document. -/
structure NormativeReference where
  /-- Designation, e.g. "ISO 8601-1:2019". -/
  designation : String
  title : String
  edition : Edition
  deriving Repr, DecidableEq, Inhabited

/-- Table of [intro.refs]/1: the normative references, ISO documents in
numerical order followed by other international standards. -/
def normativeReferences : List NormativeReference :=
  [ { designation := "ISO/IEC 2382", title := "Information technology --- Vocabulary",
      edition := .undated },
    { designation := "ISO 8601-1:2019",
      title := "Date and time --- Representations for information interchange --- Part 1: Basic rules",
      edition := .dated "2019" },
    { designation := "ISO/IEC 9899:2024",
      title := "Information technology --- Programming languages --- C",
      edition := .dated "2024" },
    { designation := "ISO/IEC/IEEE 9945:2009",
      title := "Information Technology --- Portable Operating System Interface (POSIX), Base Specifications, Issue 7",
      edition := .dated "2009" },
    { designation := "ISO/IEC/IEEE 9945:2009/Cor 1:2013",
      title := "POSIX Base Specifications, Issue 7 --- Technical Corrigendum 1",
      edition := .dated "2013" },
    { designation := "ISO/IEC/IEEE 9945:2009/Cor 2:2017",
      title := "POSIX Base Specifications, Issue 7 --- Technical Corrigendum 2",
      edition := .dated "2017" },
    { designation := "ISO/IEC 60559",
      title := "Information technology --- Microprocessor Systems --- Floating-Point arithmetic",
      edition := .undated },
    { designation := "ISO 80000-2", title := "Quantities and units --- Part 2: Mathematics",
      edition := .undated },
    { designation := "ECMA-262",
      title := "ECMAScript Language Specification, Standard Ecma-262, third edition, 1999",
      edition := .dated "1999" },
    { designation := "Unicode Standard, Version 15.1.0", title := "The Unicode Standard",
      edition := .dated "15.1.0" } ]

/-- ISO documents precede the other international standards in the list. -/
def NormativeReference.isIso (r : NormativeReference) : Bool :=
  r.designation.startsWith "ISO"

#guard normativeReferences.length == 10
#guard normativeReferences.all fun r => r.isIso || r.designation == "ECMA-262" ||
  r.designation.startsWith "Unicode"
-- the ISO documents come first, in the order of the table
#guard (normativeReferences.take 8).all NormativeReference.isIso
#guard !(normativeReferences.drop 8).any NormativeReference.isIso

/-- The dated references are exactly those whose cited edition applies. -/
theorem Edition.applicable_dated (d : String) (ed : ExternalEdition) :
    (.dated d : Edition).applicable ed ↔ ed.identifier = d := Iff.rfl

/-- An undated reference applies to every edition; the latest one, amendments
included, is the one that constitutes requirements. -/
theorem Edition.applicable_undated (ed : ExternalEdition) :
    (.undated : Edition).applicable ed ↔ True := Iff.rfl

end CppStd.Intro.Part01
