import CppStd.Uax31.Part01.Syntax

/-!
# [uaxid.eqn] R4 Equivalent normalized identifiers

This document requires identifiers to be in Normalization Form C and regards
identifiers that compare the same under NFC as equivalent
([uaxid.eqn]/2, [lex.name]).
-/

namespace CppStd.Uax31.Part01

/-- Normalization Form C as a function on character sequences. The definition
is owned by the Unicode Standard (UAX #15), not by this document, so it is a
parameter; only the properties the annex relies on are recorded. -/
structure Normalization where
  /-- The Normalization Form C of a character sequence. -/
  nfc : List Char → List Char
  /-- Normalization is idempotent (UAX #15): a string already in NFC is
  unchanged by another application. -/
  idempotent : ∀ s, nfc (nfc s) = nfc s
  /-- The empty string is in NFC. -/
  nfc_nil : nfc [] = []

/-- Whether a character sequence is in Normalization Form C. -/
def InNFC (N : Normalization) (s : List Char) : Prop := N.nfc s = s

/-- A string is in NFC iff it is the normal form of some string. -/
theorem inNFC_iff_isNormalForm (N : Normalization) (s : List Char) :
    InNFC N s ↔ ∃ t, N.nfc t = s := ⟨fun h => ⟨s, h⟩, fun ⟨t, h⟩ => by simp only [InNFC, ← h]; rw [N.idempotent]⟩

/-- [uaxid.eqn]/2: identifiers that compare the same under NFC are
equivalent. -/
def IdentifierEquiv (N : Normalization) (s t : List Char) : Prop := N.nfc s = N.nfc t

/-- The relation of [uaxid.eqn]/2 is an equivalence relation. -/
theorem equiv_refl (N : Normalization) (s : List Char) : IdentifierEquiv N s s := rfl

theorem equiv_symm (N : Normalization) {s t : List Char}
    (h : IdentifierEquiv N s t) : IdentifierEquiv N t s := Eq.symm h

theorem equiv_trans (N : Normalization) {s t u : List Char}
    (h₁ : IdentifierEquiv N s t) (h₂ : IdentifierEquiv N t u) : IdentifierEquiv N s u :=
  Eq.trans h₁ h₂

/-- Every character sequence is equivalent to its normal form. -/
theorem equiv_normalForm (N : Normalization) (s : List Char) :
    IdentifierEquiv N s (N.nfc s) := by simp only [IdentifierEquiv]; rw [N.idempotent]

/-- Equivalence is determined by the normal forms. -/
theorem equiv_normalForms (N : Normalization) (s t : List Char) :
    IdentifierEquiv N (N.nfc s) (N.nfc t) ↔ IdentifierEquiv N s t := by
  simp only [IdentifierEquiv, N.idempotent]

/-- [uaxid.eqn]/2 with [lex.name]/1: since identifiers are required to be in
NFC, two identifiers are equivalent exactly when they are the same string. -/
theorem equiv_eq_iff (N : Normalization) {s t : List Char}
    (h₁ : InNFC N s) (h₂ : InNFC N t) : IdentifierEquiv N s t ↔ s = t := by
  simp only [IdentifierEquiv, InNFC] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-- [uaxid.eqn]/2, [lex.name]/1: the program is ill-formed if an `identifier`
is not in Normalization Form C. -/
def nfcRequirement (N : Normalization) (U : UnicodeProperties) (ids : List (List Char)) :
    CppStd.Requirement where
  holds := ∀ s ∈ ids, (cppProfile U).accepts s = true → InNFC N s
  onViolation := .illFormed

/-- The [lex.name] well-formedness predicate on an identifier whose Unicode
data records NFC conformance through `N`. -/
def lexDataNfc (U : UnicodeProperties) (N : Normalization) (named : String → Option Char)
    (isControl : Char → Bool) : CppStd.Lex.UnicodeData :=
  U.toLex named isControl (fun s => N.nfc s == s)

/-- An identifier is well-formed under [lex.name] iff it has the syntax of
the C++ profile and is in NFC. -/
theorem wellFormedIdentifier_iff (U : UnicodeProperties) (N : Normalization)
    (named : String → Option Char) (isControl : Char → Bool) (F : UnicodeFacts U)
    (s : List Char) :
    CppStd.Lex.WellFormedIdentifier (lexDataNfc U N named isControl) s ↔
      (cppProfile U).accepts s = true ∧ InNFC N s := by
  simp only [CppStd.Lex.WellFormedIdentifier, lexDataNfc]
  rw [← cppProfile_accepts_eq_isIdentifierSyntax' U F named isControl _ s]
  constructor
  · rintro ⟨h₁, h₂⟩; exact ⟨h₁, beq_iff_eq.mp h₂⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨h₁, beq_iff_eq.mpr h₂⟩

/-- Under the requirement of [uaxid.eqn]/2 every identifier of the program is
equivalent to itself as a string, i.e. comparison under NFC is exact. -/
theorem identifiers_equivalent_iff_eq (N : Normalization) (U : UnicodeProperties)
    (ids : List (List Char)) (h : (nfcRequirement N U ids).holds) {s t : List Char}
    (hs : s ∈ ids) (ht : t ∈ ids) (hs' : (cppProfile U).accepts s = true)
    (ht' : (cppProfile U).accepts t = true) : IdentifierEquiv N s t ↔ s = t :=
  equiv_eq_iff N (h s hs hs') (h t ht ht')

end CppStd.Uax31.Part01
