import CppStd.Uax31.Part01.Eqn

/-!
# [uaxid.eqci] R5 Equivalent case-insensitive identifiers, [uaxid.filterci] R7

This document considers case to be significant in identifier comparison
and does no case folding ([uaxid.eqci]/1, [uaxid.filterci]/1), so neither
R5 nor R7 of UAX #31 applies.
-/

namespace CppStd.Uax31.Part01

/-- Case folding as a per-character map (the simple case folding of the
Unicode Standard, Section 3.13). It is Unicode data, not part of this
document. -/
abbrev CaseFolding := Char → Char

/-- The case-folded form of a character sequence. -/
def foldString (f : CaseFolding) (s : List Char) : List Char := s.map f

/-- UAX31-R5: any two identifiers that have the same case-folded form are
treated as equivalent. -/
def CaseInsensitiveEquiv (f : CaseFolding) (s t : List Char) : Prop :=
  foldString f s = foldString f t

/-- UAX31-R5 conformance of an identifier equivalence relation: it refines
case-insensitive equivalence (identifiers with the same folded form are
equivalent). -/
def R5Conformance (f : CaseFolding) (equiv : List Char → List Char → Prop) : Prop :=
  ∀ s t, CaseInsensitiveEquiv f s t → equiv s t

/-- A single ASCII letter is a C++ identifier. -/
theorem accepts_asciiLetter (U : UnicodeProperties) (F : UnicodeFacts U) (c : Char)
    (h : (('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')) = true) :
    (cppProfile U).accepts [c] = true := by
  rw [accepts_eq_simpleSyntax (cppProfile_medial U)]
  simp only [simpleSyntax, List.all_nil, Bool.and_true]
  simp only [cppProfile]
  rw [F.letters_start c h]
  rfl

/-- The C++ identifier comparison of [uaxid.eqn]/2 (identifiers in NFC are
compared as strings) never identifies two distinct identifiers, whatever the
case folding: the identifiers `"a"` and `"A"` have the same folded form under
a folding that identifies `A` with `a`, yet are not equivalent. -/
theorem cpp_not_R5 (U : UnicodeProperties) (N : Normalization) (f : CaseFolding)
    (hnfc_a : InNFC N ['a']) (hnfc_A : InNFC N ['A']) (hf : f 'A' = f 'a')
    (F : UnicodeFacts U) :
    CaseInsensitiveEquiv f ['a'] ['A'] ∧ ¬ IdentifierEquiv N ['a'] ['A'] := by
  refine ⟨?_, ?_⟩
  · simp only [CaseInsensitiveEquiv, foldString, List.map_cons, List.map_nil, hf]
  · intro h
    have hs := accepts_asciiLetter U F 'a' (by decide)
    have ht := accepts_asciiLetter U F 'A' (by decide)
    have := (equiv_eq_iff N hnfc_a hnfc_A).mp h
    exact absurd this (by decide)

/-! ## [uaxid.filterci] R7 -/

/-- Characters excluded from case folding (UAX31-R7). -/
abbrev FoldingExclusions := Char → Bool

/-- UAX31-R7: case folding with excluded characters left unfolded. -/
def FilteredCaseInsensitiveEquiv (E : FoldingExclusions) (f : CaseFolding) (s t : List Char) :
    Prop :=
  s.map (fun c => if E c then c else f c) = t.map (fun c => if E c then c else f c)

/-- With no exclusions, filtered case-insensitive equivalence is
case-insensitive equivalence. -/
theorem filteredCaseInsensitiveEquiv_noExclusions (f : CaseFolding) (s t : List Char) :
    FilteredCaseInsensitiveEquiv (fun _ => false) f s t ↔ CaseInsensitiveEquiv f s t := by
  simp only [FilteredCaseInsensitiveEquiv, CaseInsensitiveEquiv, foldString]
  simp

/-- UAX31-R7 conformance of an identifier equivalence relation. -/
def R7Conformance (E : FoldingExclusions) (f : CaseFolding) (equiv : List Char → List Char → Prop) :
    Prop := ∀ s t, FilteredCaseInsensitiveEquiv E f s t → equiv s t

/-- [uaxid.filterci]/1: C++ identifiers are case sensitive, so R7 does not
apply: `"a"` and `"A"`, which have the same (filtered) folded form whenever
neither is excluded, are distinct C++ identifiers. -/
theorem cpp_not_R7 (U : UnicodeProperties) (N : Normalization) (E : FoldingExclusions)
    (f : CaseFolding) (hEa : E 'a' = false) (hEA : E 'A' = false)
    (hnfc_a : InNFC N ['a']) (hnfc_A : InNFC N ['A']) (hf : f 'A' = f 'a')
    (F : UnicodeFacts U) :
    FilteredCaseInsensitiveEquiv E f ['a'] ['A'] ∧ ¬ IdentifierEquiv N ['a'] ['A'] := by
  have h := cpp_not_R5 U N f hnfc_a hnfc_A hf F
  refine ⟨?_, h.2⟩
  simp only [FilteredCaseInsensitiveEquiv, List.map_cons, List.map_nil, hEa, hEA, hf]
  simp

end CppStd.Uax31.Part01
