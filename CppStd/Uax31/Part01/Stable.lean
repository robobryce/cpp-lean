import CppStd.Uax31.Part01.Syntax

/-!
# [uaxid.def.stable] R1b Stable identifiers, [uaxid.immutable] R2 Immutable identifiers

Both requirements concern the identifier syntax across versions of the
Unicode Standard; the versions are modelled as a function from version
numbers to property assignments.
-/

namespace CppStd.Uax31.Part01

/-- Successive versions of the Unicode Standard, each with its own assignment
of the identifier properties ([uaxid.def.stable]/1). -/
abbrev UnicodeVersions := Nat → UnicodeProperties

/-- The C++ identifier syntax under the property assignments of version `v`. -/
def cppProfileAt (P : UnicodeVersions) (v : Nat) : Uax31Syntax := cppProfile (P v)

/-! ## [uaxid.def.stable] R1b -/

/-- [uaxid.def.stable]/1 (UAX31-R1b): once a string qualifies as an
identifier, it does so in all future versions of the Unicode Standard. -/
def IdentifierStability (P : UnicodeVersions) : Prop :=
  ∀ v v', v ≤ v' → ∀ s, (cppProfileAt P v).accepts s = true →
    (cppProfileAt P v').accepts s = true

/-- Stability of the `XID_Start` and `XID_Continue` properties across
versions, as guaranteed for these properties by UAX #31 ([uaxid.def.stable]/2:
"C++ does not make this guarantee, except to the extent that UAX #31
guarantees the stability of the XID_Start and XID_Continue properties"). -/
structure XidStability (P : UnicodeVersions) : Prop where
  /-- A character with `XID_Start` in some version has it in every later one. -/
  start : ∀ v v' c, v ≤ v' → (P v).xidStart c = true → (P v').xidStart c = true
  /-- A character with `XID_Continue` in some version has it in every later one. -/
  cont : ∀ v v' c, v ≤ v' → (P v).xidContinue c = true → (P v').xidContinue c = true

/-- A string whose first character has `XID_Start` and whose other
characters have `XID_Continue` under `U`: the strings whose status as
identifiers follows from the stability of the XID properties alone. -/
def XidIdentifier (U : UnicodeProperties) (s : List Char) : Prop :=
  ∃ c cs, s = c :: cs ∧ U.xidStart c = true ∧ ∀ d ∈ cs, U.xidContinue d = true

/-- [uaxid.def.stable]/2: the extent of the guarantee C++ has. If `XID_Start`
and `XID_Continue` are stable across versions, every identifier made only of
XID-qualified characters remains an identifier in every later version. -/
theorem xidIdentifiers_stable (P : UnicodeVersions) (h : XidStability P) {v v' : Nat}
    (hle : v ≤ v') {s : List Char} (hs : XidIdentifier (P v) s) :
    (cppProfileAt P v').accepts s = true := by
  simp only [cppProfileAt]
  rw [accepts_eq_simpleSyntax (cppProfile_medial (P v'))]
  obtain ⟨c, cs, rfl, hc, hcs⟩ := hs
  simp only [simpleSyntax, cppProfile, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨Or.inl (Or.inl (h.start v v' c hle hc)), ?_⟩
  simp only [List.all_eq_true]
  intro d hd
  simp only [Bool.or_eq_true]
  exact Or.inl (Or.inr (h.cont v v' d hle (hcs d hd)))

/-- Stability of all four properties the C++ profile depends on. -/
structure ProfileStability (P : UnicodeVersions) : Prop where
  /-- `XID_Start` is stable. -/
  xidStart : ∀ v v' c, v ≤ v' → (P v).xidStart c = true → (P v').xidStart c = true
  /-- `XID_Continue` is stable. -/
  xidContinue : ∀ v v' c, v ≤ v' → (P v).xidContinue c = true → (P v').xidContinue c = true
  /-- `ID_Compat_Math_Start` is stable. -/
  mathStart : ∀ v v' c, v ≤ v' → (P v).idCompatMathStart c = true → (P v').idCompatMathStart c = true
  /-- `ID_Compat_Math_Continue` is stable. -/
  mathContinue : ∀ v v' c, v ≤ v' → (P v).idCompatMathContinue c = true →
    (P v').idCompatMathContinue c = true

/-- If all four properties are stable, the C++ identifier syntax is stable
(R1b is met). Only the first two are guaranteed by UAX #31, which is why
[uaxid.def.stable]/2 does not claim R1b. -/
theorem profileStability_implies_identifierStability (P : UnicodeVersions)
    (h : ProfileStability P) : IdentifierStability P := by
  intro v v' hle s hs
  refine accepts_mono (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) hs
  · simp only [cppProfileAt, cppProfile, Bool.or_eq_true] at hc ⊢
    by_cases h1 : (P v).xidStart c = true
    · exact Or.inl (Or.inl (h.xidStart v v' c hle h1))
    · by_cases h2 : (P v).idCompatMathStart c = true
      · exact Or.inl (Or.inr (h.mathStart v v' c hle h2))
      · exact hc.elim (fun h => absurd h (by simp [h1, h2])) (fun h => Or.inr h)
  · simp only [cppProfileAt, cppProfile, Bool.or_eq_true] at hc ⊢
    by_cases h1 : (P v).xidStart c = true
    · exact Or.inl (Or.inl (Or.inl (Or.inl (h.xidStart v v' c hle h1))))
    · by_cases h2 : (P v).idCompatMathStart c = true
      · exact Or.inl (Or.inl (Or.inl (Or.inr (h.mathStart v v' c hle h2))))
      · by_cases h3 : (c == '_') = true
        · exact Or.inl (Or.inl (Or.inr h3))
        · by_cases h4 : (P v).xidContinue c = true
          · exact Or.inl (Or.inr (h.xidContinue v v' c hle h4))
          · by_cases h5 : (P v).idCompatMathContinue c = true
            · exact Or.inr (h.mathContinue v v' c hle h5)
            · simp only [h1, h2, h3, h4, h5] at hc
              exact absurd hc (by simp)
  · simp only [cppProfileAt, cppProfile_medial] at hc
    exact absurd hc (by simp)

/-- A counterexample showing that XID stability alone does not give R1b: a
character of the Mathematical Compatibility Notation profile may disappear
from the profile in a later version. -/
def dropMathVersions : UnicodeVersions := fun v =>
  if v = 0 then demoUnicode else { demoUnicode with idCompatMathStart := fun _ => false }

theorem dropMathVersions_xid (v : Nat) (c : Char) :
    (dropMathVersions v).xidStart c = demoUnicode.xidStart c ∧
      (dropMathVersions v).xidContinue c = demoUnicode.xidContinue c := by
  simp only [dropMathVersions]
  split <;> simp

example : XidStability dropMathVersions := by
  refine ⟨?_, ?_⟩
  · intro v v' c hle hc
    rw [(dropMathVersions_xid v c).1] at hc
    rw [(dropMathVersions_xid v' c).1]
    exact hc
  · intro v v' c hle hc
    rw [(dropMathVersions_xid v c).2] at hc
    rw [(dropMathVersions_xid v' c).2]
    exact hc

/-- [uaxid.def.stable]/2: the identifier `"∂"` qualifies under version 0 of
this sequence of versions and not under version 1, although the XID properties
are stable: the guarantee of [uaxid.def.stable]/2 does not extend to R1b. -/
example : ¬ IdentifierStability dropMathVersions := by
  intro h
  have h₀ : (cppProfileAt dropMathVersions 0).accepts "∂".toList = true := by decide
  have h₁ := h 0 1 (by decide) _ h₀
  exact absurd h₁ (by decide)

/-! ## [uaxid.immutable] R2 Immutable identifiers -/

/-- [uaxid.immutable]/1: "the set of identifiers will never change": a string
qualifies as an identifier in one version iff in every version. -/
def IdentifierSetFixed (P : UnicodeVersions) : Prop :=
  ∀ v v' s, (cppProfileAt P v).accepts s = (cppProfileAt P v').accepts s

/-- [uaxid.immutable]/1: "by fixing the set of code points allowed in
identifiers forever" — the lexical classes of the C++ profile are the same in
every version of the Unicode Standard. -/
def IdentifierClassesFixed (P : UnicodeVersions) : Prop :=
  ∀ v v' c, (P v).xidStart c = (P v').xidStart c ∧ (P v).xidContinue c = (P v').xidContinue c ∧
    (P v).idCompatMathStart c = (P v').idCompatMathStart c ∧
    (P v).idCompatMathContinue c = (P v').idCompatMathContinue c

/-- The set of code points allowed in identifiers under version `v`: the
`<Continue>` class, which includes the `<Start>` class. -/
def allowedCodePoints (P : UnicodeVersions) (v : Nat) : Char → Bool := (cppProfileAt P v).cont

/-- [uaxid.immutable]/1: fixing the lexical classes fixes the set of code
points allowed in identifiers. -/
theorem classesFixed_implies_codePointsFixed (P : UnicodeVersions)
    (h : IdentifierClassesFixed P) (v v' : Nat) (c : Char) :
    allowedCodePoints P v c = allowedCodePoints P v' c := by
  simp only [allowedCodePoints, cppProfileAt, cppProfile, (h v v' c).1, (h v v' c).2.1,
    (h v v' c).2.2.1, (h v v' c).2.2.2]

/-- [uaxid.immutable]/1: fixing the lexical classes fixes the set of identifiers. -/
theorem classesFixed_implies_setFixed (P : UnicodeVersions) (h : IdentifierClassesFixed P) :
    IdentifierSetFixed P := by
  intro v v' s
  refine accepts_congr (P := cppProfileAt P v) (Q := cppProfileAt P v') (fun c => ?_) (fun c => ?_)
    (fun c => rfl) s
  · simp only [cppProfileAt, cppProfile, (h v v' c).1, (h v v' c).2.2.1]
  · simp only [cppProfileAt, cppProfile, (h v v' c).1, (h v v' c).2.2.1, (h v v' c).2.1,
      (h v v' c).2.2.2]

/-- R2 (immutable identifiers) entails R1b (stable identifiers). -/
theorem setFixed_implies_stable (P : UnicodeVersions) (h : IdentifierSetFixed P) :
    IdentifierStability P := by
  intro v v' hle s hs
  rw [← h v v' s]; exact hs

/-- [uaxid.immutable]/2: "As scripts are added to Unicode, additional
characters in those scripts may become available for use in identifiers" — a
sequence of versions in which a new script character becomes available. -/
def addedScriptVersions : UnicodeVersions := fun v =>
  { demoUnicode with
    xidStart := fun c => demoUnicode.xidStart c || (v ≥ 1 && c == 'γ')
    xidContinue := fun c => demoUnicode.xidContinue c || (v ≥ 1 && c == 'γ') }

/-- Under `addedScriptVersions`, `"γx"` is not an identifier in version 0
and is one in version 1. -/
example : (cppProfileAt addedScriptVersions 0).accepts "γx".toList = false ∧
    (cppProfileAt addedScriptVersions 1).accepts "γx".toList = true := by decide

/-- The set of identifiers is not fixed under `addedScriptVersions`: C++ does
not choose to make the guarantee of R2 ([uaxid.immutable]/2). -/
example : ¬ IdentifierSetFixed addedScriptVersions := by
  intro h
  have := h 0 1 "γx".toList
  exact absurd this (by decide)

/-- Versions in which `a` stops being a `<Start>` character (but stays a
`<Continue>` character) after version 0. -/
def movedStartVersions : UnicodeVersions := fun v =>
  if v = 0 then demoUnicode else
    { demoUnicode with xidStart := fun c => demoUnicode.xidStart c && c != 'a' }

/-- `demoUnicode` as a constant sequence of versions. -/
def demoVersions : UnicodeVersions := fun _ => demoUnicode

/-- Fixing only the set of code points allowed in identifiers does not fix
the set of identifiers: the `<Start>` class can still change. Here the set
of code points allowed in identifiers is the same in every version. -/
theorem movedStartVersions_codePointsFixed (v v' : Nat) (c : Char) :
    allowedCodePoints movedStartVersions v c = allowedCodePoints movedStartVersions v' c := by
  have key : ∀ w : Nat, allowedCodePoints movedStartVersions w c =
      allowedCodePoints demoVersions w c := by
    intro w
    simp only [allowedCodePoints, cppProfileAt, cppProfile, movedStartVersions]
    split
    · rfl
    · by_cases hna : c = 'a'
      · subst hna
        simp only [demoUnicode, demoVersions]
        decide
      · have hna' : (c != 'a') = true := by simp [hna]
        simp [hna', demoVersions]
  rw [key v, key v']
  rfl

example : ¬ IdentifierStability movedStartVersions := by
  intro h
  have h₀ : (cppProfileAt movedStartVersions 0).accepts "a".toList = true := by decide
  have h₁ := h 0 1 (by decide) _ h₀
  exact absurd h₁ (by decide)

end CppStd.Uax31.Part01
