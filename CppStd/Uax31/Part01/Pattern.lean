import CppStd.Uax31.Part01.General

/-!
# [uaxid.pattern] R3 Pattern_White_Space and Pattern_Syntax characters

UAX #31 R3 asks a formal language to describe which characters it treats as
whitespace and which as syntactically significant during lexing and parsing,
and to base that on the `Pattern_White_Space` and `Pattern_Syntax`
properties. This document does not claim conformance ([uaxid.pattern]/2).
-/

namespace CppStd.Uax31.Part01

/-- How a language uses translation characters when lexing and parsing
([uaxid.pattern]/1): the characters interpreted as whitespace, those
interpreted as end of line, and those with syntactic significance. -/
structure CharUse where
  /-- Characters interpreted as whitespace between tokens. -/
  whitespace : Char → Bool
  /-- Characters interpreted as end of line. -/
  endOfLine : Char → Bool
  /-- Characters that are syntactically significant (not part of identifiers,
  literals, or whitespace). -/
  syntaxChars : Char → Bool
  deriving Inhabited

/-- The `Pattern_White_Space` and `Pattern_Syntax` properties of UAX #31
(section 4). Their assignments are Unicode data. -/
structure PatternProperties where
  /-- `Pattern_White_Space`. -/
  patternWhiteSpace : Char → Bool
  /-- `Pattern_Syntax`. -/
  patternSyntax : Char → Bool
  deriving Inhabited

/-- The characters that UAX31-R3a-1 requires to be interpreted as end of
line: U+000A, U+000B, U+000C, U+000D, U+0085, U+2028 and U+2029. -/
def requiredEndOfLine : List Char :=
  ['\n', '\x0b', '\x0c', '\r', '\x85', '\u2028', '\u2029']

/-- UAX31-R3a: the characters interpreted as whitespace are exactly the
`Pattern_White_Space` characters, and every required end-of-line character
is interpreted as end of line. -/
def PatternWhiteSpaceConformance (pp : PatternProperties) (use : CharUse) : Prop :=
  (∀ c, use.whitespace c = pp.patternWhiteSpace c) ∧
    ∀ c ∈ requiredEndOfLine, use.endOfLine c = true

/-- UAX31-R3b: the characters with syntactic significance are exactly the
`Pattern_Syntax` characters. -/
def PatternSyntaxConformance (pp : PatternProperties) (use : CharUse) : Prop :=
  ∀ c, use.syntaxChars c = pp.patternSyntax c

/-- UAX31-R3: both R3a and R3b. -/
def PatternConformance (pp : PatternProperties) (use : CharUse) : Prop :=
  PatternWhiteSpaceConformance pp use ∧ PatternSyntaxConformance pp use

theorem PatternConformance.whitespace (pp : PatternProperties) {use : CharUse}
    (h : PatternConformance pp use) : PatternWhiteSpaceConformance pp use := h.1

theorem PatternConformance.syntax (pp : PatternProperties) {use : CharUse}
    (h : PatternConformance pp use) : PatternSyntaxConformance pp use := h.2

/-- A character with `Pattern_White_Space` that the language does not treat
as whitespace rules out R3a. -/
theorem not_patternWhiteSpaceConformance_of_notWhitespace (pp : PatternProperties)
    (use : CharUse) (c : Char) (hw : pp.patternWhiteSpace c = true)
    (hn : use.whitespace c = false) : ¬ PatternWhiteSpaceConformance pp use := by
  rintro ⟨h, _⟩
  rw [h c] at hn
  exact absurd hw (by rw [hn]; simp)

/-- A character the language treats as whitespace that lacks
`Pattern_White_Space` rules out R3a. -/
theorem not_patternWhiteSpaceConformance_of_notPattern (pp : PatternProperties)
    (use : CharUse) (c : Char) (hw : use.whitespace c = true)
    (hn : pp.patternWhiteSpace c = false) : ¬ PatternWhiteSpaceConformance pp use := by
  rintro ⟨h, _⟩
  rw [h c] at hw
  exact absurd hw (by rw [hn]; simp)

/-! ## The default profile of UAX #31 and C++ -/

/-- The default `Pattern_White_Space` set of UAX #31 (section 4.1): U+0009
to U+000D, U+0020, U+0085, U+00A0, U+1680, U+2000 to U+200A, U+2028, U+2029,
U+202F, U+205F and U+3000. -/
def defaultPatternWhiteSpace (c : Char) : Bool :=
  let n := c.toNat
  (0x9 ≤ n && n ≤ 0xD) || n == 0x20 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F ||
    n == 0x205F || n == 0x3000

/-- C++'s use of characters when lexing: the whitespace characters of
[lex.pptoken]/2 (after translation phase 1 no U+000D remains), new-line as
the end of line, and the characters of the operator-or-punctuator spellings as
syntactically significant. -/
def cppCharUse : CharUse where
  whitespace := CppStd.Lex.isWhitespace
  endOfLine := fun c => c == '\n'
  syntaxChars := fun c => CppStd.Lex.operatorsAndPunctuators.any (fun s => s.toList.contains c)

/-- [uaxid.pattern]/2: every C++ whitespace character has
`Pattern_White_Space` in the default profile of UAX #31 … -/
theorem cppWhitespace_subset_defaultPatternWhiteSpace (c : Char)
    (h : CppStd.Lex.isWhitespace c = true) : defaultPatternWhiteSpace c = true := by
  simp only [CppStd.Lex.isWhitespace, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h | h) | h) | h) | h <;> subst h <;> decide

/-- … but U+00A0 NO-BREAK SPACE has `Pattern_White_Space` and is not C++
whitespace. -/
theorem defaultPatternWhiteSpace_nbsp : defaultPatternWhiteSpace '\xA0' = true := by decide

theorem cppWhitespace_nbsp : CppStd.Lex.isWhitespace '\xA0' = false := by decide

/-- [uaxid.pattern]/2: C++'s treatment of whitespace does not meet UAX31-R3a
for the default `Pattern_White_Space` set, so this document does not claim
conformance with R3. -/
theorem cpp_not_patternWhiteSpaceConformance :
    ¬ PatternWhiteSpaceConformance ⟨defaultPatternWhiteSpace, fun _ => false⟩ cppCharUse := by
  refine not_patternWhiteSpaceConformance_of_notWhitespace _ _ '\xA0' defaultPatternWhiteSpace_nbsp ?_
  exact cppWhitespace_nbsp

/-- C++ does meet the end-of-line part of UAX31-R3a for U+000A only; the
other required end-of-line characters are not C++ end-of-line characters. -/
theorem cppEndOfLine_newline : cppCharUse.endOfLine '\n' = true := by decide

theorem cppEndOfLine_nextLine : cppCharUse.endOfLine '\x85' = false := by decide

/-- A `Pattern_Syntax` character that the language does not treat as
syntactically significant rules out R3b. -/
theorem not_patternSyntaxConformance_of_notSyntax (pp : PatternProperties)
    (use : CharUse) (c : Char) (hp : pp.patternSyntax c = true)
    (hn : use.syntaxChars c = false) : ¬ PatternSyntaxConformance pp use := by
  intro h
  rw [h c] at hn
  exact absurd hp (by rw [hn]; simp)

end CppStd.Uax31.Part01
