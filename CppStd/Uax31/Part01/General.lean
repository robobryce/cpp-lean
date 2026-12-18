import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Token

/-!
# [uaxid.general] Conformance with UAX #31 — general

This annex compares the C++ rules for identifiers with the requirements
R1–R8 of Unicode Standard Annex #31 ("Unicode Identifier and Pattern Syntax").
The Unicode data itself is not part of the C++ working draft, so it is modelled
as explicit parameters here.
-/

namespace CppStd.Uax31.Part01

/-! ## The requirements of UAX #31 -/

/-- The requirements of UAX #31 that [uaxid] discusses, in the order in which
the annex lists them ([uaxid.general]/1 and the subclause headings). -/
inductive Requirement where
  /-- R1 Default identifiers ([uaxid.def]). -/
  | R1
  /-- R1b Stable identifiers ([uaxid.def.stable]). -/
  | R1b
  /-- R2 Immutable identifiers ([uaxid.immutable]). -/
  | R2
  /-- R3 Pattern_White_Space and Pattern_Syntax characters ([uaxid.pattern]). -/
  | R3
  /-- R4 Equivalent normalized identifiers ([uaxid.eqn]). -/
  | R4
  /-- R5 Equivalent case-insensitive identifiers ([uaxid.eqci]). -/
  | R5
  /-- R6 Filtered normalized identifiers ([uaxid.filter]). -/
  | R6
  /-- R7 Filtered case-insensitive identifiers ([uaxid.filterci]). -/
  | R7
  /-- R8 Hashtag identifiers ([uaxid.hashtag]). -/
  | R8
  deriving Repr, DecidableEq, Inhabited

/-- How this document stands with respect to a requirement of UAX #31
([uaxid.general]/1: "conforms", "alternatives not taken", "does not apply"). -/
inductive ConformanceStatus where
  /-- The document conforms by meeting the requirement. -/
  | conforms
  /-- The requirement offers a choice and the document does not choose it. -/
  | alternativeNotTaken
  /-- The requirement does not apply to this document. -/
  | notApplicable
  deriving Repr, DecidableEq, Inhabited

/-- [uaxid.general]/1 together with the individual subclauses: this document
conforms by meeting R1 and R4; R1b, R2, R3 and R6 are alternatives not taken;
R5, R7 and R8 do not apply. -/
def conformanceStatus : Requirement → ConformanceStatus
  | .R1 => .conforms
  | .R1b => .alternativeNotTaken
  | .R2 => .alternativeNotTaken
  | .R3 => .alternativeNotTaken
  | .R4 => .conforms
  | .R5 => .notApplicable
  | .R6 => .alternativeNotTaken
  | .R7 => .notApplicable
  | .R8 => .notApplicable

/-- [uaxid.general]/1: the requirements met are exactly R1 and R4. -/
theorem conformanceStatus_conforms_iff (r : Requirement) :
    conformanceStatus r = .conforms ↔ r = .R1 ∨ r = .R4 := by
  cases r <;> decide

/-- [uaxid.general]/1: every requirement not met is either an alternative
not taken or does not apply. -/
theorem conformanceStatus_otherwise (r : Requirement) (h : conformanceStatus r ≠ .conforms) :
    conformanceStatus r = .alternativeNotTaken ∨ conformanceStatus r = .notApplicable := by
  cases r <;> first
    | (exact absurd rfl h)
    | decide

/-- The requirements in the order of [uaxid.general]/1's list ("also listed
below"). -/
def requirements : List Requirement :=
  [.R1, .R1b, .R2, .R3, .R4, .R5, .R6, .R7, .R8]

/-- Every requirement of UAX #31 discussed in the annex is in the list. -/
theorem requirements_complete (r : Requirement) : r ∈ requirements := by
  cases r <;> decide

theorem requirements_nodup : requirements.Nodup := by decide

/-! ## Unicode character properties -/

/-- The Unicode Character Database properties that the identifier rules of
[lex.name] and the profiles of [uaxid.def.general]/1 depend on. Their
assignments are defined by the Unicode Standard ([UAX44], UAX #31), not by
this document, so they are parameters. -/
structure UnicodeProperties where
  /-- `XID_Start` ([lex.name], [uaxid.def.general]/1). -/
  xidStart : Char → Bool
  /-- `XID_Continue` ([lex.name], [uaxid.def.general]/1). -/
  xidContinue : Char → Bool
  /-- `ID_Compat_Math_Start`: ∂, ∇, their mathematical style variants and ∞
  (UAX #31, Mathematical Compatibility Notation profile). -/
  idCompatMathStart : Char → Bool
  /-- `ID_Compat_Math_Continue`: `ID_Compat_Math_Start` plus subscript and
  superscript digits and signs with mathematical use (UAX #31, section 7.1). -/
  idCompatMathContinue : Char → Bool
  deriving Inhabited

/-- The `UnicodeData` of [lex.name] determined by a set of Unicode properties:
`identifier-start` has `XID_Start` or `ID_Compat_Math_Start`, and
`identifier-continue` has `XID_Continue` or `ID_Compat_Math_Continue`
([lex.name] grammar, [uaxid.def.general]/2). The remaining fields belong to
[lex.universal.char] and [lex.charset] and are passed through. -/
def UnicodeProperties.toLex (U : UnicodeProperties) (named : String → Option Char)
    (isControl : Char → Bool) (isNFC : List Char → Bool) : CppStd.Lex.UnicodeData where
  idStart := fun c => U.xidStart c || U.idCompatMathStart c
  idContinue := fun c => U.xidContinue c || U.idCompatMathContinue c
  named := named
  isControl := isControl
  isNFC := isNFC

theorem toLex_idStart (U : UnicodeProperties) m ctrl nfc (c : Char) :
    (U.toLex m ctrl nfc).idStart c = (U.xidStart c || U.idCompatMathStart c) := rfl

theorem toLex_idContinue (U : UnicodeProperties) m ctrl nfc (c : Char) :
    (U.toLex m ctrl nfc).idContinue c = (U.xidContinue c || U.idCompatMathContinue c) := rfl

/-- Illustrative Unicode data for checks: ASCII letters, digits and `_` have the
properties they have in the Unicode Standard; `β` (U+03B2) stands for a
non-ASCII script character and `∂` (U+2202) for a character of the
Mathematical Compatibility Notation profile. -/
def demoUnicode : UnicodeProperties where
  xidStart := fun c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == 'β'
  xidContinue := fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_' || c == 'β'
  idCompatMathStart := fun c => c == '∂'
  idCompatMathContinue := fun c => c == '∂'

/-- Pointwise equal predicates give equal `List.all`. -/
theorem List.all_congr_pointwise {α : Type} {p q : α → Bool} (h : ∀ a, p a = q a) (l : List α) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons, h a, ih]

end CppStd.Uax31.Part01
