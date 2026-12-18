import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Integer
import CppStd.Lex.Token
import CppStd.Grammar

/-!
# [lex.icon] Integer literals
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.icon]/1: an integer literal, as parsed by the grammar of the
subclause: `decimal-literal`, `octal-literal`, `hexadecimal-literal` and
`binary-literal`, each with an optional `integer-suffix`. -/
abbrev IntegerLiteral := CppStd.Lex.IntegerLiteral

/-- [lex.icon]/1: `integer-suffix`: an unsigned-suffix and/or one of the
length suffixes `l`, `ll`, `z` in any combination that is not
duplicated ([lex.icon]/1: "If an integer literal cannot be represented by
any type in its list ... the program is ill-formed"; a malformed suffix is
not a `pp-number` that is an integer literal). -/
theorem suffix_wellFormed_examples :
    ["10lL", "10uu", "10zZ"].all (fun s => parseIntegerLiteral s = none) = true := by decide

/-- [lex.icon]/2: the value of an integer literal is determined by its
base and digits, with `'` separators ignored. -/
theorem value_examples :
    ["12", "0o14", "0XC", "0b1100"].all (fun s => (parseIntegerLiteral s).map (·.value) = some 12) = true
    := by decide

theorem value_examples_large :
    ["1048576", "1'048'576", "0X100000", "0x10'0000", "0O0004000000", "0o0'004'000'000"].all
      (fun s => (parseIntegerLiteral s).map (·.value) = some 1048576) = true := by decide

/-- [lex.icon]/2: `1''0`, `08`, `0x` and `1'` are not integer literals. -/
theorem illFormed_examples :
    ["1''0", "08", "0x", "1'"].all (fun s => parseIntegerLiteral s = none) = true := by decide

/-- The decimal literal `0` is an octal literal with value zero. -/
theorem zero_is_octal_zero : (parseIntegerLiteral "0").map (·.kind) = some (.octal false) := by decide

/-- [lex.icon]/2: `67'5'ap` is not an integer literal (an `a` follows). -/
-- [lex.icon]/2: an `a` cannot appear in an integer literal. -/
theorem not_literal_a : parseIntegerLiteral "67'5ap" = none := by decide

/-- [lex.icon]/2 note: a literal's type depends only on its form and value,
not on the identity of the value as a base-10 number; `18446744073709551615`
and `0xFFFFFFFFFFFFFFFF` denote the same value. -/
theorem same_value_decimal_hex :
    (parseIntegerLiteral "18446744073709551615").map (·.value)
      = (parseIntegerLiteral "0xFFFFFFFFFFFFFFFF").map (·.value) := by decide

/-- The result of typing an integer literal. -/
abbrev LitTypeResult := CppStd.Lex.LitTypeResult

/-- [lex.icon]/3: Table [lex.icon.type] (candidate types), expressed as the
function `candidateTypes` over the suffix and base. -/
abbrev candidateTypes := CppStd.Lex.candidateTypes

/-- The type of an integer literal is the first type in its list that can
represent the value; the implementation picks the widths. -/
abbrev typeOfIntegerLiteral := CppStd.Lex.typeOfIntegerLiteral

/-- The LP64 widths, used in the draft's examples. -/
abbrev lp64 := CppStd.Lex.lp64

/-- [lex.icon]/2 example: `2147483648` has type `long`, `0x80000000` has
type `unsigned int`, on an LP64 implementation. -/
theorem example_2147483648 :
    (parseIntegerLiteral "2147483648").map (typeOfIntegerLiteral lp64) = some (.standard .long)
    ∧ (parseIntegerLiteral "0x80000000").map (typeOfIntegerLiteral lp64) = some (.standard .uint)
    := by decide

/-- [lex.icon]/3: a decimal literal too large for `long long` may use an
extended signed type, otherwise the program is ill-formed. -/
theorem example_too_large :
    (parseIntegerLiteral "18446744073709551615").map (typeOfIntegerLiteral lp64)
      = some (.extendedOrIllFormed (some true)) := by decide

/-- [lex.icon]/4: `18446744073709551616z` has no extended type available and
is ill-formed. -/
theorem example_size_too_large :
    (parseIntegerLiteral "18446744073709551616z").map (typeOfIntegerLiteral lp64) = some .illFormed
    := by decide

/-- [lex.icon]/3: the chosen standard type is in the list, represents the
value, and is the first such. -/
theorem typeOfIntegerLiteral_standard (W : LitIntWidths) (l : IntegerLiteral) (t : LitIntType)
    (h : typeOfIntegerLiteral W l = .standard t) :
    t ∈ candidateTypes (l.kind == .decimal) l.suffix ∧ W.representable t l.value = true :=
  CppStd.Lex.typeOfIntegerLiteral_standard W l t h

/-- [lex.icon]/3, /4: a literal is ill-formed only when no type in its list
can represent its value and no extended type is available. -/
def LitTypeResult.conformance : LitTypeResult → Conformance
  | .standard _ => .wellFormed
  | .extendedOrIllFormed _ => .wellFormed
  | .illFormed => .illFormed

theorem LitTypeResult.conformance_eq_illFormed (r : LitTypeResult) :
    r.conformance = Conformance.illFormed ↔ r = LitTypeResult.illFormed := by
  cases r <;> simp [conformance]

/-- The conformance of an integer literal with respect to the widths of an
implementation. -/
def integerLiteralConformance (W : LitIntWidths) (l : IntegerLiteral) : Conformance :=
  LitTypeResult.conformance (typeOfIntegerLiteral W l)

/-- [lex.icon]/4 note: a literal with a `size-suffix` is ill-formed exactly
when no type in its list can represent its value. -/
theorem illFormed_iff_no_type (W : LitIntWidths) (l : IntegerLiteral)
    (h : l.suffix.length == .size) :
    typeOfIntegerLiteral W l = .illFormed ↔
      ¬ (candidateTypes (l.kind == .decimal) l.suffix).any (fun t => W.representable t l.value) := by
  simp only [typeOfIntegerLiteral]
  unfold CppStd.Lex.typeOfIntegerLiteral
  simp only [h, reduceIte]
  split
  · rename_i t ht
    obtain ⟨htp, as, bs, heq, _⟩ := List.find?_eq_some_iff_append.mp ht
    simp only [reduceCtorEq, false_iff]
    refine fun h => h (List.any_eq_true.mpr ⟨t, ?_, htp⟩)
    simp only [candidateTypes]
    rw [heq]
    simp
  · rename_i ht
    refine iff_of_true rfl ?_
    intro ha
    obtain ⟨t, hm, hr⟩ := List.any_eq_true.mp ha
    exact (List.find?_eq_none.mp ht) t hm hr

/-- The conformance of a `size-suffix` literal. -/
theorem sizeSuffix_conformance_iff (W : LitIntWidths) (l : IntegerLiteral)
    (h : l.suffix.length == .size) :
    integerLiteralConformance W l = .illFormed ↔
      ¬ (candidateTypes (l.kind == .decimal) l.suffix).any (fun t => W.representable t l.value) := by
  simp only [integerLiteralConformance, LitTypeResult.conformance_eq_illFormed, typeOfIntegerLiteral,
    illFormed_iff_no_type W l h]

theorem sizeSuffix_illFormed (W : LitIntWidths) (l : IntegerLiteral) (h : l.suffix.length == .size)
    (hn : (candidateTypes (l.kind == .decimal) l.suffix).all (fun t => !W.representable t l.value)) :
    integerLiteralConformance W l = .illFormed := by
  rw [sizeSuffix_conformance_iff W l h]
  intro ha
  obtain ⟨t, hm, hr⟩ := List.any_eq_true.mp ha
  have h1 := List.all_eq_true.mp hn t hm
  rw [hr] at h1
  exact absurd h1 (by decide)

/-- [lex.icon]/5: an `unprefixed-octal-literal` other than `0` is
deprecated ([depr.octal]). -/
abbrev isDeprecated := CppStd.Lex.IntegerLiteral.isDeprecated

theorem deprecation_examples : isDeprecated "017" && !isDeprecated "0" := by decide

end CppStd.Lex.Part01
