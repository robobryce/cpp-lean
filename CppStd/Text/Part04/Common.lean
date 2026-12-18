import CppStd.Core
import CppStd.Text.Part04.Error

/-!
# Shared vocabulary of the formatting library ([format])

Throughout this unit the character type `charT` ([format.formatter.spec]/2:
either `char` or `wchar_t`) is modelled by `Char`; string literals widened
with `STATICALLY-WIDEN<charT>` are modelled by `lit`.

Grammar productions owned by [format.string.std] (`align`, `width`,
`fill-and-align` and the padding they request) are used by
[format.range.formatter] and [format.tuple]; their semantics as data and the
padding algorithm they imply live here so that both subclauses share them.
-/

namespace CppStd.Text.Part04

/-- A `basic_string_view<charT>` or a widened literal, as a list of `charT`. -/
abbrev Chars := List Char

/-- `STATICALLY-WIDEN<charT>(s)` for an ordinary literal `s`. -/
def lit (s : String) : Chars := s.toList

/-- The exception thrown for invalid format strings or values
([format.error]). -/
abbrev Throws (α : Type) := Except FormatError α

/-! ## Output iterators and output ranges -/

/-- Model of an output iterator `Out` ([iterator.concept.output]) together
with the observation "characters written between two iterator values", which
is what the Formatter requirements of [formatter.requirements] constrain. -/
structure OutIter (Out : Type) where
  /-- `*out++ = c`. -/
  write : Out → Char → Out
  /-- Characters written when advancing from the first iterator to the
  second. -/
  written : Out → Out → Chars
  /-- Nothing is written between an iterator and itself. -/
  written_self : ∀ o, written o o = []
  /-- Differences of iterators are additive. -/
  written_add : ∀ a b c, written a c = written a b ++ written b c
  /-- A single write appends one character. -/
  written_step : ∀ b c, written b (write b c) = [c]

namespace OutIter
variable (O : OutIter Out)

/-- A write appends one character to the output range. -/
theorem written_write (a b : Out) (c : Char) :
    O.written a (O.write b c) = O.written a b ++ [c] := by
  rw [O.written_add a b (O.write b c), O.written_step b c]

/-- If nothing was written from `a` to `b` then nothing is written from
`b` to `a` either. -/
theorem written_nil {a b : Out} (h : O.written a b = []) : O.written b a = [] := by
  have h1 : O.written a a = O.written a b ++ O.written b a := O.written_add a b a
  rw [O.written_self a, h] at h1
  simp at h1
  exact h1

end OutIter

/-! ## `align`, `fill`, `width` ([format.string.std]) -/

/-- `align` ::= `<` | `>` | `^` ([format.string.std]). -/
inductive Align where
  /-- `<`: left. -/
  | left
  /-- `>`: right. -/
  | right
  /-- `^`: center. -/
  | center
  deriving Repr, DecidableEq, Inhabited

/-- `align` is one of `<`, `>`, `^` ([format.string.std]). -/
def Align.ofChar : Char → Option Align
  | '<' => some .left
  | '>' => some .right
  | '^' => some .center
  | _ => none

/-- `width` ::= `positive-integer` | `{` `arg-id?` `}` ([format.string.std]).
A dynamic width names the argument giving the width; `none` is automatic
indexing. -/
inductive Width where
  /-- `positive-integer`. -/
  | lit (n : Nat)
  /-- `{` `arg-id?` `}`. -/
  | dynamic (argId : Option Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `fill`: a character other than `{` or `}` ([format.string.std]). -/
def isFillChar (c : Char) : Bool := c ≠ '{' && c ≠ '}'

/-- `range-fill` / `tuple-fill`: a character other than `{`, `}` or `:`
([format.range.formatter]/2, [format.tuple]/2). -/
def isRangeFillChar (c : Char) : Bool := isFillChar c && c ≠ ':'

/-- Table [format.align]: the meaning of the `align` option, as a padding
function. `pad fill align n s` inserts the padding width `n` of `fill`
characters around `s`. -/
def pad (fill : Char) : Align → Nat → Chars → Chars
  | .left, n, s => s ++ List.replicate n fill
  | .right, n, s => List.replicate n fill ++ s
  | .center, n, s =>
    List.replicate (n / 2) fill ++ s ++ List.replicate (n - n / 2) fill

/-- The default alignment ([format.string.std], Table [format.align]):
left for non-arithmetic non-pointer types, `charT` and `bool` unless an
integer presentation type is specified; right otherwise. -/
def defaultAlign (isArithmeticNonCharBool : Bool) (intPresentation : Bool) : Align :=
  if isArithmeticNonCharBool || intPresentation then .right else .left

/-- [format.string.std]: the padding width is the greater of 0 and the
difference of the minimum field width and the estimated field width
(the difference of naturals is already truncated at 0). -/
def paddingWidth (minWidth estWidth : Nat) : Nat := minWidth - estWidth

/-- The padding function applied to a minimum field width: pad by
`paddingWidth minWidth (estWidth s)`. -/
def padToWidth (fill : Char) (align : Align) (estWidth : Chars → Nat)
    (minWidth : Nat) (s : Chars) : Chars :=
  pad fill align (paddingWidth minWidth (estWidth s)) s

/-! ## `range_format` ([format.syn]) -/

/-- `enum class range_format` ([format.syn]); used by
[format.range.fmtkind] and [format.range.fmtdef]. -/
inductive RangeFormat where
  | disabled
  | map
  | set
  | sequence
  | string
  | debug_string
  deriving Repr, DecidableEq, Inhabited

/-! ## Interfaces of parse and format contexts -/

/-- The part of `basic_format_parse_context<charT>` that the Formatter
requirements ([formatter.requirements]/3) observe: `pc.begin()`,
`pc.end()`, and the characters in between. -/
structure ParseCtxIface (PC : Type) where
  /-- `pc.begin()`. -/
  begin : PC → Nat
  /-- `pc.end()`. -/
  end_ : PC → Nat
  /-- The whole format string the iterators refer to. -/
  string : PC → Chars
  /-- Iterators are within the string. -/
  begin_le : ∀ pc, begin pc ≤ end_ pc
  /-- `pc.end()` is at most the end of the string. -/
  end_le : ∀ pc, end_ pc ≤ (string pc).length

/-- An iterator is at the end of the range. -/
def ParseCtxIface.atEnd (P : ParseCtxIface PC) (pc : PC) (it : Nat) : Bool :=
  it = P.end_ pc

/-- The character at an iterator that is not at the end. -/
def ParseCtxIface.deref (P : ParseCtxIface PC) (pc : PC) (it : Nat) : Char :=
  (P.string pc).getD it ' '

/-- The format-spec range `[pc.begin(), pc.end())`. -/
def ParseCtxIface.range (P : ParseCtxIface PC) (pc : PC) : Chars :=
  (P.string pc).extract (P.begin pc) (P.end_ pc)

/-- [formatter.requirements]/3: if the `format-spec` is absent or empty
then `pc.begin() == pc.end()` or `*pc.begin() == '}'`. -/
def ParseCtxIface.specEmpty (P : ParseCtxIface PC) (pc : PC) : Prop :=
  P.atEnd pc (P.begin pc) ∨ P.deref pc (P.begin pc) = '}'

/-- The part of `basic_format_context<Out, charT>` that the Formatter
requirements observe: `fc.out()`, `fc.locale()` and `fc.arg(n)`. -/
structure FormatCtxIface (FC Out Arg Locale : Type) (O : OutIter Out) where
  /-- `fc.out()`. -/
  out : FC → Out
  /-- `fc.locale()`. -/
  locale : FC → Locale
  /-- `fc.arg(n)`. -/
  arg : FC → Nat → Arg

/-- The output written by `f.format(t, fc)` is `written (fc.out()) it` where
`it` is the returned iterator. -/
def FormatCtxIface.output (F : FormatCtxIface FC Out Arg Locale O) (fc : FC)
    (it : Out) : Chars := O.written (F.out fc) it

/-- Two contexts that a formatter's output may not distinguish
([formatter.requirements], Table [formatter]): same locale and same
arguments. -/
def FormatCtxIface.sameObs (F : FormatCtxIface FC Out Arg Locale O)
    [DecidableEq Locale] [DecidableEq Arg] (fc fc' : FC) : Prop :=
  F.locale fc = F.locale fc' ∧ ∀ n, F.arg fc n = F.arg fc' n

end CppStd.Text.Part04
