import CppStd.Core
import CppStd.Lex.Charset

/-!
# [format.string.std] Standard format specifiers — definitions and tables

The syntax of `std-format-spec`, the definitions of field width terms, and
the tables [format.align], [format.sign], [format.type.string],
[format.type.int], [format.type.char], [format.type.bool],
[format.type.float], [format.type.ptr].
-/

namespace CppStd.Text.Part03

/-! ## Kinds of formatting arguments -/

/-- The categories of argument types the standard format specifications
distinguish. -/
inductive ArgKind where
  /-- Integral types other than `bool` and `charT`. -/
  | int
  /-- `charT`. -/
  | charT
  /-- `bool`. -/
  | bool
  /-- Floating-point types. -/
  | float
  /-- Pointer types and `nullptr_t`. -/
  | ptr
  /-- String types (`charT*`, `basic_string_view`, ...). -/
  | string
  deriving Repr, DecidableEq, Inhabited

/-- Arithmetic types other than `charT` and `bool`: the types for which the
`sign` and `#` options are valid without an integer presentation type. -/
def ArgKind.isArithmeticNonCharBool : ArgKind → Bool
  | .int | .float => true
  | _ => false

/-- Pointer types: the `0` option is valid without an integer presentation
type. -/
def ArgKind.isArithmeticOrPointer : ArgKind → Bool
  | .int | .float | .ptr => true
  | _ => false

/-- Arithmetic types (all of them): the `L` option is valid. -/
def ArgKind.isArithmetic : ArgKind → Bool
  | .int | .charT | .bool | .float => true
  | _ => false

/-- The alignment options. -/
inductive Align where
  /-- `<` -/
  | left
  /-- `>` -/
  | right
  /-- `^` -/
  | center
  deriving Repr, DecidableEq, Inhabited

/-- The `sign` options. -/
inductive Sign where
  /-- `+` -/
  | plus
  /-- `-` -/
  | minus
  /-- space -/
  | space
  deriving Repr, DecidableEq, Inhabited

/-- A width or precision given by a literal or by an argument. -/
inductive SizeOpt where
  /-- `positive-integer` (width) or `nonnegative-integer` (precision). -/
  | literal (n : Nat)
  /-- `{` `opt{arg-id}` `}`: the value of the argument. -/
  | argId (id : Option Nat)
  deriving Repr, DecidableEq

/-! ## [format.string.std]/2–3: field width terms -/

/-- [format.string.std]/2: the *field width* of a code point. For a sequence
in UTF-8, UTF-16 or UTF-32, implementations should use as field width the sum
of the field widths of the first code point of each extended grapheme cluster;
the following code points have a field width of 2: those with
`East_Asian_Width` `W` or `F` (a parameter), U+4DC0–U+4DFF, U+1F300–U+1F5FF,
U+1F900–U+1F9FF; all others have width 1. -/
def codePointWidth (eastAsianWide : Char → Bool) (c : Char) : Nat :=
  if eastAsianWide c || (0x4dc0 ≤ c.toNat && c.toNat ≤ 0x4dff)
      || (0x1f300 ≤ c.toNat && c.toNat ≤ 0x1f5ff)
      || (0x1f900 ≤ c.toNat && c.toNat ≤ 0x1f9ff) then 2 else 1

/-- Field width of a sequence of code points, one cluster per code point. -/
def fieldWidth (eastAsianWide : Char → Bool) (s : List Char) : Nat :=
  (s.map (codePointWidth eastAsianWide)).sum

/-- [format.string.std]/2: the *minimum field width*. -/
def minimumFieldWidth (w : SizeOpt → Nat) (spec : SizeOpt) : Nat := w spec

/-- [format.string.std]/2: the *estimated field width*: the field width of
the formatted sequence independent of the `width` option. -/
abbrev estimatedFieldWidth (eastAsianWide : Char → Bool) (formatted : List Char) : Nat :=
  fieldWidth eastAsianWide formatted

/-- [format.string.std]/2: the *padding width* is the greater of `0` and the
difference of the minimum field width and the estimated field width. -/
def paddingWidth (min est : Nat) : Nat := max 0 (min - est)

theorem paddingWidth_zero_of_le {min est : Nat} (h : est ≥ min) : paddingWidth min est = 0 := by
  simp [paddingWidth, Nat.sub_eq_zero_of_le h]

theorem paddingWidth_sub_of_lt {min est : Nat} (h : est < min) : paddingWidth min est = min - est := by
  simp [paddingWidth, Nat.sub_pos_of_lt h]

/-! ## The format specification -/

/-- `std-format-spec`:
`opt{fill-and-align} opt{sign} opt{#} opt{0} opt{width} opt{precision} opt{L} opt{type}`. -/
structure StdFormatSpec where
  /-- `fill`: any character other than `{` or `}`; the space if absent. -/
  fill : Char := ' '
  /-- `align`, absent unless given. -/
  align : Option Align := none
  /-- `sign`. -/
  sign : Option Sign := none
  /-- `#`: alternate form. -/
  alt : Bool := false
  /-- `0`. -/
  zero : Bool := false
  /-- `width`: the minimum field width, `0` if absent. -/
  width : Option SizeOpt := none
  /-- `precision`. -/
  precision : Option SizeOpt := none
  /-- `L`: locale-specific form. -/
  localized : Bool := false
  /-- `type`: one of `a A b B c d e E f F g G o p P s x X ?`. -/
  type : Option Char := none
  deriving Repr, DecidableEq, Inhabited

/-- [format.string.std]/3: the fill character is the one denoted by the
`fill` option or the space character. -/
def StdFormatSpec.fillChar (s : StdFormatSpec) : Char := s.fill

/-- [format.string.std]/10: if the `width` option is absent, the minimum
field width is 0. -/
def StdFormatSpec.minWidth (s : StdFormatSpec) (v : SizeOpt → Nat) : Nat :=
  s.width.map v |>.getD 0

/-- [format.string.std]/2 and Table [format.align]: the default alignment
depends on the argument type: left for non-arithmetic non-pointer types,
`charT` and `bool` unless an integer presentation type is specified; right
for arithmetic types other than `charT` and `bool`, pointer types, or when
an integer presentation type is specified. -/
def defaultAlign (k : ArgKind) (intTypeSpecified : Bool) : Align :=
  if k.isArithmeticNonCharBool || k = .ptr || intTypeSpecified then .right else .left

/-- The padding operation of an alignment option, per Table [format.align]:
`<` inserts `n` fill characters after the formatted argument, `>` before
it, `^` inserts `⌊n/2⌋` before and `⌈n/2⌉` after it. -/
def applyAlign (a : Align) (fill : Char) (n : Nat) (s : List Char) : List Char :=
  match a with
  | .left => s ++ List.replicate n fill
  | .right => List.replicate n fill ++ s
  | .center => List.replicate (n / 2) fill ++ s ++ List.replicate (n - n / 2) fill

/-- Table [format.align] "Meaning of `align` options": one row per option,
giving how `n` fill characters are inserted around the formatted argument. -/
def alignTable : List (Align × (Char → Nat → List Char → List Char)) :=
  [ (Align.left, applyAlign Align.left), (Align.right, applyAlign Align.right),
    (Align.center, applyAlign Align.center) ]

-- Table [format.align] has the three options, in order.
#guard alignTable.map (·.1) == [Align.left, Align.right, Align.center]

/-- Table [format.sign] "Meaning of `sign` options": `+` forces a sign for
non-negative numbers other than negative zero, `-` a sign for negative
numbers and negative zero only (the default), space a leading space for
non-negative numbers other than negative zero. -/
def signTable : List (Sign × List Char) :=
  [ (Sign.plus, "+".toList), (Sign.minus, []), (Sign.space, " ".toList) ]

/-- The sign prefix inserted before the output of `to_chars` for a
non-negative value other than negative zero; negative values and negative
zero already carry their sign. -/
def signPrefix (s : Option Sign) (nonnegative : Bool) (negativeZero : Bool) : List Char :=
  if nonnegative && !negativeZero then
    match s with
    | some .plus => ['+']
    | some .space => [' ']
    | _ => []
  else []

/-- Each row of Table [format.sign] gives the prefix for non-negative values
other than negative zero. -/
theorem signTable_prefix : ∀ r ∈ signTable, signPrefix (some r.1) true false = r.2 := by
  intro r hr
  simp only [signTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | ⟨rfl, hr⟩ | ⟨rfl, _⟩
  · simp [signPrefix]
  · simp [signPrefix]
  · simp [signPrefix]

/-- Table [format.type.string] "Meaning of `type` options for strings":
none or `s` copies the string, `?` copies the escaped string
([format.string.escaped]). -/
def stringTypeTable : List (List Char × Bool) :=
  [ ([] , false), (['s'], false), (['?'], true) ]

/-- Table [format.type.int] "Meaning of `type` options for integer types":
the base and base prefix for `to_chars` (or copying the character for `c`,
or the default `d`). -/
inductive IntPresentation where
  /-- `to_chars(first, last, value, base)`, with the base prefix inserted by
  `#` (`0b`, `0B`, `0` if nonzero, `0x`, `0X`; empty for `d`). -/
  | toChars (base : Nat) (pref : List Char) (upper : Bool)
  /-- `c`: copy `static_cast<charT>(value)`. -/
  | toChar
  deriving Repr, DecidableEq

def intTypeTable : List (List Char × IntPresentation) :=
  [ (['b'], .toChars 2 "0b".toList false), (['B'], .toChars 2 "0B".toList true),
    (['c'], .toChar),
    (['d'], .toChars 10 "".toList false),
    (['o'], .toChars 8 "0".toList false),
    (['x'], .toChars 16 "0x".toList false), (['X'], .toChars 16 "0X".toList true),
    ([], .toChars 10 "".toList false) ]

/-- The meanings of Table [format.type.char] and Table [format.type.bool]
that are not integer presentations. -/
inductive CharBoolPresentation where
  /-- Copies the character (`c`) / copies the textual representation (`s`). -/
  | copy
  /-- Copies the escaped character (`?`). -/
  | escaped
  /-- As specified in Table [format.type.int] with `value` converted to the
  unsigned version of the underlying type (`b B d o x X`). -/
  | asInt
  deriving Repr, DecidableEq

/-- Table [format.type.char] "Meaning of `type` options for `charT`". -/
def charTypeTable : List (List Char × CharBoolPresentation) :=
  [ ([], .copy), (['c'], .copy), (['b'], .asInt), (['B'], .asInt), (['d'], .asInt),
    (['o'], .asInt), (['x'], .asInt), (['X'], .asInt), (['?'], .escaped) ]

/-- Table [format.type.bool] "Meaning of `type` options for `bool`": `b B d
o x X` as specified in Table [format.type.int] for the value
`static_cast<unsigned char>(value)`. -/
def boolTypeTable : List (List Char × CharBoolPresentation) :=
  [ ([], .copy), (['s'], .copy), (['b'], .asInt), (['B'], .asInt), (['d'], .asInt),
    (['o'], .asInt), (['x'], .asInt), (['X'], .asInt) ]

/-- Floating-point presentation: `chars_format` and whether precision is
given, with the default precision where the table states one. -/
inductive FloatPresentation where
  /-- `to_chars(first, last, value, chars_format::hex[, precision])`. -/
  | hex
  /-- `scientific`, precision or 6. -/
  | scientific (upper : Bool)
  /-- `fixed`, precision or 6. -/
  | fixed
  /-- `general`, precision or 6 (`g`, `G`). -/
  | general (defaultPrec : Option Nat) (upper : Bool)
  deriving Repr, DecidableEq

/-- Table [format.type.float] "Meaning of `type` options for floating-point
types". -/
def floatTypeTable : List (List Char × FloatPresentation) :=
  [ (['a'], .hex), (['A'], .hex), (['e'], .scientific false), (['E'], .scientific true),
    (['f'], .fixed), (['F'], .fixed), (['g'], .general (some 6) false),
    (['G'], .general (some 6) true), ([], .general none false) ]

/-- Pointer presentation. -/
inductive PtrPresentation where
  /-- `to_chars(first, last, uintptr, 16)` with prefix `0x` (`p` or none)
  or `0X` and upper-case digits (`P`). -/
  | hex (upper : Bool)
  deriving Repr, DecidableEq

/-- Table [format.type.ptr] "Meaning of `type` options for pointer types". -/
def ptrTypeTable : List (List Char × PtrPresentation) :=
  [ ([], .hex false), (['p'], .hex false), (['P'], .hex true) ]

/-- The integer presentation types: those for which the `sign`, `#` and
alignment rules treat the argument as an integer. -/
def integerPresentationTypes : List Char := ['b', 'B', 'd', 'o', 'x', 'X']

/-- Whether an integer presentation type is specified. -/
def StdFormatSpec.intTypeSpecified (s : StdFormatSpec) : Bool :=
  match s.type with | some c => integerPresentationTypes.contains c | none => false

/-- Look up the `type` option in a table (the empty list is the row "none"). -/
def lookupType {α : Type} [DecidableEq α] (t : List Char) (table : List (List Char × α)) :
    Option α :=
  table.lookup t

/-- The presentation for a `type` option in a table, if the option is valid
for the argument kind. -/
def presentationOf {α : Type} [DecidableEq α] (table : List (List Char × α))
    (type : Option Char) : Option α :=
  match type with
  | none => table.lookup []
  | some c => table.lookup [c]

/-! ## Syntax of `std-format-spec` -/

/-- ASCII digit. -/
def isAsciiDigit (c : Char) : Bool := '0' ≤ c ∧ c ≤ '9'

/-- Decimal value of a string of digits. -/
def digitsValue (d : List Char) : Nat :=
  d.foldl (fun n c => n * 10 + (c.toNat - 48)) 0

/-- `nonnegative-integer`: `digit` or `nonnegative-integer digit`; also
`positive-integer` when the first digit is nonzero. -/
def parseNonnegativeInteger (s : List Char) : Option (Nat × List Char) :=
  let d := s.takeWhile isAsciiDigit
  if d.isEmpty then none else some (digitsValue d, s.drop d.length)

/-- `arg-id`: `0` or `positive-integer`. -/
def parseArgId (s : List Char) : Option (Nat × List Char) :=
  match s with
  | '0' :: rest => some (0, rest)
  | c :: _ :: _ =>
      if '1' ≤ c && c ≤ '9' then parseNonnegativeInteger s else none
  | _ => none

/-- `{` `opt{arg-id}` `}` as used for `width` and `precision`. -/
def parseBracedArgId (s : List Char) : Option (Option Nat × List Char) :=
  match s with
  | '{' :: '}' :: rest => some (none, rest)
  | '{' :: rest =>
      match parseArgId rest with
      | some (n, '}' :: r) => some (some n, r)
      | _ => none
  | _ => none

/-- `width`: `positive-integer` or `{` `opt{arg-id}` `}`. -/
def parseWidth (s : List Char) : Option (SizeOpt × List Char) :=
  match s with
  | '{' :: _ => parseBracedArgId s |>.map (fun (id, r) => (.argId id, r))
  | c :: _ =>
      if '1' ≤ c && c ≤ '9' then parseNonnegativeInteger s |>.map (fun (n, r) => (.literal n, r))
      else none
  | _ => none

/-- `precision`: `.` `nonnegative-integer` or `.` `{` `opt{arg-id}` `}`. -/
def parsePrecision (s : List Char) : Option (SizeOpt × List Char) :=
  match s with
  | '.' :: '{' :: _ => parseBracedArgId s.tail |>.map (fun (id, r) => (.argId id, r))
  | '.' :: rest => parseNonnegativeInteger rest |>.map (fun (n, r) => (.literal n, r))
  | _ => none

/-- `align`: one of `< > ^`. -/
def parseAlign (c : Char) : Option Align :=
  if c = '<' then some .left else if c = '>' then some .right else if c = '^' then some .center else none

/-- `fill-and-align`: `opt{fill} align`; `fill` is any character other than
`{` or `}`. A `fill` is present exactly when the second element is an
alignment option. -/
def parseFillAlign (s : List Char) : Option ((Option Char × Option Align) × List Char) :=
  match s with
  | c :: a :: rest =>
      if c ≠ '{' && c ≠ '}' then
        match parseAlign a with
        | some al => some ((some c, some al), rest)
        | none =>
            match parseAlign c with
            | some al => some ((none, some al), a :: rest)
            | none => some ((none, none), s)
      else
        match parseAlign c with
        | some al => some ((none, some al), a :: rest)
        | none => some ((none, none), s)
  | [a] =>
      match parseAlign a with
      | some al => some ((none, some al), [])
      | none => some ((none, none), s)
  | [] => some ((none, none), [])

/-- `sign`: one of `+ -` space. -/
def parseSign (c : Char) : Option Sign :=
  if c = '+' then some .plus else if c = '-' then some .minus else if c = ' ' then some .space else none

/-- `type`: one of `a A b B c d e E f F g G o p P s x X ?`. -/
def typeOptions : List Char :=
  ['a', 'A', 'b', 'B', 'c', 'd', 'e', 'E', 'f', 'F', 'g', 'G', 'o', 'p', 'P', 's', 'x', 'X', '?']

/-- Parse a `std-format-spec` from the start of a string; the result's second
component is the unconsumed remainder (empty for a complete specification). -/
def parseStdFormatSpec (s : List Char) : Option (StdFormatSpec × List Char) := do
  let (fa, r1) ← parseFillAlign s
  let (sign, r2) :=
    match r1 with
    | c :: r => (parseSign c).map (fun sg => (some sg, r)) |>.getD (none, r1)
    | [] => ((none : Option Sign), r1)
  let (alt, r3) : Bool × List Char := match r2 with | '#' :: r => (true, r) | _ => (false, r2)
  let (zero, r4) : Bool × List Char := match r3 with | '0' :: r => (true, r) | _ => (false, r3)
  let (w, r5) : Option SizeOpt × List Char := match parseWidth r4 with | some (w, r) => (some w, r) | none => (none, r4)
  let (p, r6) : Option SizeOpt × List Char := match parsePrecision r5 with | some (p, r) => (some p, r) | none => (none, r5)
  let (loc, r7) : Bool × List Char := match r6 with | 'L' :: r => (true, r) | _ => (false, r6)
  let (ty, r8) :=
    match r7 with
    | c :: rr => if typeOptions.contains c then (some c, rr) else ((none : Option Char), r7)
    | [] => (none, [])
  some (⟨fa.1.getD ' ', fa.2, sign, alt, zero, w, p, loc, ty⟩, r8)

/-! ## Examples -/

open CppStd.Text.Part03 in
#guard (parseStdFormatSpec "<6".toList).map Prod.fst = some { align := some Align.left, width := some (.literal 6) }
#guard (parseStdFormatSpec "*<6.3".toList).map Prod.fst =
  some { fill := '*', align := some Align.left, width := some (.literal 6), precision := some (.literal 3) }
#guard (parseStdFormatSpec "+06d".toList).map Prod.fst =
  some { sign := some Sign.plus, zero := true, width := some (.literal 6), type := some 'd' }
#guard (parseStdFormatSpec "#06x".toList).map Prod.fst =
  some { alt := true, zero := true, width := some (.literal 6), type := some 'x' }
#guard (parseStdFormatSpec "".toList).map Prod.fst = some {}
#guard (parseStdFormatSpec "6.{}".toList).map Prod.fst =
  some { width := some (.literal 6), precision := some (.argId none) }
#guard (parseStdFormatSpec "L".toList).map Prod.fst = some { localized := true }

end CppStd.Text.Part03
