import CppStd.Text.Part02.Basic
import CppStd.Text.Part02.Numpunct

/-!
# [category.numeric] The numeric category: parsing with `num_get`
-/

namespace CppStd.Text.Part02

/-! ## [locale.num.get.general]: the target types and conversion specifiers -/

/-- The numeric types for which `num_get` has a `get` overload
([locale.num.get.general], [facet.num.get.members]). `bool` is handled by its
own `do_get` ([facet.num.get.virtuals]/10). -/
inductive NumType where
  | long | longLong | unsignedShort | unsignedInt | unsignedLong | unsignedLongLong
  | float | double | longDouble | voidPtr
  deriving Repr, DecidableEq, Inhabited

/-- The `stdio` conversion specifiers that Stage 1 can determine ([facet.num.get.virtuals]/3). -/
inductive ConvSpec where
  /-- `%o`. -/
  | o
  /-- `%X`. -/
  | X
  /-- `%i`. -/
  | i
  /-- `%d`. -/
  | d
  /-- `%u`. -/
  | u
  /-- `%g`. -/
  | g
  /-- `%p`. -/
  | p
  deriving Repr, DecidableEq, Inhabited

/-- Length modifiers of Table [facet.num.get.length]. -/
inductive LengthModifier where
  | none | h | l | ll | L
  deriving Repr, DecidableEq, Inhabited

namespace NumType

/-- An *unsigned* integral type of Table [facet.num.get.int]. -/
def isUnsigned : NumType → Bool
  | unsignedShort | unsignedInt | unsignedLong | unsignedLongLong => true
  | _ => false

/-- A *signed* integral type of Table [facet.num.get.int]. -/
def isSigned : NumType → Bool
  | long | longLong => true
  | _ => false

def isIntegral (t : NumType) : Bool := t.isSigned || t.isUnsigned

/-- A floating-point type, for which the specifier is `%g`. -/
def isFloating : NumType → Bool
  | float | double | longDouble => true
  | _ => false

/-- Table [facet.num.get.length]: the length modifier added to the conversion
specification, "if needed". -/
def lengthModifier : NumType → LengthModifier
  | unsignedShort => .h
  | long | unsignedLong => .l
  | longLong | unsignedLongLong => .ll
  | double => .l
  | longDouble => .L
  | _ => .none

end NumType

/-- Table [facet.num.get.int] (ordered: the first line whose condition is true
applies). -/
def intSpec (base : Fmtflags.Basefield) (t : NumType) : ConvSpec :=
  match base with
  | .oct => .o
  | .hex => .X
  | .zero => .i
  | .dec => if t.isSigned then .d else .u

/-- [facet.num.get.virtuals]/3, Stage 1: the conversion specifier and length
modifier for a target type under the stream's flags. -/
def stage1 (t : NumType) (f : Fmtflags) : ConvSpec × LengthModifier :=
  if t.isIntegral then (intSpec f.basefield t, t.lengthModifier)
  else if t.isFloating then (.g, t.lengthModifier)
  else (.p, .none)

#guard stage1 .long { dec := true } = (.d, .l)
#guard stage1 .long { oct := true } = (.o, .l)
#guard stage1 .unsignedLong { hex := true } = (.X, .l)
#guard stage1 .longLong {} = (.i, .ll)
#guard stage1 .unsignedShort {} = (.i, .h)
#guard stage1 .double {} = (.g, .l)
#guard stage1 .longDouble {} = (.g, .L)
#guard stage1 .float {} = (.g, .none)
#guard stage1 .voidPtr {} = (.p, .none)

/-! ## [facet.num.get.virtuals]/5: Stage 2, character accumulation -/

/-- The states of the accumulator: which prefix has been accumulated. -/
inductive AccState where
  /-- Nothing accumulated yet; a sign is allowed. -/
  | sign
  /-- A sign was accumulated. -/
  | afterSign
  /-- `0` accumulated (after an optional sign). -/
  | zero
  /-- `0x` or `0X` accumulated. -/
  | hexPrefix
  /-- `0x` and some hexadecimal digits. -/
  | hexDigits
  /-- Hexadecimal significand followed by a decimal point. -/
  | hexFrac
  /-- Hexadecimal fraction digits. -/
  | hexFracDigits
  /-- Binary exponent marker. -/
  | binExpSign
  /-- Binary exponent digits. -/
  | binExpDigits
  /-- Integer digits of the conversion's base. -/
  | digits
  /-- Decimal point accumulated. -/
  | frac
  /-- Fraction digits. -/
  | fracDigits
  /-- Exponent marker `e` or `E`. -/
  | expSign
  /-- Exponent digits. -/
  | expDigits
  deriving Repr, DecidableEq, Inhabited

/-- Decimal digit. -/
def isDecDigit (c : Char) : Bool := '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat
/-- Octal digit. -/
def isOctDigit (c : Char) : Bool := '0'.toNat ≤ c.toNat && c.toNat ≤ '7'.toNat
/-- Hexadecimal digit. -/
def isHexDigit (c : Char) : Bool :=
  isDecDigit c || ('a'.toNat ≤ c.toNat && c.toNat ≤ 'f'.toNat) || ('A'.toNat ≤ c.toNat && c.toNat ≤ 'F'.toNat)

/-- Whether `c` is a digit of the base implied by the conversion specifier. -/
def isBaseDigit (s : ConvSpec) (c : Char) : Bool :=
  match s with
  | .o => isOctDigit c
  | .X => isHexDigit c
  | _ => isDecDigit c

/-- [facet.num.get.virtuals]/5: whether `c` is allowed as the next character of
an input field of the conversion specifier, given the prefix accumulated so
far. `none` ends Stage 2. -/
def accStep (s : ConvSpec) : AccState → Char → Option AccState
  | .sign, '+' => some .afterSign
  | .sign, '-' => some .afterSign
  | .sign, '0' => some .zero
  | .sign, '.' => if s == .g then some .frac else none
  | .sign, c => if isBaseDigit s c then some .digits else none
  | .afterSign, '0' => some .zero
  | .afterSign, '.' => if s == .g then some .frac else none
  | .afterSign, c => if isBaseDigit s c then some .digits else none
  | .zero, 'x' => if s == .i || s == .X || s == .g then some .hexPrefix else none
  | .zero, 'X' => if s == .i || s == .X || s == .g then some .hexPrefix else none
  | .zero, '.' => if s == .g then some .frac else none
  | .zero, c => if isBaseDigit s c then some .digits else none
  | .hexPrefix, c => if isHexDigit c then some .hexDigits else none
  | .hexDigits, '.' => if s == .g then some .hexFrac else none
  | .hexDigits, 'p' => if s == .g then some .binExpSign else none
  | .hexDigits, 'P' => if s == .g then some .binExpSign else none
  | .hexDigits, c => if isHexDigit c then some .hexDigits else none
  | .hexFrac, c => if isHexDigit c then some .hexFracDigits else none
  | .hexFracDigits, 'p' => some .binExpSign
  | .hexFracDigits, 'P' => some .binExpSign
  | .hexFracDigits, c => if isHexDigit c then some .hexFracDigits else none
  | .binExpSign, '+' => some .binExpDigits
  | .binExpSign, '-' => some .binExpDigits
  | .binExpSign, c => if isDecDigit c then some .binExpDigits else none
  | .binExpDigits, c => if isDecDigit c then some .binExpDigits else none
  | .digits, '.' => if s == .g then some .frac else none
  | .digits, 'e' => if s == .g then some .expSign else none
  | .digits, 'E' => if s == .g then some .expSign else none
  | .digits, c => if isBaseDigit s c then some .digits else none
  | .frac, c => if isDecDigit c then some .fracDigits else none
  | .fracDigits, 'e' => some .expSign
  | .fracDigits, 'E' => some .expSign
  | .fracDigits, c => if isDecDigit c then some .fracDigits else none
  | .expSign, '+' => some .expDigits
  | .expSign, '-' => some .expDigits
  | .expSign, c => if isDecDigit c then some .expDigits else none
  | .expDigits, c => if isDecDigit c then some .expDigits else none

/-- Result of Stage 2. -/
structure Stage2 (α : Type) where
  /-- The accumulated field, the `char`s. -/
  field : List Char
  /-- The remaining input. -/
  rest : List α
  /-- For each discarded thousands separator, the number of digits accumulated
  to its right. -/
  seps : List Nat
  /-- The number of digits accumulated. -/
  digits : Nat
  /-- Stage 2 terminated by the test `in == end`. -/
  eof : Bool
  deriving Repr

/-- [facet.num.get.virtuals]/5, Stage 2: extract characters from `in`,
mapping each through the `atoms` table (and the locale's decimal point) and
accumulating those allowed as the next character of the field. A thousands
separator is discarded when grouping is in effect: before a decimal point its
position is remembered, after one it terminates the stage. -/
def stage2 (s : ConvSpec) {α : Type} [BEq α] (ct : CType α) (np : Numpunct α)
    (inp : List α) : Stage2 α :=
  let rec go (state : AccState) (acc : List Char) (seps : List Nat) (digits : Nat)
      (seenDot : Bool) : List α → Stage2 α
    | [] => ⟨acc.reverse, [], seps.reverse, digits, true⟩
    | c :: rest =>
      let ch := if c == np.do_decimal_point then '.' else charOf α ct c
      if c == np.do_thousands_sep && !np.do_grouping.isEmpty then
        if !seenDot then go state acc (digits :: seps) digits seenDot rest
        else ⟨acc.reverse, rest, seps.reverse, digits, false⟩
      else
        match accStep s state ch with
        | some state' =>
          go state' (ch :: acc) seps (digits + (if isHexDigit ch then 1 else 0))
            (seenDot || ch == '.') rest
        | none => ⟨acc.reverse, c :: rest, seps.reverse, digits, false⟩
  go .sign [] [] 0 false inp

/-! ## [facet.num.get.virtuals]/6: Stage 3, conversion -/

/-- The conversion functions of `<cstdlib>` ([c.libs.cstdlib]) as Stage 3 uses
them: each returns the converted value and the number of leading characters
consumed. -/
structure CStrto (φ : Type) where
  strtoll : Nat → List Char → Option (Int × Nat)
  strtoull : Nat → List Char → Option (Int × Nat)
  strtof : List Char → Option (φ × Nat)
  strtod : List Char → Option (φ × Nat)
  strtold : List Char → Option (φ × Nat)

/-- Value of a hexadecimal digit letter; `99` for a non-digit. -/
def hexVal (c : Char) : Nat :=
  if isDecDigit c then c.toNat - '0'.toNat
  else if 'a'.toNat ≤ c.toNat && c.toNat ≤ 'f'.toNat then c.toNat - 'a'.toNat + 10
  else if 'A'.toNat ≤ c.toNat && c.toNat ≤ 'F'.toNat then c.toNat - 'A'.toNat + 10
  else 99

theorem hexVal_dec (c : Char) (h : isDecDigit c = true) : hexVal c = c.toNat - '0'.toNat := by
  simp [hexVal, isDecDigit] at *; omega

/-- The longest prefix of `cs` that is a digit sequence in `base`
(`0 < base`, at most 16), first digit most significant. -/
def radixDigits (base : Nat) : List Char → Int × Nat
  | c :: rest =>
    if hexVal c < base then
      let (acc, n) := radixDigits base rest
      ((hexVal c : Int) * base ^ n + acc, n + 1)
    else (0, 0)
  | [] => (0, 0)

/-- A reference `strtoll` for the `"C"` locale ([c.libs.cstdlib]): optional
sign, for base 16 an optional `0x`, for base 0 automatic detection (`0x` → 16,
leading `0` → 8, else 10), then digits; the longest prefix is converted. -/
def strtollRef (base : Nat) (cs : List Char) : Option (Int × Nat) :=
  match cs with
  | [] => none
  | c :: rest =>
    let (sgn, r, n) := if c == '-' then (-1, rest, 1) else if c == '+' then (1, rest, 1) else (1, cs, 0)
    let body (r : List Char) : Int × Nat :=
      let b := if base = 0 then
        (match r with
         | '0' :: 'x' :: _ | '0' :: 'X' :: _ => 16
         | '0' :: _ => 8
         | _ => 10)
      else base
      match r with
      | '0' :: 'x' :: r'' | '0' :: 'X' :: r'' =>
        if b = 16 then
          let (v, m) := radixDigits 16 r''
          if m = 0 then (0, 1) else (v, m + 2)
        else radixDigits b r
      | _ => radixDigits b r
    let (v, m) := body r
    if m = 0 then none else some (sgn * v, n + m)

/-- A reference `strtoull`: as `strtollRef`, but a negative value is negated
modulo `2^w`, where `w` is the width of `unsigned long long`. -/
def strtoullRef (w : Nat) (base : Nat) (cs : List Char) : Option (Int × Nat) :=
  match strtollRef base cs with
  | some (v, n) => some (if v < 0 then (2 ^ w - (-v) % 2 ^ w) % 2 ^ w else v, n)
  | none => none

/-- `CStrto` with the reference integer conversions and given floating conversions. -/
def CStrto.ofRef (w : Nat) (f d ld : List Char → Option (φ × Nat)) : CStrto φ :=
  { strtoll := strtollRef, strtoull := strtoullRef w, strtof := f, strtod := d, strtold := ld }

/-- [facet.num.get.virtuals]/6: the base given to the conversion function is
the one of the conversion specifier determined in Stage 1 (`0` = detected by
`strtoll`). -/
def specBase : ConvSpec → Nat
  | .o => 8
  | .X => 16
  | .i => 0
  | _ => 10

/-- Width of the target integral type under implementation `I`
([basic.fundamental]). -/
def numTypeWidth (I : Implementation) : NumType → Nat
  | .long => I.width .long
  | .longLong => I.width .longLong
  | .unsignedShort => I.width .unsignedShort
  | .unsignedInt => I.width .unsignedInt
  | .unsignedLong => I.width .unsignedLong
  | .unsignedLongLong => I.width .unsignedLongLong
  | _ => 0

/-- The most negative representable value of the target type. -/
def minOf (I : Implementation) (t : NumType) : Int :=
  if t.isSigned then -(2 ^ (numTypeWidth I t - 1)) else 0

/-- The most positive representable value of the target type. -/
def maxOf (I : Implementation) (t : NumType) : Int :=
  if t.isSigned then 2 ^ (numTypeWidth I t - 1) - 1 else 2 ^ numTypeWidth I t - 1

/-- [facet.num.get.virtuals]/6, Stage 3 for an integral value: the numeric
value to be stored, and whether `failbit` is assigned: zero if the conversion
function does not convert the entire field; the most positive (negative)
representable value if the field is too large (negative) to be represented; the
converted value otherwise. -/
def stage3Int (c : CStrto φ) (I : Implementation) (t : NumType) (s : ConvSpec)
    (field : List Char) : Int × Bool :=
  let r := if t.isSigned then c.strtoll (specBase s) field else c.strtoull (specBase s) field
  match r with
  | none => (0, true)
  | some (v, n) =>
    if n ≠ field.length then (0, true)
    else if v < minOf I t then (minOf I t, true)
    else if v > maxOf I t then (maxOf I t, true)
    else (v, false)

/-- [facet.num.get.virtuals]/6, Stage 3 for a floating-point value: `inRange`
tells whether the converted value is representable in the target type. -/
def stage3Float (c : CStrto φ) (t : NumType) (inRange : NumType → φ → Bool)
    (field : List Char) : Option φ × Bool :=
  let r := match t with
    | .float => c.strtof field
    | .double => c.strtod field
    | _ => c.strtold field
  match r with
  | none => (none, true)
  | some (v, n) => (some v, n ≠ field.length || !inRange t v)

#guard strtollRef 10 "123".toList = some (123, 3)
#guard strtollRef 10 "-123".toList = some (-123, 4)
#guard strtollRef 0 "0x1a".toList = some (26, 4)
#guard strtollRef 0 "017".toList = some (15, 3)
#guard strtollRef 8 "017".toList = some (15, 3)
#guard strtollRef 16 "ff".toList = some (255, 2)
#guard strtollRef 16 "0x".toList = some (0, 1)
#guard strtollRef 10 "12x".toList = some (12, 2)
#guard strtollRef 10 "x".toList = none
#guard strtollRef 10 "+".toList = none
#guard strtoullRef 64 10 "-1".toList = some (18446744073709551615, 2)
#guard strtoullRef 64 10 "7".toList = some (7, 1)

/-! ## [facet.num.get.virtuals]/3–9: the integral `do_get` -/

/-- Result of a `do_get` for an integral value: the value stored in `val`, the
resulting `err`, and the iterator `in` returned. -/
structure IntResult (α : Type) where
  value : Int
  err : Iostate
  rest : List α
  deriving Repr, DecidableEq

/-- [facet.num.get.virtuals]/3–9: `do_get(in, end, str, err, val)` for an
integral type under the reference conversion functions: Stage 1 determines the
specifier from `str.flags()`, Stage 2 accumulates, Stage 3 converts; `failbit`
is assigned when the conversion fails, the grouping of discarded separators is
inconsistent, and `eofbit` is set when Stage 2 ended at `end`. -/
def doGetInt (c : CStrto φ) (I : Implementation) {α : Type} [BEq α] (ct : CType α)
    (np : Numpunct α) (charMax : Int) (f : Fmtflags) (t : NumType) (err0 : Iostate)
    (inp : List α) : IntResult α :=
  let (s, _) := stage1 t f
  let r := stage2 s ct np inp
  let (v, fail) := stage3Int c I t s r.field
  let err1 := if fail then Iostate.fail else err0
  let err2 := if groupingConsistent charMax np.do_grouping r.digits
      (r.seps.reverse.map (fun p => r.digits - p)) then err1 else Iostate.fail
  let err3 := if r.eof then Iostate.or err2 Iostate.eof else err2
  ⟨v, err3, r.rest⟩

/-- [facet.num.get.virtuals]/7: the positions of the discarded separators,
counted from the right, are consistent with `grouping()`. -/
def sepsFromRight (r : Stage2 α) : List Nat := r.seps.reverse.map (fun p => r.digits - p)

/-! ## [facet.num.get.virtuals]/10–13: `do_get` for `bool` -/

/-- Result of a `do_get` for `bool`. -/
structure BoolResult (α : Type) where
  value : Bool
  err : Iostate
  rest : List α
  deriving Repr, DecidableEq

/-- [facet.num.get.virtuals]/11: with `boolalpha` set, the input is matched
against `falsename()` and `truename()` of the `numpunct` facet, reading
characters only as necessary to identify a unique match. A fully matched
candidate is chosen once no other candidate can still match; `in` is left one
position beyond the last character successfully matched (a character that
breaks every remaining candidate is not consumed). -/
def doGetBoolAlpha {α : Type} [BEq α] (np : Numpunct α) (inp : List α) :
    BoolResult α :=
  let rec go (fuel : Nat) (consumed : Nat) (live : List (Bool × List α)) : List α → BoolResult α
    | inp =>
      if fuel = 0 then ⟨false, Iostate.fail, inp⟩ else
      let complete := live.filter (fun (_, t) => t.length = consumed)
      let extend := live.filter (fun (_, t) => consumed < t.length)
      match extend with
      | [] =>
        match complete with
        | [c] => ⟨c.1, Iostate.goodbit, inp⟩
        | _ => ⟨false, Iostate.fail, inp⟩
      | _ :: _ =>
        match inp with
        | [] =>
          match complete with
          | [c] => ⟨c.1, Iostate.eof, inp⟩
          | _ => ⟨false, Iostate.fail, inp⟩
        | x :: rest =>
          let live' := live.filter (fun (_, t) =>
            match t[consumed]? with
            | some c => c == x
            | none => false)
          match live' with
          | [] => ⟨false, Iostate.fail, inp⟩
          | _ => go (fuel - 1) (consumed + 1) live' rest
  go (inp.length + 1) 0 [(true, np.do_truename), (false, np.do_falsename)] inp

/-- [facet.num.get.virtuals]/10: without `boolalpha`, input proceeds as for a
`long`; a value of 0 stores `false`, a value of 1 stores `true`, any other
value stores `true` and assigns `failbit`. -/
def boolFromLong (r : IntResult α) : BoolResult α :=
  if r.value = 0 then ⟨false, r.err, r.rest⟩
  else ⟨true, if r.value = 1 then r.err else Iostate.fail, r.rest⟩

/-! ## [locale.num.get.general], [facet.num.get.members]: the facet and its members -/

/-- Result of a `do_get` for a floating-point value (`none` when nothing was
converted). -/
structure FloatResult (φ α : Type) where
  value : Option φ
  err : Iostate
  rest : List α
  deriving Repr

/-- `void*&`: the pointer value stored, as an optional natural number. -/
abbrev VoidPtr := Option Nat

/-- [locale.num.get.general]/1: the facet `num_get<charT, InputIterator>` with
its virtual functions ([facet.num.get.virtuals]); `iter_type` is modelled by
the list of characters not yet consumed (`in == end` is the empty list). -/
structure NumGet (α φ : Type) where
  /-- `do_get(in, end, str, err, v)` for the integral types. -/
  do_get_int : IosBase α → NumType → Iostate → List α → IntResult α
  /-- `do_get(in, end, str, err, val)` for `bool&`. -/
  do_get_bool : IosBase α → Iostate → List α → BoolResult α
  /-- `do_get(in, end, str, err, v)` for the floating-point types. -/
  do_get_float : IosBase α → NumType → Iostate → List α → FloatResult φ α
  /-- `do_get(in, end, str, err, v)` for `void*&`. -/
  do_get_ptr : IosBase α → Iostate → List α → FloatResult VoidPtr α

/-- [facet.num.get.members]/1: each `get(in, end, str, err, val)` returns
`do_get(in, end, str, err, val)`. -/
def NumGet.getInt (ng : NumGet α φ) (str : IosBase α) (err : Iostate) (t : NumType)
    (inp : List α) : IntResult α := ng.do_get_int str t err inp

/-- `get(..., bool& val)` returns `do_get(...)`. -/
def NumGet.getBool (ng : NumGet α φ) (str : IosBase α) (err : Iostate) (inp : List α) :
    BoolResult α := ng.do_get_bool str err inp

/-- `get(..., float& v)`, `double&` and `long double&` return `do_get(...)`. -/
def NumGet.getFloat (ng : NumGet α φ) (str : IosBase α) (err : Iostate) (t : NumType)
    (inp : List α) : FloatResult φ α := ng.do_get_float str t err inp

/-- `get(..., void*& v)` returns `do_get(...)`. -/
def NumGet.getPtr (ng : NumGet α φ) (str : IosBase α) (err : Iostate) (inp : List α) :
    FloatResult VoidPtr α := ng.do_get_ptr str err inp

theorem NumGet.get_eq_doGetInt (ng : NumGet α φ) (str : IosBase α) (err : Iostate) (t : NumType)
    (inp : List α) : ng.getInt str err t inp = ng.do_get_int str t err inp := rfl

/-- [facet.num.get.virtuals]/3–13: the `num_get` facet whose integral and
boolean conversions are the reference ones of this section. The `err` passed to
`do_get` is the state on entry; the flags and locale come from `str`. -/
def numGetRef (c : CStrto φ) (I : Implementation) (charMax : Int) (inRange : NumType → φ → Bool)
    (ptrOf : List Char → Option (VoidPtr × Nat)) {α : Type} [BEq α] : NumGet α φ where
  do_get_int := fun str t err inp =>
    doGetInt c I str.loc.ctype str.loc.numpunct charMax str.flags t err inp
  do_get_bool := fun str err inp =>
    if str.flags.boolalpha then doGetBoolAlpha str.loc.numpunct inp
    else boolFromLong (doGetInt c I str.loc.ctype str.loc.numpunct charMax str.flags .long err inp)
  do_get_float := fun str t err inp =>
    let (s, _) := stage1 t str.flags
    let r := stage2 s str.loc.ctype str.loc.numpunct inp
    let (v, fail) := stage3Float c t inRange r.field
    let err1 := if fail then Iostate.fail else err
    let err2 := if groupingConsistent charMax str.loc.numpunct.do_grouping r.digits
        (sepsFromRight r) then err1 else Iostate.fail
    let err3 := if r.eof then Iostate.or err2 Iostate.eof else err2
    ⟨v, err3, r.rest⟩
  do_get_ptr := fun str err inp =>
    let r := stage2 .p str.loc.ctype str.loc.numpunct inp
    let (v, fail) :=
      match ptrOf r.field with
      | none => (none, true)
      | some (p, n) => (some p, n ≠ r.field.length)
    let err1 := if fail then Iostate.fail else err
    let err2 := if r.eof then Iostate.or err1 Iostate.eof else err1
    ⟨v, err2, r.rest⟩

/-! ## Checks: the examples of [facet.num.get.virtuals]/5 and /12 -/

/-- Widths of the integral types of the implementation used by the checks:
`short` 16 bits, `int` and `long` 32 bits, `long long` 64 bits. -/
def cWidth : Fundamental → Nat
  | .signedChar | .unsignedChar => 8
  | .short | .unsignedShort => 16
  | .longLong | .unsignedLongLong => 64
  | _ => 32

/-- An implementation with 8-bit bytes and the widths of `cWidth`
([basic.fundamental]). -/
def cImpl : Implementation where
  charBit := 8
  charBit_ge := by decide
  width := cWidth
  charIsSigned := true
  wcharIsSigned := false
  width_schar := by decide
  width_short := by decide
  width_int := by decide
  width_long := by decide
  width_llong := by decide
  width_mono := ⟨by decide, by decide, by decide, by decide⟩
  width_unsigned := by intro t; cases t <;> rfl

/-- A `CStrto` whose floating conversions are never used by the checks. -/
def dummyStrto : List Char → Option (Empty × Nat) := fun _ => none

def cStrto : CStrto Empty := CStrto.ofRef 64 dummyStrto dummyStrto dummyStrto

def cNumGet : NumGet Char Empty := numGetRef cStrto cImpl 127 (fun _ _ => true) (fun _ => none)

-- The example of [facet.num.get.virtuals]/5: input `"0x1a.bp+07p"`.
#guard (stage2 .d ctypeChar numpunctChar "0x1a.bp+07p".toList).field = "0".toList
#guard (stage2 .i ctypeChar numpunctChar "0x1a.bp+07p".toList).field = "0x1a".toList
#guard (stage2 .g ctypeChar numpunctChar "0x1a.bp+07p".toList).field = "0x1a.bp+07".toList
#guard (stage2 .g ctypeChar numpunctChar "0x1a.bp+07p".toList).rest = "p".toList
#guard (stage2 .X ctypeChar numpunctChar "0x1Ab+".toList).field = "0x1Ab".toList
#guard (stage2 .o ctypeChar numpunctChar "0179".toList).field = "017".toList
#guard (stage2 .d ctypeChar numpunctChar "-12".toList).field = "-12".toList
#guard (stage2 .u ctypeChar numpunctChar "+12".toList).field = "+12".toList
#guard (stage2 .d ctypeChar numpunctChar "x".toList).field = []
#guard (stage2 .d ctypeChar numpunctChar "x".toList).rest = "x".toList
#guard (stage2 .d ctypeChar numpunctChar "12".toList).eof = true
#guard (stage2 .d ctypeChar numpunctChar "12x".toList).eof = false

-- Grouping: a separator is discarded and its position remembered.
def groupedNumpunct : Numpunct Char := { numpunctChar with do_grouping := [3] }
def cIosBase : IosBase Char :=
  { loc := { ctype := ctypeChar, numpunct := numpunctChar, moneypunct := fun _ => default } }
def groupedIosBase : IosBase Char :=
  { cIosBase with loc := { cIosBase.loc with numpunct := groupedNumpunct } }
def octIosBase : IosBase Char := (groupedIosBase.setFlags { oct := true })
def hexIosBase : IosBase Char := (groupedIosBase.setFlags { hex := true, uppercase := true })

#guard (stage2 .d ctypeChar groupedNumpunct "1,234".toList).field = "1234".toList
#guard (stage2 .d ctypeChar groupedNumpunct "1,234".toList).seps = [1]
#guard (stage2 .d ctypeChar groupedNumpunct "12,34".toList).seps = [2]
#guard (stage2 .d ctypeChar groupedNumpunct "1.234".toList).seps = [] -- decimal point: no separator

-- Integral `do_get` through the stages.
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "123".toList).value = 123
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "123".toList).err = Iostate.eof
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "123 ".toList).err = Iostate.goodbit
-- The field `"12"` is fully converted; the `"x"` is left in the input.
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "12x".toList).value = 12
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "12x".toList).err = Iostate.goodbit
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "12x".toList).rest = "x".toList
-- Nothing convertible: zero is stored and failbit assigned.
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "x".toList).value = 0
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "x".toList).err = Iostate.fail
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "0x".toList).value = 0
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "0x".toList).err = Iostate.or Iostate.fail Iostate.eof
-- Out of range: the most positive (negative) representable value is stored.
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "2147483648".toList).value = 2147483647
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "-2147483649".toList).value = -2147483648
#guard (cNumGet.getInt cIosBase Iostate.goodbit .long "-2147483649".toList).err =
  Iostate.or Iostate.fail Iostate.eof
#guard (cNumGet.getInt cIosBase Iostate.goodbit .unsignedShort "-1".toList).value = 65535
#guard (cNumGet.getInt cIosBase Iostate.goodbit .unsignedShort "-1".toList).err =
  Iostate.or Iostate.fail Iostate.eof
#guard (cNumGet.getInt cIosBase Iostate.goodbit .unsignedShort "65536".toList).value = 65535
#guard (cNumGet.getInt cIosBase Iostate.goodbit .longLong "9223372036854775807".toList).value =
  9223372036854775807
#guard (cNumGet.getInt octIosBase Iostate.goodbit .long "1,77".toList).value = 127
#guard (cNumGet.getInt hexIosBase Iostate.goodbit .long "ff".toList).value = 255
#guard (cNumGet.getInt groupedIosBase Iostate.goodbit .long "1,23,456".toList).err =
  Iostate.or Iostate.fail Iostate.eof
#guard (cNumGet.getInt groupedIosBase Iostate.goodbit .long "1,234,567".toList).err = Iostate.eof
#guard (cNumGet.getInt groupedIosBase Iostate.goodbit .long "1,234,567".toList).value = 1234567

-- The examples of [facet.num.get.virtuals]/12.
def abNumpunct : Numpunct Char := { numpunctChar with do_truename := "a".toList, do_falsename := "abb".toList }

#guard doGetBoolAlpha abNumpunct "a".toList = ⟨true, Iostate.eof, []⟩
#guard doGetBoolAlpha abNumpunct "abc".toList = ⟨false, Iostate.fail, "c".toList⟩
#guard doGetBoolAlpha abNumpunct "abb".toList = ⟨false, Iostate.goodbit, []⟩
#guard doGetBoolAlpha abNumpunct "abbx".toList = ⟨false, Iostate.goodbit, "x".toList⟩
#guard doGetBoolAlpha { numpunctChar with do_truename := "1".toList, do_falsename := "0".toList }
    "1".toList = ⟨true, Iostate.goodbit, []⟩
#guard doGetBoolAlpha { numpunctChar with do_truename := [], do_falsename := [] }
    "1".toList = ⟨false, Iostate.fail, "1".toList⟩
#guard doGetBoolAlpha { numpunctChar with do_truename := [], do_falsename := [] }
    [] = ⟨false, Iostate.fail, []⟩
#guard doGetBoolAlpha numpunctChar "true".toList = ⟨true, Iostate.goodbit, []⟩
#guard doGetBoolAlpha numpunctChar "false".toList = ⟨false, Iostate.goodbit, []⟩
#guard doGetBoolAlpha numpunctChar "truex".toList = ⟨true, Iostate.goodbit, "x".toList⟩
#guard doGetBoolAlpha numpunctChar "trUe".toList = ⟨false, Iostate.fail, "Ue".toList⟩

-- Without boolalpha.
#guard (cNumGet.getBool cIosBase Iostate.goodbit "1".toList) = ⟨true, Iostate.eof, []⟩
#guard (cNumGet.getBool cIosBase Iostate.goodbit "0".toList) = ⟨false, Iostate.eof, []⟩
#guard (cNumGet.getBool cIosBase Iostate.goodbit "2 ".toList) = ⟨true, Iostate.fail, " ".toList⟩
#guard (cNumGet.getBool cIosBase Iostate.goodbit "x".toList) = ⟨false, Iostate.fail, "x".toList⟩
#guard (cNumGet.getBool (cIosBase.setFlags { boolalpha := true }) Iostate.goodbit
      "true".toList) = ⟨true, Iostate.goodbit, []⟩

/-- [category.numeric.general]/1: parsing `"-1"` into an `unsigned short`
extracts the sign before the value is saturated to the most positive
representable value. -/
example : (doGetInt cStrto cImpl ctypeChar numpunctChar 127 {} .unsignedShort Iostate.goodbit
      "-1".toList).value = 65535 := by decide

end CppStd.Text.Part02
