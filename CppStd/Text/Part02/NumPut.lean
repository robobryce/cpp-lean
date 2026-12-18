import CppStd.Text.Part02.NumGet

/-!
# [category.numeric] The numeric category: formatting with `num_put`
-/

namespace CppStd.Text.Part02

/-! ## [locale.nm.put.general]: values and conversion specifiers -/

/-- The value types of the `put` overloads ([locale.nm.put.general],
[facet.num.put.members]). -/
inductive PutValue (φ : Type) where
  | bool (b : Bool)
  | long (v : Int)
  | longLong (v : Int)
  | unsignedLong (v : Nat)
  | unsignedLongLong (v : Nat)
  | double (v : φ)
  | longDouble (v : φ)
  /-- `const void*`: an address or null. -/
  | voidPtr (p : VoidPtr)
  deriving Repr

/-- The `stdio` conversion specifiers of Tables [facet.num.put.int],
[facet.num.put.fp] and the `%p` for `void*`. -/
inductive PutSpec where
  | o | x | X | d | u
  | f | F | e | E | a | A | g | G
  | p
  deriving Repr, DecidableEq, Inhabited

/-- Optional additional qualifiers of Table [facet.num.put.conv]. -/
structure PrintfFlags where
  /-- `+`: `showpos`. -/
  plus : Bool := false
  /-- `#`: `showbase` (integral) or `showpoint` (floating). -/
  sharp : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace PutValue

/-- An integral type other than a character type (Table [facet.num.put.int]). -/
def isIntegral : PutValue φ → Bool
  | long _ | longLong _ | unsignedLong _ | unsignedLongLong _ => true
  | _ => false

/-- A *signed* integral type. -/
def isSigned : PutValue φ → Bool
  | long _ | longLong _ => true
  | _ => false

/-- A floating-point type (Table [facet.num.put.fp]). -/
def isFloating : PutValue φ → Bool
  | double _ | longDouble _ => true
  | _ => false

end PutValue

/-- Table [facet.num.put.int] (ordered): the integral conversion specifier. -/
def putIntSpec (f : Fmtflags) (signed : Bool) : PutSpec :=
  match f.basefield with
  | .oct => .o
  | .hex => if !f.uppercase then .x else .X
  | _ => if signed then .d else .u

/-- Table [facet.num.put.fp] (ordered): the floating-point conversion
specifier. -/
def putFloatSpec (f : Fmtflags) : PutSpec :=
  match f.floatfield with
  | .fixed => if !f.uppercase then .f else .F
  | .scientific => if !f.uppercase then .e else .E
  | .both => if !f.uppercase then .a else .A
  | .none => if !f.uppercase then .g else .G

/-- Table [facet.num.put.length] (ordered): the length modifier. -/
def putLengthModifier : PutValue φ → LengthModifier
  | .long _ | .unsignedLong _ => .l
  | .longLong _ | .unsignedLongLong _ => .ll
  | .longDouble _ => .L
  | _ => .none

/-- Table [facet.num.put.conv] (ordered): the qualifiers prepended to the
conversion specification. -/
def putQualifiers (f : Fmtflags) (v : PutValue φ) : PrintfFlags :=
  if v.isIntegral then ⟨f.showpos, f.showbase⟩
  else if v.isFloating then ⟨f.showpos, f.showpoint⟩
  else {}

/-- [facet.num.put.virtuals]/5: for a floating-point type, if
`floatfield != (fixed | scientific)`, `str.precision()` is the precision of the
conversion specification; otherwise no precision is specified. -/
def putPrecision (str : IosBase α) (v : PutValue φ) : Option Nat :=
  if v.isFloating && str.flags.floatfield ≠ .both then some str.precision else none

/-- Stage 1 for a non-`bool` value: the conversion specifier, length
modifier, qualifiers and precision. -/
def putStage1 (str : IosBase α) (v : PutValue φ) : PutSpec × LengthModifier × PrintfFlags × Option Nat :=
  let f := str.flags
  if v.isIntegral then
    (putIntSpec f v.isSigned, putLengthModifier v, putQualifiers f v, putPrecision str v)
  else if v.isFloating then
    (putFloatSpec f, putLengthModifier v, putQualifiers f v, putPrecision str v)
  else (.p, .none, {}, none)

/-! ## The `printf` of the C library ([c.files]) as a parameter -/

/-- The characters that `printf` would print in the `"C"` locale for a
conversion specification, as used by Stage 1 of [facet.num.put.virtuals]/5:
`printf(spec, val)` with the length modifier, the qualifiers and the optional
precision. The behaviour is the C standard's; it is a parameter here. -/
structure Cprintf (φ : Type) where
  print : PutSpec → LengthModifier → PrintfFlags → Option Nat → PutValue φ → List Char

/-- Digits of `n` in `base` (`2 ≤ base ≤ 16`), most significant first, with
`"0"` for zero; letters upper case if `upper`. -/
def natToRadixAux (base : Nat) (hbase : 1 < base) (upper : Bool) : Nat → List Char
  | n =>
    let q := n / base
    let r := n % base
    let c := if r < 10 then Char.ofNat ('0'.toNat + r)
             else Char.ofNat ((if upper then 'A'.toNat else 'a'.toNat) + r - 10)
    if q = 0 then [c] else natToRadixAux base hbase upper q ++ [c]
termination_by n => n
decreasing_by
  rename_i h
  have hq : n / base ≠ 0 := h
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => hq (by rw [h0]; exact Nat.zero_div base))
  exact Nat.div_lt_self hn hbase

def natToRadix (base : Nat) (upper : Bool) (n : Nat) : List Char :=
  if h : 1 < base then natToRadixAux base h upper n else []

/-- The reference `printf` for the integer conversions in the `"C"` locale:
`%d`, `%u`, `%o`, `%x`, `%X` with the `+` and `#` qualifiers. -/
def printfIntRef (s : PutSpec) (fl : PrintfFlags) (neg : Bool) (mag : Nat) : List Char :=
  let digits (b : Nat) (upper : Bool) := natToRadix b upper mag
  match s with
  | .d =>
    (if neg then ['-'] else if fl.plus then ['+'] else []) ++ digits 10 false
  | .u => digits 10 false
  | .o => (if fl.sharp && digits 8 false ≠ ['0'] then ['0'] else []) ++ digits 8 false
  | .x => (if fl.sharp && mag ≠ 0 then ['0', 'x'] else []) ++ digits 16 false
  | .X => (if fl.sharp && mag ≠ 0 then ['0', 'X'] else []) ++ digits 16 true
  | _ => []

/-- `Cprintf` for integers with the reference behaviour; floating values are
printed by the given function. -/
def Cprintf.ofRef (fp : PutSpec → LengthModifier → PrintfFlags → Option Nat → φ → List Char)
    (ptr : VoidPtr → List Char) : Cprintf φ where
  print := fun s _ fl _ v =>
    match v with
    | .long n => printfIntRef s fl (n < 0) n.natAbs
    | .longLong n => printfIntRef s fl (n < 0) n.natAbs
    | .unsignedLong n | .unsignedLongLong n => printfIntRef s fl false n
    | .double x | .longDouble x => fp s .none fl none x
    | .voidPtr p => ptr p
    | .bool b => printfIntRef s fl false (if b then 1 else 0)

#guard natToRadix 10 false 1234 = "1234".toList
#guard natToRadix 10 false 0 = "0".toList
#guard natToRadix 16 false 255 = "ff".toList
#guard natToRadix 16 true 255 = "FF".toList
#guard natToRadix 8 false 8 = "10".toList
#guard printfIntRef .d {} false 123 = "123".toList
#guard printfIntRef .d {} true 123 = "-123".toList
#guard printfIntRef .d { plus := true } false 123 = "+123".toList
#guard printfIntRef .d { plus := true } true 123 = "-123".toList
#guard printfIntRef .o { sharp := true } false 8 = "010".toList
#guard printfIntRef .o { sharp := true } false 0 = "0".toList
#guard printfIntRef .x { sharp := true } false 255 = "0xff".toList
#guard printfIntRef .X { sharp := true } false 255 = "0XFF".toList
#guard printfIntRef .x { sharp := true } false 0 = "0".toList

/-! ## [facet.num.put.virtuals]/5: Stages 2–4 -/

/-- Where padding is inserted, per the ordered Table [facet.num.put.fill]. -/
inductive PadPos where
  /-- Pad after the sequence (`adjustfield == left`). -/
  | after
  /-- Pad before the sequence (`adjustfield == right`, and the default). -/
  | before
  /-- `adjustfield == internal` and a sign occurs: pad after the sign. -/
  | afterSign
  /-- `adjustfield == internal` and the representation began with `0x` or `0X`:
  pad after `x` or `X`. -/
  | afterPrefix
  deriving Repr, DecidableEq, Inhabited

/-- Table [facet.num.put.fill] (ordered). -/
def padPos (f : Fmtflags) (stage1 : List Char) : PadPos :=
  match f.adjustfield with
  | .left => .after
  | .right => .before
  | .internal =>
    if stage1.head?.map (fun c => c = '-' || c = '+') = some true then .afterSign
    else if stage1.take 2 = ['0', 'x'] || stage1.take 2 = ['0', 'X'] then .afterPrefix
    else .before
  | .none => .before

/-- Stage 2: widen every character with `ctype<widen>` except the decimal
point, which becomes `decimal_point()`, and insert `thousands_sep()` into the
digit groups of the integer part as `grouping()` requires. -/
def putStage2 {α : Type} (ct : CType α) (np : Numpunct α) (charMax : Int) (cs : List Char) :
    List α :=
  -- split into an optional sign and prefix, the integer digits, and the rest
  let split (cs : List Char) : List Char × List Char × List Char :=
    let rec go (pre : List Char) : List Char → List Char × List Char × List Char
      | [] => (pre.reverse, [], [])
      | c :: rest =>
        if isDecDigit c || isHexDigit c then
          let (ds, tail) := (c :: rest).span (fun c => isDecDigit c || isHexDigit c)
          (pre.reverse, ds, tail)
        else go (c :: pre) rest
    go [] cs
  let (pre, ds, tail) := split cs
  let grouped := (pre.map ct.widen) ++ insertThousands charMax np.do_thousands_sep np.do_grouping (ds.map ct.widen)
  let tail' := tail.map (fun c => if c == '.' then np.do_decimal_point else ct.widen c)
  grouped ++ tail'

/-- Stage 3: if `str.width()` is nonzero and the sequence is shorter, add
enough `fill` characters at the padding position. Returns the padded sequence
and the number of fill characters added. -/
def putStage3 (fill : α) (width : Nat) (pos : PadPos) (seq : List α) : List α × Nat :=
  let n := if seq.length < width then width - seq.length else 0
  let pad := List.replicate n fill
  if n = 0 then (seq, 0) else
    match pos with
    | .after => (seq ++ pad, n)
    | .before => (pad ++ seq, n)
    | .afterSign => (seq.take 1 ++ pad ++ seq.drop 1, n)
    | .afterPrefix => (seq.take 2 ++ pad ++ seq.drop 2, n)

/-- Result of `do_put` for a non-`bool` value: the sequence written (Stage 4
outputs it via `*out++ = c`), the number of padding characters and the stream
after `str.width(0)` was called. -/
structure PutResult (α : Type) where
  out : List α
  pad : Nat
  str : IosBase α

/-- [facet.num.put.virtuals]/2–9: `do_put(out, str, fill, val)`. Stage 1
determines the specifier and the characters `printf` would print in the `"C"`
locale; Stage 2 widens and groups; Stage 3 pads; Stage 4 outputs. `out` is the
sequence already written, the result's `out` is `out` followed by the
characters produced. -/
def doPut {α : Type} (cp : Cprintf φ) (ct : CType α) (np : Numpunct α) (charMax : Int)
    (out : List α) (str : IosBase α) (fill : α) (v : PutValue φ) : PutResult α :=
  let (s, len, fl, prec) := putStage1 str v
  let rep := cp.print s len fl prec v
  let seq := putStage2 ct np charMax rep
  let pos := padPos str.flags rep
  let (padded, n) := putStage3 fill str.width pos seq
  ⟨out ++ padded, n, str.setWidth 0⟩

/-- [facet.num.put.virtuals]/10: `do_put(out, str, fill, bool val)`. Without
`boolalpha` it returns `do_put(out, str, fill, (int)val)`; otherwise `s` is
`truename()` or `falsename()` and each character is inserted with
`*out++ = c`. -/
def doPutBool {α : Type} (cp : Cprintf φ) (ct : CType α) (np : Numpunct α) (charMax : Int)
    (out : List α) (str : IosBase α) (fill : α) (b : Bool) : PutResult α :=
  if !str.flags.boolalpha then doPut cp ct np charMax out str fill (.long (if b then 1 else 0))
  else ⟨out ++ (if b then np.do_truename else np.do_falsename), 0, str⟩

/-! ## [locale.nm.put.general], [facet.num.put.members]: the facet and its members -/

/-- [locale.nm.put.general]/1: the facet `num_put<charT, OutputIterator>` with
its virtual functions; an output iterator is modelled by the sequence already
written. -/
structure NumPut (α φ : Type) where
  /-- `do_put(s, f, fill, val)` for the arithmetic and `void*` overloads. -/
  do_put : List α → IosBase α → α → PutValue φ → PutResult α
  /-- `do_put(s, f, fill, bool val)`. -/
  do_put_bool : List α → IosBase α → α → Bool → PutResult α

/-- [facet.num.put.members]/1: each `put(out, str, fill, val)` returns
`do_put(out, str, fill, val)`. -/
def NumPut.put (np : NumPut α φ) (out : List α) (str : IosBase α) (fill : α) (v : PutValue φ) :
    PutResult α := np.do_put out str fill v

/-- `put(out, str, fill, bool val)` returns `do_put(out, str, fill, val)`. -/
def NumPut.putBool (np : NumPut α φ) (out : List α) (str : IosBase α) (fill : α) (b : Bool) :
    PutResult α := np.do_put_bool out str fill b

theorem NumPut.put_eq_doPut (np : NumPut α φ) (out : List α) (str : IosBase α) (fill : α)
    (v : PutValue φ) : np.put out str fill v = np.do_put out str fill v := rfl

/-- The `num_put` facet with the reference behaviour of this section. -/
def numPutRef (cp : Cprintf φ) (charMax : Int) {α : Type} [BEq α] :
    NumPut α φ where
  do_put := fun out str fill v => doPut cp str.loc.ctype str.loc.numpunct charMax out str fill v
  do_put_bool := fun out str fill b =>
    doPutBool cp str.loc.ctype str.loc.numpunct charMax out str fill b

/-! ## Checks -/

def cPrintf : Cprintf Empty := Cprintf.ofRef (fun _ _ _ _ x => Empty.elim x) (fun _ => [])

def cNumPut : NumPut Char Empty := numPutRef cPrintf 127

#guard (cNumPut.put [] cIosBase ' ' (.long 123)).out = "123".toList
#guard (cNumPut.put [] cIosBase ' ' (.long (-123))).out = "-123".toList
#guard (cNumPut.put [] (cIosBase.setFlags { showpos := true }) ' ' (.long 123)).out = "+123".toList
#guard (cNumPut.put [] (cIosBase.setFlags { oct := true }) ' ' (.unsignedLong 8)).out = "10".toList
#guard (cNumPut.put [] (cIosBase.setFlags { oct := true, showbase := true }) ' ' (.unsignedLong 8)).out = "010".toList
#guard (cNumPut.put [] (cIosBase.setFlags { hex := true }) ' ' (.unsignedLong 255)).out = "ff".toList
#guard (cNumPut.put [] (cIosBase.setFlags { hex := true, uppercase := true }) ' ' (.unsignedLong 255)).out = "FF".toList
#guard (cNumPut.put [] (cIosBase.setFlags { hex := true, showbase := true }) ' ' (.unsignedLong 255)).out = "0xff".toList
#guard (cNumPut.put [] (cIosBase.setFlags { hex := true, showbase := true }) ' ' (.unsignedLong 0)).out = "0".toList

-- Grouping and the decimal point (Stage 2).
#guard (cNumPut.put [] groupedIosBase ' ' (.unsignedLong 1234567)).out = "1,234,567".toList
def dotNumpunct : Numpunct Char := { numpunctChar with do_decimal_point := ',' }
def dotIosBase : IosBase Char := { cIosBase with loc := { cIosBase.loc with numpunct := dotNumpunct } }
#guard (putStage2 ctypeChar dotNumpunct 127 "1.5".toList) = ['1', ',', '5']
#guard (putStage2 ctypeChar groupedNumpunct 127 "1234567.89".toList) = "1,234,567.89".toList
#guard (putStage2 ctypeChar groupedNumpunct 127 "-1234567".toList) = "-1,234,567".toList
-- The `0x` prefix is not part of the digit run.
#guard (putStage2 ctypeChar groupedNumpunct 127 "0xff".toList) = ['0', 'x', 'f', 'f']

-- Padding (Stage 3), Table [facet.num.put.fill].
def wideIosBase (w : Nat) (f : Fmtflags) : IosBase Char :=
  { flags := f, precision := cIosBase.precision, width := w, loc := cIosBase.loc }
#guard (cNumPut.put [] (wideIosBase 6 { left := true }) '*' (.long 123)).out = "123***".toList
#guard (cNumPut.put [] (wideIosBase 6 { right := true }) '*' (.long 123)).out = "***123".toList
#guard (cNumPut.put [] (wideIosBase 7 { internal := true }) '*' (.long (-123))).out = "-***123".toList
#guard (cNumPut.put [] (wideIosBase 6 { internal := true }) '*' (.long 123)).out = "***123".toList
#guard (cNumPut.put [] (wideIosBase 7 { internal := true }) '*' (.long 123)).out = "****123".toList
#guard (cNumPut.put [] (wideIosBase 8 { internal := true, hex := true, showbase := true }) '*'
      (.unsignedLong 255)).out = "0x****ff".toList
#guard (cNumPut.put [] (wideIosBase 2 {}) '*' (.long 123)).out = "123".toList
#guard (cNumPut.put [] (wideIosBase 6 {}) '*' (.long 123)).pad = 3
#guard (cNumPut.put [] (wideIosBase 6 {}) '*' (.long 123)).str.width = 0
#guard (cNumPut.putBool [] cIosBase ' ' true).out = "1".toList
#guard (cNumPut.putBool [] (cIosBase.setFlags { boolalpha := true }) ' ' false).out = "false".toList

/-- The width is reset to 0 by `do_put` (`str.width(0)` is called). -/
theorem doPut_width_zero (cp : Cprintf φ) (ct : CType α) (np : Numpunct α) (charMax : Int)
    (out : List α) (str : IosBase α) (fill : α) (v : PutValue φ) :
    (doPut cp ct np charMax out str fill v).str = str.setWidth 0 := rfl

/- Round trip ([facet.num.put.virtuals], [facet.num.get.virtuals]): a value
printed by `num_put` and read back by `num_get` with the same flags yields the
value; `eofbit` is set since the whole field is consumed. -/
def readBackLong (str : IosBase Char) (out : List Char) : Int :=
  (cNumGet.getInt str Iostate.goodbit .long out).value

def octPutIosBase : IosBase Char := (groupedIosBase.setFlags { oct := true })
def hexPutIosBase : IosBase Char := (groupedIosBase.setFlags { hex := true, showbase := true })

#guard readBackLong cIosBase (cNumPut.put [] cIosBase ' ' (.long (-1234567))).out = -1234567
#guard readBackLong octPutIosBase (cNumPut.put [] octPutIosBase ' ' (.unsignedLong 1234567)).out = 1234567
#guard readBackLong hexPutIosBase (cNumPut.put [] hexPutIosBase ' ' (.unsignedLong 1234567)).out = 1234567
#guard readBackLong groupedIosBase (cNumPut.put [] groupedIosBase ' ' (.long 1234567)).out = 1234567
#guard (cNumGet.getBool cIosBase Iostate.goodbit (cNumPut.putBool [] cIosBase ' ' true).out).value = true
-- Padding with `*` on the left (right adjustment) leaves nothing convertible; padding on
-- the right (left adjustment) leaves the field intact.
#guard readBackLong cIosBase (cNumPut.put [] (wideIosBase 8 { right := true }) '*' (.long 123)).out = 0
#guard readBackLong cIosBase (cNumPut.put [] (wideIosBase 8 { left := true }) '*' (.long 123)).out = 123

end CppStd.Text.Part02
