import CppStd.Text.Part03.Format.Spec

/-!
# Formatting of individual arguments

The executable core of the standard formatter specializations
([format.string.std]): integer conversion as `to_chars`, the `#`, sign,
`0`, `width`, `precision`, `L` and `type` options, applied per Tables
[format.align] to [format.type.ptr]. The conversions delegated to
[charconv.to.chars] for floating-point, and the escaped representations of
[format.string.escaped], are parameters of the implementation.
-/

namespace CppStd.Text.Part03

/-! ## Arguments -/

/-- A formatting argument, by kind of type. -/
inductive Arg where
  /-- An integral type other than `bool` and `charT`. -/
  | int (v : Int)
  /-- `charT`. -/
  | char (c : Char)
  /-- `bool`. -/
  | bool (b : Bool)
  /-- A floating-point type. -/
  | float (v : Float)
  /-- A pointer type or `nullptr_t` (its address as an integer). -/
  | ptr (p : Nat)
  /-- A string type. -/
  | string (s : List Char)
  deriving Repr

/-- The kind of an argument's type. -/
def Arg.kind : Arg → ArgKind
  | .int _ => .int
  | .char _ => .charT
  | .bool _ => .bool
  | .float _ => .float
  | .ptr _ => .ptr
  | .string _ => .string

/-- The exception type `format_error` ([format.error]). -/
inductive FormatError where
  /-- Constructed with a message. -/
  | mk (what : String)
  deriving Repr, DecidableEq, Inhabited

instance {α β : Type} [BEq α] [BEq β] : BEq (Except α β) :=
  ⟨fun a b =>
    match a, b with
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false⟩

/-- Whether a formatting step failed. -/
def isFormatError {α β : Type} (r : Except α β) : Bool :=
  match r with
  | .error _ => true
  | .ok _ => false

/-! ## Integer conversion (`to_chars` with a base) -/

/-- Digit value `d` in base ≤ 16. -/
def digitChar (upper : Bool) (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat ((if upper then 55 else 87) + d)

/-- `to_chars(first, last, value, base)` for a non-negative value: the
shortest representation in `base`, without leading zeros (`"0"` for zero),
with digits above 9 in lower or upper case. `k` bounds the number of digits
produced (`n + 1` suffices for `base ≥ 2`). -/
def natToBaseGo (base : Nat) (upper : Bool) (k : Nat) (n : Nat) : List Char :=
  match k with
  | 0 => []
  | k + 1 =>
      if n < base then [digitChar upper n]
      else natToBaseGo base upper k (n / base) ++ [digitChar upper (n % base)]

/-- `to_chars(first, last, value, base)` for a non-negative value. -/
def natToBase (base : Nat) (upper : Bool) (n : Nat) : List Char :=
  natToBaseGo base upper (n + 1) n

/-- `to_chars(first, last, value, base)`: a minus sign for negative values. -/
def intToBase (base : Nat) (upper : Bool) (v : Int) : List Char :=
  (if v < 0 then ['-'] else []) ++ natToBase base upper v.natAbs

/-- `to_chars(first, last, value)`: decimal. -/
def intToChars (v : Int) : List Char := intToBase 10 false v

#guard natToBase 2 false 42 == "101010".toList
#guard natToBase 8 false 42 == "52".toList
#guard natToBase 16 false 42 == "2a".toList
#guard natToBase 16 true 42 == "2A".toList
#guard natToBase 10 false 0 == "0".toList
#guard intToChars (-42) == "-42".toList
#guard intToChars 0 == "0".toList

/-! ## The implementation's part -/

/-- The parts of formatting delegated elsewhere: `to_chars` for
floating-point ([charconv.to.chars]), the escaped representations
([format.string.escaped]), the range of `charT` ([basic.fundamental]), and
the locale's `numpunct` facets ([facet.numpunct]). -/
structure FormatImpl where
  /-- Code points with `East_Asian_Width` `W` or `F` (UAX #44). -/
  eastAsianWide : Char → Bool
  /-- `to_chars(first, last, value, chars_format, precision)`. -/
  floatToChars : FloatPresentation → Option Nat → Bool → Float → List Char
  /-- Whether the value is negative or negative zero (its `to_chars` output
  already carries a minus sign). -/
  floatNegative : Float → Bool
  /-- Whether the value is negative zero. -/
  floatNegZero : Float → Bool
  /-- Whether the value is an infinity or NaN. -/
  floatIsInfNaN : Float → Bool
  /-- `static_cast<charT>(value)`: `none` if `value` is not in the range of
  representable values for `charT`. -/
  charOfValue : Int → Option Char
  /-- The escaped string of [format.string.escaped]. -/
  escapeString : List Char → List Char
  /-- The escaped character of [format.string.escaped]. -/
  escapeChar : Char → List Char
  /-- `numpunct<charT>::grouping()`. -/
  grouping : List Nat
  /-- `numpunct<charT>::thousands_sep()`. -/
  thousandsSep : Char
  /-- `numpunct<charT>::decimal_point()`. -/
  decimalPoint : Char
  /-- `numpunct<charT>::truename()`. -/
  trueName : List Char
  /-- `numpunct<charT>::falsename()`. -/
  falseName : List Char

instance : Inhabited FormatImpl where
  default :=
    { eastAsianWide := fun _ => false
      , floatToChars := fun _ _ _ _ => []
      , floatNegative := fun _ => false
      , floatNegZero := fun _ => false
      , floatIsInfNaN := fun _ => false
      , charOfValue := fun _ => none
      , escapeString := id
      , escapeChar := fun c => [c]
      , grouping := []
      , thousandsSep := ','
      , decimalPoint := '.'
      , trueName := "true".toList
      , falseName := "false".toList }

/-- [format.string.std]/14: digit grouping as if obtained with
`numpunct<charT>::grouping()` and `thousands_sep()`: each number in
`grouping` is the count of digits in a group, counted from the least
significant digits; the last count repeats; `0` ends the grouping. -/
def groupDigits (grouping : List Nat) (sep : Char) (digits : List Char) : List Char :=
  match grouping with
  | [] => digits
  | g :: gs =>
      let n := digits.length
      if _h : g = 0 || n ≤ g then digits
      else
        groupDigits (if gs.isEmpty then [g] else gs) sep (digits.take (n - g))
          ++ [sep] ++ digits.drop (n - g)
termination_by digits.length
decreasing_by
  rw [List.length_take, Nat.min_eq_left (by omega)]
  have hg : g ≠ 0 ∧ g < n := by simpa using _h
  omega

#guard groupDigits [3] ',' "1234".toList == "1,234".toList
#guard groupDigits [3] ',' "123456789".toList == "123,456,789".toList
#guard groupDigits [3, 2] ',' "1234567".toList == "12,34,567".toList
#guard groupDigits [] ',' "1234".toList == "1234".toList

/-! ## Validity of a specification for an argument kind -/

/-- [format.string.std]: whether a `type` option is one of the options in the
table for the argument kind. -/
def typeValidFor (k : ArgKind) (type : Option Char) : Bool :=
  match k with
  | .int => (presentationOf intTypeTable type).isSome
  | .charT => (presentationOf charTypeTable type).isSome
  | .bool => (presentationOf boolTypeTable type).isSome
  | .float => (presentationOf floatTypeTable type).isSome
  | .ptr => (presentationOf ptrTypeTable type).isSome
  | .string => (presentationOf stringTypeTable type).isSome

/-- [format.string.std]/5, 6, 8, 13, 15–19: the options that are valid for
an argument kind. A specification with an invalid option is not a format
string for the argument. -/
def validSpecFor (k : ArgKind) (s : StdFormatSpec) : Bool :=
  ((s.sign.isSome → k.isArithmeticNonCharBool || s.intTypeSpecified))
  && ((s.alt → k.isArithmeticNonCharBool || s.intTypeSpecified))
  && ((s.zero → k.isArithmeticOrPointer || s.intTypeSpecified))
  && ((s.precision.isSome → k = .float || k = .string))
  && ((s.localized → k.isArithmetic))
  && typeValidFor k s.type

/-! ## Padding -/

/-- [format.string.std]/2–5, Table [format.align]: pad the formatted sequence
to the minimum field width with the fill character, using the alignment
option or the default for the kind. -/
def pad (I : FormatImpl) (k : ArgKind) (s : StdFormatSpec) (min : Nat) (body : List Char) :
    List Char :=
  applyAlign (s.align.getD (defaultAlign k s.intTypeSpecified)) s.fillChar
    (paddingWidth min (fieldWidth I.eastAsianWide body)) body

/-! ## Integers -/

/-- Format an integral value according to Tables [format.type.int],
[format.sign], and the `#` and `0` options ([format.string.std]/6, 7, 9).
`min` is the resolved minimum field width. -/
def formatInt (I : FormatImpl) (s : StdFormatSpec) (min : Nat) (v : Int) :
    Except FormatError (List Char) :=
  match presentationOf intTypeTable s.type with
  | none => .error <| .mk "invalid integer presentation type"
  | some .toChar =>
      -- `c`: copies `static_cast<charT>(value)` to the output; throws
      -- `format_error` if `value` is not in the range of representable
      -- values for `charT`
      match I.charOfValue v with
      | some c => .ok [c]
      | none => .error <| .mk "value is not in the range of representable values for charT"
  | some (.toChars base pref upper) =>
      let tc := intToBase base upper v
      let (sign, digits) := match tc with
        | '-' :: d => (['-'], d)
        | d => ([], d)
      -- `#`: the base prefix is inserted after the sign character (if any)
      -- or before the output of `to_chars`; `0` for octal only if nonzero
      let pref := if base = 8 && v = 0 then [] else pref
      let withAlt := if s.alt then sign ++ pref ++ digits else tc
      let withSign := signPrefix s.sign (v ≥ 0) false ++ withAlt
      -- `0`: pads by inserting the `0` character `n` times following the
      -- sign or base prefix indicators (if any), where `n` is `0` if the
      -- `align` option is present and the padding width otherwise
      let body :=
        if s.zero && s.align.isNone then
          let sg := signPrefix s.sign (v ≥ 0) false ++ sign
          let bare := sg ++ pref ++ digits
          let n := paddingWidth min (bare.map (codePointWidth I.eastAsianWide) |>.sum)
          sg ++ pref ++ List.replicate n '0' ++ digits
        else withSign
      .ok body

/-! ## Strings -/

/-- The longest prefix of a string whose field width is at most `p`
([format.string.std]/13, for string types). -/
def takeWidth (I : FormatImpl) (p : Nat) (s : List Char) : List Char :=
  match s with
    | [] => []
    | c :: rest =>
        let w := codePointWidth I.eastAsianWide c
        if w ≤ p then c :: takeWidth I (p - w) rest else []

/-- Format a string according to Table [format.type.string] and the
`precision` option. -/
def formatString (I : FormatImpl) (s : StdFormatSpec) (str : List Char) : Except FormatError (List Char) :=
  match presentationOf stringTypeTable s.type with
  | none => .error <| .mk "invalid string presentation type"
  | some escaped =>
      let body := if escaped then I.escapeString str else str
      .ok (match s.precision with
        | none => body
        | some p => takeWidth I (sizeOptValue p) body)
where
  /-- The value of a resolved width or precision option. -/
  sizeOptValue (p : SizeOpt) : Nat :=
    match p with
    | .literal n => n
    | .argId _ => 0

/-! ## `charT`, `bool`, pointers, floating-point -/

/-- Format a `charT` value according to Table [format.type.char]. -/
def formatCharT (I : FormatImpl) (s : StdFormatSpec) (min : Nat) (c : Char) : Except FormatError (List Char) :=
  match presentationOf charTypeTable s.type with
  | none => .error <| .mk "invalid charT presentation type"
  | some CharBoolPresentation.copy => .ok [c]
  | some CharBoolPresentation.escaped => .ok (I.escapeChar c)
  | some CharBoolPresentation.asInt => formatInt I s min (c.toNat : Int)

/-- Format a `bool` according to Table [format.type.bool]. -/
def formatBool (I : FormatImpl) (s : StdFormatSpec) (min : Nat) (b : Bool) : Except FormatError (List Char) :=
  match presentationOf boolTypeTable s.type with
  | none => .error <| .mk "invalid bool presentation type"
  | some CharBoolPresentation.escaped => .error <| .mk "invalid bool presentation type"
  | some CharBoolPresentation.copy =>
      .ok (if s.localized then (if b then I.trueName else I.falseName)
           else if b then "true".toList else "false".toList)
  | some CharBoolPresentation.asInt => formatInt I s min (if b then 1 else 0)

/-- Format a pointer according to Table [format.type.ptr]. -/
def formatPtr (s : StdFormatSpec) (p : Nat) : Except FormatError (List Char) :=
  match presentationOf ptrTypeTable s.type with
  | none => .error <| .mk "invalid pointer presentation type"
  | some (.hex upper) => .ok ((if upper then "0X" else "0x").toList ++ natToBase 16 upper p)

/-- Format a floating-point value according to Table [format.type.float];
lower-case presentation types format infinity and NaN as `inf` and `nan`,
upper-case ones as `INF` and `NAN`, with a sign if indicated by the `sign`
option. -/
def formatFloat (I : FormatImpl) (s : StdFormatSpec) (v : Float) : Except FormatError (List Char) :=
  match presentationOf floatTypeTable s.type with
  | none => .error <| .mk "invalid floating-point presentation type"
  | some p =>
      let upper := match p with
        | .hex => s.type == some 'A'
        | .scientific u => u
        | .fixed => s.type == some 'F'
        | .general _ u => u
      let defaultPrec : Option Nat := match p with
        | .hex => none
        | .scientific _ => some 6
        | .fixed => some 6
        | .general d _ => d
      let prec := s.precision.map (fun q => match q with
        | .literal n => n
        | .argId _ => 0) <|> defaultPrec
      if I.floatIsInfNaN v then
        .ok (signPrefix s.sign ((I.floatNegative v) = false) (I.floatNegZero v) ++
          (if upper then (if v.isNaN then "NAN".toList else "INF".toList)
           else (if v.isNaN then "nan".toList else "inf".toList)))
      else
        let body := I.floatToChars p prec s.alt v
        .ok (signPrefix s.sign ((I.floatNegative v) = false) (I.floatNegZero v) ++ body)

/-! ## The standard formatter -/

/-- The standard formatter for fundamental and string types: checks the
specification against the argument's kind and formats with padding
([format.string.std]/1). `min` is the resolved minimum field width. -/
def formatArg (I : FormatImpl) (s : StdFormatSpec) (min : Nat) (a : Arg) :
    Except FormatError (List Char) := do
  if !validSpecFor a.kind s then
    throw <| .mk "invalid format specification for argument type"
  else
    let body ← match a with
      | .int v => formatInt I s min v
      | .char c => formatCharT I s min c
      | .bool b => formatBool I s min b
      | .float v => formatFloat I s v
      | .ptr p => formatPtr s p
      | .string str => formatString I s str
    let body := match a with
      | .int _v =>
          if s.localized then
            match body with
            | '-' :: d => ['-'] ++ groupDigits I.grouping I.thousandsSep d
            | d => groupDigits I.grouping I.thousandsSep d
          else body
      | _ => body
    .ok (pad I a.kind s min body)

/-! ## The draft's examples -/

open CppStd.Text.Part03 in
example : (parseStdFormatSpec "6".toList).map Prod.fst =
    some { width := some (.literal 6) } := by rfl

-- [format.string.std]/4: alignment examples.
#guard (formatArg default {} 6 (.int 42)) == .ok "    42".toList
#guard (formatArg default {} 6 (.char 'x')) == .ok "x     ".toList
#guard (formatArg default { fill := '*', align := some .left } 6 (.char 'x')) == .ok "x*****".toList
#guard (formatArg default { fill := '*', align := some .right } 6 (.char 'x')) == .ok "*****x".toList
#guard (formatArg default { fill := '*', align := some .center } 6 (.char 'x')) == .ok "**x***".toList
#guard (formatArg default { width := some (.literal 6), type := some 'd' } 6 (.char 'x')) == .ok "   120".toList
#guard (formatArg default {} 6 (.bool true)) == .ok "true  ".toList
#guard (formatArg default { fill := '*', align := some .left, precision := some (.literal 3) } 6
    (.string "123456".toList)) == .ok "123***".toList
#guard (formatArg default { zero := true, width := some (.literal 2) } 2 (.int 1234)) == .ok "1234".toList
#guard (formatArg default { fill := '*', align := some .left } 0 (.string "12".toList)) == .ok "12".toList
#guard (formatArg default { fill := '*', align := some .left } 6 (.string "12345678".toList))
    == .ok "12345678".toList

-- [format.string.std]/9: the `0` option.
#guard (formatArg default { sign := some .plus, zero := true, width := some (.literal 6), type := some 'd' } 6
    (.char 'x')) == .ok "+00120".toList
#guard (formatArg default { alt := true, zero := true, width := some (.literal 6), type := some 'x' } 6
    (.int 10)) == .ok "0x000a".toList
#guard (formatArg default { align := some .left, zero := true, width := some (.literal 6) } 6
    (.int (-42))) == .ok "-42   ".toList

-- [format.string.std]/17: integer presentation types.
#guard (formatArg default {} 0 (.int 42)) == .ok "42".toList
#guard (formatArg default { type := some 'b' } 0 (.int 42)) == .ok "101010".toList
#guard (formatArg default { type := some 'o' } 0 (.int 42)) == .ok "52".toList
#guard (formatArg default { type := some 'x' } 0 (.int 42)) == .ok "2a".toList
#guard (formatArg default { alt := true, type := some 'x' } 0 (.int 42)) == .ok "0x2a".toList
#guard (formatArg default { alt := true, type := some 'X' } 0 (.int 42)) == .ok "0X2A".toList
#guard (formatArg default { alt := true, type := some 'b' } 0 (.int 5)) == .ok "0b101".toList
#guard (formatArg default { alt := true, type := some 'o' } 0 (.int 0)) == .ok "0".toList
#guard (formatArg default { alt := true, type := some 'o' } 0 (.int 8)) == .ok "010".toList

-- [format.string.std]/18: `charT` presentation types.
#guard (formatArg default { type := some 'c' } 0 (.char 'x')) == .ok "x".toList
#guard (formatArg default { type := some 'x' } 0 (.char 'x')) == .ok "78".toList
#guard (formatArg default { type := some '?' } 0 (.char 'x')) == .ok "x".toList

-- [format.string.std]/19: `bool` presentation types.
#guard (formatArg default { type := some 's' } 0 (.bool false)) == .ok "false".toList
#guard (formatArg default { type := some 'x' } 0 (.bool true)) == .ok "1".toList
#guard (formatArg default { type := some 'b' } 0 (.bool true)) == .ok "1".toList

-- [format.string.std]/21: pointer presentation types.
#guard (formatArg default {} 0 (.ptr 255)) == .ok "0xff".toList
#guard (formatArg default { type := some 'P' } 0 (.ptr 255)) == .ok "0XFF".toList

-- Invalid options are errors: a `sign` for a string, `precision` for an int.
#guard (formatArg default { sign := some .plus } 0 (.string "a".toList) |> isFormatError)
#guard (formatArg default { precision := some (.literal 2) } 0 (.int 1) |> isFormatError)
#guard (formatArg default { type := some 'p' } 0 (.int 1) |> isFormatError)

-- The sign option for non-negative and negative values ([format.string.std]/7).
#guard signPrefix (some .plus) true false == "+".toList
#guard signPrefix (some .minus) true false == []
#guard signPrefix (some .space) true false == " ".toList
#guard signPrefix (some .plus) false false == []
#guard signPrefix (some .space) true true == []

end CppStd.Text.Part03
