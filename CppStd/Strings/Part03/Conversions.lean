import CppStd.Strings.Part03.Basic

/-!
# [string.conversions] Numeric conversions

`to_string` / `to_wstring` return `format("{}", val)`. Each `stX` function
calls `strtoX`/`wcstoX` with `str.c_str()`, `idx` and `base`, and reports
the outcome: throws `invalid_argument` if no conversion could be performed,
throws `out_of_range` as specified per function (ERANGE, or value outside
the range of representable values), and otherwise stores the index of the
first unconverted character in `*idx` (if `idx != nullptr`) and returns the
value.
-/

namespace CppStd.Strings.Part03

/-- Type of the numeric result of a conversion function. -/
inductive NumType where
  /-- `int` -/
  | int
  /-- `long int` -/
  | long
  /-- `unsigned long int` -/
  | ulong
  /-- `long long int` -/
  | longLong
  /-- `unsigned long long int` -/
  | ulongLong
  /-- `float` -/
  | float
  /-- `double` -/
  | double
  /-- `long double` -/
  | longDouble
  deriving Repr, DecidableEq, Inhabited

/-- Character width of the string argument ([string.conversions] declares
each function for `charT` being `char` or `wchar_t`). -/
inductive CharWidth where
  /-- `charT` is `char`; the C function is `strtoX`. -/
  | narrow
  /-- `charT` is `wchar_t`; the C function is `wcstoX`. -/
  | wide
  deriving Repr, DecidableEq, Inhabited

/-- Which conditions make an `stX` function throw `out_of_range`. The
narrow functions throw on `ERANGE` or on a value outside the range of
representable values; the wide integer functions mention only the latter
and the wide floating-point functions only the former. -/
inductive RangeRule where
  /-- `errno == ERANGE` only. -/
  | erange
  /-- Converted value outside the range of representable values only. -/
  | range
  /-- Either condition. -/
  | erangeAndRange
  deriving Repr, DecidableEq

def RangeRule.throwsOnErange : RangeRule → Bool
  | .erange => true
  | .range => false
  | .erangeAndRange => true

def RangeRule.throwsOnRange : RangeRule → Bool
  | .erange => false
  | .range => true
  | .erangeAndRange => true

/-- One `stX` function of [string.conversions]: its name, the C function it
calls, the numeric type it yields, whether it takes a `base` argument and
when it throws `out_of_range`. -/
structure Conversion where
  /-- e.g. `"stoi"` (the wide functions have the same names). -/
  name : String
  /-- e.g. `"strtol"`. -/
  cfunc : String
  /-- Numeric result type. -/
  numType : NumType
  /-- Whether the function has the trailing `int base = 10` parameter. -/
  hasBase : Bool
  /-- Throws clause for `out_of_range`. -/
  rangeRule : RangeRule
  deriving Repr, DecidableEq

/-- [string.conversions]/1: the five integer functions for `charT = char`.
The first two call `strtol(str.c_str(), ptr, base)`, the last three call
`strtoul`, `strtoll` and `strtoull` with the same arguments. -/
def narrowIntConversions : List Conversion :=
  [ { name := "stoi", cfunc := "strtol", numType := .int, hasBase := true, rangeRule := .erangeAndRange }
  , { name := "stol", cfunc := "strtol", numType := .long, hasBase := true, rangeRule := .erangeAndRange }
  , { name := "stoul", cfunc := "strtoul", numType := .ulong, hasBase := true, rangeRule := .erangeAndRange }
  , { name := "stoll", cfunc := "strtoll", numType := .longLong, hasBase := true, rangeRule := .erangeAndRange }
  , { name := "stoull", cfunc := "strtoull", numType := .ulongLong, hasBase := true, rangeRule := .erangeAndRange } ]

/-- [string.conversions]/2: the three floating-point functions for
`charT = char`; they call `strtof`, `strtod` and `strtold` with
`str.c_str()` and `ptr`. -/
def narrowFloatConversions : List Conversion :=
  [ { name := "stof", cfunc := "strtof", numType := .float, hasBase := false, rangeRule := .erangeAndRange }
  , { name := "stod", cfunc := "strtod", numType := .double, hasBase := false, rangeRule := .erangeAndRange }
  , { name := "stold", cfunc := "strtold", numType := .longDouble, hasBase := false, rangeRule := .erangeAndRange } ]

/-- [string.conversions]/3–4: the same eight functions for
`charT = wchar_t`, calling `wcstoX(str.c_str(), ptr, base)`. -/
def wideConversions : List Conversion :=
  (narrowIntConversions.map fun c =>
      { c with cfunc := "wcs" ++ c.cfunc.drop 3, rangeRule := .range }) ++
  (narrowFloatConversions.map fun c =>
      { c with cfunc := "wcs" ++ c.cfunc.drop 3, rangeRule := .erange })

/-- The complete synopsis of [string.conversions]: 8 narrow + 8 wide
`stX` functions (the wide ones overload the narrow names). -/
def conversions : List Conversion :=
  narrowIntConversions ++ narrowFloatConversions ++ wideConversions

#guard narrowIntConversions.length = 5
#guard narrowFloatConversions.length = 3
#guard wideConversions.length = 8
#guard conversions.length = 16

#guard (narrowIntConversions.map Conversion.name) = ["stoi", "stol", "stoul", "stoll", "stoull"]
#guard (narrowFloatConversions.map Conversion.name) = ["stof", "stod", "stold"]
#guard (wideConversions.map Conversion.cfunc) =
  ["wcstol", "wcstol", "wcstoul", "wcstoll", "wcstoull", "wcstof", "wcstod", "wcstold"]
#guard (wideConversions.map Conversion.name) = (narrowIntConversions ++ narrowFloatConversions).map
  (fun c => c.name)

/-- The eight `stX` names; each names a narrow and a wide function. -/
def conversionNames : List String :=
  (narrowIntConversions ++ narrowFloatConversions).map Conversion.name

/-- `base` is valid if it is `0` (auto-detect) or in `2..36`
([c.strtol]). -/
def Base.valid (b : Nat) : Prop := b = 0 ∨ 2 ≤ b ∧ b ≤ 36

/-- The `base` argument of the integer conversion functions. -/
abbrev Base := Nat

/-- Outcome of the underlying C function (`strtoX`/`wcstoX`): a value and
the number of characters consumed, no conversion, or an out-of-range value
(for which the C function returns a clamped value and sets `ERANGE`). -/
inductive COutcome (α : Type u) where
  /-- Converted value, with the index of the first unconverted character. -/
  | ok (value : α) (consumed : Nat)
  /-- No conversion could be performed (`endptr == str`). -/
  | noConversion
  /-- The value is out of range (`errno == ERANGE`); the C function returns
  `v` and consumes `n` characters. -/
  | outOfRange (value : α) (consumed : Nat)
  deriving Repr, DecidableEq

/-- [string.conversions] Effects and Throws, as a function of the C outcome
and of whether the converted value is representable in the return type.
The result is the value (or the exception) together with what (if
anything) is stored in `*idx`. -/
def report (c : Conversion) (fits : α → Bool) (o : COutcome α) (idx : Option Nat) :
    Except StdException (α × Option Nat) :=
  match o with
  | .ok v n =>
      if c.rangeRule.throwsOnRange && !fits v then .error (.out_of_range)
      else .ok (v, idx.map (fun _ => n))
  | .outOfRange v n =>
      if c.rangeRule.throwsOnErange then .error (.out_of_range)
      else .ok (v, idx.map (fun _ => n))
  | .noConversion => .error (.invalid_argument)

/-- A call `cX(str, idx, base)`: the C function is applied to `str.c_str()`,
`idx` and `base`, and the outcome reported. `fits` models "the converted
value is outside the range of representable values for the return type". -/
def convert (c : Conversion) (str : BasicString Char) (idx : Option Nat) (base : Base)
    (fits : α → Bool) (cfunc : List Char → Base → COutcome α) :
    Except StdException (α × Option Nat) :=
  report c fits (cfunc str.chars base) idx

/-- Effects: on success the value is returned and, when `idx` is non-null,
`*idx` receives the index of the first unconverted character. -/
theorem convert_ok (c : Conversion) (str : BasicString Char) (idx : Option Nat) (base : Base)
    (fits : α → Bool) (cfunc : List Char → Base → COutcome α) (v : α) (n : Nat)
    (h : cfunc str.chars base = .ok v n) (hf : fits v = true) :
    convert c str idx base fits cfunc = .ok (v, idx.map (fun _ => n)) := by
  simp [convert, report, h, hf]

/-- Throws `out_of_range` when the converted value is not representable in
the return type and the function's Throws clause covers that. -/
theorem convert_outOfRange_value (c : Conversion) (str : BasicString Char) (idx : Option Nat) (base : Base)
    (fits : α → Bool) (cfunc : List Char → Base → COutcome α) (v : α) (n : Nat)
    (h : cfunc str.chars base = .ok v n) (hf : fits v = false)
    (hr : c.rangeRule.throwsOnRange = true) :
    convert c str idx base fits cfunc = .error (.out_of_range) := by
  simp [convert, report, h, hf, hr]

/-- Throws `out_of_range` when the C function sets `ERANGE` and the
function's Throws clause covers that. -/
theorem convert_outOfRange_erange (c : Conversion) (str : BasicString Char) (idx : Option Nat) (base : Base)
    (fits : α → Bool) (cfunc : List Char → Base → COutcome α) (v : α) (n : Nat)
    (h : cfunc str.chars base = .outOfRange v n) (hr : c.rangeRule.throwsOnErange = true) :
    convert c str idx base fits cfunc = .error (.out_of_range) := by
  simp [convert, report, h, hr]

/-- When `ERANGE` is not covered by the Throws clause, the value returned
by the C function is returned. -/
theorem convert_erange_not_thrown (c : Conversion) (str : BasicString Char) (idx : Option Nat) (base : Base)
    (fits : α → Bool) (cfunc : List Char → Base → COutcome α) (v : α) (n : Nat)
    (h : cfunc str.chars base = .outOfRange v n) (hr : c.rangeRule.throwsOnErange = false) :
    convert c str idx base fits cfunc = .ok (v, idx.map (fun _ => n)) := by
  simp [convert, report, h, hr]

/-- Throws: `invalid_argument` if no conversion is performed. -/
theorem convert_noConversion (c : Conversion) (str : BasicString Char) (idx : Option Nat) (base : Base)
    (fits : α → Bool) (cfunc : List Char → Base → COutcome α)
    (h : cfunc str.chars base = .noConversion) :
    convert c str idx base fits cfunc = .error (.invalid_argument) := by
  simp [convert, report, h]

/-- When `idx` is null, nothing is stored; the call is exactly the report
of the C outcome. -/
theorem convert_idx_none (c : Conversion) (str : BasicString Char) (base : Base)
    (fits : α → Bool) (cfunc : List Char → Base → COutcome α) :
    convert c str none base fits cfunc = report c fits (cfunc str.chars base) none := rfl

/-- A call is a report of the C function's outcome. -/
theorem convert_eq_report (c : Conversion) (str : BasicString Char) (idx : Option Nat) (base : Base)
    (fits : α → Bool) (cfunc : List Char → Base → COutcome α) :
    convert c str idx base fits cfunc = report c fits (cfunc str.chars base) idx := rfl

/-- The exception thrown is one of the two specified, naming the function. -/
theorem convert_error_name (c : Conversion) (str : BasicString Char) (idx : Option Nat) (base : Base)
    (fits : α → Bool) (cfunc : List Char → Base → COutcome α) (e : StdException)
    (h : convert c str idx base fits cfunc = .error e) :
    e = .invalid_argument ∨ e = .out_of_range := by
  simp only [convert] at h
  cases hc : cfunc str.chars base with
  | ok v n =>
      rw [hc] at h
      rw [report] at h
      split at h
      · exact Or.inr (Except.error.inj h).symm
      · exact absurd h (by simp)
  | outOfRange v n =>
      rw [hc] at h
      rw [report] at h
      split at h
      · exact Or.inr (Except.error.inj h).symm
      · exact absurd h (by simp)
  | noConversion =>
      rw [hc] at h
      rw [report] at h
      exact Or.inl (Except.error.inj h).symm

/-! ### `to_string` / `to_wstring` -/

/-- A value that can be formatted by `format("{}", val)`
([format.formatter.spec]); `format` is left abstract. -/
class Formattable (α : Type u) where
  /-- `format("{}", val)` as a character sequence. -/
  format : α → List Char

instance (priority := low) : Formattable Int where
  format v := (toString v).toList

instance (priority := low) : Formattable Float where
  format v := (toString v).toList

instance : Formattable Bool where
  format v := (toString v).toList

/-- [string.conversions]/5: `string to_string(val)` returns
`format("{}", val)`; the overloads for integral types are `constexpr`. -/
def toString [Formattable α] (val : α) : BasicString Char := ⟨Formattable.format val⟩

/-- [string.conversions]/6: `wstring to_wstring(val)` returns
`format(L"{}", val)`. -/
def toWideString [Formattable α] (val : α) : BasicString Char := ⟨Formattable.format val⟩

theorem toString_eq [Formattable α] (val : α) : (toString val).chars = Formattable.format val := rfl

theorem toWideString_eq [Formattable α] (val : α) :
    (toWideString val).chars = Formattable.format val := rfl

/-- The nine overloads of `to_string`: `int`, `unsigned`, `long`,
`unsigned long`, `long long`, `unsigned long long` (all `constexpr`), and
`float`, `double`, `long double`. -/
def toStringValueTypes : List String :=
  ["int", "unsigned", "long", "unsigned long", "long long", "unsigned long long",
   "float", "double", "long double"]

#guard toStringValueTypes.length = 9
#guard (toWideString (7 : Int)).chars = "7".toList
#guard (toString (7 : Int)).chars = "7".toList
#guard (toString true).chars = "true".toList

/-! ### Examples (with a toy `strtol` that only reads an optional sign and digits) -/

/-- A toy `strtol`: reads an optional `-` then decimal digits. -/
def toyStrtol (xs : List Char) (_base : Base) : COutcome Int :=
  let sign := match xs with
    | '-' :: _ => -1
    | _ => 1
  let rest := match xs with
    | '-' :: r => r
    | _ => xs
  let digits := rest.takeWhile (fun c => c.isDigit)
  if digits.isEmpty then .noConversion
  else
    let n := digits.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
    .ok (sign * n) (digits.length + if sign < 0 then 1 else 0)

def stoiSpec : Conversion :=
  { name := "stoi", cfunc := "strtol", numType := .int, hasBase := true, rangeRule := .erangeAndRange }

#guard convert stoiSpec ⟨"42".toList⟩ (some 0) 10 (fun _ => true) toyStrtol = .ok (42, some 2)
#guard convert stoiSpec ⟨"-7abc".toList⟩ none 10 (fun _ => true) toyStrtol = .ok (-7, none)
#guard convert stoiSpec ⟨"abc".toList⟩ none 10 (fun _ => true) toyStrtol = .error (.invalid_argument)
#guard convert stoiSpec ⟨"99999999999".toList⟩ (some 0) 10 (fun v => v ≥ -2147483648 && v ≤ 2147483647) toyStrtol
  = .error (.out_of_range)
#guard (wideConversions.map Conversion.rangeRule) =
  [.range, .range, .range, .range, .range, .erange, .erange, .erange]

end CppStd.Strings.Part03
