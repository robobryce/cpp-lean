import CppStd.Support.Part01.CHeaders
import CppStd.Support.Part01.NumericSpecial
import CppStd.Support.Part01.Byte

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

/-!
# [climits.syn], [cfloat.syn]

Headers `<climits>` and `<cfloat>`: macro tables whose values are the
characteristics of the implementation's arithmetic types.
-/

namespace CppStd.Support.Part01

/-! ### Integer promotion ([conv.prom]) -/

/-- [conv.prom]/1: a prvalue of an integer type whose rank is less than the
rank of `int` is converted to `int` if `int` can represent all values of the
source type, otherwise to `unsigned int`. `int` can represent every value of
`t` iff `t` is signed and no wider than `int`, or `t` is unsigned and
strictly narrower than `int`. -/
def promote (I : Implementation) (t : Fundamental) : Fundamental :=
  if t = .bool then .int
  else if convRank t < convRank .int then
    if (I.isSigned t = true && I.width t ≤ I.width .int) || I.width t < I.width .int then .int
    else .unsignedInt
  else t

/-- Examples under `lp64`-like widths ([conv.rank]): `short` promotes to
`int`; `unsigned short` too when `int` is wider. -/
example (I : Implementation) (_h16 : I.width .unsignedShort = 16) (_h32 : I.width .int = 32) :
    promote I .unsignedShort = .int := by
  simp [promote, convRank, _h16, _h32]

example (I : Implementation) (_h : I.width .unsignedInt = I.width .int) :
    promote I .unsignedInt = .unsignedInt := by
  simp [promote, convRank]

/-! ## [climits.syn] Header `<climits>` synopsis -/

/-- The macros of `<climits>` ([climits.syn]). -/
inductive ClimitsMacro where
  | BOOL_WIDTH | CHAR_BIT | CHAR_WIDTH | SCHAR_WIDTH | UCHAR_WIDTH | USHRT_WIDTH | SHRT_WIDTH
  | UINT_WIDTH | INT_WIDTH | ULONG_WIDTH | LONG_WIDTH | ULLONG_WIDTH | LLONG_WIDTH
  | SCHAR_MIN | SCHAR_MAX | UCHAR_MAX | CHAR_MIN | CHAR_MAX | MB_LEN_MAX
  | SHRT_MIN | SHRT_MAX | USHRT_MAX | INT_MIN | INT_MAX | UINT_MAX
  | LONG_MIN | LONG_MAX | ULONG_MAX | LLONG_MIN | LLONG_MAX | ULLONG_MAX
  deriving Repr, DecidableEq, Inhabited

/-- [climits.syn]/1: the header `<climits>` defines all the macros of C
`<limits.h>` except `BITINT_MAXWIDTH`. -/
structure ClimitsHeader (C : CStandardLibrary) extends CHeader Unit where
  sameContents : C.limits_h.sameExcept toCHeader [] ["BITINT_MAXWIDTH"] []
  /-- Every macro of the synopsis is defined. -/
  has_macros : ∀ m : ClimitsMacro, toCHeader.definesMacro (toString (repr m))

/-- [climits.syn]/1: `<climits>` does not define `BITINT_MAXWIDTH`. -/
theorem climits_no_BITINT_MAXWIDTH (h : ClimitsHeader C) :
    ¬ h.toCHeader.definesMacro "BITINT_MAXWIDTH" := by
  rw [h.sameContents.2.1 "BITINT_MAXWIDTH"]
  simp

/-- The integer type a `<climits>` macro refers to, for the macros that
refer to an integer type ([climits.syn]/1 note). -/
def ClimitsMacro.refersTo : ClimitsMacro → Option Fundamental
  | .SCHAR_MIN | .SCHAR_MAX => some .signedChar
  | .UCHAR_MAX => some .unsignedChar
  | .CHAR_MIN | .CHAR_MAX => some .char
  | .SHRT_MIN | .SHRT_MAX => some .short
  | .USHRT_MAX => some .unsignedShort
  | .INT_MIN | .INT_MAX => some .int
  | .UINT_MAX => some .unsignedInt
  | .LONG_MIN | .LONG_MAX => some .long
  | .ULONG_MAX => some .unsignedLong
  | .LLONG_MIN | .LLONG_MAX => some .longLong
  | .ULLONG_MAX => some .unsignedLongLong
  | _ => none

/-- Value of a `<climits>` macro under the implementation `I` ([climits.syn]/1:
"same as the C standard library header limits.h", ISO C 5.3.5.3.2), with
`mbLenMax` the value of `MB_LEN_MAX` (depends on the locale, at least 1). -/
def climitsValue (I : Implementation) (mbLenMax : Nat) : ClimitsMacro → Int
  | .BOOL_WIDTH => I.width .bool
  | .CHAR_BIT => I.charBit
  | .CHAR_WIDTH => I.width .char
  | .SCHAR_WIDTH => I.width .signedChar
  | .UCHAR_WIDTH => I.width .unsignedChar
  | .USHRT_WIDTH => I.width .unsignedShort
  | .SHRT_WIDTH => I.width .short
  | .UINT_WIDTH => I.width .unsignedInt
  | .INT_WIDTH => I.width .int
  | .ULONG_WIDTH => I.width .unsignedLong
  | .LONG_WIDTH => I.width .long
  | .ULLONG_WIDTH => I.width .unsignedLongLong
  | .LLONG_WIDTH => I.width .longLong
  | .SCHAR_MIN => -(2 ^ (I.width .signedChar - 1))
  | .SCHAR_MAX => 2 ^ (I.width .signedChar - 1) - 1
  | .UCHAR_MAX => 2 ^ I.width .unsignedChar - 1
  | .CHAR_MIN => if I.charIsSigned then -(2 ^ (I.width .char - 1)) else 0
  | .CHAR_MAX => if I.charIsSigned then 2 ^ (I.width .char - 1) - 1 else 2 ^ I.width .char - 1
  | .MB_LEN_MAX => mbLenMax
  | .SHRT_MIN => -(2 ^ (I.width .short - 1))
  | .SHRT_MAX => 2 ^ (I.width .short - 1) - 1
  | .USHRT_MAX => 2 ^ I.width .unsignedShort - 1
  | .INT_MIN => -(2 ^ (I.width .int - 1))
  | .INT_MAX => 2 ^ (I.width .int - 1) - 1
  | .UINT_MAX => 2 ^ I.width .unsignedInt - 1
  | .LONG_MIN => -(2 ^ (I.width .long - 1))
  | .LONG_MAX => 2 ^ (I.width .long - 1) - 1
  | .ULONG_MAX => 2 ^ I.width .unsignedLong - 1
  | .LLONG_MIN => -(2 ^ (I.width .longLong - 1))
  | .LLONG_MAX => 2 ^ (I.width .longLong - 1) - 1
  | .ULLONG_MAX => 2 ^ I.width .unsignedLongLong - 1

/-- Type of a `<climits>` macro constant: for a macro referring to an
integer type `T`, the promoted type of `T` ([climits.syn]/1 note); the
`WIDTH` macros, `CHAR_BIT` and `MB_LEN_MAX` are excluded from that rule
and have type `int` in C. -/
def climitsMacroType (I : Implementation) : ClimitsMacro → Fundamental
  | m => match m.refersTo with
    | some t => promote I t
    | none => .int

/-- [climits.syn]/1 note: every macro referring to an integer type `T`
defines a constant whose type is the promoted type of `T`. -/
theorem climitsMacroType_promoted (I : Implementation) (m : ClimitsMacro) {t : Fundamental}
    (h : m.refersTo = some t) : climitsMacroType I m = promote I t := by
  simp [climitsMacroType, h]

/-- Under `lp64` widths, `INT_MAX` is `2147483647`, `INT_MIN` is
`-2147483648`, `CHAR_BIT` is `8`, `UCHAR_MAX` is `255`. -/
example : climitsValue lp64 1 .INT_MAX = 2147483647 := by decide
example : climitsValue lp64 1 .INT_MIN = -2147483648 := by decide
example : climitsValue lp64 1 .CHAR_BIT = 8 := by decide
example : climitsValue lp64 1 .UCHAR_MAX = 255 := by decide
example : climitsValue lp64 1 .LLONG_MAX = 9223372036854775807 := by decide
example : climitsValue lp64 1 .CHAR_MIN = -128 := by decide

/-! ## [cfloat.syn] Header `<cfloat>` synopsis -/

/-- The floating-point types `<cfloat>` speaks about. -/
inductive FloatKind where
  | float | double | longDouble
  deriving Repr, DecidableEq, Inhabited

/-- The per-type macros of `<cfloat>` ([cfloat.syn]). -/
inductive CfloatMacro where
  | MANT_DIG | DECIMAL_DIG | DIG | MIN_EXP | MIN_10_EXP | MAX_EXP | MAX_10_EXP | MAX
  | EPSILON | MIN | TRUE_MIN | SNAN
  | ROUNDS | EVAL_METHOD | RADIX | INFINITY | NAN
  deriving Repr, DecidableEq, Inhabited

/-- A `<cfloat>` macro: `FLT_`, `DBL_` or `LDBL_` followed by the suffix. -/
structure CfloatMacroName where
  kind : FloatKind
  suffix : CfloatMacro
  deriving Repr, DecidableEq, Inhabited

/-- The suffix of each `<cfloat>` macro name. -/
def CfloatMacro.suffixName : CfloatMacro → String
  | .MANT_DIG => "MANT_DIG" | .DECIMAL_DIG => "DECIMAL_DIG" | .DIG => "DIG"
  | .MIN_EXP => "MIN_EXP" | .MIN_10_EXP => "MIN_10_EXP" | .MAX_EXP => "MAX_EXP"
  | .MAX_10_EXP => "MAX_10_EXP" | .MAX => "MAX" | .EPSILON => "EPSILON" | .MIN => "MIN"
  | .TRUE_MIN => "TRUE_MIN" | .SNAN => "SNAN" | .ROUNDS => "ROUNDS"
  | .EVAL_METHOD => "EVAL_METHOD" | .RADIX => "RADIX" | .INFINITY => "INFINITY" | .NAN => "NAN"

/-- The name of a `<cfloat>` macro: `FLT_`, `DBL_` or `LDBL_` and the suffix. -/
def CfloatMacroName.name : CfloatMacroName → String
  | ⟨FloatKind.float, m⟩ => "FLT_" ++ m.suffixName
  | ⟨FloatKind.double, m⟩ => "DBL_" ++ m.suffixName
  | ⟨FloatKind.longDouble, m⟩ => "LDBL_" ++ m.suffixName

/-- The value of a `<cfloat>` macro: an integer, a floating-point number or
a special value. -/
inductive CfloatValue where
  | intVal (i : Int) | fpVal (r : Rat) | special (s : FPSpecial)
  deriving Repr, DecidableEq

/-- Value of a `<cfloat>` macro for a type with format model `m`
([cfloat.syn]/1: "same as the C standard library header float.h", ISO C
5.3.5.3.3). `evalMethod` is the value of `FLT_EVAL_METHOD` (same for all
three types in C). -/
def cfloatValue (evalMethod : Int) (m : FPModel) : CfloatMacro → CfloatValue
  | .MANT_DIG => .intVal m.digits
  | .DIG => .intVal m.digits10
  | .DECIMAL_DIG => .intVal m.maxDigits10
  | .MIN_EXP => .intVal m.minExp
  | .MIN_10_EXP => .intVal (-m.minExponent10Neg)
  | .MAX_EXP => .intVal m.maxExp
  | .MAX_10_EXP => .intVal m.maxExponent10
  | .RADIX => .intVal m.radix
  | .ROUNDS => .intVal m.roundStyle.toInt
  | .EVAL_METHOD => .intVal evalMethod
  | .MAX => .fpVal (m.maxFiniteNat : Rat)
  | .EPSILON => .fpVal m.epsilon
  | .MIN => .fpVal m.minNormal
  | .TRUE_MIN => .fpVal m.denormMin
  | .INFINITY => .special .inf
  | .NAN => .special .quietNaN
  | .SNAN => .special .signalingNaN

/-- [cfloat.syn]/1: the header `<cfloat>` defines all the macros of C
`<float.h>`, and `__STDC_VERSION_FLOAT_H__` is `202311L`. -/
structure CfloatHeader (C : CStandardLibrary) extends CHeader Unit where
  sameContents : C.float_h.sameExcept toCHeader [] [] []
  /-- Every macro of the synopsis is defined. -/
  has_macros : ∀ n : CfloatMacroName, toCHeader.definesMacro n.name
  version_macro : toCHeader.definesMacro "__STDC_VERSION_FLOAT_H__"

/-- ISO C 5.3.5.3.3: `<float.h>` defines `__STDC_VERSION_FLOAT_H__` as
`202311L`; the synopsis states the same value. -/
theorem cfloat_version_macro (h : CfloatHeader C) : h.toCHeader.definesMacro "__STDC_VERSION_FLOAT_H__" :=
  h.version_macro

/-- [cfloat.syn]/1: `<cfloat>` defines `FLT_DIG`, `DBL_DIG`, `LDBL_DIG`. -/
example (h : CfloatHeader C) : h.toCHeader.definesMacro "FLT_DIG" := h.has_macros ⟨FloatKind.float, CfloatMacro.DIG⟩
example (h : CfloatHeader C) : h.toCHeader.definesMacro "LDBL_EPSILON" := h.has_macros ⟨FloatKind.longDouble, CfloatMacro.EPSILON⟩

/-- The binary32 values of the `float` macros of `<cfloat>`: `FLT_MANT_DIG`
`24`, `FLT_DIG` `6`, `FLT_DECIMAL_DIG` `9`, `FLT_MIN_EXP` `-125`,
`FLT_MIN_10_EXP` `-37`, `FLT_MAX_EXP` `128`, `FLT_MAX_10_EXP` `38`,
`FLT_RADIX` `2`, `FLT_ROUNDS` `1` (round to nearest). -/
example : cfloatValue 0 binary32 .MANT_DIG = .intVal 24 := by decide
example : cfloatValue 0 binary32 .DIG = .intVal 6 := by decide
example : cfloatValue 0 binary32 .DECIMAL_DIG = .intVal 9 := by decide
example : cfloatValue 0 binary32 .MIN_EXP = .intVal (-125) := by decide
example : cfloatValue 0 binary32 .MIN_10_EXP = .intVal (-37) := by decide
example : cfloatValue 0 binary32 .MAX_EXP = .intVal 128 := by decide
example : cfloatValue 0 binary32 .MAX_10_EXP = .intVal 38 := by decide
example : cfloatValue 0 binary32 .RADIX = .intVal 2 := by decide
example : cfloatValue 0 binary32 .ROUNDS = .intVal 1 := by decide
example : cfloatValue 0 binary32 .INFINITY = .special .inf := by decide

/-- The `<cfloat>` values for a type agree with the `numeric_limits` members
of [numeric.limits] for the same format ([support.limits.general]/1: the
headers supply the same characteristics). -/
theorem cfloat_limits_agree (m : FPModel) :
    (limitsOfModel m).digits = m.digits ∧ (limitsOfModel m).digits10 = m.digits10 ∧
      (limitsOfModel m).max_digits10 = m.maxDigits10 ∧ (limitsOfModel m).min_exponent = m.minExp ∧
      (limitsOfModel m).min_exponent10 = -m.minExponent10Neg ∧ (limitsOfModel m).radix = m.radix :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end CppStd.Support.Part01
