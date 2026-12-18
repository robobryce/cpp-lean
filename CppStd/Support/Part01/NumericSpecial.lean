import CppStd.Support.Part01.NumericLimits

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

/-!
# [numeric.special] `numeric_limits` specializations

All members are provided; values that are not meaningful are `0` or
`false` ([numeric.special]/1). The `float` example ([numeric.special]/2) is
reconstructed from a model of a binary floating-point format and checked
against the draft's numbers; the `bool` specialization ([numeric.special]/3)
is transcribed and proved to be a valid specialization.
-/

namespace CppStd.Support.Part01

/-! ### A model of a radix-`r` floating-point format -/

/-- The parameters of a floating-point format that `numeric_limits` reports:
radix, significand digits, exponent range ([numeric.limits.members] `digits`,
`min_exponent`, `max_exponent`), and the special-value and rounding flags. -/
structure FPModel where
  /-- `radix`: the base of the exponent representation. -/
  radix : Nat
  radix_ge : 2 ≤ radix
  /-- `digits`: number of `radix` digits in the significand. -/
  digits : Nat
  digits_ge : 1 ≤ digits
  /-- `min_exponent`: `radix ^ (min_exponent - 1)` is the minimum positive
  normalized value. -/
  minExp : Int
  /-- `max_exponent`: `radix ^ (max_exponent - 1)` is a representable finite
  value; the maximum finite value is `radix ^ max_exponent - radix ^ (max_exponent - digits)`. -/
  maxExp : Int
  /-- Normalized numbers exist: `digits ≤ max_exponent` and `min_exponent ≤ 1`. -/
  maxExp_ge : (digits : Int) ≤ maxExp
  minExp_le : minExp ≤ 1
  /-- `has_denorm`: the type has subnormal numbers. -/
  hasSubnormals : Bool
  /-- `has_infinity`. -/
  hasInf : Bool
  /-- `has_quiet_NaN`. -/
  hasQNaN : Bool
  /-- `has_signaling_NaN`. -/
  hasSNaN : Bool
  /-- `is_iec559`. -/
  isIEC559 : Bool
  /-- `round_style`. -/
  roundStyle : FloatRoundStyle
  /-- `traps`. -/
  traps : Bool
  /-- `tinyness_before`. -/
  tinynessBefore : Bool
  /-- `round_error()`: a measure of the maximum rounding error. -/
  roundError : Rat

namespace FPModel

/-- The largest finite value `(radix^digits - 1) · radix^(max_exp - digits)`,
equal to `radix^max_exp - radix^(max_exp - digits)`. -/
def maxFiniteNat (m : FPModel) : Nat := (m.radix ^ m.digits - 1) * m.radix ^ (m.maxExp.toNat - m.digits)

/-- [numeric.limits.members] `digits10`: the number of base-10 digits that can
be represented without change. A decimal with `n` significant digits round-trips
(through the nearest value of the format and back to `n` digits) only if, in
every decade `10^k … 10^(k+1)`, the spacing `radix^(e-digits+1)` of the
largest format binade `radix^e < 10^(k+1)` overlapping the decade does not
exceed the decimal spacing `10^(k-n+1)`; for radix `r ≠ 10` the worst case is
`radix^(digits-1) ≥ 10^n` (the formula behind `FLT_DIG`), for a decimal
format every `digits`-digit decimal is representable. -/
def digits10 (m : FPModel) : Nat :=
  if m.radix == 10 then m.digits
  else (((List.range (m.digits * 4 + 1)).filter (fun n => 10 ^ n ≤ m.radix ^ (m.digits - 1))).length) - 1

/-- [numeric.limits.members] `max_digits10`: the number of base-10 digits
required to ensure that values which differ are always differentiated is the
least `n` with `radix^digits < 10^(n-1)`: a decimal with `n` significant
digits has relative spacing at most `10^(1-n)`, which distinguishes every
pair of values once it is below the relative spacing `radix^-digits` of
the format. -/
def maxDigits10 (m : FPModel) : Nat :=
  (((List.range (m.digits * 4 + 2)).filter (fun n => m.radix ^ m.digits < 10 ^ n)).headD 0) + 1

/-- `radix^e` as a rational, for an integer exponent `e`. -/
def rpow (b : Nat) (e : Int) : Rat :=
  if 0 ≤ e then (b ^ e.toNat : Rat) else 1 / (b ^ (-e).toNat : Rat)

/-- The minimum positive normalized value `radix ^ (min_exponent - 1)`. -/
def minNormal (m : FPModel) : Rat := rpow m.radix (m.minExp - 1)

/-- [numeric.limits.members] `min_exponent10`: the minimum negative integer
`-k` such that `10^-k` is in the range of normalized values, i.e. the largest
`k` with `radix^(1 - min_exponent) ≥ 10^k`. -/
def minExponent10Neg (m : FPModel) : Nat :=
  (((List.range ((1 - m.minExp).toNat * 4 + 1)).filter (fun k => 10 ^ k ≤ m.radix ^ (1 - m.minExp).toNat)).length) - 1

/-- [numeric.limits.members] `max_exponent10`: the maximum positive integer
`n` such that `10^n` is in the range of representable finite values, i.e.
`10^n ≤ maxFinite`. -/
def maxExponent10 (m : FPModel) : Nat :=
  (((List.range (m.maxExp.toNat * 4 + 1)).filter (fun n => 10 ^ n ≤ m.maxFiniteNat)).length) - 1

/-- `epsilon()`: the difference between 1 and the least value greater than 1
that is representable, `radix^(1-digits)`. -/
def epsilon (m : FPModel) : Rat := rpow m.radix (1 - m.digits)

/-- `denorm_min()`: the minimum positive subnormal value
`radix^(min_exponent - digits)` if the type has subnormals, otherwise the
minimum positive normalized value. -/
def denormMin (m : FPModel) : Rat :=
  if m.hasSubnormals then rpow m.radix (m.minExp - m.digits) else m.minNormal

end FPModel

/-- Special values of a floating-point type that are not numbers. -/
inductive FPSpecial where
  | inf | quietNaN | signalingNaN
  deriving Repr, DecidableEq

/-- Values of a floating-point type for the examples: a rational or a special
value. -/
abbrev FPValue := Rat ⊕ FPSpecial

instance : ZeroSpec FPValue where
  zero := .inl 0
  isZero := fun v => v = .inl 0
  zero_is := rfl

/-- The `numeric_limits` members derived from a format model ([numeric.limits.members]). -/
def limitsOfModel (m : FPModel) : NumericLimits FPValue where
  is_specialized := true
  min := .inl m.minNormal
  max := .inl (m.maxFiniteNat : Rat)
  lowest := .inl (-(m.maxFiniteNat : Rat))
  digits := m.digits
  digits10 := m.digits10
  max_digits10 := m.maxDigits10
  is_signed := true
  is_integer := false
  is_exact := false
  radix := m.radix
  epsilon := .inl m.epsilon
  round_error := .inl m.roundError
  min_exponent := m.minExp
  min_exponent10 := -m.minExponent10Neg
  max_exponent := m.maxExp
  max_exponent10 := m.maxExponent10
  has_infinity := m.hasInf
  has_quiet_NaN := m.hasQNaN
  has_signaling_NaN := m.hasSNaN
  infinity := .inr .inf
  quiet_NaN := .inr .quietNaN
  signaling_NaN := .inr .signalingNaN
  denorm_min := .inl m.denormMin
  is_iec559 := m.isIEC559
  is_bounded := true
  is_modulo := false
  traps := m.traps
  tinyness_before := m.tinynessBefore
  round_style := m.roundStyle

/-! ### The `float` example ([numeric.special]/2) -/

/-- IEEE 754 binary32, the format of `float` in the example: 24 significand
bits (`FLT_MANT_DIG`), minimum exponent `-125` (`FLT_MIN_EXP`), maximum
exponent `128` (`FLT_MAX_EXP`), subnormals, infinities, NaNs, IEC 60559,
round to nearest, `round_error() == 0.5F`, traps and tinyness before
rounding. -/
def binary32 : FPModel where
  radix := 2
  radix_ge := by decide
  digits := 24
  digits_ge := by decide
  minExp := -125
  maxExp := 128
  maxExp_ge := by decide
  minExp_le := by decide
  hasSubnormals := true
  hasInf := true
  hasQNaN := true
  hasSNaN := true
  isIEC559 := true
  roundStyle := .round_to_nearest
  traps := true
  tinynessBefore := true
  roundError := 1/2

/-- `numeric_limits<float>` of the example, derived from the binary32 model. -/
def floatLimits : NumericLimits FPValue := limitsOfModel binary32

/-- [numeric.special]/2: `is_specialized`, `is_signed`, `is_integer`,
`is_exact`, `radix`, the `has_*` flags, `is_iec559`, `is_bounded`,
`is_modulo`, `traps`, `tinyness_before`, `round_style` of the example. -/
example : floatLimits.is_specialized = true := by decide
example : floatLimits.is_signed = true := by decide
example : floatLimits.is_integer = false := by decide
example : floatLimits.is_exact = false := by decide
example : floatLimits.radix = 2 := by decide
example : floatLimits.has_infinity = true := by decide
example : floatLimits.has_quiet_NaN = true := by decide
example : floatLimits.has_signaling_NaN = true := by decide
example : floatLimits.is_iec559 = true := by decide
example : floatLimits.is_bounded = true := by decide
example : floatLimits.is_modulo = false := by decide
example : floatLimits.traps = true := by decide
example : floatLimits.tinyness_before = true := by decide
example : floatLimits.round_style = .round_to_nearest := by decide

/-- [numeric.special]/2: `digits == 24`, `digits10 == 6`, `max_digits10 == 9`. -/
example : floatLimits.digits = 24 := by decide
example : floatLimits.digits10 = 6 := by decide
example : floatLimits.max_digits10 = 9 := by decide

/-- [numeric.special]/2: `min_exponent == -125`, `min_exponent10 == -37`,
`max_exponent == 128`, `max_exponent10 == 38`. -/
example : floatLimits.min_exponent = -125 := by decide
example : floatLimits.min_exponent10 = -37 := by decide
example : floatLimits.max_exponent = 128 := by decide
example : floatLimits.max_exponent10 = 38 := by decide

/-- [numeric.special]/2: `min()` is the minimum positive normalized value
`2^-126`; the example writes it as `1.17549435E-38F`, the decimal with nine
significant digits nearest to `2^-126`: `1.175494345E-38 ≤ 2^-126 <
1.175494355E-38`, i.e. `1175494345 · 10^-47 ≤ 2^-126 < 1175494355 · 10^-47`. -/
example : floatLimits.min = .inl (FPModel.rpow 2 (-126)) := by rfl
example : 1175494345 * 2 ^ 126 ≤ 10 ^ 47 ∧ 10 ^ 47 < 1175494355 * 2 ^ 126 := by decide

/-- [numeric.special]/2: `max()` is `3.40282347E+38F`, the decimal nearest to
`(2^24 - 1) · 2^104 = 2^128 - 2^104`. -/
example : floatLimits.max = .inl ((((2 ^ 24 - 1) * 2 ^ 104 : Nat) : Rat)) := by rfl
example : 3402823465 * 10 ^ 29 ≤ (2 ^ 24 - 1) * 2 ^ 104 ∧ (2 ^ 24 - 1) * 2 ^ 104 < 3402823475 * 10 ^ 29 := by
  decide

/-- [numeric.special]/2: `lowest() == -3.40282347E+38F`, the negation of `max()`. -/
example : floatLimits.lowest = .inl (-((((2 ^ 24 - 1) * 2 ^ 104 : Nat) : Rat))) := by rfl

/-- [numeric.special]/2: `epsilon()` is `2^-23 = FLT_EPSILON`, written
`1.19209290E-07F` in the example. -/
example : floatLimits.epsilon = .inl (FPModel.rpow 2 (-23)) := by rfl
example : 1192092895 * 2 ^ 23 ≤ 10 ^ 16 ∧ 10 ^ 16 < 1192092905 * 2 ^ 23 := by decide

/-- [numeric.special]/2: `round_error() == 0.5F`. -/
example : floatLimits.round_error = .inl (1/2) := by rfl

/-- [numeric.special]/2: the special values are not numbers. -/
example : floatLimits.infinity = .inr .inf := by decide
example : floatLimits.quiet_NaN = .inr .quietNaN := by decide
example : floatLimits.signaling_NaN = .inr .signalingNaN := by decide

/-- Every member of the `float` specialization is meaningful for a
floating-point type (`isFP = True`). -/
theorem floatLimits_meaningful (m : Member) : floatLimits.meaningful True m := by
  cases m with
  | val m => cases m <;> simp [NumericLimits.meaningful] <;> decide
  | int m => cases m <;> simp [NumericLimits.meaningful] <;> decide
  | bool m => cases m <;> simp [NumericLimits.meaningful] <;> decide
  | round_style => trivial

/-- [numeric.special]/1–2: the `float` specialization is a valid
specialization of a floating-point type: every member is meaningful, so the
"not meaningful ⇒ 0 or false" rule is vacuous, and the IEC 60559 flags are
set as [numeric.limits.members] requires. -/
theorem floatLimits_valid :
    ValidSpecialization FPValue (inferInstance : ZeroSpec FPValue) ⟨fun _ => True⟩ floatLimits True :=
  ⟨fun m => by
      cases m with
      | val m => cases m <;> simp [NumericLimits.get]
      | int m => cases m <;> simp [NumericLimits.get]
      | bool m => cases m <;> simp [NumericLimits.get]
      | round_style => simp [NumericLimits.get],
    rfl,
    fun m h => absurd (floatLimits_meaningful m) h,
    fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => floatLimits_meaningful _, fun _ => floatLimits_meaningful _, fun _ => floatLimits_meaningful _⟩

/-! ### The `bool` specialization ([numeric.special]/3) -/

/-- [numeric.special]/3: the specialization for `bool`. -/
def boolLimits : NumericLimits Bool where
  is_specialized := true
  min := false
  max := true
  lowest := false
  digits := 1
  digits10 := 0
  max_digits10 := 0
  is_signed := false
  is_integer := true
  is_exact := true
  radix := 2
  epsilon := false
  round_error := false
  min_exponent := 0
  min_exponent10 := 0
  max_exponent := 0
  max_exponent10 := 0
  has_infinity := false
  has_quiet_NaN := false
  has_signaling_NaN := false
  infinity := false
  quiet_NaN := false
  signaling_NaN := false
  denorm_min := false
  is_iec559 := false
  is_bounded := true
  is_modulo := false
  traps := false
  tinyness_before := false
  round_style := .round_toward_zero

/-- [numeric.special]/3: the `bool` specialization is a valid specialization
for a non-floating-point, integer type: every member that is not meaningful
for `bool` is `0` or `false`, in particular `round_style` is
`round_toward_zero` as [numeric.limits.members] requires for integer types. -/
theorem boolLimits_valid :
    ValidSpecialization Bool (inferInstance : ZeroSpec Bool) ⟨fun _ => True⟩ boolLimits False := by
  refine ⟨fun m => ?_, rfl, ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun _ => rfl, fun _ => rfl,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases m with
    | val m => cases m <;> simp [NumericLimits.get]
    | int m => cases m <;> simp [NumericLimits.get]
    | bool m => cases m <;> simp [NumericLimits.get]
    | round_style => simp [NumericLimits.get]
  · intro m h
    cases m with
    | val m =>
        cases m <;> simp_all [NumericLimits.meaningful, NumericLimits.get, MemberVal.isZeroOrFalse,
          ZeroSpec.isZero, boolLimits]
    | int m =>
        cases m <;> simp_all [NumericLimits.meaningful, NumericLimits.get, MemberVal.isZeroOrFalse,
          boolLimits]
    | bool m =>
        cases m <;> simp_all [NumericLimits.meaningful, NumericLimits.get, MemberVal.isZeroOrFalse,
          boolLimits]
    | round_style => simp_all [NumericLimits.meaningful]; rfl
  all_goals exact absurd h (by decide)

/-- [numeric.special]/3: `digits == 1`, `is_integer`, `is_exact`, `radix == 2`,
`is_bounded`, `is_modulo == false`, `traps == false`, `tinyness_before ==
false`, `round_style == round_toward_zero`. -/
example : boolLimits.digits = 1 := by decide
example : boolLimits.is_integer = true := by decide
example : boolLimits.is_exact = true := by decide
example : boolLimits.radix = 2 := by decide
example : boolLimits.is_bounded = true := by decide
example : boolLimits.is_modulo = false := by decide
example : boolLimits.traps = false := by decide
example : boolLimits.tinyness_before = false := by decide
example : boolLimits.round_style = .round_toward_zero := by decide

end CppStd.Support.Part01
