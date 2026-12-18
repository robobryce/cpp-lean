/-
Copyright (c) 2026 Project maintainers.
SPDX-License-Identifier: BSD-2-Clause ∧ Boost-1.0

Formalization of the C++ working draft [charconv.to.chars] (floating-point
overloads, paragraphs 9–14) and [charconv.from.chars] (floating-point overload,
paragraphs 6–7).  Helper module for `CppStd.Text.Part01`.
-/
import CppStd.Text.Part01.Charconv

/-! ## [charconv.to.chars]/9, [charconv.from.chars]/6: floating-point formats

The overloads are generic in the floating-point type `T`.  Everything the
draft says about `T` goes through `numeric_limits<T>`: the radix, the number
of radix digits and the exponent range.  These are bundled as a format.
-/

namespace CppStd.Text.Part01

/-- `numeric_limits<T>` for a floating-point type `T`
([charconv.to.chars]/10: `numeric_limits<T>::radix`, `numeric_limits<T>::digits`). -/
structure FloatFormat where
  /-- `numeric_limits<T>::radix` (at least 2). -/
  radix : Nat
  /-- `numeric_limits<T>::digits` (at least 1). -/
  digits : Nat
  /-- `numeric_limits<T>::min_exponent`. -/
  minExp : Int
  /-- `numeric_limits<T>::max_exponent`. -/
  maxExp : Int
  /-- The radix is at least 2. -/
  radix_ge : 2 ≤ radix
  /-- At least one radix digit. -/
  digits_ge : 1 ≤ digits
  deriving Repr

/-- `float` ([basic.fundamental]/12, IEC 60559 binary16 is not used; this is
the single format). -/
def floatFormat : FloatFormat := ⟨2, 24, -125, 128, by decide, by decide⟩
/-- `double` (IEC 60559 double format). -/
def doubleFormat : FloatFormat := ⟨2, 53, -1021, 1024, by decide, by decide⟩

/-- A finite floating-point value of format `F` ([basic.fundamental]/12):
$\pm m \cdot \texttt{radix}^{e}$ with a significand `m` below
`radix^digits`.  The value is normal when `m ≥ radix^(digits-1)`. -/
structure FloatValue (F : FloatFormat) where
  /-- Sign bit: `true` if negative. -/
  neg : Bool
  /-- Significand, below `radix ^ digits`. -/
  mantissa : Nat
  /-- Exponent (of the unnormalized significand). -/
  exponent : Int
  deriving Repr, DecidableEq

/-- The magnitude of a value as a positive rational `num / den` (`den = 1`
when the exponent is non-negative). -/
def FloatValue.magnitude (F : FloatFormat) (v : FloatValue F) : Nat × Nat :=
  if 0 ≤ v.exponent then (v.mantissa * F.radix ^ v.exponent.toNat, 1)
  else (v.mantissa, F.radix ^ (-v.exponent).toNat)

/-- The value has at most `digits` significant radix digits. -/
def FloatValue.isValid (F : FloatFormat) (v : FloatValue F) : Bool :=
  v.mantissa < F.radix ^ F.digits

/-- The value is normal ([numeric.limits]/`is_normal`): nonzero significand of
full width and exponent at least `minExp`. -/
def FloatValue.isNormal (F : FloatFormat) (v : FloatValue F) : Bool :=
  F.radix ^ (F.digits - 1) ≤ v.mantissa && F.minExp ≤ v.exponent

/-- `⌊log_radix n⌋` for `n ≥ 1` (0 for `n < radix`). -/
def floorLogRadix (radix : Nat) (hradix : 2 ≤ radix) : Nat → Nat
  | n => if n < radix then 0 else 1 + floorLogRadix radix hradix (n / radix)
termination_by n => n
decreasing_by exact Nat.div_lt_self (by omega) hradix

/-- The exponent of a value written as `d.dd… · radix^E` (`E = e + digits - 1`
for a significand of `digits` radix digits). -/
def FloatValue.normalizedExp (F : FloatFormat) (v : FloatValue F) : Int :=
  v.exponent + floorLogRadix F.radix F.radix_ge v.mantissa

/-- The value is finite and either zero, or its normalized exponent is at most
`maxExp` (no overflow) and its unnormalized exponent is at least
`minExp - digits + 1` (normal or subnormal). -/
def FloatValue.inRange (F : FloatFormat) (v : FloatValue F) : Bool :=
  v.mantissa = 0 ||
    (v.normalizedExp F ≤ F.maxExp && F.minExp - F.digits + 1 ≤ v.exponent)

/-- A value of the format is representable: at most `digits` radix digits and
no exponent overflow. -/
def FloatValue.representable (F : FloatFormat) (v : FloatValue F) : Bool := v.isValid && v.inRange

/-! ## Exact rationals with positive denominator, as `num / den`. -/

/-- A rational number as a pair `num / den` with `den > 0` (not necessarily
reduced). -/
abbrev Frac := Nat × Nat

/-- Compare `a / b` with `c / d` (denominators positive). -/
def fracCmp (a b c d : Nat) : Ordering := compare (a * d) (c * b)

/-- `|x - y|` for rationals `x = n / d`, `y = m / r`, as a rational `k / (d * r)`. -/
def fracDist (x y : Frac) : Frac :=
  ((Int.natAbs ((x.1 * y.2 : Int) - (y.1 * x.2 : Int))), x.2 * y.2)

def fracIs (f : Frac) (a b : Nat) : Bool := fracCmp f.1 f.2 a b == Ordering.eq

/-- Checks that the value of a result equals the rational `a / b`. -/
def valueIs (F : FloatFormat) (r : Option (FloatValue F)) (a b : Nat) : Bool :=
  match r with
  | some v => fracIs (FloatValue.magnitude F v) a b
  | none => false


def fracScale (radix : Nat) (f : Frac) (e : Int) : Frac :=
  if 0 ≤ e then (f.1 * radix ^ e.toNat, f.2) else (f.1, f.2 * radix ^ (-e).toNat)
/-- `x / y` scaled by `radix^e`. -/
theorem fracScale_zero (radix : Nat) (f : Frac) : fracScale radix f 0 = f := by
  simp [fracScale]

/-! ## Digits -/

/-- Number of leading characters of `cs` that are digits in base `base`. -/
def digitRun (base : Nat) : List Char → Nat
  | [] => 0
  | c :: cs =>
    match digitOf c with
    | some d => if d < base then 1 + digitRun base cs else 0
    | none => 0

/-- Digits of `cs` (most significant first) as a number in base `base`;
only the leading digit run matters, later characters contribute nothing. -/
def digitsValue (base : Nat) : List Char → Nat
  | [] => 0
  | c :: cs =>
    match digitOf c with
    | some d => if d < base then d * base ^ digitRun base cs + digitsValue base cs else 0
    | none => 0

theorem digitRun_le_length (base : Nat) (cs : List Char) : digitRun base cs ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [digitRun]
    split
    · rename_i d _
      split
      · rw [List.length_cons]; omega
      · exact Nat.zero_le _
    · exact Nat.zero_le _

/-- A trailing non-digit does not extend the digit run. -/
theorem digitRun_append_nonDigit (base : Nat) {c : Char} {cs : List Char}
    (h : ∀ d, digitOf c = some d → base ≤ d) : digitRun base (cs ++ [c]) = digitRun base cs := by
  induction cs with
  | nil => cases hc : digitOf c with
    | none => simp [digitRun, hc]
    | some d => simp only [List.nil_append, digitRun, hc]; rw [ite_eq_right (Nat.not_lt.2 (h d hc))]
  | cons a as ih =>
    simp only [digitRun, List.cons_append]
    split
    · split
      · rw [ih]
      · rfl
    · simp

/-- The digits before the first non-digit determine the value: appending
non-digits or cutting exactly at the digit run gives the same value. -/
theorem digitsValue_append_nonDigit (base : Nat) {c : Char} {cs : List Char}
    (h : ∀ d, digitOf c = some d → base ≤ d) : digitsValue base (cs ++ [c]) = digitsValue base cs := by
  induction cs with
  | nil => cases hc : digitOf c with
    | none => simp [digitsValue, hc]
    | some d => simp only [List.nil_append, digitsValue, hc]; rw [ite_eq_right (Nat.not_lt.2 (h d hc))]
  | cons a as ih =>
    simp only [digitsValue, List.cons_append]
    split
    · split
      · rw [ih, digitRun_append_nonDigit base h]
      · rfl
    · simp

/-! ## [charconv.from.chars]/7: the pattern of `strtod` in the "C" locale. -/

/-- The pieces of a matched `strtod` subject sequence. -/
structure FloatPattern where
  /-- `true` if a leading `'-'` was matched (`'+'` is never a sign here). -/
  neg : Bool
  /-- Hexadecimal form: digits in base 16, exponent a power of 2. -/
  hex : Bool
  /-- An explicit `0x` / `0X` prefix was consumed (hex form only). -/
  hexPrefix : Bool
  /-- Number of integer digits matched. -/
  intLen : Nat
  /-- Value of the integer digits. -/
  intVal : Nat
  /-- A decimal (or hexadecimal) point was matched. -/
  hasPoint : Bool
  /-- Number of fraction digits matched. -/
  fracLen : Nat
  /-- Value of the fraction digits. -/
  fracVal : Nat
  /-- Optional exponent: optional sign (`some true` for `'+'`, `some false`
  for `'-'`, `none` for no sign) and the number of exponent digits. -/
  exp : Option (Option Bool × Nat)
  /-- Value of the exponent digits. -/
  expVal : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The exponent of a pattern (0 if absent). -/
def FloatPattern.exponent (p : FloatPattern) : Int :=
  match p.exp with
  | some (some false, _) => -(p.expVal : Int)
  | some (_, _) => (p.expVal : Int)
  | none => 0

/-- The number of characters matched by a pattern. -/
def FloatPattern.length (p : FloatPattern) : Nat :=
  (if p.neg then 1 else 0) + (if p.hexPrefix then 2 else 0) + p.intLen +
    (if p.hasPoint then 1 else 0) + p.fracLen +
    (match p.exp with
      | some (some _, n) => 2 + n
      | some (none, n) => 1 + n
      | none => 0)

/-- The magnitude of the matched string as a rational: the digit sequence
`intVal.fracVal` (base 16 or 10) times the base raised to `exponent`, where the
exponent base is 2 for hex and 10 otherwise (`16^-fracLen = 2^-4·fracLen`). -/
def FloatPattern.magnitude (p : FloatPattern) : Frac :=
  let base := if p.hex then 16 else 10
  let ebase := if p.hex then 2 else 10
  let d := p.intVal * base ^ p.fracLen + p.fracVal
  fracScale ebase (d, 1) (p.exponent - (if p.hex then 4 * p.fracLen else p.fracLen))

/-- Exponent part: `'e'` or `'E'` (decimal form) or `'p'` or `'P'` (hex form),
an optional sign and at least one digit.  Returns the number of characters
consumed, the optional sign and the exponent digits' value; `none` when the
string does not start with a well-formed exponent. -/
def scanExponentDigits (sign : Option Bool) (pre : Nat) (cs : List Char) :
    Option (Nat × Option Bool × Nat) :=
  let n := digitRun 10 cs
  if n = 0 then none else some (pre + n, sign, digitsValue 10 (cs.take n))

/-- After the exponent marker: an optional sign and at least one digit. -/
def scanExponentSign : List Char → Option (Nat × Option Bool × Nat)
  | '+' :: cs => scanExponentDigits (some true) 2 cs
  | '-' :: cs => scanExponentDigits (some false) 2 cs
  | cs => scanExponentDigits none 1 cs

/-- Exponent part: `'e'` or `'E'` (decimal form) or `'p'` or `'P'` (hex form),
an optional sign and at least one digit.  Returns the number of characters
consumed, the optional sign and the exponent digits' value; `none` when the
string does not start with a well-formed exponent. -/
def scanExponent (hex : Bool) : List Char → Option (Nat × Option Bool × Nat)
  | 'e' :: cs => if hex then none else scanExponentSign cs
  | 'E' :: cs => if hex then none else scanExponentSign cs
  | 'p' :: cs => if hex then scanExponentSign cs else none
  | 'P' :: cs => if hex then scanExponentSign cs else none
  | _ => none

/-- After the optional sign: the `strtod` subject sequence proper. -/
def scanFloatUnsigned (fmt : CharsFormat) (cs : List Char) : Option (Nat × FloatPattern) :=
  let hex := fmt.hexBit && !fmt.sci && !fmt.fix
  let pre := if hex && hasPrefix true false cs then 2 else 0
  let cs2 := if pre = 2 then cs.drop 2 else cs
  let base := if hex then 16 else 10
  let ni := digitRun base cs2
  let hasPoint := (cs2.drop ni).head? == some '.'
  let cs3 := if hasPoint then cs2.drop (ni + 1) else cs2.drop ni
  let nf := if hasPoint then digitRun base cs3 else 0
  if ni + nf = 0 then none
  else
    let rest := cs3.drop nf
    let p0 : FloatPattern :=
      ⟨false, hex, pre = 2, ni, digitsValue base (cs2.take ni), hasPoint, nf,
        digitsValue base (cs3.take nf), none, 0⟩
    if fmt.fix && !fmt.sci then
      -- [charconv.from.chars]/7: the optional exponent part shall not appear
      some (FloatPattern.length p0, p0)
    else
      match scanExponent hex rest with
      | some (len, sign, n) =>
        some (FloatPattern.length p0 + len,
          { p0 with exp := some (sign, len - 1 - (if sign.isSome then 1 else 0)), expVal := n })
      | none =>
        -- [charconv.from.chars]/7: the otherwise optional exponent part shall appear
        if fmt.sci && !fmt.fix then none
        else some (FloatPattern.length p0, p0)

/-- [charconv.from.chars]/7: analyze `cs` for the pattern of `strtod` in the
"C" locale, with the modifications required by `fmt`:
`'+'` may only appear in the exponent part; the exponent is required when
`fmt` is `chars_format::scientific` alone and is not part of the pattern when
`fmt` is `chars_format::fixed` alone; in `chars_format::hex` the digits are
hexadecimal and a `0x` / `0X` prefix is accepted.
Returns the number of characters matched and the pattern; `none` if no
characters match (no digit at all, or a sign with no digit after it). -/
def scanFloat (fmt : CharsFormat) (cs : List Char) : Option (Nat × FloatPattern) :=
  if cs.head? = some '-' then
    (scanFloatUnsigned fmt cs.tail).map (fun r => (r.1 + 1, { r.2 with neg := true }))
  else scanFloatUnsigned fmt cs

theorem digitRun_cons_zero {base : Nat} {c : Char} {cs : List Char} (h : digitRun base (c :: cs) = 0) :
    ∀ d, digitOf c = some d → base ≤ d := by
  intro d hd
  rw [digitRun, hd] at h
  simp only [] at h
  by_cases hlt : d < base
  · rw [ite_eq_left hlt] at h; exact absurd h (by simp)
  · exact Nat.le_of_not_lt hlt

theorem digitRun_zero_no_prefix {base : Nat} {cs : List Char} (hb : 2 ≤ base)
    (h : digitRun base cs = 0) : hasPrefix true false cs = false := by
  cases cs with
  | nil => exact hasPrefix_nil _ _
  | cons a as =>
    refine hasPrefix_ne_zero (c := a) (cs := as) (h := fun e => ?_)
    subst e
    have h0 := digitRun_cons_zero h 0 (by decide)
    omega

theorem scanFloatUnsigned_no_digits (fmt : CharsFormat) {cs : List Char}
    (h10 : digitRun 10 cs = 0) (h16 : digitRun 16 cs = 0) (hdot : cs.head? ≠ some '.') :
    scanFloatUnsigned fmt cs = none := by
  have hp : hasPrefix true false cs = false := digitRun_zero_no_prefix (by decide) h16
  have hb : (cs.head? == some '.') = false := by simp [hdot]
  simp only [scanFloatUnsigned, hp, hb, Bool.and_false, Bool.false_eq_true, ite_false, List.drop_zero,
    Nat.reduceEqDiff, reduceIte]
  split
  · rename_i hx
    simp only [hx, reduceIte, h16, List.drop_zero, hb, Bool.false_eq_true, ite_false]
  · rename_i hx
    simp only [hx, reduceIte, h10, List.drop_zero, hb, Bool.false_eq_true, ite_false]

theorem scanFloatUnsigned_nil (fmt : CharsFormat) : scanFloatUnsigned fmt [] = none :=
  scanFloatUnsigned_no_digits fmt rfl rfl (by simp)

theorem scanFloat_nil (fmt : CharsFormat) : scanFloat fmt [] = none := scanFloatUnsigned_nil fmt

/-- [charconv.from.chars]/1 (note): a sign with no digit after it matches nothing. -/
theorem scanFloat_sign_only (fmt : CharsFormat) : scanFloat fmt ['-'] = none := by
  simp [scanFloat, scanFloatUnsigned_nil, Option.map_none]

/-- A leading `'+'` is not a sign for `from_chars`
([charconv.from.chars]/7: the sign `'+'` may only appear in the exponent part). -/
theorem scanFloat_plus_invalid (fmt : CharsFormat) (cs : List Char) :
    scanFloat fmt ('+' :: cs) = none := by
  have h0 (b : Nat) : digitRun b ('+' :: cs) = 0 := by rw [digitRun, digitOf_plus]
  exact scanFloatUnsigned_no_digits fmt (h0 10) (h0 16) (by simp)

theorem scanFloat_cons_ne_dash (fmt : CharsFormat) {c : Char} (cs : List Char) (h : c ≠ '-') :
    scanFloat fmt (c :: cs) = scanFloatUnsigned fmt (c :: cs) := by
  rw [scanFloat, List.head?_cons, ite_eq_right (by simp [h])]

theorem scanFloat_cons_dash (fmt : CharsFormat) (cs : List Char) :
    scanFloat fmt ('-' :: cs) =
      (scanFloatUnsigned fmt cs).map (fun r => (r.1 + 1, { r.2 with neg := true })) := by
  rw [scanFloat, List.head?_cons, ite_eq_left rfl, List.tail_cons]

/-- The example of [charconv.from.chars]/7: with `chars_format::general`, the
string `0x123` is parsed to have the value 0 with remaining characters `x123`. -/
theorem scanFloat_hex_example :
    scanFloat CharsFormat.general ['0', 'x', '1', '2', '3'] =
      some (1, ⟨false, false, false, 1, 0, false, 0, 0, none, 0⟩) := by
  decide

/-- In `chars_format::hex`, the same string is a hexadecimal number with
exponent 0: the value is `0x123` = 291 and all characters match. -/
theorem scanFloat_hex_fmt_example :
    scanFloat CharsFormat.hex ['0', 'x', '1', '2', '3'] =
      some (5, ⟨false, true, true, 3, 291, false, 0, 0, none, 0⟩) := by
  decide

/-- In `chars_format::hex` the prefix is optional: `1p3` is $2^3$. -/
theorem scanFloat_hex_no_prefix : scanFloat CharsFormat.hex ['1', 'p', '3'] =
  some (3, ⟨false, true, false, 1, 1, false, 0, 0, some (none, 1), 3⟩) := by
  decide

/-- In `chars_format::scientific` the exponent part shall appear. -/
theorem scanFloat_scientific_requires_exponent :
    scanFloat CharsFormat.scientific ['1', '2'] = none ∧
    scanFloat CharsFormat.scientific ['1', '2', 'e', '3'] =
      some (4, ⟨false, false, false, 2, 12, false, 0, 0, some (none, 1), 3⟩) := by
  decide

/-- In `chars_format::fixed` the optional exponent part is not part of the
pattern: `12e3` matches `12` only. -/
theorem scanFloat_fixed_excludes_exponent :
    scanFloat CharsFormat.fixed ['1', '2', 'e', '3'] =
      some (2, ⟨false, false, false, 2, 12, false, 0, 0, none, 0⟩) := by
  decide

/-- A `'+'` sign is accepted in the exponent part only. -/
theorem scanFloat_plus_exponent :
    scanFloat CharsFormat.general ['1', '.', '5', 'e', '+', '0', '2'] =
      some (7, ⟨false, false, false, 1, 1, true, 1, 5, some (some true, 2), 2⟩) := by
  decide

/-- An exponent marker not followed by digits is not part of the pattern. -/
theorem scanFloat_bad_exponent :
    scanFloat CharsFormat.general ['1', 'e', 'x'] =
      some (1, ⟨false, false, false, 1, 1, false, 0, 0, none, 0⟩) := by
  decide

/-- A negative hex value with a binary exponent: `-0x1.8p2` = -6. -/
theorem scanFloat_hex_negative :
    scanFloat CharsFormat.hex ['-', '0', 'x', '1', '.', '8', 'p', '2'] =
      some (8, ⟨true, true, true, 1, 1, true, 1, 8, some (none, 1), 2⟩) := by
  decide

/-- A leading decimal point is a valid start of the subject sequence: `.5`. -/
theorem scanFloat_leading_point :
    scanFloat CharsFormat.general ['.', '5', 'x'] =
      some (2, ⟨false, false, false, 0, 0, true, 1, 5, none, 0⟩) := by
  decide

/-- The magnitude of a pattern is the digit sequence times the base raised to
`exponent - fracLen`. -/
theorem FloatPattern.magnitude_eq (p : FloatPattern) :
    p.magnitude =
      fracScale (if p.hex then 2 else 10)
        (p.intVal * (if p.hex then 16 else 10) ^ p.fracLen + p.fracVal, 1)
        (p.exponent - (if p.hex then 4 * p.fracLen else p.fracLen)) := rfl

/-! ## [charconv.from.chars]/1: rounding to the nearest value (`round_to_nearest`) -/

/-- `n / d` scaled by `radix^{-e}`, as a fraction. -/
def scaledFrac (radix : Nat) (n d : Nat) (e : Int) : Frac :=
  if 0 ≤ e then (n, d * radix ^ e.toNat) else (n * radix ^ (-e).toNat, d)

/-- The integer nearest to `q + r / d`, for `r < d`; a tie (`2r = d`) goes to
the even integer ([round.style] `round_to_nearest`). -/
def roundNearest (q r d : Nat) : Nat :=
  if 2 * r < d then q
  else if 2 * r > d then q + 1
  else if q % 2 = 0 then q else q + 1

/-- The integer nearest to `n / d`, ties to even. -/
def roundNearestInt (n d : Nat) : Nat := roundNearest (n / d) (n % d) d

/-- Rounding down to `q` when the discarded fraction is at most one half. -/
theorem roundNearest_floor (q d r n : Nat) (hdm : d * q + r = n) (h : 2 * r ≤ d) :
    2 * Int.natAbs ((n : Int) - ((q : Int) * (d : Int))) ≤ d := by
  rw [← Int.natCast_mul, Nat.mul_comm q d]
  generalize hQ : (d * q : Nat) = Q at hdm ⊢
  omega

/-- Rounding up to `q + 1` when the discarded fraction is above one half
(or exactly one half, `q` odd). -/
theorem roundNearest_up (q d r n : Nat) (hdm : d * q + r = n) (hlt : r < d) (h : 2 * r ≥ d) :
    2 * Int.natAbs ((n : Int) - (((q + 1 : Nat) : Int) * (d : Int))) ≤ d := by
  rw [← Int.natCast_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm q d, Int.natCast_add]
  generalize hQ : (d * q : Nat) = Q at hdm ⊢
  omega

/-- The error of rounding to the nearest integer is at most one half. -/
theorem roundNearestInt_err (n d : Nat) (hd : 0 < d) :
    2 * Int.natAbs ((n : Int) - (roundNearestInt n d : Int) * d) ≤ d := by
  obtain ⟨q, r, hq, hr, hdm⟩ : ∃ q r, n / d = q ∧ n % d = r ∧ d * q + r = n :=
    ⟨_, _, rfl, rfl, Nat.div_add_mod n d⟩
  have hlt : r < d := by rw [← hr]; exact Nat.mod_lt n hd
  rw [roundNearestInt, hq, hr, roundNearest]
  split
  · rename_i h
    exact roundNearest_floor q d r n hdm (by omega)
  · split
    · rename_i h
      exact roundNearest_up q d r n hdm hlt (by omega)
    · split
      · rename_i h h2
        exact roundNearest_floor q d r n hdm (by omega)
      · rename_i h h2
        exact roundNearest_up q d r n hdm hlt (by omega)

/-- Rounding up by one when the fraction exceeds one half. -/
theorem roundNearestInt_half_up {n d : Nat} (h : 2 * (n % d) > d) :
    roundNearestInt n d = n / d + 1 := by
  rw [roundNearestInt, roundNearest, ite_eq_right (by omega), ite_eq_left h]

/-- Sign of `n · radix^{-e} - d · radix^k`: non-negative when the scaled
value `n / (d · radix^e)` is at least `radix^k`. -/
def scaledCompare (radix : Nat) (n d : Nat) (e : Int) (k : Nat) : Int :=
  if 0 ≤ e then (n : Int) - (d * radix ^ (k + e.toNat) : Int)
  else ((n * radix ^ (-e).toNat : Nat) : Int) - (d * radix ^ k : Int)

/-- One adjustment step of the exponent search of `roundToFormat`: increase `e`
while the scaled value is at least `radix^digits`, decrease it while it is
below `radix^(digits-1)`; the fuel bounds the number of steps. -/
def roundFixup (F : FloatFormat) (n d : Nat) : Int → Nat → Int
  | e, 0 => e
  | e, fuel + 1 =>
    if 0 ≤ scaledCompare F.radix n d e F.digits then roundFixup F n d (e + 1) fuel
    else if scaledCompare F.radix n d e (F.digits - 1) < 0 then roundFixup F n d (e - 1) fuel
    else e

/-- A step that keeps the exponent puts the scaled value in normal range. -/
theorem roundFixup_stay (F : FloatFormat) (n d : Nat) (e : Int) (h : roundFixup F n d e 1 = e) :
    scaledCompare F.radix n d e (F.digits - 1) ≥ 0 ∧ scaledCompare F.radix n d e F.digits < 0 := by
  unfold roundFixup at h
  split at h
  · unfold roundFixup at h; omega
  · split at h
    · unfold roundFixup at h; omega
    · rename_i h1 h2
      omega

/-- Round the non-negative rational `n / d` to the nearest value
`m · radix^e` of the format `F`, ties ([round.style] `round_to_nearest`) to
even.  The exponent is first estimated from the magnitudes of `n` and `d`
and then adjusted so that the scaled value lies in the normal range
`[radix^(digits-1), radix^digits)`; the exponent is never taken below
`minExp - digits + 1`, the exponent of subnormal values. -/
def roundToFormatAux (F : FloatFormat) (n d : Nat) : Nat × Int :=
  let e0 : Int :=
    (floorLogRadix F.radix F.radix_ge n : Int) - floorLogRadix F.radix F.radix_ge d - (F.digits - 1)
  let e1 := roundFixup F n d e0 (Nat.log2 n + Nat.log2 d + F.digits + 4)
  let e := max e1 (F.minExp - F.digits + 1)
  let (n', d') := scaledFrac F.radix n d e
  (roundNearestInt n' d', e)

/-- Two rationals (as pairs) are equal. -/
def fracEq (x y : Frac) : Prop := x.1 * y.2 = y.1 * x.2

/-- The value `m · radix^e` as a rational. -/
def FloatValue.toFrac (F : FloatFormat) (m : Nat) (e : Int) : Frac := fracScale F.radix (m, 1) e

theorem pow_mul_pow {r d k : Nat} (hd : 1 ≤ d) : r ^ (d - 1) * r ^ (k + 1) = r ^ d * r ^ k := by
  rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

theorem fracScale_pos {radix : Nat} {f : Frac} {e : Int} (h : 0 ≤ e) :
    fracScale radix f e = (f.1 * radix ^ e.toNat, f.2) := by
  unfold fracScale; rw [ite_eq_left h]

theorem fracScale_neg {radix : Nat} {f : Frac} {e : Int} (h : e < 0) :
    fracScale radix f e = (f.1, f.2 * radix ^ (-e).toNat) := by
  unfold fracScale; rw [ite_eq_right (Int.not_le.2 h)]

/-- Renormalizing a significand that rounded up to `radix^digits` to
`radix^(digits-1) · radix^(e+1)` keeps the value. -/
theorem fracEq_renormalize (F : FloatFormat) (e : Int) :
    fracEq (FloatValue.toFrac F (F.radix ^ (F.digits - 1)) (e + 1))
      (FloatValue.toFrac F (F.radix ^ F.digits) e) := by
  have hd := F.digits_ge
  unfold FloatValue.toFrac fracEq
  by_cases h : 0 ≤ e
  · have h1 : (e + 1).toNat = e.toNat + 1 := Int.toNat_add h (by decide)
    rw [fracScale_pos (by omega : 0 ≤ e + 1), fracScale_pos h, h1]
    simp only [Prod.fst, Prod.snd, Nat.mul_one]
    exact pow_mul_pow hd
  · have he : e + 1 ≤ 0 := by omega
    by_cases h0 : e + 1 = 0
    · have h1 : (-e).toNat = 1 := by rw [show -e = 1 by omega]; rfl
      rw [h0, fracScale_zero, fracScale_neg (by omega : e < 0), h1, Nat.pow_one]
      simp only [Prod.fst, Prod.snd, Nat.mul_one, Nat.pow_zero, Nat.one_mul]
      have h := pow_mul_pow (r := F.radix) (d := F.digits) (k := 0) hd
      simp only [Nat.zero_add, Nat.pow_one, Nat.mul_one, Nat.pow_zero] at h
      exact h
    · have h1 : (-e).toNat = (-(e + 1)).toNat + 1 := by
        rw [show -e = -(e + 1) + 1 by omega]
        exact Int.toNat_add (by omega) (by decide)
      rw [fracScale_neg (by omega : e + 1 < 0), fracScale_neg (by omega : e < 0), h1]
      simp only [Prod.fst, Prod.snd, Nat.mul_one, Nat.one_mul]
      exact pow_mul_pow hd

/-- Rounding: a significand that rounded up to `radix^digits` is renormalized
to `radix^(digits-1) · radix^(e+1)`. -/
def roundToFormat (F : FloatFormat) (n d : Nat) : Nat × Int :=
  let (m0, e0) := roundToFormatAux F n d
  if m0 = F.radix ^ F.digits then (F.radix ^ (F.digits - 1), e0 + 1) else (m0, e0)

/-- The result is the auxiliary result or its renormalization (rounding up
carried out of the significand), which denotes the same value. -/
theorem roundToFormat_eq_aux (F : FloatFormat) (n d : Nat) :
    roundToFormat F n d = roundToFormatAux F n d ∨
    ((roundToFormat F n d).1 = F.radix ^ (F.digits - 1) ∧
      (roundToFormat F n d).2 = (roundToFormatAux F n d).2 + 1 ∧
      fracEq (FloatValue.toFrac F (roundToFormat F n d).1 (roundToFormat F n d).2)
        (FloatValue.toFrac F (roundToFormatAux F n d).1 (roundToFormatAux F n d).2)) := by
  simp only [roundToFormat]
  split
  · rename_i h
    refine Or.inr ⟨rfl, rfl, ?_⟩
    rw [h]
    exact fracEq_renormalize F _
  · exact Or.inl rfl

/-- The error of rounding to the nearest value of the format is at most half
a unit in the last place: `2 · |v - result| ≤ radix^e` for the exponent `e`
at which the rounding happened, expressed on the scaled fraction. -/
theorem roundToFormatAux_err (F : FloatFormat) (n d : Nat) (hd : 0 < d) :
    let (m, e) := roundToFormatAux F n d
    let (n', d') := scaledFrac F.radix n d e
    0 < d' ∧ 2 * Int.natAbs ((n' : Int) - (m : Int) * d') ≤ d' := by
  have hpos : ∀ e, 0 < (scaledFrac F.radix n d e).2 := by
    intro e; unfold scaledFrac; split
    · exact Nat.mul_pos hd (Nat.pow_pos (by have := F.radix_ge; omega))
    · exact hd
  simp only [roundToFormatAux]
  exact ⟨hpos _, roundNearestInt_err _ _ (hpos _)⟩

/-- Unless rounding carried out of the significand, the same bound holds for
the final result. -/
theorem roundToFormat_err (F : FloatFormat) (n d : Nat) (hd : 0 < d)
    (h : roundToFormat F n d = roundToFormatAux F n d) :
    let (m, e) := roundToFormat F n d
    let (n', d') := scaledFrac F.radix n d e
    0 < d' ∧ 2 * Int.natAbs ((n' : Int) - (m : Int) * d') ≤ d' := by
  rw [h]
  exact roundToFormatAux_err F n d hd

/-- [charconv.from.chars]/3–5 and /7: `from_chars(first, last, value, fmt)` for
a floating-point `value` of format `F`.  The characters matching the
`strtod` pattern are interpreted as a value; the result is that value rounded
to the nearest value of `F` (`round_to_nearest`), `result_out_of_range` if it
is not representable (overflow), `invalid_argument` if nothing matches. -/
def fromCharsFloat (F : FloatFormat) (fmt : CharsFormat) (cs : List Char) :
    FromCharsResult (FloatValue F) :=
  match scanFloat fmt cs with
  | none => ⟨0, .invalidArgument, none⟩
  | some (len, p) =>
    let (m, e) := roundToFormat F p.magnitude.1 p.magnitude.2
    let v : FloatValue F := ⟨p.neg, m, e⟩
    if v.representable F then ⟨len, .ok, some v⟩
    else ⟨len, .resultOutOfRange, none⟩

/-- The rounded value of a match. -/
def roundedValue (F : FloatFormat) (p : FloatPattern) : FloatValue F :=
  let (m, e) := roundToFormat F p.magnitude.1 p.magnitude.2
  ⟨p.neg, m, e⟩

/-- The match of [charconv.from.chars]/1 for the floating-point overload: the
length of the match and the parsed value, or `none` if no characters match. -/
def fromCharsFloatMatch (F : FloatFormat) (fmt : CharsFormat) (cs : List Char) :
    Option (Nat × FloatValue F) :=
  (scanFloat fmt cs).map (fun r => (r.1, roundedValue F r.2))

/-- No characters match: `value` is unmodified, `ptr` is `first` and `ec` is
`errc::invalid_argument`. -/
theorem fromCharsFloat_no_match (F : FloatFormat) (fmt : CharsFormat) (cs : List Char)
    (h : scanFloat fmt cs = none) :
    fromCharsFloat F fmt cs = ⟨0, .invalidArgument, none⟩ := by
  unfold fromCharsFloat; rw [h]

/-- When some characters match, the result is `ok` with the rounded value if
it is representable and `result_out_of_range` otherwise. -/
theorem fromCharsFloat_eq_some (F : FloatFormat) (fmt : CharsFormat) (cs : List Char)
    (r : Nat × FloatPattern) (h : scanFloat fmt cs = some r) :
    fromCharsFloat F fmt cs =
      if (roundedValue F r.2).representable F then ⟨r.1, .ok, some (roundedValue F r.2)⟩
      else ⟨r.1, .resultOutOfRange, none⟩ := by
  unfold fromCharsFloat
  simp only [h]
  rfl

/-- `invalid_argument` is returned exactly when no characters match. -/
theorem fromCharsFloat_invalid_iff (F : FloatFormat) (fmt : CharsFormat) (cs : List Char) :
    (fromCharsFloat F fmt cs).ec = .invalidArgument ↔ scanFloat fmt cs = none := by
  cases h : scanFloat fmt cs with
  | none =>
    rw [fromCharsFloat_no_match F fmt cs h]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some r =>
    rw [fromCharsFloat_eq_some F fmt cs r h]
    split
    · constructor
      · intro e; nomatch e
      · intro e; simp [h] at e
    · constructor
      · intro e; nomatch e
      · intro e; simp [h] at e

/-- On success the value is assigned; `ptr` is one past the last matched
character. -/
theorem fromCharsFloat_some (F : FloatFormat) (fmt : CharsFormat) (cs : List Char)
    (r : Nat × FloatPattern) (h : scanFloat fmt cs = some r)
    (hrep : (roundedValue F r.2).representable F = true) :
    fromCharsFloat F fmt cs = ⟨r.1, .ok, some (roundedValue F r.2)⟩ := by
  rw [fromCharsFloat_eq_some F fmt cs r h, ite_eq_left hrep]

/-- Out of range: `value` is unmodified and `ec` is `errc::result_out_of_range`. -/
theorem fromCharsFloat_out_of_range (F : FloatFormat) (fmt : CharsFormat) (cs : List Char)
    (r : Nat × FloatPattern) (h : scanFloat fmt cs = some r)
    (hrep : ¬ (roundedValue F r.2).representable F = true) :
    fromCharsFloat F fmt cs = ⟨r.1, .resultOutOfRange, none⟩ := by
  rw [fromCharsFloat_eq_some F fmt cs r h, ite_eq_right hrep]

/-- The floating-point overload satisfies the common `from_chars` guarantee of
[charconv.from.chars]/1, with the match computed by `scanFloat` and the value
rounded to the nearest value of the format. -/
theorem fromCharsFloat_agreement (F : FloatFormat) (fmt : CharsFormat) (cs : List Char) :
    FromCharsAgreement (fromCharsFloat F fmt cs) (fromCharsFloatMatch F fmt cs)
      (fun v => v.representable F) := by
  unfold FromCharsAgreement
  cases h : scanFloat fmt cs with
  | none =>
    simp only [fromCharsFloatMatch, h, Option.map_none]
    rw [fromCharsFloat_no_match F fmt cs h]
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun n v hn => nomatch hn⟩
  | some r =>
    simp only [fromCharsFloatMatch, h, Option.map_some]
    by_cases hrep : (roundedValue F r.2).representable F = true
    · rw [fromCharsFloat_some F fmt cs r h hrep]
      refine ⟨fun e => absurd e (Option.some_ne_none _), fun n v hn => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      exact ⟨rfl, Or.inr ⟨hrep, rfl, rfl⟩⟩
    · rw [fromCharsFloat_out_of_range F fmt cs r h hrep]
      refine ⟨fun e => absurd e (Option.some_ne_none _), fun n v hn => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨rfl, rfl⟩
      exact ⟨rfl, Or.inl ⟨decide_eq_false hrep, rfl, rfl⟩⟩

/-! ## [charconv.to.chars]/9–14: `to_chars` for a floating-point type -/

/-- The largest power of ten not exceeding `n` (at least 1). -/
def largestPow10LE (n : Nat) : Nat := go n 1
where
  /-- `p` is the current power of ten; the fuel `k` bounds the recursion. -/
  go : Nat → Nat → Nat
    | 0, p => p
    | k + 1, p => if 10 * p ≤ n then go k (10 * p) else p

/-- [charconv.to.chars]/10: `u` is the largest power of ten not exceeding
`radix^(digits+1)`. -/
def FloatFormat.fixedUpper (F : FloatFormat) : Nat := largestPow10LE (F.radix ^ (F.digits + 1))

/-- The smallest value with exponent `e` that is at least `10^-4`, or `none`
when every value with exponent `e` is below `10^-4` or the needed significand
is not representable: `m = max(radix^(digits-1), ceil(radix^{-e} · 10^4))`
for `e < 0`, and `radix^(digits-1)` otherwise. -/
def lowerCandidate (F : FloatFormat) (e : Int) : Option Frac :=
  let m := if 0 ≤ e then F.radix ^ (F.digits - 1)
    else max (F.radix ^ (F.digits - 1))
      ((F.radix ^ (-e).toNat + 10 ^ 4 - 1) / 10 ^ 4)
  if F.radix ^ F.digits ≤ m then none
  else if 10 ^ 4 ≤ m * (if 0 ≤ e then F.radix ^ e.toNat * 10 ^ 4 else 1) && 0 ≤ e then
    some (m * F.radix ^ e.toNat, 1)
  else if e < 0 && (if 0 ≤ e then (0 : Nat) else F.radix ^ (-e).toNat) ≤ m * 10 ^ 4 then
    some (m, F.radix ^ (-e).toNat)
  else none

/-- [charconv.to.chars]/10: `l` is the smallest value larger than or equal to
`10^-4` representable by `T` (searched over the exponent range; `10^-4`
itself when no exponent qualifies, which cannot happen for a valid format
whose exponent range includes a normal value above `10^-4`). -/
def FloatFormat.fixedLower (F : FloatFormat) : Frac :=
  (go (F.maxExp - F.minExp + 1).toNat F.minExp none).getD (1, 10 ^ 4)
where
  /-- `best` is the least candidate found among exponents below `e` (`none`
  if there is none yet); `k` is the number of exponents still to visit. -/
  go : Nat → Int → Option Frac → Option Frac
    | 0, _, best => best
    | k + 1, e, best =>
      match lowerCandidate F e with
      | some c => go k (e + 1) (some <|
          match best with
          | none => c
          | some b => if fracCmp b.1 b.2 c.1 c.2 == Ordering.gt then c else b)
      | none => go k (e + 1) best

/-- `a / b ≤ x / y` for positive denominators. -/
def fracLe (a b x y : Nat) : Bool := match fracCmp a b x y with
  | Ordering.gt => false
  | _ => true

/-- [charconv.to.chars]/10: the conversion specifier is `f` if the absolute
value of `value` is in the range `[l, u]`, otherwise `e`. -/
inductive ConversionSpecifier where
  /-- `printf` conversion `f`. -/
  | f
  /-- `printf` conversion `e`. -/
  | e
  deriving Repr, DecidableEq, Inhabited

def conversionSpecifier (F : FloatFormat) (mag : Frac) : ConversionSpecifier :=
  if fracLe (FloatFormat.fixedLower F).1 (FloatFormat.fixedLower F).2 mag.1 mag.2 &&
      fracLe mag.1 mag.2 (FloatFormat.fixedUpper F) 1 then .f else .e

/-- The bounds of the `float` format: `u` is `10^7` and `l` is
`13743896 · 2^-37`, the smallest `float` above `10^-4`. -/
theorem conversionSpecifier_float_bounds :
    FloatFormat.fixedUpper floatFormat = 10000000 ∧
    fracIs (FloatFormat.fixedLower floatFormat) 13743896 137438953472 := by
  constructor
  · decide
  · set_option maxRecDepth 20000 in decide


#eval FloatFormat.fixedLower floatFormat
/-! ### Decimal expansions and `printf`-style formatting -/

/-- The rounding rule applied when a decimal expansion is cut off
(`printf` rounds according to the current rounding direction; the default
`FE_TONEAREST` of IEC 60559 rounds ties to even). -/
inductive RoundingMode where
  /-- Nearest, ties to even (`round_to_nearest`). -/
  | tiesToEven
  /-- Nearest, ties away from zero. -/
  | tiesAway
  /-- Toward zero (truncation). -/
  | towardZero
  deriving Repr, DecidableEq, Inhabited

/-- Decide whether the kept digits are incremented when the first dropped digit
is `next`, the remaining dropped digits are not all zero iff `rest`, and the
last kept digit is odd iff `lastOdd`. -/
def roundUp (rm : RoundingMode) (next : Nat) (rest lastOdd : Bool) : Bool :=
  match rm with
  | .towardZero => false
  | .tiesAway => 5 ≤ next
  | .tiesToEven => 5 < next || (next = 5 && (rest || lastOdd))

theorem roundUp_tiesToEven_half (lastOdd rest : Bool) :
    roundUp .tiesToEven 5 rest false = rest := by
  simp [roundUp]

/-- Decimal digits of `n`, most significant first (`['0']` for zero). -/
def natDigitsChars (n : Nat) : List Char :=
  match n with
  | 0 => ['0']
  | n + 1 => go (n + 1) []
where
  /-- Accumulator: `acc` holds the digits produced so far. -/
  go : Nat → List Char → List Char
    | 0, acc => acc
    | n + 1, acc => go ((n + 1) / 10) (digitChar ((n + 1) % 10) :: acc)
  termination_by n _ => n
  decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem roundUp_tiesAway (next : Nat) (rest lastOdd : Bool) : roundUp .tiesAway next rest lastOdd = decide (5 ≤ next) := by
  simp [roundUp]

theorem roundUp_towardZero (next : Nat) (rest lastOdd : Bool) : roundUp .towardZero next rest lastOdd = false := by
  simp [roundUp]

theorem roundUp_tiesToEven_large (next : Nat) (rest lastOdd : Bool) (h : 5 < next) :
    roundUp .tiesToEven next rest lastOdd = true := by
  simp only [roundUp]
  exact decide_eq_true (p := 5 < next ∨ next = 5 && (rest = true ∨ lastOdd = true)) (Or.inl h)

/-- Ties to even with an even last kept digit and no nonzero remainder stay. -/
theorem roundUp_tiesToEven_stay : roundUp .tiesToEven 5 false false = false := by
  simp [roundUp]

/-- Hexadecimal digits of `n`, most significant first (empty for zero). -/
def hexDigitsChars (n : Nat) : List Char :=
  match n with
  | 0 => []
  | n + 1 => hexDigitsChars ((n + 1) / 16) ++ [digitChar ((n + 1) % 16)]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- `%a`-style exact hexadecimal expansion `0xh.hhhp±dd` of a value (plain
`0x0p+00` for zero). -/
def hexFloatString (F : FloatFormat) (v : FloatValue F) : List Char :=
  if v.mantissa = 0 then ['0', 'x', '0', 'p', '+', '0', '0']
  else
    let ds := hexDigitsChars v.mantissa
    let e := (Nat.log2 v.mantissa : Int) + v.exponent
    let expDigits := natDigitsChars (if e < 0 then (-e).toNat else e.toNat)
    let expDigits := if expDigits.length < 2 then List.replicate (2 - expDigits.length) '0' ++ expDigits else expDigits
    ['0', 'x'] ++ [ds.head?.getD '0'] ++ (if ds.tail = [] then [] else ['.'] ++ ds.tail) ++ ['p'] ++
      (if e < 0 then ['-'] else ['+']) ++ expDigits

/-- A finite decimal expansion: the digit string `0.d1d2… × 10^exp10` is
written as `digits` with value `digits · 10^(exp10 - length)`; the digit at
index `i` has weight `10^(exp10 - 1 - i)`. -/
structure Decimal where
  /-- Digits, most significant first (each `'0'`…`'9'`). -/
  digits : List Char
  /-- The exponent: the value is `d.igits × 10^exp10`. -/
  exp10 : Int
  deriving Repr, DecidableEq

/-- The digit at index `i` (0 outside the expansion). -/
def Decimal.digit (dm : Decimal) (i : Int) : Nat :=
  if i < 0 then 0 else match dm.digits[i.toNat]? with
    | some c => match digitOf c with | some d => d | none => 0
    | none => 0

/-- The digits at indices `[0, n)` (empty when `n ≤ 0`). -/
def Decimal.kept (dm : Decimal) (n : Int) : List Char :=
  dm.digits.take (max 0 n).toNat

/-- The value of a digit string (most significant first). -/
def digitsNum : List Char → Nat
  | [] => 0
  | d :: ds => Decimal.digit ⟨[d], 0⟩ 0 * 10 ^ ds.length + digitsNum ds

/-- The value of the expansion as a rational. -/
def Decimal.value (dm : Decimal) : Frac := fracScale 10 (digitsNum dm.digits, 1) (dm.exp10 - dm.digits.length)

/-- Carry propagation: increment the last digit; a carry out of the first
digit yields a new leading `'1'`. -/
def incrementFrom : List Char → Option (List Char)
  | [] => none
  | d :: ds =>
    match incrementFrom ds with
    | some ds' => some (d :: ds')
    | none => if d = '9' then none else some (digitChar ((Decimal.digit ⟨[d], 0⟩ 0) + 1) :: ds)

/-- The kept digits after a round-up: `incrementFrom`, or a new leading
`'1'` when the increment carries out of the first digit. -/
def bumped (kept : List Char) : List Char :=
  match incrementFrom kept with
  | some ds' => ds'
  | none => '1' :: kept.map (fun _ => '0')

/-- Whether any digit at index `i` or beyond is nonzero. -/
def Decimal.nonzeroFrom (dm : Decimal) (i : Int) : Bool :=
  (dm.digits.drop (max 0 i).toNat).any (fun c => c ≠ '0')

/-- `printf` `%.*f`: fixed notation with `p` digits after the decimal point,
rounded according to `rm`. -/
def printfFixed (dm : Decimal) (p : Nat) (rm : RoundingMode) : List Char :=
  let n := dm.exp10 + p
  let kept := dm.kept n
  let next := dm.digit (max 0 n)
  let rest := dm.nonzeroFrom (max 0 n + 1)
  let lastOdd := match kept.getLast? with | some d => (Decimal.digit ⟨[d], 0⟩ 0) % 2 = 1 | none => false
  let up := roundUp rm next rest lastOdd
  let (ds, hi) :=
    if up then
      let ds' := bumped kept
      (ds', if ds'.length = kept.length + 1 then (if kept = [] then n - 1 else -1) else 0)
    else (kept, 0)
  let intLen := dm.exp10 - hi
  let intPart := if intLen ≤ 0 then ['0']
    else ds.take intLen.toNat ++ List.replicate (intLen.toNat - ds.length) '0'
  let fracPart :=
    if p = 0 then []
    else
      let leading := if intLen ≤ 0 then (hi - dm.exp10).toNat else 0
      let body := if intLen ≤ 0 then ds else ds.drop intLen.toNat
      ['.'] ++ List.replicate leading '0' ++ body ++ List.replicate (p - leading - body.length) '0'
  intPart ++ fracPart

/-- `printf` `%.*e`: scientific notation with one digit before the point and
`p` digits after it, rounded according to `rm`; the exponent is written with a
sign and at least two digits. -/
def printfScientific (dm : Decimal) (p : Nat) (rm : RoundingMode) : List Char :=
  let n := (p : Int) + 1
  let kept := dm.kept n
  let next := dm.digit (max 0 n)
  let rest := dm.nonzeroFrom (max 0 n + 1)
  let lastOdd := match kept.getLast? with | some d => (Decimal.digit ⟨[d], 0⟩ 0) % 2 = 1 | none => false
  let up := roundUp rm next rest lastOdd
  let (ds, hi) :=
    if up then
      let ds' := bumped kept
      (if ds'.length = kept.length + 1 then ds'.take (ds'.length - 1) else ds',
        if ds'.length = kept.length + 1 then -1 else 0)
    else (kept, 0)
  let ds := ds ++ List.replicate (p + 1 - ds.length) '0'
  if ds.all (fun c => c = '0') then (ds.take 1) ++ (if p = 0 then [] else ['.'] ++ ds.drop 1) ++ ['e', '+', '0', '0']
  else
  let e := dm.exp10 - 1 - hi
  let mag := if e < 0 then (-e).toNat else e.toNat
  let expDigits := natDigitsChars mag
  let expDigits := if expDigits.length < 2 then List.replicate (2 - expDigits.length) '0' ++ expDigits else expDigits
  (ds.take 1) ++ (if p = 0 then [] else ['.'] ++ (ds.drop 1)) ++
    ['e'] ++ (if e < 0 then ['-'] else ['+']) ++ expDigits

/-- The decimal expansion of `m · radix^e` for radix 2: `m · 2^e` is the
integer `m · 2^e` for `e ≥ 0` and `(m · 5^-e) × 10^e` otherwise. -/
def decimalOfRadix2 (m : Nat) (e : Int) : Decimal :=
  if 0 ≤ e then ⟨natDigitsChars (m * 2 ^ e.toNat), (natDigitsChars (m * 2 ^ e.toNat)).length⟩
  else ⟨natDigitsChars (m * 5 ^ (-e).toNat), e + (natDigitsChars (m * 5 ^ (-e).toNat)).length⟩

/-- The decimal expansion of the magnitude of a value of a binary format. -/
def FloatValue.decimal (F : FloatFormat) (v : FloatValue F) : Decimal := decimalOfRadix2 v.mantissa v.exponent

/-- [charconv.to.chars]/12–14: `to_chars(first, last, value, fmt, precision)`
converts `value` to a string in the style of `printf` in the "C" locale with
the given precision: `fixed` uses `%.*f`, `scientific` `%.*e`, `general` selects
the conversion specifier by the rule of [charconv.to.chars]/10, and `hex`
uses `%a` (the exact hexadecimal expansion `0x1.hhhp±d`, not rounded). -/
def toCharsFloatString (F : FloatFormat) (v : FloatValue F) (fmt : CharsFormat) (p : Nat)
    (rm : RoundingMode) : List Char :=
  let dm := v.decimal
    let s :=
    if fmt.hexBit && !fmt.sci && !fmt.fix then hexFloatString F v
    else if fmt.fix && !fmt.sci then printfFixed dm p rm
    else if fmt.sci && !fmt.fix then printfScientific dm p rm
    else match conversionSpecifier F v.magnitude with
      | .f => printfFixed dm p rm
      | .e => printfScientific dm p rm
  (if v.neg then ['-'] else []) ++ s

/-- [charconv.to.chars]/9: the least precision (searched up to `maxP`) whose
general-format string round-trips through `from_chars` (`none` if there is
none); the implementation uses such a shortest precision for the overload
without a precision parameter. -/
def shortestPrecision? (maxP : Nat) (F : FloatFormat) (rm : RoundingMode) (v : FloatValue F) : Option Nat :=
  (List.range (maxP + 1)).find? (fun p =>
    (fromCharsFloat F CharsFormat.general (toCharsFloatString F v CharsFormat.general p rm)).value == some v)

/-- A precision found by `shortestPrecision?` is within the search range and
its general-format string round-trips. -/
theorem shortestPrecision?_spec {maxP : Nat} {F : FloatFormat} {rm : RoundingMode} {v : FloatValue F}
    {p : Nat} (h : shortestPrecision? maxP F rm v = some p) : p ≤ maxP ∧
    (fromCharsFloat F CharsFormat.general (toCharsFloatString F v CharsFormat.general p rm)).value = some v := by
  have hmem := List.mem_of_find?_eq_some h
  have hsat := List.find?_some (p := fun p : Nat =>
    (fromCharsFloat F CharsFormat.general (toCharsFloatString F v CharsFormat.general p rm)).value == some v) h
  refine ⟨Nat.le_of_lt_succ (List.mem_range.1 hmem), ?_⟩
  simpa using hsat

/-- The result of a floating-point `to_chars` with buffer capacity `cap`. -/
def toCharsFloat (cap : Nat) (F : FloatFormat) (v : FloatValue F) (fmt : CharsFormat) (p : Nat)
    (rm : RoundingMode) : ToCharsOutcome :=
  let s := toCharsFloatString F v fmt p rm
  if s.length ≤ cap then ⟨⟨s.length, .ok⟩, some s⟩ else ⟨⟨s.length, .valueTooLarge⟩, none⟩

/-- [charconv.to.chars]/1, /3: the floating-point overloads satisfy the common
`to_chars` guarantee with respect to their produced string. -/
theorem toCharsFloat_agreement (cap : Nat) (F : FloatFormat) (v : FloatValue F) (fmt : CharsFormat) (p : Nat)
    (rm : RoundingMode) :
    ToCharsAgreement (toCharsFloat cap F v fmt p rm) cap (toCharsFloatString F v fmt p rm) := by
  unfold ToCharsAgreement
  simp only [toCharsFloat]
  split
  · rename_i h
    simp only [ToCharsResult.ec]
    exact ⟨⟨fun _ => h, fun _ => trivial⟩, fun _ => ⟨trivial, trivial⟩, fun e => absurd e (by simp)⟩
  · rename_i h
    simp only [ToCharsResult.ec]
    exact ⟨⟨fun e => absurd e (by simp), fun hle => absurd hle h⟩,
      fun e => absurd e (by simp), fun _ => ⟨trivial, trivial, trivial⟩⟩

/-- [charconv.to.chars]/11: the conversion specifier of the `general` format
is `f` exactly when the magnitude lies in `[l, u]`. -/
theorem conversionSpecifier_iff (F : FloatFormat) (mag : Frac) :
    conversionSpecifier F mag = .f ↔
      fracLe (FloatFormat.fixedLower F).1 (FloatFormat.fixedLower F).2 mag.1 mag.2 &&
      fracLe mag.1 mag.2 (FloatFormat.fixedUpper F) 1 := by
  simp [conversionSpecifier]

/-! ### Checks -/

#guard fracIs (FloatValue.toFrac ⟨2, 1, -1, 1, by decide, by decide⟩ (roundToFormat ⟨2, 1, -1, 1, by decide, by decide⟩ 3 2).1 (roundToFormat ⟨2, 1, -1, 1, by decide, by decide⟩ 3 2).2) 2 1
#guard fracIs (FloatValue.toFrac ⟨2, 2, -2, 2, by decide, by decide⟩ (roundToFormat ⟨2, 2, -2, 2, by decide, by decide⟩ 5 2).1 (roundToFormat ⟨2, 2, -2, 2, by decide, by decide⟩ 5 2).2) 2 1
#guard fracIs (FloatValue.toFrac ⟨2, 2, -2, 2, by decide, by decide⟩ (roundToFormat ⟨2, 2, -2, 2, by decide, by decide⟩ 7 2).1 (roundToFormat ⟨2, 2, -2, 2, by decide, by decide⟩ 7 2).2) 4 1
#guard fracIs (FloatValue.toFrac ⟨2, 2, -2, 2, by decide, by decide⟩ (roundToFormat ⟨2, 2, -2, 2, by decide, by decide⟩ 9 2).1 (roundToFormat ⟨2, 2, -2, 2, by decide, by decide⟩ 9 2).2) 4 1
-- An exact value stays exact: `5 · 2^-1` in a three-digit format.
#guard (roundToFormat ⟨2, 3, -3, 3, by decide, by decide⟩ 5 2) == (5, -1)
-- The magnitude of the `0x1.8p2` pattern is 6 and that of `1.5e+02` is 150.
#guard fracIs (FloatPattern.magnitude ((scanFloat CharsFormat.hex ['-', '0', 'x', '1', '.', '8', 'p', '2']).get!).2) 6 1
#guard fracIs (FloatPattern.magnitude ((scanFloat CharsFormat.general ['1', '.', '5', 'e', '+', '0', '2']).get!).2) 150 1




-- The example of [charconv.from.chars]/7: `0x123` in `chars_format::general`
-- yields the value 0 with `ptr` pointing at `x123`.
#guard (fromCharsFloat floatFormat CharsFormat.general ['0', 'x', '1', '2', '3']).ptr == 1
#guard valueIs floatFormat (fromCharsFloat floatFormat CharsFormat.general ['0', 'x', '1', '2', '3']).value 0 1
#guard (fromCharsFloat floatFormat CharsFormat.general ['0', 'x', '1', '2', '3']).ec == Errc.ok
-- In `chars_format::hex` the whole string matches with value 291.
#guard valueIs floatFormat (fromCharsFloat floatFormat CharsFormat.hex ['0', 'x', '1', '2', '3']).value 291 1
#guard (fromCharsFloat floatFormat CharsFormat.hex ['0', 'x', '1', '2', '3']).ptr == 5
-- `-0x1.8p2` parses to -6.
#guard valueIs doubleFormat (fromCharsFloat doubleFormat CharsFormat.hex ['-', '0', 'x', '1', '.', '8', 'p', '2']).value 6 1 -- the magnitude
#guard (fromCharsFloat doubleFormat CharsFormat.hex ['-', '0', 'x', '1', '.', '8', 'p', '2']).value.map (fun v => v.neg) == some true
-- `1.5` parses to `3 · 2^-1`; `1.5e+02` to 150.
#guard valueIs doubleFormat (fromCharsFloat doubleFormat CharsFormat.general ['1', '.', '5']).value 3 2
#guard valueIs doubleFormat (fromCharsFloat doubleFormat CharsFormat.general ['1', '.', '5', 'e', '+', '0', '2']).value 150 1
-- `0.1` parses to the double nearest to 1/10: `0x1.999999999999ap-4`.
#guard (fromCharsFloat doubleFormat CharsFormat.general ['0', '.', '1']).value ==
  some ⟨false, 0x1999999999999a, -56⟩
-- A value too large for the format gives `result_out_of_range`.
#guard (fromCharsFloat floatFormat CharsFormat.general ['1', 'e', '4', '0']).ec == Errc.resultOutOfRange
#guard (fromCharsFloat floatFormat CharsFormat.general ['1', 'e', '4', '0']).ptr == 4
-- A leading `'+'`, a lone sign, or a missing exponent in scientific format is
-- `invalid_argument`.
#guard (fromCharsFloat floatFormat CharsFormat.general ['+', '1']).ec == Errc.invalidArgument
#guard (fromCharsFloat floatFormat CharsFormat.fixed ['-']).ec == Errc.invalidArgument
#guard (fromCharsFloat floatFormat CharsFormat.scientific ['1']).ec == Errc.invalidArgument
-- Rounding to nearest (ties to even): `3/2` in a one-digit format is `2 · 2^0`
-- (tie, even); `5/2` and `7/2` in a two-digit format are `2 · 2^0` and `4 · 2^0`
-- (the values `5 · 2^-1` and `7 · 2^-1` need three digits).
-- [charconv.to.chars]/10: the `float` bounds are `10^7` and `13743896 · 2^-37`.
-- [charconv.to.chars]/10: the `float` bounds are `10^7` and `13743896 · 2^-37`.
#guard conversionSpecifier floatFormat ⟨13743896, 137438953472⟩ == .f
#guard conversionSpecifier floatFormat ⟨10000000, 1⟩ == .f
#guard conversionSpecifier floatFormat ⟨10000001, 1⟩ == .e
#guard conversionSpecifier floatFormat ⟨13743895, 137438953472⟩ == .e
-- `printf`-style fixed formatting rounds ties to even.
#guard printfFixed ⟨['1', '2', '3', '4', '5', '6'], 3⟩ 2 .tiesToEven == ['1', '2', '3', '.', '4', '6']
#guard printfFixed ⟨['6'], -3⟩ 3 .tiesToEven == ['0', '.', '0', '0', '1']
#guard printfFixed ⟨['6'], -4⟩ 3 .tiesToEven == ['0', '.', '0', '0', '1']
#guard printfFixed ⟨['9', '9', '5'], 0⟩ 1 .tiesToEven == ['1', '.', '0']
#guard printfFixed ⟨['9', '9', '5'], 0⟩ 1 .towardZero == ['0', '.', '9']
#guard printfFixed ⟨['9', '9', '9'], 0⟩ 0 .tiesToEven == ['1']
#guard printfFixed ⟨['1', '2', '3'], 3⟩ 0 .tiesToEven == ['1', '2', '3']
-- `printf`-style scientific formatting writes a signed two-digit exponent.
#guard printfScientific ⟨['1', '2', '3', '4', '5', '6'], 3⟩ 2 .tiesToEven == ['1', '.', '2', '3', 'e', '+', '0', '2']
#guard printfScientific ⟨['9', '9', '9', '5'], 0⟩ 2 .tiesToEven == ['1', '.', '0', '0', 'e', '+', '0', '0']
#guard printfScientific ⟨['1'], -6⟩ 3 .tiesToEven == ['1', '.', '0', '0', '0', 'e', '-', '0', '7']
#guard printfScientific ⟨['0'], 0⟩ 2 .tiesToEven == ['0', '.', '0', '0', 'e', '+', '0', '0']
-- The exact hexadecimal expansion and the general format of `0.1`.
#guard hexFloatString doubleFormat ⟨false, 0x1999999999999a, -56⟩ ==
  ['0', 'x', '1', '.', '9', '9', '9', '9', '9', '9', '9', '9', '9', '9', '9', '9', 'a', 'p', '-', '0', '4']
#guard hexFloatString doubleFormat ⟨false, 0, 0⟩ == ['0', 'x', '0', 'p', '+', '0', '0']
#guard toCharsFloatString doubleFormat ⟨false, 0x1999999999999a, -56⟩ .general 6 .tiesToEven ==
  ['0', '.', '1', '0', '0', '0', '0', '0']
#guard toCharsFloatString doubleFormat ⟨true, 0, 0⟩ .general 6 .tiesToEven ==
  ['-', '0', '.', '0', '0', '0', '0', '0', '0', 'e', '+', '0', '0']
#guard toCharsFloatString doubleFormat ⟨false, 1234567890123, 10⟩ .scientific 3 .tiesToEven ==
  ['1', '.', '2', '6', '4', 'e', '+', '1', '5']
-- The shortest round-trip precision of `0.1` (`double`) is 1.
#guard shortestPrecision? 17 doubleFormat .tiesToEven ⟨false, 0x1999999999999a, -56⟩ == some 1
#guard shortestPrecision? 17 doubleFormat .tiesToEven ⟨false, 4503599627370496, -52⟩ == some 0
#guard (toCharsFloat 8 doubleFormat ⟨false, 0x1999999999999a, -56⟩ .general 6 .tiesToEven).result == ⟨8, .ok⟩
#guard (toCharsFloat 7 doubleFormat ⟨false, 0x1999999999999a, -56⟩ .general 6 .tiesToEven).result ==
  ⟨8, .valueTooLarge⟩

end CppStd.Text.Part01
