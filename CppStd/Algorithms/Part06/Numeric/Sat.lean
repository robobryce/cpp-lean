/-
  Formalization of [numeric.ops.gcd], [numeric.ops.lcm], [numeric.ops.midpoint],
  [numeric.sat] ([numeric.sat.func], [numeric.sat.cast]) from the C++ draft
  (algorithms.tex, <numeric> synopsis items), in Lean 4 without Mathlib.
-/
import CppStd.Algorithms.Part06.Numeric.Scan

namespace CppStd.Algorithms.Part06

/-! ## Integer types -/

/-- Model of a C++ signed or unsigned integer type: `bits` value bits plus an optional sign bit.
The representable range is `[lo, hi]`; the mathematical value of an object is an `Int`. -/
structure IntegerType where
  /-- number of value bits (excluding the sign bit) -/
  bits : Nat
  /-- whether the type is signed -/
  signed : Bool
  hbits : 1 ≤ bits

/-- [numeric.sat.func]/2, [numeric.sat.cast]/1 `bool` is not an integer type: an integer type has at
least two value bits or a sign bit. -/
def IsIntegerType (T : IntegerType) : Prop := 2 ≤ T.bits ∨ T.signed = true

/-- Lower bound of the representable range. -/
def IntegerType.lo (T : IntegerType) : Int :=
  if T.signed then -(2 : Int) ^ (T.bits - 1) else 0

/-- Upper bound of the representable range. -/
def IntegerType.hi (T : IntegerType) : Int :=
  if T.signed then 2 ^ (T.bits - 1) - 1 else 2 ^ T.bits - 1

/-- The range is nonempty. -/
theorem IntegerType.lo_le_hi (T : IntegerType) : T.lo ≤ T.hi := by
  have hp := Int.pow_pos (show (0:Int) < 2 by decide) (m := T.bits - 1)
  have hp' := Int.pow_pos (show (0:Int) < 2 by decide) (m := T.bits)
  simp only [IntegerType.lo, IntegerType.hi]
  cases T.signed with
  | true => simp; omega
  | false => simp; omega

/-- [numeric.sat]/1 An arithmetic operation is performed as a mathematical operation with
infinite range; a value `x` is representable in `T` when it lies in `T`'s range. -/
def Representable (T : IntegerType) (x : Int) : Prop := T.lo ≤ x ∧ x ≤ T.hi

/-- Absolute value of an integer. -/
def absInt (x : Int) : Int := if 0 ≤ x then x else -x

theorem absInt_of_nonneg {x : Int} (h : 0 ≤ x) : absInt x = x := by
  unfold absInt
  split
  · rfl
  · rename_i h2
    exact absurd h h2

theorem absInt_nonneg : ∀ x : Int, 0 ≤ absInt x := by
  intro x
  unfold absInt
  split
  · rename_i h2
    omega
  · rename_i h2
    omega

theorem absInt_le_self : ∀ x : Int, x ≤ absInt x := by
  intro x
  unfold absInt
  split
  · exact Int.le_refl _
  · rename_i h2
    omega

theorem neg_le_absInt : ∀ x : Int, -x ≤ absInt x := by
  intro x
  unfold absInt
  split
  · rename_i h2
    omega
  · exact Int.le_refl _

theorem absInt_sub (a b : Int) (h : 0 ≤ b - a) : absInt (a - b) = b - a := by
  unfold absInt
  split
  · rename_i h2
    omega
  · rename_i h2
    omega

/-- [numeric.sat] Saturation: clamp a mathematical value to the nearest representable value. -/
def saturate (T : IntegerType) (x : Int) : Int :=
  if x < T.lo then T.lo else if x > T.hi then T.hi else x

theorem saturate_of_mem (T : IntegerType) (x : Int) (h : Representable T x) : saturate T x = x := by
  unfold saturate
  rw [ite_eq_right (by intro hlt; have := h.1; omega), ite_eq_right (by intro hgt; have := h.2; omega)]

theorem saturate_lo (T : IntegerType) (x : Int) (h : x < T.lo) : saturate T x = T.lo := by
  unfold saturate
  rw [ite_eq_left h]

theorem saturate_hi (T : IntegerType) (x : Int) (h : T.hi < x) : saturate T x = T.hi := by
  have hlh := T.lo_le_hi
  unfold saturate
  rw [ite_eq_right (by intro hlt; omega), ite_eq_left h]

/-- [numeric.sat]/1 The result is `x` when representable, otherwise the nearest bound. -/
theorem saturate_spec (T : IntegerType) (x : Int) :
    (Representable T x ∧ saturate T x = x) ∨ (x < T.lo ∧ saturate T x = T.lo) ∨
      (T.hi < x ∧ saturate T x = T.hi) := by
  unfold saturate
  split
  · rename_i h
    exact Or.inr (Or.inl ⟨h, rfl⟩)
  · rename_i h
    split
    · rename_i h2
      exact Or.inr (Or.inr ⟨h2, rfl⟩)
    · rename_i h2
      exact Or.inl ⟨⟨Int.not_lt.mp h, Int.not_lt.mp h2⟩, rfl⟩

/-- [numeric.sat]/1 The saturated value is always representable. -/
theorem saturate_representable (T : IntegerType) (x : Int) : Representable T (saturate T x) := by
  rcases saturate_spec T x with hr | hlo | hhi
  · obtain ⟨h1, h2⟩ := hr; rw [h2]; exact h1
  · obtain ⟨_, h2⟩ := hlo; rw [h2]; exact ⟨Int.le_refl _, T.lo_le_hi⟩
  · obtain ⟨_, h2⟩ := hhi; rw [h2]; exact ⟨T.lo_le_hi, Int.le_refl _⟩


/-- [numeric.sat]/1, [numeric.sat.cast]/2 Among representable values, the saturated value is the one
closest to the mathematical value `x`. -/
theorem saturate_closest (T : IntegerType) (x : Int) (y : Int) (hy : Representable T y) :
    absInt (x - saturate T x) ≤ absInt (x - y) := by
  obtain ⟨hy1, hy2⟩ := hy
  rcases saturate_spec T x with hr | hlo | hhi
  · obtain ⟨_, h2⟩ := hr
    rw [h2, Int.sub_self, absInt_of_nonneg (by decide : (0:Int) ≤ 0)]
    exact absInt_nonneg _
  · obtain ⟨hlt, h2⟩ := hlo
    rw [h2]
    rw [absInt_sub x T.lo (by omega), absInt_sub x y (by omega)]
    omega
  · obtain ⟨hgt, h2⟩ := hhi
    rw [h2]
    rw [absInt_of_nonneg (by omega : 0 ≤ x - T.hi), absInt_of_nonneg (by omega : 0 ≤ x - y)]
    omega

/-! ## [numeric.sat.func] Arithmetic functions -/

/-- [numeric.sat.func] `constexpr T saturating_add(T x, T y) noexcept`. -/
def saturatingAdd (T : IntegerType) (x y : Int) : Int := saturate T (x + y)

/-- [numeric.sat.func] `constexpr T saturating_sub(T x, T y) noexcept`. -/
def saturatingSub (T : IntegerType) (x y : Int) : Int := saturate T (x - y)

/-- [numeric.sat.func] `constexpr T saturating_mul(T x, T y) noexcept`. -/
def saturatingMul (T : IntegerType) (x y : Int) : Int := saturate T (x * y)

/-- [numeric.sat.func] `constexpr T saturating_div(T x, T y) noexcept`. -/
def saturatingDiv (T : IntegerType) (x y : Int) : Int :=
  if T.signed = true ∧ x = T.lo ∧ y = -1 then T.hi else x.tdiv y

/-- [numeric.sat.func]/3 `saturating_add`: the result is `x + y` if representable, otherwise the
nearest bound. -/
theorem saturatingAdd_spec (T : IntegerType) (x y : Int) :
    (Representable T (x + y) ∧ saturatingAdd T x y = x + y) ∨
      (x + y < T.lo ∧ saturatingAdd T x y = T.lo) ∨ (T.hi < x + y ∧ saturatingAdd T x y = T.hi) :=
  saturate_spec T (x + y)

/-- [numeric.sat.func]/3 `saturating_sub`: the result is `x - y` if representable, otherwise the
nearest bound. -/
theorem saturatingSub_spec (T : IntegerType) (x y : Int) :
    (Representable T (x - y) ∧ saturatingSub T x y = x - y) ∨
      (x - y < T.lo ∧ saturatingSub T x y = T.lo) ∨ (T.hi < x - y ∧ saturatingSub T x y = T.hi) :=
  saturate_spec T (x - y)

/-- [numeric.sat.func]/3 `saturating_mul`: the result is `x * y` if representable, otherwise the
nearest bound. -/
theorem saturatingMul_spec (T : IntegerType) (x y : Int) :
    (Representable T (x * y) ∧ saturatingMul T x y = x * y) ∨
      (x * y < T.lo ∧ saturatingMul T x y = T.lo) ∨ (T.hi < x * y ∧ saturatingMul T x y = T.hi) :=
  saturate_spec T (x * y)

/-- [numeric.sat.func]/3 `saturating_div`: if `T` is signed and `x == min && y == -1`, the result
is `max`; otherwise it is `x / y` (truncated toward zero). -/
theorem saturatingDiv_spec (T : IntegerType) (x y : Int) :
    (T.signed = true ∧ x = T.lo ∧ y = -1 ∧ saturatingDiv T x y = T.hi) ∨
      (saturatingDiv T x y = x.tdiv y ∧ ¬(T.signed = true ∧ x = T.lo ∧ y = -1)) := by
  unfold saturatingDiv
  split
  · rename_i h
    exact Or.inl ⟨h.1, h.2.1, h.2.2, rfl⟩
  · rename_i h
    exact Or.inr ⟨rfl, h⟩

/-- [numeric.sat.func]/4 Expects: `y != 0` is `true`. -/
def SaturatingDivPrecondition (_T : IntegerType) (_x y : Int) : Prop := y ≠ 0

/-- [numeric.sat.func]/4 Remarks: a call that violates the precondition is not a core constant
expression; the specification above characterizes the result for every `y`, but the `x / y`
branch is only meaningful under the precondition. -/
theorem saturatingDiv_spec_of_precondition (T : IntegerType) (x y : Int)
    (_hy : SaturatingDivPrecondition T x y) :
    (T.signed = true ∧ x = T.lo ∧ y = -1 ∧ saturatingDiv T x y = T.hi) ∨
      (saturatingDiv T x y = x.tdiv y ∧ ¬(T.signed = true ∧ x = T.lo ∧ y = -1)) :=
  saturatingDiv_spec T x y

/-- [expr.const.core] A call expression is a core constant expression only if its evaluation
does not violate a precondition ([numeric.sat.func]/4). -/
def IsCoreConstantExpr (ok : Bool) : Prop := ok = true

/-- [numeric.sat.func]/4 Remarks: `saturating_div` with `y == 0` violates its precondition, so
such a call is not a core constant expression. -/
def saturatingDivConstexprOK (y : Int) : Bool := decide (y ≠ 0)

theorem saturatingDiv_not_constant (_T : IntegerType) (x : Int) (h : x = 0) :
    ¬ IsCoreConstantExpr (saturatingDivConstexprOK x) := by
  unfold IsCoreConstantExpr saturatingDivConstexprOK
  rw [h]
  simp [Ne]

/-! ## [numeric.sat.cast] Casting -/

/-- [numeric.sat.cast] `constexpr R saturating_cast(T x) noexcept`. -/
def saturatingCast (R : IntegerType) (_T : IntegerType) (x : Int) : Int := saturate R x

/-- [numeric.sat.cast]/2 If `x` is representable as a value of type `R`, the result is `x`;
otherwise the nearest bound of `R`. -/
theorem saturatingCast_spec (R T : IntegerType) (x : Int) :
    (Representable R x ∧ saturatingCast R T x = x) ∨
      (x < R.lo ∧ saturatingCast R T x = R.lo) ∨ (R.hi < x ∧ saturatingCast R T x = R.hi) :=
  saturate_spec R x

theorem saturatingCast_representable (R T : IntegerType) (x : Int) :
    Representable R (saturatingCast R T x) :=
  saturate_representable R x

/-! ## [numeric.ops.gcd] Greatest common divisor -/

/-- [numeric.ops.gcd] `constexpr common_type_t<M, N> gcd(M m, N n)`; the result is a
nonnegative mathematical integer modeled as a `Nat`. -/
def gcd (m n : Int) : Nat := Nat.gcd m.natAbs n.natAbs

/-- [numeric.ops.gcd]/1-2 Mandates and expects: `M`, `N` are integer types other than `bool`, and
`|m|`, `|n|` are representable in the common type. -/
def GcdPreconditions (M N : IntegerType) (m n : Int) : Prop :=
  IsIntegerType M ∧ IsIntegerType N ∧ Representable M m.natAbs ∧ Representable N n.natAbs

/-- [numeric.ops.gcd]/2 Note: these requirements ensure `gcd(m, m) = |m|` is representable. -/
theorem gcd_self (m : Int) : gcd m m = m.natAbs := Nat.gcd_self _

/-- [numeric.ops.gcd]/3 Returns zero when `m` and `n` are both zero. -/
theorem gcd_both_zero : gcd 0 0 = 0 := rfl

/-- [numeric.ops.gcd]/3 Returns zero exactly when both are zero. -/
theorem gcd_eq_zero_iff (m n : Int) : gcd m n = 0 ↔ m = 0 ∧ n = 0 := by
  simp [gcd, Int.natAbs_eq_zero]

theorem gcd_zero_left (n : Int) : gcd 0 n = n.natAbs := Nat.gcd_zero_left _
theorem gcd_zero_right (m : Int) : gcd m 0 = m.natAbs := Nat.gcd_zero_right _

/-- [numeric.ops.gcd]/4 Throws: `gcd` never exits via an exception: viewed as an
exception-propagating function it always returns an ordinary value. -/
def gcdE (m n : Int) : Except Exception Nat := Except.ok (gcd m n)

theorem gcd_noThrow : NoThrow (fun p : Int × Int => gcdE p.1 p.2) := fun _p => ⟨_, rfl⟩

/-- [numeric.ops.gcd]/3 The result divides `|m|`. -/
theorem gcd_dvd_abs_left (m n : Int) : (gcd m n : Int) ∣ m.natAbs :=
  Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m.natAbs n.natAbs)

/-- [numeric.ops.gcd]/3 The result divides `|n|`. -/
theorem gcd_dvd_abs_right (m n : Int) : (gcd m n : Int) ∣ n.natAbs :=
  Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m.natAbs n.natAbs)

/-- [numeric.ops.gcd]/3 The result divides `m`. -/
theorem gcd_dvd_left (m n : Int) : (gcd m n : Int) ∣ m := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact Int.ofNat_dvd_right.mp (gcd_dvd_abs_left m n)

/-- [numeric.ops.gcd]/3 The result divides `n`. -/
theorem gcd_dvd_right (m n : Int) : (gcd m n : Int) ∣ n := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact Int.ofNat_dvd_right.mp (gcd_dvd_abs_right m n)

theorem gcd_comm (m n : Int) : gcd m n = gcd n m := Nat.gcd_comm _ _

/-- [numeric.ops.gcd]/3 Any common divisor of `m` and `n` divides the result. -/
theorem dvd_gcd {k m n : Int} (hk : k ∣ m) (hk2 : k ∣ n) : k ∣ (gcd m n : Int) := by
  unfold gcd
  exact Int.natAbs_dvd_natAbs.mp (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hk) (Int.natAbs_dvd_natAbs.mpr hk2))

/-- [numeric.ops.gcd]/3 The result is the *greatest* common divisor (unless both inputs are zero,
in which case it is zero by /3). -/
theorem gcd_greatest {m n : Int} (hne : m ≠ 0 ∨ n ≠ 0) {k : Int} (hk : k ∣ m) (hk2 : k ∣ n) :
    k ≤ (gcd m n : Int) := by
  have hpos : 0 < gcd m n := by
    unfold gcd
    rcases hne with h | h
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h)
  have hg : k ∣ (Nat.gcd m.natAbs n.natAbs : Int) := dvd_gcd hk hk2
  have hn : k.natAbs ∣ Nat.gcd m.natAbs n.natAbs := Int.natAbs_dvd_natAbs.mpr hg
  have h1 := @Int.le_natAbs k
  have h2 := Int.ofNat_le.mpr (Nat.le_of_dvd hpos hn)
  omega

/-! ## [numeric.ops.lcm] Least common multiple -/

/-- [numeric.ops.lcm] `constexpr common_type_t<M, N> lcm(M m, N n)`; the result is a
nonnegative mathematical integer modeled as a `Nat`. -/
def lcm (m n : Int) : Nat := Nat.lcm m.natAbs n.natAbs

/-- [numeric.ops.lcm]/1-2 Mandates and expects: integer types, `|m|`, `|n|` and the least common
multiple representable in the common type. -/
def LcmPreconditions (M N : IntegerType) (m n : Int) : Prop :=
  IsIntegerType M ∧ IsIntegerType N ∧ Representable M m.natAbs ∧ Representable N n.natAbs ∧
    Representable M (lcm m n : Int)

/-- [numeric.ops.lcm]/4 Throws: `lcm` never exits via an exception. -/
def lcmE (m n : Int) : Except Exception Nat := Except.ok (lcm m n)

theorem lcm_noThrow : NoThrow (fun p : Int × Int => lcmE p.1 p.2) := fun _p => ⟨_, rfl⟩

theorem lcm_zero_left (n : Int) : lcm 0 n = 0 := Nat.lcm_zero_left _
theorem lcm_zero_right (m : Int) : lcm m 0 = 0 := Nat.lcm_zero_right _

/-- [numeric.ops.lcm]/3 Returns zero when either `m` or `n` is zero. -/
theorem lcm_eq_zero_iff (m n : Int) : lcm m n = 0 ↔ m = 0 ∨ n = 0 := by
  simp [lcm, Int.natAbs_eq_zero]

/-- [numeric.ops.lcm]/3 Otherwise the result is positive. -/
theorem lcm_pos {m n : Int} (hm : m ≠ 0) (hn : n ≠ 0) : 0 < lcm m n :=
  Nat.lcm_pos (Int.natAbs_pos.mpr hm) (Int.natAbs_pos.mpr hn)

theorem lcm_comm (m n : Int) : lcm m n = lcm n m := Nat.lcm_comm _ _

/-- [numeric.ops.lcm]/3 The result is a multiple of `|m|`. -/
theorem lcm_dvd_abs_left (m n : Int) : (m.natAbs : Int) ∣ (lcm m n : Int) :=
  Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left m.natAbs n.natAbs)

/-- [numeric.ops.lcm]/3 The result is a multiple of `|n|`. -/
theorem lcm_dvd_abs_right (m n : Int) : (n.natAbs : Int) ∣ (lcm m n : Int) :=
  Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right m.natAbs n.natAbs)

/-- [numeric.ops.lcm]/3 The result is a multiple of `m`. -/
theorem lcm_dvd_left (m n : Int) : m ∣ (lcm m n : Int) := by
  unfold lcm
  exact Int.natAbs_dvd_natAbs.mp (Nat.dvd_lcm_left m.natAbs n.natAbs)

/-- [numeric.ops.lcm]/3 The result is a multiple of `n`. -/
theorem lcm_dvd_right (m n : Int) : n ∣ (lcm m n : Int) := by
  unfold lcm
  exact Int.natAbs_dvd_natAbs.mp (Nat.dvd_lcm_right m.natAbs n.natAbs)

/-- [numeric.ops.lcm]/3 The result is the *least* positive common multiple. -/
theorem lcm_least {m n : Int} {k : Int} (hk : m ∣ k) (hk2 : n ∣ k) : (lcm m n : Int) ∣ k := by
  unfold lcm
  exact Int.ofNat_dvd_left.mpr (Nat.lcm_dvd (Int.natAbs_dvd_natAbs.mpr hk) (Int.natAbs_dvd_natAbs.mpr hk2))

/-- `gcd(m, n) * lcm(m, n) = |m| * |n|`. -/
theorem gcd_mul_lcm (m n : Int) :
    (gcd m n : Int) * (lcm m n : Int) = (m.natAbs : Int) * (n.natAbs : Int) := by
  exact_mod_cast Nat.gcd_mul_lcm _ _

/-! ## [numeric.ops.midpoint] Midpoint -/

/-- [numeric.ops.midpoint]/2 `constexpr T midpoint(T a, T b) noexcept`: half the sum of `a` and
`b`, with the mathematical sum computed without overflow; for an odd sum the result is rounded
towards `a`. Division by `2` truncates towards zero (`Int.tdiv`). -/
def midpoint (a b : Int) : Int := a + (b - a).tdiv 2

theorem midpoint_eq (a b : Int) : midpoint a b = a + (b - a).tdiv 2 := rfl

/-- [numeric.ops.midpoint]/2 If the sum is even the result is exactly half the sum. -/
theorem midpoint_of_even (a b k : Int) (h : a + b = 2 * k) : midpoint a b = k := by
  rcases Int.le_total a b with hab | hab
  · have hd : b - a = 2 * (k - a) := by omega
    rw [midpoint, Int.tdiv_eq_of_eq_mul_right (by decide) hd]
    omega
  · have hd : b - a = 2 * (k - a) := by omega
    rw [midpoint, Int.tdiv_eq_of_eq_mul_right (by decide) hd]
    omega

/-- Truncating division of an odd nonnegative integer by `2`. -/
theorem tdiv_two_of_odd (q : Int) (h : 0 ≤ q) : (2 * q + 1).tdiv 2 = q := by
  have ht := Int.mul_tdiv_add_tmod (2 * q + 1) 2
  have hn := Int.tmod_nonneg 2 (by omega : 0 ≤ 2 * q + 1)
  rcases Int.tmod_two_eq (2 * q + 1) with h1 | h1 | h1
  · omega
  · omega
  · omega

/-- [numeric.ops.midpoint]/2 If the sum is odd, the result is rounded towards `a`: towards the
smaller endpoint when `a ≤ b`. -/
theorem midpoint_of_odd_le (a b k : Int) (hab : a ≤ b) (h : a + b = 2 * k + 1) : midpoint a b = k := by
  have hka : 0 ≤ k - a := by omega
  have hd : b - a = 2 * (k - a) + 1 := by omega
  rw [midpoint, hd, tdiv_two_of_odd (k - a) hka]
  omega

/-- [numeric.ops.midpoint]/2 If the sum is odd and `b ≤ a`, the result is rounded towards `a`,
i.e. towards the larger endpoint. -/
theorem midpoint_of_odd_ge (a b k : Int) (hba : b ≤ a) (h : a + b = 2 * k + 1) : midpoint a b = k + 1 := by
  have hq : 0 ≤ a - k - 1 := by omega
  have hd : a - b = 2 * (a - k - 1) + 1 := by omega
  have hb : b - a = -(a - b) := (Int.neg_sub a b).symm
  rw [midpoint, hb, Int.neg_tdiv, hd, tdiv_two_of_odd (a - k - 1) hq]
  omega

/-- [numeric.ops.midpoint]/3 Remarks: no overflow occurs; the result lies between `a` and `b`
inclusively (here for `a ≤ b`). -/
theorem midpoint_mem_interval_of_le (a b : Int) (h : a ≤ b) : a ≤ midpoint a b ∧ midpoint a b ≤ b := by
  rw [midpoint]
  have h1 := Int.tmod_nonneg 2 (show 0 ≤ b - a by omega)
  have h2 := Int.mul_tdiv_add_tmod (b - a) 2
  have h3 := Int.tmod_lt_of_pos (b - a) (by decide : (0:Int) < 2)
  omega

/-- [numeric.ops.midpoint]/3 Remarks: no overflow occurs; the result lies between `a` and `b`
inclusively (here for `b ≤ a`). -/
theorem midpoint_mem_interval_of_ge (a b : Int) (h : b ≤ a) : b ≤ midpoint a b ∧ midpoint a b ≤ a := by
  rw [midpoint]
  have hb : b - a = -(a - b) := (Int.neg_sub a b).symm
  have h1 := Int.tmod_nonneg 2 (show 0 ≤ a - b by omega)
  have h3 := Int.tmod_lt_of_pos (a - b) (by decide : (0:Int) < 2)
  have h2 := Int.mul_tdiv_add_tmod (b - a) 2
  have ht : (b - a).tmod 2 = -((a - b).tmod 2) := by rw [hb]; exact Int.neg_tmod _ _
  omega

/-- [numeric.ops.midpoint]/6 Expects (pointer overload): `a` and `b` point to elements `i`
and `j` (with `i ≤ j`) of the same array object `x` of `n` elements. -/
def MidpointPtrExpects (i j n : Int) : Prop := 0 ≤ i ∧ i ≤ j ∧ j < n

/-- [structure.specifications]/3: behavior of the pointer overload is defined exactly under
its Expects. -/
def midpointPtrBehavior (i j n : Int) : BehaviorClass :=
  behaviorIf (decide (0 ≤ i ∧ i ≤ j ∧ j < n))

theorem midpointPtrBehavior_defined (i j n : Int) (h : MidpointPtrExpects i j n) :
    midpointPtrBehavior i j n = BehaviorClass.defined :=
  behaviorIf_of_holds (decide_eq_true h)

theorem midpointPtrBehavior_outOfArray (i j n : Int) (h : ¬(0 ≤ i ∧ i ≤ j ∧ j < n)) :
    midpointPtrBehavior i j n = BehaviorClass.undefined :=
  behaviorIf_not (decide_eq_false h)

/-- [numeric.ops.midpoint]/2 The result lies between `a` and `b`. -/
theorem midpoint_le_right (a b : Int) (hab : a ≤ b) : midpoint a b ≤ b := by
  rw [midpoint]
  have h1 := Int.mul_tdiv_add_tmod (b - a) 2
  have h2 := Int.tmod_nonneg 2 (by omega : 0 ≤ b - a)
  have h3 := Int.tmod_lt_of_pos (b - a) (show (0:Int) < 2 by decide)
  omega

theorem midpoint_le_left (a b : Int) (hba : b ≤ a) : midpoint a b ≤ a := by
  rw [midpoint]
  have h1 := Int.mul_tdiv_add_tmod (b - a) 2
  have h2 := Int.lt_tmod_of_pos (b - a) (show (0:Int) < 2 by decide)
  omega

/-- [numeric.ops.midpoint]/2 `midpoint(a, a) = a`. -/
theorem midpoint_self (a : Int) : midpoint a a = a := by
  rw [midpoint]
  simp

/-- [numeric.ops.midpoint] Pointer overload: `constexpr T* midpoint(T* a, T* b)`. -/
def midpointIdx (i j : Int) : Int := i + (j - i).tdiv 2

/-- [numeric.ops.midpoint]/5 Returns a pointer to array element `i + (j - i) / 2`, where the
division truncates towards zero. -/
theorem midpointIdx_spec (i j : Int) : midpointIdx i j = i + (j - i).tdiv 2 := rfl

/-- [numeric.ops.midpoint]/7 Returns under the Expects: a pointer to element `i + (j - i) / 2`
with truncation towards zero, which lies in `[i, j]`. -/
theorem midpointIdx_mem (i j : Int) (h : i ≤ j) : i ≤ midpointIdx i j ∧ midpointIdx i j ≤ j := by
  unfold midpointIdx
  have h1 := Int.tmod_nonneg 2 (show 0 ≤ j - i by omega)
  have h2 := Int.mul_tdiv_add_tmod (j - i) 2
  have h3 := Int.tmod_lt_of_pos (j - i) (by decide : (0:Int) < 2)
  omega


/-! ## Sanity checks -/

#guard gcd 12 18 = 6
#guard gcd 0 0 = 0
#guard gcd (-12 : Int) 18 = 6
#guard lcm 4 6 = 12
#guard lcm 0 5 = 0
#guard midpoint (3 : Int) 5 = 4
#guard midpoint (3 : Int) 4 = 3
#guard midpoint (4 : Int) 3 = 4
#guard midpoint (-3 : Int) 4 = 0
#guard midpoint (3 : Int) (-4) = 0
#guard saturate ⟨8, false, by omega⟩ 300 = 255
#guard saturate ⟨8, false, by omega⟩ 200 = 200
#guard saturate ⟨8, true, by omega⟩ (-200 : Int) = -128
#guard saturatingAdd ⟨8, true, by omega⟩ 100 100 = 127
#guard saturatingMul ⟨8, false, by omega⟩ 16 16 = 255
#guard saturatingDiv ⟨8, true, by omega⟩ (-128 : Int) (-1) = 127
#guard saturatingDiv ⟨8, true, by omega⟩ 7 (-2 : Int) = -3
#guard saturatingCast ⟨8, false, by omega⟩ ⟨16, true, by omega⟩ (-5 : Int) = 0
#guard saturatingCast ⟨8, false, by omega⟩ ⟨16, true, by omega⟩ (1000 : Int) = 255

end CppStd.Algorithms.Part06
