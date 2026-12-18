import CppStd.Core

/-!
# Local model of `std::chrono::duration` and `ratio`

The owning subclauses ([time.duration], [time.duration.cast], [time.traits],
[ratio], [time.traits.specializations]) belong to other units. This file gives
the minimal local definitions that [time.point], [time.clock] and [time.cal]
need, with executable arithmetic on tick counts.

A duration is modelled as an exact integer tick count; floating-point
representations are recognised by `treat_as_floating_point` (which governs
implicit convertibility and the constraints of this unit) but hold integer
counts in the model, so their round-off is not modelled. Arithmetic on counts is
exact: overflow of the representation ([expr]) is not modelled.
-/

namespace CppStd.Time.Part02

/-! ## `ratio` ([ratio.local]) -/

/-- A `ratio<num, den>` ([ratio.cons]): the pair `(num, den)`. `Ratio.Valid`
states `num > 0`, `den > 0` as required for tick periods. -/
structure Ratio where
  /-- `ratio::num`. -/
  num : Nat
  /-- `ratio::den`. -/
  den : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Ratio

/-- The values a `ratio` may take: `num ≥ 0`, `den > 0` ([ratio]/1). For a
tick period, `num > 0` as well ([time.duration.general]/4). -/
def Valid (r : Ratio) : Prop := 0 < r.num ∧ 0 < r.den

instance : DecidablePred Ratio.Valid := fun r => inferInstanceAs (Decidable (0 < r.num ∧ 0 < r.den))

/-- `ratio<n, d>` reduced to lowest terms ([ratio]/3), `d > 0`. -/
def normalize (n d : Nat) (_dpos : 0 < d) : Ratio :=
  let g := Nat.gcd n d
  ⟨n / g, d / g⟩

theorem mk_valid (n d : Nat) (npos : 0 < n) (dpos : 0 < d) : Valid (normalize n d dpos) := by
  simp only [normalize, Valid]
  exact ⟨Nat.div_gcd_pos_of_pos_left d npos, Nat.div_gcd_pos_of_pos_right n dpos⟩

theorem mk_lowest (n d : Nat) (dpos : 0 < d) : Nat.gcd (normalize n d dpos).num (normalize n d dpos).den = 1 :=
  Nat.gcd_div_gcd_div_gcd_of_pos_right dpos

/-- `a / b` as a rational. -/
def value (r : Ratio) : Rat := (r.num : Rat) / r.den

/-- Two ratios denote the same quotient. -/
def Equiv (a b : Ratio) : Prop := a.num * b.den = b.num * a.den

theorem mk_equiv (n d : Nat) (dpos : 0 < d) : Equiv (normalize n d dpos) ⟨n, d⟩ := by
  simp only [normalize, Equiv]
  have hd : d / Nat.gcd n d * Nat.gcd n d = d := Nat.div_mul_cancel (Nat.gcd_dvd_right n d)
  have hn : n / Nat.gcd n d * Nat.gcd n d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n d)
  calc n / Nat.gcd n d * d = n / Nat.gcd n d * (d / Nat.gcd n d * Nat.gcd n d) := by
          congr 1; exact hd.symm
    _ = n / Nat.gcd n d * Nat.gcd n d * (d / Nat.gcd n d) := by
          rw [Nat.mul_left_comm, Nat.mul_comm (d / Nat.gcd n d) (n / Nat.gcd n d * Nat.gcd n d)]
    _ = n * (d / Nat.gcd n d) := by rw [hn]

/-- Multiplication `ratio_multiply<Ratio1, Ratio2>`; the result is not reduced. -/
def mul (a b : Ratio) : Ratio := ⟨a.num * b.num, a.den * b.den⟩

/-- Division `ratio_divide<Ratio1, Ratio2>`: `Ratio1::num * Ratio2::den` over
`Ratio1::den * Ratio2::num`; the result is not reduced. -/
def divide (a b : Ratio) : Ratio := ⟨a.num * b.den, a.den * b.num⟩

theorem divide_valid {a b : Ratio} (ha : Valid a) (hb : Valid b) : Valid (divide a b) := by
  simp only [divide, Valid]; exact ⟨Nat.mul_pos ha.1 hb.2, Nat.mul_pos ha.2 hb.1⟩

theorem mul_valid {a b : Ratio} (ha : Valid a) (hb : Valid b) : Valid (mul a b) := by
  simp only [mul, Valid]; exact ⟨Nat.mul_pos ha.1 hb.1, Nat.mul_pos ha.2 hb.2⟩

/-- The period of `common_type<duration<R1, P1>, duration<R2, P2>>`: `gcd` of
numerators over `lcm` of denominators ([time.traits.specializations]/2). -/
def gcdPeriod (a b : Ratio) : Ratio := ⟨Nat.gcd a.num b.num, Nat.lcm a.den b.den⟩

/-- The common period divides both periods: its numerator divides each
numerator and each denominator divides its denominator, so both durations
convert to it without a division ([time.traits.specializations]/4 note). -/
theorem gcdPeriod_dvd (a b : Ratio) :
    (gcdPeriod a b).num ∣ a.num ∧ (gcdPeriod a b).num ∣ b.num ∧
      a.den ∣ (gcdPeriod a b).den ∧ b.den ∣ (gcdPeriod a b).den :=
  ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _, Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩

theorem gcdPeriod_valid {a b : Ratio} (ha : Valid a) (hb : Valid b) : Valid (gcdPeriod a b) := by
  simp only [gcdPeriod, Valid]
  exact ⟨Nat.gcd_pos_of_pos_left b.num ha.1, Nat.lcm_pos ha.2 hb.2⟩

end Ratio

/-! ## `treat_as_floating_point` ([time.traits.is.fp]) -/

/-- `treat_as_floating_point_v<Rep>`: `true` for floating-point types. -/
def treatAsFloatingPoint (rep : Fundamental) : Bool := rep.isFloatingPoint

/-! ## `duration<Rep, Period>` ([time.duration.general]) -/

/-- The type `chrono::duration<Rep, Period>`. -/
structure DurType where
  /-- `duration::rep`. -/
  rep : Fundamental
  /-- `duration::period`, a valid `ratio`. -/
  period : Ratio
  deriving Repr, DecidableEq

/-- A value of `duration<Rep, Period>`: `rep_`, a count of ticks
([time.duration.general]/2). -/
structure Dur where
  /-- `duration::rep`. -/
  rep : Fundamental
  /-- `duration::period`. -/
  period : Ratio
  /-- `duration::count()`. -/
  count : Int
  deriving Repr, DecidableEq

/-- `==` on `Int` is the decision procedure of `=`. -/
theorem intBeqDecide (a b : Int) : (a == b) = decide (a = b) := by
  by_cases h : a = b
  · simp [h]
  · simp [h]

namespace Dur

/-- The `duration` type of a value. -/
def ty (d : Dur) : DurType := ⟨d.rep, d.period⟩

/-- `duration<Rep, Period>(r)`; `d.count()` is `r` ([time.duration.cons]/2). -/
def ofDurType (T : DurType) (c : Int) : Dur := ⟨T.rep, T.period, c⟩

/-- `duration<Rep, Period>::zero()`. -/
def zero (T : DurType) : Dur := ofDurType T 0

theorem zero_count (T : DurType) : (zero T).count = 0 := rfl

/-- `duration_values<Rep>::min()` / `::max()`: the extreme tick counts the
representation can hold ([time.traits.duration.values]); modelled with the
representation width of `Implementation`. -/
def minCount (I : CppStd.Implementation) (T : DurType) : Int :=
  if I.isSigned T.rep then -(2 ^ (I.width T.rep - 1 : Nat)) else 0

def maxCount (I : CppStd.Implementation) (T : DurType) : Int :=
  if I.isSigned T.rep then 2 ^ (I.width T.rep - 1 : Nat) - 1 else 2 ^ I.width T.rep - 1

/-- `duration::min()`. -/
def min (I : CppStd.Implementation) (T : DurType) : Dur := ofDurType T (minCount I T)
/-- `duration::max()`. -/
def max (I : CppStd.Implementation) (T : DurType) : Dur := ofDurType T (maxCount I T)

theorem min_lt_zero {I : CppStd.Implementation} {T : DurType} (h : I.isSigned T.rep = true) :
    minCount I T < 0 := by
  rw [minCount, if_pos h]
  exact Int.neg_lt_zero_iff.2 (Int.pow_pos (by decide))

/-! ### Arithmetic ([time.duration.arithmetic], [time.duration.nonmember]) -/

/-- `duration::operator+`: `duration(int(rep_)+1)`-style arithmetic on
counts, i.e. addition of tick counts of the same type. -/
def add (a b : Dur) : Dur := ⟨a.rep, a.period, a.count + b.count⟩

/-- `duration::operator-` (unary). -/
def neg (a : Dur) : Dur := ⟨a.rep, a.period, -a.count⟩

/-- `duration::operator-`. -/
def sub (a b : Dur) : Dur := ⟨a.rep, a.period, a.count - b.count⟩

/-- `duration::operator*=` by a rep value. -/
def smul (r : Int) (a : Dur) : Dur := ⟨a.rep, a.period, r * a.count⟩

/-- `duration::operator/=` by a rep value. -/
def sdiv (a : Dur) (r : Int) : Dur := ⟨a.rep, a.period, a.count / r⟩

/-- `duration::operator%=` by a rep value. -/
def smod (a : Dur) (r : Int) : Dur := ⟨a.rep, a.period, a.count % r⟩

/-! ### Conversions ([time.duration.cons], [time.duration.cast]) -/

/-- Whether a duration of type `from` implicitly converts to one of type
`to` ([time.duration.cons]/3): `treat_as_floating_point_v<Rep2>` or the
ratio of periods has denominator 1, so no division is needed. -/
def implicitlyConvertible (src dst : DurType) : Bool :=
  treatAsFloatingPoint dst.rep ||
    ((src.period.num * dst.period.den) % (src.period.den * dst.period.num) == 0)

theorem implicitlyConvertible_noDiv {src dst : DurType} (h : treatAsFloatingPoint dst.rep = false)
    (hc : implicitlyConvertible src dst = true) :
    (src.period.num * dst.period.den) % (src.period.den * dst.period.num) = 0 := by
  simp only [implicitlyConvertible, h, Bool.false_or, beq_iff_eq] at hc
  exact hc

/-- `duration_cast<ToDuration>(d)` ([time.duration.cast]/2): `CF` is
`ratio_divide<Period, ToDuration::period>` and the count is
`count * CF::num / CF::den` computed in the widest representation and converted
to the destination representation (truncation toward zero, [expr.cast]). When
`CF` is `1/1` this is `static_cast<rep>(count)`; the draft's four cases all
compute this one expression. -/
def durCast (to : DurType) (d : Dur) : Dur :=
  ⟨to.rep, to.period, Int.tdiv (d.count * (Ratio.divide d.period to.period).num) (Ratio.divide d.period to.period).den⟩

theorem durCast_count (to : DurType) (d : Dur) :
    (durCast to d).count =
      Int.tdiv (d.count * (d.period.num * to.period.den)) (d.period.den * to.period.num) := rfl

/-- For an exact conversion ratio, truncation toward zero and Euclidean
division agree. -/
theorem tdiv_eq_ediv_of_dvd {a b : Int} (h : b ∣ a) : Int.tdiv a b = a / b := by
  rw [Int.tdiv_eq_ediv, if_pos (Or.inr h), Int.add_zero]

/-- `duration_cast` to the duration's own type is the identity conversion
(`static_cast<Rep>(count)`). -/
theorem durCast_sameType (T : DurType) (c : Int) (h : Ratio.Valid T.period) :
    durCast T (Dur.ofDurType T c) = Dur.ofDurType T c := by
  simp only [durCast, ofDurType, Ratio.divide, Ratio.num, Ratio.den, Dur.mk.injEq, true_and, Int.natCast_mul]
  have h1 := h.1
  have h2 := h.2
  have hn : ((T.period.num : Int) * T.period.den) ≠ 0 :=
    Int.mul_ne_zero (Int.ne_of_gt (Int.ofNat_lt.2 h1)) (Int.ne_of_gt (Int.ofNat_lt.2 h2))
  rw [Int.mul_comm c ((T.period.num : Int) * T.period.den), Int.mul_comm ((T.period.den : Int)) T.period.num]
  rw [tdiv_eq_ediv_of_dvd ⟨c, rfl⟩]
  exact Int.mul_ediv_cancel_left _ hn

/-- `duration_cast` to a value's own type is the identity conversion. -/
theorem durCast_self {d : Dur} (h : Ratio.Valid d.period) : durCast d.ty d = d := by
  obtain ⟨r, p, c⟩ := d
  exact durCast_sameType _ _ h

theorem durCast_ofType {d : Dur} (T : DurType) (hty : d.ty = T) (h : Ratio.Valid d.period) :
    durCast T d = d := by
  subst hty
  exact durCast_self h

/-- `duration_cast` is exact when the conversion ratio is integral: the scaled
count is multiplied and divided by whole factors ([time.duration.cast]/2). -/
theorem durCast_exact {to : DurType} {d : Dur}
    (hd : Ratio.Valid d.period) (ht : Ratio.Valid to.period)
    (h : ((d.period.den : Int) * to.period.num) ∣ (d.count * ((d.period.num : Int) * to.period.den))) :
    (durCast to d).count * ((d.period.den : Int) * to.period.num) =
      d.count * ((d.period.num : Int) * to.period.den) := by
  simp only [durCast, Ratio.divide, Ratio.num, Ratio.den, Int.natCast_mul]
  rw [tdiv_eq_ediv_of_dvd h, Int.ediv_mul_cancel h]

/-- `floor<ToDuration>(d)` ([time.duration.cast]/5): the greatest
`ToDuration` `t` with `t <= d`; the count is the floor of the scaled count. -/
def durFloor (to : DurType) (d : Dur) : Dur :=
  let cf := Ratio.divide d.period to.period
  ⟨to.rep, to.period, Int.fdiv (d.count * cf.num) cf.den⟩

/-- `ceil<ToDuration>(d)` ([time.duration.cast]/7): the least `ToDuration`
`t` with `t >= d`. -/
def durCeil (to : DurType) (d : Dur) : Dur :=
  let cf := Ratio.divide d.period to.period
  ⟨to.rep, to.period, -(Int.fdiv (-(d.count) * cf.num) cf.den)⟩

/-- `round<ToDuration>(d)` ([time.duration.cast]/9): the closest value; ties go
to the even count. -/
def durRound (to : DurType) (d : Dur) : Dur :=
  let cf := Ratio.divide d.period to.period
  let n := d.count * cf.num
  let q := n / cf.den
  let r := n % cf.den
  if 2 * r < cf.den then ⟨to.rep, to.period, q⟩
  else if 2 * r > cf.den then ⟨to.rep, to.period, q + 1⟩
  else if q % 2 = 0 then ⟨to.rep, to.period, q⟩
  else ⟨to.rep, to.period, q + 1⟩

/-! ### Common type ([time.traits.specializations]) -/

/-- `common_type_t<R1, R2>` for representation types ([meta.transformation.traits],
[basic.fundamental]): the same type, else a floating-point type if either is
floating-point, else the widest signed or unsigned integer type. -/
def commonRep (a b : Fundamental) : Fundamental :=
  if a = b then a
  else if a.isFloatingPoint || b.isFloatingPoint then Fundamental.longDouble
  else if a.isSignedInteger || b.isSignedInteger then Fundamental.longLong
  else Fundamental.unsignedLongLong

/-- `common_type_t<duration<R1, P1>, duration<R2, P2>>` is
`duration<common_type_t<R1, R2>, gcd of periods>`. -/
def commonType (a b : DurType) : DurType :=
  ⟨commonRep a.rep b.rep, Ratio.gcdPeriod a.period b.period⟩

/-- `CT(lhs + rhs)`: the sum in the common type, `lhs + rhs` of
[time.duration.nonmember]/1: `common_type_t<Duration1, Duration2>(lhs) += rhs`. -/
def addCT (a b : Dur) : Dur :=
  let T := commonType a.ty b.ty
  add (durCast T a) (durCast T b)

/-- `CT(lhs - rhs)` ([time.duration.nonmember]/3). -/
def subCT (a b : Dur) : Dur :=
  let T := commonType a.ty b.ty
  sub (durCast T a) (durCast T b)

/-- `lhs == rhs` ([time.duration.comparisons]/1):
`common_type_t<Duration1, Duration2>(lhs).count() == ...rhs.count()`. -/
def eqDur (a b : Dur) : Bool := (durCast (commonType a.ty b.ty) a).count == (durCast (commonType a.ty b.ty) b).count

/-- `lhs < rhs` ([time.duration.comparisons]/3). -/
def ltDur (a b : Dur) : Bool :=
  (durCast (commonType a.ty b.ty) a).count < (durCast (commonType a.ty b.ty) b).count

theorem commonType_self (T : DurType) : commonType T T = T := by
  simp only [commonType, commonRep, reduceIte, DurType.mk.injEq, Ratio.gcdPeriod, Ratio.mk.injEq,
    Nat.gcd_self, Nat.lcm_self, and_true, eq_self]


theorem eqDur_refl (a : Dur) : eqDur a a = true := by
  simp [eqDur, commonType_self]

/-- For durations of the same valid type the common type is that type and no
conversion happens. -/
theorem eqDur_sameType {a b : Dur} (h : Ratio.Valid a.period) (hty : a.ty = b.ty) :
    eqDur a b = decide (a.count = b.count) := by
  obtain ⟨r1, p1, c1⟩ := a
  obtain ⟨r2, p2, c2⟩ := b
  simp only [Dur.ty, DurType.mk.injEq] at hty
  have h1 := hty.1
  have h2 := hty.2
  subst h1
  subst h2
  rw [show (⟨r1, p1, c1⟩ : Dur) = Dur.ofDurType ⟨r1, p1⟩ c1 from rfl,
    show (⟨r1, p1, c2⟩ : Dur) = Dur.ofDurType ⟨r1, p1⟩ c2 from rfl]
  have hv : Ratio.Valid (⟨r1, p1⟩ : DurType).period := h
  rw [eqDur, show (Dur.ty (Dur.ofDurType ⟨r1, p1⟩ c1)) = ⟨r1, p1⟩ from rfl, show (Dur.ty (Dur.ofDurType ⟨r1, p1⟩ c2)) = ⟨r1, p1⟩ from rfl]
  rw [commonType_self, durCast_sameType _ _ hv, durCast_sameType _ _ hv]
  exact intBeqDecide c1 c2

theorem ltDur_sameType {a b : Dur} (h : Ratio.Valid a.period) (hty : a.ty = b.ty) :
    ltDur a b = decide (a.count < b.count) := by
  obtain ⟨r1, p1, c1⟩ := a
  obtain ⟨r2, p2, c2⟩ := b
  simp only [Dur.ty, DurType.mk.injEq] at hty
  have h1 := hty.1
  have h2 := hty.2
  subst h1
  subst h2
  rw [show (⟨r1, p1, c1⟩ : Dur) = Dur.ofDurType ⟨r1, p1⟩ c1 from rfl,
    show (⟨r1, p1, c2⟩ : Dur) = Dur.ofDurType ⟨r1, p1⟩ c2 from rfl]
  have hv : Ratio.Valid (⟨r1, p1⟩ : DurType).period := h
  rw [ltDur, show (Dur.ty (Dur.ofDurType ⟨r1, p1⟩ c1)) = ⟨r1, p1⟩ from rfl, show (Dur.ty (Dur.ofDurType ⟨r1, p1⟩ c2)) = ⟨r1, p1⟩ from rfl]
  rw [commonType_self, durCast_sameType _ _ hv, durCast_sameType _ _ hv]

theorem addCT_sameType {a b : Dur} (h : Ratio.Valid a.period) (hty : a.ty = b.ty) :
    addCT a b = add a b := by
  obtain ⟨r1, p1, c1⟩ := a
  obtain ⟨r2, p2, c2⟩ := b
  simp only [Dur.ty, DurType.mk.injEq] at hty
  have h1 := hty.1
  have h2 := hty.2
  subst h1
  subst h2
  rw [show (⟨r1, p1, c1⟩ : Dur) = Dur.ofDurType ⟨r1, p1⟩ c1 from rfl,
    show (⟨r1, p1, c2⟩ : Dur) = Dur.ofDurType ⟨r1, p1⟩ c2 from rfl]
  have hv : Ratio.Valid (⟨r1, p1⟩ : DurType).period := h
  rw [addCT, show (Dur.ty (Dur.ofDurType ⟨r1, p1⟩ c1)) = ⟨r1, p1⟩ from rfl, show (Dur.ty (Dur.ofDurType ⟨r1, p1⟩ c2)) = ⟨r1, p1⟩ from rfl]
  rw [commonType_self, durCast_sameType _ _ hv, durCast_sameType _ _ hv]

theorem subCT_sameType {a b : Dur} (h : Ratio.Valid a.period) (hty : a.ty = b.ty) :
    subCT a b = sub a b := by
  obtain ⟨r1, p1, c1⟩ := a
  obtain ⟨r2, p2, c2⟩ := b
  simp only [Dur.ty, DurType.mk.injEq] at hty
  have h1 := hty.1
  have h2 := hty.2
  subst h1
  subst h2
  rw [show (⟨r1, p1, c1⟩ : Dur) = Dur.ofDurType ⟨r1, p1⟩ c1 from rfl,
    show (⟨r1, p1, c2⟩ : Dur) = Dur.ofDurType ⟨r1, p1⟩ c2 from rfl]
  have hv : Ratio.Valid (⟨r1, p1⟩ : DurType).period := h
  rw [subCT, show (Dur.ty (Dur.ofDurType ⟨r1, p1⟩ c1)) = ⟨r1, p1⟩ from rfl, show (Dur.ty (Dur.ofDurType ⟨r1, p1⟩ c2)) = ⟨r1, p1⟩ from rfl]
  rw [commonType_self, durCast_sameType _ _ hv, durCast_sameType _ _ hv]

/-- `2 ^ n` is positive. -/
theorem two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)

/-- `min()` for a signed representation is at most `max()`. -/
theorem neg_two_pow_le (n : Nat) : -(2 ^ n : Int) ≤ 2 ^ n - 1 := by
  have p := two_pow_pos n
  omega

/-- Adding and subtracting a duration of the same type is the identity. -/
theorem addCT_subCT_sameType {a b : Dur} (h : Ratio.Valid a.period) (hty : a.ty = b.ty) :
    subCT (addCT a b) b = a := by
  have h2 : Ratio.Valid (Dur.add a b).period := h
  rw [addCT_sameType h hty, subCT_sameType h2 (rfl.trans hty : (Dur.add a b).ty = b.ty)]
  simp only [Dur.add, Dur.sub]
  cases a
  cases b
  simp only [Dur.mk.injEq]
  simp

theorem subCT_addCT_sameType {a b : Dur} (h : Ratio.Valid a.period) (hty : a.ty = b.ty) :
    addCT (subCT a b) b = a := by
  have h2 : Ratio.Valid (Dur.sub a b).period := h
  rw [subCT_sameType h hty, addCT_sameType h2 (rfl.trans hty : (Dur.sub a b).ty = b.ty)]
  simp only [Dur.add, Dur.sub]
  cases a
  cases b
  simp only [Dur.mk.injEq]
  simp

/-- Casting to a finer duration type (`To` such that `D` converts to `To`
without truncation) and back to `D` is the identity. -/
theorem durCast_comp_exact {D To : DurType} {d : Dur} (hd : Ratio.Valid d.period)
    (ht : Ratio.Valid To.period) (hD : d.ty = D)
    (h : (D.period.den * To.period.num) ∣ (D.period.num * To.period.den)) :
    durCast D (durCast To d) = d := by
  obtain ⟨Dr, Dp⟩ := D
  simp only [Dur.ty, DurType.mk.injEq] at hD
  have hr : d.rep = Dr := hD.1
  have hp : d.period = Dp := hD.2
  subst hp
  subst hr
  -- `N = d.num * To.den`, `M = d.den * To.num`
  have h' : ((d.period.den : Int) * To.period.num) ∣ ((d.period.num : Int) * To.period.den) := by
    exact_mod_cast h
  obtain ⟨k, hk⟩ := h'
  have hk' : d.count * ((d.period.num : Int) * To.period.den) =
      ((d.period.den : Int) * To.period.num) * (d.count * k) := by
    rw [hk]; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hfirst := durCast_exact hd ht ⟨d.count * k, hk'⟩
  have hN : ((d.period.num * To.period.den : Nat) : Int) ≠ 0 := by
    have a := hd.1
    have b := ht.2
    exact_mod_cast Nat.ne_of_gt (Nat.mul_pos a b)
  have hdvd : ((durCast To d).period.den : Int) * (DurType.mk d.rep d.period).period.num ∣
      (durCast To d).count * (((durCast To d).period.num : Int) * (DurType.mk d.rep d.period).period.den) := by
    refine ⟨d.count, ?_⟩
    simp only [durCast] at *
    push_cast at hfirst ⊢
    rw [Int.mul_comm ((To.period.num : Int)) d.period.den, hfirst]
    simp only [Int.mul_left_comm, Int.mul_comm]
  have hsecond : (durCast (DurType.mk d.rep d.period) (durCast To d)).count *
      ((To.period.den : Int) * d.period.num) =
      (durCast To d).count * ((To.period.num : Int) * d.period.den) :=
    durCast_exact (to := DurType.mk d.rep d.period) (d := durCast To d) ht hd hdvd
  push_cast at hfirst hsecond
  rw [Int.mul_comm ((To.period.den : Int)) d.period.num, Int.mul_comm ((To.period.num : Int)) d.period.den]
    at hsecond
  have hcount : (durCast (DurType.mk d.rep d.period) (durCast To d)).count = d.count := by
    apply Int.eq_of_mul_eq_mul_left hN
    push_cast at ⊢
    calc ((d.period.num : Int) * To.period.den) * (durCast (DurType.mk d.rep d.period) (durCast To d)).count
        = (durCast (DurType.mk d.rep d.period) (durCast To d)).count * ((d.period.num : Int) * To.period.den) :=
          Int.mul_comm _ _
      _ = (durCast To d).count * ((d.period.den : Int) * To.period.num) := hsecond
      _ = d.count * ((d.period.num : Int) * To.period.den) := hfirst
      _ = ((d.period.num : Int) * To.period.den) * d.count := Int.mul_comm _ _
  show (⟨d.rep, d.period, (durCast (DurType.mk d.rep d.period) (durCast To d)).count⟩ : Dur) = d
  rw [hcount]

end Dur

/-! ## Convenience duration types of the synopsis ([time.syn]) -/

namespace DurType

/-- `nanoseconds`. -/
def nanoseconds : DurType := ⟨.longLong, ⟨1, 1_000_000_000⟩⟩
/-- `microseconds`. -/
def microseconds : DurType := ⟨.longLong, ⟨1, 1_000_000⟩⟩
/-- `milliseconds`. -/
def milliseconds : DurType := ⟨.longLong, ⟨1, 1000⟩⟩
/-- `seconds`. -/
def seconds : DurType := ⟨.longLong, ⟨1, 1⟩⟩
/-- `minutes`. -/
def minutes : DurType := ⟨.longLong, ⟨60, 1⟩⟩
/-- `hours`. -/
def hours : DurType := ⟨.longLong, ⟨3600, 1⟩⟩
/-- `days`. -/
def days : DurType := ⟨.int, ⟨86_400, 1⟩⟩
/-- `weeks`. -/
def weeks : DurType := ⟨.int, ⟨604_800, 1⟩⟩
/-- `months`. -/
def months : DurType := ⟨.int, ⟨2_629_746, 1⟩⟩
/-- `years`. -/
def years : DurType := ⟨.int, ⟨31_556_952, 1⟩⟩

theorem seconds_valid : Ratio.Valid seconds.period := by decide
theorem days_valid : Ratio.Valid days.period := by decide

end DurType

/-- `seconds{...}`, `days{...}` etc. for a tick count. -/
def Dur.seconds (c : Int) : Dur := Dur.ofDurType DurType.seconds c
def Dur.milliseconds (c : Int) : Dur := Dur.ofDurType DurType.milliseconds c
def Dur.minutes (c : Int) : Dur := Dur.ofDurType DurType.minutes c
def Dur.hours (c : Int) : Dur := Dur.ofDurType DurType.hours c
def Dur.days (c : Int) : Dur := Dur.ofDurType DurType.days c
def Dur.weeks (c : Int) : Dur := Dur.ofDurType DurType.weeks c
def Dur.months (c : Int) : Dur := Dur.ofDurType DurType.months c
def Dur.years (c : Int) : Dur := Dur.ofDurType DurType.years c

end CppStd.Time.Part02
