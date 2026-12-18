import CppStd.Core

/-!
# `ratio` — the minimal local model used by the chrono clause

The draft defines `std::ratio` in [ratio] (not part of `CppStd.Core`), so this
file gives the minimal content that [time] relies on: a rational constant
`num / den` in lowest terms with a positive denominator, `ratio_divide`, the
SI prefixes and the derived periods of the convenience typedefs.
-/

namespace CppStd.Time.Part01

/-- [ratio]/1–2: a rational constant with `num` and `den` static data members.
`ratio<N, D>::type` is always the reduced form; `Ratio.norm` constructs it. -/
structure Ratio where
  /-- `ratio::num`. -/
  num : Int
  /-- `ratio::den`. -/
  den : Int
  deriving Repr, DecidableEq, Inhabited

namespace Ratio

/-- `+1` unless `d` is negative, in which case `-1`: the sign moved into `num`. -/
def sign (d : Int) : Int := if d < 0 then -1 else 1

/-- [ratio]/1: `den` is positive and `num`/`den` is in lowest terms. -/
def IsReduced (r : Ratio) : Prop :=
  0 < r.den ∧ Nat.gcd r.num.natAbs r.den.natAbs = 1

/-- [time.duration.general]/3: a tick period is a `ratio` specialization whose
`num` is positive. -/
def IsPeriod (r : Ratio) : Prop := r.IsReduced ∧ 0 < r.num

/-- The reduced form of `n / d` (`ratio<N, D>::type`); the sign is moved to
the numerator. If `d = 0` the result is not a ratio ([ratio] makes that
ill-formed; here it is simply not `IsReduced`). -/
def norm (n d : Int) : Ratio :=
  let s := sign d
  ⟨s * n / Nat.gcd (s * n).natAbs (s * d).natAbs,
    s * d / Nat.gcd (s * n).natAbs (s * d).natAbs⟩

/-- `ratio<1>`; the default `Period` of `duration`. -/
def one : Ratio := ⟨1, 1⟩

instance : OfNat Ratio n := ⟨⟨n, 1⟩⟩

/-- `ratio_divide<R1, R2>` ([ratio.arithmetic]): `R1 / R2`, reduced. -/
def div (a b : Ratio) : Ratio := norm (a.num * b.den) (a.den * b.num)

/-- The greatest common divisor of two tick periods
([time.traits.specializations]/1): gcd of the numerators over the least common
multiple of the denominators. -/
def gcd (a b : Ratio) : Ratio :=
  ⟨Nat.gcd a.num.natAbs b.num.natAbs, Nat.lcm a.den.natAbs b.den.natAbs⟩

theorem one_eq_norm : norm 1 1 = one := by decide

theorem gcd_self (r : Ratio) : r.gcd r = ⟨r.num.natAbs, r.den.natAbs⟩ := by
  simp [gcd, Nat.gcd_self, Nat.lcm_self]

/-! ### The common period needs no division -/

theorem nat_den_dvd_num (n1 n2 d1 d2 : Nat) :
    d1 * Nat.gcd n1 n2 ∣ n1 * Nat.lcm d1 d2 := by
  obtain ⟨k, hk⟩ := Nat.dvd_lcm_left d1 d2
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd n1 n2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_left n1 n2
  rw [← hg] at hm
  refine ⟨m * k, ?_⟩
  rw [hk]
  calc n1 * (d1 * k) = (g * m) * (d1 * k) := by rw [hm]
    _ = d1 * g * (m * k) := by simp [Nat.mul_comm, Nat.mul_left_comm]
  rw [hg]

/-- The integer form of `nat_den_dvd_num`. -/
theorem int_den_dvd_num (n1 n2 d1 d2 : Nat) :
    (d1 : Int) * (Nat.gcd n1 n2 : Int) ∣ (n1 : Int) * (Nat.lcm d1 d2 : Int) := by
  exact_mod_cast nat_den_dvd_num n1 n2 d1 d2

theorem norm_of_dvd {n d : Int} (hd : 0 < d) (h : d ∣ n) : (norm n d).den = 1 := by
  have hs : sign d = 1 := by simp [sign, Int.not_lt.mpr (Int.le_of_lt hd)]
  rw [norm, hs]
  show 1 * d / (Nat.gcd (1 * n).natAbs (1 * d).natAbs : Int) = 1
  rw [Int.one_mul, Int.one_mul]
  have hg : Nat.gcd n.natAbs d.natAbs = d.natAbs :=
    (Nat.gcd_eq_right_iff_dvd (n := n.natAbs) (m := d.natAbs)).mpr (by simpa [Int.natCast_dvd_natCast] using h)
  rw [hg, Int.natAbs_of_nonneg (Int.le_of_lt hd)]
  exact Int.ediv_self (Int.ne_of_gt hd)

/-- `norm k k` is `ratio<1>` for positive `k`. -/
theorem norm_self {k : Int} (hk : 0 < k) : norm k k = one := by
  have hs : sign k = 1 := by simp [sign, Int.not_lt.mpr (Int.le_of_lt hk)]
  unfold norm
  rw [hs]
  simp only [Int.one_mul]
  rw [Nat.gcd_self, Int.natAbs_of_nonneg (Int.le_of_lt hk), Int.ediv_self (Int.ne_of_gt hk)]
  rfl

/-- `ratio_divide<P, P>` is `ratio<1>` for a tick period `P`. -/
theorem div_self (P : Ratio) (hP : P.IsPeriod) : P.div P = one := by
  rw [div, Int.mul_comm P.den P.num]
  exact norm_self (Int.mul_pos hP.2 hP.1.1)

/-- The reduced form of a positive fraction `n / d` divides both `n` and `d`
by the same positive factor. -/
theorem norm_pos_mul {n d : Int} (hn : 0 < n) (hd : 0 < d) :
    ∃ g, 0 < g ∧ (norm n d).num * g = n ∧ (norm n d).den * g = d := by
  have hn' : (n : Int) = n.natAbs := (Int.natAbs_of_nonneg (Int.le_of_lt hn)).symm
  have hd' : (d : Int) = d.natAbs := (Int.natAbs_of_nonneg (Int.le_of_lt hd)).symm
  have hs : sign d = 1 := by simp [sign, Int.not_lt.mpr (Int.le_of_lt hd)]
  have hnabs : 0 < n.natAbs := by
    have := hn; omega
  have hg : 0 < (Nat.gcd n.natAbs d.natAbs : Int) :=
    Int.ofNat_lt.mpr (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Nat.pos_iff_ne_zero.mp hnabs)))
  refine ⟨(Nat.gcd n.natAbs d.natAbs : Int), hg, ?_, ?_⟩
  · simp only [norm, hs, Int.one_mul]
    rw [hn']
    exact Int.ediv_mul_cancel (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
  · simp only [norm, hs, Int.one_mul]
    rw [hd']
    exact Int.ediv_mul_cancel (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))

/-- [time.traits.specializations]/1: the `period` of the common type is the
gcd of `Period1` and `Period2`, and both `duration` arguments convert to it
without a division: `ratio_divide<Period_i, gcd>::den` is `1`. -/
theorem den_div_gcd_eq_one {a b : Ratio} (ha : 0 < a.den) (hna : 0 < a.num) :
    (a.div (a.gcd b)).den = 1 := by
  have hdvd : a.den * (Nat.gcd a.num.natAbs b.num.natAbs : Int) ∣
      a.num * (Nat.lcm a.den.natAbs b.den.natAbs : Int) := by
    have h1 : (a.den : Int) = (a.den.natAbs : Int) := (Int.natAbs_of_nonneg (Int.le_of_lt ha)).symm
    have h2 : (a.num : Int) = (a.num.natAbs : Int) := (Int.natAbs_of_nonneg (Int.le_of_lt hna)).symm
    rw [h1, h2, ← Int.natCast_mul, ← Int.natCast_mul]
    exact int_den_dvd_num _ _ _ _
  rw [div, gcd]
  have hden : 0 < a.den * (Nat.gcd a.num.natAbs b.num.natAbs : Int) := by
    have hn : a.num.natAbs ≠ 0 := by
      simp [Int.natAbs_ne_zero.mpr (Int.ne_of_gt hna)]
    have hg : 0 < Nat.gcd a.num.natAbs b.num.natAbs :=
      Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left hn)
    exact Int.mul_pos ha (by exact_mod_cast hg)
  exact norm_of_dvd hden hdvd

/-! ### SI prefixes and the convenience periods -/

/-- `std::atto` … `std::exa` ([ratio.si.prefix]): powers of ten, `10^e / 1`
(already reduced). -/
def siPrefix (e : Nat) : Ratio := ⟨1, 10 ^ e⟩

/-- `atto`. -/
def atto : Ratio := siPrefix 18
/-- `femto`. -/
def femto : Ratio := siPrefix 15
/-- `pico`. -/
def pico : Ratio := siPrefix 12
/-- `nano`. -/
def nano : Ratio := siPrefix 9
/-- `micro`. -/
def micro : Ratio := siPrefix 6
/-- `milli`. -/
def milli : Ratio := siPrefix 3
/-- `centi`. -/
def centi : Ratio := siPrefix 2
/-- `deci`. -/
def deci : Ratio := siPrefix 1
/-- `deca`. -/
def deca : Ratio := ⟨10, 1⟩
/-- `hecto`. -/
def hecto : Ratio := ⟨100, 1⟩
/-- `kilo`. -/
def kilo : Ratio := ⟨10 ^ 3, 1⟩
/-- `mega`. -/
def mega : Ratio := ⟨10 ^ 6, 1⟩
/-- `giga`. -/
def giga : Ratio := ⟨10 ^ 9, 1⟩
/-- `tera`. -/
def tera : Ratio := ⟨10 ^ 12, 1⟩
/-- `peta`. -/
def peta : Ratio := ⟨10 ^ 15, 1⟩
/-- `exa`. -/
def exa : Ratio := ⟨10 ^ 18, 1⟩

/-- Every SI prefix has a positive numerator and denominator. -/
theorem siPrefix_pos (e : Nat) : (siPrefix e).IsPeriod := by
  have hp : 0 < (10 ^ e : Int) := by exact_mod_cast Nat.pow_pos (a := 10) (by decide)
  exact ⟨⟨hp, Nat.gcd_one_left (10 ^ e)⟩, Int.zero_lt_one⟩

/-- Every SI prefix `atto` … `deci` is a valid tick period. -/
theorem milli_IsPeriod : milli.IsPeriod := siPrefix_pos 3
theorem micro_IsPeriod : micro.IsPeriod := siPrefix_pos 6
theorem nano_IsPeriod : nano.IsPeriod := siPrefix_pos 9

/-- `ratio<60>`: the period of `minutes`. -/
def minute : Ratio := ⟨60, 1⟩
/-- `ratio<3600>`: the period of `hours`. -/
def hour : Ratio := ⟨3600, 1⟩
/-- `ratio<86400>`: the period of `days`. -/
def day : Ratio := ⟨86400, 1⟩
/-- `ratio<604800>`: the period of `weeks` (`ratio<7> * days::period`). -/
def week : Ratio := ⟨7 * 86400, 1⟩
/-- `years::period = ratio<146097, 400> * days::period` = 31 556 952 s. -/
def year : Ratio := ⟨146097 * 216, 1⟩
/-- `months::period = years::period / ratio<12>` = 2 629 746 s. -/
def month : Ratio := ⟨2629746, 1⟩

/-- [time.traits.specializations]/1 note: the common period of `milli` and
`micro` is `micro` and `milli / micro = 1000`. -/
example : (milli.div micro).num = 1000 := by decide
example : (milli.div micro).den = 1 := by decide
example : (micro.div milli).num = 1 := by decide
example : (micro.div milli).den = 1000 := by decide
/-- The convenience typedefs' periods ([time.syn]). -/
example : Ratio.year.num = 31556952 := by decide
example : Ratio.month.num * 12 = Ratio.year.num := by decide
example : Ratio.week.num = 7 * Ratio.day.num := by decide
example : Ratio.year.num * 400 = 146097 * Ratio.day.num := by decide

end Ratio
end CppStd.Time.Part01
