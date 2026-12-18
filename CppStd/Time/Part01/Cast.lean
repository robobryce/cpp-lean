import CppStd.Core
import CppStd.Time.Part01.Specializations

/-!
# [time.duration.cast] — `duration_cast`, `floor`, `ceil`, `round`
-/

namespace CppStd.Time.Part01

/-! ### Generic `duration_cast` -/

/-- The conversions `duration_cast` performs ([time.duration.cast]/2): the
common representation `CR = common_type_t<ToDuration::rep, Rep, intmax_t>`,
which is arithmetic, `static_cast<CR>(d.count())`, and the final
`static_cast<typename ToDuration::rep>` of the result. -/
structure CastOps (R : Type) [Arith R] (R2 : Type) [Arith R2] where
  /-- `CR`: the widest representation. -/
  CR : Type
  /-- `CR` is an arithmetic type. -/
  arith : Arith CR
  /-- `static_cast<CR>(count)`. -/
  toCR : R → CR
  /-- `static_cast<typename ToDuration::rep>(…)`. -/
  fromCR : CR → R2

/-- `duration_cast` between two `duration`s with representation `int`. -/
def CastOps.idInt : CastOps Int Int := ⟨Int, inferInstance, id, id⟩

variable {R : Type} [Arith R] {R2 : Type} [Arith R2]

/-- [time.duration.cast]/2, last bullet: the general computation
`static_cast<ToRep>(static_cast<CR>(count) * CF::num / CF::den)`. -/
def Duration.castCount (o : CastOps R R2) (c : R) (cf : Ratio) : R2 :=
  o.fromCR (o.arith.div (o.arith.mul (o.toCR c) (o.arith.ofInt cf.num)) (o.arith.ofInt cf.den))

/-- [time.duration.cast]/2 `Returns`, with the draft's four cases: no
multiplication or division when `CF::num` or `CF::den` is `1`. -/
def Duration.castCountCases (o : CastOps R R2) (c : R) (cf : Ratio) : R2 :=
  if cf.num = 1 then
    if cf.den = 1 then o.fromCR (o.toCR c)
    else o.fromCR (o.arith.div (o.toCR c) (o.arith.ofInt cf.den))
  else if cf.den = 1 then o.fromCR (o.arith.mul (o.toCR c) (o.arith.ofInt cf.num))
  else Duration.castCount o c cf

/-- The four cases all agree with the general formula: the avoided
multiplications and divisions are by `1`. -/
theorem Duration.castCountCases_eq (o : CastOps R R2) (c : R) (cf : Ratio) :
    Duration.castCountCases o c cf = Duration.castCount o c cf := by
  unfold Duration.castCountCases Duration.castCount
  split
  · next hnum =>
    split
    · next hden => rw [hnum, hden]; simp [o.arith.mul_one, o.arith.div_one]
    · rw [hnum]; simp [o.arith.mul_one]
  · split
    · next hden => rw [hden]; simp [o.arith.div_one]
    · rfl

/-- [time.duration.cast]/1, /4, /6, /8 `Constraints`: `ToDuration` is a
specialization of `duration`. -/
def castConstraint (tr : TypeTraits T) (To : T) : Prop := tr.isDuration To = true

/-- [time.duration.cast]/1: `duration_cast<ToDuration>(d)` with
`CF = ratio_divide<Period, ToDuration::period>`. -/
def Duration.cast (o : CastOps R R2) (d : Duration R P) (P2 : Ratio) : Duration R2 P2 :=
  ⟨Duration.castCount o d.rep (P.div P2)⟩

/-- [time.duration.cast]/2 note: `duration_cast` uses only `static_cast`s and
computes in the widest representation `CR`, converting to the destination
representation only at the final step. -/
theorem Duration.cast_rep (o : CastOps R R2) (d : Duration R P) (P2 : Ratio) :
    (Duration.cast o d P2).rep =
      o.fromCR (o.arith.div (o.arith.mul (o.toCR d.rep) (o.arith.ofInt (P.div P2).num))
        (o.arith.ofInt (P.div P2).den)) := rfl

/-- Casting a duration to its own period does no arithmetic: `CF = 1/1`, so
only the two `static_cast`s remain. -/
theorem Duration.cast_self (o : CastOps R R2) (d : Duration R P) (hP : P.IsPeriod) :
    (Duration.cast o d P).rep = o.fromCR (o.toCR d.rep) := by
  rw [Duration.cast, Duration.castCount, Ratio.div_self P hP]
  simp [o.arith.mul_one, o.arith.div_one, Ratio.one]

/-! ### Integer `duration_cast` and comparison in a common period -/

/-- `duration_cast` with representation `int`: `count * CF::num / CF::den`
with C++ integer division (truncation towards zero, [expr.mul]). -/
def Duration.castInt (d : Duration Int P) (P2 : Ratio) : Duration Int P2 :=
  Duration.cast CastOps.idInt d P2

theorem Duration.castInt_rep (d : Duration Int P) (P2 : Ratio) :
    (Duration.castInt d P2).rep = (d.rep * (P.div P2).num).tdiv (P.div P2).den := rfl

/-- `x <= y` for `x : Duration int Pa` and `y : Duration int Pb`: comparison
of the elapsed seconds `x.rep * Pa` and `y.rep * Pb`. -/
def Duration.leI (x : Duration Int Pa) (y : Duration Int Pb) : Prop :=
  x.rep * Pa.num * Pb.den ≤ y.rep * Pb.num * Pa.den

/-- `x < y` for durations with (possibly different) periods, representation
`int`. -/
def Duration.ltI (x : Duration Int Pa) (y : Duration Int Pb) : Prop :=
  x.rep * Pa.num * Pb.den < y.rep * Pb.num * Pa.den

instance : Decidable (Duration.leI x y) := by unfold Duration.leI; infer_instance
instance : Decidable (Duration.ltI x y) := by unfold Duration.ltI; infer_instance

/-- Comparison in terms of the conversion factor `Pa / Pb` (reduced, so its
denominator is positive): `x.rep * num <= y.rep * den`. -/
theorem Duration.leI_iff (x : Duration Int Pa) (y : Duration Int Pb) (hPa : Pa.IsPeriod)
    (hPb : Pb.IsPeriod) :
    Duration.leI x y ↔ x.rep * (Pa.div Pb).num ≤ y.rep * (Pa.div Pb).den := by
  obtain ⟨g, hg, hnum, hden⟩ := Ratio.norm_pos_mul (Int.mul_pos hPa.2 hPb.1.1)
    (Int.mul_pos hPa.1.1 hPb.2)
  unfold Ratio.div
  rw [← Int.mul_le_mul_right hg, Int.mul_assoc, Int.mul_assoc, hnum, hden]
  simp only [Duration.leI]
  simp [Int.mul_comm, Int.mul_left_comm]

/-- Comparison in terms of the reciprocal conversion factor `Pb / Pa`:
`x.rep * den <= y.rep * num`. -/
theorem Duration.leI_iff' (x : Duration Int Pa) (y : Duration Int Pb) (hPa : Pa.IsPeriod)
    (hPb : Pb.IsPeriod) :
    Duration.leI x y ↔ x.rep * (Pb.div Pa).den ≤ y.rep * (Pb.div Pa).num := by
  obtain ⟨g, hg, hnum, hden⟩ := Ratio.norm_pos_mul (Int.mul_pos hPb.2 hPa.1.1)
    (Int.mul_pos hPb.1.1 hPa.2)
  unfold Ratio.div
  rw [← Int.mul_le_mul_right hg, Int.mul_assoc, Int.mul_assoc, hnum, hden]
  simp only [Duration.leI]
  simp [Int.mul_comm, Int.mul_left_comm]

/-- `<=` on durations is transitive. -/
theorem Duration.leI_trans {x : Duration Int Pa} {y : Duration Int Pb} {z : Duration Int Pc}
    (hPa : Pa.IsPeriod) (hPb : Pb.IsPeriod) (hPc : Pc.IsPeriod)
    (hxy : Duration.leI x y) (hyz : Duration.leI y z) :
    Duration.leI x z := by
  simp only [Duration.leI] at hxy hyz ⊢
  have hfa : 0 < (Pc.num : Int) * Pc.den * Pa.num :=
    Int.mul_pos (Int.mul_pos hPc.2 hPc.1.1) hPa.2
  have hfb : 0 < (Pa.num : Int) * Pa.den * Pc.num :=
    Int.mul_pos (Int.mul_pos hPa.2 hPa.1.1) hPc.2
  have hk : 0 < (Pb.den : Int) * Pc.num * Pa.num :=
    Int.mul_pos (Int.mul_pos hPb.1.1 hPc.2) hPa.2
  have h1 : (x.rep * (Pa.num : Int) * Pb.den) * ((Pc.num : Int) * Pc.den * Pa.num) ≤
      (y.rep * (Pb.num : Int) * Pa.den) * ((Pc.num : Int) * Pc.den * Pa.num) :=
    (Int.mul_le_mul_right hfa).mpr hxy
  have h2 : (y.rep * (Pb.num : Int) * Pc.den) * ((Pa.num : Int) * Pa.den * Pc.num) ≤
      (z.rep * (Pc.num : Int) * Pb.den) * ((Pa.num : Int) * Pa.den * Pc.num) :=
    (Int.mul_le_mul_right hfb).mpr hyz
  have e1 : (x.rep * (Pa.num : Int) * Pc.den) * ((Pb.den : Int) * Pc.num * Pa.num) =
      (x.rep * (Pa.num : Int) * Pb.den) * ((Pc.num : Int) * Pc.den * Pa.num) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e2 : (y.rep * (Pb.num : Int) * Pa.den) * ((Pc.num : Int) * Pc.den * Pa.num) =
      (y.rep * (Pb.num : Int) * Pc.den) * ((Pa.num : Int) * Pa.den * Pc.num) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e3 : (z.rep * (Pc.num : Int) * Pb.den) * ((Pa.num : Int) * Pa.den * Pc.num) =
      (z.rep * (Pc.num : Int) * Pa.den) * ((Pb.den : Int) * Pc.num * Pa.num) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  rw [← e1, e2] at h1
  rw [e3] at h2
  have h12 := Int.le_trans h1 h2
  rw [Int.mul_le_mul_right hk] at h12
  exact h12

/-- `x < y` iff `y <= x` fails: the order on durations is total. -/
theorem Duration.ltI_iff_not_leI (x : Duration Int Pa) (y : Duration Int Pb) :
    Duration.ltI x y ↔ ¬Duration.leI y x := by
  simp only [Duration.ltI, Duration.leI]
  constructor
  · intro h hle; exact absurd hle (by omega)
  · intro h; omega

/-- Comparison of durations with equal periods is comparison of counts. -/
theorem Duration.leI_same (x y : Duration Int Pa) (hPa : Pa.IsPeriod) :
    Duration.leI x y ↔ x.rep ≤ y.rep := by
  simp only [Duration.leI]
  rw [Int.mul_assoc, Int.mul_assoc]
  exact Int.mul_le_mul_right (Int.mul_pos hPa.2 hPa.1.1)

/-- The denominator and numerator of `ratio_divide<Period, P2>` are positive
when both are tick periods. -/
theorem Duration.div_den_pos (P P2 : Ratio) (hP : P.IsPeriod) (hP2 : P2.IsPeriod) :
    0 < (P.div P2).den := by
  obtain ⟨g, hg, _, hden⟩ := Ratio.norm_pos_mul (Int.mul_pos hP.2 hP2.1.1)
    (Int.mul_pos hP.1.1 hP2.2)
  have h : 0 < P.den * P2.num := Int.mul_pos hP.1.1 hP2.2
  rw [← hden] at h
  show (0 : Int) < (Ratio.norm (P.num * P2.den) (P.den * P2.num)).den
  exact Int.pos_of_mul_pos_left h hg

theorem Duration.div_num_pos (P P2 : Ratio) (hP : P.IsPeriod) (hP2 : P2.IsPeriod) :
    0 < (P.div P2).num := by
  obtain ⟨g, hg, hnum, _⟩ := Ratio.norm_pos_mul (Int.mul_pos hP.2 hP2.1.1)
    (Int.mul_pos hP.1.1 hP2.2)
  have h : 0 < P.num * P2.den := Int.mul_pos hP.2 hP2.1.1
  rw [← hnum] at h
  show (0 : Int) < (Ratio.norm (P.num * P2.den) (P.den * P2.num)).num
  exact Int.pos_of_mul_pos_left h hg

/-! ### Integer division facts -/

/-- With a positive divisor, C++ `/` (truncation towards zero) is floor
division plus one exactly when the dividend is negative and the division is
inexact. -/
theorem Int.tdiv_eq_fdiv_pos_den (a : Int) {den : Int} (hd : 0 < den) :
    a.tdiv den = a.fdiv den + (if den ∣ a ∨ 0 ≤ a then 0 else 1) := by
  rw [Int.tdiv_eq_fdiv]
  by_cases h : den ∣ a
  · simp [h]
  · have hdle : 0 ≤ den := Int.le_of_lt hd
    simp only [h, ite_false, hdle, ite_true, Int.sign_eq_one_iff_pos.mpr hd, false_or]

/-- Floor division: `den * q <= a < den * (q + 1)`. -/
theorem Int.fdiv_bounds (a : Int) {den : Int} (hd : 0 < den) :
    den * a.fdiv den ≤ a ∧ a < den * (a.fdiv den + 1) := by
  have h := Int.fmod_add_mul_fdiv a den
  have h1 := Int.fmod_nonneg_of_pos a hd
  have h2 := Int.fmod_lt_of_pos a hd
  rw [Int.mul_add, Int.mul_one]
  omega

/-- `0 <= a.fmod den < den`. -/
theorem Int.fmod_bounds (a : Int) {den : Int} (hd : 0 < den) :
    0 ≤ a.fmod den ∧ a.fmod den < den :=
  ⟨Int.fmod_nonneg_of_pos a hd, Int.fmod_lt_of_pos a hd⟩

/-- `a.fmod den = 0` exactly when `den` divides `a`. -/
theorem Int.fmod_eq_zero_iff_dvd (a den : Int) : a.fmod den = 0 ↔ den ∣ a :=
  (Int.dvd_iff_fmod_eq_zero).symm

theorem Int.tdiv_eq_fdiv_of_nonneg_or_dvd (a : Int) {den : Int} (hd : 0 < den)
    (h : den ∣ a ∨ 0 ≤ a) : a.tdiv den = a.fdiv den := by
  rw [Int.tdiv_eq_fdiv_pos_den a hd]
  simp only [h, ite_true, Int.add_zero]

theorem Int.tdiv_eq_fdiv_add_one (a : Int) {den : Int} (hd : 0 < den)
    (h : ¬(den ∣ a ∨ 0 ≤ a)) : a.tdiv den = a.fdiv den + 1 := by
  rw [Int.tdiv_eq_fdiv_pos_den a hd]
  simp only [h, ite_false]

/-- The truncated quotient is too large exactly for negative inexact divisions. -/
theorem Int.lt_tdiv_iff (a : Int) {den : Int} (hd : 0 < den) :
    a < den * a.tdiv den ↔ ¬(den ∣ a ∨ 0 ≤ a) := by
  obtain ⟨h1, h2⟩ := Int.fdiv_bounds a hd
  have hf := Int.fmod_add_mul_fdiv a den
  have hm := Int.fmod_bounds a hd
  rw [Int.mul_add, Int.mul_one] at h2
  by_cases h : den ∣ a ∨ 0 ≤ a
  · rw [Int.tdiv_eq_fdiv_of_nonneg_or_dvd a hd h]
    exact ⟨fun hc => by omega, fun hc => by omega⟩
  · rw [Int.tdiv_eq_fdiv_add_one a hd h, Int.mul_add, Int.mul_one]
    exact ⟨fun _ => h, fun _ => by omega⟩

/-- The truncated quotient is too small exactly when the division is inexact
and the dividend is nonnegative. -/
theorem Int.lt_of_tdiv_iff (a : Int) {den : Int} (hd : 0 < den) :
    den * a.tdiv den < a ↔ (¬den ∣ a ∧ 0 ≤ a) := by
  obtain ⟨h1, h2⟩ := Int.fdiv_bounds a hd
  have hf := Int.fmod_add_mul_fdiv a den
  have hm := Int.fmod_bounds a hd
  rw [Int.mul_add, Int.mul_one] at h2
  by_cases h : den ∣ a ∨ 0 ≤ a
  · rw [Int.tdiv_eq_fdiv_of_nonneg_or_dvd a hd h]
    constructor
    · intro hc
      refine ⟨fun hdvd => ?_, ?_⟩
      · have hm0 : a.fmod den = 0 := (Int.fmod_eq_zero_iff_dvd a den).mpr hdvd
        omega
      · rcases h with h | h
        · have hm0 : a.fmod den = 0 := (Int.fmod_eq_zero_iff_dvd a den).mpr h
          omega
        · exact h
    · rintro ⟨h1, h2⟩
      have hm0 : a.fmod den ≠ 0 := fun e => h1 ((Int.fmod_eq_zero_iff_dvd a den).mp e)
      omega
  · rw [Int.tdiv_eq_fdiv_add_one a hd h, Int.mul_add, Int.mul_one]
    constructor
    · intro hc; omega
    · rintro ⟨h1, h2⟩; exact absurd (Or.inr h2) h

/-- Ceiling division `-((-a) fdiv den)`: the least `q` with `a <= den * q`. -/
def Int.cdivI (a den : Int) : Int := -((-a).fdiv den)

theorem Int.cdiv_bounds (a : Int) {den : Int} (hd : 0 < den) :
    a ≤ den * Int.cdivI a den ∧ den * (Int.cdivI a den - 1) < a := by
  obtain ⟨h1, h2⟩ := Int.fdiv_bounds (-a) hd
  rw [Int.mul_add, Int.mul_one] at h2
  simp only [Int.cdivI]
  rw [Int.mul_neg, Int.mul_sub, Int.mul_one, Int.mul_neg]
  omega

/-- Uniqueness of the floor: the integer `q` with `den * q <= a < den * (q+1)`. -/
theorem Int.fdiv_unique (a den q e : Int) (hd : 0 < den)
    (hq : den * q ≤ a ∧ a < den * (q + 1)) (he : den * e ≤ a ∧ a < den * (e + 1)) : q = e := by
  rw [Int.mul_add, Int.mul_one] at hq he
  have hq1 : den * (q - 1) < den * e := by rw [Int.mul_sub, Int.mul_one]; omega
  have he1 : den * (e - 1) < den * q := by rw [Int.mul_sub, Int.mul_one]; omega
  rw [Int.mul_lt_mul_left hd] at hq1 he1
  omega

/-- Uniqueness of the ceiling: the integer `q` with `den * (q-1) < a <= den * q`. -/
theorem Int.cdiv_unique (a den q e : Int) (hd : 0 < den)
    (hq : a ≤ den * q ∧ den * (q - 1) < a) (he : a ≤ den * e ∧ den * (e - 1) < a) : q = e := by
  rw [Int.mul_sub, Int.mul_one] at hq he
  have hq1 : den * (q - 1) < den * e := by rw [Int.mul_sub, Int.mul_one]; omega
  have he1 : den * (e - 1) < den * q := by rw [Int.mul_sub, Int.mul_one]; omega
  rw [Int.mul_lt_mul_left hd] at hq1 he1
  omega

/-! ### `floor` -/

/-- [time.duration.cast]/5 `Returns`: `floor<ToDuration>(d)` is the greatest
`ToDuration` not greater than `d`: the truncated cast, minus
one tick when that is greater than `d`. -/
def Duration.floorInt (d : Duration Int P) (P2 : Ratio) : Duration Int P2 :=
  if Duration.ltI d (Duration.castInt d P2) then
    ⟨(Duration.castInt d P2).rep - 1⟩
  else Duration.castInt d P2

/-- [time.duration.cast]/4 `Returns`: the greatest `ToDuration` `t` with
`t <= d` is the floor division of the exact tick count. -/
theorem Duration.floorInt_rep (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) :
    (Duration.floorInt d P2).rep = (d.rep * (P.div P2).num).fdiv (P.div P2).den := by
  have hd : 0 < (P.div P2).den := Duration.div_den_pos P P2 hP hP2
  have hcond : Duration.ltI d (Duration.castInt d P2) ↔
      d.rep * (P.div P2).num < (P.div P2).den * (d.rep * (P.div P2).num).tdiv (P.div P2).den := by
    rw [Duration.ltI_iff_not_leI, Duration.leI_iff' _ _ hP2 hP, Duration.castInt_rep,
      Int.mul_comm _ (P.div P2).den]
    omega
  unfold Duration.floorInt
  simp only [hcond, Int.lt_tdiv_iff _ hd]
  split
  · next h =>
    show (Duration.castInt d P2).rep - 1 = _
    rw [Duration.castInt_rep, Int.tdiv_eq_fdiv_add_one _ hd h]
    omega
  · next h =>
    show (Duration.castInt d P2).rep = _
    rw [Duration.castInt_rep, Int.tdiv_eq_fdiv_of_nonneg_or_dvd _ hd (Classical.byContradiction h)]

/-- `floor` is never greater than its argument. -/
theorem Duration.floorInt_le (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) : Duration.leI (Duration.floorInt d P2) d := by
  rw [Duration.leI_iff' _ _ hP2 hP, Duration.floorInt_rep d P2 hP hP2]
  have hd : 0 < (P.div P2).den := Duration.div_den_pos P P2 hP hP2
  obtain ⟨h1, _⟩ := Int.fdiv_bounds (d.rep * (P.div P2).num) hd
  rw [Int.mul_comm]
  exact h1

/-- `floor` is the greatest `ToDuration` not greater than `d`
([time.duration.cast]/5 `Returns`). -/
theorem Duration.floorInt_greatest (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) (t : Duration Int P2) (h : Duration.leI t d) :
    Duration.leI t (Duration.floorInt d P2) := by
  rw [Duration.leI_iff' _ _ hP2 hP] at h
  rw [Duration.leI_same t _ hP2, Duration.floorInt_rep d P2 hP hP2]
  have hd : 0 < (P.div P2).den := Duration.div_den_pos P P2 hP hP2
  obtain ⟨h1, h2⟩ := Int.fdiv_bounds (d.rep * (P.div P2).num) hd
  rw [Int.mul_add, Int.mul_one] at h2
  have hlt : t.rep * (P.div P2).den <
      ((d.rep * (P.div P2).num).fdiv (P.div P2).den + 1) * (P.div P2).den := by
    rw [Int.add_mul, Int.one_mul, Int.mul_comm ((d.rep * (P.div P2).num).fdiv (P.div P2).den) (P.div P2).den]
    omega
  have := (Int.mul_lt_mul_right hd).mp hlt
  omega

/-- Every `ToDuration` not greater than `d` is at most `floor<ToDuration>(d)`;
in particular the floor itself is not greater than `d`. -/
theorem Duration.floorInt_iff (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) (t : Duration Int P2) :
    Duration.leI t d ↔ Duration.leI t (Duration.floorInt d P2) :=
  ⟨Duration.floorInt_greatest d P2 hP hP2 t,
   fun h => Duration.leI_trans hP2 hP2 hP h (Duration.floorInt_le d P2 hP hP2)⟩

/-! ### `ceil` -/

/-- [time.duration.cast]/7 `Returns`: `ceil<ToDuration>(d)` is the least
`ToDuration` not less than `d`: the truncated cast, plus one
tick when that is less than `d`. -/
def Duration.ceilInt (d : Duration Int P) (P2 : Ratio) : Duration Int P2 :=
  if Duration.ltI (Duration.castInt d P2) d then
    ⟨(Duration.castInt d P2).rep + 1⟩
  else Duration.castInt d P2

/-- [time.duration.cast]/5 `Returns`: the least `ToDuration` `t` with `t >= d`
is the ceiling division of the exact tick count. -/
theorem Duration.ceilInt_rep (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) :
    (Duration.ceilInt d P2).rep = Int.cdivI (d.rep * (P.div P2).num) (P.div P2).den := by
  have hd : 0 < (P.div P2).den := Duration.div_den_pos P P2 hP hP2
  have hcond : Duration.ltI (Duration.castInt d P2) d ↔
      (P.div P2).den * (d.rep * (P.div P2).num).tdiv (P.div P2).den < d.rep * (P.div P2).num := by
    rw [Duration.ltI_iff_not_leI, Duration.leI_iff _ _ hP hP2, Duration.castInt_rep,
      Int.mul_comm (P.div P2).den _]
    omega
  obtain ⟨h1, h2⟩ := Int.fdiv_bounds (d.rep * (P.div P2).num) hd
  have hf := Int.fmod_add_mul_fdiv (d.rep * (P.div P2).num) (P.div P2).den
  have hm := Int.fmod_bounds (d.rep * (P.div P2).num) hd
  rw [Int.mul_add, Int.mul_one] at h2
  generalize hmgen : (d.rep * (P.div P2).num).fmod (P.div P2).den = m at hf hm
  have hdvd_iff : (P.div P2).den ∣ d.rep * (P.div P2).num ↔ m = 0 := by
    rw [← hmgen]; exact (Int.fmod_eq_zero_iff_dvd _ _).symm
  clear hmgen
  unfold Duration.ceilInt
  simp only [hcond, Int.lt_of_tdiv_iff _ hd]
  split
  · next h =>
    have hm1 : 0 < m :=
      Int.lt_of_not_ge (fun hle => h.1 (hdvd_iff.mpr (Int.le_antisymm hle hm.1)))
    have hlt : (P.div P2).den * (d.rep * (P.div P2).num).fdiv (P.div P2).den < m +
        (P.div P2).den * (d.rep * (P.div P2).num).fdiv (P.div P2).den :=
      by simpa only [Int.zero_add] using Int.add_lt_add_right hm1 _
    rw [hf] at hlt
    show (Duration.castInt d P2).rep + 1 = _
    rw [Duration.castInt_rep, Int.tdiv_eq_fdiv_of_nonneg_or_dvd _ hd (Or.inr h.2)]
    refine Int.cdiv_unique (d.rep * (P.div P2).num) (P.div P2).den _ _ hd ?_ (Int.cdiv_bounds _ hd)
    · constructor
      · rw [Int.mul_add, Int.mul_one]
        exact Int.le_of_lt h2
      · rw [Int.add_sub_cancel]
        exact hlt
  · next h =>
    show (Duration.castInt d P2).rep = _
    rw [Duration.castInt_rep]
    by_cases hdvd : (P.div P2).den ∣ d.rep * (P.div P2).num
    · rw [Int.tdiv_eq_fdiv_of_nonneg_or_dvd _ hd (Or.inl hdvd)]
      have hm0 : m = 0 := hdvd_iff.mp hdvd
      rw [hm0, Int.zero_add] at hf
      refine Int.cdiv_unique (d.rep * (P.div P2).num) (P.div P2).den _ _ hd ?_ (Int.cdiv_bounds _ hd)
      · constructor
        · calc d.rep * (P.div P2).num = (P.div P2).den * (d.rep * (P.div P2).num).fdiv (P.div P2).den := hf.symm
            _ ≤ _ := Int.le_refl _
        · calc (P.div P2).den * ((d.rep * (P.div P2).num).fdiv (P.div P2).den - 1)
              = (P.div P2).den * (d.rep * (P.div P2).num).fdiv (P.div P2).den - (P.div P2).den := by
                rw [Int.mul_sub, Int.mul_one]
            _ = d.rep * (P.div P2).num - (P.div P2).den := by rw [hf]
            _ < d.rep * (P.div P2).num := Int.sub_lt_self _ hd
    · have hneg : d.rep * (P.div P2).num < 0 := Int.lt_of_not_ge (fun hge => h ⟨hdvd, hge⟩)
      have hm1 : 0 < m :=
        Int.lt_of_not_ge (fun hle => hdvd (hdvd_iff.mpr (Int.le_antisymm hle hm.1)))
      have hlt : (P.div P2).den * (d.rep * (P.div P2).num).fdiv (P.div P2).den < m +
          (P.div P2).den * (d.rep * (P.div P2).num).fdiv (P.div P2).den :=
        by simpa only [Int.zero_add] using Int.add_lt_add_right hm1 _
      rw [hf] at hlt
      rw [Int.tdiv_eq_fdiv_add_one _ hd (fun h' => by
        rcases h' with h1 | h2
        · exact hdvd h1
        · exact (Int.not_le.mpr hneg) h2)]
      refine Int.cdiv_unique (d.rep * (P.div P2).num) (P.div P2).den _ _ hd ?_ (Int.cdiv_bounds _ hd)
      · constructor
        · rw [Int.mul_add, Int.mul_one]
          exact Int.le_of_lt h2
        · rw [Int.add_sub_cancel]
          exact hlt

/-- `ceil` is never less than its argument. -/
theorem Duration.le_ceilInt (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) : Duration.leI d (Duration.ceilInt d P2) := by
  rw [Duration.leI_iff _ _ hP hP2, Duration.ceilInt_rep d P2 hP hP2]
  have hd : 0 < (P.div P2).den := Duration.div_den_pos P P2 hP hP2
  obtain ⟨h1, _⟩ := Int.cdiv_bounds (d.rep * (P.div P2).num) hd
  rw [Int.mul_comm (Int.cdivI (d.rep * (P.div P2).num) (P.div P2).den) (P.div P2).den]
  exact h1

/-- `ceil` is the least `ToDuration` not less than `d`
([time.duration.cast]/7 `Returns`). -/
theorem Duration.ceilInt_least (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) (t : Duration Int P2) (h : Duration.leI d t) :
    Duration.leI (Duration.ceilInt d P2) t := by
  rw [Duration.leI_iff _ _ hP hP2] at h
  rw [Duration.leI_same _ t hP2, Duration.ceilInt_rep d P2 hP hP2]
  have hd : 0 < (P.div P2).den := Duration.div_den_pos P P2 hP hP2
  obtain ⟨h1, h2⟩ := Int.cdiv_bounds (d.rep * (P.div P2).num) hd
  have hlt : (P.div P2).den * (Int.cdivI (d.rep * (P.div P2).num) (P.div P2).den - 1) <
      (P.div P2).den * t.rep := by
    rw [Int.mul_comm (P.div P2).den t.rep]
    exact Int.lt_of_lt_of_le h2 h
  have := (Int.mul_lt_mul_left hd).mp hlt
  omega

/-! ### Integer absolute-value facts for rounding -/

/-- Absolute value of an integer (the core library provides only `natAbs`). -/
def absI (x : Int) : Int := if 0 ≤ x then x else -x

theorem absI_eq_self {x : Int} (h : 0 ≤ x) : absI x = x := by unfold absI; simp only [h, ite_true]
theorem absI_eq_neg {x : Int} (h : x ≤ 0) : absI x = -x := by
  unfold absI
  by_cases hz : x = 0
  · subst hz; simp
  · have hn : ¬(0 ≤ x) := Int.not_le.mpr (by omega)
    simp only [hn, ite_false]

theorem absI_neg (x : Int) : absI (-x) = absI x := by
  by_cases h : 0 ≤ x
  · have hn : -x ≤ 0 := by omega
    rw [absI_eq_self h, absI_eq_neg hn, Int.neg_neg]
  · have hp : 0 ≤ -x := by omega
    rw [absI_eq_neg (Int.le_of_lt (Int.lt_of_not_ge h)), absI_eq_self hp]

/-- The distance from `j * den` to `a` for a negative offset `j`, written
with the remainder `m = a - den * f`. -/
theorem Int.abs_sub_mul_neg (j m den : Int) (hj : j ≤ -1) (hd : 0 < den) (hm : 0 ≤ m) :
    absI (j * den - m) = m - j * den := by
  have hjd : j * den ≤ -den := by
    have h : j * den ≤ -1 * den := (Int.mul_le_mul_right hd).mpr (by omega)
    rw [Int.neg_one_mul] at h
    omega
  rw [absI_eq_neg (by omega)]
  omega

/-- Distance for a nonnegative offset from the floor. -/
theorem Int.abs_sub_mul_pos (j m den : Int) (hj : 1 ≤ j) (hd : 0 < den) (hm : m < den) :
    absI (j * den - m) = j * den - m := by
  have hjd : 1 * den ≤ j * den := (Int.mul_le_mul_right hd).mpr (by omega)
  rw [Int.one_mul] at hjd
  rw [absI_eq_self (by omega)]

/-- Distance for the floor itself. -/
theorem Int.abs_sub_mul_zero (m den : Int) : absI (0 * den - m) = absI m := by
  rw [Int.zero_mul, Int.zero_sub, absI_neg]

/-! ### `round` -/

/-- The remainder `a - den * floor(a / den)`, where `a` is the exact tick count
of `d` in the period `P2` (numerator over `den`). -/
def Duration.roundRem (d : Duration Int P) (P2 : Ratio) : Int :=
  d.rep * (P.div P2).num - (P.div P2).den *
    ((d.rep * (P.div P2).num).fdiv (P.div P2).den)

/-- [time.duration.cast]/8 `Constraints` (`ToDuration` is a `duration` and its
representation is not floating-point) and /9 `Returns`: `round<ToDuration>(d)`,
the `ToDuration` closest
to `d`; when `d` is exactly halfway between two such values, the one whose
count is even. -/
def Duration.roundInt (d : Duration Int P) (P2 : Ratio) : Duration Int P2 :=
  if 2 * Duration.roundRem d P2 < (P.div P2).den then
    Duration.floorInt d P2
  else if (P.div P2).den < 2 * Duration.roundRem d P2 then
    ⟨(Duration.floorInt d P2).rep + 1⟩
  else if (Duration.floorInt d P2).rep % 2 = 0 then Duration.floorInt d P2
  else ⟨(Duration.floorInt d P2).rep + 1⟩

/-- The remainder is the floor-division remainder. -/
theorem Duration.roundRem_eq (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) :
    Duration.roundRem d P2 = (d.rep * (P.div P2).num).fmod (P.div P2).den := by
  have hd : 0 < (P.div P2).den := Duration.div_den_pos P P2 hP hP2
  have hf := Int.fmod_add_mul_fdiv (d.rep * (P.div P2).num) (P.div P2).den
  simp only [Duration.roundRem]
  omega

/-- The remainder is nonnegative and less than the denominator. -/
theorem Duration.roundRem_bounds (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) :
    0 ≤ Duration.roundRem d P2 ∧ Duration.roundRem d P2 < (P.div P2).den := by
  rw [Duration.roundRem_eq d P2 hP hP2]
  exact Int.fmod_bounds _ (Duration.div_den_pos P P2 hP hP2)

/-- Which of the two neighbours of `d` `round` picks, by cases on the
remainder `m = a - den * f` (where `a / den` is the exact value of `d` in the
period `P2` and `f` the floor). -/
theorem Duration.roundInt_spec (d : Duration Int P) (P2 : Ratio) :
    (2 * Duration.roundRem d P2 < (P.div P2).den ∧
        (Duration.roundInt d P2).rep = (Duration.floorInt d P2).rep)
    ∨ ((P.div P2).den < 2 * Duration.roundRem d P2 ∧
        (Duration.roundInt d P2).rep = (Duration.floorInt d P2).rep + 1)
    ∨ (2 * Duration.roundRem d P2 = (P.div P2).den ∧
        ((Duration.floorInt d P2).rep % 2 = 0 ∧
            (Duration.roundInt d P2).rep = (Duration.floorInt d P2).rep
        ∨ (Duration.floorInt d P2).rep % 2 ≠ 0 ∧
            (Duration.roundInt d P2).rep = (Duration.floorInt d P2).rep + 1)) := by
  unfold Duration.roundInt
  split
  · next h => exact Or.inl ⟨h, rfl⟩
  · split
    · next h => exact Or.inr (Or.inl ⟨h, rfl⟩)
    · next h1 h2 =>
      have htie : 2 * Duration.roundRem d P2 = (P.div P2).den :=
        Int.le_antisymm (Int.not_lt.mp h2) (Int.not_lt.mp h1)
      split
      · next heven => exact Or.inr (Or.inr ⟨htie, Or.inl ⟨heven, rfl⟩⟩)
      · next hodd => exact Or.inr (Or.inr ⟨htie, Or.inr ⟨hodd, rfl⟩⟩)

/-- The arithmetic facts `round` relies on: `a = den * f + m` with
`0 <= m < den`, expressed with the floor count `f`. -/
structure Duration.RoundFacts (d : Duration Int P) (P2 : Ratio) where
  /-- The conversion factor has a positive denominator. -/
  den_pos : 0 < (P.div P2).den
  /-- `a = den * f + m`. -/
  fmod : (d.rep * (P.div P2).num).fmod (P.div P2).den +
      (P.div P2).den * (d.rep * (P.div P2).num).fdiv (P.div P2).den = d.rep * (P.div P2).num
  /-- `0 <= m`. -/
  m_nonneg : 0 ≤ (d.rep * (P.div P2).num).fmod (P.div P2).den
  /-- `m < den`. -/
  m_lt : (d.rep * (P.div P2).num).fmod (P.div P2).den < (P.div P2).den
  /-- The floor is the floor division of the exact tick count. -/
  floor : (Duration.floorInt d P2).rep = (d.rep * (P.div P2).num).fdiv (P.div P2).den
  /-- The remainder is the floor-division remainder. -/
  rem : Duration.roundRem d P2 = (d.rep * (P.div P2).num).fmod (P.div P2).den

theorem Duration.round_facts (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) : Duration.RoundFacts d P2 where
  den_pos := Duration.div_den_pos P P2 hP hP2
  fmod := Int.fmod_add_mul_fdiv (d.rep * (P.div P2).num) (P.div P2).den
  m_nonneg := (Int.fmod_bounds (d.rep * (P.div P2).num) (Duration.div_den_pos P P2 hP hP2)).1
  m_lt := (Int.fmod_bounds (d.rep * (P.div P2).num) (Duration.div_den_pos P P2 hP hP2)).2
  floor := Duration.floorInt_rep d P2 hP hP2
  rem := Duration.roundRem_eq d P2 hP hP2

/-- The three possibilities for the offset `j` of a candidate count from the
floor count, with the resulting distance. -/
theorem Int.abs_sub_mul_trich (j m den : Int) (hd : 0 < den) (hm : 0 ≤ m ∧ m < den) :
    (j = 0 ∧ absI (j * den - m) = m) ∨
    (1 ≤ j ∧ absI (j * den - m) = j * den - m ∧ den ≤ j * den) ∨
    (j ≤ -1 ∧ absI (j * den - m) = m - j * den ∧ j * den ≤ -den) := by
  rcases Int.lt_or_le j 1 with hj | hj
  · rcases Int.lt_or_le j 0 with hj0 | hj0
    · have hjd : j * den ≤ -den := by
        have h : j * den ≤ -1 * den := (Int.mul_le_mul_right hd).mpr (by omega)
        rw [Int.neg_one_mul] at h
        omega
      rw [Int.abs_sub_mul_neg _ _ _ (by omega) hd hm.1]
      exact Or.inr (Or.inr ⟨by omega, rfl, hjd⟩)
    · have hj0' : j = 0 := by omega
      subst hj0'
      rw [Int.abs_sub_mul_zero, absI_eq_self hm.1]
      exact Or.inl ⟨rfl, rfl⟩
  · have hjd : den ≤ j * den := by
      have h : 1 * den ≤ j * den := (Int.mul_le_mul_right hd).mpr (by omega)
      rw [Int.one_mul] at h
      exact h
    rw [Int.abs_sub_mul_pos _ _ _ hj hd hm.2]
    exact Or.inr (Or.inl ⟨hj, rfl, hjd⟩)

/-- The distance of any count `e` to the exact value, written from the floor
count `f`: `(e - f) * den - m`. -/
theorem Duration.round_distance (d : Duration Int P) (P2 : Ratio) (_hP : P.IsPeriod)
    (_hP2 : P2.IsPeriod) (f m : Int)
    (hf : m + (P.div P2).den * f = d.rep * (P.div P2).num) (e : Int) :
    e * (P.div P2).den - d.rep * (P.div P2).num = (e - f) * (P.div P2).den - m := by
  calc e * (P.div P2).den - d.rep * (P.div P2).num
      = (f + (e - f)) * (P.div P2).den - d.rep * (P.div P2).num := by
        conv => lhs; congr; rw [show e = f + (e - f) from by omega]
    _ = (f * (P.div P2).den + (e - f) * (P.div P2).den) - d.rep * (P.div P2).num := by
        rw [Int.add_mul]
    _ = (e - f) * (P.div P2).den - m := by
        have hcomm : f * (P.div P2).den = (P.div P2).den * f := Int.mul_comm _ _
        omega

/-- Prepares the context for the rounding proofs: abstracts the floor count
`f`, the remainder `m`, and the exact tick count `a`, and expresses the
distance of a candidate `t.rep = f + j` as `j * den - m`. -/
theorem Duration.round_prepared (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) :
    ∃ f m, 0 < (P.div P2).den ∧
      (m + (P.div P2).den * f = d.rep * (P.div P2).num ∧ 0 ≤ m ∧ m < (P.div P2).den) ∧
      (Duration.floorInt d P2).rep = f ∧ Duration.roundRem d P2 = m ∧
      ((2 * m < (P.div P2).den ∧ (Duration.roundInt d P2).rep = f) ∨
        ((P.div P2).den < 2 * m ∧ (Duration.roundInt d P2).rep = f + 1) ∨
        (2 * m = (P.div P2).den ∧
          (f % 2 = 0 ∧ (Duration.roundInt d P2).rep = f ∨ f % 2 ≠ 0 ∧ (Duration.roundInt d P2).rep = f + 1))) ∧
      ∀ t : Duration Int P2, ∃ j, t.rep = f + j ∧
        absI (t.rep * (P.div P2).den - d.rep * (P.div P2).num) = absI (j * (P.div P2).den - m) := by
  obtain ⟨hden, hf, hm0, hm1, hfloor, hrem⟩ := Duration.round_facts d P2 hP hP2
  generalize hfr : (d.rep * (P.div P2).num).fdiv (P.div P2).den = f at hf
  generalize hmr : (d.rep * (P.div P2).num).fmod (P.div P2).den = m at hf hm0 hm1
  have hfloor' : (Duration.floorInt d P2).rep = f := hfloor.trans hfr
  have hrem' : Duration.roundRem d P2 = m := hrem.trans hmr
  have spec := Duration.roundInt_spec d P2
  rw [hrem', hfloor'] at spec
  refine ⟨f, m, hden, ⟨hf, hm0, hm1⟩, hfloor', hrem', spec, ?_⟩
  intro t
  refine ⟨t.rep - f, by omega, ?_⟩
  rw [Duration.round_distance d P2 hP hP2 f m hf t.rep]

/-- [time.duration.cast]/9 `Returns`: `round` is at least as close to `d` as
any other `ToDuration`
([time.duration.cast]/7 `Returns`). -/
theorem Duration.roundInt_closest (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) (t : Duration Int P2) :
    absI ((Duration.roundInt d P2).rep * (P.div P2).den - d.rep * (P.div P2).num) ≤
      absI (t.rep * (P.div P2).den - d.rep * (P.div P2).num) := by
  obtain ⟨f, m, hd, ⟨hf, hm0, hm1⟩, hfloor, hrem, hspec, hdist⟩ :=
    Duration.round_prepared d P2 hP hP2
  obtain ⟨j, hj, ht⟩ := hdist t
  have he := Duration.round_distance d P2 hP hP2 f m hf
  have htrich := Int.abs_sub_mul_trich j m (P.div P2).den hd ⟨hm0, hm1⟩
  have hmain : absI ((Duration.roundInt d P2).rep * (P.div P2).den - d.rep * (P.div P2).num) ≤
      absI (j * (P.div P2).den - m) := by
    have hpos : 0 ≤ (P.div P2).den - m := by omega
    rcases hspec with ⟨hlt, he'⟩ | ⟨hgt, he'⟩ | ⟨htie, he'⟩
    · rw [he', he f]
      simp only [Int.sub_self, Int.zero_mul, Int.zero_sub, absI_neg, absI_eq_self hm0]
      rcases htrich with ⟨_, h⟩ | ⟨_, h, hjd⟩ | ⟨_, h, hjd⟩
      · rw [h]; exact Int.le_refl _
      · rw [h]; omega
      · rw [h]; omega
    · rw [he', he (f + 1), Int.add_comm f 1, Int.add_sub_cancel, Int.one_mul, absI_eq_self hpos]
      rcases htrich with ⟨_, h⟩ | ⟨_, h, hjd⟩ | ⟨_, h, hjd⟩
      · rw [h]; omega
      · rw [h]; omega
      · rw [h]; omega
    · rcases he' with ⟨_, he'⟩ | ⟨_, he'⟩
      · rw [he', he f]
        simp only [Int.sub_self, Int.zero_mul, Int.zero_sub, absI_neg, absI_eq_self hm0]
        rcases htrich with ⟨_, h⟩ | ⟨_, h, hjd⟩ | ⟨_, h, hjd⟩
        · rw [h]; exact Int.le_refl _
        · rw [h]; omega
        · rw [h]; omega
      · rw [he', he (f + 1), Int.add_comm f 1, Int.add_sub_cancel, Int.one_mul, absI_eq_self hpos]
        rcases htrich with ⟨_, h⟩ | ⟨_, h, hjd⟩ | ⟨_, h, hjd⟩
        · rw [h]; omega
        · rw [h]; omega
        · rw [h]; omega
  calc absI ((Duration.roundInt d P2).rep * (P.div P2).den - d.rep * (P.div P2).num)
      ≤ absI (j * (P.div P2).den - m) := hmain
    _ = absI (t.rep * (P.div P2).den - d.rep * (P.div P2).num) := ht.symm

/-- When `d` is exactly halfway between two `ToDuration` values, `round`
picks the one with an even count ([time.duration.cast]/9 `Returns`). -/
theorem Duration.roundInt_even (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) (t : Duration Int P2)
    (hne : t.rep ≠ (Duration.roundInt d P2).rep)
    (htie : absI (t.rep * (P.div P2).den - d.rep * (P.div P2).num) ≤
      absI ((Duration.roundInt d P2).rep * (P.div P2).den - d.rep * (P.div P2).num)) :
    (Duration.roundInt d P2).rep % 2 = 0 := by
  obtain ⟨f, m, hd, ⟨hf, hm0, hm1⟩, hfloor, hrem, hspec, hdist⟩ :=
    Duration.round_prepared d P2 hP hP2
  obtain ⟨j, hj, ht⟩ := hdist t
  rw [ht] at htie
  have he := Duration.round_distance d P2 hP hP2 f m hf
  have htrich := Int.abs_sub_mul_trich j m (P.div P2).den hd ⟨hm0, hm1⟩
  rcases hspec with ⟨hlt, he'⟩ | ⟨hgt, he'⟩ | ⟨htie, he'⟩
  · rw [he'] at hne htie ⊢
    rw [he f] at htie
    simp only [Int.sub_self, Int.zero_mul, Int.zero_sub, absI_neg, absI_eq_self hm0] at htie
    rcases htrich with ⟨hj0, h⟩ | ⟨_, h, hjd⟩ | ⟨_, h, hjd⟩
    · rw [hj, hj0, Int.add_zero] at hne
      exact absurd rfl hne
    · rw [h] at htie; omega
    · rw [h] at htie; omega
  · rw [he'] at hne htie ⊢
    rw [he (f + 1)] at htie
    have hpos : 0 ≤ (P.div P2).den - m := by omega
    rw [Int.add_comm f 1, Int.add_sub_cancel, Int.one_mul, absI_eq_self hpos] at htie
    rcases htrich with ⟨hj0, h⟩ | ⟨_, h, hjd⟩ | ⟨_, h, hjd⟩
    · rw [hj, hj0, Int.add_zero] at hne
      omega
    · rw [h] at htie
      have hj1 : j = 1 := by
        refine Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hd) ?_
        rw [Int.one_mul]
        omega
      rw [hj, hj1] at hne
      exact absurd rfl hne
    · rw [h] at htie; omega
  · rcases he' with ⟨heven, he'⟩ | ⟨hodd, he'⟩
    · rw [he']; exact heven
    · rw [he']; omega

/-- [time.duration.cast]/9: the value returned by `round` is the unique closest `ToDuration`
unless `d` lies exactly halfway between two such values
([time.duration.cast]/7 `Returns`). -/
theorem Duration.roundInt_unique_closest (d : Duration Int P) (P2 : Ratio) (hP : P.IsPeriod)
    (hP2 : P2.IsPeriod) :
    2 * Duration.roundRem d P2 ≠ (P.div P2).den ↔
      ∀ t : Duration Int P2,
        absI (t.rep * (P.div P2).den - d.rep * (P.div P2).num) =
            absI ((Duration.roundInt d P2).rep * (P.div P2).den - d.rep * (P.div P2).num) →
        t.rep = (Duration.roundInt d P2).rep := by
  obtain ⟨f, m, hd, ⟨hf, hm0, hm1⟩, hfloor, hrem, hspec, hdist⟩ :=
    Duration.round_prepared d P2 hP hP2
  have he := Duration.round_distance d P2 hP hP2 f m hf
  have hpos : 0 ≤ (P.div P2).den - m := by omega
  constructor
  · intro hne t htie
    obtain ⟨j, hj, htr⟩ := hdist t
    rw [htr] at htie
    have htrich := Int.abs_sub_mul_trich j m (P.div P2).den hd ⟨hm0, hm1⟩
    rcases hspec with ⟨hlt, he'⟩ | ⟨hgt, he'⟩ | ⟨htie', he'⟩
    · rw [he'] at htie ⊢
      rw [he f] at htie
      simp only [Int.sub_self, Int.zero_mul, Int.zero_sub, absI_neg, absI_eq_self hm0] at htie
      rcases htrich with ⟨hj0, h⟩ | ⟨_, h, hjd⟩ | ⟨_, h, hjd⟩
      · rw [hj, hj0, Int.add_zero]
      · rw [h] at htie; omega
      · rw [h] at htie; omega
    · rw [he'] at htie ⊢
      rw [he (f + 1), Int.add_comm f 1, Int.add_sub_cancel, Int.one_mul, absI_eq_self hpos] at htie
      rcases htrich with ⟨hj0, h⟩ | ⟨hj1, h, hjd⟩ | ⟨_, h, hjd⟩
      · rw [h] at htie; omega
      · rw [h] at htie
        have hj1 : j = 1 := by
          refine Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hd) ?_
          rw [Int.one_mul]
          omega
        rw [hj, hj1]
      · rw [h] at htie; omega
    · exfalso
      rw [hrem] at hne
      exact hne htie'
  · intro h
    refine Classical.byContradiction (fun hc => ?_)
    have hne' : 2 * Duration.roundRem d P2 = (P.div P2).den :=
      Classical.byContradiction hc
    rw [hrem] at hne'
    rcases hspec with ⟨hlt, he'⟩ | ⟨hgt, he'⟩ | ⟨htie', he'⟩
    case inl => omega
    case inr.inl => omega
    case inr.inr =>
      rcases he' with ⟨_, he'⟩ | ⟨_, he'⟩
      · have hd' : absI (((⟨f + 1⟩ : Duration Int P2).rep * (P.div P2).den -
            d.rep * (P.div P2).num)) =
            absI ((Duration.roundInt d P2).rep * (P.div P2).den - d.rep * (P.div P2).num) := by
          rw [he', he f]
          simp only [Int.sub_self, Int.zero_mul, Int.zero_sub, absI_neg, absI_eq_self hm0]
          rw [Duration.round_distance d P2 hP hP2 f m hf (f + 1),
            Int.add_comm f 1, Int.add_sub_cancel, Int.one_mul, absI_eq_self hpos]
          omega
        have hthis := h _ hd'
        rw [he'] at hthis
        exact (show f + 1 ≠ f from by omega) hthis
      · have hd' : absI (((⟨f⟩ : Duration Int P2).rep * (P.div P2).den -
            d.rep * (P.div P2).num)) =
            absI ((Duration.roundInt d P2).rep * (P.div P2).den - d.rep * (P.div P2).num) := by
          rw [he', he (f + 1), Int.add_comm f 1, Int.add_sub_cancel, Int.one_mul, absI_eq_self hpos]
          rw [Duration.round_distance d P2 hP hP2 f m hf f]
          simp only [Int.sub_self, Int.zero_mul, Int.zero_sub, absI_neg, absI_eq_self hm0]
          omega
        have hthis := h _ hd'
        rw [he'] at hthis
        exact (show f ≠ f + 1 from by omega) hthis

end CppStd.Time.Part01
