import CppStd.Numerics.Part03.Classes

/-!
# [rand.dist.norm] Normal distributions

`normal_distribution`, `lognormal_distribution`, `chi_squared_distribution`,
`cauchy_distribution`, `fisher_f_distribution` and `student_t_distribution`
with their probability density functions ([rand.dist.norm.normal],
[rand.dist.norm.lognormal], [rand.dist.norm.chisq], [rand.dist.norm.cauchy],
[rand.dist.norm.f], [rand.dist.norm.t]), their domains, constructor
preconditions, default parameters and bounds. Normalization of the densities
requires integration, which is not formalized here; positivity and
non-negativity on the stated domains are proved from `RealFuncs`.
-/

set_option linter.unusedSectionVars false

namespace CppStd.Numerics.Part03

open Lean Grind Std

section Normal

variable {G : Type}

/-- The `param_type` of `normal_distribution(RealType mean = 0.0, RealType stddev = 1.0)`: `mean`, `stddev`. -/
structure NormalParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] where
  /-- `mean`: the location `μ` -/
  mean : R
  /-- `stddev`: the standard deviation `σ` -/
  stddev : R
  deriving Repr

noncomputable scoped instance decEqNormalParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] : DecidableEq (NormalParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `normal_distribution(RealType mean = 0.0, RealType stddev = 1.0)` ([rand.dist.norm.normal]): `0 < stddev`. -/
noncomputable def NormalParam.Valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : NormalParam R) : Prop := 0 < q.stddev

/-- [rand.dist.norm.normal]/1 with [rand.dist.general]/4: `RealFuncs.exp (- sq (x - q.mean) / (2 * sq q.stddev)) / (q.stddev * RealFuncs.sqrt (2 * RealFuncs.pi))`
for every `x` (the stated domain is all of `R`), and `0` elsewhere. -/
noncomputable def normalDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : NormalParam R) (x : R) : R :=
  outside (fun x => x = x) (fun x => RealFuncs.exp (- sq (x - q.mean) / (2 * sq q.stddev)) / (q.stddev * RealFuncs.sqrt (2 * RealFuncs.pi))) x

/-- The density on its domain is the formula of /1. -/
theorem normalDensity_of_mem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : NormalParam R) (x : R) (h : x = x) :
    normalDensity R q x = RealFuncs.exp (- sq (x - q.mean) / (2 * sq q.stddev)) / (q.stddev * RealFuncs.sqrt (2 * RealFuncs.pi)) := outside_eq_self h

/-- [rand.dist.general]/4: the density is `0` outside its domain. -/
theorem normalDensity_of_not_mem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : NormalParam R) (x : R) (h : ¬ x = x) :
    normalDensity R q x = 0 := outside_eq_zero h

/-- The density is positive on its domain for valid parameters. -/
theorem normalDensity_pos (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : NormalParam R) (h : q.Valid) (x : R) (hx : x = x) :
    0 < normalDensity R q x := by
  rw [normalDensity_of_mem R q x hx]
  exact div_pos (RealFuncs.exp_pos _) (OrderedRing.mul_pos h (RealFuncs.sqrt_pos _ (OrderedRing.mul_pos two_pos RealFuncs.pi_pos)))

/-- The density is non-negative for valid parameters. -/
theorem normalDensity_nonneg (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : NormalParam R) (h : q.Valid) (x : R) :
    (0 : R) ≤ normalDensity R q x := by
  by_cases hm : x = x
  · exact Preorder.le_of_lt (normalDensity_pos R q h x hm)
  · rw [normalDensity_of_not_mem R q x hm]; exact le_refl 0

/-- The default parameters ⟨0, 1⟩ are valid. -/
theorem NormalParam.default_valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] : (show NormalParam R from ⟨0, 1⟩).Valid R := OrderedRing.zero_lt_one

/-- The data of `normal_distribution(RealType mean = 0.0, RealType stddev = 1.0)`: density of /1, `min() = -rr.max`, `max() =
numeric_limits<RealType>::max()` (the support is all of `R`), default parameters ⟨0, 1⟩,
algorithm `step`. -/
noncomputable def normalSpec (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : NormalParam R → G → R × G) : RealDistSpec R (NormalParam R) G where
  prob := normalDensity R
  glb _ := -rr.max
  lub _ := rr.max
  defaultParam := ⟨0, 1⟩
  valid q := q.Valid R
  default_valid := NormalParam.default_valid R
  step := step

/-- The operations of `normal_distribution(RealType mean = 0.0, RealType stddev = 1.0)`. -/
noncomputable def normalDist (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : NormalParam R → G → R × G) :
    DistributionReq R R (NormalParam R) Unit G := realDist (normalSpec R rr step)

/-- `normal_distribution(RealType mean = 0.0, RealType stddev = 1.0)`: the accessors return the parameters the object was constructed
with; `min()` returns `-rr.max` and `max()` returns `numeric_limits<RealType>::max()`. -/
theorem normalDist_min_max (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : NormalParam R → G → R × G) (q : NormalParam R) :
    DistributionReq.param (normalDist (R := R) rr step)
        (DistributionReq.fromParam (normalDist (R := R) rr step) q) = q
      ∧ DistributionReq.min (normalDist (R := R) rr step) (q, ()) = -rr.max
      ∧ DistributionReq.max (normalDist (R := R) rr step) (q, ()) = rr.max :=
  realDist_min_max (normalSpec R rr step) q

/-- Every variate produced from valid parameters lies in `[-rr.max, numeric_limits<RealType>::max()]`. -/
theorem normalDist_call_within (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : NormalParam R → G → R × G)
    (within : ∀ q g, q.Valid R → -rr.max ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max)
    (q : NormalParam R) (g : G) (h : q.Valid R) :
    -rr.max ≤ (DistributionReq.call (normalDist (R := R) rr step) (q, ()) g).1
      ∧ (DistributionReq.call (normalDist (R := R) rr step) (q, ()) g).1 ≤ rr.max :=
  realDist_call_within (normalSpec R rr step) within q g h

/-- [rand.dist]/1 for `normal_distribution(RealType mean = 0.0, RealType stddev = 1.0)`: an algorithm that stays within the bounds and
produces sequences randomly distributed according to the density meets the
requirements of a random number distribution. -/
noncomputable def normalClassReq (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : NormalParam R → G → R × G)
    (within : ∀ q g, q.Valid R → -rr.max ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max) (rnd : Randomness R R)
    (seq_random : ∀ (q : NormalParam R) (g : G) (n : Nat), q.Valid R →
      rnd.Distributed (normalDensity R q)
        (DistributionReq.sequence (normalDist (R := R) rr step) (q, ()) g n))
    (seqWith_random : ∀ (q : NormalParam R) (g : G) (n : Nat), q.Valid R →
      rnd.Distributed (normalDensity R q)
        (DistributionReq.sequenceWith (normalDist (R := R) rr step) q g n)) :
    MeetsClassReq (T := R) (P := NormalParam R) (H := Unit) (G := G) rnd :=
  realClassReq (normalSpec R rr step) within rnd seq_random seqWith_random ["mean", "stddev"]

end Normal

section Lognormal

variable {G : Type}

/-- The `param_type` of `lognormal_distribution(RealType m = 0.0, RealType s = 1.0)`: `m`, `s`. -/
structure LognormalParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] where
  /-- `m`: the location `m` -/
  m : R
  /-- `s`: the scale `s` -/
  s : R
  deriving Repr

noncomputable scoped instance decEqLognormalParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] : DecidableEq (LognormalParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `lognormal_distribution(RealType m = 0.0, RealType s = 1.0)` ([rand.dist.norm.lognormal]): `0 < s`. -/
noncomputable def LognormalParam.Valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : LognormalParam R) : Prop := 0 < q.s

/-- [rand.dist.norm.lognormal]/1 with [rand.dist.general]/4: `RealFuncs.exp (- sq (RealFuncs.ln x - q.m) / (2 * sq q.s)) / (q.s * x * RealFuncs.sqrt (2 * RealFuncs.pi))`
for `x > 0`, and `0` elsewhere. -/
noncomputable def lognormalDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : LognormalParam R) (x : R) : R :=
  outside (fun x => 0 < x) (fun x => RealFuncs.exp (- sq (RealFuncs.ln x - q.m) / (2 * sq q.s)) / (q.s * x * RealFuncs.sqrt (2 * RealFuncs.pi))) x

/-- The density on its domain is the formula of /1. -/
theorem lognormalDensity_of_mem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : LognormalParam R) (x : R) (h : 0 < x) :
    lognormalDensity R q x = RealFuncs.exp (- sq (RealFuncs.ln x - q.m) / (2 * sq q.s)) / (q.s * x * RealFuncs.sqrt (2 * RealFuncs.pi)) := outside_eq_self h

/-- [rand.dist.general]/4: the density is `0` outside its domain. -/
theorem lognormalDensity_of_not_mem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : LognormalParam R) (x : R) (h : ¬ 0 < x) :
    lognormalDensity R q x = 0 := outside_eq_zero h

/-- The density is positive on its domain for valid parameters. -/
theorem lognormalDensity_pos (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : LognormalParam R) (h : q.Valid) (x : R) (hx : 0 < x) :
    0 < lognormalDensity R q x := by
  rw [lognormalDensity_of_mem R q x hx]
  exact div_pos (RealFuncs.exp_pos _) (OrderedRing.mul_pos (OrderedRing.mul_pos h hx) (RealFuncs.sqrt_pos _ (OrderedRing.mul_pos two_pos RealFuncs.pi_pos)))

/-- The density is non-negative for valid parameters. -/
theorem lognormalDensity_nonneg (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : LognormalParam R) (h : q.Valid) (x : R) :
    (0 : R) ≤ lognormalDensity R q x := by
  by_cases hm : 0 < x
  · exact Preorder.le_of_lt (lognormalDensity_pos R q h x hm)
  · rw [lognormalDensity_of_not_mem R q x hm]; exact le_refl 0
/-- [rand.dist.norm.lognormal]/1: the density is `0` at `x = 0` (where the
formula's factor `1 / x` is undefined) by [rand.dist.general]/4. -/
theorem lognormalDensity_zero (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : LognormalParam R) : lognormalDensity R q 0 = 0 :=
  lognormalDensity_of_not_mem R q 0 (Preorder.lt_irrefl 0)


/-- The default parameters ⟨0, 1⟩ are valid. -/
theorem LognormalParam.default_valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] : (show LognormalParam R from ⟨0, 1⟩).Valid R := OrderedRing.zero_lt_one

/-- The data of `lognormal_distribution(RealType m = 0.0, RealType s = 1.0)`: density of /1, `min() = 0`, `max() =
numeric_limits<RealType>::max()` (the support is `(0, ∞)`), default parameters ⟨0, 1⟩,
algorithm `step`. -/
noncomputable def lognormalSpec (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : LognormalParam R → G → R × G) : RealDistSpec R (LognormalParam R) G where
  prob := lognormalDensity R
  glb _ := 0
  lub _ := rr.max
  defaultParam := ⟨0, 1⟩
  valid q := q.Valid R
  default_valid := LognormalParam.default_valid R
  step := step

/-- The operations of `lognormal_distribution(RealType m = 0.0, RealType s = 1.0)`. -/
noncomputable def lognormalDist (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : LognormalParam R → G → R × G) :
    DistributionReq R R (LognormalParam R) Unit G := realDist (lognormalSpec R rr step)

/-- `lognormal_distribution(RealType m = 0.0, RealType s = 1.0)`: the accessors return the parameters the object was constructed
with; `min()` returns `0` and `max()` returns `numeric_limits<RealType>::max()`. -/
theorem lognormalDist_min_max (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : LognormalParam R → G → R × G) (q : LognormalParam R) :
    DistributionReq.param (lognormalDist (R := R) rr step)
        (DistributionReq.fromParam (lognormalDist (R := R) rr step) q) = q
      ∧ DistributionReq.min (lognormalDist (R := R) rr step) (q, ()) = 0
      ∧ DistributionReq.max (lognormalDist (R := R) rr step) (q, ()) = rr.max :=
  realDist_min_max (lognormalSpec R rr step) q

/-- Every variate produced from valid parameters lies in `[0, numeric_limits<RealType>::max()]`. -/
theorem lognormalDist_call_within (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : LognormalParam R → G → R × G)
    (within : ∀ q g, q.Valid R → 0 ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max)
    (q : LognormalParam R) (g : G) (h : q.Valid R) :
    0 ≤ (DistributionReq.call (lognormalDist (R := R) rr step) (q, ()) g).1
      ∧ (DistributionReq.call (lognormalDist (R := R) rr step) (q, ()) g).1 ≤ rr.max :=
  realDist_call_within (lognormalSpec R rr step) within q g h

/-- [rand.dist]/1 for `lognormal_distribution(RealType m = 0.0, RealType s = 1.0)`: an algorithm that stays within the bounds and
produces sequences randomly distributed according to the density meets the
requirements of a random number distribution. -/
noncomputable def lognormalClassReq (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : LognormalParam R → G → R × G)
    (within : ∀ q g, q.Valid R → 0 ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max) (rnd : Randomness R R)
    (seq_random : ∀ (q : LognormalParam R) (g : G) (n : Nat), q.Valid R →
      rnd.Distributed (lognormalDensity R q)
        (DistributionReq.sequence (lognormalDist (R := R) rr step) (q, ()) g n))
    (seqWith_random : ∀ (q : LognormalParam R) (g : G) (n : Nat), q.Valid R →
      rnd.Distributed (lognormalDensity R q)
        (DistributionReq.sequenceWith (lognormalDist (R := R) rr step) q g n)) :
    MeetsClassReq (T := R) (P := LognormalParam R) (H := Unit) (G := G) rnd :=
  realClassReq (lognormalSpec R rr step) within rnd seq_random seqWith_random ["m", "s"]

end Lognormal

section Chisq

variable {G : Type}

/-- The `param_type` of `chi_squared_distribution(RealType n = 1.0)`: `n`. -/
structure ChisqParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] where
  /-- `n`: the degrees of freedom `n` -/
  n : R
  deriving Repr

noncomputable scoped instance decEqChisqParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] : DecidableEq (ChisqParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `chi_squared_distribution(RealType n = 1.0)` ([rand.dist.norm.chisq]): `0 < n`. -/
noncomputable def ChisqParam.Valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : ChisqParam R) : Prop := 0 < q.n

/-- [rand.dist.norm.chisq]/1 with [rand.dist.general]/4: `rpow x (q.n / 2 - 1) * RealFuncs.exp (-x / 2) / (RealFuncs.gamma (q.n / 2) * rpow 2 (q.n / 2))`
for `x > 0`, and `0` elsewhere. -/
noncomputable def chisqDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : ChisqParam R) (x : R) : R :=
  outside (fun x => 0 < x) (fun x => rpow x (q.n / 2 - 1) * RealFuncs.exp (-x / 2) / (RealFuncs.gamma (q.n / 2) * rpow 2 (q.n / 2))) x

/-- The density on its domain is the formula of /1. -/
theorem chisqDensity_of_mem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : ChisqParam R) (x : R) (h : 0 < x) :
    chisqDensity R q x = rpow x (q.n / 2 - 1) * RealFuncs.exp (-x / 2) / (RealFuncs.gamma (q.n / 2) * rpow 2 (q.n / 2)) := outside_eq_self h

/-- [rand.dist.general]/4: the density is `0` outside its domain. -/
theorem chisqDensity_of_not_mem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : ChisqParam R) (x : R) (h : ¬ 0 < x) :
    chisqDensity R q x = 0 := outside_eq_zero h

/-- The density is positive on its domain for valid parameters. -/
theorem chisqDensity_pos (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : ChisqParam R) (h : q.Valid) (x : R) (hx : 0 < x) :
    0 < chisqDensity R q x := by
  rw [chisqDensity_of_mem R q x hx]
  exact div_pos (OrderedRing.mul_pos (rpow_pos _) (RealFuncs.exp_pos _)) (OrderedRing.mul_pos (RealFuncs.gamma_pos _ (div_pos h two_pos)) (rpow_pos _))

/-- The density is non-negative for valid parameters. -/
theorem chisqDensity_nonneg (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : ChisqParam R) (h : q.Valid) (x : R) :
    (0 : R) ≤ chisqDensity R q x := by
  by_cases hm : 0 < x
  · exact Preorder.le_of_lt (chisqDensity_pos R q h x hm)
  · rw [chisqDensity_of_not_mem R q x hm]; exact le_refl 0

/-- The default parameters ⟨1⟩ are valid. -/
theorem ChisqParam.default_valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] : (show ChisqParam R from ⟨1⟩).Valid R := OrderedRing.zero_lt_one

/-- The data of `chi_squared_distribution(RealType n = 1.0)`: density of /1, `min() = 0`, `max() =
numeric_limits<RealType>::max()` (the support is `(0, ∞)`), default parameters ⟨1⟩,
algorithm `step`. -/
noncomputable def chisqSpec (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : ChisqParam R → G → R × G) : RealDistSpec R (ChisqParam R) G where
  prob := chisqDensity R
  glb _ := 0
  lub _ := rr.max
  defaultParam := ⟨1⟩
  valid q := q.Valid R
  default_valid := ChisqParam.default_valid R
  step := step

/-- The operations of `chi_squared_distribution(RealType n = 1.0)`. -/
noncomputable def chisqDist (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : ChisqParam R → G → R × G) :
    DistributionReq R R (ChisqParam R) Unit G := realDist (chisqSpec R rr step)

/-- `chi_squared_distribution(RealType n = 1.0)`: the accessors return the parameters the object was constructed
with; `min()` returns `0` and `max()` returns `numeric_limits<RealType>::max()`. -/
theorem chisqDist_min_max (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : ChisqParam R → G → R × G) (q : ChisqParam R) :
    DistributionReq.param (chisqDist (R := R) rr step)
        (DistributionReq.fromParam (chisqDist (R := R) rr step) q) = q
      ∧ DistributionReq.min (chisqDist (R := R) rr step) (q, ()) = 0
      ∧ DistributionReq.max (chisqDist (R := R) rr step) (q, ()) = rr.max :=
  realDist_min_max (chisqSpec R rr step) q

/-- Every variate produced from valid parameters lies in `[0, numeric_limits<RealType>::max()]`. -/
theorem chisqDist_call_within (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : ChisqParam R → G → R × G)
    (within : ∀ q g, q.Valid R → 0 ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max)
    (q : ChisqParam R) (g : G) (h : q.Valid R) :
    0 ≤ (DistributionReq.call (chisqDist (R := R) rr step) (q, ()) g).1
      ∧ (DistributionReq.call (chisqDist (R := R) rr step) (q, ()) g).1 ≤ rr.max :=
  realDist_call_within (chisqSpec R rr step) within q g h

/-- [rand.dist]/1 for `chi_squared_distribution(RealType n = 1.0)`: an algorithm that stays within the bounds and
produces sequences randomly distributed according to the density meets the
requirements of a random number distribution. -/
noncomputable def chisqClassReq (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : ChisqParam R → G → R × G)
    (within : ∀ q g, q.Valid R → 0 ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max) (rnd : Randomness R R)
    (seq_random : ∀ (q : ChisqParam R) (g : G) (n : Nat), q.Valid R →
      rnd.Distributed (chisqDensity R q)
        (DistributionReq.sequence (chisqDist (R := R) rr step) (q, ()) g n))
    (seqWith_random : ∀ (q : ChisqParam R) (g : G) (n : Nat), q.Valid R →
      rnd.Distributed (chisqDensity R q)
        (DistributionReq.sequenceWith (chisqDist (R := R) rr step) q g n)) :
    MeetsClassReq (T := R) (P := ChisqParam R) (H := Unit) (G := G) rnd :=
  realClassReq (chisqSpec R rr step) within rnd seq_random seqWith_random ["n"]

end Chisq

section Cauchy

variable {G : Type}

/-- The `param_type` of `cauchy_distribution(RealType a = 0.0, RealType b = 1.0)`: `a`, `b`. -/
structure CauchyParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] where
  /-- `a`: the location `a` -/
  a : R
  /-- `b`: the scale `b` -/
  b : R
  deriving Repr

noncomputable scoped instance decEqCauchyParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] : DecidableEq (CauchyParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `cauchy_distribution(RealType a = 0.0, RealType b = 1.0)` ([rand.dist.norm.cauchy]): `0 < b`. -/
noncomputable def CauchyParam.Valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : CauchyParam R) : Prop := 0 < q.b

/-- [rand.dist.norm.cauchy]/1 with [rand.dist.general]/4: `1 / (RealFuncs.pi * q.b * (1 + sq ((x - q.a) / q.b)))`
for every `x` (the stated domain is all of `R`), and `0` elsewhere. -/
noncomputable def cauchyDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : CauchyParam R) (x : R) : R :=
  outside (fun x => x = x) (fun x => 1 / (RealFuncs.pi * q.b * (1 + sq ((x - q.a) / q.b)))) x

/-- The density on its domain is the formula of /1. -/
theorem cauchyDensity_of_mem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : CauchyParam R) (x : R) (h : x = x) :
    cauchyDensity R q x = 1 / (RealFuncs.pi * q.b * (1 + sq ((x - q.a) / q.b))) := outside_eq_self h

/-- [rand.dist.general]/4: the density is `0` outside its domain. -/
theorem cauchyDensity_of_not_mem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : CauchyParam R) (x : R) (h : ¬ x = x) :
    cauchyDensity R q x = 0 := outside_eq_zero h

/-- The density is positive on its domain for valid parameters. -/
theorem cauchyDensity_pos (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : CauchyParam R) (h : q.Valid) (x : R) (hx : x = x) :
    0 < cauchyDensity R q x := by
  rw [cauchyDensity_of_mem R q x hx]
  exact div_pos OrderedRing.zero_lt_one (OrderedRing.mul_pos (OrderedRing.mul_pos (RealFuncs.pi_pos) h) (by have := sq_nonneg (x := (x - q.a) / q.b); grind))

/-- The density is non-negative for valid parameters. -/
theorem cauchyDensity_nonneg (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : CauchyParam R) (h : q.Valid) (x : R) :
    (0 : R) ≤ cauchyDensity R q x := by
  by_cases hm : x = x
  · exact Preorder.le_of_lt (cauchyDensity_pos R q h x hm)
  · rw [cauchyDensity_of_not_mem R q x hm]; exact le_refl 0

/-- The default parameters ⟨0, 1⟩ are valid. -/
theorem CauchyParam.default_valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] : (show CauchyParam R from ⟨0, 1⟩).Valid R := OrderedRing.zero_lt_one

/-- The data of `cauchy_distribution(RealType a = 0.0, RealType b = 1.0)`: density of /1, `min() = -rr.max`, `max() =
numeric_limits<RealType>::max()` (the support is all of `R`), default parameters ⟨0, 1⟩,
algorithm `step`. -/
noncomputable def cauchySpec (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : CauchyParam R → G → R × G) : RealDistSpec R (CauchyParam R) G where
  prob := cauchyDensity R
  glb _ := -rr.max
  lub _ := rr.max
  defaultParam := ⟨0, 1⟩
  valid q := q.Valid R
  default_valid := CauchyParam.default_valid R
  step := step

/-- The operations of `cauchy_distribution(RealType a = 0.0, RealType b = 1.0)`. -/
noncomputable def cauchyDist (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : CauchyParam R → G → R × G) :
    DistributionReq R R (CauchyParam R) Unit G := realDist (cauchySpec R rr step)

/-- `cauchy_distribution(RealType a = 0.0, RealType b = 1.0)`: the accessors return the parameters the object was constructed
with; `min()` returns `-rr.max` and `max()` returns `numeric_limits<RealType>::max()`. -/
theorem cauchyDist_min_max (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : CauchyParam R → G → R × G) (q : CauchyParam R) :
    DistributionReq.param (cauchyDist (R := R) rr step)
        (DistributionReq.fromParam (cauchyDist (R := R) rr step) q) = q
      ∧ DistributionReq.min (cauchyDist (R := R) rr step) (q, ()) = -rr.max
      ∧ DistributionReq.max (cauchyDist (R := R) rr step) (q, ()) = rr.max :=
  realDist_min_max (cauchySpec R rr step) q

/-- Every variate produced from valid parameters lies in `[-rr.max, numeric_limits<RealType>::max()]`. -/
theorem cauchyDist_call_within (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : CauchyParam R → G → R × G)
    (within : ∀ q g, q.Valid R → -rr.max ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max)
    (q : CauchyParam R) (g : G) (h : q.Valid R) :
    -rr.max ≤ (DistributionReq.call (cauchyDist (R := R) rr step) (q, ()) g).1
      ∧ (DistributionReq.call (cauchyDist (R := R) rr step) (q, ()) g).1 ≤ rr.max :=
  realDist_call_within (cauchySpec R rr step) within q g h

/-- [rand.dist]/1 for `cauchy_distribution(RealType a = 0.0, RealType b = 1.0)`: an algorithm that stays within the bounds and
produces sequences randomly distributed according to the density meets the
requirements of a random number distribution. -/
noncomputable def cauchyClassReq (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : CauchyParam R → G → R × G)
    (within : ∀ q g, q.Valid R → -rr.max ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max) (rnd : Randomness R R)
    (seq_random : ∀ (q : CauchyParam R) (g : G) (n : Nat), q.Valid R →
      rnd.Distributed (cauchyDensity R q)
        (DistributionReq.sequence (cauchyDist (R := R) rr step) (q, ()) g n))
    (seqWith_random : ∀ (q : CauchyParam R) (g : G) (n : Nat), q.Valid R →
      rnd.Distributed (cauchyDensity R q)
        (DistributionReq.sequenceWith (cauchyDist (R := R) rr step) q g n)) :
    MeetsClassReq (T := R) (P := CauchyParam R) (H := Unit) (G := G) rnd :=
  realClassReq (cauchySpec R rr step) within rnd seq_random seqWith_random ["a", "b"]

end Cauchy

section FisherF

variable {G : Type}

/-- The `param_type` of `fisher_f_distribution(RealType m = 1.0, RealType n = 1.0)`: `m`, `n`. -/
structure FisherFParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] where
  /-- `m`: the numerator degrees of freedom `m` -/
  m : R
  /-- `n`: the denominator degrees of freedom `n` -/
  n : R
  deriving Repr

noncomputable scoped instance decEqFisherFParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] : DecidableEq (FisherFParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `fisher_f_distribution(RealType m = 1.0, RealType n = 1.0)` ([rand.dist.norm.fisherf]): `0 < m` and `0 < n`. -/
noncomputable def FisherFParam.Valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : FisherFParam R) : Prop := 0 < q.m ∧ 0 < q.n

/-- [rand.dist.norm.fisherf]/1 with [rand.dist.general]/4: `RealFuncs.gamma ((q.m + q.n) / 2) / (RealFuncs.gamma (q.m / 2) * RealFuncs.gamma (q.n / 2)) * rpow (q.m / q.n) (q.m / 2) * rpow x (q.m / 2 - 1) * rpow (1 + q.m * x / q.n) (-((q.m + q.n) / 2))`
for `x > 0`, and `0` elsewhere. -/
noncomputable def fisherFDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : FisherFParam R) (x : R) : R :=
  outside (fun x => 0 < x) (fun x => RealFuncs.gamma ((q.m + q.n) / 2) / (RealFuncs.gamma (q.m / 2) * RealFuncs.gamma (q.n / 2)) * rpow (q.m / q.n) (q.m / 2) * rpow x (q.m / 2 - 1) * rpow (1 + q.m * x / q.n) (-((q.m + q.n) / 2))) x

/-- The density on its domain is the formula of /1. -/
theorem fisherFDensity_of_mem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : FisherFParam R) (x : R) (h : 0 < x) :
    fisherFDensity R q x = RealFuncs.gamma ((q.m + q.n) / 2) / (RealFuncs.gamma (q.m / 2) * RealFuncs.gamma (q.n / 2)) * rpow (q.m / q.n) (q.m / 2) * rpow x (q.m / 2 - 1) * rpow (1 + q.m * x / q.n) (-((q.m + q.n) / 2)) := outside_eq_self h

/-- [rand.dist.general]/4: the density is `0` outside its domain. -/
theorem fisherFDensity_of_not_mem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : FisherFParam R) (x : R) (h : ¬ 0 < x) :
    fisherFDensity R q x = 0 := outside_eq_zero h

/-- The density is positive on its domain for valid parameters. -/
theorem fisherFDensity_pos (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : FisherFParam R) (h : q.Valid) (x : R) (hx : 0 < x) :
    0 < fisherFDensity R q x := by
  rw [fisherFDensity_of_mem R q x hx]
  exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (div_pos (RealFuncs.gamma_pos _ (div_pos (by simp only [FisherFParam.Valid] at h; grind) two_pos)) (OrderedRing.mul_pos (RealFuncs.gamma_pos _ (div_pos (by simp only [FisherFParam.Valid] at h; exact h.1) two_pos)) (RealFuncs.gamma_pos _ (div_pos (by simp only [FisherFParam.Valid] at h; exact h.2) two_pos)))) (rpow_pos _)) (rpow_pos _)) (rpow_pos _)

/-- The density is non-negative for valid parameters. -/
theorem fisherFDensity_nonneg (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : FisherFParam R) (h : q.Valid) (x : R) :
    (0 : R) ≤ fisherFDensity R q x := by
  by_cases hm : 0 < x
  · exact Preorder.le_of_lt (fisherFDensity_pos R q h x hm)
  · rw [fisherFDensity_of_not_mem R q x hm]; exact le_refl 0

/-- The default parameters ⟨1, 1⟩ are valid. -/
theorem FisherFParam.default_valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] : (show FisherFParam R from ⟨1, 1⟩).Valid R := ⟨OrderedRing.zero_lt_one, OrderedRing.zero_lt_one⟩

/-- The data of `fisher_f_distribution(RealType m = 1.0, RealType n = 1.0)`: density of /1, `min() = 0`, `max() =
numeric_limits<RealType>::max()` (the support is `(0, ∞)`), default parameters ⟨1, 1⟩,
algorithm `step`. -/
noncomputable def fisherFSpec (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : FisherFParam R → G → R × G) : RealDistSpec R (FisherFParam R) G where
  prob := fisherFDensity R
  glb _ := 0
  lub _ := rr.max
  defaultParam := ⟨1, 1⟩
  valid q := q.Valid R
  default_valid := FisherFParam.default_valid R
  step := step

/-- The operations of `fisher_f_distribution(RealType m = 1.0, RealType n = 1.0)`. -/
noncomputable def fisherFDist (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : FisherFParam R → G → R × G) :
    DistributionReq R R (FisherFParam R) Unit G := realDist (fisherFSpec R rr step)

/-- `fisher_f_distribution(RealType m = 1.0, RealType n = 1.0)`: the accessors return the parameters the object was constructed
with; `min()` returns `0` and `max()` returns `numeric_limits<RealType>::max()`. -/
theorem fisherFDist_min_max (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : FisherFParam R → G → R × G) (q : FisherFParam R) :
    DistributionReq.param (fisherFDist (R := R) rr step)
        (DistributionReq.fromParam (fisherFDist (R := R) rr step) q) = q
      ∧ DistributionReq.min (fisherFDist (R := R) rr step) (q, ()) = 0
      ∧ DistributionReq.max (fisherFDist (R := R) rr step) (q, ()) = rr.max :=
  realDist_min_max (fisherFSpec R rr step) q

/-- Every variate produced from valid parameters lies in `[0, numeric_limits<RealType>::max()]`. -/
theorem fisherFDist_call_within (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : FisherFParam R → G → R × G)
    (within : ∀ q g, q.Valid R → 0 ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max)
    (q : FisherFParam R) (g : G) (h : q.Valid R) :
    0 ≤ (DistributionReq.call (fisherFDist (R := R) rr step) (q, ()) g).1
      ∧ (DistributionReq.call (fisherFDist (R := R) rr step) (q, ()) g).1 ≤ rr.max :=
  realDist_call_within (fisherFSpec R rr step) within q g h

/-- [rand.dist]/1 for `fisher_f_distribution(RealType m = 1.0, RealType n = 1.0)`: an algorithm that stays within the bounds and
produces sequences randomly distributed according to the density meets the
requirements of a random number distribution. -/
noncomputable def fisherFClassReq (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : FisherFParam R → G → R × G)
    (within : ∀ q g, q.Valid R → 0 ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max) (rnd : Randomness R R)
    (seq_random : ∀ (q : FisherFParam R) (g : G) (n : Nat), q.Valid R →
      rnd.Distributed (fisherFDensity R q)
        (DistributionReq.sequence (fisherFDist (R := R) rr step) (q, ()) g n))
    (seqWith_random : ∀ (q : FisherFParam R) (g : G) (n : Nat), q.Valid R →
      rnd.Distributed (fisherFDensity R q)
        (DistributionReq.sequenceWith (fisherFDist (R := R) rr step) q g n)) :
    MeetsClassReq (T := R) (P := FisherFParam R) (H := Unit) (G := G) rnd :=
  realClassReq (fisherFSpec R rr step) within rnd seq_random seqWith_random ["m", "n"]

end FisherF

section StudentT

variable {G : Type}

/-- The `param_type` of `student_t_distribution(RealType n = 1.0)`: `n`. -/
structure StudentTParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] where
  /-- `n`: the degrees of freedom `n` -/
  n : R
  deriving Repr

noncomputable scoped instance decEqStudentTParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] : DecidableEq (StudentTParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `student_t_distribution(RealType n = 1.0)` ([rand.dist.norm.studentt]): `0 < n`. -/
noncomputable def StudentTParam.Valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : StudentTParam R) : Prop := 0 < q.n

/-- [rand.dist.norm.studentt]/1 with [rand.dist.general]/4: `RealFuncs.gamma ((q.n + 1) / 2) / (RealFuncs.gamma (q.n / 2) * RealFuncs.sqrt (q.n * RealFuncs.pi)) * rpow (1 + sq x / q.n) (-((q.n + 1) / 2))`
for every `x` (the stated domain is all of `R`), and `0` elsewhere. -/
noncomputable def studentTDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : StudentTParam R) (x : R) : R :=
  outside (fun x => x = x) (fun x => RealFuncs.gamma ((q.n + 1) / 2) / (RealFuncs.gamma (q.n / 2) * RealFuncs.sqrt (q.n * RealFuncs.pi)) * rpow (1 + sq x / q.n) (-((q.n + 1) / 2))) x

/-- The density on its domain is the formula of /1. -/
theorem studentTDensity_of_mem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : StudentTParam R) (x : R) (h : x = x) :
    studentTDensity R q x = RealFuncs.gamma ((q.n + 1) / 2) / (RealFuncs.gamma (q.n / 2) * RealFuncs.sqrt (q.n * RealFuncs.pi)) * rpow (1 + sq x / q.n) (-((q.n + 1) / 2)) := outside_eq_self h

/-- [rand.dist.general]/4: the density is `0` outside its domain. -/
theorem studentTDensity_of_not_mem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : StudentTParam R) (x : R) (h : ¬ x = x) :
    studentTDensity R q x = 0 := outside_eq_zero h

/-- The density is positive on its domain for valid parameters. -/
theorem studentTDensity_pos (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : StudentTParam R) (h : q.Valid) (x : R) (hx : x = x) :
    0 < studentTDensity R q x := by
  rw [studentTDensity_of_mem R q x hx]
  exact OrderedRing.mul_pos (div_pos (RealFuncs.gamma_pos _ (div_pos (by simp only [StudentTParam.Valid] at h; grind) two_pos)) (OrderedRing.mul_pos (RealFuncs.gamma_pos _ (div_pos h two_pos)) (RealFuncs.sqrt_pos _ (OrderedRing.mul_pos h RealFuncs.pi_pos)))) (rpow_pos _)

/-- The density is non-negative for valid parameters. -/
theorem studentTDensity_nonneg (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : StudentTParam R) (h : q.Valid) (x : R) :
    (0 : R) ≤ studentTDensity R q x := by
  by_cases hm : x = x
  · exact Preorder.le_of_lt (studentTDensity_pos R q h x hm)
  · rw [studentTDensity_of_not_mem R q x hm]; exact le_refl 0

/-- The default parameters ⟨1⟩ are valid. -/
theorem StudentTParam.default_valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] : (show StudentTParam R from ⟨1⟩).Valid R := OrderedRing.zero_lt_one

/-- The data of `student_t_distribution(RealType n = 1.0)`: density of /1, `min() = -rr.max`, `max() =
numeric_limits<RealType>::max()` (the support is all of `R`), default parameters ⟨1⟩,
algorithm `step`. -/
noncomputable def studentTSpec (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : StudentTParam R → G → R × G) : RealDistSpec R (StudentTParam R) G where
  prob := studentTDensity R
  glb _ := -rr.max
  lub _ := rr.max
  defaultParam := ⟨1⟩
  valid q := q.Valid R
  default_valid := StudentTParam.default_valid R
  step := step

/-- The operations of `student_t_distribution(RealType n = 1.0)`. -/
noncomputable def studentTDist (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : StudentTParam R → G → R × G) :
    DistributionReq R R (StudentTParam R) Unit G := realDist (studentTSpec R rr step)

/-- `student_t_distribution(RealType n = 1.0)`: the accessors return the parameters the object was constructed
with; `min()` returns `-rr.max` and `max()` returns `numeric_limits<RealType>::max()`. -/
theorem studentTDist_min_max (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : StudentTParam R → G → R × G) (q : StudentTParam R) :
    DistributionReq.param (studentTDist (R := R) rr step)
        (DistributionReq.fromParam (studentTDist (R := R) rr step) q) = q
      ∧ DistributionReq.min (studentTDist (R := R) rr step) (q, ()) = -rr.max
      ∧ DistributionReq.max (studentTDist (R := R) rr step) (q, ()) = rr.max :=
  realDist_min_max (studentTSpec R rr step) q

/-- Every variate produced from valid parameters lies in `[-rr.max, numeric_limits<RealType>::max()]`. -/
theorem studentTDist_call_within (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : StudentTParam R → G → R × G)
    (within : ∀ q g, q.Valid R → -rr.max ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max)
    (q : StudentTParam R) (g : G) (h : q.Valid R) :
    -rr.max ≤ (DistributionReq.call (studentTDist (R := R) rr step) (q, ()) g).1
      ∧ (DistributionReq.call (studentTDist (R := R) rr step) (q, ()) g).1 ≤ rr.max :=
  realDist_call_within (studentTSpec R rr step) within q g h

/-- [rand.dist]/1 for `student_t_distribution(RealType n = 1.0)`: an algorithm that stays within the bounds and
produces sequences randomly distributed according to the density meets the
requirements of a random number distribution. -/
noncomputable def studentTClassReq (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (step : StudentTParam R → G → R × G)
    (within : ∀ q g, q.Valid R → -rr.max ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max) (rnd : Randomness R R)
    (seq_random : ∀ (q : StudentTParam R) (g : G) (n : Nat), q.Valid R →
      rnd.Distributed (studentTDensity R q)
        (DistributionReq.sequence (studentTDist (R := R) rr step) (q, ()) g n))
    (seqWith_random : ∀ (q : StudentTParam R) (g : G) (n : Nat), q.Valid R →
      rnd.Distributed (studentTDensity R q)
        (DistributionReq.sequenceWith (studentTDist (R := R) rr step) q g n)) :
    MeetsClassReq (T := R) (P := StudentTParam R) (H := Unit) (G := G) rnd :=
  realClassReq (studentTSpec R rr step) within rnd seq_random seqWith_random ["n"]

end StudentT

end CppStd.Numerics.Part03
