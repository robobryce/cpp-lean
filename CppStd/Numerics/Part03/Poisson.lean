import CppStd.Numerics.Part03.Classes

/-!
# [rand.dist.pois] Poisson distributions

`poisson_distribution`, `exponential_distribution`, `gamma_distribution`,
`weibull_distribution` and `extreme_value_distribution` with their probability
functions ([rand.dist.pois.poisson], [rand.dist.pois.exp],
[rand.dist.pois.gamma], [rand.dist.pois.weibull], [rand.dist.pois.extreme]),
their domains, constructor preconditions, default parameters and bounds. The
transcendental functions are the parameters of `RealFuncs`; normalization
integrals of the continuous densities and the Poisson series are infinite
sums/integrals and are not formalized.
-/

set_option linter.unusedSectionVars false

namespace CppStd.Numerics.Part03

open Lean Grind Std

section Poisson

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R] [RealFuncs R]
variable {G : Type}

/-- The `param_type` of `poisson_distribution`: the mean `μ`. -/
structure PoissonParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- `mean`: the parameter `μ`, also known as this distribution's mean. -/
  mean : R
  deriving Repr

noncomputable scoped instance decEqPoissonParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (PoissonParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `explicit poisson_distribution(double mean = 1.0)`
([rand.dist.pois.poisson]): `0 < mean`. -/
def PoissonParam.Valid {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : PoissonParam R) : Prop := 0 < q.mean

/-- [rand.dist.pois.poisson]/1 with [rand.dist.general]/4:
`P(i | μ) = e^{-μ} μ^i / i!` for `i ≥ 0`, and `0` elsewhere. -/
def poissonProb (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : PoissonParam R) (i : Int) : R :=
  outsideT (fun i => 0 ≤ i) (fun i => RealFuncs.exp (-q.mean) * q.mean ^ i.toNat / factR (R := R) i.toNat) i

theorem poissonProb_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : PoissonParam R} {i : Int} (h : 0 ≤ i) :
    poissonProb R q i = RealFuncs.exp (-q.mean) * q.mean ^ i.toNat / factR (R := R) i.toNat :=
  outsideT_eq_self h

theorem poissonProb_of_not_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : PoissonParam R} {i : Int} (h : ¬ 0 ≤ i) :
    poissonProb R q i = 0 := outsideT_eq_zero h

/-- The probabilities are positive on the domain for valid parameters. -/
theorem poissonProb_pos_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : PoissonParam R} (h : q.Valid) {i : Int}
    (hi : 0 ≤ i) : 0 < poissonProb R q i := by
  rw [poissonProb_of_mem hi]
  have hf : (0 : R) < factR (R := R) i.toNat := factR_pos _
  exact div_pos (OrderedRing.mul_pos (RealFuncs.exp_pos _) (pow_pos h _)) hf

/-- The probabilities are non-negative for valid parameters. -/
theorem poissonProb_nonneg {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : PoissonParam R) (h : q.Valid) (i : Int) :
    (0 : R) ≤ poissonProb R q i := by
  by_cases hm : 0 ≤ i
  · rw [poissonProb_of_mem hm]
    have hf : (0 : R) < factR (R := R) i.toNat := factR_pos _
    exact div_nonneg (OrderedRing.mul_nonneg (Preorder.le_of_lt (RealFuncs.exp_pos _))
      (pow_nonneg (Preorder.le_of_lt h) _)) hf
  · rw [poissonProb_of_not_mem hm]; exact le_refl 0

/-- The implementation-defined production algorithm of `poisson_distribution`
([rand.dist.general]/3). -/
structure PoissonAlgorithm (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (G : Type) where
  /-- The production step. -/
  step : PoissonParam R → G → Int × G
  /-- The algorithm only returns non-negative values ([rand.dist.pois.poisson]/1:
  `i ≥ 0`); the upper bound is `numeric_limits<IntType>::max()`. -/
  within : ∀ q g, q.Valid → 0 ≤ (step q g).1

/-- `result_type` of `poisson_distribution<IntType>` is the integer type. -/
def poissonResultType : CppType := .fundamental .int

theorem poissonResultType_arithmetic : poissonResultType.isArithmetic = true := rfl

/-- The operations of `poisson_distribution`: `P(i | μ)`, `min() = 0`,
`max() = numeric_limits<IntType>::max()`, default parameter `mean = 1.0`. -/
noncomputable def poissonDist (alg : PoissonAlgorithm R G) (ir : IntResult) :
    DistributionReq R Int (PoissonParam R) Unit G :=
  distOf poissonResultType poissonResultType_arithmetic (poissonProb R) (fun _ => 0)
    (fun _ => ir.max) ⟨1⟩ alg.step

/-- `poisson_distribution::mean()` returns the parameter the object was
constructed from; `min()` returns `0`, `max()` returns
`numeric_limits<IntType>::max()`. -/
theorem poissonDist_min_max (alg : PoissonAlgorithm R G) (ir : IntResult) (q : PoissonParam R) :
    DistributionReq.param (poissonDist (R := R) alg ir)
        (DistributionReq.fromParam (poissonDist (R := R) alg ir) q) = q
      ∧ DistributionReq.min (poissonDist (R := R) alg ir) (q, ()) = 0
      ∧ DistributionReq.max (poissonDist (R := R) alg ir) (q, ()) = ir.max :=
  ⟨distOf_param_eq _ _ _ _ _ _ _ q, (distOf_min_max _ _ _ _ _ _ _ q).1, (distOf_min_max _ _ _ _ _ _ _ q).2⟩

/-- [rand.dist]/1 for `poisson_distribution`. -/
noncomputable def poissonClassReq (alg : PoissonAlgorithm R G) (ir : IntResult)
    (ir_le : ∀ q g, q.Valid → (alg.step q g).1 ≤ ir.max) (rnd : Randomness Int R)
    (seq_random : ∀ (q : PoissonParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (poissonProb R q) (DistributionReq.sequence (poissonDist (R := R) alg ir) (q, ()) g n))
    (seqWith_random : ∀ (q : PoissonParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (poissonProb R q) (DistributionReq.sequenceWith (poissonDist (R := R) alg ir) q g n)) :
    MeetsClassReq (T := Int) (P := PoissonParam R) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit poissonResultType poissonResultType_arithmetic (poissonProb R) (fun _ => 0)
    (fun _ => ir.max) ⟨1⟩ alg.step rnd PoissonParam.Valid OrderedRing.zero_lt_one
    (fun q g hv => ⟨alg.within q g hv, ir_le q g hv⟩) seq_random seqWith_random ["mean"]

end Poisson

section Exponential

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R] [RealFuncs R]
variable {G : Type}

/-- The `param_type` of `exponential_distribution`: the parameter `λ`. -/
structure ExponentialParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- `lambda`: the rate `λ`. -/
  lambda : R
  deriving Repr

noncomputable scoped instance decEqExponentialParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (ExponentialParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `explicit exponential_distribution(RealType lambda)`
([rand.dist.pois.exp]): `0 < lambda`. -/
def ExponentialParam.Valid {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : ExponentialParam R) : Prop := 0 < q.lambda

/-- [rand.dist.pois.exp]/1 with [rand.dist.general]/4: `p(x | λ) = λ e^{-λx}`
for `x ≥ 0`, and `0` elsewhere. -/
noncomputable def exponentialDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : ExponentialParam R) (x : R) : R :=
  outside (fun x => 0 ≤ x) (fun x => q.lambda * RealFuncs.exp (-q.lambda * x)) x

theorem exponentialDensity_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : ExponentialParam R} {x : R} (h : 0 ≤ x) :
    exponentialDensity R q x = q.lambda * RealFuncs.exp (-q.lambda * x) := outside_eq_self h

theorem exponentialDensity_of_not_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : ExponentialParam R} {x : R}
    (h : ¬ 0 ≤ x) : exponentialDensity R q x = 0 := outside_eq_zero h

/-- The density is non-negative, and positive on `[0, ∞)` for valid parameters. -/
theorem exponentialDensity_pos_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : ExponentialParam R}
    (h : q.Valid) {x : R} (hx : 0 ≤ x) : 0 < exponentialDensity R q x := by
  rw [exponentialDensity_of_mem hx]
  exact OrderedRing.mul_pos h (RealFuncs.exp_pos _)

/-- The density is non-negative for valid parameters. -/
theorem exponentialDensity_nonneg {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : ExponentialParam R) (h : q.Valid) (x : R) :
    (0 : R) ≤ exponentialDensity R q x := by
  by_cases hm : 0 ≤ x
  · rw [exponentialDensity_of_mem hm]; exact Preorder.le_of_lt (OrderedRing.mul_pos h (RealFuncs.exp_pos _))
  · rw [exponentialDensity_of_not_mem hm]; exact le_refl 0

/-- The implementation-defined production algorithm of `exponential_distribution`
([rand.dist.general]/3). -/
structure ExponentialAlgorithm (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (G : Type) where
  /-- The production step. -/
  step : ExponentialParam R → G → R × G
  /-- The algorithm only returns positive values ([rand.dist.pois.exp]/1: `x > 0`). -/
  within : ∀ q g, q.Valid → 0 < (step q g).1

/-- `result_type` of `exponential_distribution<RealType>` is the floating type. -/
def exponentialResultType : CppType := .fundamental .double

theorem exponentialResultType_arithmetic : exponentialResultType.isArithmetic = true := rfl

/-- The operations of `exponential_distribution`: `p(x | λ)`, `min() = 0`,
`max() = numeric_limits<RealType>::max()`, default parameter `lambda = 1.0`. -/
noncomputable def exponentialDist (rr : RealResult R) (alg : ExponentialAlgorithm R G) :
    DistributionReq R R (ExponentialParam R) Unit G :=
  distOf exponentialResultType exponentialResultType_arithmetic (exponentialDensity R) (fun _ => 0)
    (fun _ => rr.max) ⟨1⟩ alg.step

/-- `exponential_distribution::lambda()` returns the parameter the object was
constructed from; `min()` returns `0` and `max()` returns
`numeric_limits<RealType>::max()`. -/
theorem exponentialDist_min_max (rr : RealResult R) (alg : ExponentialAlgorithm R G) (q : ExponentialParam R) :
    DistributionReq.param (exponentialDist (R := R) rr alg)
        (DistributionReq.fromParam (exponentialDist (R := R) rr alg) q) = q
      ∧ DistributionReq.min (exponentialDist (R := R) rr alg) (q, ()) = 0
      ∧ DistributionReq.max (exponentialDist (R := R) rr alg) (q, ()) = rr.max :=
  ⟨distOf_param_eq _ _ _ _ _ _ _ q, (distOf_min_max _ _ _ _ _ _ _ q).1, (distOf_min_max _ _ _ _ _ _ _ q).2⟩

/-- [rand.dist]/1 for `exponential_distribution`: the values produced are
`0 < x ≤ numeric_limits<RealType>::max()`. -/
noncomputable def exponentialClassReq (rr : RealResult R) (alg : ExponentialAlgorithm R G)
    (alg_le : ∀ q g, q.Valid → (alg.step q g).1 ≤ rr.max) (rnd : Randomness R R)
    (seq_random : ∀ (q : ExponentialParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (exponentialDensity R q)
        (DistributionReq.sequence (exponentialDist (R := R) rr alg) (q, ()) g n))
    (seqWith_random : ∀ (q : ExponentialParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (exponentialDensity R q)
        (DistributionReq.sequenceWith (exponentialDist (R := R) rr alg) q g n)) :
    MeetsClassReq (T := R) (P := ExponentialParam R) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit exponentialResultType exponentialResultType_arithmetic (exponentialDensity R)
    (fun _ => 0) (fun _ => rr.max) ⟨1⟩ alg.step rnd ExponentialParam.Valid OrderedRing.zero_lt_one
    (fun q g hv => ⟨Preorder.le_of_lt (alg.within q g hv), alg_le q g hv⟩) seq_random seqWith_random ["lambda"]

end Exponential

section Gamma

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R] [RealFuncs R]
variable {G : Type}

/-- The `param_type` of `gamma_distribution(RealType alpha, RealType beta = 1.0)`: `alpha`, `beta`. -/
structure GammaParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- `alpha`: the shape `α` -/
  alpha : R
  /-- `beta`: the scale `β` -/
  beta : R
  deriving Repr

noncomputable scoped instance decEqGammaParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (GammaParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `gamma_distribution(RealType alpha, RealType beta = 1.0)` ([Gamma]): `0 < alpha` and `0 < beta`. -/
def GammaParam.Valid {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : GammaParam R) : Prop := 0 < q.alpha ∧ 0 < q.beta

/-- [rand.dist.pois.gamma]/1 with [rand.dist.general]/4: `RealFuncs.exp (-x / q.beta) / (rpow q.beta q.alpha * RealFuncs.gamma q.alpha) * rpow x (q.alpha - 1)`
for ``x > 0``, and `0` elsewhere. -/
noncomputable def gammaDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : GammaParam R) (x : R) : R :=
  outside (fun x => 0 < x) (fun x => RealFuncs.exp (-x / q.beta) / (rpow q.beta q.alpha * RealFuncs.gamma q.alpha) * rpow x (q.alpha - 1)) x

theorem gammaDensity_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : GammaParam R} {x : R} (h : 0 < x) :
    gammaDensity R q x = RealFuncs.exp (-x / q.beta) / (rpow q.beta q.alpha * RealFuncs.gamma q.alpha) * rpow x (q.alpha - 1) := outside_eq_self h

theorem gammaDensity_of_not_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : GammaParam R} {x : R} (h : ¬ 0 < x) :
    gammaDensity R q x = 0 := outside_eq_zero h

/-- The density is positive on its domain for valid parameters. -/
theorem gammaDensity_pos_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : GammaParam R} (h : q.Valid) {x : R} (hx : 0 < x) :
    0 < gammaDensity R q x := by
  rw [gammaDensity_of_mem hx]
  exact OrderedRing.mul_pos (div_pos (RealFuncs.exp_pos _) (OrderedRing.mul_pos (rpow_pos _) (RealFuncs.gamma_pos _ h.1))) (rpow_pos _)

/-- The density is non-negative for valid parameters. -/
theorem gammaDensity_nonneg {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : GammaParam R) (h : q.Valid) (x : R) :
    (0 : R) ≤ gammaDensity R q x := by
  by_cases hm : 0 < x
  · rw [gammaDensity_of_mem hm]; exact Preorder.le_of_lt (by rw [← gammaDensity_of_mem hm]; exact gammaDensity_pos_of_mem h hm)
  · rw [gammaDensity_of_not_mem hm]; exact le_refl 0
/-- [rand.dist.pois.gamma]/1: at `x = 0` the factor `x^{α-1}` is `0` for `α > 1`,
`1` for `α = 1` and unbounded for `α < 1`; the density is therefore stated for
`x > 0` only and is `0` at the origin by [rand.dist.general]/4. -/
theorem gammaDensity_zero (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : GammaParam R) : gammaDensity R q 0 = 0 := by
  have h : ¬ (0 : R) < 0 := Preorder.lt_irrefl 0
  exact gammaDensity_of_not_mem h


/-- The implementation-defined production algorithm of `gamma_distribution(RealType alpha, RealType beta = 1.0)`
([rand.dist.general]/3). -/
structure GammaAlgorithm (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (G : Type) where
  /-- The production step. -/
  step : GammaParam R → G → R × G
  /-- The algorithm only returns positive values ([rand.dist.pois.gamma]/1: `x > 0`). -/
  within : ∀ q g, q.Valid → 0 ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max

/-- `result_type` of `gamma_distribution(RealType alpha, RealType beta = 1.0)` is the floating type. -/
def gammaResultType : CppType := .fundamental .double

theorem gammaResultType_arithmetic : gammaResultType.isArithmetic = true := rfl

/-- The operations of `gamma_distribution(RealType alpha, RealType beta = 1.0)`: `gammaDensity`, `min()` and `max()` as below, default
parameters ⟨1, 1⟩. -/
noncomputable def gammaDist (rr : RealResult R) (alg : GammaAlgorithm R rr G) :
    DistributionReq R R (GammaParam R) Unit G :=
  distOf gammaResultType gammaResultType_arithmetic (gammaDensity R) (fun q => 0) (fun q => rr.max)
    ⟨1, 1⟩ alg.step

/-- `["alpha", "beta"]` return the parameters the object was constructed from;
`min()` returns `0`, `max()` returns `numeric_limits<RealType>::max()`. -/
theorem gammaDist_min_max (rr : RealResult R) (alg : GammaAlgorithm R rr G) (q : GammaParam R) :
    DistributionReq.param (gammaDist (R := R) rr alg)
        (DistributionReq.fromParam (gammaDist (R := R) rr alg) q) = q
      ∧ DistributionReq.min (gammaDist (R := R) rr alg) (q, ()) = 0
      ∧ DistributionReq.max (gammaDist (R := R) rr alg) (q, ()) = rr.max :=
  ⟨distOf_param_eq _ _ _ _ _ _ _ q, (distOf_min_max _ _ _ _ _ _ _ q).1, (distOf_min_max _ _ _ _ _ _ _ q).2⟩

/-- [rand.dist]/1 for `gamma_distribution(RealType alpha, RealType beta = 1.0)`. -/
noncomputable def gammaClassReq (rr : RealResult R) (alg : GammaAlgorithm R rr G)
    (rnd : Randomness R R)
    (seq_random : ∀ (q : GammaParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (gammaDensity R q) (DistributionReq.sequence (gammaDist (R := R) rr alg) (q, ()) g n))
    (seqWith_random : ∀ (q : GammaParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (gammaDensity R q)
        (DistributionReq.sequenceWith (gammaDist (R := R) rr alg) q g n)) :
    MeetsClassReq (T := R) (P := GammaParam R) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit gammaResultType gammaResultType_arithmetic (gammaDensity R)
    (fun q => 0) (fun q => rr.max) ⟨1, 1⟩ alg.step rnd GammaParam.Valid (⟨OrderedRing.zero_lt_one, OrderedRing.zero_lt_one⟩)
    alg.within seq_random seqWith_random ["alpha", "beta"]

end Gamma

section Weibull

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R] [RealFuncs R]
variable {G : Type}

/-- The `param_type` of `weibull_distribution(RealType a, RealType b = 1.0)`: `a`, `b`. -/
structure WeibullParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- `a`: the shape `a` -/
  a : R
  /-- `b`: the scale `b` -/
  b : R
  deriving Repr

noncomputable scoped instance decEqWeibullParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (WeibullParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `weibull_distribution(RealType a, RealType b = 1.0)` ([Weibull]): `0 < a` and `0 < b`. -/
def WeibullParam.Valid {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : WeibullParam R) : Prop := 0 < q.a ∧ 0 < q.b

/-- [rand.dist.pois.weibull]/1 with [rand.dist.general]/4: `q.a / q.b * rpow (x / q.b) (q.a - 1) * RealFuncs.exp (-(rpow (x / q.b) q.a))`
for ``x ≥ 0``, and `0` elsewhere. -/
noncomputable def weibullDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : WeibullParam R) (x : R) : R :=
  outside (fun x => 0 < x) (fun x => q.a / q.b * rpow (x / q.b) (q.a - 1) * RealFuncs.exp (-(rpow (x / q.b) q.a))) x

theorem weibullDensity_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : WeibullParam R} {x : R} (h : 0 < x) :
    weibullDensity R q x = q.a / q.b * rpow (x / q.b) (q.a - 1) * RealFuncs.exp (-(rpow (x / q.b) q.a)) := outside_eq_self h

theorem weibullDensity_of_not_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : WeibullParam R} {x : R} (h : ¬ 0 < x) :
    weibullDensity R q x = 0 := outside_eq_zero h

/-- The density is positive on its domain for valid parameters. -/
theorem weibullDensity_pos_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : WeibullParam R} (h : q.Valid) {x : R} (hx : 0 < x) :
    0 < weibullDensity R q x := by
  rw [weibullDensity_of_mem hx]
  exact OrderedRing.mul_pos (OrderedRing.mul_pos (div_pos h.1 h.2) (rpow_pos _)) (RealFuncs.exp_pos _)

/-- The density is non-negative for valid parameters. -/
theorem weibullDensity_nonneg {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : WeibullParam R) (h : q.Valid) (x : R) :
    (0 : R) ≤ weibullDensity R q x := by
  by_cases hm : 0 < x
  · rw [weibullDensity_of_mem hm]; exact Preorder.le_of_lt (by rw [← weibullDensity_of_mem hm]; exact weibullDensity_pos_of_mem h hm)
  · rw [weibullDensity_of_not_mem hm]; exact le_refl 0

/-- The implementation-defined production algorithm of `weibull_distribution(RealType a, RealType b = 1.0)`
([rand.dist.general]/3). -/
structure WeibullAlgorithm (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (G : Type) where
  /-- The production step. -/
  step : WeibullParam R → G → R × G
  /-- The algorithm only returns non-negative values ([rand.dist.pois.weibull]/1: `x ≥ 0`). -/
  within : ∀ q g, q.Valid → 0 ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max

/-- `result_type` of `weibull_distribution(RealType a, RealType b = 1.0)` is the floating type. -/
def weibullResultType : CppType := .fundamental .double

theorem weibullResultType_arithmetic : weibullResultType.isArithmetic = true := rfl

/-- The operations of `weibull_distribution(RealType a, RealType b = 1.0)`: `weibullDensity`, `min()` and `max()` as below, default
parameters ⟨1, 1⟩. -/
noncomputable def weibullDist (rr : RealResult R) (alg : WeibullAlgorithm R rr G) :
    DistributionReq R R (WeibullParam R) Unit G :=
  distOf weibullResultType weibullResultType_arithmetic (weibullDensity R) (fun q => 0) (fun q => rr.max)
    ⟨1, 1⟩ alg.step

/-- `["a", "b"]` return the parameters the object was constructed from;
`min()` returns `0`, `max()` returns `numeric_limits<RealType>::max()`. -/
theorem weibullDist_min_max (rr : RealResult R) (alg : WeibullAlgorithm R rr G) (q : WeibullParam R) :
    DistributionReq.param (weibullDist (R := R) rr alg)
        (DistributionReq.fromParam (weibullDist (R := R) rr alg) q) = q
      ∧ DistributionReq.min (weibullDist (R := R) rr alg) (q, ()) = 0
      ∧ DistributionReq.max (weibullDist (R := R) rr alg) (q, ()) = rr.max :=
  ⟨distOf_param_eq _ _ _ _ _ _ _ q, (distOf_min_max _ _ _ _ _ _ _ q).1, (distOf_min_max _ _ _ _ _ _ _ q).2⟩

/-- [rand.dist]/1 for `weibull_distribution(RealType a, RealType b = 1.0)`. -/
noncomputable def weibullClassReq (rr : RealResult R) (alg : WeibullAlgorithm R rr G)
    (rnd : Randomness R R)
    (seq_random : ∀ (q : WeibullParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (weibullDensity R q) (DistributionReq.sequence (weibullDist (R := R) rr alg) (q, ()) g n))
    (seqWith_random : ∀ (q : WeibullParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (weibullDensity R q)
        (DistributionReq.sequenceWith (weibullDist (R := R) rr alg) q g n)) :
    MeetsClassReq (T := R) (P := WeibullParam R) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit weibullResultType weibullResultType_arithmetic (weibullDensity R)
    (fun q => 0) (fun q => rr.max) ⟨1, 1⟩ alg.step rnd WeibullParam.Valid (⟨OrderedRing.zero_lt_one, OrderedRing.zero_lt_one⟩)
    alg.within seq_random seqWith_random ["a", "b"]

end Weibull

section Extreme

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R] [RealFuncs R]
variable {G : Type}

/-- The `param_type` of `extreme_value_distribution(RealType a = 0.0, RealType b = 1.0)`: `a`, `b`. -/
structure ExtremeParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- `a`: the location `a` -/
  a : R
  /-- `b`: the scale `b` -/
  b : R
  deriving Repr

noncomputable scoped instance decEqExtremeParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (ExtremeParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `extreme_value_distribution(RealType a = 0.0, RealType b = 1.0)` ([Extreme]): `0 < b`. -/
def ExtremeParam.Valid {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : ExtremeParam R) : Prop := 0 < q.b

/-- [rand.dist.pois.extreme]/1 with [rand.dist.general]/4: `RealFuncs.exp ((q.a - x) / q.b - RealFuncs.exp ((q.a - x) / q.b)) / q.b`
for ``x``, and `0` elsewhere. -/
noncomputable def extremeDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : ExtremeParam R) (x : R) : R :=
  outside (fun x => x = x) (fun x => RealFuncs.exp ((q.a - x) / q.b - RealFuncs.exp ((q.a - x) / q.b)) / q.b) x

theorem extremeDensity_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : ExtremeParam R} {x : R} (h : x = x) :
    extremeDensity R q x = RealFuncs.exp ((q.a - x) / q.b - RealFuncs.exp ((q.a - x) / q.b)) / q.b := outside_eq_self h

theorem extremeDensity_of_not_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : ExtremeParam R} {x : R} (h : ¬ x = x) :
    extremeDensity R q x = 0 := outside_eq_zero h

/-- The density is positive on its domain for valid parameters. -/
theorem extremeDensity_pos_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] {q : ExtremeParam R} (h : q.Valid) {x : R} (hx : x = x) :
    0 < extremeDensity R q x := by
  rw [extremeDensity_of_mem hx]
  exact div_pos (RealFuncs.exp_pos _) h

/-- The density is non-negative for valid parameters. -/
theorem extremeDensity_nonneg {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (q : ExtremeParam R) (h : q.Valid) (x : R) :
    (0 : R) ≤ extremeDensity R q x := by
  by_cases hm : x = x
  · rw [extremeDensity_of_mem hm]; exact Preorder.le_of_lt (by rw [← extremeDensity_of_mem hm]; exact extremeDensity_pos_of_mem h hm)
  · rw [extremeDensity_of_not_mem hm]; exact le_refl 0

/-- The implementation-defined production algorithm of `extreme_value_distribution(RealType a = 0.0, RealType b = 1.0)`
([rand.dist.general]/3). -/
structure ExtremeAlgorithm (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] [RealFuncs R] (rr : RealResult R) (G : Type) where
  /-- The production step. -/
  step : ExtremeParam R → G → R × G
  /-- The algorithm returns real values ([rand.dist.pois.extreme]/1). -/
  within : ∀ q g, q.Valid → -rr.max ≤ (step q g).1 ∧ (step q g).1 ≤ rr.max

/-- `result_type` of `extreme_value_distribution(RealType a = 0.0, RealType b = 1.0)` is the floating type. -/
def extremeResultType : CppType := .fundamental .double

theorem extremeResultType_arithmetic : extremeResultType.isArithmetic = true := rfl

/-- The operations of `extreme_value_distribution(RealType a = 0.0, RealType b = 1.0)`: `extremeDensity`, `min()` and `max()` as below, default
parameters ⟨0, 1⟩. -/
noncomputable def extremeDist (rr : RealResult R) (alg : ExtremeAlgorithm R rr G) :
    DistributionReq R R (ExtremeParam R) Unit G :=
  distOf extremeResultType extremeResultType_arithmetic (extremeDensity R) (fun q => -rr.max) (fun q => rr.max)
    ⟨0, 1⟩ alg.step

/-- `["a", "b"]` return the parameters the object was constructed from;
`min()` returns `-numeric_limits<RealType>::max()`, `max()` returns `numeric_limits<RealType>::max()` (the support is all of `R`). -/
theorem extremeDist_min_max (rr : RealResult R) (alg : ExtremeAlgorithm R rr G) (q : ExtremeParam R) :
    DistributionReq.param (extremeDist (R := R) rr alg)
        (DistributionReq.fromParam (extremeDist (R := R) rr alg) q) = q
      ∧ DistributionReq.min (extremeDist (R := R) rr alg) (q, ()) = -rr.max
      ∧ DistributionReq.max (extremeDist (R := R) rr alg) (q, ()) = rr.max :=
  ⟨distOf_param_eq _ _ _ _ _ _ _ q, (distOf_min_max _ _ _ _ _ _ _ q).1, (distOf_min_max _ _ _ _ _ _ _ q).2⟩

/-- [rand.dist]/1 for `extreme_value_distribution(RealType a = 0.0, RealType b = 1.0)`. -/
noncomputable def extremeClassReq (rr : RealResult R) (alg : ExtremeAlgorithm R rr G)
    (rnd : Randomness R R)
    (seq_random : ∀ (q : ExtremeParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (extremeDensity R q) (DistributionReq.sequence (extremeDist (R := R) rr alg) (q, ()) g n))
    (seqWith_random : ∀ (q : ExtremeParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (extremeDensity R q)
        (DistributionReq.sequenceWith (extremeDist (R := R) rr alg) q g n)) :
    MeetsClassReq (T := R) (P := ExtremeParam R) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit extremeResultType extremeResultType_arithmetic (extremeDensity R)
    (fun q => -rr.max) (fun q => rr.max) ⟨0, 1⟩ alg.step rnd ExtremeParam.Valid (OrderedRing.zero_lt_one)
    alg.within seq_random seqWith_random ["a", "b"]

end Extreme


end CppStd.Numerics.Part03
