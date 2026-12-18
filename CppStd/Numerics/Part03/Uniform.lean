import CppStd.Numerics.Part03.Classes

/-!
# [rand.dist.uni] Uniform distributions

[rand.dist.uni.int] `uniform_int_distribution<IntType>` produces integers `i`
with `a ≤ i ≤ b` according to the constant discrete probability function
`P(i | a,b) = 1 / (b - a + 1)`; [rand.dist.uni.real] `uniform_real_distribution<RealType>`
produces numbers `x` with `a ≤ x < b` according to the constant density
`p(x | a,b) = 1 / (b - a)`. The algorithms producing the variates are
implementation-defined ([rand.dist.general]/3) and are parameters here; the
probability functions, their domains, the bounds `min()`/`max()`, the default
parameters and the constructor preconditions are formalized, and the total
probability of the discrete case is proved.
-/

set_option linter.unusedSectionVars false

namespace CppStd.Numerics.Part03

open Lean Grind Std

section UniformInt

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R]
variable {G : Type}

/-- The `param_type` of `uniform_int_distribution`: the two parameters `a`
and `b` ([rand.dist.uni.int], synopsis and the constructor remarks). -/
structure UniformIntParam where
  /-- `a`: lower bound. -/
  a : Int
  /-- `b`: upper bound. -/
  b : Int
  deriving Repr, DecidableEq, Inhabited

/-- The precondition of `explicit uniform_int_distribution(IntType a, IntType b)`
([rand.dist.uni.int]): `a ≤ b`. -/
def UniformIntParam.Valid (p : UniformIntParam) : Prop := p.a ≤ p.b

/-- The number of values in the range `[a, b]`, `b - a + 1`. -/
def UniformIntParam.count (p : UniformIntParam) : Int := p.b - p.a + 1

/-- The number of integers in `[a, b]` is positive when `a ≤ b`. -/
theorem UniformIntParam.count_pos (p : UniformIntParam) (h : p.Valid) : 0 < p.count := by
  show 0 < p.b - p.a + 1
  have : p.a ≤ p.b := h
  omega

/-- [rand.dist.uni.int]/1 with [rand.dist.general]/4: the constant discrete
probability function `P(i | a,b) = 1 / (b - a + 1)` on `a ≤ i ≤ b`, and `0`
elsewhere. -/
def uniformIntProb (p : UniformIntParam) (i : Int) : R :=
  outsideT (fun i => p.a ≤ i ∧ i ≤ p.b) (fun _ => 1 / intR (R := R) p.count) i

/-- [rand.dist.uni.int]/1: `P(i | a,b)` is the constant `1 / (b - a + 1)` on
its domain. -/
theorem uniformIntProb_of_mem {p : UniformIntParam} {i : Int} (h : p.a ≤ i ∧ i ≤ p.b) :
    uniformIntProb (R := R) p i = 1 / intR (R := R) p.count := outsideT_eq_self h

/-- [rand.dist.general]/4: `P(i | a,b) = 0` outside `a ≤ i ≤ b`. -/
theorem uniformIntProb_of_not_mem {p : UniformIntParam} {i : Int} (h : ¬ (p.a ≤ i ∧ i ≤ p.b)) :
    uniformIntProb (R := R) p i = 0 := outsideT_eq_zero h

/-- The probabilities are positive on the domain when the parameters are valid. -/
theorem uniformIntProb_pos_of_mem {p : UniformIntParam} (hv : p.Valid) {i : Int}
    (h : p.a ≤ i ∧ i ≤ p.b) : 0 < uniformIntProb (R := R) p i := by
  rw [uniformIntProb_of_mem h]
  exact one_div_pos (intR_pos (p.count_pos hv))

/-- A value has positive probability exactly when it lies in `[a, b]`
(valid parameters): the support of the distribution is the range of the
parameters, so `d(g)` returns only values `a ≤ v ≤ b` ([rand.req.dist]/1). -/
theorem uniformIntProb_pos_iff {p : UniformIntParam} (hv : p.Valid) (i : Int) :
    0 < uniformIntProb (R := R) p i ↔ (p.a ≤ i ∧ i ≤ p.b) := by
  constructor
  · intro h
    by_cases hm : p.a ≤ i ∧ i ≤ p.b
    · exact hm
    · rw [uniformIntProb_of_not_mem hm] at h; exact (Preorder.lt_irrefl 0 h).elim
  · exact uniformIntProb_pos_of_mem hv

/-- The probabilities are non-negative when the parameters are valid. -/
theorem uniformIntProb_nonneg (p : UniformIntParam) (hv : p.Valid) (i : Int) :
    (0 : R) ≤ uniformIntProb (R := R) p i := by
  by_cases hm : p.a ≤ i ∧ i ≤ p.b
  · exact Preorder.le_of_lt (uniformIntProb_pos_of_mem hv hm)
  · rw [uniformIntProb_of_not_mem hm]; exact le_refl 0

/-- [rand.dist.uni.int]/1: the probabilities of all values sum to one when the
parameters are valid: there are `b - a + 1` values, each of probability
`1 / (b - a + 1)`. -/
theorem uniformIntProb_total (p : UniformIntParam) (h : p.Valid) :
    sumNat (fun k => uniformIntProb (R := R) p (p.a + (k : Int))) p.count.toNat = 1 := by
  have hpos : 0 < p.count := p.count_pos h
  have hin : ∀ k : Nat, k < p.count.toNat → p.a ≤ p.a + (k : Int) ∧ p.a + (k : Int) ≤ p.b := by
    intro k hk
    have hk' : (k : Int) < p.b - p.a + 1 := by
      have hc : 0 ≤ p.b - p.a + 1 := Preorder.le_of_lt (p.count_pos h)
      have h1 := (Int.le_toNat hc).mp (Nat.succ_le_of_lt hk)
      have : p.b - p.a + 1 = p.count := rfl
      omega
    have hab : p.a ≤ p.b := h
    constructor <;> omega
  rw [sumNat_congr_lt (f := fun k => uniformIntProb (R := R) p (p.a + (k : Int)))
        (g := fun _ => 1 / intR (R := R) p.count) (fun k hk => uniformIntProb_of_mem (hin k hk))]
  rw [sumNat_const, intR_toNat R (Preorder.le_of_lt hpos), Field.div_eq_mul_inv, Semiring.one_mul]
  show natR (R := R) p.count.toNat * (natR (R := R) p.count.toNat)⁻¹ = 1
  have hn : natR (R := R) p.count.toNat ≠ 0 := by
    rw [← intR_toNat R (Preorder.le_of_lt hpos)]
    exact intR_ne_zero_of_pos hpos
  exact Field.mul_inv_cancel hn

/-- The implementation-defined production algorithm of `uniform_int_distribution`
([rand.dist.general]/3): one invocation of `d(g)` for parameters `p` consumes
`g` and returns a variate with the advanced engine. -/
structure UniformIntAlgorithm (G : Type) where
  /-- The production step: parameters, engine, variate and advanced engine. -/
  step : UniformIntParam → G → Int × G
  /-- The algorithm only returns values in the range of the parameters:
  `min() ≤ d(g) ≤ max()` for `a ≤ b` ([rand.dist.uni.int]/1). -/
  within : ∀ p g, p.Valid → p.a ≤ (step p g).1 ∧ (step p g).1 ≤ p.b

/-- The `result_type` of `uniform_int_distribution<IntType>`: the integer type
`IntType` ([rand.dist.uni.int], synopsis). -/
def uniformIntResultType : CppType := .fundamental .int

theorem uniformIntResultType_arithmetic : uniformIntResultType.isArithmetic = true := rfl

/-- The operations of `uniform_int_distribution` as a random number
distribution: `P(i | a,b)` of /1, `min() = a`, `max() = b`, default parameters
`a = 0`, `b = numeric_limits<IntType>::max()`. -/
def uniformIntDist (alg : UniformIntAlgorithm G) (ir : IntResult) :
    DistributionReq R Int UniformIntParam Unit G :=
  distOf uniformIntResultType uniformIntResultType_arithmetic uniformIntProb (fun p => p.a) (fun p => p.b)
    ⟨0, ir.max⟩ alg.step

/-- The default parameters `uniform_int_distribution(0)` satisfy the
precondition `0 ≤ numeric_limits<IntType>::max()`. -/
theorem uniformIntDist_default_valid (ir : IntResult) : (⟨0, ir.max⟩ : UniformIntParam).Valid := by
  show (0 : Int) ≤ ir.max
  exact ir.max_nonneg

/-- `uniform_int_distribution::a()` and `b()` return the parameters the
object was constructed from. -/
theorem uniformIntDist_a_b (alg : UniformIntAlgorithm G) (ir : IntResult) (p : UniformIntParam) :
    (DistributionReq.param (uniformIntDist (R := R) alg ir)
      (DistributionReq.fromParam (uniformIntDist (R := R) alg ir) p)) = p :=
  distOf_param_eq _ _ _ _ _ _ _ p

/-- `uniform_int_distribution::min()` returns `a` and `max()` returns `b`. -/
theorem uniformIntDist_min_max (alg : UniformIntAlgorithm G) (ir : IntResult) (p : UniformIntParam) :
    DistributionReq.min (uniformIntDist (R := R) alg ir) (p, ()) = p.a
      ∧ DistributionReq.max (uniformIntDist (R := R) alg ir) (p, ()) = p.b :=
  distOf_min_max _ _ _ _ _ _ _ p

/-- [rand.dist]/1: an instantiation of `uniform_int_distribution` with an
algorithm that stays within `[a, b]` and produces sequences randomly
distributed according to `P(i | a,b)` meets the requirements of a random
number distribution. -/
def uniformIntClassReq (alg : UniformIntAlgorithm G) (ir : IntResult) (rnd : Randomness Int R)
    (seq_random : ∀ (p : UniformIntParam) (g : G) (n : Nat), p.Valid →
      rnd.Distributed (uniformIntProb (R := R) p)
        (DistributionReq.sequence (uniformIntDist (R := R) alg ir) (p, ()) g n))
    (seqWith_random : ∀ (p : UniformIntParam) (g : G) (n : Nat), p.Valid →
      rnd.Distributed (uniformIntProb (R := R) p)
        (DistributionReq.sequenceWith (uniformIntDist (R := R) alg ir) p g n)) :
    MeetsClassReq (T := Int) (P := UniformIntParam) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit uniformIntResultType uniformIntResultType_arithmetic uniformIntProb (fun p => p.a)
    (fun p => p.b) ⟨0, ir.max⟩ alg.step rnd UniformIntParam.Valid (uniformIntDist_default_valid ir)
    alg.within seq_random seqWith_random ["a", "b"]

/-- Every variate produced from valid parameters is in the support of the
probability function: the algorithm never produces a value of probability `0`
([rand.req.dist]/1). -/
theorem uniformInt_call_mem (alg : UniformIntAlgorithm G) (ir : IntResult) {p : UniformIntParam}
    (hp : p.Valid) (g : G) :
    p.a ≤ (DistributionReq.call (uniformIntDist (R := R) alg ir) (p, ()) g).1
      ∧ (DistributionReq.call (uniformIntDist (R := R) alg ir) (p, ()) g).1 ≤ p.b := by
  simp only [uniformIntDist]
  rw [distOf_call]
  exact alg.within p g hp


end UniformInt

section UniformReal

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R]
variable {G : Type} (rr : RealResult R)

/-- `numeric_limits<RealType>::max()` bounds `b - a` in the precondition of the
constructor of `uniform_real_distribution`. -/
structure UniformRealParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] where
  /-- `a`: lower bound. -/
  a : R
  /-- `b`: upper bound. -/
  b : R
  deriving Repr

/-- The precondition of `explicit uniform_real_distribution(RealType a, RealType b)`
([rand.dist.uni.real]): `a ≤ b` and `b - a ≤ numeric_limits<RealType>::max()`. -/
def UniformRealParam.Valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (rr : RealResult R) (p : UniformRealParam R) : Prop :=
  p.a ≤ p.b ∧ p.b - p.a ≤ rr.max

/-- [rand.dist.uni.real]/1 with [rand.dist.general]/4: the constant probability
density function `p(x | a,b) = 1 / (b - a)` on `a ≤ x < b`, and `0` elsewhere. -/
noncomputable def uniformRealDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (p : UniformRealParam R) (x : R) : R :=
  outside (fun x => p.a ≤ x ∧ x < p.b) (fun _ => 1 / (p.b - p.a)) x

/-- [rand.dist.uni.real]/1: the density is constant on `[a, b)`. -/
theorem uniformRealDensity_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] {p : UniformRealParam R} {x : R} (h : p.a ≤ x ∧ x < p.b) :
    uniformRealDensity R p x = 1 / (p.b - p.a) := outside_eq_self h

/-- [rand.dist.general]/4: the density is `0` outside `[a, b)`. -/
theorem uniformRealDensity_of_not_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] {p : UniformRealParam R} {x : R}
    (h : ¬ (p.a ≤ x ∧ x < p.b)) : uniformRealDensity R p x = 0 := outside_eq_zero h

/-- The density is positive on `[a, b)` when `a < b`, and non-negative whenever
`a ≤ b`. -/
theorem uniformRealDensity_pos {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] {p : UniformRealParam R} (ha : p.a < p.b) {x : R}
    (h : p.a ≤ x ∧ x < p.b) : 0 < uniformRealDensity R p x := by
  rw [uniformRealDensity_of_mem h]
  exact one_div_pos (by rw [Ring.sub_eq_add_neg]; grind)

/-- [rand.dist.uni.real]/1, note: `p(x | a,b)` is undefined when `a == b`: the
denominator `b - a` vanishes, so the formula has no value there. -/
theorem uniformRealParam_den_zero_of_eq {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] {p : UniformRealParam R} (h : p.a = p.b) :
    p.b - p.a = 0 := by rw [h]; grind

/-- The precondition of the constructor admits `a == b` (only `a ≤ b` is
required), so the density is undefined for a valid parameter set; the
distribution then produces only the value `a`. -/
theorem uniformRealParam_valid_of_eq {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (rr : RealResult R) {p : UniformRealParam R}
    (h : p.a = p.b) : p.Valid R rr := by
  refine ⟨h ▸ le_refl p.b, ?_⟩
  have h0 : p.b - p.a = (0 : R) := by rw [h]; grind
  rw [h0]
  exact Preorder.le_of_lt rr.max_pos

/-- The default parameters `uniform_real_distribution(0.0, 1.0)` are valid. -/
theorem uniformRealParam_default_valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (rr : RealResult R) :
    UniformRealParam.Valid R rr ⟨0, 1⟩ := by
  refine ⟨?_, ?_⟩
  · exact Preorder.le_of_lt OrderedRing.zero_lt_one
  · rw [show (1 : R) - 0 = 1 from by grind]
    exact rr.one_le_max
/-- Equality of parameter sets (pairs of reals) is decided classically; it is
only needed to form the `DistributionReq` of the class. -/
noncomputable scoped instance decEqUniformRealParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (UniformRealParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The implementation-defined production algorithm of `uniform_real_distribution`
([rand.dist.general]/3). -/
structure UniformRealAlgorithm (rr : RealResult R) (G : Type) where
  /-- The production step. -/
  step : UniformRealParam R → G → R × G
  /-- The algorithm only returns values in `[a, b)` for valid parameters
  ([rand.dist.uni.real]/1): `rr` is `numeric_limits<RealType>::max()`. -/
  within : ∀ p g, p.Valid R rr → p.a ≤ (step p g).1 ∧ (step p g).1 < p.b

/-- The `result_type` of `uniform_real_distribution<RealType>`: the floating
type `RealType`, modeled by `R`. -/
def uniformRealResultType : CppType := .fundamental .double

theorem uniformRealResultType_arithmetic : uniformRealResultType.isArithmetic = true := rfl

/-- The operations of `uniform_real_distribution`: density of /1, `min() = a`,
`max() = b`, default parameters `a = 0.0`, `b = 1.0`. -/
noncomputable def uniformRealDist (rr : RealResult R) (alg : UniformRealAlgorithm rr G) :
    DistributionReq R R (UniformRealParam R) Unit G :=
  distOf uniformRealResultType uniformRealResultType_arithmetic (uniformRealDensity R) (fun p => p.a)
    (fun p => p.b) ⟨0, 1⟩ alg.step

/-- `uniform_real_distribution::min()` returns `a` and `max()` returns `b`;
`a()` and `b()` return the parameters the object was constructed from. -/
theorem uniformRealDist_min_max (rr : RealResult R) (alg : UniformRealAlgorithm rr G) (p : UniformRealParam R) :
    DistributionReq.min (uniformRealDist (R := R) rr alg) (p, ()) = p.a
      ∧ DistributionReq.max (uniformRealDist (R := R) rr alg) (p, ()) = p.b
      ∧ DistributionReq.param (uniformRealDist (R := R) rr alg)
          (DistributionReq.fromParam (uniformRealDist (R := R) rr alg) p) = p := by
  simp only [uniformRealDist]
  exact ⟨rfl, rfl, rfl⟩

/-- [rand.dist]/1 for `uniform_real_distribution`. -/
noncomputable def uniformRealClassReq (rr : RealResult R) (alg : UniformRealAlgorithm rr G) (rnd : Randomness R R)
    (seq_random : ∀ (p : UniformRealParam R) (g : G) (n : Nat), p.Valid R rr →
      rnd.Distributed (uniformRealDensity R p)
        (DistributionReq.sequence (uniformRealDist (R := R) rr alg) (p, ()) g n))
    (seqWith_random : ∀ (p : UniformRealParam R) (g : G) (n : Nat), p.Valid R rr →
      rnd.Distributed (uniformRealDensity R p)
        (DistributionReq.sequenceWith (uniformRealDist (R := R) rr alg) p g n)) :
    MeetsClassReq (T := R) (P := UniformRealParam R) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit uniformRealResultType uniformRealResultType_arithmetic (uniformRealDensity R) (fun p => p.a)
    (fun p => p.b) ⟨0, 1⟩ alg.step rnd (fun p => p.Valid R rr) (uniformRealParam_default_valid R rr)
    (fun p g h => ⟨(alg.within p g h).1, Preorder.le_of_lt (alg.within p g h).2⟩)
    seq_random seqWith_random ["a", "b"]


end UniformReal

end CppStd.Numerics.Part03
