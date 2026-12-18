import CppStd.Numerics.Part03.Classes

/-!
# [rand.dist.bern] Bernoulli distributions

`bernoulli_distribution`, `binomial_distribution`, `geometric_distribution`
and `negative_binomial_distribution` with their discrete probability
functions ([rand.dist.bern.bernoulli], [rand.dist.bern.bin],
[rand.dist.bern.geo], [rand.dist.bern.negbin]), their domains, the
constructor preconditions, the default parameters and the bounds. The total
probabilities of the Bernoulli and binomial distributions and the finite sums
of the geometric distribution are proved; the full geometric series and the
negative binomial series are infinite sums, which are not formalized here.
-/

set_option linter.unusedSectionVars false

namespace CppStd.Numerics.Part03

open Lean Grind Std

section Bernoulli

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R]
variable {G : Type}

/-- The order on `bool` used for `min()`/`max()` of `bernoulli_distribution`:
`false ≤ true`. -/
instance LEBool : LE Bool := ⟨fun a b => a = true → b = true⟩

theorem Bool.false_le (b : Bool) : false ≤ b := fun h => Bool.noConfusion h

theorem Bool.le_true (b : Bool) : b ≤ true := fun _ => rfl

/-- The `param_type` of `bernoulli_distribution`: the parameter `p`. -/
structure BernoulliParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- `p`: the probability of `true`. -/
  p : R
  deriving Repr

/-- Equality of parameters is decided classically (needed to form the
`DistributionReq`). -/
noncomputable scoped instance decEqBernoulliParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (BernoulliParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `explicit bernoulli_distribution(double p = 0.5)`
([rand.dist.bern.bernoulli]): `0 ≤ p ≤ 1`. -/
def BernoulliParam.Valid {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (p : BernoulliParam R) : Prop := 0 ≤ p.p ∧ p.p ≤ 1

/-- [rand.dist.bern.bernoulli]/1: the discrete probability function
`P(b | p) = p` if `b` is `true`, `1 - p` if `b` is `false`. -/
def bernoulliProb (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (p : BernoulliParam R) : Bool → R
  | true => p.p
  | false => 1 - p.p

theorem bernoulliProb_true (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (p : BernoulliParam R) : bernoulliProb R p true = p.p := rfl

theorem bernoulliProb_false (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (p : BernoulliParam R) : bernoulliProb R p false = 1 - p.p := rfl

/-- The two outcomes exhaust the probability: `P(true | p) + P(false | p) = 1`. -/
theorem bernoulliProb_total (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (p : BernoulliParam R) :
    bernoulliProb R p true + bernoulliProb R p false = 1 := by
  rw [bernoulliProb_true, bernoulliProb_false]; grind

/-- The probabilities are non-negative for valid parameters. -/
theorem bernoulliProb_nonneg {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] {p : BernoulliParam R} (h : p.Valid) (b : Bool) :
    (0 : R) ≤ bernoulliProb R p b := by
  cases b with
  | true => exact h.1
  | false => rw [bernoulliProb_false]; have := h.2; grind

/-- The support: `true` has positive probability iff `p ≠ 0` (for `0 ≤ p`). -/
theorem bernoulliProb_pos_true_iff {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] {p : BernoulliParam R} (hp : 0 ≤ p.p) :
    0 < bernoulliProb R p true ↔ p.p ≠ 0 := by
  rw [bernoulliProb_true]
  exact ⟨ne_zero_of_pos (R := R), pos_of_ne_zero (R := R) hp⟩

/-- `false` has positive probability iff `p ≠ 1` (for `p ≤ 1`). -/
theorem bernoulliProb_pos_false_iff {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] {p : BernoulliParam R} (hp : p.p ≤ 1) :
    0 < bernoulliProb R p false ↔ p.p ≠ 1 := by
  rw [bernoulliProb_false]
  constructor
  · intro h h1
    rw [h1] at h
    have hz : (1 : R) - (1 : R) = 0 := by grind
    rw [hz] at h
    exact (Preorder.lt_irrefl 0 h).elim
  · intro h
    have h0 : (0 : R) ≤ 1 - p.p := by grind
    have hz : (1 : R) - p.p ≠ 0 := by
      intro hz
      apply h
      have hc : (1 : R) - p.p + p.p = 1 := by rw [Ring.sub_eq_add_neg]; grind
      rw [hz] at hc
      grind
    exact pos_of_ne_zero (R := R) h0 hz

/-- The default parameter `p = 0.5` is valid. -/
theorem bernoulliParam_default_valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : (⟨1 / 2⟩ : BernoulliParam R).Valid := by
  have h2' : (2 : R) = 1 + 1 := Semiring.ofNat_succ 1
  have hne : (2 : R) ≠ 0 := by
    rw [h2']
    have h1 := OrderedRing.zero_lt_one (R := R)
    grind
  have h2 : (1 : R) / 2 * 2 = 1 := one_div_mul_cancel R hne
  have hpos2 : (0 : R) < 2 := by
    rw [h2']
    have h1 := OrderedRing.zero_lt_one (R := R)
    grind
  have hpos : (0 : R) < 1 / 2 := one_div_pos hpos2
  have hhalf : (1 : R) - 1 / 2 = 1 / 2 := by grind
  constructor
  · exact Preorder.le_of_lt hpos
  · show (1 : R) / 2 ≤ 1
    have : (0 : R) < 1 - 1 / 2 := by rw [hhalf]; exact hpos
    grind

/-- `0 < 1/2` in an ordered field. -/
theorem half_pos (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] : (0 : R) < 1 / 2 := by
  have h2' : (2 : R) = 1 + 1 := Semiring.ofNat_succ 1
  have hpos2 : (0 : R) < 2 := by
    rw [h2']
    have h1 := OrderedRing.zero_lt_one (R := R)
    grind
  exact one_div_pos hpos2

/-- `1/2 < 1` in an ordered field. -/
theorem half_lt_one (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] : (1 : R) / 2 < 1 := by
  have h2' : (2 : R) = 1 + 1 := Semiring.ofNat_succ 1
  have hne : (2 : R) ≠ 0 := by
    rw [h2']
    have h1 := OrderedRing.zero_lt_one (R := R)
    grind
  have h2 : (1 : R) / 2 * 2 = 1 := one_div_mul_cancel R hne
  have hhalf : (1 : R) - 1 / 2 = 1 / 2 := by grind
  have hlt : (0 : R) < 1 - 1 / 2 := by rw [hhalf]; exact half_pos R
  grind

/-- The implementation-defined production algorithm of `bernoulli_distribution`
([rand.dist.general]/3). -/
structure BernoulliAlgorithm (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (G : Type) where
  /-- The production step. -/
  step : BernoulliParam R → G → Bool × G

/-- `result_type` of `bernoulli_distribution` is `bool`. -/
def bernoulliResultType : CppType := .fundamental .bool

theorem bernoulliResultType_arithmetic : bernoulliResultType.isArithmetic = true := rfl

/-- The operations of `bernoulli_distribution`: `P(b | p)`, `min() = false`,
`max() = true`, default parameter `p = 0.5`. -/
noncomputable def bernoulliDist (alg : BernoulliAlgorithm R G) :
    DistributionReq R Bool (BernoulliParam R) Unit G :=
  distOf bernoulliResultType bernoulliResultType_arithmetic (bernoulliProb R) (fun _ => false) (fun _ => true)
    ⟨1 / 2⟩ alg.step

/-- `bernoulli_distribution::p()` returns the parameter the object was
constructed from ([rand.dist.bern.bernoulli]). -/
theorem bernoulliDist_p (alg : BernoulliAlgorithm R G) (p : BernoulliParam R) :
    DistributionReq.param (bernoulliDist (R := R) alg)
      (DistributionReq.fromParam (bernoulliDist (R := R) alg) p) = p :=
  distOf_param_eq _ _ _ _ _ _ _ p

/-- `min()` is `false` and `max()` is `true`. -/
theorem bernoulliDist_min_max (alg : BernoulliAlgorithm R G) (p : BernoulliParam R) :
    DistributionReq.min (bernoulliDist (R := R) alg) (p, ()) = false
      ∧ DistributionReq.max (bernoulliDist (R := R) alg) (p, ()) = true :=
  distOf_min_max _ _ _ _ _ _ _ p

/-- Every produced value is within `min()` and `max()`. -/
theorem bernoulliDist_call_within (alg : BernoulliAlgorithm R G) (p : BernoulliParam R) (g : G) :
    false ≤ (DistributionReq.call (bernoulliDist (R := R) alg) (p, ()) g).1
      ∧ (DistributionReq.call (bernoulliDist (R := R) alg) (p, ()) g).1 ≤ true :=
  ⟨Bool.false_le _, Bool.le_true _⟩

/-- [rand.dist]/1 for `bernoulli_distribution`: any algorithm whose sequences
are randomly distributed according to `P(b | p)` meets the requirements. -/
noncomputable def bernoulliClassReq (alg : BernoulliAlgorithm R G) (rnd : Randomness Bool R)
    (seq_random : ∀ (p : BernoulliParam R) (g : G) (n : Nat), p.Valid →
      rnd.Distributed (bernoulliProb R p) (DistributionReq.sequence (bernoulliDist (R := R) alg) (p, ()) g n))
    (seqWith_random : ∀ (p : BernoulliParam R) (g : G) (n : Nat), p.Valid →
      rnd.Distributed (bernoulliProb R p) (DistributionReq.sequenceWith (bernoulliDist (R := R) alg) p g n)) :
    MeetsClassReq (T := Bool) (P := BernoulliParam R) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit bernoulliResultType bernoulliResultType_arithmetic (bernoulliProb R) (fun _ => false)
    (fun _ => true) ⟨1 / 2⟩ alg.step rnd BernoulliParam.Valid (bernoulliParam_default_valid R)
    (fun p g _ => ⟨Bool.false_le _, Bool.le_true _⟩) seq_random seqWith_random ["p"]

end Bernoulli

section Binomial

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R]
variable {G : Type}

/-- The `param_type` of `binomial_distribution`: the parameters `t` and `p`. -/
structure BinomialParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- `t`: the number of trials. -/
  t : Int
  /-- `p`: the success probability. -/
  p : R
  deriving Repr

noncomputable scoped instance decEqBinomialParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (BinomialParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `binomial_distribution(IntType t = 1, double p = 0.5)`
([rand.dist.bern.bin]): `0 ≤ p ≤ 1` and `0 ≤ t`. -/
def BinomialParam.Valid {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : BinomialParam R) : Prop := 0 ≤ q.p ∧ q.p ≤ 1 ∧ 0 ≤ q.t

/-- [rand.dist.bern.bin]/1 with [rand.dist.general]/4: `P(i | t,p) = C(t,i) · p^i · (1-p)^(t-i)`
for `0 ≤ i ≤ t`, and `0` elsewhere. -/
def binomialProb (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : BinomialParam R) (i : Int) : R :=
  outsideT (fun i => 0 ≤ i ∧ i ≤ q.t)
    (fun i => binom q.t.toNat i.toNat * q.p ^ i.toNat * (1 - q.p) ^ (q.t.toNat - i.toNat)) i

/-- On its domain, the probability is the closed form of /1. -/
theorem binomialProb_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] {q : BinomialParam R} {i : Int} (h : 0 ≤ i ∧ i ≤ q.t) :
    binomialProb R q i = binom q.t.toNat i.toNat * q.p ^ i.toNat * (1 - q.p) ^ (q.t.toNat - i.toNat) :=
  outsideT_eq_self h

/-- [rand.dist.general]/4: `P(i | t,p) = 0` outside `0 ≤ i ≤ t`. -/
theorem binomialProb_of_not_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] {q : BinomialParam R} {i : Int} (h : ¬ (0 ≤ i ∧ i ≤ q.t)) :
    binomialProb R q i = 0 := outsideT_eq_zero h

/-- The probabilities are non-negative for valid parameters. -/
theorem binomialProb_nonneg {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : BinomialParam R) (h : q.Valid) (i : Int) :
    (0 : R) ≤ binomialProb R q i := by
  unfold binomialProb outsideT
  by_cases hm : 0 ≤ i ∧ i ≤ q.t
  · rw [if_pos hm]
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (binom_nonneg _ _) (pow_nonneg h.1 _))
      (pow_nonneg (by have := h.2; grind) _)
  · rw [if_neg hm]; exact le_refl 0

/-- For `0 < p < 1` every value `0 ≤ i ≤ t` has positive probability: the
support is the whole domain. -/
theorem binomialProb_pos_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] {q : BinomialParam R} (hp : 0 < q.p) (hp1 : q.p < 1) {i : Int}
    (h : 0 ≤ i ∧ i ≤ q.t) : 0 < binomialProb R q i := by
  rw [binomialProb_of_mem h]
  have hk : i.toNat ≤ q.t.toNat := Int.toNat_le_toNat h.2
  exact OrderedRing.mul_pos (OrderedRing.mul_pos (binom_pos_of_le hk) (pow_pos hp _))
    (pow_pos (by grind) _)

/-- [rand.dist.bern.bin]/1: the probabilities of all values sum to one for
valid parameters (the binomial theorem applied to `p + (1 - p) = 1`). -/
theorem binomialProb_total {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : BinomialParam R) (h : q.Valid) :
    sumNat (fun k => binomialProb R q (Int.ofNat k)) (q.t.toNat + 1) = 1 := by
  have hin : ∀ k : Nat, k < q.t.toNat + 1 → 0 ≤ (Int.ofNat k) ∧ Int.ofNat k ≤ q.t := by
    intro k hk
    have hk1 : k ≤ q.t.toNat := Nat.le_of_lt_succ hk
    have ht := h.2.2
    exact ⟨by simp, (Int.le_toNat (n := k) (z := q.t) ht).mp hk1⟩
  rw [sumNat_congr_lt (f := fun k => binomialProb R q (Int.ofNat k))
        (g := fun k => binom q.t.toNat k * q.p ^ k * (1 - q.p) ^ (q.t.toNat - k))
        (fun k hk => by rw [binomialProb_of_mem (hin k hk)]; rfl)]
  exact binomialSum_prob q.t.toNat q.p

/-- The implementation-defined production algorithm of `binomial_distribution`
([rand.dist.general]/3). -/
structure BinomialAlgorithm (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (G : Type) where
  /-- The production step. -/
  step : BinomialParam R → G → Int × G
  /-- The algorithm only returns values `0 ≤ d(g) ≤ t` for valid parameters
  ([rand.dist.bern.bin]/1: `i ≥ 0`, bounded by `t`). -/
  within : ∀ q g, q.Valid → 0 ≤ (step q g).1 ∧ (step q g).1 ≤ q.t

/-- `result_type` of `binomial_distribution<IntType>` is the integer type. -/
def binomialResultType : CppType := .fundamental .int

theorem binomialResultType_arithmetic : binomialResultType.isArithmetic = true := rfl

/-- The default parameters `binomial_distribution(1, 0.5)` are valid. -/
theorem binomialParam_default_valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : ({ t := 1, p := 1 / 2 } : BinomialParam R).Valid := by
  have h := bernoulliParam_default_valid R
  refine ⟨h.1, h.2, ?_⟩
  show (0 : Int) ≤ 1
  decide

/-- The operations of `binomial_distribution`: `P(i | t,p)`, `min() = 0`,
`max() = t`, default parameters `t = 1`, `p = 0.5`. -/
noncomputable def binomialDist (alg : BinomialAlgorithm R G) :
    DistributionReq R Int (BinomialParam R) Unit G :=
  distOf binomialResultType binomialResultType_arithmetic (binomialProb R) (fun _ => 0) (fun q => q.t)
    { t := 1, p := 1 / 2 } alg.step

/-- `binomial_distribution::t()` and `p()` return the parameters the object
was constructed from; `min()` returns `0` and `max()` returns `t`. -/
theorem binomialDist_min_max (alg : BinomialAlgorithm R G) (q : BinomialParam R) :
    DistributionReq.param (binomialDist (R := R) alg)
        (DistributionReq.fromParam (binomialDist (R := R) alg) q) = q
      ∧ DistributionReq.min (binomialDist (R := R) alg) (q, ()) = 0
      ∧ DistributionReq.max (binomialDist (R := R) alg) (q, ()) = q.t :=
  ⟨distOf_param_eq _ _ _ _ _ _ _ q, (distOf_min_max _ _ _ _ _ _ _ q).1, (distOf_min_max _ _ _ _ _ _ _ q).2⟩

/-- [rand.dist]/1 for `binomial_distribution`. -/
noncomputable def binomialClassReq (alg : BinomialAlgorithm R G) (rnd : Randomness Int R)
    (seq_random : ∀ (q : BinomialParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (binomialProb R q) (DistributionReq.sequence (binomialDist (R := R) alg) (q, ()) g n))
    (seqWith_random : ∀ (q : BinomialParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (binomialProb R q) (DistributionReq.sequenceWith (binomialDist (R := R) alg) q g n)) :
    MeetsClassReq (T := Int) (P := BinomialParam R) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit binomialResultType binomialResultType_arithmetic (binomialProb R) (fun _ => 0)
    (fun q => q.t) { t := 1, p := 1 / 2 } alg.step rnd BinomialParam.Valid (binomialParam_default_valid R)
    alg.within seq_random seqWith_random ["t", "p"]

end Binomial

section Geometric

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R]
variable {G : Type}

/-- The `param_type` of `geometric_distribution`: the parameter `p`. -/
structure GeometricParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- `p`: the success probability. -/
  p : R
  deriving Repr

noncomputable scoped instance decEqGeometricParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (GeometricParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `explicit geometric_distribution(double p = 0.5)`
([rand.dist.bern.geo]): `0 < p < 1`. -/
def GeometricParam.Valid {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : GeometricParam R) : Prop := 0 < q.p ∧ q.p < 1

/-- [rand.dist.bern.geo]/1 with [rand.dist.general]/4: `P(i | p) = p · (1-p)^i`
for `i ≥ 0`, and `0` elsewhere. -/
def geometricProb (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : GeometricParam R) (i : Int) : R :=
  outsideT (fun i => 0 ≤ i) (fun i => q.p * (1 - q.p) ^ i.toNat) i

theorem geometricProb_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] {q : GeometricParam R} {i : Int} (h : 0 ≤ i) :
    geometricProb R q i = q.p * (1 - q.p) ^ i.toNat := outsideT_eq_self h

theorem geometricProb_of_not_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] {q : GeometricParam R} {i : Int} (h : ¬ 0 ≤ i) :
    geometricProb R q i = 0 := outsideT_eq_zero h

/-- The probabilities are non-negative for valid parameters. -/
theorem geometricProb_nonneg {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : GeometricParam R) (h : q.Valid) (i : Int) :
    (0 : R) ≤ geometricProb R q i := by
  unfold geometricProb outsideT
  by_cases hm : 0 ≤ i
  · rw [if_pos hm]
    exact OrderedRing.mul_nonneg (Preorder.le_of_lt h.1) (pow_nonneg (by have := h.2; grind) _)
  · rw [if_neg hm]; exact le_refl 0

/-- Every value `i ≥ 0` has positive probability for valid parameters. -/
theorem geometricProb_pos_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] {q : GeometricParam R} (h : q.Valid) {i : Int} (hi : 0 ≤ i) :
    0 < geometricProb R q i := by
  rw [geometricProb_of_mem hi]
  exact OrderedRing.mul_pos h.1 (pow_pos (by have := h.2; grind) _)

/-- [rand.dist.bern.geo]/1: the finite sums of the geometric series:
`Σ_{i<n} P(i | p) = 1 - (1-p)^n`. -/
theorem geometricProb_partial_sum {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : GeometricParam R) (n : Nat) :
    sumNat (fun k => geometricProb R q (Int.ofNat k)) n = 1 - (1 - q.p) ^ n := by
  induction n with
  | zero => rw [sumNat, Semiring.pow_zero]; grind
  | succ n ih =>
    rw [sumNat_succ, geometricProb_of_mem (by simp), ih, Semiring.pow_succ]
    grind

/-- The implementation-defined production algorithm of `geometric_distribution`
([rand.dist.general]/3). -/
structure GeometricAlgorithm (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (G : Type) where
  /-- The production step. -/
  step : GeometricParam R → G → Int × G
  /-- The algorithm only returns non-negative values ([rand.dist.bern.geo]/1:
  `i ≥ 0`); the upper bound is `numeric_limits<IntType>::max()`. -/
  within : ∀ q g, q.Valid → 0 ≤ (step q g).1

/-- `result_type` of `geometric_distribution<IntType>` is the integer type. -/
def geometricResultType : CppType := .fundamental .int

theorem geometricResultType_arithmetic : geometricResultType.isArithmetic = true := rfl

/-- The default parameter `p = 0.5` is valid. -/
theorem geometricParam_default_valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : ({ p := 1 / 2 } : GeometricParam R).Valid := by
  have h := bernoulliParam_default_valid R
  have h2' : (2 : R) = 1 + 1 := Semiring.ofNat_succ 1
  have hne : (2 : R) ≠ 0 := by
    rw [h2']
    have h1 := OrderedRing.zero_lt_one (R := R)
    grind
  have h2 : (1 : R) / 2 * 2 = 1 := one_div_mul_cancel R hne
  exact ⟨half_pos R, half_lt_one R⟩

/-- The operations of `geometric_distribution`: `P(i | p)`, `min() = 0`,
`max() = numeric_limits<IntType>::max()`, default parameter `p = 0.5`. -/
noncomputable def geometricDist (alg : GeometricAlgorithm R G) (ir : IntResult) :
    DistributionReq R Int (GeometricParam R) Unit G :=
  distOf geometricResultType geometricResultType_arithmetic (geometricProb R) (fun _ => 0)
    (fun _ => ir.max) { p := 1 / 2 } alg.step

/-- `geometric_distribution::p()` returns the parameter the object was
constructed from; `min()` returns `0` and `max()` returns
`numeric_limits<IntType>::max()`. -/
theorem geometricDist_min_max (alg : GeometricAlgorithm R G) (ir : IntResult) (q : GeometricParam R) :
    DistributionReq.param (geometricDist (R := R) alg ir)
        (DistributionReq.fromParam (geometricDist (R := R) alg ir) q) = q
      ∧ DistributionReq.min (geometricDist (R := R) alg ir) (q, ()) = 0
      ∧ DistributionReq.max (geometricDist (R := R) alg ir) (q, ()) = ir.max :=
  ⟨distOf_param_eq _ _ _ _ _ _ _ q, (distOf_min_max _ _ _ _ _ _ _ q).1, (distOf_min_max _ _ _ _ _ _ _ q).2⟩

/-- [rand.dist]/1 for `geometric_distribution`. -/
noncomputable def geometricClassReq (alg : GeometricAlgorithm R G) (ir : IntResult)
    (ir_le : ∀ q g, q.Valid → (alg.step q g).1 ≤ ir.max) (rnd : Randomness Int R)
    (seq_random : ∀ (q : GeometricParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (geometricProb R q) (DistributionReq.sequence (geometricDist (R := R) alg ir) (q, ()) g n))
    (seqWith_random : ∀ (q : GeometricParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (geometricProb R q) (DistributionReq.sequenceWith (geometricDist (R := R) alg ir) q g n)) :
    MeetsClassReq (T := Int) (P := GeometricParam R) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit geometricResultType geometricResultType_arithmetic (geometricProb R) (fun _ => 0)
    (fun _ => ir.max) { p := 1 / 2 } alg.step rnd GeometricParam.Valid (geometricParam_default_valid R)
    (fun q g hv => ⟨alg.within q g hv, ir_le q g hv⟩) seq_random seqWith_random ["p"]

end Geometric

section NegBin

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R]
variable {G : Type}

/-- The `param_type` of `negative_binomial_distribution`: the parameters `k`
and `p`. -/
structure NegBinParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- `k`: the number of successes. -/
  k : Int
  /-- `p`: the success probability. -/
  p : R
  deriving Repr

noncomputable scoped instance decEqNegBinParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (NegBinParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The precondition of `negative_binomial_distribution(IntType k = 1, double p = 0.5)`
([rand.dist.bern.negbin]): `0 < p ≤ 1` and `0 < k`. -/
def NegBinParam.Valid {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : NegBinParam R) : Prop := 0 < q.p ∧ q.p ≤ 1 ∧ 0 < q.k

/-- [rand.dist.bern.negbin]/1 with [rand.dist.general]/4:
`P(i | k,p) = C(k+i-1, i) · p^k · (1-p)^i` for `i ≥ 0`, and `0` elsewhere. -/
def negBinProb (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : NegBinParam R) (i : Int) : R :=
  outsideT (fun i => 0 ≤ i)
    (fun i => binom (q.k.toNat - 1 + i.toNat) i.toNat * q.p ^ q.k.toNat * (1 - q.p) ^ i.toNat) i

theorem negBinProb_of_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] {q : NegBinParam R} {i : Int} (h : 0 ≤ i) :
    negBinProb R q i = binom (q.k.toNat - 1 + i.toNat) i.toNat * q.p ^ q.k.toNat * (1 - q.p) ^ i.toNat :=
  outsideT_eq_self h

theorem negBinProb_of_not_mem {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] {q : NegBinParam R} {i : Int} (h : ¬ 0 ≤ i) :
    negBinProb R q i = 0 := outsideT_eq_zero h

/-- The probabilities are non-negative for valid parameters. -/
theorem negBinProb_nonneg {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : NegBinParam R) (h : q.Valid) (i : Int) :
    (0 : R) ≤ negBinProb R q i := by
  unfold negBinProb outsideT
  by_cases hm : 0 ≤ i
  · rw [if_pos hm]
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (binom_nonneg _ _) (pow_nonneg (Preorder.le_of_lt h.1) _))
      (pow_nonneg (by have := h.2.1; grind) _)
  · rw [if_neg hm]; exact le_refl 0

/-- [rand.dist.bern.negbin]/1, note: `P(i | k,p)` is undefined when `p == 1`.
With `p = 1` the closed form degenerates to the constant distribution on `0`
(`C(k-1, 0) · 1 · 0^i`), which is not a negative binomial distribution; the
precondition `0 < p ≤ 1` alone therefore does not make `P` the stated
probability function. -/
theorem negBinProb_p_one {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (k : Nat) (i : Nat) (hi : 0 < i) :
    binom (k - 1 + i) i * (1 : R) ^ k * (1 - 1) ^ i = 0 := by
  have hz : (1 - (1 : R)) ^ i = (0 : R) := by
    show ((1 : R) - (1 : R)) ^ i = 0
    rw [show ((1 : R) - (1 : R)) = 0 from by grind, zero_pow_of_pos (R := R) i hi]
  rw [Semiring.one_pow (α := R) k, hz]
  grind

/-- The default parameters `negative_binomial_distribution(1, 0.5)` are valid. -/
theorem negBinParam_default_valid (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] : ({ k := 1, p := 1 / 2 } : NegBinParam R).Valid := by
  refine ⟨half_pos R, Preorder.le_of_lt (half_lt_one R), ?_⟩
  show (0 : Int) < 1
  decide

/-- The implementation-defined production algorithm of
`negative_binomial_distribution` ([rand.dist.general]/3). -/
structure NegBinAlgorithm (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (G : Type) where
  /-- The production step. -/
  step : NegBinParam R → G → Int × G
  /-- The algorithm only returns non-negative values ([rand.dist.bern.negbin]/1:
  `i ≥ 0`); the upper bound is `numeric_limits<IntType>::max()`. -/
  within : ∀ q g, q.Valid → 0 ≤ (step q g).1

/-- `result_type` of `negative_binomial_distribution<IntType>` is the integer
type. -/
def negBinResultType : CppType := .fundamental .int

theorem negBinResultType_arithmetic : negBinResultType.isArithmetic = true := rfl

/-- The operations of `negative_binomial_distribution`: `P(i | k,p)`,
`min() = 0`, `max() = numeric_limits<IntType>::max()`, default parameters
`k = 1`, `p = 0.5`. -/
noncomputable def negBinDist (alg : NegBinAlgorithm R G) (ir : IntResult) :
    DistributionReq R Int (NegBinParam R) Unit G :=
  distOf negBinResultType negBinResultType_arithmetic (negBinProb R) (fun _ => 0)
    (fun _ => ir.max) { k := 1, p := 1 / 2 } alg.step

/-- `negative_binomial_distribution::k()` and `p()` return the parameters the
object was constructed from; `min()` returns `0` and `max()` returns
`numeric_limits<IntType>::max()`. -/
theorem negBinDist_min_max (alg : NegBinAlgorithm R G) (ir : IntResult) (q : NegBinParam R) :
    DistributionReq.param (negBinDist (R := R) alg ir)
        (DistributionReq.fromParam (negBinDist (R := R) alg ir) q) = q
      ∧ DistributionReq.min (negBinDist (R := R) alg ir) (q, ()) = 0
      ∧ DistributionReq.max (negBinDist (R := R) alg ir) (q, ()) = ir.max :=
  ⟨distOf_param_eq _ _ _ _ _ _ _ q, (distOf_min_max _ _ _ _ _ _ _ q).1, (distOf_min_max _ _ _ _ _ _ _ q).2⟩

/-- [rand.dist]/1 for `negative_binomial_distribution`. -/
noncomputable def negBinClassReq (alg : NegBinAlgorithm R G) (ir : IntResult)
    (ir_le : ∀ q g, q.Valid → (alg.step q g).1 ≤ ir.max) (rnd : Randomness Int R)
    (seq_random : ∀ (q : NegBinParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (negBinProb R q) (DistributionReq.sequence (negBinDist (R := R) alg ir) (q, ()) g n))
    (seqWith_random : ∀ (q : NegBinParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (negBinProb R q) (DistributionReq.sequenceWith (negBinDist (R := R) alg ir) q g n)) :
    MeetsClassReq (T := Int) (P := NegBinParam R) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit negBinResultType negBinResultType_arithmetic (negBinProb R) (fun _ => 0)
    (fun _ => ir.max) { k := 1, p := 1 / 2 } alg.step rnd NegBinParam.Valid (negBinParam_default_valid R)
    (fun q g hv => ⟨alg.within q g hv, ir_le q g hv⟩) seq_random seqWith_random ["k", "p"]

end NegBin

end CppStd.Numerics.Part03
