import CppStd.Numerics.Part03.Classes

/-!
# [rand.dist.samp] Sampling distributions

`discrete_distribution` ([rand.dist.samp.discrete]) with the discrete
probability function `P(i | p_0, …, p_{n-1}) = p_i`, and
`piecewise_constant_distribution` ([rand.dist.samp.pconst]) with its density,
constructors and accessors, together with the parameter calculation of
[rand.dist.samp]/1: `p_k = w_k / S` with non-negative weights `w_k` and
`0 < S = Σ w_k`. `piecewise_linear_distribution` is in
`CppStd.Numerics.Part03.SamplingLinear`.

The weights are modelled by `List R` (the draft takes an `InputIterator`
range, an `initializer_list<double>` or a `UnaryOperation`; only the
resulting sequence of weights is observable through `probabilities()`, so
the sequence is the parameter). The requirement that weights are non-NaN and
non-infinity cannot be expressed in an ordered field and is not modelled;
`0 ≤ w` and `0 < S` are. The iterator ranges, the Mandates and the
normalization of the piecewise densities are in
`CppStd.Numerics.Part03.SamplingIter`.
-/

set_option linter.unusedSectionVars false

namespace CppStd.Numerics.Part03

open Lean Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedAdd R]
  [OrderedRing R]

/-! ### Finite sums over a list of weights -/

/-- The sum of a list of weights. -/
def weightSum (l : List R) : R := l.sum

theorem weightSum_nil : weightSum ([] : List R) = 0 := rfl

theorem weightSum_cons (a : R) (l : List R) : weightSum (a :: l) = a + weightSum l := rfl

theorem weightSum_nonneg {l : List R} (h : ∀ w ∈ l, (0 : R) ≤ w) : 0 ≤ weightSum l := by
  induction l with
  | nil => exact le_refl 0
  | cons a l ih =>
    rw [weightSum_cons]
    have ha : (0 : R) ≤ a := h a (by grind)
    have hl : (0 : R) ≤ weightSum l := ih (fun w hw => h w (by grind))
    grind

/-- A defaulted list entry is either a member of the list or the default `0`. -/
theorem getD_nonneg {l : List R} (h : ∀ w ∈ l, (0 : R) ≤ w) (k : Nat) : 0 ≤ l.getD k 0 := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hk]
    exact h _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_neg hk]; exact le_refl 0

/-- The empty sum. -/
theorem sumNat_zero (f : Nat → R) : sumNat f 0 = 0 := by
  simp only [sumNat]

/-- Splitting off the first term: `Σ_{k<n+1} f k = f 0 + Σ_{k<n} f (k+1)`. -/
theorem sumNat_succ_split (f : Nat → R) (n : Nat) :
    sumNat f (n + 1) = f 0 + sumNat (fun k => f (k + 1)) n := by
  induction n with
  | zero => rw [sumNat_succ, sumNat_zero, AddCommMonoid.zero_add, sumNat_zero, Semiring.add_zero]
  | succ m ih =>
    rw [sumNat_succ, sumNat_succ (fun k => f (k + 1)), ih]
    grind

/-- The sum of the normalized weights `w / S` over a list is `weightSum l / S`. -/
theorem sumNat_div_getD (S : R) : ∀ (l : List R),
    sumNat (fun i => l.getD i 0 / S) l.length = weightSum l / S := by
  intro l
  induction l with
  | nil => rw [weightSum_nil, Field.div_eq_mul_inv, Semiring.zero_mul]; exact sumNat_zero _
  | cons a l ih =>
    have h : sumNat (fun k => ((a :: l).getD (k + 1) 0) / S) l.length
        = sumNat (fun i => (l.getD i 0) / S) l.length := by
      apply sumNat_congr
      intro k
      rw [List.getD_cons_succ]
    have e : sumNat (fun i => (a :: l).getD i 0 / S) (l.length + 1)
        = (a :: l).getD 0 0 / S + sumNat (fun k => ((a :: l).getD (k + 1) 0) / S) l.length :=
      sumNat_succ_split _ l.length
    rw [weightSum_cons, List.length_cons, e, List.getD_cons_zero, h, ih, Field.div_eq_mul_inv]
    grind

/-- A finite sum of zero terms is zero. -/
theorem sumNat_eq_zero_of_forall {f : Nat → R} (h : ∀ k, f k = 0) (n : Nat) : sumNat f n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => rw [sumNat_succ, ih, h m, Semiring.add_zero]

/-- `0 < Σ_{k<n} f k` when all terms are non-negative and one is positive. -/
theorem sumNat_pos_of_exists {f : Nat → R} {n : Nat} (hn : ∃ i, i < n ∧ 0 < f i)
    (h : ∀ k, (0 : R) ≤ f k) : 0 < sumNat f n := by
  obtain ⟨i, hi, hpos⟩ := hn
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    rw [sumNat_succ]
    by_cases hm : i < m
    · have hle : sumNat f m + 0 ≤ sumNat f m + f m := OrderedAdd.add_le_add (le_refl _) (h m)
      rw [Semiring.add_zero] at hle
      exact Preorder.lt_of_lt_of_le (ih hm) hle
    · have him : i = m := by omega
      rw [him] at hpos
      have hle : (0 : R) + f m ≤ sumNat f m + f m :=
        OrderedAdd.add_le_add (sumNat_nonneg h m) (le_refl _)
      rw [AddCommMonoid.zero_add] at hle
      exact Preorder.lt_of_lt_of_le hpos hle

/-! ### discrete_distribution -/

section Discrete

variable {G : Type}

/-- The `param_type` of `discrete_distribution` as a sequence of weights
`w_0, …, w_{n-1}` (`n = weights.length`), see [rand.dist.samp.discrete]/1. -/
structure DiscreteParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- The weights `w_k`, `k = 0, …, n-1`. -/
  weights : List R
  deriving Repr

noncomputable scoped instance decEqDiscreteParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (DiscreteParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The number of values `n`. -/
def DiscreteParam.n (q : DiscreteParam R) : Nat := q.weights.length

/-- The weight sum `S`. -/
def DiscreteParam.S (q : DiscreteParam R) : R := weightSum q.weights

/-- The preconditions of [rand.dist.samp.discrete]/1: the weights are
non-negative and `0 < S`. -/
def DiscreteParam.Valid (q : DiscreteParam R) : Prop :=
  (∀ w ∈ q.weights, (0 : R) ≤ w) ∧ 0 < q.S

/-- The default parameter set of `discrete_distribution()`: the draft
constructs the object with `n = 1` and `p_0 = 1`; it is obtained from the
weight sequence `w_0 = 1`. -/
def DiscreteParam.default : DiscreteParam R := ⟨[1]⟩

theorem DiscreteParam.default_valid : (DiscreteParam.default (R := R)).Valid := by
  refine ⟨?_, ?_⟩
  · intro w hw
    simp only [DiscreteParam.default, List.mem_singleton] at hw
    subst hw; exact OrderedRing.zero_le_one
  · show (0 : R) < weightSum [(1 : R)]
    rw [weightSum, List.sum_cons, List.sum_nil, Semiring.add_zero]
    exact OrderedRing.zero_lt_one (R := R)

/-- The discrete probability function `P(i | p_0, …, p_{n-1}) = p_i` of
[rand.dist.samp.discrete]/1 with `p_i = w_i / S` ([rand.dist.samp.discrete]/1),
for `0 ≤ i < n`; it is `0` otherwise by [rand.dist.general]/4. -/
noncomputable def discreteProb (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : DiscreteParam R) (i : Int) : R :=
  @ite R (0 ≤ i ∧ i.toNat < q.n) (Classical.propDecidable _) (q.weights.getD i.toNat 0 / q.S) 0

theorem discreteProb_mem {q : DiscreteParam R} {i : Int} (h : 0 ≤ i ∧ i.toNat < q.n) :
    discreteProb R q i = q.weights.getD i.toNat 0 / q.S := if_pos h

theorem discreteProb_of_not_mem {q : DiscreteParam R} {i : Int} (h : ¬ (0 ≤ i ∧ i.toNat < q.n)) :
    discreteProb R q i = 0 := if_neg h

/-- The probabilities are non-negative for valid parameters. -/
theorem discreteProb_nonneg {q : DiscreteParam R} (h : q.Valid) (i : Int) : (0 : R) ≤ discreteProb R q i := by
  by_cases hm : 0 ≤ i ∧ i.toNat < q.n
  · rw [discreteProb_mem hm]
    exact CppStd.Numerics.Part03.div_nonneg (x := q.weights.getD i.toNat 0) (y := q.S) (getD_nonneg h.1 i.toNat) h.2
  · rw [discreteProb_of_not_mem hm]; exact le_refl 0

/-- The total probability over `0 ≤ i < n` is `1`. -/
theorem discreteProb_total {q : DiscreteParam R} (h : q.Valid) :
    sumNat (fun i => discreteProb R q (i : Int)) q.n = 1 := by
  have e2 : sumNat (fun i => discreteProb R q (i : Int)) q.n
      = sumNat (fun i => q.weights.getD i 0 / q.S) q.n := by
    apply sumNat_congr_lt
    intro i hi
    have hm : 0 ≤ (i : Int) ∧ (i : Int).toNat < q.n := ⟨Int.natCast_nonneg i, by rw [Int.toNat_natCast]; exact hi⟩
    rw [discreteProb_mem hm, Int.toNat_natCast]
  rw [e2, DiscreteParam.n, sumNat_div_getD, DiscreteParam.S, Field.div_eq_mul_inv]
  exact Field.mul_inv_cancel (Preorder.ne_of_gt h.2)

/-- `result_type` is `IntType`. -/
def discreteResultType : CppType := .fundamental .int

theorem discreteResultType_arithmetic : discreteResultType.isArithmetic = true := rfl

/-- The operations of `discrete_distribution`: the probability function of
[rand.dist.samp.discrete]/1, `min() = 0`, `max() = n - 1`, the default parameter
set and the algorithm `step`. -/
noncomputable def discreteDist (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (step : DiscreteParam R → G → Int × G) :
    DistributionReq R Int (DiscreteParam R) Unit G :=
  distOf discreteResultType discreteResultType_arithmetic (discreteProb R) (fun _ => 0)
    (fun q => (q.n : Int) - 1) DiscreteParam.default step

/-- `discrete_distribution`: `param()` returns the parameter set the object
was constructed with, `min()` returns `0` and `max()` returns `n - 1`. -/
theorem discreteDist_min_max (step : DiscreteParam R → G → Int × G) (q : DiscreteParam R) :
    DistributionReq.param (discreteDist R step) (DistributionReq.fromParam (discreteDist R step) q) = q
      ∧ DistributionReq.min (discreteDist R step) (q, ()) = 0
      ∧ DistributionReq.max (discreteDist R step) (q, ()) = (q.n : Int) - 1 :=
  ⟨distOf_param_eq _ _ _ _ _ _ _ q, (distOf_min_max _ _ _ _ _ _ _ q).1, (distOf_min_max _ _ _ _ _ _ _ q).2⟩

/-- Every variate produced from valid parameters lies in `[0, n - 1]`
([rand.req.dist]/1: the result is in the domain of the probability function). -/
theorem discreteDist_call_within (step : DiscreteParam R → G → Int × G)
    (within : ∀ q g, q.Valid → 0 ≤ (step q g).1 ∧ (step q g).1 ≤ (q.n : Int) - 1)
    (q : DiscreteParam R) (g : G) (h : q.Valid) :
    0 ≤ (DistributionReq.call (discreteDist R step) (q, ()) g).1
      ∧ (DistributionReq.call (discreteDist R step) (q, ()) g).1 ≤ (q.n : Int) - 1 := by
  simp only [discreteDist]
  rw [distOf_call]
  exact within q g h

/-- [rand.dist]/1 for `discrete_distribution`: an algorithm that stays within
the bounds and produces sequences randomly distributed according to the
discrete probability function meets the requirements of a random number
distribution. -/
noncomputable def discreteClassReq (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (step : DiscreteParam R → G → Int × G)
    (within : ∀ q g, q.Valid → 0 ≤ (step q g).1 ∧ (step q g).1 ≤ (q.n : Int) - 1)
    (rnd : Randomness Int R)
    (seq_random : ∀ (q : DiscreteParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (discreteProb R q)
        (DistributionReq.sequence (discreteDist R step) (q, ()) g n))
    (seqWith_random : ∀ (q : DiscreteParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (discreteProb R q)
        (DistributionReq.sequenceWith (discreteDist R step) q g n)) :
    MeetsClassReq (T := Int) (P := DiscreteParam R) (H := Unit) (G := G) rnd :=
  meetsClassReq_of_unit discreteResultType discreteResultType_arithmetic (discreteProb R) (fun _ => 0)
    (fun q => (q.n : Int) - 1) (DiscreteParam.default (R := R)) step rnd DiscreteParam.Valid
    DiscreteParam.default_valid within seq_random seqWith_random []

/-- [rand.dist.samp.discrete]/5 to /6, the iterator constructor: an empty
weight range constructs the default object (`n = 1`, `w_0 = 1`); otherwise
the weights are the sequence `[firstW, lastW)`. -/
def discreteOfWeights (w : List R) : DiscreteParam R :=
  if w.isEmpty then DiscreteParam.default else ⟨w⟩

theorem discreteOfWeights_nil : discreteOfWeights ([] : List R) = DiscreteParam.default := if_pos rfl

theorem discreteOfWeights_cons (a : R) (l : List R) : discreteOfWeights (a :: l) = ⟨a :: l⟩ :=
  if_neg (by simp [List.isEmpty_cons])

/-- [rand.dist.samp.discrete]/6: a non-empty weight sequence with
non-negative weights and positive sum yields a valid parameter set. -/
theorem discreteOfWeights_valid {w : List R} (hw : w ≠ []) (hnn : ∀ v ∈ w, (0 : R) ≤ v)
    (hS : 0 < weightSum w) : (discreteOfWeights w).Valid := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a l =>
    rw [discreteOfWeights_cons]
    exact ⟨hnn, hS⟩

/-- The step `δ = (xmax - xmin) / n` of the `UnaryOperation` constructor
([rand.dist.samp.discrete]/8 to /11). -/
def discreteDelta (xmin xmax : R) (n : Nat) : R := (xmax - xmin) / natR n

/-- [rand.dist.samp.discrete]/8 to /11, the `UnaryOperation` constructor: for
`nw = 0` the default object; otherwise `n = nw` and
`w_k = fw(xmin + k · δ + δ / 2)` for `k = 0, …, n - 1`. -/
def discreteOfUniform (nw : Nat) (xmin xmax : R) (fw : R → R) : DiscreteParam R :=
  if nw = 0 then DiscreteParam.default
  else ⟨(List.range nw).map (fun k => fw (xmin + natR k * discreteDelta xmin xmax nw
            + discreteDelta xmin xmax nw / 2))⟩

theorem discreteOfUniform_zero (xmin xmax : R) (fw : R → R) :
    discreteOfUniform 0 xmin xmax fw = DiscreteParam.default := if_pos rfl

/-- [rand.dist.samp.discrete]/10: the weights are `w_k = fw(xmin + kδ + δ/2)`. -/
theorem discreteOfUniform_weight {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0)
    {k : Nat} (hk : k < nw) :
    (discreteOfUniform nw xmin xmax fw).weights.getD k 0
      = fw (xmin + natR k * discreteDelta xmin xmax nw + discreteDelta xmin xmax nw / 2) := by
  rw [discreteOfUniform, if_neg hn]
  show ((List.range nw).map _).getD k 0 = _
  rw [List.getD_eq_getElem?_getD, List.getD_getElem?,
    dif_pos ((List.length_map _).trans List.length_range ▸ hk)]
  rw [List.getElem_map, List.getElem_range (n := nw) (by rw [List.length_range]; exact hk)]

/-- [rand.dist.samp.discrete]/11: `fw` is invoked exactly `n = nw` times. -/
theorem discreteOfUniform_length {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0) :
    ((discreteOfUniform nw xmin xmax fw).weights.map fw).length = nw := by
  rw [discreteOfUniform, if_neg hn]
  show (((List.range nw).map _).map fw).length = _
  rw [List.length_map _, List.length_map _, List.length_range]

/-- The `UnaryOperation` constructor yields a valid parameter set when `fw`
is non-negative and the weight sum is positive. -/
theorem discreteOfUniform_valid {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0)
    (hf : ∀ y, (0 : R) ≤ fw y) (hS : 0 < (discreteOfUniform nw xmin xmax fw).S) :
    (discreteOfUniform nw xmin xmax fw).Valid := by
  refine ⟨?_, hS⟩
  intro v hv
  rw [discreteOfUniform, if_neg hn] at hv
  obtain ⟨k, _, hk'⟩ := List.mem_map.mp hv
  rw [← hk']; exact hf _

/-- [rand.dist.samp.discrete]/12: `probabilities()` returns a vector of size
`n` whose `k`-th element is `p_k`. -/
noncomputable def discreteProbabilities (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] (q : DiscreteParam R) : List R :=
  (List.range q.n).map (fun k : Nat => discreteProb R q (k : Int))

theorem discreteProbabilities_length (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (q : DiscreteParam R) :
    (discreteProbabilities R q).length = q.n := by
  show ((List.range q.n).map _).length = q.n
  exact (List.length_map _).trans List.length_range

theorem discreteProbabilities_getElem (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (q : DiscreteParam R) {k : Nat} (hk : k < q.n) :
    (discreteProbabilities R q)[k]'(by rw [discreteProbabilities_length R q]; exact hk) = q.weights.getD k 0 / q.S := by
  show ((List.range q.n).map _)[k]'(by rw [List.length_map _, List.length_range]; exact hk) = _
  rw [List.getElem_map, List.getElem_range (n := q.n) (by rw [List.length_range]; exact hk),
    discreteProb_mem ⟨Int.natCast_nonneg k, by rw [Int.toNat_natCast]; exact hk⟩, Int.toNat_natCast]

end Discrete

/-! ### piecewise_constant_distribution and piecewise_linear_distribution -/

section Piecewise

variable {G : Type}

/-- The `param_type` of `piecewise_constant_distribution`: a sequence of
weights `w_0, …, w_{n-1}` and a sequence of interval boundaries `b_0, …, b_n`
with `n = weights.length` ([rand.dist.samp.pconst]/1, /2). -/
structure PiecewiseParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- The weights `w_k`, `k = 0, …, n-1`. -/
  weights : List R
  /-- The interval boundaries `b_k`, `k = 0, …, n`. -/
  bounds : List R
  deriving Repr

noncomputable scoped instance decEqPiecewiseParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (PiecewiseParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The number of intervals `n`. -/
def PiecewiseParam.n (q : PiecewiseParam R) : Nat := q.weights.length

/-- The weight sum `S`. -/
def PiecewiseParam.S (q : PiecewiseParam R) : R := weightSum q.weights

/-- The `k`-th interval boundary `b_k`. -/
def PiecewiseParam.b (q : PiecewiseParam R) (k : Nat) : R := q.bounds.getD k 0

/-- The width `b_{k+1} - b_k` of the `k`-th interval. -/
def PiecewiseParam.width (q : PiecewiseParam R) (k : Nat) : R := q.b (k + 1) - q.b k

/-- The preconditions of [rand.dist.samp.pconst]/2:
`n ≥ 1`, the weights are non-negative with `0 < S`, there are `n + 1`
boundaries and they strictly increase. -/
def PiecewiseParam.Valid (q : PiecewiseParam R) : Prop :=
  0 < q.n ∧ (∀ w ∈ q.weights, (0 : R) ≤ w) ∧ 0 < q.S
    ∧ q.bounds.length = q.n + 1 ∧ ∀ k, (k + 1 : Nat) < q.bounds.length → q.b k < q.b (k + 1)

/-- The default parameter set: `n = 1`, `w_0 = 1`, `b_0 = 0`, `b_1 = 1`
([rand.dist.samp.pconst]/1: "Unless specified otherwise, ..."). -/
def PiecewiseParam.default : PiecewiseParam R := ⟨[1], [0, 1]⟩

theorem PiecewiseParam.default_valid : (PiecewiseParam.default (R := R)).Valid := by
  refine ⟨Nat.succ_pos 0, ?_, ?_, rfl, ?_⟩
  · intro w hw
    simp only [PiecewiseParam.default, List.mem_singleton] at hw
    subst hw; exact OrderedRing.zero_le_one
  · show (0 : R) < weightSum [(1 : R)]
    rw [weightSum, List.sum_cons, List.sum_nil, Semiring.add_zero]
    exact OrderedRing.zero_lt_one (R := R)
  · intro k hk
    simp only [PiecewiseParam.default, List.length_cons, List.length_nil] at hk
    have : k = 0 := by omega
    subst this
    simp only [PiecewiseParam.b, PiecewiseParam.default, List.getD_cons_zero, List.getD_cons_succ]
    exact OrderedRing.zero_lt_one

theorem PiecewiseParam.width_pos {q : PiecewiseParam R} (h : q.Valid) {k : Nat} (hk : k < q.n) :
    0 < q.width k := by
  have := h.2.2.2.2 k (by rw [h.2.2.2.1]; omega)
  exact OrderedAdd.sub_pos_iff.mpr this

/-- The boundaries increase ([rand.dist.samp.pconst]/1: `b_0 < … < b_n`). -/
theorem PiecewiseParam.b_mono {q : PiecewiseParam R} (h : q.Valid) :
    ∀ k, k < q.bounds.length → q.b 0 ≤ q.b k := by
  intro k
  induction k with
  | zero => intro _; exact le_refl _
  | succ m ih =>
    intro hk
    have hm : m < q.bounds.length := Nat.lt_of_succ_lt hk
    have := h.2.2.2.2 m hk
    exact Preorder.le_of_lt (Preorder.lt_of_le_of_lt (ih hm) this)

/-- The `k`-th summand density of `piecewise_constant_distribution`
([rand.dist.samp.pconst]/1): `w_k / (S (b_{k+1} - b_k))` on `[b_k, b_{k+1})`. -/
noncomputable def piecewiseConstantTerm (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (q : PiecewiseParam R) (k : Nat) (x : R) : R :=
  outside (fun x => q.b k ≤ x ∧ x < q.b (k + 1)) (fun _ => q.weights.getD k 0 / (q.S * q.width k)) x

/-- The probability density function of `piecewise_constant_distribution`
([rand.dist.samp.pconst]/1): `p(x | b, ρ) = Σ_i ρ_i` over the intervals
`[b_i, b_{i+1})` containing `x`, with `ρ_i = w_i / (S (b_{i+1} - b_i))` of /2;
`0` outside `[b_0, b_n)`. -/
noncomputable def piecewiseConstantDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (q : PiecewiseParam R) (x : R) : R :=
  sumNat (fun k => piecewiseConstantTerm R q k x) q.n

theorem piecewiseConstantTerm_nonneg {q : PiecewiseParam R} (h : q.Valid) (k : Nat) (x : R) :
    (0 : R) ≤ piecewiseConstantTerm R q k x := by
  unfold piecewiseConstantTerm
  by_cases hx : q.b k ≤ x ∧ x < q.b (k + 1)
  · rw [outside_eq_self (R := R) hx]
    by_cases hk : k < q.n
    · have hw : (0 : R) ≤ q.weights.getD k 0 := getD_nonneg h.2.1 k
      have hd : (0 : R) < q.S * q.width k :=
        OrderedRing.mul_pos h.2.2.1 (PiecewiseParam.width_pos h hk)
      exact CppStd.Numerics.Part03.div_nonneg hw hd
    · have hw : q.weights.getD k 0 = 0 := by
        unfold PiecewiseParam.n at hk
        rw [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_neg (by omega)]
      rw [hw, Field.div_eq_mul_inv, Semiring.zero_mul]
      exact le_refl 0
  · rw [outside_eq_zero (R := R) hx]; exact le_refl 0

/-- The density of `piecewise_constant_distribution` is non-negative. -/
theorem piecewiseConstantDensity_nonneg {q : PiecewiseParam R} (h : q.Valid) (x : R) :
    (0 : R) ≤ piecewiseConstantDensity R q x :=
  sumNat_nonneg (fun k => piecewiseConstantTerm_nonneg h k x) q.n

/-- The density of `piecewise_constant_distribution` is positive on the
interior of an interval whose weight is positive. -/
theorem piecewiseConstantDensity_pos {q : PiecewiseParam R} (h : q.Valid) {k : Nat} (hk : k < q.n)
    (hw : 0 < q.weights.getD k 0) {x : R} (hx : q.b k ≤ x ∧ x < q.b (k + 1)) :
    0 < piecewiseConstantDensity R q x := by
  unfold piecewiseConstantDensity
  apply sumNat_pos_of_exists (f := fun j => piecewiseConstantTerm R q j x) (n := q.n)
    (h := fun j => piecewiseConstantTerm_nonneg h j x)
  refine ⟨k, hk, ?_⟩
  unfold piecewiseConstantTerm
  rw [outside_eq_self (R := R) hx]
  exact CppStd.Numerics.Part03.div_pos hw (OrderedRing.mul_pos h.2.2.1 (PiecewiseParam.width_pos h hk))

/-- The density of `piecewise_constant_distribution` is `0` below `b_0`
([rand.dist.general]/4: `x` lies in no interval). -/
theorem piecewiseConstantDensity_of_lt {q : PiecewiseParam R} (h : q.Valid) {x : R} (hx : x < q.b 0) :
    piecewiseConstantDensity R q x = 0 := by
  unfold piecewiseConstantDensity
  apply sumNat_eq_zero_of_forall
  intro k
  by_cases hk : k < q.n
  · unfold piecewiseConstantTerm
    apply outside_eq_zero (R := R)
    intro hmem
    have hb := PiecewiseParam.b_mono h k (by rw [h.2.2.2.1]; omega)
    exact Preorder.lt_irrefl (q.b 0) (Preorder.lt_of_le_of_lt (le_trans hb hmem.1) hx)
  · have hw : q.weights.getD k 0 = 0 := by
      unfold PiecewiseParam.n at hk
      rw [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_neg (by omega)]
    unfold piecewiseConstantTerm outside
    simp only [hw, Field.div_eq_mul_inv, Semiring.zero_mul, ite_self]

/-- The data of `piecewise_constant_distribution`: density of
[rand.dist.samp.pconst]/1, `min() = b_0`, `max() = b_n`, the default parameter
set and the algorithm `step`. -/
noncomputable def piecewiseConstantSpec (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (step : PiecewiseParam R → G → R × G) :
    RealDistSpec R (PiecewiseParam R) G where
  prob := piecewiseConstantDensity R
  glb q := q.b 0
  lub q := q.b q.n
  defaultParam := PiecewiseParam.default
  valid q := q.Valid
  default_valid := PiecewiseParam.default_valid
  step := step

/-- The operations of `piecewise_constant_distribution`. -/
noncomputable def piecewiseConstantDist (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (step : PiecewiseParam R → G → R × G) :
    DistributionReq R R (PiecewiseParam R) Unit G := realDist (piecewiseConstantSpec R step)

/-- `piecewise_constant_distribution`: `param()` returns the parameter set the
object was constructed with, `min()` returns `b_0` and `max()` returns `b_n`. -/
theorem piecewiseConstantDist_min_max (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (step : PiecewiseParam R → G → R × G)
    (q : PiecewiseParam R) :
    DistributionReq.param (piecewiseConstantDist R step)
        (DistributionReq.fromParam (piecewiseConstantDist R step) q) = q
      ∧ DistributionReq.min (piecewiseConstantDist R step) (q, ()) = q.b 0
      ∧ DistributionReq.max (piecewiseConstantDist R step) (q, ()) = q.b q.n :=
  realDist_min_max (piecewiseConstantSpec R step) q

/-- Every variate produced from valid parameters lies in `[b_0, b_n]`. -/
theorem piecewiseConstantDist_call_within (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (step : PiecewiseParam R → G → R × G)
    (within : ∀ q g, q.Valid → q.b 0 ≤ (step q g).1 ∧ (step q g).1 ≤ q.b q.n)
    (q : PiecewiseParam R) (g : G) (h : q.Valid) :
    q.b 0 ≤ (DistributionReq.call (piecewiseConstantDist R step) (q, ()) g).1
      ∧ (DistributionReq.call (piecewiseConstantDist R step) (q, ()) g).1 ≤ q.b q.n :=
  realDist_call_within (piecewiseConstantSpec R step) within q g h

/-- [rand.dist]/1 for `piecewise_constant_distribution`. -/
noncomputable def piecewiseConstantClassReq (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (step : PiecewiseParam R → G → R × G)
    (within : ∀ q g, q.Valid → q.b 0 ≤ (step q g).1 ∧ (step q g).1 ≤ q.b q.n) (rnd : Randomness R R)
    (seq_random : ∀ (q : PiecewiseParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (piecewiseConstantDensity R q)
        (DistributionReq.sequence (piecewiseConstantDist R step) (q, ()) g n))
    (seqWith_random : ∀ (q : PiecewiseParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (piecewiseConstantDensity R q)
        (DistributionReq.sequenceWith (piecewiseConstantDist R step) q g n)) :
    MeetsClassReq (T := R) (P := PiecewiseParam R) (H := Unit) (G := G) rnd :=
  realClassReq (piecewiseConstantSpec R step) within rnd seq_random seqWith_random []

/-- The density parameter `ρ_k = w_k / (S · (b_{k+1} - b_k))` of
[rand.dist.samp.pconst]/2. -/
def PiecewiseParam.rho (q : PiecewiseParam R) (k : Nat) : R :=
  q.weights.getD k 0 / (q.S * q.width k)

/-- [rand.dist.samp.pconst]/3: the default object has `ρ_0 = 1`. -/
theorem PiecewiseParam.default_rho_zero : (PiecewiseParam.default (R := R)).rho 0 = 1 := by
  unfold PiecewiseParam.rho
  have h1 : (PiecewiseParam.default (R := R)).weights.getD 0 0 = (1 : R) := rfl
  have h2 : (PiecewiseParam.default (R := R)).S = (1 : R) := by
    show weightSum [(1 : R)] = 1
    rw [weightSum, List.sum_cons, List.sum_nil, Semiring.add_zero]
  have h3 : (PiecewiseParam.default (R := R)).width 0 = (1 : R) := by
    simp only [PiecewiseParam.width, PiecewiseParam.b, PiecewiseParam.default, List.getD_cons_zero,
      List.getD_cons_succ, AddCommMonoid.zero_add]
    grind
  rw [h1, h2, h3, Semiring.mul_one, Field.div_eq_mul_inv, Semiring.one_mul, Field.inv_one]

/-- [rand.dist.samp.pconst]/4 to /6, the iterator constructor: if the boundary
sequence has fewer than two entries the default object is constructed;
otherwise the boundaries `b` of length `n + 1` are taken as given and the
first `n` weights of `w` are used (`w_k` for `k ≥ n` are ignored). -/
def pconstOfBounds (b w : List R) : PiecewiseParam R :=
  if b.length < 2 then PiecewiseParam.default else ⟨w.take (b.length - 1), b⟩

/-- The iterator constructor yields the default object when the boundary
sequence is too short. -/
theorem pconstOfBounds_of_short {b w : List R} (h : b.length < 2) :
    pconstOfBounds b w = PiecewiseParam.default := if_pos h

/-- The iterator constructor uses the first `n` weights and all `n + 1`
boundaries. -/
theorem pconstOfBounds_of_long {b w : List R} (h : ¬ b.length < 2) :
    (pconstOfBounds b w).weights = w.take (b.length - 1) ∧ (pconstOfBounds b w).bounds = b := by
  rw [pconstOfBounds, if_neg h]; exact ⟨rfl, rfl⟩

/-- [rand.dist.samp.pconst]/5 to /6: the iterator constructor yields a valid
parameter set when the boundaries strictly increase, the weights are
non-negative and the weight sum of the used weights is positive. -/
theorem pconstOfBounds_valid (b w : List R) (hb : 2 ≤ b.length) (hw : b.length - 1 ≤ w.length)
    (hinc : ∀ k, k + 1 < b.length → b.getD k 0 < b.getD (k + 1) 0)
    (hnn : ∀ v ∈ w, (0 : R) ≤ v) (hS : 0 < weightSum (w.take (b.length - 1))) :
    (pconstOfBounds b w).Valid := by
  rw [pconstOfBounds, if_neg (by omega)]
  have hn : (w.take (b.length - 1)).length = b.length - 1 := by
    rw [List.length_take, Nat.min_eq_left hw]
  refine ⟨?_, ?_, hS, ?_, ?_⟩
  · show 0 < (w.take (b.length - 1)).length
    rw [hn]; omega
  · intro v hv
    have := hnn v (List.mem_of_mem_take hv)
    exact this
  · show b.length = (w.take (b.length - 1)).length + 1
    rw [hn]; omega
  · intro k hk; exact hinc k hk

/-- [rand.dist.samp.pconst]/7 to /9, the `initializer_list` constructor: for
fewer than two boundaries the default object; otherwise the weights are
`w_k = fw((b_{k+1} + b_k) / 2)`, the weights at the interval midpoints. -/
def pconstOfMidpoints (bl : List R) (fw : R → R) : PiecewiseParam R :=
  if bl.length < 2 then PiecewiseParam.default
  else ⟨(bl.zip bl.tail).map (fun p => fw ((p.1 + p.2) / 2)), bl⟩

/-- The `initializer_list` constructor yields the default object for fewer
than two boundaries. -/
theorem pconstOfMidpoints_of_short {bl : List R} (fw : R → R) (h : bl.length < 2) :
    pconstOfMidpoints bl fw = PiecewiseParam.default := if_pos h

/-- [rand.dist.samp.pconst]/8 to /9: with at least two boundaries the weights are
the values of `fw` at the midpoints of consecutive boundaries. -/
theorem pconstOfMidpoints_weight {bl : List R} (fw : R → R) (h : ¬ bl.length < 2) {k : Nat}
    (hk : k + 1 < bl.length) :
    (pconstOfMidpoints bl fw).weights.getD k 0 = fw ((bl.getD k 0 + bl.getD (k + 1) 0) / 2) := by
  rw [pconstOfMidpoints, if_neg h]
  show ((bl.zip bl.tail).map _).getD k 0 = _
  rw [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos (by
    rw [List.length_map _, List.length_zip, List.length_tail]; omega)]
  rw [List.getElem_map, List.getElem_zip, List.getElem_tail (by rw [List.length_tail]; omega)]
  rw [← List.getElem_eq_getD (i := k) (0 : R), ← List.getElem_eq_getD (i := k + 1) (0 : R)]

/-- [rand.dist.samp.pconst]/9: `fw` is invoked exactly `n` times (so not more
than `n`), where `n = bl.length - 1` is the number of intervals. -/
theorem pconstOfMidpoints_length {bl : List R} (fw : R → R) (h : ¬ bl.length < 2) :
    ((pconstOfMidpoints bl fw).weights.map fw).length = bl.length - 1 := by
  rw [pconstOfMidpoints, if_neg h]
  show (((bl.zip bl.tail).map _).map fw).length = _
  rw [List.length_map _, List.length_map _, List.length_zip, List.length_tail]
  exact Nat.min_eq_right (Nat.sub_le bl.length 1)

/-- The step `δ = (xmax - xmin) / n` of the `UnaryOperation` constructor
([rand.dist.samp.pconst]/10 to /13). -/
def pconstDelta (xmin xmax : R) (n : Nat) : R := (xmax - xmin) / natR n

/-- [rand.dist.samp.pconst]/10 to /13, the `UnaryOperation` constructor: for
`nw = 0` the default object; otherwise `n = nw`, the boundaries are
`b_k = xmin + k · δ` for `k = 0, …, n` and the weights are
`w_k = fw(b_k + δ / 2)` for `k = 0, …, n - 1`. -/
def pconstOfUniform (nw : Nat) (xmin xmax : R) (fw : R → R) : PiecewiseParam R :=
  if nw = 0 then PiecewiseParam.default
  else ⟨(List.range nw).map (fun k => fw (xmin + natR k * pconstDelta xmin xmax nw
            + pconstDelta xmin xmax nw / 2)),
        (List.range (nw + 1)).map (fun k => xmin + natR k * pconstDelta xmin xmax nw)⟩

/-- The `UnaryOperation` constructor yields the default object for `nw = 0`. -/
theorem pconstOfUniform_zero (xmin xmax : R) (fw : R → R) :
    pconstOfUniform 0 xmin xmax fw = PiecewiseParam.default := if_pos rfl

/-- [rand.dist.samp.pconst]/12: the boundaries are `b_k = xmin + k · δ`. -/
theorem pconstOfUniform_bounds {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0)
    {k : Nat} (hk : k < nw + 1) :
    (pconstOfUniform nw xmin xmax fw).bounds.getD k 0 = xmin + natR k * pconstDelta xmin xmax nw := by
  rw [pconstOfUniform, if_neg hn]
  show ((List.range (nw + 1)).map _).getD k 0 = _
  rw [List.getD_eq_getElem?_getD, List.getD_getElem?,
    dif_pos ((List.length_map _).trans List.length_range ▸ hk)]
  rw [List.getElem_map, List.getElem_range (n := nw + 1) (by rw [List.length_range]; exact hk)]

/-- [rand.dist.samp.pconst]/12: the weights are `w_k = fw(b_k + δ/2)`. -/
theorem pconstOfUniform_weight {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0)
    {k : Nat} (hk : k < nw) :
    (pconstOfUniform nw xmin xmax fw).weights.getD k 0
      = fw (xmin + natR k * pconstDelta xmin xmax nw + pconstDelta xmin xmax nw / 2) := by
  rw [pconstOfUniform, if_neg hn]
  show ((List.range nw).map _).getD k 0 = _
  rw [List.getD_eq_getElem?_getD, List.getD_getElem?,
    dif_pos ((List.length_map _).trans List.length_range ▸ hk)]
  rw [List.getElem_map, List.getElem_range (n := nw) (by rw [List.length_range]; exact hk)]

/-- [rand.dist.samp.pconst]/13: `fw` is invoked exactly `n = nw` times. -/
theorem pconstOfUniform_length {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0) :
    ((pconstOfUniform nw xmin xmax fw).weights.map fw).length = nw := by
  rw [pconstOfUniform, if_neg hn]
  show (((List.range nw).map _).map fw).length = _
  exact (List.length_map _).trans ((List.length_map _).trans List.length_range)

/-- [rand.dist.samp.pconst]/11 to /12: when `0 < δ` and `fw` is non-negative,
the `UnaryOperation` constructor yields a parameter set satisfying every
precondition of /2 except possibly `0 < S`, which is assumed. -/
theorem pconstOfUniform_valid {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0)
    (hd : 0 < pconstDelta xmin xmax nw) (hf : ∀ y, (0 : R) ≤ fw y)
    (hS : 0 < (pconstOfUniform nw xmin xmax fw).S) :
    (pconstOfUniform nw xmin xmax fw).Valid := by
  have hb (k : Nat) (hk : k < nw + 1) :
      ((List.range (nw + 1)).map (fun k => xmin + natR k * pconstDelta xmin xmax nw)).getD k 0
        = xmin + natR k * pconstDelta xmin xmax nw := by
    rw [List.getD_eq_getElem?_getD, List.getD_getElem?,
      dif_pos ((List.length_map _).trans List.length_range ▸ hk)]
    rw [List.getElem_map, List.getElem_range (n := nw + 1) (by rw [List.length_range]; exact hk)]
  have hlen : ((List.range (nw + 1)).map (fun k => xmin + natR k * pconstDelta xmin xmax nw)).length
      = ((List.range nw).map (fun k => fw (xmin + natR k * pconstDelta xmin xmax nw
            + pconstDelta xmin xmax nw / 2))).length + 1 := by
    rw [List.length_map _, List.length_map _, List.length_range, List.length_range]
  refine ⟨?_, ?_, hS, ?_, ?_⟩
  · rw [pconstOfUniform, if_neg hn]
    show 0 < ((List.range nw).map (fun k => fw (xmin + natR k * pconstDelta xmin xmax nw
            + pconstDelta xmin xmax nw / 2))).length
    rw [List.length_map _, List.length_range]
    exact Nat.pos_of_ne_zero hn
  · rw [pconstOfUniform, if_neg hn]
    intro v hv
    obtain ⟨k, hk', hk''⟩ := List.mem_map.mp hv
    rw [← hk'']
    exact hf _
  · rw [pconstOfUniform, if_neg hn]
    exact hlen
  · rw [pconstOfUniform, if_neg hn]
    intro k hk
    rw [hlen] at hk
    simp only [PiecewiseParam.b]
    rw [List.length_map _, List.length_range] at hk
    rw [hb k (by omega), hb (k + 1) (by omega)]
    have hdist : natR (k + 1) * pconstDelta xmin xmax nw
        = natR k * pconstDelta xmin xmax nw + (1 : R) * pconstDelta xmin xmax nw := by
      have h1 : natR 1 = (1 : R) := Semiring.natCast_one (α := R)
      rw [natR_add (R := R), h1]
      generalize hN : natR (R := R) k = x
      grind
    rw [hdist, Semiring.one_mul]
    have hz : natR k * pconstDelta xmin xmax nw + (0 : R)
        < natR k * pconstDelta xmin xmax nw + pconstDelta xmin xmax nw :=
      OrderedAdd.add_lt_right _ hd
    have hza : natR k * pconstDelta xmin xmax nw + (0 : R)
        = natR k * pconstDelta xmin xmax nw := AddCommMonoid.add_zero _
    rw [hza] at hz
    exact OrderedAdd.add_lt_right xmin hz

/-- [rand.dist.samp.pconst]/14: `intervals()` returns a vector of size `n + 1`
whose `k`-th element is `b_k`. -/
def PiecewiseParam.intervals (q : PiecewiseParam R) : List R := q.bounds

theorem PiecewiseParam.intervals_length {q : PiecewiseParam R} (h : q.Valid) :
    q.intervals.length = q.n + 1 := by
  rw [PiecewiseParam.intervals, ← h.2.2.2.1]

theorem PiecewiseParam.intervals_getElem {q : PiecewiseParam R} {k : Nat}
    (hk : k < q.bounds.length) : q.intervals[k]'(by exact hk) = q.b k := by
  show q.bounds[k]'(by exact hk) = q.bounds.getD k 0
  exact List.getElem_eq_getD (0 : R)

/-- [rand.dist.samp.pconst]/15: `densities()` returns a vector of size `n`
whose `k`-th element is `ρ_k`. -/
def PiecewiseParam.densities (q : PiecewiseParam R) : List R :=
  (List.range q.n).map q.rho

theorem PiecewiseParam.densities_length (q : PiecewiseParam R) : q.densities.length = q.n := by
  show ((List.range q.n).map q.rho).length = q.n
  exact (List.length_map _).trans List.length_range

theorem PiecewiseParam.densities_getElem {q : PiecewiseParam R} {k : Nat} (hk : k < q.n) :
    q.densities[k]'(by rw [PiecewiseParam.densities_length q]; exact hk) = q.rho k := by
  simp only [PiecewiseParam.densities, List.getElem_map, List.length_map, List.length_range]
  rw [List.getElem_range (n := q.n) (List.length_range ▸ hk)]

/-- `densities()[k]` is the `ρ_k` of /2. -/
theorem PiecewiseParam.densities_getElem' {q : PiecewiseParam R} {k : Nat} (hk : k < q.n) :
    q.densities[k]'(by rw [PiecewiseParam.densities_length q]; exact hk) = q.weights.getD k 0 / (q.S * q.width k) :=
  PiecewiseParam.densities_getElem hk

end Piecewise

end CppStd.Numerics.Part03
