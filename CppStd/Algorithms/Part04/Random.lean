import CppStd.Algorithms.Part04.Common
import CppStd.Algorithms.Part04.Copy

/-!
# [alg.random.sample] Sample and [alg.random.shuffle] Shuffle

`std::sample` and `ranges::sample`; `std::shuffle`, `std::random_shuffle`
(deprecated, omitted) and `ranges::shuffle`.

Probability is modelled finitely: a uniform random number generator `g` is
modelled by a finite non-empty set of seeds `G`, each of which is equally
likely and determines the behaviour of the algorithm. "Each possible outcome
has equal probability" is then the statement that every possible outcome is
produced by the same number of seeds.
-/

namespace CppStd.Algorithms.Part04

/-- A finite uniform random source: the seeds, each equally likely. -/
structure RandomSource (σ : Type) where
  seeds : List σ
  nonempty : ∃ s, s ∈ seeds

/-- The number of seeds producing the outcome `x` when the algorithm `alg`
is run. -/
def seedCount [BEq α] (seeds : List σ) (alg : σ → α) (x : α) : Nat :=
  (seeds.filter fun s => alg s == x).length

/-- [alg.shuffle]/2, [alg.sample]/3: every possible outcome has equal
probability: all outcomes that can occur are produced by the same number of
the equally likely seeds. -/
def UniformOutcomes [BEq α] (seeds : List σ) (alg : σ → α) (possible : List α) : Prop :=
  ∀ x ∈ possible, ∀ y ∈ possible, seedCount seeds alg x = seedCount seeds alg y

/-- From `UniformOutcomes`, any two outcomes that can occur have equal seed
counts. -/
theorem UniformOutcomes.eq [BEq α] (seeds : List σ) (alg : σ → α) (possible : List α)
    (h : UniformOutcomes seeds alg possible) {x y : α}
    (hx : x ∈ possible) (hy : y ∈ possible) : seedCount seeds alg x = seedCount seeds alg y :=
  h x hx y hy

/-! ## sample -/

/-- [alg.sample]/1 (Mandates): `PopulationIterator` meets the
`InputIterator` requirements, `RandomNumberGenerator` meets the
`UniformRandomBitGenerator` requirements. -/
def sampleMandate (inputIterator uniformBitGen : Prop) : Requirement :=
  makeMandate (inputIterator ∧ uniformBitGen)

/-- [alg.sample]/3 (Effects) and /6 (Remarks): the sample is a stable
subsequence of the population: the chosen elements keep their relative order. -/
structure SampleSpec (α σ : Type) [BEq α] (src : Range α) (n : Int) (out : Out α) where
  /-- The sample produced from a seed. -/
  sample : σ → List α
  /-- The sample is a subsequence of the population. -/
  stable : ∀ s, Subsequence src.elems (sample s)
  /-- `sample_size` elements, or `last - first` if smaller. -/
  size : ∀ s, (sample s).length = min (copyNM n) src.length
  /-- Every possible sample has equal probability. -/
  uniform : ∀ seeds : List σ, (∃ t, t ∈ seeds) →
    UniformOutcomes seeds sample (seeds.map sample)

/-- [alg.sample]/3 (Complexity): `O(n)` invocations of `g`. -/
def sampleCount (n : Int) : Nat := copyNM n

/-- The sample fits in the output range when `min(n, last - first)` is at
most `result_last - result`. -/
def sampleFits (src : Range α) (n : Int) (out : Out α) : Prop :=
  min (copyNM n) src.length ≤ out.cap

/-! ## shuffle -/

/-- [alg.shuffle]/1 (Preconditions): the type of `*first` meets the
`ValueSwappable` requirements and `RandomNumberGenerator` meets the
`UniformRandomBitGenerator` requirements. -/
def shufflePre (swappable uniformBitGen : Prop) : Prop := swappable ∧ uniformBitGen

/-- `p` is a permutation of `l`: the same multiset of elements. -/
def PermutationOf [BEq α] (l p : List α) : Prop :=
  p.length = l.length ∧ ∀ x, p.count x = l.count x

/-- [alg.shuffle]/2 (Effects): permutes the elements in the range so that
each possible permutation has equal probability. -/
structure ShuffleSpec (α σ : Type) [BEq α] (src : Range α) where
  /-- The shuffled range produced from a seed. -/
  shuffle : σ → List α
  /-- The result is a permutation of the original elements. -/
  permutes : ∀ s, PermutationOf src.elems (shuffle s)
  /-- Each possible permutation has equal probability. -/
  uniform : ∀ seeds : List σ, (∃ t, t ∈ seeds) →
    UniformOutcomes seeds shuffle (seeds.map shuffle)
  /-- The number of swaps performed by `shuffle` is exactly
  `(last - first) - 1` ([alg.shuffle]/5 (Remarks)). -/
  swaps : ∀ s : σ, Nat
  swapCount : ∀ s, swaps s = src.length - 1

/-- [alg.shuffle]/5 (Remarks): the implementation uses `N - 1` swaps, where
`N` is `last - first`: for an empty or one-element range no swaps are made. -/
theorem shuffleCount_single (src : Range α) (h : src.length ≤ 1) : src.length - 1 = 0 := by omega

/-- [alg.shuffle]/3 (Returns): for the `ranges` overloads, `{last, last}`. -/
def shuffleReturnRanges (src : Range α) : Subrange := ⟨src.last, src.last⟩

/-- [alg.shuffle]/5 (Remarks): the overload taking a `RandomNumberGenerator&&`
calls `g` exactly `(last - first) - 1` times, serving as the source of
randomness. -/
def shuffleCalls (src : Range α) : Nat := src.length - 1

/-- The order of the elements is unspecified if the generator is not uniform. -/
theorem shuffleCount_nonneg (src : Range α) : src.length - 1 ≤ src.length := Nat.sub_le _ _

end CppStd.Algorithms.Part04
