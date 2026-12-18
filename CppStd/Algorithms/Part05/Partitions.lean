import CppStd.Algorithms.Part05.BinarySearch

/-!
# Partitions: [alg.partitions], `is_partitioned`, `partition`,
`stable_partition`, `partition_copy`, `partition_point`
-/

namespace CppStd.Algorithms.Part05

open List

/-! ## `is_partitioned` -/

/-- The overloads of `is_partitioned`: `std` (iterator and parallel) and
`ranges` (iterator, range and their parallel versions); the `std` overloads
have no projection. -/
def isPartitionedOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, true, false, false, false⟩,
   ⟨.ranges, false, false, false, true⟩, ⟨.ranges, false, true, false, true⟩,
   ⟨.ranges, true, false, false, true⟩, ⟨.ranges, true, true, false, true⟩]

/-- `is_partitioned(first, last, pred)`: `true` if and only if the elements of
the range are partitioned with respect to `bool(invoke(pred, invoke(proj, e)))`
(modelled as the predicate `p`). -/
def isPartitioned (p : α → Bool) : List α → Bool
  | [] => true
  | a :: l => if p a then isPartitioned p l else l.all (fun e => !p e)

/-- Partitioning of a nonempty range whose first element satisfies `p` is
partitioning of the rest. -/
theorem partitionedBy_cons_of_true {p : α → Bool} {a : α} {l : List α} (h : p a = true) :
    PartitionedBy p (a :: l) ↔ PartitionedBy p l := by
  constructor
  · intro hp
    exact (List.pairwise_cons.mp hp).2
  · intro hp
    exact List.pairwise_cons.mpr ⟨fun x _ => by rw [h]; intro _; rfl, hp⟩

/-- Partitioning of a nonempty range whose first element fails `p` means that
no element of the rest satisfies `p`. -/
theorem partitionedBy_cons_of_false {p : α → Bool} {a : α} {l : List α} (h : p a = false) :
    PartitionedBy p (a :: l) ↔ ∀ x ∈ l, p x = false := by
  constructor
  · intro hp x hx
    have h1 : p x = true → p a = true := (List.pairwise_cons.mp hp).1 x hx
    cases hpx : p x with
    | false => rfl
    | true => rw [h1 hpx] at h; simp at h
  · intro hex
    have hnil : PartitionedBy p l := by
      rw [partitionedBy_iff_getElem]
      intro i j hi hj hij hb
      exact absurd hb (by rw [hex _ (List.mem_iff_getElem.mpr ⟨j, hj, rfl⟩)]; simp)
    exact List.pairwise_cons.mpr ⟨fun x hx hpx => absurd hpx (by rw [hex x hx]; simp), hnil⟩

/-- [alg.partitions] `is_partitioned` Returns. -/
theorem isPartitioned_iff (p : α → Bool) (l : List α) :
    isPartitioned p l = true ↔ PartitionedBy p l := by
  induction l with
  | nil => simp [isPartitioned, PartitionedBy]
  | cons a l ih =>
    simp only [isPartitioned]
    cases h : p a with
    | true => simp only [ite_true, ih, partitionedBy_cons_of_true h]
    | false =>
      simp only [Bool.false_eq_true, ite_false, ih, partitionedBy_cons_of_false h,
        List.all_eq_true]
      constructor
      · intro hex x hx
        have hx' := hex x hx
        simp only [Bool.not_eq_true'] at hx'
        exact hx'
      · intro hex x hx
        simp only [hex x hx]
        rfl

/-- [alg.partitions] `is_partitioned` Complexity: linear; at most
`last - first` applications of `pred` and `proj`. -/
def isPartitionedComplexity : Complexity :=
  { predicateApps := some (fun n => n) }

/-- A Boolean query on a range: it leaves the range unchanged and returns
a `bool`. -/
structure BoolQueryAlgorithm (α : Type) where
  /-- The overloads of the synopsis. -/
  overloads : List Overload
  /-- Preconditions on the range. -/
  expects : Overload → List α → Prop
  /-- The result. -/
  result : List α → Bool
  /-- Complexity. -/
  complexity : Complexity

def isPartitionedAlgorithm (p : α → Bool) : BoolQueryAlgorithm α :=
  { overloads := isPartitionedOverloads
    expects := fun _ _ => True
    result := isPartitioned p
    complexity := isPartitionedComplexity }

/-! ## `partition` -/

/-- The overloads of `partition` and `stable_partition`: `std` (iterator and
parallel) and `ranges` (iterator, range and parallel). -/
def partitionOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, true, false, false, false⟩,
   ⟨.ranges, false, false, false, true⟩, ⟨.ranges, false, true, false, true⟩,
   ⟨.ranges, true, false, false, true⟩, ⟨.ranges, true, true, false, true⟩]

/-- [alg.partitions] `partition` Effects: places all elements satisfying `p`
before all elements that do not; Returns: `i` is the first element not
satisfying `p`. -/
def PartitionEffects (p : α → Bool) (l l' : List α) : Prop :=
  l' ~ l ∧ ∃ k : Nat, k ≤ l'.length ∧
    (∀ x ∈ l'.take k, p x = true) ∧ (∀ x ∈ l'.drop k, p x = false)

/-- The executable model of `partition`: the elements satisfying `p`, then
the others; the returned offset is the number of elements satisfying `p`. -/
def partition (p : α → Bool) (l : List α) : List α :=
  l.filter p ++ l.filter (fun x => ¬p x)

theorem partition_eq (p : α → Bool) (l : List α) :
    partition p l = l.filter p ++ l.filter (fun x => ¬p x) := rfl

/-- [alg.partitions] `partition` Effects, for the model. -/
theorem partition_effects (p : α → Bool) (l : List α) : PartitionEffects p l (partition p l) := by
  refine ⟨List.filter_append_perm p l, (l.filter p).length, ?_, ?_, ?_⟩
  · rw [partition_eq, List.length_append]; omega
  · rw [partition_eq, List.take_left' rfl]
    exact fun x hx => (List.mem_filter.mp hx).2
  · rw [partition_eq, List.drop_left' rfl]
    intro x hx
    have h2 := (List.mem_filter.mp hx).2
    simp only [decide_eq_true_eq] at h2
    exact (Bool.not_eq_true _).mp h2

/-- [alg.partitions] `partition` Complexity: exactly `N` applications of the
predicate and projection; at most `N / 2` swaps for bidirectional iterators
and at most `N` swaps otherwise; `O(N log N)` swaps and `O(N)` applications of
the predicate for the parallel overloads. -/
def partitionComplexity (o : Overload) : Complexity :=
  { predicateApps := some (fun n => n),
    swaps := some (fun n => if o.parallel then n * Nat.log2 (n + 1) else n) }

/-- A partitioning algorithm: it rearranges the range and returns the offset
`i` of the first element not satisfying the predicate (`std`) or the subrange
`{i, last}` (`ranges`). -/
structure PartitionAlgorithm (α : Type) where
  /-- The overloads of the synopsis. -/
  overloads : List Overload
  /-- Preconditions on the range. -/
  expects : Overload → StdRequirements α → List α → Prop
  /-- Effects: relation between the input range and the resulting range. -/
  effects : List α → List α → Prop
  /-- Returns: the offset from `first` of the returned iterator. -/
  returns : Overload → List α → List α → Option Nat
  /-- Complexity. -/
  complexity : Overload → Complexity

/-- [alg.partitions] `partition` Expects: for the `std` overloads,
`ForwardIterator` meets the ValueSwappable requirements; the `ranges`
overloads state `permutable` as a constraint in the synopsis. -/
def partitionExpects (o : Overload) (R : StdRequirements α) (_l : List α) : Prop :=
  o.ns ≠ Namespace.std ∨ R.valueSwappable

/-- The specification of `std::partition` / `ranges::partition`. -/
def partitionAlgorithm (p : α → Bool) : PartitionAlgorithm α :=
  { overloads := partitionOverloads
    expects := partitionExpects
    effects := PartitionEffects p
    returns := fun _ _ l' => some ((l'.filter p).length)
    complexity := partitionComplexity }

/-- [alg.partitions] `partition` Complexity, parallel overloads: `O(N log N)`
swaps and `O(N)` applications of the predicate. -/
theorem partitionComplexity_parallel (o : Overload) :
    BigO (fun n => n * Nat.log2 (n + 1)) (fun n => n * Nat.log2 (n + 1)) ∧
      BigO (fun n => n) (fun n => n) :=
  ⟨⟨1, fun n => by omega⟩, ⟨1, fun n => by omega⟩⟩

/-! ## `stable_partition` -/

/-- [alg.partitions] `stable_partition` Effects: as `partition`, and the
relative order of the elements in both groups is preserved (each group is a
subsequence of the input). -/
def StablePartitionEffects (p : α → Bool) (l l' : List α) : Prop :=
  PartitionEffects p l l' ∧
    ∃ k : Nat, k ≤ l'.length ∧ (l'.take k <+ l) ∧ (l'.drop k <+ l)

/-- [alg.partitions] `stable_partition` Expects: for the `std` overloads,
`BidirectionalIterator` meets the ValueSwappable requirements and the type of
`*first` meets the MoveConstructible and MoveAssignable requirements. -/
def stablePartitionExpects (o : Overload) (R : StdRequirements α) (_l : List α) : Prop :=
  o.ns ≠ Namespace.std ∨ (R.valueSwappable ∧ R.moveConstructible ∧ R.moveAssignable)

/-- The executable model of `stable_partition`: the same as `partition`; the
filter model preserves the relative order within both groups. -/
def stablePartition (p : α → Bool) (l : List α) : List α := partition p l

/-- [alg.partitions] `stable_partition` Effects, for the model. -/
theorem stablePartition_effects (p : α → Bool) (l : List α) :
    StablePartitionEffects p l (stablePartition p l) := by
  refine ⟨partition_effects p l, (l.filter p).length, ?_, ?_, ?_⟩
  · rw [stablePartition, partition_eq, List.length_append]; omega
  · rw [stablePartition, partition_eq, List.take_left' rfl]
    exact List.filter_sublist
  · rw [stablePartition, partition_eq, List.drop_left' rfl]
    exact List.filter_sublist

/-- [alg.partitions] `stable_partition` Complexity: at most `N log₂ N` swaps
(`O(N)` with enough extra memory), exactly `N` applications of the predicate
and projection; `O(N log N)` swaps for the parallel overloads. -/
def stablePartitionComplexity (_o : Overload) : Complexity :=
  { predicateApps := some (fun n => n),
    swaps := some (fun n => n * Nat.log2 (n + 1)) }

/-- The specification of `std::stable_partition` / `ranges::stable_partition`. -/
def stablePartitionAlgorithm (p : α → Bool) : PartitionAlgorithm α :=
  { overloads := partitionOverloads
    expects := stablePartitionExpects
    effects := StablePartitionEffects p
    returns := fun _ _ l' => some ((l'.filter p).length)
    complexity := stablePartitionComplexity }

/-! ## `partition_copy` -/

/-- The overloads of `partition_copy`: `std` (unbounded and parallel) and
`ranges` (iterator and range, unbounded; parallel with explicit ends). -/
def partitionCopyOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, true, false, false, false⟩,
   ⟨.ranges, false, false, false, true⟩, ⟨.ranges, false, true, false, true⟩,
   ⟨.ranges, true, false, false, true⟩, ⟨.ranges, true, true, false, true⟩]

/-- The offset of the `(m + 1)`-th element of `l` satisfying `p`, or
`l.length` if there is no such element. -/
def nthTrueIndex (p : α → Bool) : List α → Nat → Nat
  | _, 0 => 0
  | [], _ => 0
  | a :: l, m + 1 => if p a then nthTrueIndex p l m + 1 else nthTrueIndex p l (m + 1) + 1

/-- [alg.partitions] `partition_copy` `/5`: `i1` is the iterator for which
`E(*i1)` is `true` and exactly `M` iterators `j` in `[first, i1)` satisfy
`E(*j)`, or `last` if no such iterator exists; modelled as the offset of the
`(M + 1)`-th element satisfying `p`. -/
def trueLimit (p : α → Bool) (l : List α) (m : Nat) : Nat := nthTrueIndex p l m

/-- [alg.partitions] `partition_copy` `/5`: `i2`, the analogous offset for the
elements not satisfying `p`. -/
def falseLimit (p : α → Bool) (l : List α) (k : Nat) : Nat := trueLimit (fun e => !p e) l k

/-- The bounds never exceed the length of the range. -/
theorem trueLimit_le (p : α → Bool) (l : List α) (m : Nat) : trueLimit p l m ≤ l.length := by
  induction l generalizing m with
  | nil => cases m <;> simp [trueLimit, nthTrueIndex]
  | cons a l ih =>
    cases m with
    | zero => simp [trueLimit, nthTrueIndex]
    | succ m =>
      simp only [trueLimit, nthTrueIndex, List.length_cons]
      cases h : p a with
      | true =>
        simp only [h, ite_true]
        have hle := ih m
        simp only [trueLimit] at hle
        omega
      | false =>
        simp only [h, Bool.false_eq_true, ite_false]
        have hle := ih (m + 1)
        simp only [trueLimit] at hle
        omega

/-- [alg.partitions] `partition_copy` Effects: copies each element of the
first `N = min(i1 - first, i2 - first)` elements to the output range for the
elements satisfying `p` or to the one for the others. Returns the numbers `Q`
and `V` of copied elements (`std`) together with `N` (`ranges`). -/
def partitionCopy (p : α → Bool) (l : List α) (mt mf : Nat) : Nat × List α × List α :=
  let n := min (trueLimit p l mt) (falseLimit p l mf)
  (n, (l.take n).filter p, (l.take n).filter (fun e => !p e))

/-- The copied elements are exactly the first `N` elements: each element of
the input prefix goes to exactly one output. -/
theorem partitionCopy_spec (p : α → Bool) (l : List α) (mt mf : Nat) :
    ∃ n : Nat, n ≤ l.length ∧
      (partitionCopy p l mt mf).2.1 = (l.take n).filter p ∧
      (partitionCopy p l mt mf).2.2 = (l.take n).filter (fun e => !p e) ∧
      (partitionCopy p l mt mf).1 = n := by
  refine ⟨min (trueLimit p l mt) (falseLimit p l mf), ?_, ?_, ?_, ?_⟩
  · have h1 := trueLimit_le p l mt
    have h2 : falseLimit p l mf ≤ l.length := trueLimit_le _ l mf
    omega
  · rfl
  · rfl
  · rfl

/-- [alg.partitions] `partition_copy` Complexity: at most `last - first`
applications of `pred` and `proj`. -/
def partitionCopyComplexity : Complexity :=
  { predicateApps := some (fun n => n) }

/-- The specification of `std::partition_copy` / `ranges::partition_copy`: the
overloads, with `M` and `K` the capacities of the two output ranges (`none`
for the unbounded overloads, which copy the whole range). -/
structure PartitionCopyAlgorithm (α : Type) where
  /-- The overloads of the synopsis. -/
  overloads : List Overload
  /-- The result for the given input and the capacities `M` and `K`. -/
  result : List α → Option Nat → Option Nat → Nat × List α × List α
  /-- Complexity. -/
  complexity : Complexity

/-- [alg.partitions] `partition_copy` Returns: `{out_true + Q, out_false + V}`
for `std`, `{first + N, out_true + Q, out_false + V}` for `ranges`. -/
def partitionCopyAlgorithm (p : α → Bool) : PartitionCopyAlgorithm α :=
  { overloads := partitionCopyOverloads
    result := fun l mt mf => partitionCopy p l (mt.getD l.length) (mf.getD l.length)
    complexity := partitionCopyComplexity }

/-! ## `partition_point` -/

/-- [alg.partitions] `partition_point` Expects: the elements are partitioned
with respect to `E(e)`. -/
def PartitionPointExpects (p : α → Bool) (l : List α) : Prop := PartitionedBy p l

/-- [alg.partitions] `partition_point` Returns: an iterator `mid` such that
`E(*i)` is `true` for all `i` in `[first, mid)` and `false` for all `i` in
`[mid, last)`; the lower bound of `p`. -/
def partitionPoint (p : α → Bool) (l : List α) : Nat := lowerBound p l

/-- [alg.partitions] `partition_point` Returns, for the model. -/
theorem partitionPoint_spec (p : α → Bool) (l : List α) (hp : PartitionedBy p l) :
    (∀ i (hi : i < l.length), i < partitionPoint p l → p l[i] = true) ∧
      (∀ i (hi : i < l.length), partitionPoint p l ≤ i → p l[i] = false) :=
  ⟨fun i hi h => lowerBound_all p l hi h, fun i hi h => lowerBound_none p l hp hi h⟩

/-- [alg.partitions] `partition_point` Complexity: `O(log(last - first))`
applications of `pred` and `proj`. -/
def partitionPointComplexity : Complexity :=
  { predicateApps := some (fun n => Nat.log2 n + 1) }

/-- The overloads of `partition_point`: `std` (no projection) and `ranges`
(iterator and range). -/
def partitionPointOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.ranges, false, false, false, true⟩,
   ⟨.ranges, false, true, false, true⟩]

/-- The specification of `std::partition_point` / `ranges::partition_point`. -/
def partitionPointAlgorithm (p : α → Bool) : BoundAlgorithm α :=
  { overloads := partitionPointOverloads
    expects := PartitionPointExpects p
    result := partitionPoint p
    complexity := partitionPointComplexity }

end CppStd.Algorithms.Part05
