import CppStd.Algorithms.Part05.HeapGeneral
import CppStd.Algorithms.Part05.Partitions

/-!
# Notes and approximate complexity bounds

Remaining paragraphs that the executable models do not reproduce literally:
the "approximately" complexity of `partial_sort` ([partial.sort]/5) and of
`partial_sort_copy` ([partial.sort.copy]/7), and the notes attached to
`partition_copy` ([alg.partitions]/18) and to `stable_partition`
([alg.partitions]/13).
-/

namespace CppStd.Algorithms.Part05

open List

/-! ## "Approximately" bounds -/

/-- [partial.sort]/5 Complexity, as the draft states it: approximately
`(last - first) * log (middle - first)` comparisons. `N = last - first`,
`M = middle - first`. -/
def partialSortApproxCount (N M : Nat) : Nat := N * Nat.log2 M

/-- [partial.sort]/5: the approximate count of the draft is bounded by the
bound recorded for the model, `(N + 1) * log (N + 1)` comparisons, for every
admissible `middle` (`M ≤ N`). -/
theorem partialSortApproxCount_le (N M : Nat) (hM : M ≤ N) (o : Overload) :
    partialSortApproxCount N M ≤ (partialSortComplexity o).comparisons.getD id N := by
  unfold partialSortApproxCount partialSortComplexity
  have hlog : Nat.log2 M ≤ Nat.log2 (N + 1) := by
    refine log2_mono (Nat.le_succ_of_le hM) ?_
    omega
  have hlog' : Nat.log2 N ≤ Nat.log2 (N + 1) := by
    refine log2_mono (Nat.le_succ N) ?_
    omega
  have h1 : N * Nat.log2 M ≤ N * Nat.log2 (N + 1) := Nat.mul_le_mul_left _ hlog
  simp only [Option.getD_some]
  omega

/-- Twice as many projections as comparisons: the draft's proportion of
projections to comparisons for `partial_sort` and `partial_sort_copy`. -/
theorem partialSortComplexity_projections_twice (o : Overload) (n : Nat) :
    (partialSortComplexity o).projections.getD id n =
      2 * (partialSortComplexity o).comparisons.getD id n := by
  simp [partialSortComplexity]

/-- [partial.sort.copy]/7 Complexity, as the draft states it: approximately
`(last - first) * log N` comparisons, where `N` is the number of elements
copied, `min(last - first, result_last - result_first)`. -/
def partialSortCopyApproxCount (last first N : Nat) : Nat := (last - first) * Nat.log2 N

/-- [partial.sort.copy]/7: the approximate count of the draft is at most the
bound recorded for the model when the output range can hold every element
(`N = last - first`); in general it is bounded by `(last - first) * log (N + 1)`. -/
theorem partialSortCopyApproxCount_le (last first N : Nat) (hN : N ≤ last - first) :
    partialSortCopyApproxCount last first N ≤
      (partialSortCopyComplexity.comparisons.getD id) (last - first) := by
  have hlog : Nat.log2 N ≤ Nat.log2 ((last - first) + 1) := by
    refine log2_mono (Nat.le_succ_of_le hN) ?_
    omega
  have h1 : (last - first) * Nat.log2 N ≤ (last - first) * Nat.log2 ((last - first) + 1) :=
    Nat.mul_le_mul_left _ hlog
  simp only [partialSortCopyApproxCount, partialSortCopyComplexity, Option.getD_some]
  omega

/-- [partial.sort.copy]/7: twice as many projections as comparisons, exactly. -/
theorem partialSortCopyComplexity_projections_twice (n : Nat) :
    partialSortCopyComplexity.projections.getD id n =
      2 * partialSortCopyComplexity.comparisons.getD id n := by
  simp [partialSortCopyComplexity]

/-! ## [alg.partitions]/18: the CopyConstructible note -/

/-- [alg.partitions]/18 (Note): for the parallel overloads of `partition_copy`
(in namespace `std` if the value type does not meet the CopyConstructible
requirements, in namespace `ranges` if it does not model `copy_constructible`),
a performance cost is possible. The note does not apply to the sequential
overloads nor to copy-constructible value types. -/
def parallelCopyCost (o : Overload) (copyConstructible : Bool) : Bool :=
  o.parallel && copyConstructible == false

/-- The note applies to an overload exactly when it is parallel and the value
type is not copy-constructible. -/
abbrev ParallelCopyCost (o : Overload) (copyConstructible : Bool) : Prop :=
  parallelCopyCost o copyConstructible = true

/-- The note never applies to a sequential overload. -/
theorem parallelCopyCost_sequential {o : Overload} (h : ¬ o.parallel)
    (copyConstructible : Bool) : ¬ ParallelCopyCost o copyConstructible := by
  simp [ParallelCopyCost, parallelCopyCost, h]

/-- The note never applies when the value type is copy-constructible. -/
theorem parallelCopyCost_copyConstructible {o : Overload}
    (h : copyConstructible = true) : ¬ ParallelCopyCost o copyConstructible := by
  simp [ParallelCopyCost, parallelCopyCost, h]

/-- Cost model for the note: the number of applications of the predicate and
projection is `N` for every overload; the parallel overloads add a copy cost
proportional to the input size when the value type is not copy-constructible. -/
def partitionCopyCost (o : Overload) (copyConstructible : Bool) (n : Nat) : Nat :=
  n + if parallelCopyCost o copyConstructible = true then n else 0

/-- [alg.partitions]/18 (Note): with a copy-constructible value type, or for a
sequential overload, the cost of `partition_copy` is the `N` applications of
the predicate and projection of /22. -/
theorem partitionCopyCost_no_extra {o : Overload} (copyConstructible : Bool)
    (h : ¬ ParallelCopyCost o copyConstructible) (n : Nat) :
    partitionCopyCost o copyConstructible n = n := by
  simp only [partitionCopyCost, h, ite_false, Nat.add_zero]

/-- The parallel overloads with a non-copy-constructible value type pay the
extra copy cost: the cost is `2N`. -/
theorem partitionCopyCost_parallel_not_copyable {o : Overload} (copyConstructible : Bool)
    (h : ParallelCopyCost o copyConstructible) (n : Nat) :
    partitionCopyCost o copyConstructible n = 2 * n := by
  simp only [partitionCopyCost, h, ite_true]
  omega

/-- [alg.partitions]/18 (Note): every parallel overload of `partition_copy` in
either namespace is subject to the cost, and no sequential overload is. -/
theorem parallelCopyCost_partitionCopyOverloads :
    ∀ o ∈ partitionCopyOverloads,
      (o.parallel ↔ ParallelCopyCost o False) ∧ ¬ ParallelCopyCost o True := by
  intro o _
  constructor
  · simp [ParallelCopyCost, parallelCopyCost]
  · simp [ParallelCopyCost, parallelCopyCost]

/-! ## [alg.partitions]/13: swaps of `stable_partition` -/

/-- Extra memory available to `stable_partition`, in element slots. -/
def ExtraMemory := Nat

/-- [alg.partitions]/13 Complexity: `stable_partition` performs at most
`N log₂ N` swaps, but only `O(N)` swaps if there is enough extra memory. -/
def stablePartitionSwapBound (extra : Nat) (n : Nat) : Nat :=
  if n ≤ extra then n else n * Nat.log2 (n + 1)

/-- With at least `N` slots of extra memory, the number of swaps is at most `N`. -/
theorem stablePartitionSwapBound_enoughMemory (extra n : Nat) (h : n ≤ extra) :
    stablePartitionSwapBound extra n = n := by
  simp only [stablePartitionSwapBound, h, reduceIte]

/-- Without enough extra memory, the general bound `N log₂ (N + 1)` holds. -/
theorem stablePartitionSwapBound_le_general (extra n : Nat) :
    stablePartitionSwapBound extra n ≤ n * Nat.log2 (n + 1) := by
  unfold stablePartitionSwapBound
  split
  · rename_i h
    cases n with
    | zero => simp
    | succ m =>
      have h1 : 1 ≤ Nat.log2 (m + 1 + 1) :=
        (Nat.le_log2 (n := m + 1 + 1) (k := 1) (by omega)).mpr (by rw [Nat.pow_one]; omega)
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ h1) (Nat.le_refl _)
  · exact Nat.le_refl _

/-- With enough extra memory the swap count is `O(N)`. -/
theorem stablePartitionSwapBound_BigO : BigO (fun m => stablePartitionSwapBound m m) id :=
  ⟨1, fun m => by
    simp only [stablePartitionSwapBound, Nat.le_refl, reduceIte, id_eq, Nat.one_mul]
    omega⟩

/-! ## [alg.partitions]/10: relative order in both groups -/

/-- [alg.partitions]/10 Effects (Remark): `stable_partition` preserves the
relative order of the elements in both groups: the elements satisfying the
predicate keep their order and so do the others. -/
theorem stablePartition_preserves_order (p : α → Bool) (l : List α) :
    List.Sublist (l.filter p) (stablePartition p l) ∧
      List.Sublist (l.filter (fun x => ¬p x)) (stablePartition p l) := by
  rw [stablePartition, partition_eq]
  exact ⟨List.sublist_append_left _ _, List.sublist_append_right _ _⟩

/-! ## [alg.partitions]/24: using `partition_point` -/

/-- Every element of `filter p` satisfies `p`, so `takeWhile p` takes all of it. -/
theorem takeWhile_filter_self (p : α → Bool) (l : List α) :
    (l.filter p).takeWhile p = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · rw [List.takeWhile_cons]
      rename_i h
      simp only [h, reduceIte, ih]
    · exact ih

/-- No element of `filter (fun x => ¬p x)` satisfies `p`, so `takeWhile p`
stops at once. -/
theorem takeWhile_filter_neg (p : α → Bool) (l : List α) :
    (l.filter (fun x => ¬p x)).takeWhile p = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · rename_i h
      rw [List.takeWhile_cons]
      have hp : p a = false := by simpa using h
      simp only [hp, reduceCtorEq, reduceIte]
    · exact ih

/-- [alg.partitions]/24 Returns: for a partitioned range, `partition_point`
returns the boundary; applied to the result of `partition` it is the number of
elements satisfying the predicate. -/
theorem partitionPoint_partition (p : α → Bool) (l : List α) :
    partitionPoint p (partition p l) = (l.filter p).length := by
  unfold partitionPoint lowerBound
  rw [partition_eq, List.takeWhile_append, takeWhile_filter_self, takeWhile_filter_neg]
  simp only [List.append_nil, Nat.add_zero, reduceIte]

end CppStd.Algorithms.Part05
