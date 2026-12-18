import CppStd.Algorithms.Part05.HeapCorrect3

/-!
# Exact comparison bounds of the heap operations

[pop_heap] /5 and [sort_heap] /5: `pop_heap` uses at most `2 log(last - first)`
comparisons and `sort_heap` at most `2N log N`.
-/

namespace CppStd.Algorithms.Part05

open List

/-- Logarithm of the double. -/
theorem log2_two_mul_pos {m : Nat} (h : 0 < m) : Nat.log2 (2 * m) = Nat.log2 m + 1 :=
  Nat.log2_two_mul (Nat.ne_of_gt h)

/-- Auxiliary: `log₂ n - (log₂ m + 1)` when `2m ≤ n`. -/
theorem log2_sub_two_le {m n : Nat} (h : 2 * m ≤ n) (hm : 0 < m) (hn : n ≠ 0) :
    Nat.log2 n - (Nat.log2 m + 1) = Nat.log2 n - Nat.log2 (2 * m) := by
  rw [log2_two_mul_pos hm]

/-- The child chosen by `heapChild` is a child of `i`: `c ≥ 2i + 1`. -/
theorem heapChild_ge {lt : α → α → Bool} {l : List α} {n i c : Nat}
    (h : heapChild lt l n i = some c) : 2 * i + 1 ≤ c := by
  unfold heapChild at h
  split at h
  · split at h
    · split at h <;> simp_all <;> omega
    · simp_all <;> omega
  · simp_all <;> omega

/-- The child of `i` chosen by `heapChild` lies in the next level:
`log₂(c + 1) ≥ log₂(i + 1) + 1`, and the chosen child is below `n`. -/
theorem heapChild_log2 {lt : α → α → Bool} {l : List α} {n i c : Nat}
    (h : heapChild lt l n i = some c) (hi : i < n) :
    Nat.log2 (i + 1) + 1 ≤ Nat.log2 (c + 1) ∧ Nat.log2 (c + 1) ≤ Nat.log2 n := by
  have hcn : c < n := heapChild_lt lt l n i h
  have hchild : 2 * i + 1 ≤ c := heapChild_ge h
  refine ⟨?_, log2_mono (by omega) (by omega)⟩
  rw [← log2_two_mul_pos (by omega : (0 : Nat) < i + 1)]
  exact log2_mono (by omega) (by omega)

/-- [pop_heap] `/5`, [sort_heap] `/5` Complexity: a sift-down from index `i`
with enough fuel to reach the bottom performs at most
`2 (log₂ n - log₂ (i + 1))` comparisons: each step costs at most two
comparisons and descends one level. -/
theorem siftDownCount_log2 (lt : α → α → Bool) (n : Nat) :
    ∀ (fuel : Nat) (l : List α) (i : Nat), i < n → n ≤ 2 ^ fuel * (i + 1) →
      siftDownCount lt n l fuel i ≤ 2 * (Nat.log2 n - Nat.log2 (i + 1)) := by
  intro fuel
  induction fuel with
  | zero => intro l i _ _; simp [siftDownCount]
  | succ fuel ih =>
    intro l i hi hfuel
    simp only [siftDownCount]
    rw [ite_eq_left hi]
    split
    · rename_i c hc
      have hlog := heapChild_log2 hc hi
      have hcn : c < n := heapChild_lt lt l n i hc
      split
      · rename_i h
        have hge : 2 * i + 1 ≤ c := heapChild_ge hc
        have hfuel' : n ≤ 2 ^ fuel * (c + 1) := by
          have h3 : 2 ^ fuel * (2 * (i + 1)) ≤ 2 ^ fuel * (c + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          rw [Nat.pow_succ, Nat.mul_assoc] at hfuel
          exact Nat.le_trans hfuel h3
        have h1 := hlog.1
        have h2 := hlog.2
        split
        · split
          · have hrec := ih (swapIdx l i c h.1 h.2) c hcn hfuel'
            omega
          · simp; omega
        · split
          · have hrec := ih (swapIdx l i c h.1 h.2) c hcn hfuel'
            omega
          · simp; omega
      · simp
    · simp

/-- [pop_heap] `/5` Complexity: at most `2 log(last - first)` comparisons. -/
theorem popHeapCount_log2 (lt : α → α → Bool) (l : List α) :
    popHeapCount lt l ≤ 2 * Nat.log2 l.length := by
  unfold popHeapCount
  split
  · rename_i h
    have : Nat.log2 l.length = 0 := by
      cases l with
      | nil => simp
      | cons a l =>
        cases l with
        | nil => simp
        | cons => simp at h
    omega
  · rename_i h
    have hpos : 0 < l.length - 1 := by omega
    have hfuel : l.length - 1 ≤ 2 ^ (l.length - 1) * (0 + 1) := by
      rw [Nat.mul_one]
      exact two_pow_ge _
    have h := siftDownCount_log2 lt (l.length - 1) (l.length - 1)
      (swapIdx l 0 (l.length - 1) (by omega) (by omega)) 0 hpos hfuel
    rw [show Nat.log2 1 = 0 by decide] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (log2_mono (Nat.sub_le _ _) (by omega)))

/-- Auxiliary arithmetic lemma for [sort_heap] `/5`: `(2(k + 1)) · L = 2k · L + 2 · L`. -/
theorem two_succ_mul (k L : Nat) : 2 * (k + 1) * L = 2 * k * L + 2 * L := by
  rw [Nat.mul_add, Nat.add_mul]

/-- [sort_heap] `/5` Complexity: `sort_heap` on a range of length at most
`fuel` performs at most `2 N log N` comparisons, `N` the range length. -/
theorem sortHeapCount_log2 (lt : α → α → Bool) :
    ∀ (fuel : Nat) (l : List α), l.length ≤ fuel →
      sortHeapCount lt fuel l ≤ 2 * l.length * Nat.log2 l.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro l h
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst this
    simp [sortHeapCount]
  | succ fuel ih =>
    intro l h
    simp only [sortHeapCount]
    split
    · simp
    · rename_i h1
      have hpos : 1 ≤ l.length := by omega
      have hpop : popHeapCount lt l ≤ 2 * Nat.log2 l.length := popHeapCount_log2 _ _
      have htake : ((popHeap lt l).take ((popHeap lt l).length - 1)).length = l.length - 1 := by
        rw [List.length_take, popHeap_length, Nat.min_eq_left (Nat.sub_le _ _)]
      have hrec := ih ((popHeap lt l).take ((popHeap lt l).length - 1))
        (by rw [htake]; omega)
      rw [htake] at hrec
      have hmono : Nat.log2 (l.length - 1) ≤ Nat.log2 l.length :=
        log2_mono (Nat.sub_le _ _) (by omega)
      have hrec' : sortHeapCount lt fuel ((popHeap lt l).take ((popHeap lt l).length - 1))
          ≤ 2 * (l.length - 1) * Nat.log2 l.length :=
        Nat.le_trans hrec (Nat.mul_le_mul_left _ hmono)
      have heq := two_succ_mul (l.length - 1) (Nat.log2 l.length)
      rw [Nat.sub_add_cancel hpos] at heq
      rw [heq]
      omega

/-- [sort_heap] `/5` Complexity: at most `2 N log N` comparisons,
`N = last - first`. -/
theorem sortHeapAlgorithm_count_log2 (lt : α → α → Bool) (l : List α) :
    sortHeapCount lt l.length l ≤ 2 * l.length * Nat.log2 l.length :=
  sortHeapCount_log2 _ _ _ (Nat.le_refl _)

/-- [pop_heap] `/5` Complexity: the count of the model satisfies the bound
recorded in `popHeapAlgorithm`. -/
theorem popHeapAlgorithm_count_log2 (lt : α → α → Bool) (l : List α) :
    popHeapCount lt l ≤ 2 * Nat.log2 l.length := popHeapCount_log2 _ _
end CppStd.Algorithms.Part05
