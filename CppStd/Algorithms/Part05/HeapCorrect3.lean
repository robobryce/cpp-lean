import CppStd.Algorithms.Part05.HeapCorrect2

/-!
# Correctness of `pop_heap` and `make_heap`

The sift-down theorem of `HeapCorrect2` yields the postconditions of
[pop_heap] `/3` and [make_heap] `/3`: the result is a heap over the
prescribed range (the whole range for `make_heap`, all but the last
position for `pop_heap`).
-/

namespace CppStd.Algorithms.Part05

/-- `2 ^ n` is at least `n`. -/
theorem two_pow_ge (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm, Nat.two_mul]
    by_cases hn : n = 0
    · subst hn
      simp
    · have h2 : n + n ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih ih
      omega

/-- [pop_heap] `/3` Effects: after `pop_heap`, the range `[first, last - 1)`
is a heap (with respect to `lt`). -/
theorem popHeap_heap (lt : α → α → Bool) (h : IsStrictWeakOrder lt) {l : List α}
    (hheap : Heap lt l) : HeapWithin lt (l.length - 1) (popHeap lt l) := by
  unfold popHeap
  by_cases h1 : l.length ≤ 1
  · rw [dite_eq_left h1]
    intro j hjpos hjn
    omega
  rw [dite_eq_right h1]
  have hlen : l.length - 1 ≤ (swapIdx l 0 (l.length - 1) (by omega) (by omega)).length := by
    rw [swapIdx_length]; omega
  have hfuel : l.length - 1 ≤ 2 ^ (l.length - 1) * (0 + 1) := by
    rw [Nat.zero_add, Nat.mul_one]
    exact two_pow_ge _
  have hB : HeapBelow lt (l.length - 1) (swapIdx l 0 (l.length - 1) (by omega) (by omega)) 0 := by
    intro j hjpos hjn hpar
    have hjp : heapParent j < j := heapParent_lt hjpos
    rw [swapIdx_get?_ne l 0 (l.length - 1) (by omega) (by omega) j (by omega) (by omega),
      swapIdx_get?_ne l 0 (l.length - 1) (by omega) (by omega) (heapParent j) (by omega) (by omega)]
    have hw : HeapWithin lt l.length l := (HeapWithin_iff_Heap rfl).2 hheap
    exact hw j hjpos (by omega)
  have hsub := siftDown_heapSubtree lt h (l.length - 1) (l.length - 1)
    (swapIdx l 0 (l.length - 1) (by omega) (by omega)) 0 (by omega) hlen hfuel hB
  exact (HeapSubtree_zero).1 hsub

/-- Invariant of `makeHeapAux`: if the nodes whose parent lies strictly below
`k` satisfy the heap condition before processing index `k`, then the whole
range is a heap afterwards. -/
theorem makeHeapAux_heap (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (n : Nat) :
    ∀ (k : Nat) (l : List α), n ≤ l.length → HeapBelow lt n l k →
      HeapWithin lt n (makeHeapAux lt n k l) := by
  intro k
  induction k with
  | zero =>
    intro l hlen hB
    by_cases hn : 0 < n
    · have hfuel : n ≤ 2 ^ n * (0 + 1) := by
        rw [Nat.zero_add, Nat.mul_one]
        exact two_pow_ge _
      have hsub := siftDown_heapSubtree lt h n n l 0 hn hlen hfuel hB
      exact HeapSubtree_zero.1 hsub
    · have hn0 : n = 0 := by omega
      subst hn0
      intro j hjpos hjn
      omega
  | succ k ih =>
    intro l hlen hB
    rw [makeHeapAux]
    by_cases hkn : k + 1 < n
    · have hlen' : n ≤ (siftDown lt n l n (k + 1)).length := by
        rw [siftDown_length]
        exact hlen
      have hfuel : n ≤ 2 ^ n * (k + 1 + 1) :=
        Nat.le_trans (two_pow_ge n) (Nat.le_mul_of_pos_right (n := 2 ^ n) (by omega))
      have hsub := siftDown_heapSubtree lt h n n l (k + 1) hkn hlen hfuel hB
      refine ih _ hlen' ?_
      intro j hjpos hjn hpar
      exact hsub j hjpos hjn (by omega)
    · have hout : siftDown lt n l n (k + 1) = l := by
        cases n with
        | zero => rfl
        | succ n => exact siftDown_eq_out hkn n
      rw [hout]
      refine ih _ hlen ?_
      intro j hjpos hjn hpar
      have hjp : heapParent j < j := heapParent_lt hjpos
      rcases Nat.eq_or_lt_of_le hpar with hpe | hgt
      · rw [← hpe] at hjp
        omega
      · exact hB j hjpos hjn hgt

/-- [make_heap] `/3` Effects: after `make_heap`, the whole range is a heap
(with respect to `lt`). -/
theorem makeHeap_heap (lt : α → α → Bool) (h : IsStrictWeakOrder lt) (l : List α) :
    HeapWithin lt l.length (makeHeap lt l) := by
  unfold makeHeap
  refine makeHeapAux_heap lt h l.length (l.length / 2) l (Nat.le_refl _) ?_
  intro j hjpos hjn hpar
  have h1 : heapParent j ≤ (l.length - 2) / 2 := by
    unfold heapParent at hpar
    exact Nat.div_le_div_right (by omega)
  omega

end CppStd.Algorithms.Part05
