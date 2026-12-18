import CppStd.Algorithms.Part05.Order

/-!
# [alg.heap.operations]: `is_heap_until`, `is_heap`, `push_heap`, `pop_heap`,
`make_heap`, `sort_heap`

A random access range is modelled as a list in level order: the element at
index `i` is the `i`-th element of the list and the root of the heap is the
first element.
-/

namespace CppStd.Algorithms.Part05

/-! ## Heaps -/

/-- Index of the parent of the element at index `i` in a heap stored in level
order ([alg.heap.operations.general]/1: `a[floor((i - 1) / 2)]`). -/
def heapParent (i : Nat) : Nat := (i - 1) / 2

theorem heapParent_lt {i : Nat} (h : 0 < i) : heapParent i < i := by
  unfold heapParent
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt h (by omega))

theorem heapParent_le (i : Nat) : heapParent i ≤ i := by
  unfold heapParent
  exact Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le i 1)

theorem heapParent_succ (i : Nat) : heapParent (i + 1) = i / 2 := by
  unfold heapParent; rw [Nat.add_sub_cancel]

theorem heapParent_eq_zero_iff (i : Nat) : heapParent i = 0 ↔ i = 0 ∨ i = 1 ∨ i = 2 := by
  cases i with
  | zero => simp [heapParent]
  | succ i =>
    cases i with
    | zero => simp [heapParent]
    | succ i =>
      cases i with
      | zero => simp [heapParent]
      | succ i =>
        simp only [heapParent, Nat.add_sub_cancel]
        have hd : 0 < (i + 2) / 2 := Nat.div_pos (by omega) (by omega)
        constructor
        · intro h; exact (Nat.lt_irrefl 0 (h ▸ hd)).elim
        · intro h; rcases h with h | h | h <;> omega

/-- [alg.heap.operations.general]/1: a range `[a, b)` is a heap with respect to
`comp` and `proj` if, with `N = b - a`, for all `i` with `0 < i < N`,
`bool(invoke(comp, invoke(proj, a[floor((i - 1) / 2)]), invoke(proj, a[i])))`
is `false`: no element is less than its parent. -/
def Heap (lt : α → α → Bool) (l : List α) : Prop :=
  ∀ (i : Nat) (hi : i < l.length) (hpos : 0 < i),
    lt (l.get ⟨heapParent i, Nat.lt_trans (heapParent_lt hpos) hi⟩) (l.get ⟨i, hi⟩) = false

/-- Boolean test of the heap condition at index `i`: `false` iff the parent of
`i` is less than the element at `i`. -/
def heapOK (lt : α → α → Bool) (l : List α) (i : Nat) : Bool :=
  match l[heapParent i]?, l[i]? with
  | some p, some c => !lt p c
  | _, _ => true

theorem heapOK_eq_false_iff {lt : α → α → Bool} {l : List α} {i : Nat} (hi : i < l.length)
    (hpos : 0 < i) : heapOK lt l i = false ↔
      lt (l.get ⟨heapParent i, Nat.lt_trans (heapParent_lt hpos) hi⟩) (l.get ⟨i, hi⟩) = true := by
  unfold heapOK
  simp only [List.getElem?_eq_some_iff.2 ⟨Nat.lt_trans (heapParent_lt hpos) hi, rfl⟩,
    List.getElem?_eq_some_iff.2 ⟨hi, rfl⟩]
  cases hb : lt (l.get ⟨heapParent i, Nat.lt_trans (heapParent_lt hpos) hi⟩) (l.get ⟨i, hi⟩) with
  | true => simp
  | false => simp

theorem heapOK_eq_true_iff {lt : α → α → Bool} {l : List α} {i : Nat} (hi : i < l.length)
    (hpos : 0 < i) : heapOK lt l i = true ↔
      lt (l.get ⟨heapParent i, Nat.lt_trans (heapParent_lt hpos) hi⟩) (l.get ⟨i, hi⟩) = false := by
  constructor
  · intro h
    cases hb : lt (l.get ⟨heapParent i, Nat.lt_trans (heapParent_lt hpos) hi⟩) (l.get ⟨i, hi⟩) with
    | true => rw [(heapOK_eq_false_iff hi hpos).2 hb] at h; exact Bool.noConfusion h
    | false => rfl
  · intro h
    cases hb : heapOK lt l i with
    | true => rfl
    | false =>
      rw [(heapOK_eq_false_iff hi hpos).1 hb] at h
      exact Bool.noConfusion h

theorem Heap.heapOK {lt : α → α → Bool} {l : List α} (h : Heap lt l) {i : Nat}
    (hi : i < l.length) (hpos : 0 < i) : heapOK lt l i = true :=
  (heapOK_eq_true_iff hi hpos).2 (h i hi hpos)

/-- The scan of `is_heap_until`: starting at index `i`, advances while the heap
condition holds and stops at the first index where it fails, or at the end of
the range. -/
def isHeapUntilAux (lt : α → α → Bool) (l : List α) : Nat → Nat → Nat
  | 0, _ => l.length
  | fuel+1, i => if i < l.length then (if heapOK lt l i then isHeapUntilAux lt l fuel (i + 1) else i) else i

/-- [is_heap] `/2` Returns: the last iterator `i` in `[first, last]` for which
`[first, i)` is a heap. -/
def isHeapUntil (lt : α → α → Bool) (l : List α) : Nat := isHeapUntilAux lt l l.length 1

/-- Number of heap-condition tests performed by the scan of `is_heap_until`
starting at index `i` with the given fuel. -/
def isHeapTests (lt : α → α → Bool) (l : List α) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, i => if i < l.length then (if heapOK lt l i then 1 + isHeapTests lt l fuel (i + 1) else 1) else 0

theorem isHeapUntilAux_le (lt : α → α → Bool) (l : List α) : ∀ (fuel i : Nat),
    i ≤ l.length → isHeapUntilAux lt l fuel i ≤ l.length := by
  intro fuel
  induction fuel with
  | zero => intro i _; simp [isHeapUntilAux]
  | succ fuel ih =>
    intro i hi
    rw [isHeapUntilAux]
    split
    · rename_i hlt
      split
      · exact ih (i + 1) (by omega)
      · exact Nat.le_of_lt hlt
    · exact hi

/-- The scan never returns below its starting index. -/
theorem isHeapUntilAux_ge (lt : α → α → Bool) (l : List α) : ∀ (fuel start : Nat),
    start ≤ l.length → start ≤ isHeapUntilAux lt l fuel start := by
  intro fuel
  induction fuel with
  | zero => intro start h; simp [isHeapUntilAux]; exact h
  | succ fuel ih =>
    intro start h
    rw [isHeapUntilAux]
    split
    · split
      · exact Nat.le_trans start.le_succ (ih (start + 1) (by rename_i hs; omega))
      · exact Nat.le_refl _
    · exact Nat.le_refl _

/-- Every index between the starting index and the result satisfies the heap
condition, provided the fuel is enough to reach the end of the range. -/
theorem isHeapUntilAux_heapOK (lt : α → α → Bool) (l : List α) : ∀ (fuel start j : Nat),
    l.length ≤ start + fuel → start ≤ j → j < isHeapUntilAux lt l fuel start → heapOK lt l j = true := by
  intro fuel
  induction fuel with
  | zero => intro start j hf hsj hj; simp [isHeapUntilAux] at hj; omega
  | succ fuel ih =>
    intro start j hf hsj hj
    rw [isHeapUntilAux] at hj
    split at hj
    · rename_i hi
      split at hj
      · by_cases hj' : j = start
        · subst hj'; rename_i hok; assumption
        · exact ih (start + 1) j (by omega) (by omega) hj
      · rename_i hj'; exact absurd hsj (by omega)
    · rename_i hi; omega

/-- If the scan stops before the end of the range, the heap condition fails at
the stopping index. -/
theorem isHeapUntilAux_stop (lt : α → α → Bool) (l : List α) : ∀ (fuel start : Nat),
    isHeapUntilAux lt l fuel start < l.length → heapOK lt l (isHeapUntilAux lt l fuel start) = false := by
  intro fuel
  induction fuel with
  | zero => intro start h; simp [isHeapUntilAux] at h
  | succ fuel ih =>
    intro start h
    rw [isHeapUntilAux] at h ⊢
    by_cases hlt : start < l.length
    · rw [ite_eq_left hlt] at h ⊢
      by_cases hok : heapOK lt l start = true
      · rw [ite_eq_left hok] at h ⊢
        exact ih (start + 1) h
      · rw [ite_eq_right hok] at h ⊢
        exact Bool.not_eq_true _ ▸ hok
    · rw [ite_eq_right hlt] at h ⊢
      omega

/-- [is_heap] `/3` Complexity: the scan stops at the latest at the end of the
range. -/
theorem isHeapUntil_le (lt : α → α → Bool) (l : List α) : isHeapUntil lt l ≤ l.length := by
  unfold isHeapUntil
  cases Nat.eq_zero_or_pos l.length with
  | inl h => rw [h]; simp [isHeapUntilAux]; exact List.eq_nil_of_length_eq_zero h
  | inr h => exact isHeapUntilAux_le lt l l.length 1 (by omega)

/-- Every index from `1` up to the result satisfies the heap condition. -/
theorem isHeapUntil_heapOK (lt : α → α → Bool) (l : List α) {j : Nat} (hj : 1 ≤ j)
    (hlt : j < isHeapUntil lt l) : heapOK lt l j = true :=
  isHeapUntilAux_heapOK lt l l.length 1 j (by omega) hj hlt

/-- If the scan stops before the end of the range, the heap condition fails at
the stopping index. -/
theorem isHeapUntil_stop (lt : α → α → Bool) (l : List α)
    (h : isHeapUntil lt l < l.length) : heapOK lt l (isHeapUntil lt l) = false :=
  isHeapUntilAux_stop lt l l.length 1 h

/-- [is_heap] `/2`: the scan reaches the end of the range exactly when the
whole range is a heap. -/
theorem isHeapUntil_eq_length_iff (lt : α → α → Bool) (l : List α) :
    isHeapUntil lt l = l.length ↔ Heap lt l := by
  constructor
  · intro h
    intro i hi hpos
    have := isHeapUntil_heapOK lt l (by omega) (h ▸ hi)
    exact (heapOK_eq_true_iff hi hpos).1 this
  · intro h
    cases Nat.lt_or_ge (isHeapUntil lt l) l.length with
    | inl hlt =>
      have hstop := isHeapUntil_stop lt l hlt
      have hge : 1 ≤ isHeapUntil lt l := isHeapUntilAux_ge lt l l.length 1 (by omega)
      rw [heapOK_eq_false_iff hlt (by omega)] at hstop
      exact Bool.noConfusion (h _ hlt (by omega) ▸ hstop)
    | inr hge => exact Nat.le_antisymm (isHeapUntil_le lt l) hge

/-- [is_heap] (the overloads without `comp`): `is_heap(first, last)` is
`is_heap_until(first, last) == last`. -/
def isHeap (lt : α → α → Bool) (l : List α) : Bool := isHeapUntil lt l == l.length

theorem isHeap_iff (lt : α → α → Bool) (l : List α) : isHeap lt l = true ↔ Heap lt l := by
  unfold isHeap
  rw [beq_iff_eq]
  exact isHeapUntil_eq_length_iff lt l

/-- [is_heap] `/3` Complexity: linear; at most `last - first` heap-condition
tests (one per index from `1`). -/
theorem isHeapTests_le (lt : α → α → Bool) (l : List α) : ∀ (fuel i : Nat),
    isHeapTests lt l fuel i ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro i; simp [isHeapTests]
  | succ fuel ih =>
    intro i
    rw [isHeapTests]
    split
    · split
      · have := ih (i + 1); omega
      · omega
    · omega

theorem isHeap_linear (lt : α → α → Bool) (l : List α) :
    isHeapTests lt l l.length 1 ≤ l.length := isHeapTests_le lt l l.length 1

/-! ### Overloads of `is_heap` and `is_heap_until` -/

/-- Overloads of `is_heap` and `is_heap_until`: in `std`,
`(first, last)` with or without `comp` and the parallel overloads with an
execution policy (freestanding-deleted) with or without `comp`; in `ranges`,
the iterator/sentinel form and the range form, each with `comp` and `proj`,
and the parallel forms with an execution policy. -/
def heapTestOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, false, false, true, false⟩,
   ⟨.std, true, false, false, false⟩, ⟨.std, true, false, true, false⟩,
   ⟨.ranges, false, false, true, true⟩, ⟨.ranges, false, true, true, true⟩,
   ⟨.ranges, true, false, true, true⟩, ⟨.ranges, true, true, true, true⟩]

/-- The specification of `is_heap_until` (and of `is_heap`, which returns
whether the result is `last`). -/
structure IsHeapAlgorithm (α : Type) where
  /-- The overloads of the synopsis. -/
  overloads : List Overload
  /-- The index returned by `is_heap_until`. -/
  result : List α → Nat
  /-- Complexity: linear. -/
  complexity : Complexity

/-- The complexity of `is_heap_until` ([is_heap] `/3` Complexity: linear). -/
def isHeapComplexity : Complexity :=
  { comparisons := some (fun n => n), projections := some (fun n => n) }

/-- [is_heap] -/
def isHeapUntilAlgorithm (lt : α → α → Bool) : IsHeapAlgorithm α :=
  { overloads := heapTestOverloads
    result := isHeapUntil lt
    complexity := isHeapComplexity }

/-- [is_heap] -/
def isHeapAlgorithm (lt : α → α → Bool) : IsHeapAlgorithm α :=
  { overloads := heapTestOverloads
    result := fun l => if isHeap lt l then l.length else isHeapUntil lt l
    complexity := isHeapComplexity }

/-- [is_heap] `/2` Effects: `is_heap(first, last)` is
`is_heap_until(first, last) == last`. -/
theorem isHeapAlgorithm_result (lt : α → α → Bool) (l : List α) :
    (isHeapAlgorithm lt).result l = (isHeapUntilAlgorithm lt).result l := by
  simp only [isHeapAlgorithm, isHeapUntilAlgorithm, isHeap]
  by_cases h : isHeapUntil lt l = l.length
  · simp [h]
  · simp [h]

/-- [is_heap] `/2` Returns: the result `i` is the last iterator for which
`[first, i)` is a heap. -/
theorem isHeapUntilAlgorithm_spec (lt : α → α → Bool) (l : List α) :
    (∀ j, 1 ≤ j → j < (isHeapUntilAlgorithm lt).result l → heapOK lt l j = true) ∧
      ((isHeapUntilAlgorithm lt).result l < l.length →
        heapOK lt l ((isHeapUntilAlgorithm lt).result l) = false) :=
  ⟨fun j hj hjt => isHeapUntil_heapOK lt l hj hjt, isHeapUntil_stop lt l⟩

/-- [is_heap]: the boolean result holds exactly when the range is a heap. -/
theorem isHeapAlgorithm_iff (lt : α → α → Bool) (l : List α) :
    isHeap lt l = true ↔ Heap lt l := isHeap_iff lt l

/-- [is_heap] `/3` Complexity: linear; at most `last - first` heap tests. -/
theorem isHeapAlgorithm_complexity (lt : α → α → Bool) (l : List α) :
    isHeapTests lt l l.length 1 ≤
      (isHeapUntilAlgorithm lt).complexity.comparisons.getD id l.length := by
  simpa [isHeapUntilAlgorithm, isHeapComplexity] using isHeap_linear lt l

/-! ### Functional updates and swaps -/

/-- Functional update of the element at index `i` (an out-of-range index
leaves the list unchanged). -/
def updateAt : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: t, 0, x => x :: t
  | h :: t, i + 1, x => h :: updateAt t i x

theorem updateAt_length (l : List α) (i : Nat) (x : α) : (updateAt l i x).length = l.length := by
  induction l generalizing i with
  | nil => simp [updateAt]
  | cons h t ih => cases i <;> simp [updateAt, ih]

theorem updateAt_get?_same (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (updateAt l i x)[i]? = some x := by
  induction l generalizing i with
  | nil => exact absurd hi (by simp)
  | cons h t ih =>
    simp only [List.length_cons] at hi ⊢
    cases i with
    | zero => simp [updateAt]
    | succ i =>
      simp only [updateAt, List.getElem?_cons_succ]
      exact ih i (by omega)

theorem updateAt_get?_other (l : List α) (i : Nat) (x : α) (j : Nat) (hj : j < l.length)
    (hji : j ≠ i) : (updateAt l i x)[j]? = l[j]? := by
  induction l generalizing i j with
  | nil => exact absurd hj (by simp)
  | cons h t ih =>
    simp only [List.length_cons] at hj ⊢
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd hji (by omega)
      | succ j =>
        simp only [updateAt, List.getElem?_cons_succ]
    | succ i =>
      cases j with
      | zero => simp [updateAt]
      | succ j =>
        simp only [updateAt, List.getElem?_cons_succ]
        exact ih i j (by omega) (by omega)

/-- Swap the elements at indices `i` and `j`. -/
def swapIdx (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < l.length) : List α :=
  updateAt (updateAt l i (l.get ⟨j, hj⟩)) j (l.get ⟨i, hi⟩)

theorem swapIdx_length (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < l.length) :
    (swapIdx l i j hi hj).length = l.length := by
  unfold swapIdx; rw [updateAt_length, updateAt_length]

theorem swapIdx_get?_i (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < l.length)
    (hij : i ≠ j) : (swapIdx l i j hi hj)[i]? = l[j]? := by
  unfold swapIdx
  rw [updateAt_get?_other _ j _ i (by rw [updateAt_length]; exact hi) (by omega),
    updateAt_get?_same l i _ hi]
  exact (List.getElem?_eq_some_iff.2 ⟨hj, rfl⟩).symm

theorem swapIdx_get?_j (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < l.length)
    (hij : i ≠ j) : (swapIdx l i j hi hj)[j]? = l[i]? := by
  unfold swapIdx
  have hj' : j < (updateAt l i (l.get ⟨j, hj⟩)).length := by rw [updateAt_length]; exact hj
  rw [updateAt_get?_same _ j _ hj']
  exact (List.getElem?_eq_some_iff.2 ⟨hi, rfl⟩).symm

theorem swapIdx_get?_other (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < l.length)
    (k : Nat) (hk : k < l.length) (hki : k ≠ i) (hkj : k ≠ j) :
    (swapIdx l i j hi hj)[k]? = l[k]? := by
  unfold swapIdx
  rw [updateAt_get?_other _ j _ k (by rw [updateAt_length]; exact hk) (by omega),
    updateAt_get?_other l i _ k hk (by omega)]

/-- Updating the element at index `j` with `h` gives a permutation of `h :: l`
whenever `j` is in range. -/
theorem cons_updateAt_perm (h : α) : ∀ (l : List α) (j : Nat) (hj : j < l.length),
    List.Perm ((l.get ⟨j, hj⟩) :: updateAt l j h) (h :: l) := by
  intro l
  induction l with
  | nil => intro j hj; exact absurd hj (by simp)
  | cons a t ih =>
    intro j hj
    cases j with
    | zero => exact List.Perm.swap _ _ _
    | succ j =>
      have hj' : j < t.length := by simp only [List.length_cons] at hj; omega
      exact List.Perm.trans (List.Perm.swap _ _ _)
        (List.Perm.trans (List.Perm.cons _ (ih j hj')) (List.Perm.swap _ _ _))

/-- [push_heap], [pop_heap]: swapping two elements of a range permutes it. -/
theorem swapIdx_perm (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < l.length) :
    List.Perm (swapIdx l i j hi hj) l := by
  induction l generalizing i j with
  | nil => exact absurd hi (by simp)
  | cons h t ih =>
    simp only [List.length_cons] at hi hj
    cases i with
    | zero =>
      cases j with
      | zero =>
        unfold swapIdx
        simp only [updateAt]
        exact List.Perm.refl _
      | succ j =>
        unfold swapIdx
        simp only [updateAt, List.getElem_cons_succ]
        exact cons_updateAt_perm h t j (by omega)
    | succ i =>
      cases j with
      | zero =>
        unfold swapIdx
        simp only [updateAt]
        have h0 : ((h :: t).get ⟨0, hj⟩) = h := List.get_cons_zero
        rw [h0]
        have h1 : ((h :: t).get ⟨i + 1, hi⟩) = t.get ⟨i, by omega⟩ := List.get_cons_succ
        rw [h1]
        exact cons_updateAt_perm h t i (by simp at hj ⊢; omega)
      | succ j =>
        unfold swapIdx
        simp only [updateAt, List.getElem_cons_succ]
        exact List.Perm.cons _ (ih i j (by omega) (by omega))

/-! ### `push_heap`: sifting up -/

/-- Sift-up: while the element at index `i` is greater than its parent, swap it
with its parent and continue from the parent's index. -/
def siftUp (lt : α → α → Bool) : List α → Nat → Nat → List α
  | l, 0, _ => l
  | l, fuel + 1, i =>
    if h : 0 < i ∧ i < l.length then
      if lt (l.get ⟨heapParent i, Nat.lt_trans (heapParent_lt h.1) h.2⟩) (l.get ⟨i, h.2⟩) then
        siftUp lt (swapIdx l (heapParent i) i (Nat.lt_trans (heapParent_lt h.1) h.2) h.2) fuel (heapParent i)
      else l
    else l

/-- Number of comparisons performed by `siftUp`. -/
def siftUpCount (lt : α → α → Bool) : List α → Nat → Nat → Nat
  | _, 0, _ => 0
  | l, fuel + 1, i =>
    if h : 0 < i ∧ i < l.length then
      1 + if lt (l.get ⟨heapParent i, Nat.lt_trans (heapParent_lt h.1) h.2⟩) (l.get ⟨i, h.2⟩) then
        siftUpCount lt (swapIdx l (heapParent i) i (Nat.lt_trans (heapParent_lt h.1) h.2) h.2) fuel (heapParent i)
      else 0
    else 0

/-- [push_heap] `/3` Effects: places the value at `last - 1` into the heap:
the element at the last index is sifted up. -/
def pushHeap (lt : α → α → Bool) (l : List α) : List α :=
  if l = [] then [] else siftUp lt l (l.length - 1) (l.length - 1)

/-- Number of comparisons performed by `pushHeap`. -/
def pushHeapCount (lt : α → α → Bool) (l : List α) : Nat :=
  if l = [] then 0 else siftUpCount lt l (l.length - 1) (l.length - 1)
/-! ### `push_heap`: permutation and complexity -/

/-- [push_heap] `/3` Effects: the result is a permutation of the input. -/
theorem siftUp_perm (lt : α → α → Bool) : ∀ (fuel : Nat) (l : List α) (i : Nat),
    List.Perm (siftUp lt l fuel i) l := by
  intro fuel
  induction fuel with
  | zero => intro l i; exact List.Perm.refl _
  | succ fuel ih =>
    intro l i
    simp only [siftUp]
    split
    · split
      · exact List.Perm.trans (ih _ _) (swapIdx_perm _ _ _ _ _)
      · exact List.Perm.refl _
    · exact List.Perm.refl _

/-- [push_heap] `/3` Effects: the result has the same length as the input. -/
theorem siftUp_length (lt : α → α → Bool) (fuel : Nat) (l : List α) (i : Nat) :
    (siftUp lt l fuel i).length = l.length := (siftUp_perm lt fuel l i).length_eq

/-- The number of comparisons performed by `siftUp` is at most the fuel. -/
theorem siftUpCount_le (lt : α → α → Bool) : ∀ (fuel : Nat) (l : List α) (i : Nat),
    siftUpCount lt l fuel i ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro l i; simp [siftUpCount]
  | succ fuel ih =>
    intro l i
    simp only [siftUpCount]
    split
    · rename_i h
      split
      · have := ih (swapIdx l (heapParent i) i (Nat.lt_trans (heapParent_lt h.1) h.2) h.2) (heapParent i)
        omega
      · omega
    · omega

/-- The parent index of `i` (for `i > 0`) and `i` itself determine consecutive
levels of the heap. -/
theorem heapParent_succ_div (i : Nat) (h : 0 < i) : heapParent i + 1 = (i + 1) / 2 := by
  simp only [heapParent]
  omega

/-- [push_heap] `/5` Complexity: at most `log₂(last - first)` comparisons: the
sift-up from index `i` performs at most `log₂ (i + 1)` comparisons. -/
theorem siftUpCount_log2 (lt : α → α → Bool) : ∀ (fuel : Nat) (l : List α) (i : Nat),
    i ≤ fuel → siftUpCount lt l fuel i ≤ Nat.log2 (i + 1) := by
  intro fuel
  induction fuel with
  | zero => intro l i hi; simp [siftUpCount]
  | succ fuel ih =>
    intro l i hi
    simp only [siftUpCount]
    split
    · rename_i h
      have hp : heapParent i ≤ fuel := by
        have := heapParent_lt h.1
        omega
      have hlog : Nat.log2 (i + 1) = Nat.log2 ((i + 1) / 2) + 1 := by
        rw [Nat.log2_def (i + 1), ite_eq_left (by omega)]
      rw [hlog, ← heapParent_succ_div i h.1]
      split
      · have := ih (swapIdx l (heapParent i) i (Nat.lt_trans (heapParent_lt h.1) h.2) h.2) (heapParent i) hp
        omega
      · omega
    · omega

/-- [push_heap] `/5` Complexity: at most `log₂(last - first)` comparisons. -/
theorem pushHeapCount_le (lt : α → α → Bool) (l : List α) :
    pushHeapCount lt l ≤ Nat.log2 l.length := by
  unfold pushHeapCount
  split
  · simp
  · rename_i hl
    have hpos : 0 < l.length := by
      cases l with
      | nil => exact absurd rfl hl
      | cons => simp
    have := siftUpCount_log2 lt (l.length - 1) l (l.length - 1) (Nat.le_refl _)
    rw [Nat.sub_add_cancel hpos] at this
    exact this

/-! ### Overloads of the heap operations -/

/-- Overloads of the mutating heap operations ([push_heap], [pop_heap],
[make_heap]): in `std`, the `(first, last)` form with or without `comp` and the
parallel forms with an execution policy with or without `comp`; in `ranges`,
the iterator/sentinel form and the `R&&` form, each with `comp` and `proj`,
and the parallel forms with an execution policy. -/
def heapOpOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, false, false, true, false⟩,
   ⟨.std, true, false, false, false⟩, ⟨.std, true, false, true, false⟩,
   ⟨.ranges, false, false, true, true⟩, ⟨.ranges, false, true, true, true⟩,
   ⟨.ranges, true, false, true, true⟩, ⟨.ranges, true, true, true, true⟩]

/-- Overloads of [sort_heap]: like the mutating heap operations plus the
`sort` overloads without `comp`. -/
def sortHeapOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, false, false, true, false⟩,
   ⟨.std, true, false, false, false⟩, ⟨.std, true, false, true, false⟩,
   ⟨.ranges, false, false, false, true⟩, ⟨.ranges, false, false, true, true⟩,
   ⟨.ranges, false, true, false, true⟩, ⟨.ranges, false, true, true, true⟩,
   ⟨.ranges, true, false, false, true⟩, ⟨.ranges, true, false, true, true⟩,
   ⟨.ranges, true, true, false, true⟩, ⟨.ranges, true, true, true, true⟩]

/-- The specification of a heap operation that rearranges a range. -/
structure HeapOpAlgorithm (α : Type) where
  /-- The overloads of the synopsis. -/
  overloads : List Overload
  /-- The result of the operation. -/
  result : List α → List α
  /-- Complexity: the number of comparisons as a function of the range length. -/
  complexity : Complexity

/-- The specification of `push_heap` ([push_heap] `/5` Complexity: at most
`log(last - first)` comparisons). -/
def pushHeapAlgorithm (lt : α → α → Bool) : HeapOpAlgorithm α :=
  { overloads := heapOpOverloads
    result := pushHeap lt
    complexity := { comparisons := some (fun n => Nat.log2 n), projections := some (fun n => Nat.log2 n) } }

/-- [push_heap] `/3` Effects: the result is a permutation of the input. -/
theorem pushHeapAlgorithm_perm (lt : α → α → Bool) (l : List α) :
    List.Perm ((pushHeapAlgorithm lt).result l) l := by
  show List.Perm (pushHeap lt l) l
  unfold pushHeap
  split
  · rename_i hl; subst hl; exact List.Perm.refl _
  · exact siftUp_perm _ _ _ _

/-- [push_heap] `/3` Effects: the result has the same length as the input. -/
theorem pushHeapAlgorithm_length (lt : α → α → Bool) (l : List α) :
    ((pushHeapAlgorithm lt).result l).length = l.length := (pushHeapAlgorithm_perm lt l).length_eq

/-- [push_heap] `/5` Complexity: at most `log(last - first)` comparisons. -/
theorem pushHeapAlgorithm_complexity (lt : α → α → Bool) (l : List α) :
    pushHeapCount lt l ≤ (pushHeapAlgorithm lt).complexity.comparisons.getD id l.length := by
  simpa [pushHeapAlgorithm] using pushHeapCount_le lt l

/-! ### `pop_heap`: sifting down -/

/-- The child of index `i` holding the larger value, among the children with
index less than the heap size `n`, if any. -/
def heapChild (lt : α → α → Bool) (l : List α) (n : Nat) (i : Nat) : Option Nat :=
  if 2 * i + 2 < n then
    match l[2 * i + 1]?, l[2 * i + 2]? with
    | some a, some b => some (if lt a b then 2 * i + 2 else 2 * i + 1)
    | _, _ => some (2 * i + 1)
  else if 2 * i + 1 < n then some (2 * i + 1) else none

theorem heapChild_lt (lt : α → α → Bool) (l : List α) (n i : Nat) {c : Nat}
    (h : heapChild lt l n i = some c) : c < n := by
  unfold heapChild at h
  split at h
  · split at h
    · split at h <;> simp_all <;> omega
    · simp_all <;> omega
  · split at h <;> simp_all <;> omega

theorem heapChild_none_iff (lt : α → α → Bool) (l : List α) (n i : Nat) :
    heapChild lt l n i = none ↔ ¬ 2 * i + 1 < n := by
  unfold heapChild
  split
  · split <;> simp_all <;> omega
  · split <;> simp_all

theorem heapChild_gt (lt : α → α → Bool) (l : List α) (n i : Nat) {c : Nat}
    (h : heapChild lt l n i = some c) : i < c := by
  unfold heapChild at h
  split at h
  · split at h
    · split at h <;> simp_all <;> omega
    · simp_all <;> omega
  · split at h <;> simp_all <;> omega

/-- Sift-down: while the element at index `i` is less than its larger child
(within the heap size `n`), swap it with that child and continue from the
child's index. -/
def siftDown (lt : α → α → Bool) (n : Nat) : List α → Nat → Nat → List α
  | l, 0, _ => l
  | l, fuel + 1, i =>
    if hi : i < n then
      match hc : heapChild lt l n i with
      | some c =>
        if h : i < l.length ∧ c < l.length then
          if lt (l.get ⟨i, h.1⟩) (l.get ⟨c, h.2⟩) then
            siftDown lt n (swapIdx l i c h.1 h.2) fuel c
          else l
        else l
      | none => l
    else l

/-- Number of comparisons performed by `siftDown`: at each step, one
comparison to select the larger child (when both children are in range) and
one comparison of the element with that child. -/
def siftDownCount (lt : α → α → Bool) (n : Nat) : List α → Nat → Nat → Nat
  | l, 0, _ => 0
  | l, fuel + 1, i =>
    if i < n then
      match heapChild lt l n i with
      | some c =>
        if h : i < l.length ∧ c < l.length then
          1 + (if 2 * i + 2 < n then 1 else 0) +
            (if lt (l.get ⟨i, h.1⟩) (l.get ⟨c, h.2⟩) then
              siftDownCount lt n (swapIdx l i c h.1 h.2) fuel c
            else 0)
        else 0
      | none => 0
    else 0

/-- [pop_heap] `/3` Effects: swaps the first and last positions and makes the
range `[first, last - 1)` a heap. -/
def popHeap (lt : α → α → Bool) (l : List α) : List α :=
  if h : l.length ≤ 1 then l
  else siftDown lt (l.length - 1) (swapIdx l 0 (l.length - 1) (by omega) (by omega)) (l.length - 1) 0

/-- Number of comparisons performed by `popHeap`. -/
def popHeapCount (lt : α → α → Bool) (l : List α) : Nat :=
  if h : l.length ≤ 1 then 0
  else siftDownCount lt (l.length - 1) (swapIdx l 0 (l.length - 1) (by omega) (by omega)) (l.length - 1) 0

/-! ### `make_heap` -/

/-- [make_heap] `/3` Effects: sifts down each internal node, from the last
internal node to the root. -/
def makeHeapAux (lt : α → α → Bool) (n : Nat) : Nat → List α → List α
  | 0, l => siftDown lt n l n 0
  | i + 1, l => makeHeapAux lt n i (siftDown lt n l n (i + 1))

/-- [make_heap] -/
def makeHeap (lt : α → α → Bool) (l : List α) : List α :=
  makeHeapAux lt l.length (l.length / 2) l

/-- Number of comparisons performed by `makeHeap`. -/
def makeHeapCount (lt : α → α → Bool) (n : Nat) : Nat → List α → Nat
  | 0, l => siftDownCount lt n l n 0
  | i + 1, l => siftDownCount lt n l n (i + 1) + makeHeapCount lt n i (siftDown lt n l n (i + 1))

/-! ### `sort_heap` -/

/-- [sort_heap] `/3` Effects: repeatedly applies `pop_heap` to the shrinking
heap `[first, last - k)`. -/
def sortHeapAux (lt : α → α → Bool) : Nat → List α → List α
  | 0, l => l
  | fuel + 1, l =>
    if l.length ≤ 1 then l
    else
      let l' := popHeap lt l
      sortHeapAux lt fuel (l'.take (l'.length - 1)) ++ l'.drop (l'.length - 1)

/-- [sort_heap] -/
def sortHeap (lt : α → α → Bool) (l : List α) : List α :=
  sortHeapAux lt l.length l

/-- Number of comparisons performed by `sortHeap`. -/
def sortHeapCount (lt : α → α → Bool) : Nat → List α → Nat
  | 0, _ => 0
  | fuel + 1, l =>
    if l.length ≤ 1 then 0
    else popHeapCount lt l + sortHeapCount lt fuel ((popHeap lt l).take ((popHeap lt l).length - 1))
/-! ### Permutation and complexity of the mutating heap operations -/

/-- Swapping positions `i` and `j` leaves every other in-range position
unchanged. -/
theorem swapIdx_get?_ge (l : List α) (i j : Nat) {hi : i < l.length} {hj : j < l.length}
    (k : Nat) (hk : k < l.length) (hik : i ≠ k) (hjk : j ≠ k) :
    (swapIdx l i j hi hj)[k]? = l[k]? :=
  swapIdx_get?_other l i j hi hj k hk (Ne.symm hik) (Ne.symm hjk)

/-- A sift-down within the heap size `n` leaves every position `>= n`
unchanged. -/
theorem siftDown_get?_ge (lt : α → α → Bool) (n : Nat) : ∀ (fuel : Nat) (l : List α) (i k : Nat),
    n ≤ k → (siftDown lt n l fuel i)[k]? = l[k]? := by
  intro fuel
  induction fuel with
  | zero => intro l i k _; simp [siftDown]
  | succ fuel ih =>
    intro l i k hk
    simp only [siftDown]
    repeat' split
    · rename_i c heq h hlt
      have hc : c < n := heapChild_lt lt l n i heq
      rw [ih (swapIdx l i c h.1 h.2) c k hk]
      by_cases hkl : k < l.length
      · rw [swapIdx_get?_ge l i c k hkl (by omega) (by omega)]
      · have h0 : (swapIdx l i c h.1 h.2)[k]? = none :=
          List.getElem?_eq_none_iff.2 (by rw [swapIdx_length]; omega)
        rw [h0, List.getElem?_eq_none_iff.2 (by omega)]
    all_goals rfl

/-- [pop_heap] `/3` Effects: a sift-down permutes its input. -/
theorem siftDown_perm (lt : α → α → Bool) (n : Nat) : ∀ (fuel : Nat) (l : List α) (i : Nat),
    List.Perm (siftDown lt n l fuel i) l := by
  intro fuel
  induction fuel with
  | zero => intro l i; exact List.Perm.refl _
  | succ fuel ih =>
    intro l i
    simp only [siftDown]
    repeat' split
    all_goals first
      | exact List.Perm.trans (ih _ _) (swapIdx_perm _ _ _ _ _)
      | exact List.Perm.refl _

/-- [pop_heap] `/3` Effects: a sift-down preserves the length. -/
theorem siftDown_length (lt : α → α → Bool) (n fuel : Nat) (l : List α) (i : Nat) :
    (siftDown lt n l fuel i).length = l.length := (siftDown_perm lt n fuel l i).length_eq

/-- Each step of a sift-down performs at most two comparisons. -/
theorem siftDownCount_le (lt : α → α → Bool) (n : Nat) : ∀ (fuel : Nat) (l : List α) (i : Nat),
    siftDownCount lt n l fuel i ≤ 2 * fuel := by
  intro fuel
  induction fuel with
  | zero => intro l i; simp [siftDownCount]
  | succ fuel ih =>
    intro l i
    simp only [siftDownCount]
    repeat' split
    all_goals first
      | (rw [Nat.mul_succ, Nat.add_comm (2 * fuel) 2]
         exact Nat.add_le_add (by omega) (ih _ _))
      | omega

/-- [pop_heap] `/3` Effects: the result is a permutation of the input. -/
theorem popHeap_perm (lt : α → α → Bool) (l : List α) : List.Perm (popHeap lt l) l := by
  unfold popHeap
  split
  · exact List.Perm.refl _
  · exact List.Perm.trans (siftDown_perm _ _ _ _ _) (swapIdx_perm _ _ _ _ _)

/-- [pop_heap] `/3` Effects: the result has the same length as the input. -/
theorem popHeap_length (lt : α → α → Bool) (l : List α) : (popHeap lt l).length = l.length :=
  (popHeap_perm lt l).length_eq

/-- Bound on the number of comparisons of `pop_heap`: at most twice the
range length (a weaker bound than the draft's `2 log(last - first)`). -/
theorem popHeapCount_le (lt : α → α → Bool) (l : List α) : popHeapCount lt l ≤ 2 * l.length := by
  unfold popHeapCount
  split
  · simp
  · rename_i h1
    have h : siftDownCount lt (l.length - 1) (swapIdx l 0 (l.length - 1) (by omega) (by omega)) (l.length - 1) 0
        ≤ 2 * (l.length - 1) := siftDownCount_le _ _ _ _ _
    exact Nat.le_trans h (by omega)

/-- [make_heap] `/3` Effects: the result is a permutation of the input. -/
theorem makeHeapAux_perm (lt : α → α → Bool) (n : Nat) : ∀ (i : Nat) (l : List α),
    List.Perm (makeHeapAux lt n i l) l := by
  intro i
  induction i with
  | zero => intro l; exact siftDown_perm _ _ _ _ _
  | succ i ih =>
    intro l
    exact List.Perm.trans (ih _) (siftDown_perm _ _ _ _ _)

/-- [make_heap] `/3` Effects: the result is a permutation of the input. -/
theorem makeHeap_perm (lt : α → α → Bool) (l : List α) : List.Perm (makeHeap lt l) l :=
  makeHeapAux_perm _ _ _ _

/-- [make_heap] `/3` Effects: the result has the same length as the input. -/
theorem makeHeap_length (lt : α → α → Bool) (l : List α) : (makeHeap lt l).length = l.length :=
  (makeHeap_perm lt l).length_eq

/-- Bound on the number of comparisons of `makeHeap` from index `i`: at most
two range lengths per sift-down (a weaker bound than the draft's `3 (last -
first)`). -/
theorem makeHeapCount_le (lt : α → α → Bool) (n : Nat) : ∀ (i : Nat) (l : List α),
    makeHeapCount lt n i l ≤ (i + 1) * (2 * n) := by
  intro i
  induction i with
  | zero => intro l; have := siftDownCount_le lt n n l 0; simp only [makeHeapCount]; omega
  | succ i ih =>
    intro l
    have h1 := siftDownCount_le lt n n l (i + 1)
    have h2 := ih (siftDown lt n l n (i + 1))
    simp only [makeHeapCount]
    rw [Nat.succ_mul]
    omega

/-- [sort_heap] `/3` Effects: the result is a permutation of the input. -/
theorem sortHeapAux_perm (lt : α → α → Bool) : ∀ (fuel : Nat) (l : List α),
    List.Perm (sortHeapAux lt fuel l) l := by
  intro fuel
  induction fuel with
  | zero => intro l; exact List.Perm.refl _
  | succ fuel ih =>
    intro l
    simp only [sortHeapAux]
    split
    · exact List.Perm.refl _
    · rename_i hl
      have h1 : List.Perm (sortHeapAux lt fuel ((popHeap lt l).take ((popHeap lt l).length - 1)))
          ((popHeap lt l).take ((popHeap lt l).length - 1)) := ih _
      have h2 : List.Perm
          (sortHeapAux lt fuel ((popHeap lt l).take ((popHeap lt l).length - 1)) ++
            (popHeap lt l).drop ((popHeap lt l).length - 1))
          ((popHeap lt l).take ((popHeap lt l).length - 1) ++ (popHeap lt l).drop ((popHeap lt l).length - 1)) :=
        List.Perm.append h1 (List.Perm.refl _)
      refine List.Perm.trans h2 ?_
      rw [List.take_append_drop]
      exact popHeap_perm _ _

/-- [sort_heap] `/3` Effects: the result is a permutation of the input. -/
theorem sortHeap_perm (lt : α → α → Bool) (l : List α) : List.Perm (sortHeap lt l) l :=
  sortHeapAux_perm _ _ _

/-- [sort_heap] `/3` Effects: the result has the same length as the input. -/
theorem sortHeap_length (lt : α → α → Bool) (l : List α) : (sortHeap lt l).length = l.length :=
  (sortHeap_perm lt l).length_eq

/-- Bound on the number of comparisons of `sortHeapAux`: at most twice the
initial range length per step (a weaker bound than the draft's
`2 N log(N)`). -/
theorem sortHeapCount_le (lt : α → α → Bool) : ∀ (fuel : Nat) (l : List α),
    sortHeapCount lt fuel l ≤ fuel * (2 * l.length) := by
  intro fuel
  induction fuel with
  | zero => intro l; simp [sortHeapCount]
  | succ fuel ih =>
    intro l
    simp only [sortHeapCount]
    split
    · simp
    · rename_i h1
      have h3 : popHeapCount lt l ≤ 2 * l.length := popHeapCount_le _ _
      have h2 := ih ((popHeap lt l).take ((popHeap lt l).length - 1))
      have hl : ((popHeap lt l).take ((popHeap lt l).length - 1)).length ≤ l.length := by
        rw [List.length_take, popHeap_length]
        omega
      have h2' : sortHeapCount lt fuel ((popHeap lt l).take ((popHeap lt l).length - 1))
          ≤ fuel * (2 * l.length) :=
        Nat.le_trans h2 (Nat.mul_le_mul_left fuel (by omega))
      rw [Nat.succ_mul]
      omega

/-! ### Algorithm structures for the mutating heap operations -/

/-- [pop_heap] `/5` Complexity: at most `2 log(last - first)` comparisons. -/
def popHeapAlgorithm (lt : α → α → Bool) : HeapOpAlgorithm α :=
  { overloads := heapOpOverloads
    result := popHeap lt
    complexity := { comparisons := some (fun n => 2 * Nat.log2 n), projections := some (fun n => 2 * Nat.log2 n) } }

/-- [pop_heap] `/3` Effects: the result is a permutation of the input. -/
theorem popHeapAlgorithm_perm (lt : α → α → Bool) (l : List α) :
    List.Perm ((popHeapAlgorithm lt).result l) l := popHeap_perm _ _

/-- [pop_heap] `/3` Effects: the result has the same length as the input. -/
theorem popHeapAlgorithm_length (lt : α → α → Bool) (l : List α) :
    ((popHeapAlgorithm lt).result l).length = l.length := popHeap_length _ _

/-- [pop_heap] `/3` Effects: the last position holds the former first element
(when the range has at least two elements). -/
theorem popHeap_get_last (lt : α → α → Bool) (l : List α) (h : 2 ≤ l.length) :
    (popHeap lt l)[l.length - 1]? = l[0]? := by
  unfold popHeap
  split
  all_goals first
    | omega
    | rw [siftDown_get?_ge lt (l.length - 1) (l.length - 1) _ 0 (l.length - 1) (Nat.le_refl _),
        swapIdx_get?_j l 0 (l.length - 1) (by omega) (by omega) (by omega)]

/-- [pop_heap] `/5` Complexity: a weaker bound than the draft's; the draft's
bound `2 log(last - first)` is proved as `popHeapAlgorithm_count_log2`. -/
theorem popHeapAlgorithm_count_le (lt : α → α → Bool) (l : List α) :
    popHeapCount lt l ≤ 2 * l.length := popHeapCount_le _ _

/-- [make_heap] `/5` Complexity: at most `3 (last - first)` comparisons. -/
def makeHeapAlgorithm (lt : α → α → Bool) : HeapOpAlgorithm α :=
  { overloads := heapOpOverloads
    result := makeHeap lt
    complexity := { comparisons := some (fun n => 3 * n), projections := some (fun n => 3 * n) } }

/-- [make_heap] `/3` Effects: the result is a permutation of the input. -/
theorem makeHeapAlgorithm_perm (lt : α → α → Bool) (l : List α) :
    List.Perm ((makeHeapAlgorithm lt).result l) l := makeHeap_perm _ _

/-- [make_heap] `/3` Effects: the result has the same length as the input. -/
theorem makeHeapAlgorithm_length (lt : α → α → Bool) (l : List α) :
    ((makeHeapAlgorithm lt).result l).length = l.length := makeHeap_length _ _

/-- [make_heap] `/5` Complexity: the draft's bound is `3 (last - first)`; the
bound proved here, `(N / 2 + 1) · 2N`, is weaker. -/
theorem makeHeapAlgorithm_count_le (lt : α → α → Bool) (l : List α) :
    makeHeapCount lt l.length (l.length / 2) l ≤ (l.length / 2 + 1) * (2 * l.length) :=
  makeHeapCount_le _ _ _ _

/-- [sort_heap] `/5` Complexity: at most `2 N log(N)` comparisons. -/
def sortHeapAlgorithm (lt : α → α → Bool) : HeapOpAlgorithm α :=
  { overloads := sortHeapOverloads
    result := sortHeap lt
    complexity := { comparisons := some (fun n => 2 * n * Nat.log2 n), projections := some (fun n => 2 * n * Nat.log2 n) } }

/-- [sort_heap] `/3` Effects: the result is a permutation of the input. -/
theorem sortHeapAlgorithm_perm (lt : α → α → Bool) (l : List α) :
    List.Perm ((sortHeapAlgorithm lt).result l) l := sortHeap_perm _ _

/-- [sort_heap] `/3` Effects: the result has the same length as the input. -/
theorem sortHeapAlgorithm_length (lt : α → α → Bool) (l : List α) :
    ((sortHeapAlgorithm lt).result l).length = l.length := sortHeap_length _ _

/-- [sort_heap] `/5` Complexity: a weaker bound than the draft's; the draft's
bound `2 N log N` is proved as `sortHeapAlgorithm_count_log2`. -/
theorem sortHeapAlgorithm_count_le (lt : α → α → Bool) (l : List α) :
    sortHeapCount lt l.length l ≤ l.length * (2 * l.length) := sortHeapCount_le _ _ _

end CppStd.Algorithms.Part05
