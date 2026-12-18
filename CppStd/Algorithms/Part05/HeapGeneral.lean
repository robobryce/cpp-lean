import CppStd.Algorithms.Part05.SortComplexity
import CppStd.Algorithms.Part05.HeapComplexity
import CppStd.Algorithms.Part05.HeapCorrect4

/-!
# [alg.heap.operations.general] /2, /3: heaps as priority queues

[alg.heap.operations.general]/1 lists two properties of a heap: the heap
condition on `a[floor((i - 1) / 2)]` and `a[i]`, and that `*a` can be removed
(`pop_heap`) or an element added (`push_heap`) in `O(log N)` time. /2 draws
the consequence: heaps are useful as priority queues. /3 states the rôles of
`make_heap` (range to heap) and `sort_heap` (heap to sorted sequence).
-/

namespace CppStd.Algorithms.Part05

open List

/-- [alg.heap.operations.general]/2: a priority queue keeps a largest element
at its top, removes it and accepts new elements. -/
structure PriorityQueue (α : Type) where
  /-- `top()`: the element `*a` at the top of the heap, for a nonempty queue. -/
  top : List α → Option α
  /-- `pop()`: removes `*a` from the queue. -/
  pop : List α → List α
  /-- `push(x)`: adds a new element `x` to the queue. -/
  push : List α → α → List α
  /-- Complexity of `pop`: `O(log N)` comparisons ([alg.heap.operations.general]/1). -/
  popComplexity : Complexity
  /-- Complexity of `push`: `O(log N)` comparisons ([alg.heap.operations.general]/1). -/
  pushComplexity : Complexity

/-- The element at the first position of a range: `*a`, the top of the heap. -/
def heapTop : List α → Option α
  | [] => none
  | t :: _ => some t

/-- The priority queue of [alg.heap.operations.general]/2: a range in heap
order is the queue; `top` is the first element, `pop` is `pop_heap` followed
by dropping the removed element from the end, `push` is appending the element
and restoring the heap with `push_heap`. -/
def heapPriorityQueue (lt : α → α → Bool) : PriorityQueue α :=
  { top := heapTop
    pop := fun l => (popHeap lt l).take (l.length - 1)
    push := fun l x => pushHeap lt (l ++ [x])
    popComplexity := { comparisons := some (fun n => 2 * Nat.log2 n), projections := some (fun n => 2 * Nat.log2 n) },
    pushComplexity := { comparisons := some (fun n => Nat.log2 n), projections := some (fun n => Nat.log2 n) } }

/-- The first element of a nonempty range, as the top of the queue. -/
theorem heapPriorityQueue_top (lt : α → α → Bool) (t : α) (l : List α) :
    (heapPriorityQueue lt).top (t :: l) = some t := rfl

/-- [alg.heap.operations.general]/2: the top of a heap is a largest element:
no element of the heap is greater than `*a`. -/
theorem heapPriorityQueue_top_max {lt : α → α → Bool} (h : IsStrictWeakOrder lt)
    {t : α} {l : List α} (hheap : Heap lt (t :: l)) : ∀ y ∈ l, lt t y = false := by
  intro y hy
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
  obtain ⟨hj', hy'⟩ := List.getElem?_eq_some_iff.mp hj
  have hy' : l.get ⟨j, hj'⟩ = y := hy'
  subst hy'
  have hroot := Heap_root_max h hheap (j + 1) (by simp only [List.length_cons]; omega)
  rw [List.getElem?_cons_zero, List.getElem?_cons_succ] at hroot
  rw [hj] at hroot
  simp only [lt?] at hroot
  exact hroot

/-- [alg.heap.operations.general]/2: after `pop`, the remaining elements still
form a heap. -/
theorem heapPriorityQueue_pop_heap {lt : α → α → Bool} (h : IsStrictWeakOrder lt)
    {l : List α} (hheap : Heap lt l) : Heap lt ((heapPriorityQueue lt).pop l) := by
  have hw := popHeap_heap lt h hheap
  have hlen : l.length - 1 ≤ (popHeap lt l).length := by rw [popHeap_length]; omega
  exact HeapWithin_take hlen hw

/-- `pop` removes exactly one element. -/
theorem heapPriorityQueue_pop_length (lt : α → α → Bool) (l : List α) :
    ((heapPriorityQueue lt).pop l).length = l.length - 1 := by
  simp only [heapPriorityQueue, List.length_take, popHeap_length, Nat.min_eq_left (Nat.sub_le _ _)]

/-- A nonempty list drops to the list of its last element. -/
theorem drop_last_eq : ∀ {l : List α} {t : α}, l[l.length - 1]? = some t → l.drop (l.length - 1) = [t] := by
  intro l
  induction l with
  | nil => intro t h; simp at h
  | cons a r ih =>
    cases r with
    | nil =>
      intro t h
      have ha : a = t := (List.getElem?_eq_some_iff.mp h).2
      simp only [List.length_cons, List.length_nil]
      rw [ha]
      rfl
    | cons b r' =>
      intro t h
      have hidx : (a :: b :: r').length - 1 = r'.length + 1 := rfl
      rw [hidx, List.getElem?_cons_succ] at h
      have hidx' : (b :: r').length - 1 = r'.length := rfl
      rw [hidx]
      show List.drop (r'.length.succ) (a :: b :: r') = [t]
      simp only [List.drop]
      rw [← hidx']
      exact @ih t h

/-- [alg.heap.operations.general]/2: `pop` removes exactly the top element:
the remaining elements are the tail of the range. -/
theorem heapPriorityQueue_pop_tail (lt : α → α → Bool) {t : α} {l : List α} :
    List.Perm ((heapPriorityQueue lt).pop (t :: l)) l := by
  have hperm := popHeap_perm lt (t :: l)
  have hlast : (popHeap lt (t :: l))[(t :: l).length - 1]? = some t := by
    by_cases hl : 2 ≤ (t :: l).length
    · have h := popHeap_get_last lt (t :: l) hl
      rw [List.getElem?_cons_zero] at h
      exact h
    · have h1 : (t :: l).length = 1 := by
        cases l with
        | nil => rfl
        | cons a r => simp at hl
      rw [h1]
      unfold popHeap
      rw [dite_eq_left (by simp [h1])]
      simp
  -- `popHeap` ends with the former first element
  have hsplit : popHeap lt (t :: l) =
      (popHeap lt (t :: l)).take ((t :: l).length - 1) ++ [t] := by
    have hlast' : (popHeap lt (t :: l))[(popHeap lt (t :: l)).length - 1]? = some t := by
      rw [popHeap_length]
      exact hlast
    have h := List.take_append_drop ((popHeap lt (t :: l)).length - 1) (popHeap lt (t :: l))
    rw [drop_last_eq hlast', popHeap_length] at h
    exact h.symm
  rw [hsplit] at hperm
  -- `p ++ [t] ~ t :: l` and `p ++ [t] ~ t :: p` give `p ~ l`
  have h1 : List.Perm ((popHeap lt (t :: l)).take ((t :: l).length - 1) ++ [t])
      (t :: (popHeap lt (t :: l)).take ((t :: l).length - 1)) :=
    List.perm_middle.trans (by simp)
  have h2 : List.Perm (t :: (popHeap lt (t :: l)).take ((t :: l).length - 1)) (t :: l) :=
    List.Perm.trans h1.symm hperm
  have h3 := List.Perm.cons_inv h2
  simpa only [heapPriorityQueue, List.length_cons, Nat.add_sub_cancel] using h3

/-- Appending an element to a heap and sifting it up gives a heap again
([alg.heap.operations.general]/2, `push`). -/
theorem heapPriorityQueue_push_heap {lt : α → α → Bool} (h : IsStrictWeakOrder lt)
    {l : List α} (hheap : Heap lt l) (x : α) : Heap lt ((heapPriorityQueue lt).push l x) := by
  refine pushHeap_heap h (l ++ [x]) ?_
  have hlen : (l ++ [x]).length - 1 = l.length := by simp
  rw [hlen]
  simp only [List.take_append, List.take_length, Nat.sub_self, List.take_zero, List.append_nil]
  exact hheap

/-- `push` adds exactly one element. -/
theorem heapPriorityQueue_push_length (lt : α → α → Bool) (l : List α) (x : α) :
    ((heapPriorityQueue lt).push l x).length = l.length + 1 := by
  rw [show (heapPriorityQueue lt).push l x = (pushHeapAlgorithm lt).result (l ++ [x]) from rfl,
    List.Perm.length_eq (pushHeapAlgorithm_perm _ _), List.length_append]
  rfl

/-- [alg.heap.operations.general]/2: the logarithmic costs of `pop` and `push`
are those of `pop_heap` and `push_heap`: at most `2 log N` and `log N`
comparisons for a queue of `N` elements. -/
theorem heapPriorityQueue_pop_count (lt : α → α → Bool) (l : List α) :
    popHeapCount lt l ≤ ((heapPriorityQueue lt).popComplexity.comparisons.getD id) l.length :=
  popHeapCount_log2 lt l

theorem heapPriorityQueue_push_count (lt : α → α → Bool) (l : List α) (x : α) :
    pushHeapCount lt (l ++ [x]) ≤ ((heapPriorityQueue lt).pushComplexity.comparisons.getD id) (l ++ [x]).length :=
  pushHeapCount_le _ _

/-- [alg.heap.operations.general]/3: `make_heap` converts a range into a heap:
the result is a heap and a permutation of the range of the same length. -/
theorem makeHeap_converts {lt : α → α → Bool} (h : IsStrictWeakOrder lt) (l : List α) :
    Heap lt (makeHeap lt l) ∧ List.Perm (makeHeap lt l) l ∧ (makeHeap lt l).length = l.length :=
  ⟨(HeapWithin_iff_Heap (l := makeHeap lt l) (n := l.length) (makeHeap_length lt l).symm).mp (makeHeap_heap lt h l),
    makeHeap_perm lt l, makeHeap_length lt l⟩

/-- [alg.heap.operations.general]/3: `sort_heap` turns a heap into a sorted
sequence: a sorted permutation of the heap of the same length. -/
theorem sortHeap_sorts {lt : α → α → Bool} (h : IsStrictWeakOrder lt) {l : List α}
    (hheap : Heap lt l) :
    Sorted lt (sortHeap lt l) ∧ List.Perm (sortHeap lt l) l ∧ (sortHeap lt l).length = l.length :=
  ⟨sortHeap_sorted lt h hheap, sortHeap_perm lt l, sortHeap_length lt l⟩

/-- [alg.heap.operations.general]/3: making a heap and sorting it sorts the
range: `sortHeap ∘ makeHeap` satisfies the Effects of [sort]/3. -/
theorem sortHeap_makeHeap_sorts {lt : α → α → Bool} (h : IsStrictWeakOrder lt) (l : List α) :
    SortEffects lt l (sortHeap lt (makeHeap lt l)) := by
  refine ⟨List.Perm.trans (sortHeap_perm _ _) (makeHeap_perm _ _), ?_⟩
  exact sortHeap_sorted lt h ((HeapWithin_iff_Heap (n := l.length) (makeHeap_length lt l).symm).mp
    (makeHeap_heap lt h l))

/-- Heaps of at most one element: the heap condition is vacuous, so the
priority-queue operations on them are determined. -/
theorem heapPriorityQueue_pop_singleton (lt : α → α → Bool) (t : α) :
    (heapPriorityQueue lt).pop [t] = [] := by
  simp [heapPriorityQueue, popHeap]

/-- The priority-queue operations preserve the heap condition, so a queue
built from a range by `make_heap` can be served with `pop` and `push` while
remaining a heap. -/
theorem heapPriorityQueue_serve {lt : α → α → Bool} (h : IsStrictWeakOrder lt) (l : List α)
    (x : α) : Heap lt ((heapPriorityQueue lt).push ((heapPriorityQueue lt).pop (makeHeap lt l)) x) :=
  heapPriorityQueue_push_heap h (heapPriorityQueue_pop_heap h (makeHeap_converts h l).1) x

end CppStd.Algorithms.Part05
