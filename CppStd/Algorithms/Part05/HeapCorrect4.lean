import CppStd.Algorithms.Part05.HeapCorrect3

/-!
# Correctness of `sort_heap`

[sort_heap] `/3` Effects: with a heap as input, the result is sorted with
respect to `lt`. Each `pop_heap` moves the root (a maximum of the range) to
the last position and leaves a heap on the remaining prefix, so by induction
the recursively sorted prefix followed by that maximum is sorted.
-/

namespace CppStd.Algorithms.Part05

/-- In a heap, the root dominates every element. -/
theorem Heap_root_max_aux {lt : α → α → Bool} (h : IsStrictWeakOrder lt) {l : List α}
    (hheap : Heap lt l) : ∀ (fuel j : Nat), j < fuel → j < l.length → lt? lt l[0]? l[j]? = false := by
  intro fuel
  induction fuel with
  | zero => intro j hj _; omega
  | succ fuel ih =>
    intro j hj hlen
    by_cases hj0 : j = 0
    · subst hj0
      cases hb : l[0]? with
      | none => rfl
      | some x =>
        simp only [lt?, hb]
        exact h.irrefl x
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
      have hp : heapParent j < j := heapParent_lt hjpos
      have hpar : heapParent j < l.length := Nat.lt_trans hp hlen
      have h0 := ih (heapParent j) (Nat.lt_of_lt_of_le hp (Nat.le_of_lt_succ hj)) hpar
      have h1 : lt? lt l[heapParent j]? l[j]? = false := by
        have hk := hheap.heapOK hlen hjpos
        rw [heapOK_eq_true_iff hlen hjpos] at hk
        rw [lt?_get hpar hlen]
        exact hk
      have hv0 : l[0]? = some (l.get ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le j) hlen⟩) :=
        List.getElem?_eq_getElem _
      have hvp : l[heapParent j]? = some (l.get ⟨heapParent j, hpar⟩) := List.getElem?_eq_getElem _
      have hvj : l[j]? = some (l.get ⟨j, hlen⟩) := List.getElem?_eq_getElem _
      rw [hv0, hvp] at h0
      rw [hvp, hvj] at h1
      rw [hv0, hvj]
      exact lt?_le_trans lt h h1 h0

/-- In a heap, the root dominates every element. -/
theorem Heap_root_max {lt : α → α → Bool} (h : IsStrictWeakOrder lt) {l : List α}
    (hheap : Heap lt l) : ∀ j, j < l.length → lt? lt l[0]? l[j]? = false :=
  fun j hj => Heap_root_max_aux h hheap (l.length + 1) j (by omega) hj

/-- A heap condition on the first `n` positions gives a heap on the prefix
of length `n`. -/
theorem HeapWithin_take {lt : α → α → Bool} {n : Nat} {l : List α} (hn : n ≤ l.length)
    (hw : HeapWithin lt n l) : Heap lt (l.take n) := by
  intro i hi hpos
  rw [List.length_take, Nat.min_eq_left hn] at hi
  have hpar : heapParent i < n := Nat.lt_trans (heapParent_lt hpos) hi
  have hget : (l.take n)[heapParent i]? = l[heapParent i]? := by
    rw [List.getElem?_take, ite_eq_left hpar]
  have hget2 : (l.take n)[i]? = l[i]? := by
    rw [List.getElem?_take, ite_eq_left hi]
  have hq := hw i hpos hi
  rw [← hget, ← hget2] at hq
  have hi' : i < (l.take n).length := by
    rw [List.length_take, Nat.min_eq_left hn]
    exact hi
  rw [lt?_get (Nat.lt_trans (heapParent_lt hpos) hi') hi'] at hq
  exact hq

/-- [sort_heap] `/3` Effects: if the input is a heap, the output of the
sift-down loop (with enough fuel to shorten the range down to one element) is
sorted. -/
theorem sortHeapAux_sorted (lt : α → α → Bool) (h : IsStrictWeakOrder lt) :
    ∀ (fuel : Nat) (l : List α), Heap lt l → l.length ≤ fuel + 1 →
      Sorted lt (sortHeapAux lt fuel l) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l hheap hlen
    have h1 : l.length ≤ 1 := by omega
    rcases l with _ | ⟨a, ⟨_ | ⟨b, r⟩⟩⟩
    · exact List.Pairwise.nil
    · exact List.Pairwise.cons (by simp [List.Pairwise]) List.Pairwise.nil
    · simp only [List.length_cons] at h1
      omega
  | succ fuel ih =>
    intro l hheap hlen
    simp only [sortHeapAux]
    by_cases h1 : l.length ≤ 1
    · rw [ite_eq_left h1]
      rcases l with _ | ⟨a, ⟨_ | ⟨b, r⟩⟩⟩
      · exact List.Pairwise.nil
      · exact List.Pairwise.cons (by simp [List.Pairwise]) List.Pairwise.nil
      · simp only [List.length_cons] at h1
        omega
    rw [ite_eq_right h1]
    have h2 : 2 ≤ l.length := by omega
    have hl := popHeap_length lt l
    have hheap' : HeapWithin lt (l.length - 1) (popHeap lt l) := popHeap_heap lt h hheap
    have htake : Heap lt ((popHeap lt l).take (l.length - 1)) :=
      HeapWithin_take (by rw [hl]; omega) hheap'
    have htklen : ((popHeap lt l).take (l.length - 1)).length = l.length - 1 := by
      rw [List.length_take, Nat.min_eq_left (by rw [hl]; omega)]
    have hs := ih _ htake (by rw [htklen]; omega)
    have hlast : (popHeap lt l)[l.length - 1]? = l[0]? := popHeap_get_last lt l h2
    have hmax := Heap_root_max h hheap
    have hl0 : l[0]? = some (l.get ⟨0, by omega⟩) := List.getElem?_eq_getElem (by omega)
    -- the dropped suffix is the former root
    have hdrop : (popHeap lt l).drop (l.length - 1) = [l.get ⟨0, by omega⟩] := by
      have h1 : ((popHeap lt l).drop (l.length - 1)).length = 1 := by
        rw [List.length_drop, hl]
        omega
      have h0 : ((popHeap lt l).drop (l.length - 1))[0]? = some (l.get ⟨0, by omega⟩) := by
        rw [List.getElem?_drop, Nat.add_zero, hlast, hl0]
      rcases List.length_eq_one_iff.mp h1 with ⟨y, hy⟩
      rw [hy] at h0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      subst h0
      rw [hy]
    -- the remaining prefix together with the root is a permutation of the input
    have hsplit : (popHeap lt l).take (l.length - 1) ++ [l.get ⟨0, by omega⟩] = popHeap lt l := by
      have h := List.take_append_drop (l.length - 1) (popHeap lt l)
      rw [hdrop] at h
      exact h
    have hperm : List.Perm ((popHeap lt l).take (l.length - 1) ++ [l.get ⟨0, by omega⟩]) l := by
      rw [hsplit]
      exact popHeap_perm lt l
    unfold Sorted at hs ⊢
    rw [hl, hdrop, List.pairwise_append]
    refine ⟨hs, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    have hb' : b = l.get ⟨0, by omega⟩ := by
      rcases List.mem_singleton.mp hb with rfl
      rfl
    subst hb'
    have ha0 : a ∈ (popHeap lt l).take (l.length - 1) :=
      ((sortHeapAux_perm lt fuel ((popHeap lt l).take (l.length - 1))).mem_iff).mp ha
    have ha' : a ∈ (popHeap lt l).take (l.length - 1) ++ [l.get ⟨0, by omega⟩] :=
      List.mem_append.2 (Or.inl ha0)
    have ha'' : a ∈ l := (hperm.mem_iff).mp ha'
    rcases List.mem_iff_getElem?.1 ha'' with ⟨k, hk⟩
    have hm := hmax k (List.getElem?_eq_some_iff.mp hk).1
    rw [hk, hl0] at hm
    simp only [lt?] at hm
    exact hm

/-- [sort_heap] `/3` Effects: with a heap as input, the result is sorted
with respect to `lt`. -/
theorem sortHeap_sorted (lt : α → α → Bool) (h : IsStrictWeakOrder lt) {l : List α}
    (hheap : Heap lt l) : Sorted lt (sortHeap lt l) :=
  sortHeapAux_sorted lt h l.length l hheap (by omega)

end CppStd.Algorithms.Part05
