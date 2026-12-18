import CppStd.Containers.Part03.Unord.NodeHandle

/-!
# `a.merge(a2)`: iterator invalidation and references ([unord.req.general])

Ensures of `a.merge(a2)`:

> Pointers and references to the transferred elements of `a2` refer to those
> same elements but as members of `a`. Iterators referring to the transferred
> elements and all iterators referring to `a` will be invalidated, but
> iterators to elements remaining in `a2` will remain valid.

`merge` (in `Merge.lean`) moves the elements with their identity, so the
references survive; this file states the full Ensures as `MergeSpec` and
proves that `merge` satisfies it.
-/

namespace CppStd.Containers.Part03

namespace UState

/-- The elements of `a2` that `a.merge(a2)` transferred into `a`: those no
longer in `a2`. -/
def Transferred (s2 s2' : UState A K V) : List (Elem V) :=
  s2.elems.filter (fun e => !s2'.ids.contains e.id)

/-- [unord.req.general] `a.merge(a2)`, Ensures: pointers and references to the
transferred elements of `a2` refer to those same elements (same identity) as
members of `a`; references to the elements of `a` stay valid; all iterators
referring to `a` and the iterators referring to the transferred elements are
invalidated; iterators to elements remaining in `a2` remain valid. -/
def MergeSpec (s s2 s' s2' : UState A K V) : Prop :=
  (∀ e ∈ s2.elems, e ∈ s2'.elems ∨ (e ∈ s'.elems ∧ e ∉ s2'.elems)) ∧
    (∀ e ∈ s.elems, e ∈ s'.elems) ∧
    s'.iters = [] ∧
    (∀ it ∈ s2.iters, (∃ e ∈ Transferred s2 s2', it = some e.id) → it ∉ s2'.iters) ∧
    (∀ it ∈ s2.iters, it.all (fun id => id ∈ s2'.ids) → it ∈ s2'.iters)

/-- The iterators of `a2` after `a.merge(a2)` are exactly those of `a2` that
still refer to an element of `a2` (or are `end()`). -/
theorem merge_iters2 (s s2 : UState A K V) (unique : Bool) :
    (s.merge s2 unique).2.iters = s2.iters.filter (fun it => it.all (fun id => id ∈ (s.merge s2 unique).2.ids)) := rfl

/-- `a.merge(a2)` invalidates all iterators to `a`. -/
theorem merge_iters1 (s s2 : UState A K V) (unique : Bool) : (s.merge s2 unique).1.iters = [] := rfl

/-- `a.merge(a2)` satisfies its Ensures. -/
theorem merge_specIter (s s2 : UState A K V) (unique : Bool) :
    MergeSpec s s2 (s.merge s2 unique).1 (s.merge s2 unique).2 := by
  obtain ⟨h1, h2⟩ := merge_spec s s2 unique
  refine ⟨?_, merge_keepsReferences s s2 unique, rfl, ?_, ?_⟩
  · -- every element of a2 is either still in a2 or now in a (with its identity)
    intro e he
    by_cases hs : (unique && s.contains (s2.keyOf e.value)) = true
    · exact Or.inl (by rw [h2]; exact List.mem_filter.mpr ⟨he, hs⟩)
    · refine Or.inr ⟨?_, ?_⟩
      · rw [h1]
        refine List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨he, ?_⟩))
        rw [Bool.not_eq_true', Bool.eq_false_of_ne_true hs]
      · rw [h2]
        exact fun hm => hs (List.mem_filter.mp hm).2
  · -- iterators to transferred elements are gone
    intro it hit ⟨e, he, hid⟩ hit'
    rw [merge_iters2, List.mem_filter] at hit'
    have hall := hit'.2
    rw [hid] at hall
    have hidmem : e.id ∈ (s.merge s2 unique).2.ids := of_decide_eq_true hall
    have hne := (List.mem_filter.mp he).2
    simp only [Bool.not_eq_true'] at hne
    rw [← List.contains_iff_mem] at hidmem
    rw [hne] at hidmem
    exact absurd hidmem (by simp)
  · -- iterators to remaining elements remain valid
    intro it hit hall
    rw [merge_iters2]
    exact List.mem_filter.mpr ⟨hit, hall⟩

/-- For every iterator into `a2` before the merge: it remains valid afterwards
exactly when it still refers to an element of `a2`. -/
theorem merge_iter2_mem_iff (s s2 : UState A K V) (unique : Bool) {it : Iter} (hit : it ∈ s2.iters) :
    it ∈ (s.merge s2 unique).2.iters ↔ it.all (fun id => id ∈ (s.merge s2 unique).2.ids) := by
  rw [merge_iters2, List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hit, h⟩⟩

/-- An iterator of `a2` referring to a transferred element is invalid after
the merge. -/
theorem merge_transferred_iter_invalid (s s2 : UState A K V) (unique : Bool) {id : Nat}
    (htr : id ∈ (Transferred s2 (s.merge s2 unique).2).map Elem.id) :
    some id ∉ (s.merge s2 unique).2.iters := by
  obtain ⟨e, he, hid⟩ := List.mem_map.mp htr
  rw [merge_iters2, List.mem_filter]
  intro h
  have hall := h.2
  rw [← hid] at hall
  have hidmem : e.id ∈ (s.merge s2 unique).2.ids := of_decide_eq_true hall
  have hne := (List.mem_filter.mp he).2
  simp only [Bool.not_eq_true'] at hne
  rw [← List.contains_iff_mem] at hidmem
  rw [hne] at hidmem
  exact absurd hidmem (by simp)

/-- An iterator of `a2` referring to an element that stays in `a2` is still
valid after the merge and refers to the same element object. -/
theorem merge_remaining_iter_valid (s s2 : UState A K V) (unique : Bool) {id : Nat}
    (hit : some id ∈ s2.iters) (hstays : id ∈ (s.merge s2 unique).2.ids) :
    (s.merge s2 unique).2.validIter (some id) ∧
      ∃ e ∈ s2.elems, e ∈ (s.merge s2 unique).2.elems ∧ e.id = id := by
  refine ⟨⟨hstays, ?_⟩, ?_⟩
  · rw [merge_iters2]
    exact List.mem_filter.mpr ⟨hit, decide_eq_true hstays⟩
  obtain ⟨e, he, hid⟩ := List.mem_map.mp hstays
  obtain ⟨_, h2⟩ := merge_spec s s2 unique
  exact ⟨e, (List.mem_filter.mp (h2 ▸ he)).1, he, hid⟩

end UState

end CppStd.Containers.Part03
