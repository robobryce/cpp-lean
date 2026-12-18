import CppStd.Containers.Part05.ListOps

/-!
# [list.ops] Iterator validity for `splice` and `merge`, and the specification of `merge`

The abstract state of a `list` is a sequence; iterators are positions. The
draft's remarks that "pointers and references to the moved elements of `x` now
refer to those same elements but as members of `*this`, and iterators referring
to the moved elements continue to refer to their elements but now behave as
iterators into `*this`" are stated here as a *relocation map*: a function from
the position of an element in the source list to the position of the same
element in the destination list after the operation. The merge is specified,
with its stability proved on the actual merge order.
-/

namespace CppStd.Containers.Part05

open List

/-! ## [list.ops]/1: allocators -/

/-- [list.ops]/1 (footnote) and /2: the requirements of this subclause apply only
to lists whose allocators compare equal ([allocator.requirements]); the splice
operations have undefined behavior otherwise. -/
def spliceAllocatorsOK [Allocator A] (l x : ListC α A) : Prop := Allocator.equal l.alloc x.alloc = true

/-- [list.ops]/2: with unequal allocators the behavior of every splice operation
is undefined. -/
theorem spliceBehavior_undefined [Allocator A] {l x : ListC α A} (h : ¬ spliceAllocatorsOK l x) :
    spliceBehavior l x = BehaviorClass.undefined := by
  simp only [spliceBehavior, spliceAllocatorsOK] at h ⊢
  rw [Bool.eq_false_iff.mpr h]
  rfl

/-- [list.ops]/2: with equal allocators the behavior of the splice operations is defined. -/
theorem spliceBehavior_defined [Allocator A] {l x : ListC α A} (h : spliceAllocatorsOK l x) :
    spliceBehavior l x = BehaviorClass.defined := by
  simp only [spliceBehavior, spliceAllocatorsOK] at h ⊢
  rw [h]
  rfl

/-! ## [list.ops]/4: where the moved elements of `x` are after `splice(position, x)` -/

/-- The position in `*this` of the element that was at position `i` of `x` after
`splice(position, x)`: the whole of `x` is inserted before `position`, so the
element lands at `position + i`. -/
def listSpliceAllRelocation (position : Nat) (i : Nat) : Nat := position + i

/-- Inserting `xs` at `p ≤ size` puts the `i`-th inserted element at index `p + i`. -/
theorem listInsertAt_getElem? : ∀ (p : Nat) (xs l : List α), p ≤ l.length → ∀ i (_ : i < xs.length),
    (listInsertAt p xs l)[p + i]? = xs[i]? := by
  intro p xs l
  induction p generalizing l with
  | zero =>
    intro h i hi
    show (xs ++ l)[0 + i]? = xs[i]?
    rw [Nat.zero_add]
    exact List.getElem?_append_left hi
  | succ p ih =>
    intro h i hi
    cases l with
    | nil => simp at h
    | cons y l =>
      show (y :: listInsertAt p xs l)[p + 1 + i]? = xs[i]?
      rw [Nat.add_right_comm p 1 i, List.getElem?_cons_succ]
      exact ih l (Nat.le_of_succ_le_succ h) i hi

/-- [list.ops]/4: "pointers and references to the moved elements of `x` now refer to
those same elements but as members of `*this`": after `splice(position, x)`,
the element that was at position `i` of `x` is at position `position + i` of
`*this`. -/
theorem listSpliceAll_relocates (p : Nat) (x : ListC α A) (l : ListC α A) (hp : p ≤ l.size)
    (i : Nat) (hi : i < x.size) :
    (listSpliceAll p x l).1.elems[listSpliceAllRelocation p i]? = x.elems[i]? :=
  listInsertAt_getElem? p x.elems l.elems hp i hi

/-- [list.ops]/4: "iterators referring to the moved elements ... now behave as iterators
into `*this`, not into `x`": `x` is empty afterwards, so no position of `x`
denotes an element. -/
theorem listSpliceAll_source_invalid (p : Nat) (x : ListC α A) (l : ListC α A) (i : Nat) :
    (listSpliceAll p x l).2.elems[i]? = none := by
  simp [listSpliceAll]

/-- [list.ops]/4: the relocated position is within `*this`. -/
theorem listSpliceAll_relocation_valid (p : Nat) (x : ListC α A) (l : ListC α A) (hp : p ≤ l.size)
    (i : Nat) (hi : i < x.size) : listSpliceAllRelocation p i < (listSpliceAll p x l).1.size := by
  have h := listSpliceAll_size p x l
  show p + i < (listSpliceAll p x l).1.size
  rw [h]
  simp only [ListC.size] at hp hi ⊢
  omega

/-! ## [list.ops]/8: where the moved element is after `splice(position, x, i)` -/

/-- [list.ops]/8: after `splice(position, x, i)` the element `*i` is at `position`
of `*this` (the same element, now a member of `*this`). -/
theorem listSpliceOne_relocates (p i : Nat) (x : ListC α A) (l : ListC α A) (hp : p ≤ l.size)
    (hi : i < x.size) : (listSpliceOne p i x l).1.elems[p]? = x.elems[i]? := by
  rw [listSpliceOne_eq p i x l hi]
  dsimp only
  rw [listEmplace_get p _ l.elems hp]
  exact (List.getElem?_eq_getElem hi).symm

/-- [list.ops]/8: "iterators to `*i` (including `i` itself) continue to refer to the same
element, but now behave as iterators into `*this`, not into `x`": `x` has lost
its `i`-th element. -/
theorem listSpliceOne_source_shrunk (p i : Nat) (x : ListC α A) (l : ListC α A) (hi : i < x.size) :
    (listSpliceOne p i x l).2.size = x.size - 1 := by
  rw [listSpliceOne_eq p i x l hi]
  dsimp only
  show (listEraseRange i (i + 1) x.elems).length = x.elems.length - 1
  have h := listEraseRange_length i (i + 1) x.elems (Nat.le_succ i) (Nat.succ_le_of_lt hi)
  have h' : x.elems.length - (i + 1 - i) = x.elems.length - 1 := by omega
  rw [h, h']

/-- The element at `i` after erasing the element at `i` is the element that followed it. -/
theorem listEraseOne_getElem? : ∀ (i : Nat) (l : List α), i < l.length → (listEraseOne i l)[i]? = l[i + 1]? := by
  intro i
  induction i with
  | zero =>
    intro l h
    cases l with
    | nil => simp at h
    | cons y l =>
      simp only [listEraseOne, listEraseRange, List.drop_succ_cons, List.drop_zero,
        List.getElem?_cons_succ, Nat.zero_add]
  | succ i ih =>
    intro l h
    cases l with
    | nil => simp at h
    | cons y l =>
      simp only [listEraseOne, listEraseRange, List.getElem?_cons_succ]
      exact ih l (Nat.lt_of_succ_lt_succ h)

/-- [list.ops]/8: the element at position `i` of `x` after the splice, if any, is not
the moved element: it is the element that followed `*i`. -/
theorem listSpliceOne_source_next (p i : Nat) (x : ListC α A) (l : ListC α A) (hi : i < x.size) :
    (listSpliceOne p i x l).2.elems[i]? = x.elems[i + 1]? := by
  rw [listSpliceOne_eq p i x l hi]
  dsimp only
  exact listEraseOne_getElem? i x.elems hi

/-! ## [list.ops]/12: where the moved elements are after `splice(position, x, first, last)` -/

/-- The position in `*this` of the element that was at position `j ∈ [first, last)`
of `x` after `splice(position, x, first, last)`. -/
def listSpliceRangeRelocation (position first : Nat) (j : Nat) : Nat := position + (j - first)

/-- The moved elements are `x`'s elements at `first ≤ j < last`. -/
theorem listSpliceRangeMoved_getElem? (first last j : Nat) (x : ListC α A) (h₁ : first ≤ j)
    (h₂ : j < last) : (listSpliceRangeMoved first last x)[j - first]? = x.elems[j]? := by
  have hj : first + (j - first) = j := by omega
  show ((x.elems.take last).drop first)[j - first]? = x.elems[j]?
  rw [List.getElem?_drop, hj, List.getElem?_take, if_pos h₂]

/-- The source after `splice(position, x, first, last)`: the elements outside
`[first, last)`, in order. -/
theorem listEraseRange_eq_take_drop : ∀ (first last : Nat) (l : List α), first ≤ last → last ≤ l.length →
    listEraseRange first last l = l.take first ++ l.drop last := by
  intro first
  induction first with
  | zero => intro last l _ _; simp only [listEraseRange, List.take_zero, List.nil_append]
  | succ first ih =>
    intro last l h₁ h₂
    cases l with
    | nil => cases last <;> simp at h₁ h₂
    | cons y l =>
      cases last with
      | zero => simp at h₁
      | succ last =>
        have hl : last ≤ l.length := Nat.le_of_succ_le_succ h₂
        simp only [listEraseRange, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        rw [ih last l (Nat.le_of_succ_le_succ h₁) hl]

/-- [list.ops]/12: after `splice(position, x, first, last)` the element that was at
position `j ∈ [first, last)` of `x` is at `position + (j - first)` of `*this`. -/
theorem listSpliceRange_relocates (p first last j : Nat) (x : ListC α A) (l : ListC α A)
    (hp : p ≤ l.size) (h₁ : first ≤ j) (h₂ : j < last) (h₃ : last ≤ x.size) :
    (listSpliceRange p first last x l).1.elems[listSpliceRangeRelocation p first j]? = x.elems[j]? := by
  have hm : j - first < (listSpliceRangeMoved first last x).length := by
    simp only [listSpliceRangeMoved, List.length_drop, List.length_take]
    simp only [ListC.size] at h₃
    rw [Nat.min_eq_left h₃]
    have hjx : j < x.elems.length := Nat.lt_of_lt_of_le h₂ h₃
    omega
  show (listInsertAt p (listSpliceRangeMoved first last x) l.elems)[p + (j - first)]? = x.elems[j]?
  rw [listInsertAt_getElem? p _ l.elems hp _ hm]
  exact listSpliceRangeMoved_getElem? first last j x h₁ h₂

/-- [list.ops]/12: "iterators referring to the moved elements ... now behave as iterators
into `*this`, not into `x`": `x` keeps exactly the elements outside `[first, last)`. -/
theorem listSpliceRange_source_outside (p first last : Nat) (x : ListC α A) (l : ListC α A)
    (h₁ : first ≤ last) (h₂ : last ≤ x.size) :
    (listSpliceRange p first last x l).2.elems = x.elems.take first ++ x.elems.drop last :=
  listEraseRange_eq_take_drop first last x.elems h₁ h₂

/-- [list.ops]/12: the relocated position is within `*this`. -/
theorem listSpliceRange_relocation_valid (p first last j : Nat) (x : ListC α A) (l : ListC α A)
    (hp : p ≤ l.size) (h₁ : first ≤ j) (h₂ : j < last) (h₃ : last ≤ x.size) :
    listSpliceRangeRelocation p first j < (listSpliceRange p first last x l).1.size := by
  have h := listSpliceRange_length p first last x l
  simp only [ListC.size] at hp
  show p + (j - first) < (listSpliceRange p first last x l).1.size
  rw [h]
  simp only [ListC.size] at h₃ ⊢
  simp only [listSpliceRangeMoved, List.length_drop, List.length_take, Nat.min_eq_left h₃]
  have hjx : j < x.elems.length := Nat.lt_of_lt_of_le h₂ h₃
  omega

/-! ## [list.ops]/26–30 `merge` -/

/-- Arguments of `merge(x)` / `merge(x, comp)`: the other list, whether it is
`*this` itself, and the comparator. -/
structure MergeArgs (α A : Type) where
  /-- `x`. -/
  x : ListC α A
  /-- `addressof(x) == this`. -/
  sameObject : Bool
  /-- `comp` (`less<>{}` for the first two overloads). -/
  comp : StrictWeakOrder α

/-- [list.ops]/26–29: `merge(x)` / `merge(x, comp)`: expects `*this` and `x` sorted
with respect to `comp` and `get_allocator() == x.get_allocator()`; if
`addressof(x) == this` there are no effects; otherwise the two sorted ranges
are merged into a sorted range and `x` becomes empty; at most `size() + x.size() - 1`
comparisons if `addressof(x) != this`, otherwise none; throws nothing unless a
comparison throws, in which case there are no effects. The result is the new
state of `x`. -/
def listMergeSpec (α A : Type) : MemberSpec (ListC α A) (MergeArgs α A) (ListC α A) where
  pre s a := SortedBy a.comp.lt s.elems ∧ SortedBy a.comp.lt a.x.elems
  effects s a s' := if a.sameObject = true then s' = s
    else s' = ⟨listMerge a.comp.lt s.elems a.x.elems, s.alloc⟩
  returns s a _ r := r = if a.sameObject = true then a.x else ⟨[], a.x.alloc⟩
  exspec := .only [.compare]
  onException := fun _ => .noEffects
  complexity := .linear .size
  cost := fun s a => { comps := if a.sameObject = true then 0 else (listMergeCounted a.comp.lt s.elems a.x.elems).1 }

/-- [list.ops]/28: if `addressof(x) == this`, there are no effects: `*this` and `x`
are unchanged. -/
theorem listMergeSpec_self_unchanged (s : ListC α A) (a : MergeArgs α A) (h : a.sameObject = true)
    (s' : ListC α A) (r : ListC α A) (heff : (listMergeSpec α A).effects s a s')
    (hret : (listMergeSpec α A).returns s a s' r) : s' = s ∧ r = a.x := by
  simp only [listMergeSpec, MemberSpec.effects, MemberSpec.returns, h, if_true] at heff hret
  exact ⟨heff, hret⟩

/-- [list.ops]/28: otherwise the result is sorted with respect to `comp` when both
inputs are. -/
theorem listMergeSpec_sorted (s : ListC α A) (a : MergeArgs α A) (h : SortedBy a.comp.lt s.elems)
    (hx : SortedBy a.comp.lt a.x.elems) : SortedBy a.comp.lt (listMerge a.comp.lt s.elems a.x.elems) :=
  listMerge_sorted a.comp s.elems a.x.elems h hx

/-- [list.ops]/30: if `addressof(x) != this`, `x` is empty after the merge. -/
theorem listMergeSpec_source_empty (s : ListC α A) (a : MergeArgs α A) (h : a.sameObject = false) :
    (listMergeSpec α A).returns s a (⟨listMerge a.comp.lt s.elems a.x.elems, s.alloc⟩) ⟨[], a.x.alloc⟩ := by
  simp only [listMergeSpec, MemberSpec.returns, h]
  rfl

/-- [list.ops]/30: "no elements are copied by this operation": the merge performs
no construction, no assignment and no destruction of elements; only comparisons. -/
theorem listMergeSpec_no_copies (s : ListC α A) (a : MergeArgs α A) :
    ((listMergeSpec α A).cost s a).ctors = 0 ∧ ((listMergeSpec α A).cost s a).assigns = 0 ∧
      ((listMergeSpec α A).cost s a).dtors = 0 := ⟨rfl, rfl, rfl⟩

/-- [list.ops]/29: at most `size() + x.size() - 1` comparisons when `addressof(x) != this`
and both lists are non-empty, at most `size() + x.size()` otherwise, and none when
`addressof(x) == this`. -/
theorem listMergeSpec_comparisons (s : ListC α A) (a : MergeArgs α A) :
    ((listMergeSpec α A).cost s a).comps ≤ s.size + a.x.size ∧
      (a.sameObject = true → ((listMergeSpec α A).cost s a).comps = 0) ∧
      (a.sameObject = false ∧ ¬ s.elems.isEmpty ∧ ¬ a.x.elems.isEmpty →
        ((listMergeSpec α A).cost s a).comps + 1 ≤ s.size + a.x.size) := by
  have h := listMergeCounted_le a.comp.lt s.elems a.x.elems
  simp only [listMergeSpec, MemberSpec.cost, ListC.size]
  refine ⟨?_, fun hself => by simp [hself], fun ⟨hself, hs, hx⟩ => ?_⟩
  · split
    · simp
    · exact h.1
  · rw [hself]
    simp only [Bool.false_eq_true, if_false]
    exact h.2 ⟨by simpa using hs, by simpa using hx⟩

/-- [list.ops]/27: the precondition. -/
theorem listMergeSpec_pre_sorted (s : ListC α A) (a : MergeArgs α A)
    (h : (listMergeSpec α A).pre s a) : SortedBy a.comp.lt s.elems ∧ SortedBy a.comp.lt a.x.elems := h

/-- [list.ops]/27: `get_allocator() == x.get_allocator()` is a separate requirement on
the two lists; modelled as equality of the stored allocators. -/
def mergeAllocatorsEqual [Allocator A] (l x : ListC α A) : Prop := Allocator.equal l.alloc x.alloc = true

/-- [list.ops]/27: the merge's precondition together with the allocator requirement. -/
theorem mergeAllocatorsEqual_refl [Allocator A] (l : ListC α A) : mergeAllocatorsEqual l l :=
  Allocator.eq_refl l.alloc

/-! ## [list.ops]/30: stability of `merge` -/

/-- Tag an element with its source: `false` for `*this`, `true` for `x`. -/
def mergeTag (src : Bool) (a : α) : Bool × α := (src, a)

/-- The order on tagged elements: compare the payloads only. In the merge
recursion the test is `lt (right head) (left head)`, the same test `lt b a`
that the untagged merge makes, so the tagged merge unfolds like the untagged
one. -/
def mergeSourceLT (lt : α → α → Bool) : Bool × α → Bool × α → Bool
  | (_, a), (_, b) => lt a b

@[simp] theorem mergeSourceLT_apply (lt : α → α → Bool) (s₁ s₂ : Bool) (a b : α) :
    mergeSourceLT lt (s₁, a) (s₂, b) = lt a b := rfl

/-- The elements of `*this` in a tagged merge: forget the elements tagged as
coming from `x`. -/
def mergeKeepLeft : Bool × α → Option α
  | (false, a) => some a
  | (true, _) => none

/-- The elements of `x` in a tagged merge: forget the elements tagged as coming
from `*this`. -/
def mergeKeepRight : Bool × α → Option α
  | (true, b) => some b
  | (false, _) => none

@[simp] theorem mergeKeepLeft_false (a : α) : mergeKeepLeft (false, a) = some a := rfl
@[simp] theorem mergeKeepLeft_true (a : α) : mergeKeepLeft (true, a) = none := rfl
@[simp] theorem mergeKeepRight_true (b : α) : mergeKeepRight (true, b) = some b := rfl
@[simp] theorem mergeKeepRight_false (b : α) : mergeKeepRight (false, b) = none := rfl

theorem mergeKeepLeft_eq_some {p : Bool × α} {b : α} (h : mergeKeepLeft p = some b) : p = (false, b) := by
  obtain ⟨s, a⟩ := p
  cases s with
  | false => exact Prod.ext rfl (by simpa using h)
  | true => simp at h

theorem mergeKeepRight_eq_some {p : Bool × α} {b : α} (h : mergeKeepRight p = some b) : p = (true, b) := by
  obtain ⟨s, a⟩ := p
  cases s with
  | true => exact Prod.ext rfl (by simpa using h)
  | false => simp at h

/-- Forgetting the `x` elements of a list of `*this`-tagged elements gives the
payload sequence. -/
theorem filterMap_keepLeft_all_false (L : List (Bool × α)) (h : ∀ p ∈ L, p.1 = false) :
    L.filterMap mergeKeepLeft = L.map Prod.snd := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨s, a⟩ := p
    have hs : s = false := h _ (List.mem_cons_self ..)
    subst hs
    simp only [List.filterMap_cons, mergeKeepLeft_false, List.map_cons]
    exact congrArg (List.cons a) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- Forgetting the `x` elements of a list of `x`-tagged elements gives nothing. -/
theorem filterMap_keepLeft_all_true (L : List (Bool × α)) (h : ∀ p ∈ L, p.1 = true) :
    L.filterMap mergeKeepLeft = [] := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨s, a⟩ := p
    have hs : s = true := h _ (List.mem_cons_self ..)
    subst hs
    simp only [List.filterMap_cons, mergeKeepLeft_true]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- Forgetting the `*this` elements of a list of `x`-tagged elements gives the
payload sequence. -/
theorem filterMap_keepRight_all_true (L : List (Bool × α)) (h : ∀ p ∈ L, p.1 = true) :
    L.filterMap mergeKeepRight = L.map Prod.snd := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨s, b⟩ := p
    have hs : s = true := h _ (List.mem_cons_self ..)
    subst hs
    simp only [List.filterMap_cons, mergeKeepRight_true, List.map_cons]
    exact congrArg (List.cons b) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- Forgetting the `x` elements of a list of `*this`-tagged elements gives nothing. -/
theorem filterMap_keepRight_all_false (L : List (Bool × α)) (h : ∀ p ∈ L, p.1 = false) :
    L.filterMap mergeKeepRight = [] := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨s, a⟩ := p
    have hs : s = false := h _ (List.mem_cons_self ..)
    subst hs
    simp only [List.filterMap_cons, mergeKeepRight_false]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- The tagged merge of a list of `*this`-tagged elements and a list of
`x`-tagged elements has the untagged merge as its payload sequence. -/
theorem listMerge_tagged_payload {lt : α → α → Bool} (L₁ L₂ : List (Bool × α))
    (h₁ : ∀ p ∈ L₁, p.1 = false) (h₂ : ∀ p ∈ L₂, p.1 = true) :
    (listMerge (mergeSourceLT lt) L₁ L₂).map Prod.snd = listMerge lt (L₁.map Prod.snd) (L₂.map Prod.snd) := by
  induction h : L₁.length + L₂.length using Nat.strongRecOn generalizing L₁ L₂ with
  | ind n ih =>
    cases L₁ with
    | nil => cases L₂ <;> simp [listMerge, listMergeCounted, List.map_cons]
    | cons p L₁ =>
      obtain ⟨s, a⟩ := p
      have hs : s = false := h₁ _ (List.mem_cons_self ..)
      have h₁' : ∀ q ∈ L₁, q.1 = false := fun q hq => h₁ q (List.mem_cons_of_mem _ hq)
      subst hs
      cases L₂ with
      | nil => simp [listMerge, listMergeCounted, List.map_cons]
      | cons q L₂ =>
        obtain ⟨t, b⟩ := q
        have ht : t = true := h₂ _ (List.mem_cons_self ..)
        have h₂' : ∀ r ∈ L₂, r.1 = true := fun r hr => h₂ r (List.mem_cons_of_mem _ hr)
        subst ht
        simp only [List.map_cons]
        rw [listMerge_cons_cons, mergeSourceLT_apply]
        split
        · next hlt =>
          simp only [List.map_cons]
          rw [ih (((false, a) :: L₁).length + L₂.length) (by simp only [List.length_cons] at h ⊢; omega) ((false, a) :: L₁) L₂ h₁ h₂' rfl, listMerge_cons_cons, if_pos hlt]
          rfl
        · next hlt =>
          simp only [List.map_cons]
          rw [ih (L₁.length + ((true, b) :: L₂).length) (by simp only [List.length_cons] at h ⊢; omega) L₁ ((true, b) :: L₂) h₁' h₂ rfl, listMerge_cons_cons, if_neg hlt]
          rfl

/-- [list.ops]/30: stable, left side: the elements of `*this` appear in the merged
list in their original relative order. -/
theorem listMerge_tagged_keepLeft {lt : α → α → Bool} (L₁ L₂ : List (Bool × α))
    (h₁ : ∀ p ∈ L₁, p.1 = false) (h₂ : ∀ p ∈ L₂, p.1 = true) :
    (listMerge (mergeSourceLT lt) L₁ L₂).filterMap mergeKeepLeft = L₁.map Prod.snd := by
  induction h : L₁.length + L₂.length using Nat.strongRecOn generalizing L₁ L₂ with
  | ind n ih =>
    cases L₁ with
    | nil =>
      cases L₂ with
      | nil => simp [listMerge, listMergeCounted, List.filterMap_cons]
      | cons q L₂ =>
        obtain ⟨t, b⟩ := q
        have ht : t = true := h₂ _ (List.mem_cons_self ..)
        subst ht
        simp only [listMerge, listMergeCounted, List.map_cons, List.filterMap_cons, mergeKeepRight_true]
        rw [filterMap_keepLeft_all_true L₂ (fun r hr => h₂ r (List.mem_cons_of_mem _ hr))]
        rfl
    | cons p L₁ =>
      obtain ⟨s, a⟩ := p
      have hs : s = false := h₁ _ (List.mem_cons_self ..)
      have h₁' : ∀ q ∈ L₁, q.1 = false := fun q hq => h₁ q (List.mem_cons_of_mem _ hq)
      subst hs
      cases L₂ with
      | nil =>
        simp only [listMerge, listMergeCounted, List.map_cons, List.filterMap_cons, mergeKeepLeft_false]
        rw [filterMap_keepLeft_all_false L₁ h₁']
      | cons q L₂ =>
        obtain ⟨t, b⟩ := q
        have ht : t = true := h₂ _ (List.mem_cons_self ..)
        have h₂' : ∀ r ∈ L₂, r.1 = true := fun r hr => h₂ r (List.mem_cons_of_mem _ hr)
        subst ht
        simp only [List.map_cons]
        rw [listMerge_cons_cons, mergeSourceLT_apply]
        split
        · next hlt =>
          simp only [List.map_cons, List.filterMap_cons, mergeKeepLeft_true]
          rw [ih (((false, a) :: L₁).length + L₂.length) (by simp only [List.length_cons] at h ⊢; omega) ((false, a) :: L₁) L₂ h₁ h₂' rfl]
          rfl
        · next hlt =>
          simp only [List.map_cons, List.filterMap_cons, mergeKeepLeft_false]
          rw [ih (L₁.length + ((true, b) :: L₂).length) (by simp only [List.length_cons] at h ⊢; omega) L₁ ((true, b) :: L₂) h₁' h₂ rfl]

/-- [list.ops]/30: stable, right side: the elements of `x` appear in the merged
list in their original relative order, and all of them do. -/
theorem listMerge_tagged_keepRight {lt : α → α → Bool} (L₁ L₂ : List (Bool × α))
    (h₁ : ∀ p ∈ L₁, p.1 = false) (h₂ : ∀ p ∈ L₂, p.1 = true) :
    (listMerge (mergeSourceLT lt) L₁ L₂).filterMap mergeKeepRight = L₂.map Prod.snd := by
  induction h : L₁.length + L₂.length using Nat.strongRecOn generalizing L₁ L₂ with
  | ind n ih =>
    cases L₁ with
    | nil =>
      simp only [listMerge, listMergeCounted]
      exact filterMap_keepRight_all_true L₂ h₂
    | cons p L₁ =>
      obtain ⟨s, a⟩ := p
      have hs : s = false := h₁ _ (List.mem_cons_self ..)
      have h₁' : ∀ q ∈ L₁, q.1 = false := fun q hq => h₁ q (List.mem_cons_of_mem _ hq)
      subst hs
      cases L₂ with
      | nil =>
        simp only [listMerge, listMergeCounted, List.map_cons, List.filterMap_cons, mergeKeepRight_false]
        rw [filterMap_keepRight_all_false L₁ h₁']
        rfl
      | cons q L₂ =>
        obtain ⟨t, b⟩ := q
        have ht : t = true := h₂ _ (List.mem_cons_self ..)
        have h₂' : ∀ r ∈ L₂, r.1 = true := fun r hr => h₂ r (List.mem_cons_of_mem _ hr)
        subst ht
        simp only [List.map_cons]
        rw [listMerge_cons_cons, mergeSourceLT_apply]
        split
        · next hlt =>
          simp only [List.map_cons, List.filterMap_cons, mergeKeepRight_true]
          rw [ih (((false, a) :: L₁).length + L₂.length) (by simp only [List.length_cons] at h ⊢; omega) ((false, a) :: L₁) L₂ h₁ h₂' rfl]
        · next hlt =>
          simp only [List.map_cons, List.filterMap_cons, mergeKeepRight_false]
          rw [ih (L₁.length + ((true, b) :: L₂).length) (by simp only [List.length_cons] at h ⊢; omega) L₁ ((true, b) :: L₂) h₁' h₂ rfl]
          rfl

theorem tags_false (as : List α) : ∀ p ∈ as.map (mergeTag false), p.1 = false := by
  intro p hp
  rcases List.mem_map.1 hp with ⟨a, _, ha⟩
  rw [← ha]
  rfl

theorem tags_true (bs : List α) : ∀ p ∈ bs.map (mergeTag true), p.1 = true := by
  intro p hp
  rcases List.mem_map.1 hp with ⟨b, _, hb⟩
  rw [← hb]
  rfl

theorem map_mergeTag_false (as : List α) : (as.map (mergeTag false)).map Prod.snd = as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, ih, mergeTag]

theorem map_mergeTag_true (bs : List α) : (bs.map (mergeTag true)).map Prod.snd = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, ih, mergeTag]

/-- [list.ops]/28: the payload of the tagged merge is the merge. -/
theorem listMerge_payload (lt : α → α → Bool) (as bs : List α) :
    (listMerge (mergeSourceLT lt) (as.map (mergeTag false)) (bs.map (mergeTag true))).map Prod.snd =
      listMerge lt as bs := by
  rw [listMerge_tagged_payload _ _ (tags_false as) (tags_true bs), map_mergeTag_false, map_mergeTag_true]

/-- [list.ops]/30: `merge` is stable ([algorithm.stable]) for the elements of `*this`:
they keep their relative order in the result. -/
theorem listMerge_stable_left' (lt : α → α → Bool) (as bs : List α) :
    (listMerge (mergeSourceLT lt) (as.map (mergeTag false)) (bs.map (mergeTag true))).filterMap mergeKeepLeft
      = as := by
  rw [listMerge_tagged_keepLeft _ _ (tags_false as) (tags_true bs), map_mergeTag_false]

/-- [list.ops]/30: `merge` is stable for the elements of `x`: they keep their
relative order in the result, and every element of `x` is in the result. -/
theorem listMerge_stable_right' (lt : α → α → Bool) (as bs : List α) :
    (listMerge (mergeSourceLT lt) (as.map (mergeTag false)) (bs.map (mergeTag true))).filterMap mergeKeepRight
      = bs := by
  rw [listMerge_tagged_keepRight _ _ (tags_false as) (tags_true bs), map_mergeTag_true]

/-- [list.ops]/28: "pointers and references to the moved elements of `x` now refer to
those same elements but as members of `*this`": every element of `x` is an
element of the merged list. -/
theorem listMerge_mem_of_x (lt : α → α → Bool) (as bs : List α) (b : α) (hb : b ∈ bs) :
    ∃ k : Nat, (listMerge lt as bs : List α)[k]? = some b := by
  have h := listMerge_stable_right' lt as bs
  have hmem : b ∈ (listMerge (mergeSourceLT lt) (as.map (mergeTag false)) (bs.map (mergeTag true))).filterMap
      mergeKeepRight := by rw [h]; exact hb
  rcases List.mem_filterMap.1 hmem with ⟨p, hp, hfp⟩
  rcases List.getElem?_of_mem (l := (listMerge (mergeSourceLT lt) (as.map (mergeTag false))
      (bs.map (mergeTag true)) : List (Bool × α))) hp with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h1 := List.getElem?_map (f := Prod.snd)
    (l := listMerge (mergeSourceLT lt) (as.map (mergeTag false)) (bs.map (mergeTag true))) (i := k)
  rw [hk, mergeKeepRight_eq_some hfp] at h1
  rw [← listMerge_payload lt as bs]
  exact h1

/-- [list.ops]/30: every element of `*this` is an element of the merged list. -/
theorem listMerge_mem_of_self (lt : α → α → Bool) (as bs : List α) (a : α) (ha : a ∈ as) :
    ∃ k : Nat, (listMerge lt as bs : List α)[k]? = some a := by
  have h := listMerge_stable_left' lt as bs
  have hmem : a ∈ (listMerge (mergeSourceLT lt) (as.map (mergeTag false)) (bs.map (mergeTag true))).filterMap
      mergeKeepLeft := by rw [h]; exact ha
  rcases List.mem_filterMap.1 hmem with ⟨p, hp, hfp⟩
  rcases List.getElem?_of_mem (l := (listMerge (mergeSourceLT lt) (as.map (mergeTag false))
      (bs.map (mergeTag true)) : List (Bool × α))) hp with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h1 := List.getElem?_map (f := Prod.snd)
    (l := listMerge (mergeSourceLT lt) (as.map (mergeTag false)) (bs.map (mergeTag true))) (i := k)
  rw [hk, mergeKeepLeft_eq_some hfp] at h1
  rw [← listMerge_payload lt as bs]
  exact h1

/-- The tagged merge has the combined length of its inputs. -/
theorem listMerge_tagged_length {lt : α → α → Bool} (L₁ L₂ : List (Bool × α)) :
    (listMerge (mergeSourceLT lt) L₁ L₂).length = L₁.length + L₂.length := by
  induction h : L₁.length + L₂.length using Nat.strongRecOn generalizing L₁ L₂ with
  | ind n ih =>
    cases L₁ with
    | nil => cases L₂ <;> rw [← h] <;> simp [listMerge, listMergeCounted]
    | cons p L₁ =>
      obtain ⟨s, a⟩ := p
      cases L₂ with
      | nil => rw [← h] <;> simp [listMerge, listMergeCounted]
      | cons q L₂ =>
        obtain ⟨t, b⟩ := q
        rw [listMerge_cons_cons, mergeSourceLT_apply]
        split
        · next hlt =>
          simp only [List.length_cons]
          rw [ih ((L₁.length + 1) + L₂.length) (by simp only [List.length_cons] at h ⊢; omega)
              ((s, a) :: L₁) L₂ rfl]
          simp only [List.length_cons] at h
          omega
        · next hlt =>
          simp only [List.length_cons]
          rw [ih (L₁.length + (L₂.length + 1)) (by simp only [List.length_cons] at h ⊢; omega)
              L₁ ((t, b) :: L₂) rfl]
          simp only [List.length_cons] at h
          omega

/-- [list.ops]/30: the merged list has exactly `size() + x.size()` elements. -/
theorem listMerge_length (lt : α → α → Bool) (as bs : List α) :
    (listMerge lt as bs).length = as.length + bs.length := by
  rw [← listMerge_payload lt as bs, List.length_map, listMerge_tagged_length, List.length_map,
    List.length_map]

/-- Merging a list with a second copy of itself as if it were another list would
double every element: this is why the draft makes `addressof(x) == this` a
separate case with no effects. -/
theorem listMerge_self_duplicates (lt : α → α → Bool) (as : List α) :
    (listMerge lt as as).length = 2 * as.length := by
  rw [listMerge_length]
  omega

/-- [list.ops]/28: the merge of `*this` with the `x` elements tagged: the `i`-th
element of the result comes from `*this` iff the tagged merge's `i`-th entry
is tagged `false`. -/
theorem listMerge_source_of_index (lt : α → α → Bool) (as bs : List α) (k : Nat) :
    ((listMerge (mergeSourceLT lt) (as.map (mergeTag false)) (bs.map (mergeTag true)))[k]?).map Prod.snd =
      (listMerge lt as bs)[k]? := by
  rw [← listMerge_payload lt as bs, List.getElem?_map]

end CppStd.Containers.Part05
