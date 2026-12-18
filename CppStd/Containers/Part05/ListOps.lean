import CppStd.Containers.Part05.ListClass

/-!
# [list.ops] Operations and [list.erasure] Erasure of `list`
-/

namespace CppStd.Containers.Part05

open List

/-! ## [list.ops]/1 General -/

/-- [list.ops]/1: a `Predicate` argument is a function object applied to a
`const T&`; [algorithms.requirements] requires it not to modify its argument
and to be copyable, which the model respects by using a pure function. -/
abbrev Predicate (α : Type) := α → Bool

/-- [list.ops]/1: a `BinaryPredicate`. -/
abbrev BinaryPredicate (α : Type) := α → α → Bool

/-- [list.ops]/1: an equivalence relation as required of `BinaryPredicate`
arguments ([algorithms.requirements]): reflexive, symmetric, transitive. -/
structure Equivalence (α : Type) where
  /-- The predicate `binary_pred(a, b)`. -/
  r : α → α → Bool
  refl : ∀ a, r a a = true
  symm : ∀ a b, r a b = true → r b a = true
  trans : ∀ a b c, r a b = true → r b c = true → r a c = true

/-- Equality is an equivalence relation (`equal_to<>{}`). -/
def eqEquivalence [DecidableEq α] : Equivalence α where
  r a b := decide (a = b)
  refl a := by simp
  symm a b h := by simp at h; simp [h.symm]
  trans a b c h₁ h₂ := by simp at h₁ h₂; simp [h₁.trans h₂]

/-- [list.ops]/1: `i + n` for an iterator `i` into the list has the semantics
of `next(i, n)`. -/
def listIterAdd (i n : Nat) : Nat := i + n

/-- [list.ops]/1: `i - n` has the semantics of `prev(i, n)`. -/
def listIterSub (i n : Nat) : Nat := i - n

/-- [list.ops]/1: `next(i, n)` moves `n` positions forward. -/
def listNext (i n : Nat) : Nat := i + n

/-- [list.ops]/1: `prev(i, n)` moves `n` positions backward. -/
def listPrev (i n : Nat) : Nat := i - n

theorem listIterAdd_eq_next (i n : Nat) : listIterAdd i n = listNext i n := rfl
theorem listIterSub_eq_prev (i n : Nat) : listIterSub i n = listPrev i n := rfl

/-- [list.ops]/1: for `merge` and `sort`, the definitions and requirements of
[alg.sorting] apply: the comparator is a strict weak order. -/
structure Compare (α : Type) extends StrictWeakOrder α where
  /-- The comparator function object `comp`. -/
  toFunction : α → α → Bool
  toFunction_eq : ∀ a b, toFunction a b = lt a b

/-- Consecutive pairs of a list satisfy `R`. -/
def AdjacentPairs (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => R x y ∧ AdjacentPairs R (y :: l)

/-- Sorted in non-descending order w.r.t. `lt`: no element is strictly less
than its predecessor ([alg.sorting] `sorted_with`). -/
def SortedBy (lt : α → α → Bool) (l : List α) : Prop :=
  List.Pairwise (fun a b => lt b a = false) l

/-- `less<>{}`: `operator<`. -/
def lessCompare (o : StrictWeakOrder α) : Compare α where
  toFunction := o.lt
  toFunction_eq _ _ := rfl
  toStrictWeakOrder := o

/-- Strict weak order reasoning: if `x < y` and not `z < y` then `x < z`. -/
theorem StrictWeakOrder.lt_of_lt_nlt {α : Type} (o : StrictWeakOrder α) {x y z : α}
    (hxy : o.lt x y = true) (hzy : o.lt z y = false) : o.lt x z = true := by
  refine Classical.byContradiction (fun hxz => ?_)
  have hxz' : o.lt x z = false := by simpa using hxz
  have hyz : o.lt y z = false := by
    refine Classical.byContradiction (fun hc => ?_)
    have hc' : o.lt y z = true := by simpa using hc
    simp [o.trans x y z hxy hc'] at hxz'
  have hzx' : o.lt z x = false := by
    refine Classical.byContradiction (fun hc => ?_)
    have hc' : o.lt z x = true := by simpa using hc
    simp [o.trans z x y hc' hxy] at hzy
  have : o.lt x y = false := o.trans_equiv x z y hxz' hzx' hzy hyz
  simp [hxy] at this

/-! ## [list.ops]/2 Splice -/

/-- [list.ops]/2: the behavior of splice operations is undefined if
`get_allocator() != x.get_allocator()`. -/
def spliceBehavior [Allocator A] (l x : ListC α A) : BehaviorClass :=
  if Allocator.equal l.alloc x.alloc then BehaviorClass.defined else BehaviorClass.undefined

/-- Arguments of `splice(position, x)`: `position`, the source list `x`, and
whether `addressof(x) == this`. -/
structure SpliceArgs (α A : Type) where
  /-- `position` in `*this`. -/
  position : Nat
  /-- The source list `x`. -/
  x : ListC α A
  /-- `addressof(x) == this`. -/
  sameObject : Bool
  deriving Repr

/-- `splice(position, x)`: the whole of `x` is inserted before `position` and
`x` becomes empty. -/
def listSpliceAll (p : Nat) (x : ListC α A) (l : ListC α A) : ListC α A × ListC α A :=
  (⟨listInsertAt p x.elems l.elems, l.alloc⟩, ⟨[], x.alloc⟩)

/-- [list.ops]/2: `splice(position, x)` and `splice(position, x&&)`:
expects `addressof(x) != this`; inserts the contents of `x` before `position`
and `x` becomes empty; throws nothing; constant time. -/
def listSpliceAllSpec (α A : Type) : MemberSpec (ListC α A) (SpliceArgs α A) Unit where
  pre := fun _ a => a.sameObject = false
  effects := fun s a s' => (s', ⟨[], a.x.alloc⟩) = listSpliceAll a.position a.x s
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant
  cost := fun _ _ => Cost.zero

theorem listSpliceAll_size (p : Nat) (x : ListC α A) (l : ListC α A) :
    (listSpliceAll p x l).1.size = l.size + x.size := by
  simp only [listSpliceAll, ListC.size]
  rw [listInsertAt_length]

/-- [list.ops]/2: `x` becomes empty. -/
theorem listSpliceAll_empty (p : Nat) (x : ListC α A) (l : ListC α A) :
    (listSpliceAll p x l).2.size = 0 := rfl

/-- [list.ops]/2: iterators to the moved elements remain valid — the moved
elements are the same elements, now members of `*this`: the elements of both
lists before the splice are sub-lists of the sequence afterwards. -/
theorem listInsertAt_sublist_right : ∀ (p : Nat) (xs : List α) (l : List α), xs <+ listInsertAt p xs l := by
  intro p xs l
  induction p generalizing l with
  | zero =>
    calc xs = xs ++ [] := (List.append_nil xs).symm
      _ <+ xs ++ l := List.Sublist.append (List.Sublist.refl xs) (List.nil_sublist l)
  | succ p ih =>
    cases l with
    | nil => simp only [listInsertAt]; exact List.Sublist.refl xs
    | cons y l => simp only [listInsertAt]; exact List.Sublist.cons y (ih l)

theorem listSpliceAll_elements (p : Nat) (x : ListC α A) (l : ListC α A) :
    l.elems <+ (listSpliceAll p x l).1.elems ∧ x.elems <+ (listSpliceAll p x l).1.elems :=
  ⟨listInsertAt_sublist p x.elems l.elems, listInsertAt_sublist_right p x.elems l.elems⟩

/-- `splice(position, x, i)`: the element at `i` in `x` is inserted before
`position` and removed from `x`. -/
def listSpliceOne (p : Nat) (i : Nat) (x : ListC α A) (l : ListC α A) : ListC α A × ListC α A :=
  match x.elems[i]? with
  | some e => (⟨listInsertOne p e l.elems, l.alloc⟩, ⟨listEraseOne i x.elems, x.alloc⟩)
  | none => (l, x)

/-- [list.ops]/3: `splice(position, x, i)` and `splice(position, x&&, i)`:
expects `i` is a valid dereferenceable iterator of `x`; inserts `*i` before
`position` and removes it from `x`; throws nothing; constant time. -/
def listSpliceOneSpec (α A : Type) : MemberSpec (ListC α A) (Nat × ListC α A × Nat) Unit where
  pre := fun _ a => a.2.2 < a.2.1.size
  effects := fun s a s' =>
    (s', ⟨listEraseOne a.2.2 a.2.1.elems, a.2.1.alloc⟩) = listSpliceOne a.1 a.2.2 a.2.1 s
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constant
  cost := fun _ _ => Cost.zero

/-- Under the precondition the element is moved: the result's elements are
`l` with `x[i]` inserted at `position`, and `x` loses exactly its `i`-th
element. -/
theorem listSpliceOne_eq (p i : Nat) (x : ListC α A) (l : ListC α A) (h : i < x.size) :
    listSpliceOne p i x l =
      (⟨listInsertOne p (x.elems[i]'h) l.elems, l.alloc⟩, ⟨listEraseOne i x.elems, x.alloc⟩) := by
  simp only [listSpliceOne, List.getElem?_eq_getElem h]

/-- [list.ops]/3: "the result is unchanged if `position == i` or
`position == ++i`" — splicing an element of a list into itself at or just
after its own position leaves the list unchanged. -/
def listSpliceOneSelf (p i : Nat) (l : List α) : List α :=
  if p = i ∨ p = i + 1 then l
  else match l[i]? with
    | some e => listInsertOne p e (listEraseOne i l)
    | none => l

/-- [list.ops]/3: the result is unchanged if `position == i` or `position == ++i`. -/
theorem listSpliceOneSelf_unchanged (p i : Nat) (l : List α) (h : p = i ∨ p = i + 1) :
    listSpliceOneSelf p i l = l := by
  simp only [listSpliceOneSelf]
  rw [if_pos h]

/-- Arguments of `splice(position, x, first, last)`. -/
structure SpliceRangeArgs (α A : Type) where
  /-- `position` in `*this`. -/
  position : Nat
  /-- The source list `x`. -/
  x : ListC α A
  /-- `first`. -/
  first : Nat
  /-- `last`. -/
  last : Nat
  /-- `addressof(x) == this`. -/
  sameObject : Bool
  deriving Repr

/-- The moved elements: `x`'s elements in `[first, last)`. -/
def listSpliceRangeMoved (first last : Nat) (x : ListC α A) : List α :=
  (x.elems.take last).drop first

/-- `splice(position, x, first, last)`: the elements of `x` in `[first, last)`
are inserted before `position` and removed from `x`. -/
def listSpliceRange (p first last : Nat) (x : ListC α A) (l : ListC α A) :
    ListC α A × ListC α A :=
  (⟨listInsertAt p (listSpliceRangeMoved first last x) l.elems, l.alloc⟩,
   ⟨listEraseRange first last x.elems, x.alloc⟩)

/-- [list.ops]/4: `splice(position, x, first, last)`: expects `[first, last)` is
a valid range in `x` and `position` is not in the range; constant time if
`addressof(x) == this`, otherwise linear time. -/
def listSpliceRangeSpec (α A : Type) : MemberSpec (ListC α A) (SpliceRangeArgs α A) Unit where
  pre := fun _ a => a.first ≤ a.last ∧ a.last ≤ a.x.size ∧ (a.sameObject = true → a.position ∉ [a.first, a.last])
  effects := fun s a s' =>
    (s', ⟨listEraseRange a.first a.last a.x.elems, a.x.alloc⟩) = listSpliceRange a.position a.first a.last a.x s
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .constantIfSelfOtherwiseLinear
  cost := fun _ _ => Cost.zero

theorem listSpliceRange_length (p first last : Nat) (x : ListC α A) (l : ListC α A) :
    (listSpliceRange p first last x l).1.size = l.size + (listSpliceRangeMoved first last x).length := by
  simp only [listSpliceRange, ListC.size]
  rw [listInsertAt_length]

/-- The source keeps exactly the elements outside `[first, last)`. -/
theorem listSpliceRange_source (p first last : Nat) (x : ListC α A) (l : ListC α A) (h₁ : first ≤ last)
    (h₂ : last ≤ x.size) : (listSpliceRange p first last x l).2.size = x.size - (last - first) := by
  simp only [listSpliceRange, ListC.size]
  rw [listEraseRange_length first last x.elems h₁ h₂]

/-! ## [list.ops]/5 `remove` and `remove_if` -/

/-- [list.ops]/5: `remove(value)` / `remove_if(pred)`: erases the elements
for which `*i == value` / `pred(*i) != false`, returning the number erased.
The first component counts the applications of the predicate. -/
def listRemoveCounted (p : α → Bool) : List α → Nat × List α
  | [] => (0, [])
  | y :: ys =>
    let (n, r) := listRemoveCounted p ys
    if p y then (n + 1, r) else (n + 1, y :: r)

/-- The resulting list: the elements for which the predicate is false. -/
abbrev listRemove (p : α → Bool) (l : List α) : List α := (listRemoveCounted p l).2

/-- Arguments of `remove` / `remove_if`. -/
structure RemoveArgs (α : Type) where
  /-- The predicate applied: `*i == value` or `pred(*i)`. -/
  pred : α → Bool
  /-- Whether the predicate is `operator==` (`true`, so that it may throw
  `compare`) or a `Predicate` (`false`, may throw `predicate`). -/
  isEqual : Bool

/-- [list.ops]/5: effects, return value, exceptions, complexity and
stability of `remove` / `remove_if`. -/
def listRemoveSpec (α A : Type) : MemberSpec (ListC α A) (RemoveArgs α) SizeType where
  pre := fun _ _ => True
  effects := fun l a l' => l' = ⟨listRemove a.pred l.elems, l.alloc⟩
  returns := fun l _ l' r => r = l.size - l'.size
  exspec := .only [.compare, .predicate]
  onException := fun _ => .noEffects
  complexity := .linear .size
  cost := fun l a => { preds := l.size, dtors := l.size - (listRemove a.pred l.elems).length }

/-- [list.ops]/5: exactly `size()` applications of the corresponding
predicate, whatever the answers. -/
theorem listRemoveCounted_count (p : α → Bool) (l : List α) : (listRemoveCounted p l).1 = l.length := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [listRemoveCounted, ih, List.length_cons]
    split <;> simp only [ih, List.length_cons] <;> omega

/-- [list.ops]/5: `remove`/`remove_if` is stable ([algorithm.stable]): the
surviving elements keep their relative order. -/
theorem listRemove_sublist (p : α → Bool) (l : List α) : listRemove p l <+ l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons y ys ih =>
    simp only [listRemove, listRemoveCounted]
    split
    · simp only [listRemove, ih]; exact ih.trans (List.sublist_cons_self y ys)
    · exact Sublist.cons_cons y ih

/-- Equation for `remove` on a non-empty list. -/
theorem listRemove_cons (p : α → Bool) (z : α) (zs : List α) :
    listRemove p (z :: zs) = if p z then listRemove p zs else z :: listRemove p zs := by
  simp only [listRemove, listRemoveCounted]
  split <;> rfl

/-- The surviving elements are exactly those for which the predicate is
false. -/
theorem listRemove_mem (p : α → Bool) : ∀ (l : List α) (w : α), w ∈ listRemove p l ↔ (w ∈ l ∧ p w = false) := by
  intro l
  induction l with
  | nil => intro w; simp [listRemove, listRemoveCounted]
  | cons z zs ih =>
    intro w
    rw [listRemove_cons]
    split
    · next hz =>
      simp only [List.mem_cons, ih w]
      constructor
      · rintro ⟨h, hw⟩
        exact ⟨Or.inr h, hw⟩
      · rintro ⟨rfl | h, hw⟩
        · simp [hw] at hz
        · exact ⟨h, hw⟩
    · next hz =>
      simp only [List.mem_cons, ih w]
      constructor
      · rintro (rfl | ⟨h, hw⟩)
        · exact ⟨Or.inl rfl, by simpa using hz⟩
        · exact ⟨Or.inr h, hw⟩
      · rintro ⟨rfl | h, hw⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, hw⟩

/-- The number of erased elements is the number of elements for which the
predicate holds. -/
theorem listRemove_count (p : α → Bool) (l : List α) :
    (l.filter p).length + (listRemove p l).length = l.length := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    rw [listRemove_cons]
    split
    · next hz =>
      rw [List.filter_cons_of_pos hz]
      simp only [ih, List.length_cons]
      omega
    · next hz =>
      rw [List.filter_cons_of_neg hz]
      simp only [ih, List.length_cons]
      omega

/-! ## [list.ops]/6 `unique` -/

/-- [list.ops]/6: `unique(binary_pred)`: erases all but the first element of
every consecutive group of equivalent elements. The first component counts
the applications of the predicate. -/
def listUniqueCounted (r : α → α → Bool) : List α → Nat × List α
  | [] => (0, [])
  | [y] => (0, [y])
  | y :: z :: ys =>
    let (n, r') := listUniqueCounted r (z :: ys)
    if r y z then (n + 1, r') else (n + 1, y :: r')

/-- The resulting list. -/
abbrev listUnique (r : α → α → Bool) (l : List α) : List α := (listUniqueCounted r l).2

/-- [list.ops]/6: `unique()` uses `equal_to<>{}`. -/
def listUniqueDefault [DecidableEq α] (l : List α) : List α := listUnique (fun a b => decide (a = b)) l

/-- [list.ops]/6: `unique()` / `unique(binary_pred)`: `binary_pred` is an
equivalence relation; erases each element `i` in `[begin() + 1, end())` with
`binary_pred(*i, *(i - 1))`; returns the number erased; throws nothing unless
the predicate throws; exactly `size() - 1` applications when non-empty. -/
def listUniqueSpec (α A : Type) : MemberSpec (ListC α A) (Equivalence α) SizeType where
  pre := fun _ _ => True
  effects l a l' := l' = ⟨listUnique a.r l.elems, l.alloc⟩
  returns := fun l _ l' r => r = l.size - l'.size
  exspec := .only [.compare, .predicate]
  onException := fun _ => .noEffects
  complexity := .linear .size
  cost := fun l _ => { preds := if l.empty then 0 else l.size - 1, dtors := l.size - (listUnique (fun _ _ => false) l.elems).length }

/-- Equation for `unique` on a list with at least two elements. -/
theorem listUnique_cons (r : α → α → Bool) (y z : α) (ys : List α) :
    listUnique r (y :: z :: ys) =
      if r y z then listUnique r (z :: ys) else y :: listUnique r (z :: ys) := by
  simp only [listUnique, listUniqueCounted]
  split <;> rfl

/-- [list.ops]/6: if `empty()` is false, exactly `size() - 1` applications of
the predicate, otherwise none. -/
theorem listUniqueCounted_count (r : α → α → Bool) : ∀ l : List α, l ≠ [] →
    (listUniqueCounted r l).1 = l.length - 1 := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons y ys ih =>
    intro _
    cases ys with
    | nil => rfl
    | cons z zs =>
      simp only [listUniqueCounted]
      split
      · dsimp only
        rw [ih (by simp)]
        simp only [List.length_cons]
        omega
      · dsimp only
        rw [ih (by simp)]
        simp only [List.length_cons]
        omega

/-- Helper for the adjacency property of `unique`: if `z` is the first
element of `l` and `y` is not equivalent to `z`, then the elements of
`y :: unique(l)` form a sequence of pairwise non-equivalent neighbours. -/
theorem listUnique_adjacent_of (e : Equivalence α) : ∀ (l : List α) (y z : α), z ∈ l.head? →
    e.r y z = false → AdjacentPairs (fun x y => e.r x y = false) (y :: listUnique e.r l) := by
  intro l
  induction l with
  | nil => intro y z hz; simp at hz
  | cons z' zs ih =>
    intro y z hz hy
    simp only [List.head?_cons, Option.mem_some] at hz
    subst hz
    cases zs with
    | nil =>
      simp only [listUnique, listUniqueCounted, AdjacentPairs]
      exact ⟨hy, True.intro⟩
    | cons w ws =>
      rw [listUnique_cons]
      split
      · next hr =>
        have hyw : e.r y w = false := by
          refine Classical.byContradiction (fun hc => ?_)
          have hc' : e.r y w = true := by simpa using hc
          have : e.r y z' = true := e.trans y w z' hc' (e.symm z' w hr)
          simp [hy] at this
        exact ih y w (by simp) hyw
      · next hr =>
        refine ⟨hy, ?_⟩
        exact ih z' w (by simp) (by simpa using hr)

/-- [list.ops]/6: erases all but the first element of every consecutive group
of equivalent elements: every element kept is not equivalent to the element
kept before it. -/
theorem listUnique_adjacent (e : Equivalence α) (l : List α) :
    AdjacentPairs (fun x y => e.r x y = false) (listUnique e.r l) := by
  induction l with
  | nil => exact True.intro
  | cons y ys ih =>
    cases ys with
    | nil => exact True.intro
    | cons z zs =>
      rw [listUnique_cons]
      split
      · exact ih
      · next hr => exact listUnique_adjacent_of e (z :: zs) y z (by simp) (by simpa using hr)

/-- Merging two lists w.r.t. `lt`, counting comparisons. -/
def listMergeCounted (lt : α → α → Bool) : List α → List α → Nat × List α
  | [], bs => (0, bs)
  | as, [] => (0, as)
  | a :: as, b :: bs =>
    if lt b a then
      let (n, r) := listMergeCounted lt (a :: as) bs
      (n + 1, b :: r)
    else
      let (n, r) := listMergeCounted lt as (b :: bs)
      (n + 1, a :: r)

/-- The result of `merge`. -/
abbrev listMerge (lt : α → α → Bool) (as bs : List α) : List α := (listMergeCounted lt as bs).2

/-- Equation for `merge` on two non-empty lists. -/
theorem listMerge_cons_cons (lt : α → α → Bool) (a b : α) (as bs : List α) :
    listMerge lt (a :: as) (b :: bs) =
      if lt b a then b :: listMerge lt (a :: as) bs else a :: listMerge lt as (b :: bs) := by
  simp only [listMerge, listMergeCounted]
  split <;> rfl

/-- [list.ops]/7: at most `size() + x.size() - 1` comparisons (when both
lists are non-empty), and never more than `size() + x.size()`. -/
theorem listMergeCounted_le (lt : α → α → Bool) (as bs : List α) :
    (listMergeCounted lt as bs).1 ≤ as.length + bs.length ∧
      ((as ≠ [] ∧ bs ≠ []) → (listMergeCounted lt as bs).1 + 1 ≤ as.length + bs.length) := by
  match as, bs with
  | [], bs => simp [listMergeCounted]
  | a :: as, [] => simp [listMergeCounted]
  | a :: as, b :: bs =>
    simp only [listMergeCounted]
    split
    · cases bs with
      | nil => dsimp only; simp [listMergeCounted]
      | cons b' bs' =>
        dsimp only
        have hfull : (listMergeCounted lt (a :: as) (b' :: bs')).1 ≤ (a :: as).length + (b' :: bs').length ∧
            ((a :: as ≠ [] ∧ b' :: bs' ≠ []) →
              (listMergeCounted lt (a :: as) (b' :: bs')).1 + 1 ≤ (a :: as).length + (b' :: bs').length) :=
          listMergeCounted_le lt (a :: as) (b' :: bs')
        have h := hfull.2 (by simp)
        simp only [List.length_cons] at h ⊢
        refine ⟨?_, fun _ => ?_⟩ <;> omega
    · cases as with
      | nil => dsimp only; simp [listMergeCounted]; omega
      | cons a' as' =>
        dsimp only
        have hfull : (listMergeCounted lt (a' :: as') (b :: bs)).1 ≤ (a' :: as').length + (b :: bs).length ∧
            ((a' :: as' ≠ [] ∧ b :: bs ≠ []) →
              (listMergeCounted lt (a' :: as') (b :: bs)).1 + 1 ≤ (a' :: as').length + (b :: bs).length) :=
          listMergeCounted_le lt (a' :: as') (b :: bs)
        have h := hfull.2 (by simp)
        simp only [List.length_cons] at h ⊢
        refine ⟨?_, fun _ => ?_⟩ <;> omega
  termination_by as.length + bs.length

/-- Elements of the merge are elements of either input. -/
theorem listMerge_mem (lt : α → α → Bool) (as bs : List α) (x : α) :
    (x ∈ listMerge lt as bs ↔ (x ∈ as ∨ x ∈ bs)) := by
  match as, bs with
  | [], bs => simp [listMerge, listMergeCounted]
  | a :: as, [] => simp [listMerge, listMergeCounted]
  | a :: as, b :: bs =>
    rw [listMerge_cons_cons]
    split
    · have himem : x ∈ listMerge lt (a :: as) bs ↔ x ∈ a :: as ∨ x ∈ bs :=
        listMerge_mem lt (a :: as) bs x
      simp only [List.mem_cons, himem]
      constructor <;> intro h
      · rcases h with h | h
        · exact Or.inr (Or.inl h)
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      · rcases h with h | h
        · exact Or.inr (Or.inl h)
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
    · have himem : x ∈ listMerge lt as (b :: bs) ↔ x ∈ as ∨ x ∈ b :: bs :=
        listMerge_mem lt as (b :: bs) x
      simp only [List.mem_cons, himem]
      constructor <;> intro h
      · rcases h with h | h
        · exact Or.inl (Or.inl h)
        · rcases h with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      · rcases h with h | h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
  termination_by as.length + bs.length

/-- [list.ops]/7: the result is sorted with respect to the comparator if both
inputs are. -/
theorem listMerge_sorted (o : StrictWeakOrder α) (as bs : List α) : SortedBy o.lt as → SortedBy o.lt bs →
    SortedBy o.lt (listMerge o.lt as bs) := by
  match as, bs with
  | [], bs => intro _ h₂; simpa [listMerge, listMergeCounted] using h₂
  | a :: as, [] => intro h₁ _; simpa [listMerge, listMergeCounted] using h₁
  | a :: as, b :: bs =>
    intro h₁ h₂
    have h₁' := List.pairwise_cons.1 h₁
    have h₂' := List.pairwise_cons.1 h₂
    rw [listMerge_cons_cons]
    split
    · next hlt =>
      rw [SortedBy, List.pairwise_cons]
      refine ⟨fun y hy => ?_, listMerge_sorted o (a :: as) bs h₁ h₂'.2⟩
      refine Classical.byContradiction (fun hc => ?_)
      have hc' : o.lt y b = true := by simpa using hc
      have hmem : y ∈ listMerge o.lt (a :: as) bs ↔ y ∈ a :: as ∨ y ∈ bs :=
        listMerge_mem o.lt (a :: as) bs y
      rcases hmem.1 hy with hm | hm
      · rcases List.mem_cons.1 hm with hy | hm
        · rw [hy] at hc'; simp [o.asymm b a hlt] at hc'
        · have : o.lt y a = true := o.trans y b a hc' hlt
          simp [h₁'.1 y (hm)] at this
      · simp [h₂'.1 y (hm)] at hc'
    · next hlt =>
      rw [SortedBy, List.pairwise_cons]
      refine ⟨fun y hy => ?_, listMerge_sorted o as (b :: bs) h₁'.2 h₂⟩
      refine Classical.byContradiction (fun hc => ?_)
      have hc' : o.lt y a = true := by simpa using hc
      have hmem : y ∈ listMerge o.lt as (b :: bs) ↔ y ∈ as ∨ y ∈ b :: bs :=
        listMerge_mem o.lt as (b :: bs) y
      rcases hmem.1 hy with hm | hm
      · simp [h₁'.1 y hm] at hc'
      · rcases List.mem_cons.1 hm with hy | hm
        · rw [hy] at hc'; simp [hlt] at hc'
        · have : o.lt y b = true := o.lt_of_lt_nlt hc' (by simpa using hlt)
          simp [h₂'.1 y (hm)] at this
  termination_by as.length + bs.length

/-- The order used to merge tagged elements: the real order on equal tags,
and no comparison across tags (so elements of the first list are never
strictly less than elements of the second list and come first on ties). -/
def mergeTaggedLT (lt : α → α → Bool) (x y : α ⊕ α) : Bool :=
  match x, y with
  | Sum.inl a, Sum.inl b => lt a b
  | Sum.inr a, Sum.inr b => lt a b
  | _, _ => false

@[simp] theorem mergeTaggedLT_inl_inl (lt : α → α → Bool) (a b : α) :
    mergeTaggedLT lt (Sum.inl a) (Sum.inl b) = lt a b := rfl
@[simp] theorem mergeTaggedLT_inr_inr (lt : α → α → Bool) (a b : α) :
    mergeTaggedLT lt (Sum.inr a) (Sum.inr b) = lt a b := rfl
@[simp] theorem mergeTaggedLT_inr_inl (lt : α → α → Bool) (a b : α) :
    mergeTaggedLT lt (Sum.inr a) (Sum.inl b) = false := rfl
@[simp] theorem mergeTaggedLT_inl_inr (lt : α → α → Bool) (a b : α) :
    mergeTaggedLT lt (Sum.inl a) (Sum.inr b) = false := rfl

/-- Forgets the elements tagged `Sum.inr` and un-tags those tagged `Sum.inl`. -/
def untag (x : α ⊕ β) : Option α :=
  match x with
  | Sum.inl a => some a
  | _ => none

@[simp] theorem untag_inl {α : Type u} {β : Type v} (a : α) : @untag α β (Sum.inl a) = some a := rfl
@[simp] theorem untag_inr {α : Type u} {β : Type v} (b : β) : @untag α β (Sum.inr b) = none := rfl

theorem filterMap_untag_inl (as : List α) : ((as.map (Sum.inl (β := α))).filterMap untag) = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.filterMap_cons, untag_inl]
    rw [ih]

theorem filterMap_untag_inr (bs : List α) : ((bs.map (Sum.inr (α := α))).filterMap untag) = ([] : List α) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.filterMap_cons, untag_inr]
    exact ih

/-- [list.ops]/7: stable ([algorithm.stable]): the elements of `*this` keep their
relative order in the merge (and so do those of `x`): tagging the elements of
`*this` with `Sum.inl` and those of `x` with `Sum.inr` and then forgetting the
`Sum.inr` tags recovers `*this`. -/
theorem listMerge_stable_left (lt : α → α → Bool) (as bs : List α) :
    (listMerge (mergeTaggedLT lt) (as.map Sum.inl) (bs.map Sum.inr)).filterMap untag = as := by
  match as, bs with
  | [], bs =>
    unfold listMerge
    simp only [List.map_nil, listMergeCounted]
    exact filterMap_untag_inr bs
  | a :: as, [] =>
    unfold listMerge
    simp only [List.map_nil, List.map_cons, listMergeCounted]
    cases as with
    | nil => simp [untag_inl (β := α)]
    | cons a' as' =>
      simp only [List.map_cons, List.filterMap_cons, untag_inl (β := α)]
      rw [filterMap_untag_inl as']
  | a :: as, b :: bs =>
    rw [List.map_cons, List.map_cons, listMerge_cons_cons, mergeTaggedLT_inr_inl, if_neg (by simp)]
    have ih : (listMerge (mergeTaggedLT lt) (as.map Sum.inl) (Sum.inr b :: bs.map Sum.inr)).filterMap untag
        = as := listMerge_stable_left lt as (b :: bs)
    simp only [List.filterMap_cons, untag_inl (β := α)]
    rw [ih]
  termination_by as.length + bs.length

/-! ## [list.ops]/8 `reverse` -/

/-- [list.ops]/8: `reverse()`: reverses the order of the elements; does not
affect the validity of iterators and references; linear time. -/
def listReverseSpec (α A : Type) : MemberSpec (ListC α A) Unit Unit where
  pre := fun _ _ => True
  effects := fun l _ l' => l' = ⟨l.elems.reverse, l.alloc⟩
  returns := fun _ _ _ r => r = ()
  exspec := .none
  onException := fun _ => .noEffects
  complexity := .linear .size
  cost := fun l _ => Cost.zero

/-- [list.ops]/8: the elements are the same (iterators and references to them
stay valid), in reverse order. -/
theorem listReverse_perm (l : List α) : l.reverse.Perm l := List.reverse_perm l

theorem listReverse_size (l : ListC α A) : (⟨l.elems.reverse, l.alloc⟩ : ListC α A).size = l.size := by
  simp [ListC.size]

/-! ## [list.ops]/9 `sort` -/

/-- Stable insertion sort by `lt`: the tail is sorted first and the head is
then inserted after all elements strictly less than it, so elements that were
originally later and are equivalent stay after it. The first component
counts the comparisons. -/
def listInsertSortedCounted (lt : α → α → Bool) (x : α) : List α → Nat × List α
  | [] => (0, [x])
  | y :: ys =>
    if lt y x then
      let (n, r) := listInsertSortedCounted lt x ys
      (n + 1, y :: r)
    else (1, x :: y :: ys)

/-- Stable insertion sort. -/
def listInsertionSortCounted (lt : α → α → Bool) : List α → Nat × List α
  | [] => (0, [])
  | y :: ys =>
    let (n, r) := listInsertionSortCounted lt ys
    let (m, r') := listInsertSortedCounted lt y r
    (n + m, r')

/-- The sorted list. -/
def listInsertionSort (lt : α → α → Bool) (l : List α) : List α := (listInsertionSortCounted lt l).2

/-- Elements of an insertion are the inserted element or elements of the list. -/
theorem listInsertSorted_mem (lt : α → α → Bool) (x : α) : ∀ {l : List α} (w : α),
    w ∈ (listInsertSortedCounted lt x l).2 ↔ (w = x ∨ w ∈ l) := by
  intro l
  induction l with
  | nil => intro w; simp [listInsertSortedCounted]
  | cons y ys ih =>
    intro w
    unfold listInsertSortedCounted
    split
    · next h =>
      simp only [ih w, List.mem_cons, ← or_assoc]
      rw [show ((w = y) ∨ (w = x)) ↔ ((w = x) ∨ (w = y)) from or_comm]
    · next h =>
      simp only [List.mem_cons]

/-- Equation for a sorted insertion into a non-empty list, with the recursive
result given as an explicit pair. -/
theorem listInsertSortedCounted_cons (lt : α → α → Bool) (x y : α) (ys : List α) (n : Nat) (r : List α)
    (h : listInsertSortedCounted lt x ys = (n, r)) :
    listInsertSortedCounted lt x (y :: ys) =
      if lt y x then (n + 1, y :: r) else (1, x :: y :: ys) := by
  unfold listInsertSortedCounted
  rw [h]

/-- Inserting into a sorted list yields a sorted list. -/
theorem listInsertSorted_sorted (o : StrictWeakOrder α) (x : α) : ∀ {l : List α},
    SortedBy o.lt l → SortedBy o.lt (listInsertSortedCounted o.lt x l).2 := by
  intro l
  induction l with
  | nil =>
    intro _
    simp only [listInsertSortedCounted]
    exact List.Pairwise.cons (fun w hw => nomatch hw) List.Pairwise.nil
  | cons y ys ih =>
    intro hsorted
    have hs := (List.pairwise_cons.1 hsorted).2
    have hle := (List.pairwise_cons.1 hsorted).1
    rcases h : listInsertSortedCounted o.lt x ys with ⟨n, r⟩
    have hr : (listInsertSortedCounted o.lt x ys).2 = r := by rw [h]
    have hm : ∀ w, (w ∈ r ↔ (w = x ∨ w ∈ ys)) := fun w => by
      rw [← hr]; exact listInsertSorted_mem o.lt x w
    have hrec : SortedBy o.lt r := by rw [← hr]; exact ih hs
    show SortedBy o.lt (listInsertSortedCounted o.lt x (y :: ys)).2
    rw [listInsertSortedCounted_cons o.lt x y ys n r h]
    split
    · next hlt =>
      dsimp only
      rw [SortedBy, List.pairwise_cons]
      refine ⟨fun w hw => ?_, hrec⟩
      rw [hm w] at hw
      rcases hw with hw | hw
      · rw [hw]; exact o.asymm y x hlt
      · exact hle w hw
    · next hlt =>
      dsimp only
      rw [SortedBy, List.pairwise_cons]
      refine ⟨fun w hw => ?_, hsorted⟩
      have hwy : o.lt w y = false := by
        rcases List.mem_cons.1 hw with rfl | hw
        · exact o.irrefl _
        · exact hle w hw
      refine Classical.byContradiction (fun hltwx => ?_)
      have hltwx' : o.lt w x = true := by simpa using hltwx
      have : o.lt w y = true := o.lt_of_lt_nlt hltwx' (by simpa using hlt)
      simp [hwy] at this

theorem listInsertionSortCounted_cons (lt : α → α → Bool) (y : α) (ys : List α) (n : Nat) (r : List α)
    (h : listInsertionSortCounted lt ys = (n, r)) :
    listInsertionSortCounted lt (y :: ys) =
      (n + (listInsertSortedCounted lt y r).1, (listInsertSortedCounted lt y r).2) := by
  simp only [listInsertionSortCounted]
  rw [h]

/-- Sortedness of the model of `sort`. -/
theorem listInsertionSort_sorted (o : StrictWeakOrder α) (l : List α) :
    SortedBy o.lt (listInsertionSort o.lt l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons y ys ih =>
    rcases h : listInsertionSortCounted o.lt ys with ⟨n, r⟩
    show SortedBy o.lt (listInsertionSortCounted o.lt (y :: ys)).2
    rw [listInsertionSortCounted_cons _ _ _ _ _ h]
    have hr : (listInsertionSortCounted o.lt ys).2 = r := by rw [h]
    rw [listInsertionSort, hr] at ih
    exact listInsertSorted_sorted o y ih

/-- Arguments of `sort`. -/
structure SortArgs (α : Type) where
  /-- The comparator: `operator<` or `comp`. -/
  comp : StrictWeakOrder α

/-- [list.ops]/9: `sort()` / `sort(comp)`: sorts the list according to
`operator<` or `comp`; if an exception is thrown the order is unspecified;
iterators and references remain valid; approximately N log N comparisons;
stable. The executable model of the effects is the stable insertion sort
above (the complexity clause is a constraint on implementations). -/
def listSortSpec (α A : Type) : MemberSpec (ListC α A) (SortArgs α) Unit where
  pre := fun _ _ => True
  effects := fun l a l' => l' = ⟨listInsertionSort a.comp.lt l.elems, l.alloc⟩
  returns := fun _ _ _ r => r = ()
  exspec := .only [.compare]
  onException := fun _ => .unspecified
  complexity := .nLogN .size
  cost := fun l a => { comps := (listInsertionSortCounted a.comp.lt l.elems).1 }

/-- Insertion preserves the elements up to permutation. -/
theorem listInsertSorted_perm (lt : α → α → Bool) (x : α) : ∀ {l : List α},
    ((listInsertSortedCounted lt x l).2).Perm (x :: l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rcases h : listInsertSortedCounted lt x ys with ⟨n, r⟩
    have hr : (listInsertSortedCounted lt x ys).2 = r := by rw [h]
    rw [hr] at ih
    show (listInsertSortedCounted lt x (y :: ys)).2.Perm (x :: y :: ys)
    rw [listInsertSortedCounted_cons _ _ _ _ _ _ h]
    split
    · dsimp only
      exact List.Perm.trans (List.Perm.cons y ih) (List.perm_middle (a := y) (l₁ := [x]) (l₂ := ys)).symm
    · dsimp only
      exact List.Perm.refl _

/-- [list.ops]/9: sorting does not affect the validity of iterators and
references: the elements are the same, in a permutation. -/
theorem listInsertionSort_perm (lt : α → α → Bool) (l : List α) :
    (listInsertionSort lt l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rcases h : listInsertionSortCounted lt ys with ⟨n, r⟩
    show (listInsertionSortCounted lt (y :: ys)).2.Perm (y :: ys)
    rw [listInsertionSortCounted_cons _ _ _ _ _ h]
    have hr : (listInsertionSortCounted lt ys).2 = r := by rw [h]
    rw [listInsertionSort, hr] at ih
    exact List.Perm.trans (listInsertSorted_perm lt y) (List.Perm.cons y ih)

/-- The tags (original positions) of a sorted list are a permutation of the
tags of the original list. -/
theorem listInsertionSort_map_fst (lt : α → α → Bool) (l : List (Nat × α)) :
    ((listInsertionSort (fun (_, x) (_, y) => lt x y) l).map Prod.fst).Perm (l.map Prod.fst) :=
  (listInsertionSort_perm _ l).map _

/-- "In original order or strictly increasing" for tagged elements. -/
def taggedOrder (o : StrictWeakOrder α) (p q : Nat × α) : Prop := p.1 < q.1 ∨ o.lt p.2 q.2 = true

@[simp] theorem taggedOrder_apply (o : StrictWeakOrder α) (i j : Nat) (x y : α) :
    taggedOrder o (i, x) (j, y) = (i < j ∨ o.lt x y = true) := rfl

/-- The comparison on tagged elements: compare the payloads only. -/
def tagLT (lt : α → α → Bool) (p q : Nat × α) : Bool := lt p.2 q.2

@[simp] theorem tagLT_apply (lt : α → α → Bool) (i j : Nat) (x y : α) :
    tagLT lt (i, x) (j, y) = lt x y := rfl

/-- Inserting `(i, x)` into a list of elements all tagged after `i` keeps the
pairs well ordered: each pair is in original order or strictly increasing. -/
theorem listInsertSorted_pairwise (o : StrictWeakOrder α) (i : Nat) (x : α) :
    ∀ {L : List (Nat × α)}, List.Pairwise (taggedOrder o) L →
      (∀ p ∈ L, i < p.1) →
      List.Pairwise (taggedOrder o) (listInsertSortedCounted (tagLT o.lt) (i, x) L).2 := by
  intro L
  induction L with
  | nil =>
    intro _ _
    simp only [listInsertSortedCounted]
    exact List.Pairwise.cons (fun q hq => nomatch hq) List.Pairwise.nil
  | cons p ys ih =>
    obtain ⟨j, y⟩ := p
    intro hp hm
    have hm' : ∀ q ∈ ys, i < q.1 := fun q hpp => hm q (List.mem_cons_of_mem _ hpp)
    have hp' := (List.pairwise_cons.1 hp).2
    rcases h : listInsertSortedCounted (tagLT o.lt) (i, x) ys with ⟨n, r⟩
    have hr : (listInsertSortedCounted (tagLT o.lt) (i, x) ys).2 = r := by rw [h]
    have hmem : ∀ q, (q ∈ r ↔ (q = (i, x) ∨ q ∈ ys)) := fun q => by
      rw [← hr]; exact listInsertSorted_mem _ _ q
    show List.Pairwise _ (listInsertSortedCounted (tagLT o.lt) (i, x) ((j, y) :: ys)).2
    rw [listInsertSortedCounted_cons _ _ _ _ _ _ h, tagLT_apply]
    split
    · next hlt =>
      dsimp only
      refine List.Pairwise.cons (fun q hq => ?_) ?_
      · rw [hmem q] at hq
        rcases hq with hq | hq
        · rw [hq]; exact Or.inr hlt
        · exact (List.pairwise_cons.1 hp).1 q hq
      · rw [← hr]
        exact ih hp' hm'
    · next hlt =>
      dsimp only
      refine List.Pairwise.cons (fun q hq => ?_) hp
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq]; exact Or.inl (hm (j, y) (by simp))
      · exact Or.inl (hm' q hq)

/-- [list.ops]/9: stable ([algorithm.stable]) for a strictly tagged input
(tags increasing along the list, as for `zip (range n) l`): every pair of
elements of the result is in original order or strictly increasing, so
equivalent elements keep their relative order. -/
theorem listInsertionSort_stable (o : StrictWeakOrder α) : ∀ {l : List (Nat × α)},
    List.Pairwise (fun (i : Nat × α) (j : Nat × α) => i.1 < j.1) l →
    List.Pairwise (taggedOrder o) (listInsertionSort (tagLT o.lt) l) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons p xs ih =>
    obtain ⟨i, x⟩ := p
    intro htag
    have htail := ih (List.pairwise_cons.1 htag).2
    have hmem : ∀ q ∈ listInsertionSort (tagLT o.lt) xs, i < q.1 := by
      intro q hq
      have h := (listInsertionSort_perm _ xs).mem_iff.1 hq
      exact (List.pairwise_cons.1 htag).1 q h
    show List.Pairwise _ (listInsertionSortCounted (tagLT o.lt) ((i, x) :: xs)).2
    rw [listInsertionSort] at htail hmem
    exact listInsertSorted_pairwise o i x htail hmem

/-! ## [list.erasure] Erasure -/

/-- [list.erasure]/1: `erase(c, value)` is equivalent to
`erase_if(c, [&](const auto& elem) { return elem == value; })`. -/
def listErase [DecidableEq α] (c : ListC α A) (value : α) : SizeType × ListC α A :=
  (c.size - (listRemove (fun e => decide (e = value)) c.elems).length,
   ⟨listRemove (fun e => decide (e = value)) c.elems, c.alloc⟩)

/-- [list.erasure]/2: `erase_if(c, pred)` is equivalent to `return c.remove_if(pred)`. -/
def listEraseIf (c : ListC α A) (pred : α → Bool) : SizeType × ListC α A :=
  (c.size - (listRemove pred c.elems).length, ⟨listRemove pred c.elems, c.alloc⟩)

/-- [list.erasure]/1: `erase` is `erase_if` with the equality predicate. -/
theorem listErase_eq_eraseIf [DecidableEq α] (c : ListC α A) (value : α) :
    listErase c value = listEraseIf c (fun e => decide (e = value)) := rfl

/-- [list.erasure]/1–2: the count returned is the number of elements erased
and the elements left are exactly those for which the predicate is false. -/
theorem listEraseIf_count (c : ListC α A) (pred : α → Bool) :
    (listEraseIf c pred).1 + (listEraseIf c pred).2.size = c.size := by
  have h := listRemove_count pred c.elems
  have hle : (listRemove pred c.elems).length ≤ c.elems.length := by omega
  simp only [listEraseIf, ListC.size]
  rw [Nat.sub_add_cancel hle]

theorem listEraseIf_keep (c : ListC α A) (pred : α → Bool) (y : α) :
    y ∈ (listEraseIf c pred).2.elems ↔ (y ∈ c.elems ∧ pred y = false) := listRemove_mem pred c.elems y

end CppStd.Containers.Part05
