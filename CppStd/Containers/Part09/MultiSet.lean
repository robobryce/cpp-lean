import CppStd.Core
import CppStd.Containers.Part09.Common
import CppStd.Containers.Part09.Flat
import CppStd.Containers.Part09.Modifiers
import CppStd.Containers.Part09.Overview

/-!
# `flat_multiset`: overview ([flat.multiset.overview]) and modifiers ([flat.multiset.modifiers])

The overview paragraphs are formalized as for `flat_set` in
`CppStd.Containers.Part09.Overview`, with the `a_uniq` operations replaced by
the `a_eq` operations: equivalent keys are kept (`FlatKeys.insertMulti`,
`EquivalentKeyInterface`, `insertRangeMulti_count`), the invariant is sortedness
alone, `sorted_equivalent_t` requires only sortedness, and the `replace`
precondition is sortedness.

The modifiers add the `emplace` effects (`upper_bound` then insert; returns an
iterator to the inserted element), the `insert(first, last)` effects (append,
sort the new elements, merge; the count of each key is the sum of the counts),
the `sorted_equivalent_t` overload (merge only, linear in the size after the
operation), the "may allocate memory" remark (`mergeRequiresBuffer`) and the
`noexcept` condition of `swap`.
-/

namespace CppStd.Containers.Part09

/-! ## Multiplicity of a key -/

/-- The number of elements of `l` satisfying `p`. -/
def occ {α : Type} (p : α → Bool) (l : List α) : Nat := (l.filter p).length

theorem occ_cons {α : Type} {p : α → Bool} {x : α} {l : List α} :
    occ p (x :: l) = (if p x then 1 else 0) + occ p l := by
  simp only [occ, List.filter_cons]
  cases p x <;> simp <;> omega

/-- Multiplicities add over a merge. -/
theorem occ_merge {α : Type} (p : α → Bool) (lt : α → α → Bool) : ∀ (a b : List α),
    occ p (merge lt a b).1 = occ p a + occ p b := by
  intro a
  induction a with
  | nil => intro b; simp [merge, occ]
  | cons a as ih =>
    intro b
    induction b with
    | nil => simp [merge, occ]
    | cons b bs ihb =>
      rw [merge]
      by_cases h : lt b a = true
      · rw [ite_eq_left h]; simp only [mergeStep]
        simp only [ihb, occ_cons]
        cases p b <;> simp [occ] <;> omega
      · rw [ite_eq_right h]; simp only [mergeStep]
        simp only [ih (b :: bs), occ_cons]
        cases p a <;> simp [occ] <;> omega

/-- Multiplicities add over `take` and `drop`. -/
theorem occ_take_add_drop {α : Type} (p : α → Bool) : ∀ (l : List α) (n : Nat),
    occ p (l.take n) + occ p (l.drop n) = occ p l := by
  intro l
  induction l with
  | nil => intro n; simp [occ]
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp [occ]
    | succ n =>
      rw [List.take_succ_cons, List.drop_succ_cons, occ_cons, occ_cons, ← ih n]
      cases p a <;> simp [occ] <;> omega

/-- Merge sort preserves multiplicities. -/
theorem occ_mergeSort {α : Type} (p : α → Bool) (lt : α → α → Bool) : ∀ (f : Nat) (l : List α),
    occ p (mergeSort lt f l).1 = occ p l := by
  intro f
  induction f with
  | zero => intro l; rfl
  | succ f ih =>
    intro l
    rw [mergeSort]
    split
    · rfl
    · simp only [addCost]
      rw [occ_merge, ih, ih, occ_take_add_drop]

/-- The adaptor's sort preserves multiplicities. -/
theorem occ_sortChecked {α : Type} (p : α → Bool) (lt : α → α → Bool) (l : List α) :
    occ p (sortChecked lt l).1 = occ p l := by
  unfold sortChecked
  split
  · rfl
  · simp only [addCost, sort]
    exact occ_mergeSort p lt l.length l

/-- Inserting an element satisfying `p` raises its multiplicity by one. -/
theorem occ_insertAt {α : Type} {p : α → Bool} {x : α} (hp : p x = true) : ∀ (k : Nat) (l : List α),
    occ p (insertAt x k l) = occ p l + 1 := by
  intro k
  induction k with
  | zero =>
    intro l
    simp only [insertAt, occ_cons, hp, reduceIte]
    omega
  | succ k ih =>
    intro l
    cases l with
    | nil => simp [insertAt, occ, hp]
    | cons a l =>
      rw [insertAt, occ_cons, occ_cons, ih l]
      cases p a <;> simp [occ] <;> omega

/-! ## The `a_eq` operations ([flat.multiset.overview]/1,/3) -/

/-- `insert(x)` / `emplace(...)` for `flat_multiset`
([flat.multiset.modifiers] `emplace`, [associative.reqmts] `a_eq.insert`): the
element `t` is inserted after all elements equivalent to it, at
`upper_bound(c, t, compare)`, and an iterator to it is returned (no `bool`:
`a_eq.insert` returns `iterator`). -/
def FlatKeys.insertMulti {Key : Type} (c : FlatKeys Key) (x : Key) : WithCost (FlatKeys Key × Nat) :=
  let k := (c.upperBound x).1
  ((⟨insertAt x k c.keys, c.comp⟩, k), (c.upperBound x).2 + k + 1)

theorem upperBound_le_size {Key : Type} (c : FlatKeys Key) (x : Key) : (c.upperBound x).1 ≤ c.size := by
  simp only [FlatKeys.upperBound, FlatKeys.size, upperBound]
  exact (firstTrue_bounds _ _ 0 c.keys.length (Nat.zero_le _)).2

/-- The returned iterator points to the inserted element
([flat.multiset.modifiers] `emplace` Returns). -/
theorem insertMulti_returns {Key : Type} (c : FlatKeys Key) (x : Key) :
    ((c.insertMulti x).1).1.keys[((c.insertMulti x).1).2]? = some x := by
  simp only [FlatKeys.insertMulti]
  exact insertAt_getElem? x _ _ (upperBound_le_size c x)

theorem insertMulti_size {Key : Type} (c : FlatKeys Key) (x : Key) :
    ((c.insertMulti x).1).1.size = c.size + 1 := by
  simp only [FlatKeys.insertMulti, FlatKeys.size]
  exact insertAt_length x _ _

/-- The inserted element comes after every element not greater than it: all
elements equivalent to `x` (and every element less than `x`) precede the
insertion point `upper_bound(c, x, compare)`. -/
theorem insertMulti_afterEquiv {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) (x : Key) :
    ∀ i (hi : i < ((c.insertMulti x).1).2), atOff c.keys (c.comp x) i = false := by
  intro i hi
  simp only [FlatKeys.insertMulti] at hi
  rw [atOff_in_range (Nat.lt_of_lt_of_le hi (upperBound_le_size c x))]
  exact (upperBound_spec' S h x).2.1 i hi _

/-- The result is sorted: the invariant is kept (equivalent keys are allowed,
so this is the whole invariant of `flat_multiset`). -/
theorem insertMulti_sorted {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) (x : Key) : SortedLe c.comp ((c.insertMulti x).1).1.keys := by
  obtain ⟨hu1, hu2, hu3⟩ := upperBound_spec' S h x
  simp only [FlatKeys.insertMulti]
  exact insertAt_sortedLe S h hu1 (fun i hi => hu2 i hi (Nat.lt_of_lt_of_le hi hu1))
    (fun i hi hi' => hu3 i hi hi')

/-- `a_eq`: inserting an element equivalent to stored ones adds a copy: the
count of `x` grows by one ([flat.multiset.overview]/1,/3). -/
theorem insertMulti_count {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) (x : Key) :
    (((c.insertMulti x).1).1.count x).1 = (c.count x).1 + 1 := by
  have h' : SortedLe c.comp (insertAt x (c.upperBound x).1 c.keys) := insertMulti_sorted S h x
  simp only [FlatKeys.insertMulti]
  rw [count_spec S h x,
    count_spec (c := (⟨insertAt x (c.upperBound x).1 c.keys, c.comp⟩ : FlatKeys Key)) S h' x]
  exact occ_insertAt (p := fun k => Equiv.decide c.comp k x) (Equiv.decide_eq_true_iff.2 (S.equiv_refl x)) _ _

/-- Single-element insertion is linear in the size (a logarithmic search plus
the shift of the suffix), as required by [flat.multiset.overview]/2. -/
theorem insertMulti_linear {Key : Type} (x : Key) :
    Linear (fun c : FlatKeys Key => c.size) (fun c => (c.insertMulti x).2) := by
  obtain ⟨d, hd⟩ := upperBound_logN' (Key := Key) x
  refine ⟨d + 2, fun c => ?_⟩
  have h1 := hd c
  have h2 : Nat.log2 c.size ≤ c.size := Nat.log2_le_self c.size
  have h3 := upperBound_le_size c x
  have h4 : d * (Nat.log2 c.size + 1) ≤ d * (c.size + 1) :=
    Nat.mul_le_mul_left d (Nat.add_le_add h2 (Nat.le_refl 1))
  have h5 : d * (c.size + 1) = d * c.size + d := by rw [Nat.mul_add, Nat.mul_one]
  simp only [FlatKeys.insertMulti, FlatKeys.size] at h1 h2 h3 h4 h5 ⊢
  rw [Nat.add_mul]
  omega

/-- `flat_multiset` supports the `a_eq` operations and not the `a_uniq`
operations: insertion never reports a duplicate, it adds a copy, and `count`
is the number of equivalent elements. -/
structure EquivalentKeyInterface (Key : Type) (c : FlatKeys Key) : Prop where
  /-- `insert(x)` returns an iterator to the inserted copy, after all
  equivalent elements ([associative.reqmts] `a_eq.insert`). -/
  insert_returns : ∀ x : Key, ((c.insertMulti x).1).1.keys[((c.insertMulti x).1).2]? = some x
  /-- Inserting adds a copy: `count(x)` grows by one. -/
  insert_adds_copy : ∀ (S : StrictWeakOrder c.comp), SortedLe c.comp c.keys → ∀ x : Key,
    (((c.insertMulti x).1).1.count x).1 = (c.count x).1 + 1
  /-- `count(x)` is the number of elements with a key equivalent to `x`
  ([flat.multiset.overview]/3). -/
  count_is_multiplicity : ∀ (S : StrictWeakOrder c.comp), SortedLe c.comp c.keys → ∀ x : Key,
    (c.count x).1 = occ (fun k => Equiv.decide c.comp k x) c.keys
  /-- Equivalent keys are supported: a multiset with two copies of a key is a
  valid `flat_multimap`-style state with `count = 2`
  ([flat.multiset.overview]/1). -/
  duplicates_allowed : ∀ (lt : Key → Key → Bool) (S : StrictWeakOrder lt) (a b : Key),
    lt a b = true → MultiSetInvariant ⟨[a, a, b], lt⟩

theorem flatKeys_equivalentKeyInterface (Key : Type) (c : FlatKeys Key) : EquivalentKeyInterface Key c :=
  ⟨fun x => insertMulti_returns c x, fun S h x => insertMulti_count S h x, fun S h x => count_spec S h x,
    fun lt S a b hab => multisetInvariant_of_sortedDuplicates lt S a b hab |>.1⟩

/-! ## Paragraph 4: which operations are described -/

/-- Members of `flat_multiset` that are fully described by the general
requirement sections and are therefore only declared, not described, in the
definition ([flat.multiset.overview]/4). -/
def flatMultiSetUndescribedOps : List String := flatSetUndescribedOps

/-- The operations described in [flat.multiset.cons], [flat.multiset.modifiers]
and [flat.multiset.erasure], each with the reason it is described. -/
def flatMultiSetDescribedOps : List (String × DescriptionReason) :=
  [("flat_multiset(KeyContainer, Compare)", .additionalSemantics),
    ("flat_multiset(sorted_equivalent_t, KeyContainer, Compare)", .notDescribedElsewhere),
    ("flat_multiset(InputIterator, InputIterator, Compare)", .additionalSemantics),
    ("flat_multiset(sorted_equivalent_t, InputIterator, InputIterator, Compare)", .notDescribedElsewhere),
    ("flat_multiset(initializer_list, Compare)", .additionalSemantics),
    ("flat_multiset(sorted_equivalent_t, initializer_list, Compare)", .notDescribedElsewhere),
    ("emplace(Args&&...)", .additionalSemantics),
    ("insert(InputIterator, InputIterator)", .additionalSemantics),
    ("insert(sorted_equivalent_t, InputIterator, InputIterator)", .notDescribedElsewhere),
    ("insert_range(R&&)", .additionalSemantics),
    ("insert_range(sorted_equivalent_t, R&&)", .notDescribedElsewhere),
    ("swap", .additionalSemantics),
    ("extract", .notDescribedElsewhere),
    ("replace", .notDescribedElsewhere),
    ("erase_if", .additionalSemantics)]

/-- The general operations for `flat_multiset`: the ones refined by additional
semantics, followed by the undescribed members. -/
def flatMultiSetGenericOps : List String :=
  ["flat_multiset(KeyContainer, Compare)", "flat_multiset(InputIterator, InputIterator, Compare)",
    "flat_multiset(initializer_list, Compare)", "emplace(Args&&...)",
    "insert(InputIterator, InputIterator)", "insert_range(R&&)", "swap", "erase_if"] ++
    flatMultiSetUndescribedOps

/-- Every member of the synopsis ([flat.multiset.defn]). -/
def flatMultiSetSynopsisOps : List String :=
  flatMultiSetDescribedOps.map Prod.fst ++ flatMultiSetUndescribedOps

theorem flatMultiSet_descriptionIndex :
    DescriptionIndex flatMultiSetDescribedOps flatMultiSetGenericOps flatMultiSetSynopsisOps
      flatMultiSetUndescribedOps := by
  refine ⟨all_not_mem (xs := _) (ys := flatMultiSetGenericOps) (by decide),
    all_mem (xs := _) (ys := flatMultiSetGenericOps) (by decide), ?_,
    all_mem (xs := flatMultiSetUndescribedOps) (ys := flatMultiSetGenericOps) (by decide),
    all_not_mem (xs := flatMultiSetUndescribedOps) (ys := flatMultiSetDescribedOps.map Prod.fst)
      (by decide),
    all_or_mem (xs := flatMultiSetGenericOps) (ys := flatMultiSetDescribedOps.map Prod.fst)
      (zs := flatMultiSetUndescribedOps) (by decide),
    all_or_mem (xs := flatMultiSetSynopsisOps) (ys := flatMultiSetDescribedOps.map Prod.fst)
      (zs := flatMultiSetUndescribedOps) (by decide)⟩
  decide

/-! ## `insert(sorted_equivalent_t, first, last)` / `insert_range(sorted_equivalent_t, rg)` -/

/-- The `sorted_equivalent_t` overload: the new elements are already sorted,
so only the merge is performed ([flat.multiset.modifiers]). -/
def FlatKeys.insertRangeMultiSorted {Key : Type} (c : FlatKeys Key) (l : List Key) :
    WithCost (FlatKeys Key) :=
  let m := merge c.comp c.keys l
  ((⟨m.1, c.comp⟩ : FlatKeys Key), m.2)

/-- Effects: equivalent to `insert(first, last)` for a sorted range. -/
theorem insertRangeSortedMulti_eq_insertRangeMulti {Key : Type} {c : FlatKeys Key}
    (S : StrictWeakOrder c.comp) {l : List Key} (hl : SortedLe c.comp l) :
    (c.insertRangeMultiSorted l).1 = (c.insertRangeMulti l).1 := by
  simp only [FlatKeys.insertRangeMultiSorted, FlatKeys.insertRangeMulti]
  rw [sortChecked_of_sorted S hl]

/-- Complexity: linear in `N`, where `N` is `size()` after the operation
([flat.multiset.modifiers]). -/
theorem insertRangeSortedMulti_linearInAfter {Key : Type} :
    Linear (fun p : {p : FlatKeys Key × List Key // SortedLe p.1.comp p.2} =>
        (p.1.1.insertRangeMultiSorted p.1.2).1.size)
      (fun p => (p.1.1.insertRangeMultiSorted p.1.2).2) := by
  refine ⟨1, fun p => ?_⟩
  obtain ⟨⟨c, l⟩, hl⟩ := p
  simp only [FlatKeys.insertRangeMultiSorted, FlatKeys.size]
  have h := merge_cost (lt := c.comp) c.keys l
  rw [merge_length (lt := c.comp) c.keys l, Nat.one_mul]
  omega

/-- The invariant is kept. -/
theorem insertRangeMultiSorted_invariant {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) {l : List Key} (hl : SortedLe c.comp l) :
    MultiSetInvariant (c.insertRangeMultiSorted l).1 := merge_sorted S h hl

/-! ## Paragraphs 5 and 6: the invariant and its restoration -/

/-- `replace(cont &&)` for `flat_multiset`: the precondition is only that the
elements of `cont` are sorted with respect to `compare` ([flat.multiset.modifiers]
`replace` Expects); the effect is `c = std::move(cont)`. -/
def FlatKeys.replaceMulti {Key : Type} (c : FlatKeys Key) (cont : List Key)
    (hs : SortedLe c.comp cont) : FlatKeys Key := ⟨cont, c.comp⟩

theorem replaceMulti_spec {Key : Type} (c : FlatKeys Key) (cont : List Key)
    (hs : SortedLe c.comp cont) :
    ((c.replaceMulti cont hs).keys = cont ∧ (c.replaceMulti cont hs).comp = c.comp) ∧
      MultiSetInvariant (c.replaceMulti cont hs) := ⟨⟨rfl, rfl⟩, hs⟩

/-- Every modelled member function of `flat_multiset` restores the invariant
of its argument ([flat.multiset.overview]/5,/6). -/
structure MultiSetInvariantRestoration (Key : Type) (c : FlatKeys Key) : Prop where
  /-- The invariant: the keys are sorted with respect to the comparison object. -/
  invariant : MultiSetInvariant c
  /-- `insert(x)` / `emplace(...)`. -/
  insertMulti : ∀ x : Key, MultiSetInvariant ((c.insertMulti x).1).1
  /-- `insert(first, last)` / `insert_range`. -/
  insertRangeMulti : ∀ l : List Key, MultiSetInvariant (c.insertRangeMulti l).1
  /-- `insert(sorted_equivalent_t, first, last)`. -/
  insertRangeMultiSorted : ∀ l : List Key, SortedLe c.comp l →
    MultiSetInvariant (c.insertRangeMultiSorted l).1
  /-- `erase(position)`. -/
  eraseAt : ∀ i : Nat, MultiSetInvariant (c.eraseAt i).1
  /-- `erase(x)`. -/
  eraseKey : ∀ x : Key, MultiSetInvariant ((c.eraseKey x).1).1
  /-- `replace(cont)`. -/
  replaceMulti : ∀ (cont : List Key) (hs : SortedLe c.comp cont), MultiSetInvariant (c.replaceMulti cont hs)
  /-- `swap(y)`. -/
  swap : ∀ y : FlatKeys Key, MultiSetInvariant y → MultiSetInvariant (c.swap y).1 ∧ MultiSetInvariant (c.swap y).2
  /-- `extract()`: the emptied `*this` meets the invariant. -/
  extract : MultiSetInvariant (c.extract).2
  /-- The move constructor: both arguments are left meeting the invariant; the
  moved-from object is emptied ([flat.multiset.overview]/6). -/
  move : MultiSetInvariant (c.moveCtor).1 ∧ MultiSetInvariant (c.moveCtor).2 ∧ (c.moveCtor).2.size = 0
  /-- `erase_if`. -/
  eraseIf : ∀ p : Key → Bool, MultiSetInvariant ⟨(eraseIf p c.keys).1, c.comp⟩

theorem flatKeys_multiSetInvariantRestoration {Key : Type} (c : FlatKeys Key)
    (S : StrictWeakOrder c.comp) (h : MultiSetInvariant c) : MultiSetInvariantRestoration Key c := by
  refine ⟨h, fun x => insertMulti_sorted S h x, fun l => insertRangeMulti_invariant S h l,
    fun l hl => ?_, fun i => eraseAt_sortedLe h i, fun x => eraseKey_sorted h x,
    fun cont hs => replaceMulti_spec c cont hs |>.2, fun y hy => ⟨hy, h⟩, SortedLe.nil,
    ⟨h, SortedLe.nil, rfl⟩, fun p => multiSetInvariant_eraseIf p h⟩
  exact merge_sorted S h hl

/-! ## Paragraph 9: undefined behaviour for an unsorted `sorted_equivalent_t` range -/

/-- The behaviour of calling a member function taking a `sorted_equivalent_t`
argument with the range `l`: undefined unless `l` is sorted with respect to
`key_comp()` ([flat.multiset.overview]/9). -/
def sortedEquivalentBehavior (lt : Key → Key → Bool) (l : List Key) : BehaviorClass :=
  if (isSorted lt l).1 then BehaviorClass.defined else BehaviorClass.undefined

theorem sortedEquivalentBehavior_eq {Key : Type} (lt : Key → Key → Bool) (S : StrictWeakOrder lt)
    (l : List Key) : sortedEquivalentBehavior lt l = BehaviorClass.defined ↔ SortedLe lt l := by
  by_cases hs : SortedLe lt l
  · rw [sortedEquivalentBehavior, ite_eq_left ((isSorted_eq_true_iff S l).2 hs)]
    exact ⟨fun _ => hs, fun _ => rfl⟩
  · rw [sortedEquivalentBehavior, ite_eq_right (fun h => hs ((isSorted_eq_true_iff S l).1 h))]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h hs⟩

#guard sortedEquivalentBehavior (fun a b : Nat => a < b) [1, 2, 2, 3] = BehaviorClass.defined
#guard sortedEquivalentBehavior (fun a b : Nat => a < b) [2, 1] = BehaviorClass.undefined

/-! ## `emplace` ([flat.multiset.modifiers]/1–3) -/

/-- Constraints of `emplace(Args&&...)`: `is_constructible_v<value_type, Args...>`
is `true` ([flat.multiset.modifiers]/1): the arguments construct a
`value_type`. -/
structure EmplaceConstructible (Key Args : Type) where
  /-- The construction `value_type(std::forward<Args>(args)...)`. -/
  construct : Args → Key

/-- Effects ([flat.multiset.modifiers]/2): `t` is the constructed element;
`it = upper_bound(c, t, compare)`; `c.insert(it, std::move(t))`. -/
def FlatKeys.emplaceMulti {Key Args : Type} (ec : EmplaceConstructible Key Args) (args : Args)
    (c : FlatKeys Key) : WithCost (FlatKeys Key × Nat) := c.insertMulti (ec.construct args)

theorem emplaceMulti_effect {Key Args : Type} (ec : EmplaceConstructible Key Args) (args : Args)
    (c : FlatKeys Key) :
    ((c.emplaceMulti ec args).1).1 = ⟨insertAt (ec.construct args) (c.upperBound (ec.construct args)).1 c.keys, c.comp⟩ ∧
      ((c.emplaceMulti ec args).1).2 = (c.upperBound (ec.construct args)).1 := ⟨rfl, rfl⟩

/-- Returns: an iterator that points to the inserted element
([flat.multiset.modifiers]/3). -/
theorem emplaceMulti_returns {Key Args : Type} (ec : EmplaceConstructible Key Args) (args : Args)
    (c : FlatKeys Key) :
    ((c.emplaceMulti ec args).1).1.keys[((c.emplaceMulti ec args).1).2]? = some (ec.construct args) :=
  insertMulti_returns c _

/-- The `emplace` of a transparent-key style overload (`insert(K&& x)` is not
in the `flat_multiset` synopsis; `emplace` plays its role for the `a_eq`
operations). -/
theorem emplaceMulti_count {Key Args : Type} (ec : EmplaceConstructible Key Args) (args : Args)
    {c : FlatKeys Key} (S : StrictWeakOrder c.comp) (h : SortedLe c.comp c.keys) :
    (((c.emplaceMulti ec args).1).1.count (ec.construct args)).1 = (c.count (ec.construct args)).1 + 1 :=
  insertMulti_count S h _

/-! ## `insert(first, last)` and `insert_range` ([flat.multiset.modifiers]) -/

/-- `c.insert(c.end(), e)`: append one element at the end (the inner call of
the "as if by" code block). -/
def FlatKeys.insertAtEnd {Key : Type} (c : FlatKeys Key) (e : Key) : FlatKeys Key :=
  ⟨c.keys ++ [e], c.comp⟩

/-- Appending each element of `l` at the end, in order, yields `c.keys ++ l`
(the loop `for_each(rg, [&](e) { c.insert(c.end(), e); })`). -/
theorem insertAtEnd_foldl {Key : Type} : ∀ (l : List Key) (c : FlatKeys Key),
    (l.foldl (fun acc e => acc.insertAtEnd e) c).keys = c.keys ++ l := by
  intro l
  induction l with
  | nil => intro c; simp
  | cons e l ih =>
    intro c
    rw [List.foldl_cons, ih _]
    simp [FlatKeys.insertAtEnd, List.append_assoc]

/-- Effects ([flat.multiset.modifiers] `insert(first, last)` / `insert_range`):
first the new elements are appended, then the newly inserted range (the last
`M` elements) is sorted, and the result is merged with the sorted
pre-existing range. The model's `insertRangeMulti` is exactly that. -/
theorem insertRangeMulti_asIf {Key : Type} (c : FlatKeys Key) (l : List Key) :
    ((c.insertRangeMulti l).1).keys =
        (merge c.comp ((c.keys ++ l).take c.size)
          (sortChecked c.comp ((c.keys ++ l).drop c.size)).1).1 ∧
      (c.keys ++ l).drop c.size = l ∧ (c.keys ++ l).take c.size = c.keys := by
  simp only [FlatKeys.insertRangeMulti, FlatKeys.size, List.drop_append_length, List.take_append_length]
  refine ⟨?_, ?_, ?_⟩ <;> trivial

/-- The size after `insert(first, last)` is `N + M`. -/
theorem insertRangeMulti_length {Key : Type} (c : FlatKeys Key) (l : List Key) :
    ((c.insertRangeMulti l).1).size = c.size + l.length := by
  simp only [FlatKeys.insertRangeMulti, FlatKeys.size]
  rw [merge_length, sortChecked_length]

/-- Effects for equal keys: the count of every key after the operation is the
sum of its counts in the set and in the range ([flat.multiset.overview]/3,
[flat.multiset.modifiers] `insert(first, last)`). -/
theorem insertRangeMulti_count {Key : Type} {c : FlatKeys Key} (S : StrictWeakOrder c.comp)
    (h : SortedLe c.comp c.keys) (l : List Key) (x : Key) :
    ((c.insertRangeMulti l).1.count x).1 = (c.count x).1 + occ (fun k => Equiv.decide c.comp k x) l := by
  have h' : SortedLe c.comp (merge c.comp c.keys (sortChecked c.comp l).1).1 :=
    insertRangeMulti_invariant S h l
  simp only [FlatKeys.insertRangeMulti]
  rw [count_spec S h x,
    count_spec (c := (⟨(merge c.comp c.keys (sortChecked c.comp l).1).1, c.comp⟩ : FlatKeys Key)) S h' x]
  simp only
  change occ (fun k => Equiv.decide c.comp k x) (merge c.comp c.keys (sortChecked c.comp l).1).1 = _
  rw [occ_merge, occ_sortChecked]; rfl

/-! ## The allocation remark -/

/-- The storage of the underlying container: the elements and the capacity
the implementation has reserved. The reserved capacity is an implementation
choice. -/
structure Storage (α : Type) where
  /-- The elements. -/
  elems : List α
  /-- The reserved capacity, in elements. -/
  capacity : Nat
  deriving Repr

/-- A merge of `N` pre-existing elements with `M` new ones into a destination
of the given capacity allocates memory when the destination cannot hold
`N + M` elements. -/
def mergeAllocates {α : Type} (s : Storage α) (m : Nat) : Bool := decide (s.elems.length + m > s.capacity)

/-- "Since this operation performs an in-place merge, it may allocate memory"
([flat.multiset.modifiers] `insert(first, last)` and `insert_range` Remarks):
the merge produces all `N + M` elements at once, so whether memory is
allocated depends on the reserved capacity. -/
theorem mergeRequiresBuffer {Key : Type} (c : FlatKeys Key) (l : List Key) (cap : Nat) :
    mergeAllocates (⟨c.keys, cap⟩ : Storage Key) l.length = decide (c.size + l.length > cap) := rfl

/-- When the container is full (`capacity == size()`) and the range is not
  empty, the merge allocates memory. -/
theorem mergeAllocates_full {Key : Type} (c : FlatKeys Key) (l : List Key) (hl : 0 < l.length) :
    mergeAllocates (⟨c.keys, c.size⟩ : Storage Key) l.length = true := by
  simp only [mergeAllocates, FlatKeys.size]
  exact decide_eq_true (by omega)

/-- When the reserved capacity holds `N + M` elements, no memory is allocated:
  the merge may, but need not, allocate. -/
theorem mergeNoAllocation {Key : Type} (c : FlatKeys Key) (l : List Key) :
    mergeAllocates (⟨c.keys, c.size + l.length⟩ : Storage Key) l.length = false := by
  simp [mergeAllocates, FlatKeys.size]

/-- The intermediate container holds all `N + M` elements before the merge
emits them: the merge of the sorted pre-existing range with the sorted new
range has length `N + M`. -/
theorem insertRangeMulti_intermediate {Key : Type} (c : FlatKeys Key) (l : List Key) :
    (merge c.comp c.keys (sortChecked c.comp l).1).1.length = c.size + l.length := by
  rw [merge_length, sortChecked_length]; rfl

/-! ## `swap`, `extract` ([flat.multiset.modifiers]) -/

/-- `noexcept(is_nothrow_swappable_v<container_type> && is_nothrow_swappable_v<key_compare>)`:
`swap` exits via an exception exactly when one of the two underlying swaps
does. -/
def swapExitsViaException (containerThrows compareThrows : Bool) : Bool :=
  containerThrows || compareThrows

theorem swap_noexcept_iff (containerThrows compareThrows : Bool) :
    ¬ swapExitsViaException containerThrows compareThrows = true ↔
      containerThrows = false ∧ compareThrows = false := by
  simp [swapExitsViaException]

/-- In the model neither the container nor the comparison object throws, so
`swap` is `noexcept` ([flat.multiset.modifiers] `swap`). -/
theorem swap_model_noexcept : swapExitsViaException false false = false := rfl

/-- `extract() &&`: `*this` is emptied, even if the function exits via an
exception, and `std::move(c)` is returned
([flat.multiset.modifiers] `extract`). -/
theorem extract_ensures {Key : Type} (c : FlatKeys Key) :
    (c.extract).2.keys = [] ∧ (c.extract).1 = c.keys ∧ MultiSetInvariant (c.extract).2 :=
  ⟨rfl, rfl, SortedLe.nil⟩

/-! ## Paragraphs 7, 8 and 10 of the overview, for `flat_multiset` -/


/-- The overview requirements of `flat_multiset`, each discharged for the
model ([flat.multiset.overview]/1–3, 5–10). -/
structure FlatMultiSetOverviewSpec (Key : Type) (c : FlatKeys Key) : Prop where
  /-- Iterators model `random_access_iterator` ([flat.multiset.overview]/1). -/
  randomAccess : RandomAccessLaws Key c.keys (offsetOps c.keys)
  /-- Equivalent keys are supported and retrieved fast: logarithmic `find`
  and `count` equal to the number of equivalent keys
  ([flat.multiset.overview]/1,/3). -/
  aEqOperations : EquivalentKeyInterface Key c
  /-- Container, reversible, optional and associative container requirements
  except node handles, iterator invalidation and constant-time single-element
  operations; not allocator-aware ([flat.multiset.overview]/2). -/
  meetsReqs : MeetsAdaptorReqs flatMultiSetTraits
  /-- Single-element insertion is linear ([flat.multiset.overview]/2). -/
  singleInsertLinear : ∀ x : Key, Linear (fun c' : FlatKeys Key => c'.size) (fun c' => (c'.insertMulti x).2)
  /-- Descriptions are provided here only for operations not described in the
  general sections or with additional semantic information
  ([flat.multiset.overview]/4). -/
  descriptionIndex : DescriptionIndex flatMultiSetDescribedOps flatMultiSetGenericOps
    flatMultiSetSynopsisOps flatMultiSetUndescribedOps
  /-- The invariant: keys sorted with respect to the comparison object
  ([flat.multiset.overview]/5). -/
  invariant : MultiSetInvariant c
  /-- Member functions restore the invariant; a move empties the source
  ([flat.multiset.overview]/6). -/
  restoration : MultiSetInvariantRestoration Key c
  /-- Any sequence container with random-access iterators; `vector` and
  `deque` can be used, `vector<bool>` is not a sequence container
  ([flat.multiset.overview]/7). -/
  underlying : ∀ C : StdContainer, UsableContainer (stdContainerTraits C) →
    ∃ α : Type, C = StdContainer.vector α ∨ C = StdContainer.deque α
  /-- Ill-formed unless `Key` is `KeyContainer::value_type`
  ([flat.multiset.overview]/8). -/
  valueType : valueTypeRequirement Key ⟨Key, c.keys⟩ |>.holds
  /-- Undefined behaviour for an unsorted `sorted_equivalent_t` range
  ([flat.multiset.overview]/9). -/
  sortedEquivalentUb : ∀ l : List Key,
    sortedEquivalentBehavior c.comp l = BehaviorClass.undefined ↔ ¬ SortedLe c.comp l
  /-- `iterator` and `const_iterator` meet the constexpr iterator
  requirements ([flat.multiset.overview]/10). -/
  constexprIterators : (offsetOps c.keys).derefConstexpr = true ∧
    (offsetOps c.keys).addConstexpr = true ∧ (offsetOps c.keys).subConstexpr = true ∧
    (offsetOps c.keys).diffConstexpr = true ∧ (offsetOps c.keys).eqConstexpr = true ∧
    (offsetOps c.keys).ltConstexpr = true

theorem flatMultiSetOverviewSpec {Key : Type} (c : FlatKeys Key) (S : StrictWeakOrder c.comp)
    (h : MultiSetInvariant c) : FlatMultiSetOverviewSpec Key c := by
  refine ⟨offsetOps_laws c.keys, flatKeys_equivalentKeyInterface Key c, flatMultiSet_meetsAdaptorReqs,
    fun x => insertMulti_linear x, flatMultiSet_descriptionIndex, h,
    flatKeys_multiSetInvariantRestoration c S h, underlyingContainers_all, rfl, ?_, ?_⟩
  · intro l
    by_cases hb : (isSorted c.comp l).1 = true
    · rw [sortedEquivalentBehavior, ite_eq_left hb]
      have hs : SortedLe c.comp l := (isSorted_eq_true_iff S l).1 hb
      exact ⟨fun hab => BehaviorClass.noConfusion hab, fun hns => absurd hs hns⟩
    · rw [sortedEquivalentBehavior, ite_eq_right hb]
      exact ⟨fun _ => fun hs => absurd ((isSorted_eq_true_iff S l).2 hs) hb,
        fun hns => rfl⟩
  · exact ⟨(offsetOps_constexpr c.keys).1, (offsetOps_constexpr c.keys).2.1, (offsetOps_constexpr c.keys).2.2.1,
      (offsetOps_constexpr c.keys).2.2.2.1, (offsetOps_constexpr c.keys).2.2.2.2.1,
      (offsetOps_constexpr c.keys).2.2.2.2.2⟩
