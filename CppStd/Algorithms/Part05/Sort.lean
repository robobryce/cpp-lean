import CppStd.Algorithms.Part05.Order

/-!
# Sorting: [sort], [stable.sort], [partial.sort], [partial.sort.copy], [is.sorted]
-/

namespace CppStd.Algorithms.Part05

open List

/-! ## Generic shape of an in-place algorithm -/

/-- An in-place algorithm on a range `[first, last)` (modelled as `List α`)
with its synopsis and clause-by-clause specification. -/
structure InPlaceAlgorithm (α : Type) where
  /-- The overloads of the synopsis. -/
  overloads : List Overload
  /-- Preconditions on the range and on the iterator ([sort]/2). -/
  expects : Overload → StdRequirements α → List α → Prop
  /-- Effects: relation between the input range and the resulting range. -/
  effects : List α → List α → Prop
  /-- Returns: the offset from `first` of the returned iterator, for the
  overloads that return an iterator. -/
  returns : Overload → List α → List α → Option Nat
  /-- Complexity, as bounds on the number of operations in the input size. -/
  complexity : Overload → Complexity

/-- [sort]/2: the `std` overloads expect the iterator to be ValueSwappable and
the value type MoveConstructible and MoveAssignable; `ranges` overloads state
these as constraints in the synopsis instead. -/
def stdExpects (o : Overload) (R : StdRequirements α) : Prop :=
  o.ns ≠ Namespace.std ∨ (R.valueSwappable ∧ R.moveConstructible ∧ R.moveAssignable)

/-! ## [sort] -/

/-- [sort]/3: sorts the elements with respect to `comp` and `proj`. The
executable model is a merge sort on the induced `le`. -/
def sort (lt : α → α → Bool) (l : List α) : List α := List.mergeSort l (leOf lt)

theorem sort_perm (lt : α → α → Bool) (l : List α) : sort lt l ~ l := List.mergeSort_perm l _

/-- The transitivity and totality facts about `leOf lt` that `List.mergeSort`
needs; they hold for any strict weak order. -/
theorem leOf_trans_total {lt : α → α → Bool} (h : IsStrictWeakOrder lt) :
    (∀ a b c : α, leOf lt a b = true → leOf lt b c = true → leOf lt a c = true) ∧
      (∀ a b : α, leOf lt a b || leOf lt b a = true) :=
  ⟨fun a b c hab hbc => by
    have h1 : lt b a = false := by simp [leOf] at hab; exact hab
    have h2 : lt c b = false := by simp [leOf] at hbc; exact hbc
    simp [leOf, h.le_trans h1 h2],
    fun a b => by simpa [leOf] using h.le_total a b⟩

theorem sort_sorted {lt : α → α → Bool} (h : IsStrictWeakOrder lt) (l : List α) :
    Sorted lt (sort lt l) :=
  sorted_of_pairwise_le (List.pairwise_mergeSort (le := leOf lt) (leOf_trans_total h).1 (leOf_trans_total h).2 l)

@[simp] theorem sort_sorted_input {lt : α → α → Bool} {l : List α} (h : Sorted lt l) :
    sort lt l = l :=
  List.mergeSort_of_pairwise (pairwise_le_of_sorted h)

/-- [algorithm.stable] as satisfied by the merge sort of [sort]: the relative
order of equivalent elements is preserved (the model implementation is
therefore also the implementation of `stable_sort`). -/
theorem sort_stable {lt : α → α → Bool} (h : IsStrictWeakOrder lt) (l : List α) :
    Stable lt l (sort lt l) := by
  intro a b hab heqv
  exact List.pair_sublist_mergeSort (le := leOf lt) (leOf_trans_total h).1 (leOf_trans_total h).2
    (by simp [leOf, heqv.2]) hab

/-- [sort] synopsis. -/
def sortOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, true, false, false, false⟩,
   ⟨.std, false, false, true, false⟩, ⟨.std, true, false, true, false⟩,
   ⟨.ranges, false, false, true, true⟩, ⟨.ranges, false, true, true, true⟩,
   ⟨.ranges, true, false, true, true⟩, ⟨.ranges, true, true, true, true⟩]

/-- [sort]/3 Effects: the resulting range is sorted with respect to `lt`. -/
def SortEffects (lt : α → α → Bool) (l l' : List α) : Prop := l' ~ l ∧ Sorted lt l'

@[simp] theorem sort_effects (lt : α → α → Bool) (l : List α) (h : IsStrictWeakOrder lt) :
    SortEffects lt l (sort lt l) := ⟨sort_perm lt l, sort_sorted h l⟩

/-- [sort]/5 Complexity: O(N log N) comparisons and projections, N = length.
The model meets this bound: `sortCount_le` proves at most `3 N log₂ N`
comparisons for the merge sort of `sort`, which is `BigO` of this function. -/
def sortComplexity (o : Overload) : Complexity :=
  { comparisons := some (fun n => n * Nat.log2 n),
    projections := some (fun n => 2 * (n * Nat.log2 n)) }

/-- The specification of `std::sort` / `ranges::sort`. -/
def sortAlgorithm (lt : α → α → Bool) : InPlaceAlgorithm α :=
  { overloads := sortOverloads
    expects := fun o R l => stdExpects o R
    effects := SortEffects lt
    returns := fun o _ l' => if o.ns == Namespace.ranges then some l'.length else none
    complexity := sortComplexity }

/-- [sort]/4 Returns: `last` for the ranges overloads, i.e. the offset
`last - first` which equals the length of the (rearranged) range. -/
example (lt : α → α → Bool) (o : Overload) (l : List α) (h : o.ns = .ranges) :
    (sortAlgorithm lt).returns o l (sort lt l) = some (sort lt l).length := by
  simp [sortAlgorithm, h]

/-! ## [stable.sort] -/

/-- [stable.sort]: `stable_sort` sorts and is stable. The model implementation
is the stable merge sort of `sort`. -/
def stableSort (lt : α → α → Bool) (l : List α) : List α := sort lt l

/-- [stable.sort]/3 Effects and /6 Remarks: sorted and stable. -/
def StableSortEffects (lt : α → α → Bool) (l l' : List α) : Prop :=
  SortEffects lt l l' ∧ Stable lt l l'

theorem stableSort_effects {lt : α → α → Bool} (h : IsStrictWeakOrder lt) (l : List α) :
    StableSortEffects lt l (stableSort lt l) := ⟨⟨sort_perm lt l, sort_sorted h l⟩, sort_stable h l⟩

/-- [stable.sort] synopsis. -/
def stableSortOverloads : List Overload := sortOverloads

/-- [stable.sort]/5 Complexity: with enough extra memory (the situation of the
model, a merge sort), `N log₂ N` comparisons; twice as many projections. The
model meets this bound (`sortCount_le`: at most `3 N log₂ N` comparisons).
The in-place fallback bound `N log² N` is not formalized. -/
def stableSortComplexity (o : Overload) : Complexity :=
  { comparisons := some (fun n => n * Nat.log2 n),
    projections := some (fun n => 2 * (n * Nat.log2 n)) }

/-- The specification of `std::stable_sort` / `ranges::stable_sort`. -/
def stableSortAlgorithm (lt : α → α → Bool) : InPlaceAlgorithm α :=
  { overloads := stableSortOverloads
    expects := fun o R _ => stdExpects o R
    effects := StableSortEffects lt
    returns := fun o _ l' => if o.ns == Namespace.ranges then some l'.length else none
    complexity := stableSortComplexity }

/-! ## [partial.sort] -/

/-- [partial.sort]/3 Effects: the first `k` elements of the result are the `k`
smallest elements of the range in sorted order; the remaining elements follow
them in an unspecified order (any order is allowed). -/
def PartialSortEffects (lt : α → α → Bool) (k : Nat) (l l' : List α) : Prop :=
  l' ~ l ∧ Sorted lt (l'.take k) ∧
    ∀ i j (_hi : i < l'.length) (_hj : j < l'.length), i < k → k ≤ j → leOf lt l'[i] l'[j] = true

/-- The executable model: fully sorting the range is one permitted outcome
(the order of the elements after `middle` is unspecified). -/
def partialSort (lt : α → α → Bool) (k : Nat) (l : List α) : List α := sort lt l

theorem partialSort_effects {lt : α → α → Bool} (h : IsStrictWeakOrder lt) (k : Nat) (l : List α) :
    PartialSortEffects lt k l (partialSort lt k l) := by
  refine ⟨sort_perm lt l, (sort_sorted h l).sublist (take_sublist k _), ?_⟩
  intro i j hi hj hik hkj
  have hs := (sorted_iff_getElem _).1 (sort_sorted h l) i j hi hj (by omega)
  show leOf lt (sort lt l)[i] (sort lt l)[j] = true
  rw [leOf, hs]
  rfl

/-- [partial.sort] synopsis. -/
def partialSortOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, true, false, false, false⟩,
   ⟨.std, false, false, true, false⟩, ⟨.std, true, false, true, false⟩,
   ⟨.ranges, false, false, true, true⟩, ⟨.ranges, false, true, true, true⟩,
   ⟨.ranges, true, false, true, true⟩, ⟨.ranges, true, true, true, true⟩]

/-- [partial.sort]/5 Complexity: approximately (last − first) · log(middle −
first) comparisons, twice as many projections. -/
def partialSortComplexity (o : Overload) : Complexity :=
  { comparisons := some (fun n => n * Nat.log2 (n + 1) + n),
    projections := some (fun n => 2 * (n * Nat.log2 (n + 1) + n)) }

/-- The specification of `std::partial_sort` / `ranges::partial_sort`; the
input carries the range `[first, last)` and the position `middle` is given
by the length of the (sorted) prefix demanded of the result. -/
def partialSortAlgorithm (lt : α → α → Bool) (k : Nat) : InPlaceAlgorithm α :=
  { overloads := partialSortOverloads
    expects := fun o R _ => stdExpects o R
    effects := PartialSortEffects lt k
    returns := fun o _ l' => if o.ns == Namespace.ranges then some l'.length else none
    complexity := partialSortComplexity }

/-! ## [partial.sort.copy] -/

/-- [partial.sort.copy]/4: writing a value of the input range into the output
range does not affect how it is ordered by `comp` and `proj1` or `proj2`: the
comparator on input values and on their copied images agree. -/
def CopyPreservesOrder (lt : α → α → Bool) (lt' : β → β → Bool) (copy : α → β) : Prop :=
  ∀ a b, lt a b = lt' (copy a) (copy b)

/-- [partial.sort.copy]/2 Mandates: for the overloads in namespace `std`, the
expression `*first` is writable to `result_first`: a value of the input range
can be assigned into the output range. In the model this is the existence of
a copy operation from input values to output values. -/
def Writable (α β : Type) : Prop := Nonempty (α → β)

/-- Every copy operation witnesses that input values are writable to the
output range. -/
theorem writable_of_copy (copy : α → β) : Writable α β := ⟨copy⟩

/-- [partial.sort.copy]/3 Expects: for the overloads in namespace `std`, the
input iterator meets ValueSwappable and the type of `*result_first` meets
MoveConstructible and MoveAssignable; no requirements for `ranges`, where
these are synopsis constraints. -/
def PartialSortCopyExpects (o : Overload) (Rin : StdRequirements α) (Rout : StdRequirements β) :
    Prop := o.ns ≠ Namespace.std ∨ (Rin.valueSwappable ∧ Rout.moveConstructible ∧ Rout.moveAssignable)

/-- The requirements hold when all three components hold, for every overload. -/
theorem partialSortCopyExpects_of_all (o : Overload) (Rin : StdRequirements α) (Rout : StdRequirements β)
    (h : Rin.valueSwappable ∧ Rout.moveConstructible ∧ Rout.moveAssignable) :
    PartialSortCopyExpects o Rin Rout := by
  cases h with
  | intro h1 h2 =>
    cases h2 with
    | intro h2 h3 =>
      by_cases hs : o.ns = Namespace.std
      · simp only [PartialSortCopyExpects, hs]; exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inl hs

/-- [partial.sort.copy]/5: places the first `N = min(last − first, result_last −
result_first)` elements, sorted, into the output range; /6 Returns
`result_first + N` (`std`) or `{last, result_first + N}` (`ranges`). -/
def partialSortCopy (lt : α → α → Bool) (copy : α → β) (l : List α) (m : Nat) : List β × Nat :=
  let N := min l.length m
  ((sort lt l).take N |>.map copy, N)

theorem partialSortCopy_length (lt : α → α → Bool) (copy : α → β) (l : List α) (m : Nat) :
    (partialSortCopy lt copy l m).2 = min l.length m := rfl

theorem partialSortCopy_sorted {lt : α → α → Bool} (h : IsStrictWeakOrder lt) {lt' : β → β → Bool}
    {copy : α → β} (hc : CopyPreservesOrder lt lt' copy) (l : List α) (m : Nat) :
    Sorted lt' (partialSortCopy lt copy l m).1 := by
  exact sorted_of_pairwise_le (List.Pairwise.map copy (fun a b hab => by
    simp only [leOf] at hab
    simp only [leOf]
    exact hc b a ▸ hab)
    (pairwise_le_of_sorted ((sort_sorted h l).sublist (List.take_sublist _ _))))

/-- The copied elements are the images of the first `N` elements of the sorted
input range. -/
theorem partialSortCopy_spec (lt : α → α → Bool) (copy : α → β) (l : List α) (m : Nat) :
    (partialSortCopy lt copy l m).1 = List.map copy ((sort lt l).take (min l.length m)) := rfl

/-- [partial.sort.copy] synopsis: overloads on iterators and on ranges, with
and without an execution policy. -/
def partialSortCopyOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, true, false, false, false⟩,
   ⟨.std, false, false, true, false⟩, ⟨.std, true, false, true, false⟩,
   ⟨.ranges, false, false, true, true⟩, ⟨.ranges, false, true, true, true⟩,
   ⟨.ranges, true, false, true, true⟩, ⟨.ranges, true, true, true, true⟩]

/-- [partial.sort.copy]/7 Complexity: approximately (last − first) · log N
comparisons, twice as many projections. -/
def partialSortCopyComplexity : Complexity :=
  { comparisons := some (fun n => n * Nat.log2 (n + 1) + n),
    projections := some (fun n => 2 * (n * Nat.log2 (n + 1) + n)) }

/-! ## [is.sorted] -/

/-- `[a, x]` is a subsequence of `a :: l` whenever `x ∈ l`. -/
theorem sublist_pair_of_mem {a : α} {l : List α} {x : α} (h : x ∈ l) : [a, x] <+ a :: l := by
  induction l with
  | nil => cases h
  | cons y t _ =>
    rcases List.mem_cons.1 h with rfl | h
    · exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
    · exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr (List.mem_cons_of_mem _ h))

/-- [is.sorted] `is_sorted_until`: the offset of the last iterator `i` in
`[first, last]` for which `[first, i)` is sorted. -/
def isSortedUntil (lt : α → α → Bool) : List α → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: r => if lt b a then 1 else isSortedUntil lt (b :: r) + 1

theorem isSortedUntil_pos (lt : α → α → Bool) (l : List α) (h : l ≠ []) : 0 < isSortedUntil lt l := by
  match l with
  | [] => contradiction
  | [_] => simp [isSortedUntil]
  | a :: b :: r => simp [isSortedUntil]; split <;> omega

theorem isSortedUntil_le_length (lt : α → α → Bool) (l : List α) : isSortedUntil lt l ≤ l.length := by
  induction l with
  | nil => simp [isSortedUntil]
  | cons a r ih =>
    cases r with
    | nil => simp [isSortedUntil]
    | cons b r' =>
      simp only [isSortedUntil, List.length_cons]
      split
      · omega
      · have := ih; simp only [List.length_cons] at this; omega

/-- [is.sorted] Returns of `is_sorted_until`, part 1: the prefix up to the
returned iterator is sorted. -/
theorem isSortedUntil_prefix_sorted {lt : α → α → Bool} (h : IsStrictWeakOrder lt) (l : List α) :
    Sorted lt (l.take (isSortedUntil lt l)) := by
  induction l with
  | nil => simp [isSortedUntil, Sorted]
  | cons a r ih =>
    cases r with
    | nil => simp [isSortedUntil, Sorted]
    | cons b r' =>
      simp only [isSortedUntil]
      by_cases hba : lt b a = true
      · simp only [hba, ite_true]; exact List.pairwise_cons.mpr ⟨fun _ hx => absurd hx (by simp), List.Pairwise.nil⟩
      · have h' : lt b a = false := (Bool.not_eq_true _).mp hba
        simp only [h', ite_false]
        have hn : 0 < isSortedUntil lt (b :: r') := isSortedUntil_pos _ _ (by simp)
        show Sorted lt (a :: (b :: r').take (isSortedUntil lt (b :: r')))
        rw [List.take_cons hn] at ih ⊢
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h'
        · have hxb : lt x b = false := List.rel_of_pairwise_cons ih hx
          exact h.le_trans h' hxb

/-- [is.sorted] Returns of `is_sorted_until`, part 2: it is the *last* such
iterator: no longer prefix is sorted. -/
theorem isSortedUntil_maximal {lt : α → α → Bool} (l : List α) {i : Nat}
    (h : isSortedUntil lt l < i) (hi : i ≤ l.length) : ¬ Sorted lt (l.take i) := by
  induction l generalizing i with
  | nil => have h0 : isSortedUntil lt [] = 0 := rfl; rw [h0] at h; simp at hi; omega
  | cons a r ih =>
    cases r with
    | nil => have h0 : isSortedUntil lt [a] = 1 := rfl; rw [h0] at h; simp at hi; omega
    | cons b r' =>
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp only [isSortedUntil] at h
      simp only [List.length_cons] at hi
      intro hs
      have hs' : Sorted lt (a :: (b :: r').take i') := hs
      by_cases hba : lt b a = true
      · simp only [hba, ite_true] at h
        have hi' : 0 < i' := by omega
        rw [List.take_cons hi'] at hs'
        have hb : lt b a = false := List.rel_of_pairwise_cons hs' (List.mem_cons_self)
        rw [hba] at hb; simp at hb
      · have hba' : lt b a = false := (Bool.not_eq_true _).mp hba
        simp only [hba', Bool.false_eq_true, ite_false] at h
        have hi' : 0 < i' := by omega
        rw [List.take_cons hi'] at hs'
        have hlen : i' ≤ r'.length + 1 := by omega
        exact ih (by omega) hlen (by rw [List.take_cons hi']; exact hs'.tail)

/-- `is_sorted`, defined as the draft does: `is_sorted_until(first, last) == last`. -/
def isSorted (lt : α → α → Bool) (l : List α) : Bool := isSortedUntil lt l == l.length

/-- [is.sorted] `is_sorted(first, last)` returns `true` if and only if the
range is sorted. -/
theorem isSorted_iff {lt : α → α → Bool} (h : IsStrictWeakOrder lt) (l : List α) :
    isSorted lt l = true ↔ Sorted lt l := by
  show (isSortedUntil lt l == l.length) = true ↔ Sorted lt l
  constructor
  · intro hh
    have he : isSortedUntil lt l = l.length := by simpa using hh
    have := isSortedUntil_prefix_sorted h l
    rw [he] at this
    simpa using this
  · intro hs
    have h1 := isSortedUntil_le_length lt l
    have key : isSortedUntil lt l = l.length :=
      Nat.le_antisymm h1 (Nat.not_lt.mp fun hlt =>
        isSortedUntil_maximal l hlt (Nat.le_refl _) (by rw [List.take_length]; exact hs))
    simp [key]

/-- The `is_sorted` overloads of [is.sorted]: each is equivalent to
`is_sorted_until(...) == last`, so all overloads of a given namespace agree. -/
def isSortedOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, true, false, false, false⟩,
   ⟨.std, false, false, true, false⟩, ⟨.std, true, false, true, false⟩,
   ⟨.ranges, false, false, true, true⟩, ⟨.ranges, false, true, true, true⟩,
   ⟨.ranges, true, false, true, true⟩, ⟨.ranges, true, true, true, true⟩]

/-- [is.sorted] Complexity of `is_sorted_until`: linear. -/
def isSortedComplexity : Complexity :=
  { comparisons := some (fun n => n), projections := some (fun n => n) }

/-! ## [alg.nth.element] -/

/-- [alg.nth.element]/3 Effects: after `nth_element`, the element at position
`nth` is the one that would be there if the whole range were sorted (unless
`nth == last`), and no element at or after `nth` is less than an element before
`nth`. -/
def NthElementEffects (lt : α → α → Bool) (n : Nat) (l l' : List α) : Prop :=
  l' ~ l ∧
    (∀ (hn : n < l'.length) (hs : n < (sort lt l).length),
      Equivalent lt (l'.get ⟨n, hn⟩) ((sort lt l).get ⟨n, hs⟩)) ∧
    ∀ i j (_hi : i < l'.length) (_hj : j < l'.length), i < n → n ≤ j → leOf lt l'[i] l'[j] = true

/-- The executable model: a fully sorted range satisfies the postcondition. -/
def nthElement (lt : α → α → Bool) (n : Nat) (l : List α) : List α := sort lt l

theorem nthElement_effects {lt : α → α → Bool} (h : IsStrictWeakOrder lt) (n : Nat) (l : List α) :
    NthElementEffects lt n l (nthElement lt n l) := by
  refine ⟨sort_perm lt l, fun _ _ => ⟨h.irrefl _, h.irrefl _⟩, ?_⟩
  intro i j hi hj hin hnj
  have hs := (sorted_iff_getElem _).1 (sort_sorted h l) i j hi hj (by omega)
  show leOf lt (sort lt l)[i] (sort lt l)[j] = true
  simp [leOf, hs]

/-- [alg.nth.element] synopsis. -/
def nthElementOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, true, false, false, false⟩,
   ⟨.std, false, false, true, false⟩, ⟨.std, true, false, true, false⟩,
   ⟨.ranges, false, false, true, true⟩, ⟨.ranges, false, true, true, true⟩,
   ⟨.ranges, true, false, true, true⟩, ⟨.ranges, true, true, true, true⟩]

/-- [alg.nth.element]/5 Complexity: linear on average for the non-parallel
overloads; O(N) applications of the predicate and O(N log N) swaps for the
parallel overloads. -/
def nthElementComplexity (o : Overload) : Complexity :=
  if o.parallel then
    { comparisons := some (fun n => n), swaps := some (fun n => n * Nat.log2 (n + 1) + n) }
  else
    { comparisons := some (fun n => n) }

/-- The specification of `std::nth_element` / `ranges::nth_element` with
`nth` at offset `n`. -/
def nthElementAlgorithm (lt : α → α → Bool) (n : Nat) : InPlaceAlgorithm α :=
  { overloads := nthElementOverloads
    expects := fun o R _ => stdExpects o R
    effects := NthElementEffects lt n
    returns := fun o _ l' => if o.ns == Namespace.ranges then some l'.length else none
    complexity := nthElementComplexity }

/-! ## Checks -/

#guard sort (fun a b => decide (a < b)) [3, 1, 2] == [1, 2, 3]
#guard isSorted (fun a b => decide (a < b)) [1, 2, 2] == true
#guard isSorted (fun a b => decide (a < b)) [1, 3, 2] == false
#guard isSortedUntil (fun a b => decide (a < b)) [1, 3, 2, 4] == 2
#guard (partialSortCopy (fun a b => decide (a < b)) (fun n => n * n) [3, 1, 2] 2).1 == [1, 4]
#guard (partialSortCopy (fun a b => decide (a < b)) (fun n => n * n) [3, 1, 2] 2).2 == 2

example : isSortedUntil (fun a b => decide (a < b)) [1, 3, 2, 4] = 2 := by decide

end CppStd.Algorithms.Part05
