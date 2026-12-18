import CppStd.Algorithms.Part05.SortComplexity
import CppStd.Algorithms.Part05.Merge
import CppStd.Algorithms.Part05.HeapCorrect4

/-!
# "Equivalent to" overloads: ranges, execution policies and derived algorithms

[partial.sort] /6, /7, [alg.nth.element] /6, /7 and [alg.merge] inplace_merge
specify the `R&& r` overloads (with and without an execution policy) as
"Equivalent to" a call of the iterator-pair overload on `begin(r)`,
`middle`, `end(r)`; [is.sorted] /1 to /7 and [is.heap] /1 to /6 specify every
`is_sorted` and `is_heap` overload as "Equivalent to" the corresponding
is_sorted_until / is_heap_until call compared with `last`.

An iterator into a range is modelled by its offset from the first element.
-/

namespace CppStd.Algorithms.Part05

open List

/-! ## Iterators and ranges -/

/-- `begin(r)`: the iterator to the first element of a range `r`, as an
offset from the first element. -/
def beginOf (r : List α) : Nat := 0

theorem beginOf_eq (r : List α) : beginOf r = 0 := rfl

/-- `end(r)`: the past-the-end iterator of a range `r`, as an offset. -/
def endOf (r : List α) : Nat := r.length

/-- `ranges::distance(r)` for a sized range (`sized_range`, referenced by
the `sized-random-access-range` overloads of [partial.sort] /7 and
[alg.nth.element] /7): the number of elements of `r`. -/
def distanceOf (r : List α) : Nat := r.length

/-- `sized_range` requires `begin(r) + distance(r) == end(r)`; this is why
the /7 overloads may write the `last` argument as
`ranges::begin(r) + ranges::distance(r)`. -/
theorem begin_add_distance (r : List α) : beginOf r + distanceOf r = endOf r := Nat.zero_add _

/-- `last - begin(r)`: the length of the range `[begin(r), last)`. -/
theorem end_sub_begin (r : List α) : endOf r - beginOf r = distanceOf r := Nat.sub_zero _

/-- The range `[first, last)` of the range `r`, for offsets into `r`. -/
def sliceOf (r : List α) (first last : Nat) : List α := (r.drop first).take (last - first)

theorem sliceOf_begin_end (r : List α) : sliceOf r (beginOf r) (endOf r) = r := by
  simp [sliceOf, beginOf, endOf]

/-- The range `[begin(r), middle)` is the prefix of length `middle`. -/
theorem sliceOf_left (r : List α) (middle : Nat) : sliceOf r (beginOf r) middle = r.take middle := by
  simp [sliceOf, beginOf]

/-- The range `[middle, end(r))` is the suffix obtained by dropping `middle`
elements. -/
theorem sliceOf_right (r : List α) (middle : Nat) (hm : middle ≤ r.length) :
    sliceOf r middle (endOf r) = r.drop middle := by
  simp only [sliceOf, endOf]
  rw [← List.length_drop]
  exact List.take_length

/-- Two adjacent sub-ranges `[begin(r), middle)` and `[middle, end(r))` make
up the whole range ([alg.merge] `inplace_merge` Expects: `[first, middle)`
and `[middle, last)` are valid ranges). -/
theorem sliceOf_split (r : List α) (middle : Nat) (hm : middle ≤ r.length) :
    sliceOf r (beginOf r) middle ++ sliceOf r middle (endOf r) = r := by
  rw [sliceOf_left, sliceOf_right r middle hm, List.take_append_drop]

/-- An offset `middle` into `r` is recovered from its distance to `begin(r)`:
`middle - begin(r) + begin(r) == middle`. -/
theorem offset_sub_begin_add (r : List α) (middle : Nat) : middle - beginOf r + beginOf r = middle := by
  simp only [beginOf, Nat.sub_zero, Nat.add_zero]

/-- A valid iterator into `r` is an offset at most `end(r)`. -/
theorem le_endOf_of_le_length {r : List α} {middle : Nat} (hm : middle ≤ r.length) :
    middle ≤ endOf r := hm

/-- The number of elements in a slice of `r` is `last - first`. -/
theorem sliceOf_length (r : List α) (first last : Nat) (h1 : first ≤ r.length)
    (h2 : last ≤ r.length) : (sliceOf r first last).length = last - first := by
  simp only [sliceOf, List.length_take, List.length_drop]
  rw [Nat.min_eq_left (by omega)]

/-! ## Forwarding of `comp`, `proj` and the execution policy -/

/-- One overload forwards the comparator, projection and execution-policy
parameters of another unchanged: both have a `comp` parameter or neither
has, both have a `proj` parameter or neither has, and both take an
execution policy or neither does. -/
def ForwardsParams (o o' : Overload) : Prop :=
  o.hasComp = o'.hasComp ∧ o.hasProj = o'.hasProj ∧ o.parallel = o'.parallel

theorem ForwardsParams.rfl (o : Overload) : ForwardsParams o o' → o'.hasComp = o.hasComp :=
  fun h => h.1.symm

/-- The delegate of an overload that takes a range: the iterator-pair overload
with the same namespace, policy, `comp` and `proj` parameters. -/
def iteratorForm (o : Overload) : Overload := { o with byRange := false }

theorem iteratorForm_forwards (o : Overload) : ForwardsParams o (iteratorForm o) :=
  ⟨rfl, rfl, rfl⟩

theorem iteratorForm_byRange (o : Overload) : (iteratorForm o).byRange = false := rfl

/-! ### The overloads that delegate -/

/-- The `R&& r` overloads of [partial.sort] /6, /7 delegate to the
iterator-pair overload in the same namespace with the same `comp`, `proj`
and policy. -/
theorem partialSortRange_delegates (o : Overload) (hns : o.ns = Namespace.ranges)
    (hr : o.byRange = true) (ho : o ∈ partialSortOverloads) :
    ∃ o' : Overload, o' ∈ partialSortOverloads ∧ o'.ns = Namespace.ranges ∧
      o'.byRange = false ∧ ForwardsParams o o' := by
  refine ⟨iteratorForm o, ?_, ?_, iteratorForm_byRange o, iteratorForm_forwards o⟩
  rcases o with ⟨ns, par, rng, comp, proj⟩
  cases ns <;> cases par <;> cases rng <;> cases comp <;> cases proj <;>
    simp_all [partialSortOverloads, iteratorForm]
  simp_all [partialSortOverloads, iteratorForm]

/-- The `R&& r` overloads of [alg.nth.element] /6, /7 delegate to the
iterator-pair overload with the same `comp`, `proj` and policy. -/
theorem nthElementRange_delegates (o : Overload) (hr : o.byRange = true)
    (ho : o ∈ nthElementOverloads) :
    ∃ o' : Overload, o' ∈ nthElementOverloads ∧ o'.ns = o.ns ∧ o'.byRange = false ∧
      ForwardsParams o o' := by
  refine ⟨iteratorForm o, ?_, ?_, iteratorForm_byRange o, iteratorForm_forwards o⟩
  rcases o with ⟨ns, par, rng, comp, proj⟩
  cases ns <;> cases par <;> cases rng <;> cases comp <;> cases proj <;>
    simp_all [nthElementOverloads, iteratorForm]
  simp_all [nthElementOverloads, iteratorForm]

/-- The `R&& r` overloads of `inplace_merge` ([alg.merge]) delegate to the
iterator-pair overload with the same `comp`, `proj` and policy. -/
theorem inplaceMergeRange_delegates (o : Overload) (hr : o.byRange = true)
    (ho : o ∈ inplaceMergeOverloads) :
    ∃ o' : Overload, o' ∈ inplaceMergeOverloads ∧ o'.ns = o.ns ∧ o'.byRange = false ∧
      ForwardsParams o o' := by
  refine ⟨iteratorForm o, ?_, ?_, iteratorForm_byRange o, iteratorForm_forwards o⟩
  rcases o with ⟨ns, par, rng, comp, proj⟩
  cases ns <;> cases par <;> cases rng <;> cases comp <;> cases proj <;>
    simp_all [inplaceMergeOverloads, mergeOverloads, iteratorForm]
  simp_all [inplaceMergeOverloads, mergeOverloads, iteratorForm]

/-! ## [partial.sort] /6, /7 -/

/-- [partial.sort] /6, /7 Effects: `ranges::partial_sort(R&& r, middle, comp, proj)` is
equivalent to `ranges::partial_sort(begin(r), middle, end(r), comp, proj)`, and the
overload with an execution policy to the call with `begin(r) + distance(r)` as `last`.
The value of the delegated call, for a range `r` and an offset `middle`. -/
def partialSortDelegated (lt : α → α → Bool) (o : Overload) (r : List α) (middle : Nat) :
    List α :=
  partialSort lt (middle - beginOf r)
    (sliceOf r (beginOf r) (if o.parallel then beginOf r + distanceOf r else endOf r))

/-- The delegated call sorts the elements of `[begin(r), end(r))`, which is `r`
itself. -/
theorem partialSortDelegated_eq (lt : α → α → Bool) (o : Overload) (r : List α) (middle : Nat) :
    partialSortDelegated lt o r middle = partialSort lt middle r := by
  simp only [partialSortDelegated, beginOf_eq, Nat.sub_zero]
  by_cases hp : o.parallel = true
  · rw [hp]
    simp only [reduceIte, sliceOf, Nat.sub_zero, List.drop_zero, Nat.zero_add, distanceOf,
      List.take_length]
  · simp only [Bool.not_eq_true] at hp
    rw [hp]
    simp only [reduceCtorEq, reduceIte, sliceOf, Nat.sub_zero, List.drop_zero, endOf, List.take_length]

/-- [partial.sort] /3 Effects hold for the `R&& r` overloads through /6 and /7. -/
theorem partialSortDelegated_effects {lt : α → α → Bool} (h : IsStrictWeakOrder lt)
    (o : Overload) (r : List α) (middle : Nat) :
    PartialSortEffects lt middle r (partialSortDelegated lt o r middle) := by
  rw [partialSortDelegated_eq]
  exact partialSort_effects h middle r

/-- [partial.sort] /4 Returns for the `R&& r` overloads: the `last` of the
delegated call is `end(r)`, i.e. the offset `r.length`. -/
theorem partialSortDelegated_returns (lt : α → α → Bool) (o : Overload) (r : List α)
    (middle : Nat) (ho : o ∈ partialSortOverloads) (hns : o.ns = Namespace.ranges) :
    (partialSortAlgorithm lt middle).returns o r (partialSortDelegated lt o r middle)
      = some (endOf r) := by
  simp only [partialSortAlgorithm, hns, partialSortDelegated_eq, endOf, reduceIte]
  exact congrArg _ (List.Perm.length_eq (sort_perm lt r))

/-- [partial.sort] /5 Complexity for the `R&& r` overloads is that of the
delegated call: `partialSortComplexity`. -/
theorem partialSortDelegated_complexity (lt : α → α → Bool) (o : Overload) (r : List α)
    (middle : Nat) :
    (partialSortAlgorithm lt middle).complexity o = partialSortComplexity o := rfl

/-! ## [alg.nth.element] /6, /7 -/

/-- [alg.nth.element] /6, /7 Effects: `ranges::nth_element(R&& r, nth, comp, proj)` is
equivalent to `nth_element(begin(r), nth, end(r), comp, proj)`, and the overload with
an execution policy to the call with `begin(r) + distance(r)` as `last`. -/
def nthElementDelegated (lt : α → α → Bool) (o : Overload) (r : List α) (n : Nat) :
    List α :=
  nthElement lt (n - beginOf r)
    (sliceOf r (beginOf r) (if o.parallel then beginOf r + distanceOf r else endOf r))

theorem nthElementDelegated_eq (lt : α → α → Bool) (o : Overload) (r : List α) (n : Nat) :
    nthElementDelegated lt o r n = nthElement lt n r := by
  simp only [nthElementDelegated, beginOf_eq, Nat.sub_zero]
  by_cases hp : o.parallel = true
  · rw [hp]
    simp only [reduceIte, sliceOf, Nat.sub_zero, List.drop_zero, Nat.zero_add, distanceOf,
      List.take_length]
  · simp only [Bool.not_eq_true] at hp
    rw [hp]
    simp only [reduceCtorEq, reduceIte, sliceOf, Nat.sub_zero, List.drop_zero, endOf, List.take_length]

/-- [alg.nth.element] /3 Effects hold for the `R&& r` overloads through /6, /7. -/
theorem nthElementDelegated_effects {lt : α → α → Bool} (h : IsStrictWeakOrder lt)
    (o : Overload) (r : List α) (n : Nat) :
    NthElementEffects lt n r (nthElementDelegated lt o r n) := by
  rw [nthElementDelegated_eq]
  exact nthElement_effects h n r

/-- [alg.nth.element] /4 Returns for the `R&& r` overloads: `end(r)`. -/
theorem nthElementDelegated_returns (lt : α → α → Bool) (o : Overload) (r : List α)
    (n : Nat) (hns : o.ns = Namespace.ranges) :
    (nthElementAlgorithm lt n).returns o r (nthElementDelegated lt o r n) = some (endOf r) := by
  simp only [nthElementAlgorithm, hns, nthElementDelegated_eq, endOf, reduceIte]
  exact congrArg _ (List.Perm.length_eq (sort_perm lt r))

/-- [alg.nth.element] /5 Complexity is that of the delegated call. -/
theorem nthElementDelegated_complexity (lt : α → α → Bool) (o : Overload) (r : List α)
    (n : Nat) : (nthElementAlgorithm lt n).complexity o = nthElementComplexity o := rfl

/-! ## [alg.merge] `inplace_merge` /7, /8 -/

/-- [alg.merge] `inplace_merge` /7, /8 Effects: `ranges::inplace_merge(R&& r, middle,
comp, proj)` is equivalent to `inplace_merge(begin(r), middle, end(r), comp, proj)`, and
the overload with an execution policy to the call with `begin(r) + distance(r)` as
`last`. -/
def inplaceMergeDelegated (lt : α → α → Bool) (o : Overload) (r : List α) (middle : Nat) :
    List α :=
  inplaceMerge lt (middle - beginOf r)
    (sliceOf r (beginOf r) (if o.parallel then beginOf r + distanceOf r else endOf r))

theorem inplaceMergeDelegated_eq (lt : α → α → Bool) (o : Overload) (r : List α) (middle : Nat) :
    inplaceMergeDelegated lt o r middle = inplaceMerge lt middle r := by
  simp only [inplaceMergeDelegated, beginOf_eq, Nat.sub_zero]
  by_cases hp : o.parallel = true
  · rw [hp]
    simp only [reduceIte, sliceOf, Nat.sub_zero, List.drop_zero, Nat.zero_add, distanceOf,
      List.take_length]
  · simp only [Bool.not_eq_true] at hp
    rw [hp]
    simp only [reduceCtorEq, reduceIte, sliceOf, Nat.sub_zero, List.drop_zero, endOf, List.take_length]

/-- [alg.merge] `inplace_merge` /3 Effects hold for the `R&& r` overloads through
/7 and /8: the result is the in-place merge of the range. -/
theorem inplaceMergeDelegated_effects (lt : α → α → Bool) (o : Overload) (r : List α)
    (middle : Nat) :
    (inplaceMergeAlgorithm lt).effects r (inplaceMergeDelegated lt o r middle) := by
  refine ⟨middle, ?_⟩
  rw [inplaceMergeDelegated_eq]

/-- [alg.merge] `inplace_merge` /4 Returns for the `R&& r` overloads: `end(r)`. -/
theorem inplaceMergeDelegated_returns (lt : α → α → Bool) (o : Overload) (r : List α)
    (middle : Nat) (hns : o.ns = Namespace.ranges) :
    (inplaceMergeAlgorithm lt).returns o r (inplaceMergeDelegated lt o r middle)
      = some (endOf r) := by
  simp only [inplaceMergeAlgorithm, hns, inplaceMergeDelegated_eq, endOf, reduceIte]
  exact congrArg _ (List.Perm.length_eq (inplaceMerge_perm lt middle r))

/-- The two consecutive ranges `[begin(r), middle)` and `[middle, end(r))` of the
range `r` are the ranges merged by the delegated call. -/
theorem inplaceMergeDelegated_ranges (lt : α → α → Bool) (o : Overload) (r : List α)
    (middle : Nat) (hm : middle ≤ r.length) :
    inplaceMergeDelegated lt o r middle =
      merge lt (sliceOf r (beginOf r) middle) (sliceOf r middle (endOf r)) := by
  rw [inplaceMergeDelegated_eq, inplaceMerge, sliceOf_left, sliceOf_right r middle hm]

/-! ## [is.sorted] /1 to /7 -/

/-- The overloads of `is_sorted` ([is.sorted]): in `std`, `(first, last)` with
and without `comp`, each also with an execution policy; in `ranges`, the
iterator/sentinel form and the range form, with `comp` and `proj`, each
also with an execution policy. -/
def isSortedDelegatingOverloads : List Overload :=
  [⟨.std, false, false, false, false⟩, ⟨.std, true, false, false, false⟩,
   ⟨.std, false, false, true, false⟩, ⟨.std, true, false, true, false⟩,
   ⟨.ranges, false, false, true, true⟩, ⟨.ranges, false, true, true, true⟩,
   ⟨.ranges, true, false, true, true⟩, ⟨.ranges, true, true, true, true⟩]

/-- [is.sorted] /1 to /7 Effects: each `is_sorted` overload is equivalent to
`is_sorted_until(..., comp, proj) == last` with the overload's comparator and
projection. -/
def isSortedOverload (less lt : α → α → Bool) (proj : α → α) (o : Overload) (l : List α) :
    Bool := isSortedUntil (o.ltOf less lt proj) l == endOf l

theorem isSortedOverload_eq (less lt : α → α → Bool) (proj : α → α) (o : Overload)
    (l : List α) : isSortedOverload less lt proj o l = isSorted (o.ltOf less lt proj) l := rfl

/-- [is.sorted] /1 to /7: an overload returns `true` exactly when the range is
sorted with respect to the comparator induced by its `comp` and `proj`. -/
theorem isSortedOverload_iff {less lt : α → α → Bool} (proj : α → α) (o : Overload)
    (l : List α) (h : IsStrictWeakOrder (o.ltOf less lt proj)) :
    isSortedOverload less lt proj o l = true ↔ Sorted (o.ltOf less lt proj) l :=
  isSorted_iff h l

/-- The overloads without `comp` and `proj` use `less{}` and `identity{}`:
`is_sorted(first, last)` is `is_sorted_until(first, last) == last` with `less`. -/
theorem isSortedOverload_defaults (less : α → α → Bool) (lt : α → α → Bool) (proj : α → α)
    (o : Overload) (h : o.hasComp = false ∧ o.hasProj = false) (l : List α) :
    isSortedOverload less lt proj o l = (isSortedUntil less l == endOf l) := by
  simp only [isSortedOverload]
  have hl : o.ltOf less lt proj = less := by
    funext a b
    simp only [Overload.ltOf, Overload.comp, Overload.proj, h.1, h.2, Bool.false_eq_true, reduceIte]
  rw [hl]

/-- The execution policy does not change the result: the parallel overload
`is_sorted(std::forward<Ep>(exec), ...)` returns what the non-parallel overload
returns ([is.sorted] /2, /4, /7). -/
theorem isSortedOverload_policy_irrel (less lt : α → α → Bool) (proj : α → α)
    (ns : Namespace) (byRange comp : Bool) (l : List α) :
    isSortedOverload less lt proj ⟨ns, true, byRange, comp, true⟩ l
      = isSortedOverload less lt proj ⟨ns, false, byRange, comp, true⟩ l := rfl

/-- The range overload returns what the iterator-pair overload returns on
`[begin(r), end(r))`. -/
theorem isSortedOverload_range (less lt : α → α → Bool) (proj : α → α) (ns : Namespace)
    (par : Bool) (r : List α) :
    isSortedOverload less lt proj ⟨ns, par, true, true, true⟩ r
      = isSortedOverload less lt proj ⟨ns, par, false, true, true⟩
        (sliceOf r (beginOf r) (endOf r)) := by
  rw [sliceOf_begin_end]
  rfl

/-- Every `is_sorted` overload delegates to an `is_sorted_until` overload with
the same parameters: `comp` and `proj` are forwarded (the `std` overloads have
no `proj`). -/
theorem isSortedOverload_delegates (o : Overload) (ho : o ∈ isSortedDelegatingOverloads) :
    ∃ o' : Overload, o' ∈ heapTestOverloads ∧ ForwardsParams o o' := by
  refine ⟨o, ?_, ⟨rfl, rfl, rfl⟩⟩
  rcases o with ⟨ns, par, rng, comp, proj⟩
  cases ns <;> cases par <;> cases rng <;> cases comp <;> cases proj <;>
    simp_all [isSortedDelegatingOverloads, heapTestOverloads]

/-! ### `is_sorted_until`: Returns and Complexity -/

/-- Number of comparisons performed by `is_sorted_until`: one per pair of
adjacent elements examined. -/
def isSortedUntilCount (lt : α → α → Bool) : List α → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: r => if lt b a then 1 else 1 + isSortedUntilCount lt (b :: r)

/-- [is.sorted] /9 Complexity: `is_sorted_until` is linear: it performs at most
`last - first` comparisons (one per adjacent pair examined). -/
theorem isSortedUntilCount_linear (lt : α → α → Bool) : ∀ (l : List α),
    isSortedUntilCount lt l ≤ distanceOf l := by
  intro l
  induction l with
  | nil => simp [isSortedUntilCount, distanceOf]
  | cons a l ih =>
    match l with
    | nil => simp [isSortedUntilCount, distanceOf]
    | b :: r =>
      simp only [isSortedUntilCount, distanceOf, List.length_cons]
      by_cases h : lt b a = true
      · simp only [h, reduceIte]; omega
      · simp only [h, Bool.false_eq_true, reduceIte]
        have ih' : isSortedUntilCount lt (b :: r) ≤ r.length + 1 := ih
        omega

/-- [is.sorted] /8 Returns for the model: the offset returned by
`is_sorted_until` exceeds the number of comparisons it performed by at most
one (it is the index of the element after the last examined pair). -/
theorem isSortedUntil_le_count_add_one (lt : α → α → Bool) : ∀ (l : List α),
    isSortedUntil lt l ≤ isSortedUntilCount lt l + 1 := by
  intro l
  induction l with
  | nil => simp [isSortedUntil, isSortedUntilCount]
  | cons a l ih =>
    match l with
    | nil => simp [isSortedUntil, isSortedUntilCount]
    | b :: r =>
      simp only [isSortedUntil, isSortedUntilCount]
      by_cases h : lt b a = true
      · simp only [h, reduceIte]; omega
      · simp only [h, Bool.false_eq_true, reduceIte]
        have ih' : isSortedUntil lt (b :: r) ≤ isSortedUntilCount lt (b :: r) + 1 := ih
        omega

/-- [is.sorted] /8 Returns for the model: the number of comparisons is at most
the returned offset. -/
theorem isSortedUntilCount_le_until (lt : α → α → Bool) : ∀ (l : List α),
    isSortedUntilCount lt l ≤ isSortedUntil lt l := by
  intro l
  induction l with
  | nil => simp [isSortedUntil, isSortedUntilCount]
  | cons a l ih =>
    match l with
    | nil => simp [isSortedUntil, isSortedUntilCount]
    | b :: r =>
      simp only [isSortedUntil, isSortedUntilCount]
      by_cases h : lt b a = true
      · simp only [h, reduceIte]; omega
      · simp only [h, Bool.false_eq_true, reduceIte]
        have ih' : isSortedUntilCount lt (b :: r) ≤ isSortedUntil lt (b :: r) := ih
        omega

/-! ## [is.heap] /1 to /6 -/

/-- [is.heap] /1 to /6 Effects: each `is_heap` overload is equivalent to
`is_heap_until(..., comp, proj) == last` with the overload's comparator and
projection. -/
def isHeapOverload (less lt : α → α → Bool) (proj : α → α) (o : Overload) (l : List α) :
    Bool := isHeapUntil (o.ltOf less lt proj) l == endOf l

theorem isHeapOverload_eq (less lt : α → α → Bool) (proj : α → α) (o : Overload) (l : List α) :
    isHeapOverload less lt proj o l = isHeap (o.ltOf less lt proj) l := rfl

/-- [is.heap] /1 to /6: an overload returns `true` exactly when the range is a heap
with respect to the comparator induced by its `comp` and `proj`. -/
theorem isHeapOverload_iff (less lt : α → α → Bool) (proj : α → α) (o : Overload) (l : List α) :
    isHeapOverload less lt proj o l = true ↔ Heap (o.ltOf less lt proj) l :=
  isHeap_iff (o.ltOf less lt proj) l

/-- The overloads without `comp` and `proj` use `less{}` and `identity{}`:
`is_heap(first, last)` is `is_heap_until(first, last) == last` with `less`. -/
theorem isHeapOverload_defaults (less : α → α → Bool) (lt : α → α → Bool) (proj : α → α)
    (o : Overload) (h : o.hasComp = false ∧ o.hasProj = false) (l : List α) :
    isHeapOverload less lt proj o l = (isHeapUntil less l == endOf l) := by
  simp only [isHeapOverload]
  have hl : o.ltOf less lt proj = less := by
    funext a b
    simp only [Overload.ltOf, Overload.comp, Overload.proj, h.1, h.2, Bool.false_eq_true, reduceIte]
  rw [hl]

/-- The execution policy does not change the result ([is.heap] /2, /4, /6). -/
theorem isHeapOverload_policy_irrel (less lt : α → α → Bool) (proj : α → α)
    (ns : Namespace) (byRange comp : Bool) (l : List α) :
    isHeapOverload less lt proj ⟨ns, true, byRange, comp, true⟩ l
      = isHeapOverload less lt proj ⟨ns, false, byRange, comp, true⟩ l := rfl

/-- The range overload returns what the iterator-pair overload returns on
`[begin(r), end(r))`. -/
theorem isHeapOverload_range (less lt : α → α → Bool) (proj : α → α) (ns : Namespace)
    (par : Bool) (r : List α) :
    isHeapOverload less lt proj ⟨ns, par, true, true, true⟩ r
      = isHeapOverload less lt proj ⟨ns, par, false, true, true⟩
        (sliceOf r (beginOf r) (endOf r)) := by
  rw [sliceOf_begin_end]
  rfl

/-- Every `is_heap` overload delegates to an `is_heap_until` overload with the
same parameters. -/
theorem isHeapOverload_delegates (o : Overload) (ho : o ∈ heapTestOverloads) :
    ∃ o' : Overload, o' ∈ heapTestOverloads ∧ ForwardsParams o o' ∧ o'.byRange = o.byRange :=
  ⟨o, ho, ⟨rfl, rfl, rfl⟩, rfl⟩

/-! ## Checks -/

#guard isSortedOverload (fun a b => decide (a < b)) (fun a b => false) id ⟨.std, false, false, false, false⟩ [1, 2, 3] == true
#guard isSortedOverload (fun a b => decide (a < b)) (fun a b => false) id ⟨.std, false, false, false, false⟩ [3, 1, 2] == false
#guard isSortedOverload (fun a b => false) (fun a b => decide (a > b)) id ⟨.std, false, false, true, false⟩ [3, 2, 1] == true
#guard isHeapOverload (fun a b => decide (a < b)) (fun a b => false) id ⟨.std, false, false, false, false⟩ [3, 1, 2] == true
#guard isHeapOverload (fun a b => decide (a < b)) (fun a b => false) id ⟨.std, false, false, false, false⟩ [1, 3, 2] == false
#guard partialSortDelegated (fun a b => decide (a < b)) ⟨.ranges, false, true, true, true⟩ [3, 1, 2] 2 == [1, 2, 3]
#guard nthElementDelegated (fun a b => decide (a < b)) ⟨.ranges, true, true, true, true⟩ [3, 1, 2] 1 == [1, 2, 3]
#guard inplaceMergeDelegated (fun a b => decide (a < b)) ⟨.ranges, false, true, true, true⟩ [1, 3, 2, 4] 2 == [1, 2, 3, 4]
#guard sliceOf [1, 2, 3, 4] 1 3 == [2, 3]
#guard isSortedUntilCount (fun a b => decide (a < b)) [1, 3, 2, 4] == 2
#guard isSortedUntilCount (fun a b => decide (a < b)) [1, 2, 3] == 2

end CppStd.Algorithms.Part05
