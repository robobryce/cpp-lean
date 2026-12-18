import CppStd.Algorithms.Part03.Scan2

/-!
# [alg.contains], [alg.find], [alg.find.last], [alg.find.end], [alg.find.first.of],
# [alg.adjacent.find], [alg.count], [alg.mismatch], [alg.equal],
# [alg.is.permutation]

Ranges `[first, last)` are lists; an iterator is a position `k`, with `last`
modelled by the position `xs.length` and positions `≥ xs.length` all
denoting `last`. Each algorithm returns its result together with the number
of evaluations of its expression `E`, so that a Complexity paragraph is a
statement about the second component: every evaluation applies the predicate
once and every projection once.
-/

namespace CppStd.Algorithms.Part03

/-! ## [alg.contains] Contains -/

/-- The four overloads of `ranges::contains` and the four of
`ranges::contains_subrange` of the synopsis of [alg.contains]. -/
def containsOverloads : List Overload :=
  [ mkOverload2 "contains" .ranges false .input false false false true,
    mkOverload2 "contains" .ranges false .input true false false true,
    mkOverload2 "contains" .ranges true .randomAccess false false false true,
    mkOverload2 "contains" .ranges true .randomAccess true false false true,
    mkOverload2 "contains_subrange" .ranges false .forward false false true true,
    mkOverload2 "contains_subrange" .ranges false .forward true false true true,
    mkOverload2 "contains_subrange" .ranges true .randomAccess false false true true,
    mkOverload2 "contains_subrange" .ranges true .randomAccess true false true true ]

example : Overload.WellFormedAll containsOverloads ∧
    (containsOverloads.map Overload.parallel) = [false, false, true, true, false, false, true, true]
    ∧ (containsOverloads.map Overload.category) =
      [.input, .input, .randomAccess, .randomAccess, .forward, .forward, .randomAccess, .randomAccess] := by
  refine ⟨(allWellFormed_iff _).mp (by decide), by decide⟩

/-- [alg.contains]/1: `ranges::contains(first, last, value, proj)` is
`ranges::find(first, last, value, proj) != last`; the result and the number of
applications of the predicate and projection. -/
def contains (proj : α → α) (value : α) [DecidableEq α] (xs : List α) : Bool × Nat :=
  let r := scan (fun k => At (fun x => proj x == value) xs k) xs.length 0
  (decide (r.1 != xs.length), r.2)

/-- [alg.contains]/1: `true` iff some element of the range projects to `value`. -/
theorem contains_iff (proj : α → α) (value : α) [DecidableEq α] (xs : List α) :
    (contains proj value xs).1 = true ↔ ∃ k, k < xs.length ∧ At (fun x => proj x == value) xs k = true := by
  simp only [contains, decide_eq_true_eq, bne_iff_ne]
  have h := scan_first (fun k => At (fun x => proj x == value) xs k) xs.length 0
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h3 h4
  simp only [Nat.zero_add] at h2 h4
  constructor
  · intro hc
    rcases h4 with h4 | h4
    · exact ⟨_, by omega, h4⟩
    · rw [h4] at hc; simp at hc
  · rintro ⟨k, hk, hk'⟩
    have hne : (scan (fun k => At (fun x => proj x == value) xs k) xs.length 0).1 ≠ xs.length := by
      intro he
      rw [he] at h3
      have := h3 k (Nat.zero_le k) hk
      rw [hk'] at this
      simp at this
    exact hne

/-- [alg.contains]/1: `ranges::contains(first, last, value, proj)` is
`ranges::find(first, last, value, proj) != last`, with the same number of
applications of the predicate and projection. -/
theorem contains_eq_find (proj : α → α) (value : α) [DecidableEq α] (xs : List α) :
    (contains proj value xs).1 =
      decide ((scan (fun k => At (fun x => proj x == value) xs k) xs.length 0).1 != xs.length) := by
  simp only [contains]

/-! ## [alg.find] Find -/

/-- The overloads of the synopsis of [alg.find]: `find` (two `std` forms and the
`ranges` forms for each of the four iterator categories, with and without a
projection), `find_if` and `find_if_not`. -/
def findOverloads : List Overload :=
  [ mkOverload2 "find" .std false .input false false false false,
    mkOverload2 "find" .std false .input false false true false,
    mkOverload2 "find" .ranges false .input true false false true,
    mkOverload2 "find" .ranges false .forward true false false true,
    mkOverload2 "find" .ranges false .bidirectional true false false true,
    mkOverload2 "find" .ranges false .randomAccess true false false true,
    mkOverload2 "find" .ranges false .input true false true false,
    mkOverload2 "find" .ranges false .forward true false true false,
    mkOverload2 "find" .ranges false .bidirectional true false true false,
    mkOverload2 "find" .ranges false .randomAccess true false true false,
    mkOverload2 "find_if" .std false .input false false true false,
    mkOverload2 "find_if" .ranges false .input true false true false,
    mkOverload2 "find_if" .ranges false .forward true false true false,
    mkOverload2 "find_if" .ranges false .bidirectional true false true false,
    mkOverload2 "find_if" .ranges false .randomAccess true false true false,
    mkOverload2 "find_if_not" .std false .input false false true false,
    mkOverload2 "find_if_not" .ranges false .input true false true false,
    mkOverload2 "find_if_not" .ranges false .forward true false true false,
    mkOverload2 "find_if_not" .ranges false .bidirectional true false true false,
    mkOverload2 "find_if_not" .ranges false .randomAccess true false true false ]

example : Overload.WellFormedAll findOverloads ∧ findOverloads.length = 20 ∧
    (findOverloads.map Overload.byRange) =
      [false, false, true, true, true, true, true, true, true, true,
        false, true, true, true, true, false, true, true, true, true] := by
  refine ⟨(allWellFormed_iff _).mp (by decide), by decide, by decide⟩

/-- [alg.find]/2: the expression `E` of an overload, applied to an element. -/
def findE (o : Overload) (k : FindKind) [DecidableEq α] (pred : α → Bool) (proj : α → α)
    (value : α) (x : α) : Bool :=
  if o.hasProj = true then k.EProjected pred proj value x else k.E pred value x

theorem findE_std (o : Overload) (k : FindKind) [DecidableEq α] (h : o.hasProj = false)
    (pred : α → Bool) (proj : α → α) (value : α) (x : α) :
    findE o k pred proj value x = k.E pred value x := by simp [findE, h]

theorem findE_ranges (o : Overload) (k : FindKind) [DecidableEq α] (h : o.hasProj = true)
    (pred : α → Bool) (proj : α → α) (value : α) (x : α) :
    findE o k pred proj value x = k.EProjected pred proj value x := by simp [findE, h]

/-- [alg.find]/1: `find(first, last, ...)` returns the first position `k` in
`[0, xs.length)` at which `E` holds, or `xs.length` (position `last`), and the
number of evaluations of `E` (one per examined element). -/
def findPos (E : α → Bool) (xs : List α) : Nat × Nat := scan (fun k => At E xs k) xs.length 0

theorem findPos_returns (E : α → Bool) (xs : List α) :
    FirstAt (fun k => At E xs k) xs.length 0 (findPos E xs).1 := by
  simp only [findPos]
  simpa only [Nat.zero_add] using scan_first (fun k => At E xs k) xs.length 0

theorem findPos_cases (E : α → Bool) (xs : List α) :
    ((At E xs (findPos E xs).1 = true ∧ ∀ k, k < (findPos E xs).1 → At E xs k = false) ∨
      ((findPos E xs).1 = xs.length ∧ ∀ k, k < xs.length → At E xs k = false)) := by
  obtain ⟨h1, h2, h3, h4⟩ := findPos_returns E xs
  simp only [Nat.zero_le] at h1
  rcases h4 with h4 | h4
  · exact Or.inl ⟨h4, fun k hk => h3 k (Nat.zero_le k) hk⟩
  · exact Or.inr ⟨h4, fun k hk => h3 k (Nat.zero_le k) (by rw [h4]; exact hk)⟩

/-- [alg.find]/3: at most `last - first` applications of the predicate. -/
theorem findPos_complexity (E : α → Bool) (xs : List α) : (findPos E xs).2 ≤ xs.length := by
  simp only [findPos]; exact scan_cost_le _ _ _

/-- [alg.find]/1 for an overload of the synopsis: the position and the number of
evaluations of the expression `E` of that overload. -/
def findOf (o : Overload) (k : FindKind) [DecidableEq α] (pred : α → Bool) (proj : α → α)
    (value : α) (xs : List α) : Nat × Nat := findPos (findE o k pred proj value) xs

theorem findOf_returns (o : Overload) (k : FindKind) [DecidableEq α] (pred : α → Bool) (proj : α → α)
    (value : α) (xs : List α) :
    FirstAt (fun n => At (findE o k pred proj value) xs n) xs.length 0 (findOf o k pred proj value xs).1 :=
  findPos_returns _ _

theorem findOf_complexity (o : Overload) (k : FindKind) [DecidableEq α] (pred : α → Bool) (proj : α → α)
    (value : α) (xs : List α) : (findOf o k pred proj value xs).2 ≤ xs.length :=
  findPos_complexity _ _

/-- [alg.find]/5 (Remarks): `find_if_not(first, last, pred)` is `find_if` with the
negated predicate. -/
theorem findIfNot_eq (pred : α → Bool) [DecidableEq α] (xs : List α) (o : Overload) (proj : α → α)
    (value : α) (ho : o.hasProj = false) :
    findOf o .byPredNot (fun x => pred x) proj value xs = findOf o .byPred (fun x => !pred x) proj value xs := by
  unfold findOf findE
  rw [ho]
  simp [FindKind.E]

/-! ## [alg.find.last] `find_last` -/

/-- The overloads of the synopsis of [alg.find.last]: `find_last` (two `std`
forms and the `ranges` forms for each category, with and without a projection). -/
def findLastOverloads : List Overload :=
  [ mkOverload2 "find_last" .std false .input false false false false,
    mkOverload2 "find_last" .std false .input false false true false,
    mkOverload2 "find_last" .ranges false .input true false false true,
    mkOverload2 "find_last" .ranges false .forward true false false true,
    mkOverload2 "find_last" .ranges false .bidirectional true false false true,
    mkOverload2 "find_last" .ranges false .randomAccess true false false true,
    mkOverload2 "find_last" .ranges false .input true false true false,
    mkOverload2 "find_last" .ranges false .forward true false true false,
    mkOverload2 "find_last" .ranges false .bidirectional true false true false,
    mkOverload2 "find_last" .ranges false .randomAccess true false true false ]

example : Overload.WellFormedAll findLastOverloads ∧ findLastOverloads.length = 10 ∧
    (findLastOverloads.map Overload.category) =
      [.input, .input, .input, .forward, .bidirectional, .randomAccess,
        .input, .forward, .bidirectional, .randomAccess] := by
  refine ⟨(allWellFormed_iff _).mp (by decide), by decide, by decide⟩

/-- [alg.find.last]/2: the last position `r` in `[0, xs.length]` at which `E`
holds, or `xs.length` if there is none, and the number of evaluations of `E`. -/
def findLastPos (E : α → Bool) (xs : List α) : Nat × Nat := scanLast (fun k => At E xs k) xs.length 0

theorem findLastPos_returns (E : α → Bool) (xs : List α) :
    LastAt (fun k => At E xs k) xs.length 0 (findLastPos E xs).1 := by
  simp only [findLastPos]
  simpa only [Nat.zero_add] using scanLast_last (fun k => At E xs k) xs.length 0

theorem findLastPos_cases (E : α → Bool) (xs : List α) :
    ((At E xs (findLastPos E xs).1 = true ∧ (findLastPos E xs).1 < xs.length) ∨
      ((findLastPos E xs).1 = xs.length ∧ ∀ k, k < xs.length → At E xs k = false)) := by
  obtain ⟨h1, h2, h3, h4⟩ := findLastPos_returns E xs
  rcases h3 with h3 | h3
  · exact Or.inl h3
  · exact Or.inr ⟨h3.1, fun k hk => h3.2 k (Nat.zero_le k) hk⟩

/-- [alg.find.last]/3: at most `last - first` applications of the predicate. -/
theorem findLastPos_complexity (E : α → Bool) (xs : List α) :
    (findLastPos E xs).2 ≤ xs.length := by
  simp only [findLastPos]; exact scanLast_cost_le _ _ _

/-- [alg.find.last]/1: returns `{last, last}` if there is no such element,
otherwise `{i, i + 1}` where `i` is the last such element. -/
def findLastSubrange (E : α → Bool) (xs : List α) : Nat × Nat :=
  if (findLastPos E xs).1 = xs.length then (xs.length, xs.length)
  else ((findLastPos E xs).1, (findLastPos E xs).1 + 1)

theorem findLastSubrange_fst (E : α → Bool) (xs : List α) : (findLastSubrange E xs).1 = (findLastPos E xs).1 := by
  simp only [findLastSubrange]
  split
  · next h => exact h.symm
  · rfl

theorem findLastSubrange_snd (E : α → Bool) (xs : List α) :
    (findLastSubrange E xs).2 = (findLastPos E xs).1 + if (findLastPos E xs).1 = xs.length then 0 else 1 := by
  simp only [findLastSubrange]
  split
  · next h => simp [h]
  · next h => simp [h]

/-- The pattern condition at offset `n` from position `i`: `pred(*(i + n), *(first2 + n))`;
out-of-range positions on either side give `false`. -/
def Pat (c : α → β → Bool) (xs : List α) (ys : List β) (i n : Nat) : Bool :=
  AtIdx c xs ys (i + n) n

/-! ## [alg.find.end] `find_end` -/

/-- The overloads of the synopsis of [alg.find.end] (`ranges` only; `find_end`
is not required to be `constexpr`): `find_end(first1, last1, first2, last2, pred)`
and `find_end(first1, last1, first2, last2, value, pred, proj)` for each category. -/
def findEndOverloads : List Overload :=
  [ mkOverload2 "find_end" .ranges false .forward true false true false,
    mkOverload2 "find_end" .ranges false .bidirectional true false true false,
    mkOverload2 "find_end" .ranges false .randomAccess true false true false,
    mkOverload2 "find_end" .ranges false .input true false true false,
    mkOverload2 "find_end" .ranges false .forward true false true true,
    mkOverload2 "find_end" .ranges false .bidirectional true false true true,
    mkOverload2 "find_end" .ranges false .randomAccess true false true true,
    mkOverload2 "find_end" .ranges false .input true false true true ]

example : Overload.WellFormedAll findEndOverloads ∧ findEndOverloads.length = 8 ∧
    (findEndOverloads.map Overload.byRange) = [true, true, true, true, true, true, true, true] := by
  refine ⟨(allWellFormed_iff _).mp (by decide), by decide, by decide⟩

/-- [alg.find.end]/2: whether the sequence `ys` occurs in `xs` starting at `i`
(every `n < ys.length` satisfies `pred(*(i + n), *(first2 + n))`), and the
number of comparisons: `min(ys.length, xs.length - i)` at most. -/
def matchesAt (c : α → β → Bool) (xs : List α) (ys : List β) (i : Nat) : Bool × Nat :=
  matchN (fun n => Pat c xs ys i n) ys.length 0

theorem matchesAt_iff (c : α → β → Bool) (xs : List α) (ys : List β) (i : Nat) :
    (matchesAt c xs ys i).1 = true ↔ ∀ n, n < ys.length → Pat c xs ys i n = true := by
  simp only [matchesAt]
  simpa only [Pat, Nat.zero_add] using matchN_iff (fun n => AtIdx c xs ys (i + n) n) ys.length 0

theorem matchesAt_cost (c : α → β → Bool) (xs : List α) (ys : List β) (i : Nat) :
    (matchesAt c xs ys i).2 ≤ ys.length := matchN_cost _ _ _

/-- [alg.find.end]/1: the last position `i` in `[0, xs.length - ys.length]` such
that `ys` occurs at `i`, or `xs.length` if there is none (also when the pattern
is longer than the range); with the number of comparisons. -/
def findEnd (c : α → β → Bool) (xs : List α) (ys : List β) : Nat × Nat :=
  if ys.length ≤ xs.length then
    findLastFrom (matchesAt c xs ys) (xs.length - ys.length + 1) 0
  else (xs.length, 0)

theorem findEnd_returns (c : α → β → Bool) (xs : List α) (ys : List β) (h : ys.length ≤ xs.length) :
    LastAt (fun k => (matchesAt c xs ys k).1) (xs.length - ys.length + 1) 0 (findEnd c xs ys).1 := by
  simp only [findEnd, if_pos h]
  simpa only [Nat.zero_add] using findLastFrom_last (matchesAt c xs ys) (xs.length - ys.length + 1) 0

theorem findEnd_last (c : α → β → Bool) (xs : List α) (ys : List β) (h : xs.length < ys.length) :
    (findEnd c xs ys).1 = xs.length := by
  have h' : ¬ ys.length ≤ xs.length := by omega
  simp only [findEnd, if_neg h']

/-- [alg.find.end]/1: returns `{last1, last1}` if no such position exists, else
`{i, i + (last2 - first2)}` for the last such `i`. -/
def findEndSubrange (c : α → β → Bool) (xs : List α) (ys : List β) : Nat × Nat :=
  if (findEnd c xs ys).1 = xs.length then (xs.length, xs.length)
  else ((findEnd c xs ys).1, (findEnd c xs ys).1 + ys.length)

theorem findEndSubrange_fst (c : α → β → Bool) (xs : List α) (ys : List β) :
    (findEndSubrange c xs ys).1 = (findEnd c xs ys).1 := by
  simp only [findEndSubrange]
  split
  · next h => rw [h]
  · rfl

/-- [alg.find.end]/3: at most `(last1 - first1 - last2 + first2 + 1) * (last2 - first2)`
applications of the predicate (when the pattern is not longer than the range). -/
theorem findEnd_complexity (c : α → β → Bool) (xs : List α) (ys : List β) :
    (findEnd c xs ys).2 ≤ ys.length * (xs.length - ys.length + 1) := by
  simp only [findEnd]
  split
  · exact findLastFrom_cost_le _ _ (fun k => matchesAt_cost c xs ys k) _ _
  · simp

/-! ## [alg.find.first.of] `find_first_of` -/

/-- The overloads of the synopsis of [alg.find.first.of]: `find_first_of(first1,
last1, first2, last2, pred)` and `find_first_of(first1, last1, first2, last2,
value, pred, proj)` for each category. -/
def findFirstOfOverloads : List Overload :=
  [ mkOverload2 "find_first_of" .ranges false .input true false true false,
    mkOverload2 "find_first_of" .ranges false .forward true false true false,
    mkOverload2 "find_first_of" .ranges false .bidirectional true false true false,
    mkOverload2 "find_first_of" .ranges false .randomAccess true false true false,
    mkOverload2 "find_first_of" .ranges false .input true false true true,
    mkOverload2 "find_first_of" .ranges false .forward true false true true,
    mkOverload2 "find_first_of" .ranges false .bidirectional true false true true,
    mkOverload2 "find_first_of" .ranges false .randomAccess true false true true ]

example : Overload.WellFormedAll findFirstOfOverloads ∧ findFirstOfOverloads.length = 8 ∧
    (findFirstOfOverloads.map Overload.hasProj) = [false, false, false, false, true, true, true, true] := by
  refine ⟨(allWellFormed_iff _).mp (by decide), by decide, by decide⟩

/-- [alg.find.first.of]/2: whether some `y` in `ys` equals `xs[i]` (one comparison
per element of `ys` at most; `false` if `xs[i]` is `last1`). -/
def anyMatchAt (c : α → β → Bool) (xs : List α) (ys : List β) (k : Nat) : Bool × Nat :=
  anyN (fun j => AtIdx c xs ys k j) ys.length 0

theorem anyMatchAt_iff (c : α → β → Bool) (xs : List α) (ys : List β) (k : Nat) :
    (anyMatchAt c xs ys k).1 = true ↔ ∃ j, j < ys.length ∧ AtIdx c xs ys k j = true := by
  simp only [anyMatchAt]
  simpa only [Nat.zero_add] using anyN_iff (fun j => AtIdx c xs ys k j) ys.length 0

theorem anyMatchAt_empty (c : α → β → Bool) (xs : List α) (ys : List β) (k : Nat) (h : ys.length = 0) :
    (anyMatchAt c xs ys k).1 = false := by
  simp only [anyMatchAt, h]
  exact anyN_false (fun j hj => absurd hj (by omega))

/-- [alg.find.first.of]/1: the first position `k` in `[0, xs.length]` at which
some element of `ys` compares equal to `xs[k]`, or `xs.length`; with the number
of comparisons. -/
def findFirstOf (c : α → β → Bool) (xs : List α) (ys : List β) : Nat × Nat :=
  findFrom (anyMatchAt c xs ys) xs.length 0

theorem findFirstOf_returns (c : α → β → Bool) (xs : List α) (ys : List β) :
    FirstAt (fun k => (anyMatchAt c xs ys k).1) xs.length 0 (findFirstOf c xs ys).1 := by
  simp only [findFirstOf]
  simpa only [Nat.zero_add] using findFrom_first (anyMatchAt c xs ys) xs.length 0

theorem findFirstOf_complexity (c : α → β → Bool) (xs : List α) (ys : List β) :
    (findFirstOf c xs ys).2 ≤ ys.length * xs.length := by
  simp only [findFirstOf]
  have h := findFrom_cost_le (anyMatchAt c xs ys) ys.length (fun k => anyN_cost _ _ _) xs.length 0
  simpa only [Nat.zero_add] using h

/-- [alg.find.first.of]/1 (Returns): returns `last1` if `[first2, last2)` is empty. -/
theorem findFirstOf_last (c : α → β → Bool) (xs : List α) (ys : List β) (h : ys.length = 0) :
    (findFirstOf c xs ys).1 = xs.length := by
  obtain ⟨h1, h2, h3, h4⟩ := findFirstOf_returns c xs ys
  dsimp only at h4
  rcases h4 with h4 | h4
  · rw [anyMatchAt_empty c xs ys _ h] at h4; simp at h4
  · exact h4

/-! ## [alg.adjacent.find] `adjacent_find` -/

/-- The overloads of the synopsis of [alg.adjacent.find]: `adjacent_find(first,
last, pred)` and `adjacent_find(first, last)` for each category. -/
def adjacentFindOverloads : List Overload :=
  [ mkOverload2 "adjacent_find" .ranges false .input true false true false,
    mkOverload2 "adjacent_find" .ranges false .forward true false true false,
    mkOverload2 "adjacent_find" .ranges false .bidirectional true false true false,
    mkOverload2 "adjacent_find" .ranges false .randomAccess true false true false,
    mkOverload2 "adjacent_find" .ranges false .input true false false false,
    mkOverload2 "adjacent_find" .ranges false .forward true false false false,
    mkOverload2 "adjacent_find" .ranges false .bidirectional true false false false,
    mkOverload2 "adjacent_find" .ranges false .randomAccess true false false false ]

example : Overload.WellFormedAll adjacentFindOverloads ∧ adjacentFindOverloads.length = 8 ∧
    (adjacentFindOverloads.map Overload.hasPred) = [true, true, true, true, false, false, false, false] := by
  refine ⟨(allWellFormed_iff _).mp (by decide), by decide, by decide⟩

/-- [alg.adjacent.find]/1: the first position `n` in `[0, xs.length - 1)` such
that `E n` holds for `E n` = `pred(*(first + n), *(first + n + 1))`, or `last`
if there is none; with the number of evaluations. -/
def adjacentFind (E : Nat → Bool) (xs : List α) : Nat × Nat :=
  if 1 < xs.length then scan E (xs.length - 1) 0 else (xs.length, 0)

theorem adjacentFind_returns (E : Nat → Bool) (xs : List α) (h : 1 < xs.length) :
    FirstAt E (xs.length - 1) 0 (adjacentFind E xs).1 := by
  simp only [adjacentFind, if_pos h]
  simpa only [Nat.zero_add] using scan_first E (xs.length - 1) 0

theorem adjacentFind_last (E : Nat → Bool) (xs : List α) (h : xs.length ≤ 1) :
    adjacentFind E xs = (xs.length, 0) := by
  have h' : ¬ 1 < xs.length := by omega
  simp only [adjacentFind, if_neg h']

/-- [alg.adjacent.find]/3: exactly `min(r + 1, last - first - 1)` applications of
the predicate, where `r` is the returned position (when `last - first > 1`). -/
theorem adjacentFind_complexity (E : Nat → Bool) (xs : List α) (h : 1 < xs.length) :
    (adjacentFind E xs).2 = min ((adjacentFind E xs).1 + 1) (xs.length - 1) := by
  simp only [adjacentFind, if_pos h]
  exact scan_cost_min E (xs.length - 1) (by omega)

theorem adjacentFind_complexity_le (E : Nat → Bool) (xs : List α) :
    (adjacentFind E xs).2 ≤ xs.length := by
  simp only [adjacentFind]
  split
  · next h => have := scan_cost_le E (xs.length - 1) 0; omega
  · simp

/-! ## [alg.count] `count` -/

/-- The overloads of the synopsis of [alg.count]: `count(first, last, value)` (two
`std` forms and the `ranges` forms), `count(first, last, value, pred)` and
`count(first, last, value, pred, proj)`. -/
def countOverloads : List Overload :=
  [ mkOverload2 "count" .std false .input false false false false,
    mkOverload2 "count" .std false .input false false false true,
    mkOverload2 "count" .ranges false .input true false false false,
    mkOverload2 "count" .ranges false .forward true false false false,
    mkOverload2 "count" .ranges false .bidirectional true false false false,
    mkOverload2 "count" .ranges false .randomAccess true false false false,
    mkOverload2 "count" .ranges false .input true false true false,
    mkOverload2 "count" .ranges false .forward true false true false,
    mkOverload2 "count" .ranges false .bidirectional true false true false,
    mkOverload2 "count" .ranges false .randomAccess true false true false,
    mkOverload2 "count" .ranges false .input true false true true,
    mkOverload2 "count" .ranges false .randomAccess true false true true ]

example : Overload.WellFormedAll countOverloads ∧ countOverloads.length = 12 ∧
    (countOverloads.map Overload.name) = List.replicate 12 "count" := by
  refine ⟨(allWellFormed_iff _).mp (by decide), by decide, by decide⟩

/-- [alg.count]/1: the number of positions `k` in `[0, xs.length)` at which `E`
holds, and the number of evaluations of `E` (exactly `last - first`). -/
def countPos (E : α → Bool) (xs : List α) : Nat × Nat := countN (fun k => At E xs k) xs.length 0

theorem countPos_returns (E : α → Bool) (xs : List α) :
    (countPos E xs).1 = xs.countP E := by
  simp only [countPos]
  have h := countN_count (fun k => At E xs k) xs.length 0
  exact h.trans (countOf_eq_countP E xs)

theorem countPos_complexity (E : α → Bool) (xs : List α) : (countPos E xs).2 = xs.length := by
  simp only [countPos]; exact countN_cost _ _ _

/-- [alg.count]/2: the expression of an overload, applied to an element:
`e == value`, `pred(e, value)` or `pred(proj(e), value)`. -/
def countE (o : Overload) [DecidableEq α] (pred : α → α → Bool) (proj : α → α) (value : α) (x : α) : Bool :=
  if o.hasProj = true then pred (proj x) value else if o.hasPred = true then pred x value else x == value

/-- [alg.count]/1 for an overload of the synopsis. -/
def countOf' (o : Overload) [DecidableEq α] (pred : α → α → Bool) (proj : α → α) (value : α)
    (xs : List α) : Nat × Nat := countPos (countE o pred proj value) xs

theorem countOf_returns (o : Overload) [DecidableEq α] (pred : α → α → Bool) (proj : α → α)
    (value : α) (xs : List α) :
    (countOf' o pred proj value xs).1 = xs.countP (countE o pred proj value) :=
  countPos_returns _ _

theorem countOf_complexity (o : Overload) [DecidableEq α] (pred : α → α → Bool) (proj : α → α)
    (value : α) (xs : List α) : (countOf' o pred proj value xs).2 = xs.length :=
  countPos_complexity _ _

/-! ## [alg.mismatch] Mismatch -/

/-- The overloads of the synopsis of [alg.mismatch]: `mismatch(first1, last1,
first2, last2, pred)` (the two `std` forms and the `ranges` forms) and
`mismatch(first1, last1, first2, last2, pred, proj1, proj2)`. -/
def mismatchOverloads : List Overload :=
  [ mkOverload2 "mismatch" .std false .input false true true false,
    mkOverload2 "mismatch" .std false .input false true false false,
    mkOverload2 "mismatch" .ranges false .input true false true false,
    mkOverload2 "mismatch" .ranges false .forward true false true false,
    mkOverload2 "mismatch" .ranges false .bidirectional true false true false,
    mkOverload2 "mismatch" .ranges false .randomAccess true false true false,
    mkOverload2 "mismatch" .ranges false .input true false false false,
    mkOverload2 "mismatch" .ranges false .forward true false false false,
    mkOverload2 "mismatch" .ranges false .bidirectional true false false false,
    mkOverload2 "mismatch" .ranges false .randomAccess true false false false,
    mkOverload2 "mismatch" .ranges false .input true false true true,
    mkOverload2 "mismatch" .ranges false .randomAccess true false true true ]

example : Overload.WellFormedAll mismatchOverloads ∧ mismatchOverloads.length = 12 ∧
    (mismatchOverloads.map Overload.first2Only) = [true, true, false, false, false, false,
      false, false, false, false, false, false] := by
  refine ⟨(allWellFormed_iff _).mp (by decide), by decide, by decide⟩

/-- `first2 == last2` is allowed: the second range may be empty, and then
mismatch reports the first position of the first range. -/
theorem At2_false (xs : List α) (ys : List β) (k : Nat) : At2 (fun (_ : α) (_ : β) => false) xs ys k = false := by
  unfold At2
  split <;> simp

theorem mismatch_last2 (xs ys : List α) (h : xs.length ≤ ys.length) :
    (scan (fun n => At2 (fun (_ : α) (_ : α) => false) xs ys n) (min xs.length ys.length) 0).1 = xs.length := by
  have hf := scan_first (fun n => At2 (fun (_ : α) (_ : α) => false) xs ys n) (min xs.length ys.length) 0
  obtain ⟨h1, h2, h3, h4⟩ := hf
  simp only [Nat.zero_add] at h2 h4
  rw [Nat.min_eq_left h] at h4
  rw [Nat.min_eq_left h]
  rcases h4 with h4 | h4
  · rw [At2_false] at h4; simp at h4
  · exact h4

/-- [alg.mismatch]/1, /4: the smallest `n` in `[0, N]` with `E n`, where `E n` is
`pred(*(first1 + n), *(first2 + n))` (positions at or beyond `last2` give `false`), or `N`. -/
def mismatchPos (E : Nat → Bool) (N : Nat) : Nat × Nat := scan E N 0

theorem mismatchPos_returns (E : Nat → Bool) (N : Nat) :
    FirstAt E N 0 (mismatchPos E N).1 := by
  simp only [mismatchPos]
  simpa only [Nat.zero_add] using scan_first E N 0

theorem mismatchPos_cases (E : Nat → Bool) (N : Nat) :
    (E (mismatchPos E N).1 = true ∧ ∀ k, k < (mismatchPos E N).1 → E k = false) ∨
      ((mismatchPos E N).1 = N ∧ ∀ k, k < N → E k = false) := by
  obtain ⟨h1, h2, h3, h4⟩ := mismatchPos_returns E N
  simp only [Nat.zero_le] at h1
  rcases h4 with h4 | h4
  · exact Or.inl ⟨h4, fun k hk => h3 k (Nat.zero_le k) hk⟩
  · exact Or.inr ⟨h4, fun k hk => h3 k (Nat.zero_le k) (by rw [h4]; exact hk)⟩

theorem mismatchPos_complexity (E : Nat → Bool) (N : Nat) : (mismatchPos E N).2 ≤ N :=
  scan_cost_le E N 0

/-- [alg.mismatch]/1 (Returns): `{first1 + n, first2 + n}` where `n` is the
position found by `mismatchPos`. -/
def mismatchResult (E : Nat → Bool) (N : Nat) : Nat × Nat :=
  ((mismatchPos E N).1, (mismatchPos E N).1)

/-- [alg.mismatch]/1 for a comparison of two lists: `N = min(last1 - first1,
last2 - first2)`, except for the `std` overload with only `first2`, where the
second range is `take(last1 - first1, r2)`. -/
def mismatchOf (o : Overload) (c : α → α → Bool) (xs ys : List α) : Nat × Nat :=
  mismatchPos (fun n => At2 c xs (if o.first2Only then ys.take xs.length else ys) n)
    (min xs.length (if o.first2Only then ys.take xs.length else ys).length)

theorem mismatchOf_returns (o : Overload) (c : α → α → Bool) (xs ys : List α) :
    FirstAt (fun n => At2 c xs (if o.first2Only then ys.take xs.length else ys) n)
      (min xs.length (if o.first2Only then ys.take xs.length else ys).length) 0 (mismatchOf o c xs ys).1 :=
  mismatchPos_returns _ _

theorem mismatchOf_complexity (o : Overload) (c : α → α → Bool) (xs ys : List α) :
    (mismatchOf o c xs ys).2 ≤ min xs.length (if o.first2Only then ys.take xs.length else ys).length :=
  mismatchPos_complexity _ _

/-- [alg.mismatch]/4 for a comparison of two lists: when a mismatch is found its
position is below `N = min(last1 - first1, last2 - first2)`, since positions `≥ N`
compare a non-existent element (and give `false`). -/
theorem At2_ge_right (c : α → β → Bool) (xs : List α) (ys : List β) (k : Nat) (h : ¬ k < ys.length) :
    At2 c xs ys k = false := by
  unfold At2
  rw [List.getElem?_eq_none (l := ys) (i := k) (by simpa using h)]
  cases hx : xs[k]? <;> simp [hx]

theorem mismatchOf_lt (o : Overload) (c : α → α → Bool) (xs ys : List α)
    (h : At2 c xs (if o.first2Only then ys.take xs.length else ys) (mismatchOf o c xs ys).1 = true) :
    (mismatchOf o c xs ys).1 < min xs.length (if o.first2Only then ys.take xs.length else ys).length := by
  have hr := mismatchOf_returns o c xs ys
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hr
  simp only [Nat.zero_le] at hr1
  by_cases hmin : xs.length ≤ (if o.first2Only then ys.take xs.length else ys).length
  · rw [Nat.min_eq_left hmin] at hr2 ⊢
    refine Nat.lt_of_le_of_ne hr2 ?_
    intro heq
    rw [heq] at h
    rw [At2_ge c xs _ _ (by simp)] at h
    simp at h
  · rw [Nat.min_eq_right (by omega : (if o.first2Only then ys.take xs.length else ys).length ≤ xs.length)] at hr2 ⊢
    refine Nat.lt_of_le_of_ne hr2 ?_
    intro heq
    rw [heq] at h
    rw [At2_ge_right c xs _ _ (by simp)] at h
    simp at h

/-! ## [alg.equal] Equal -/

/-- The overloads of the synopsis of [alg.equal]: `equal(first1, last1, first2,
last2)` and `equal(first1, last1, first2, last2, pred)` (two `std` forms and the
`ranges` forms), and `equal(first1, last1, first2, last2, pred, proj1, proj2)`. -/
def equalOverloads : List Overload :=
  [ mkOverload2 "equal" .std false .input false false false false,
    mkOverload2 "equal" .std false .input false false true false,
    mkOverload2 "equal" .ranges false .input true false false false,
    mkOverload2 "equal" .ranges false .forward true false false false,
    mkOverload2 "equal" .ranges false .bidirectional true false false false,
    mkOverload2 "equal" .ranges false .randomAccess true false false false,
    mkOverload2 "equal" .ranges false .input true false true false,
    mkOverload2 "equal" .ranges false .forward true false true false,
    mkOverload2 "equal" .ranges false .bidirectional true false true false,
    mkOverload2 "equal" .ranges false .randomAccess true false true false,
    mkOverload2 "equal" .ranges false .input true false true true,
    mkOverload2 "equal" .ranges false .randomAccess true false true true ]

example : Overload.WellFormedAll equalOverloads ∧ equalOverloads.length = 12 ∧
    (equalOverloads.map Overload.hasPred) = [false, true, false, false, false, false,
      true, true, true, true, true, true] := by
  refine ⟨(allWellFormed_iff _).mp (by decide), by decide, by decide⟩

/-- [alg.equal]/1: `true` iff both ranges have `N` and `M` elements respectively
and `E(n)` holds for every `n < N`, where `E n` compares `*(first1 + n)` and
`*(first2 + n)`; with the number of comparisons (at most `min(N, M)`). -/
def equalRanges (c : Nat → Bool) (N M : Nat) : Bool × Nat :=
  if N = M then equalFrom c N 0 else (false, 0)

theorem equalRanges_returns (c : Nat → Bool) (N M : Nat) :
    (equalRanges c N M).1 = true ↔ N = M ∧ ∀ n, n < N → c n = true := by
  simp only [equalRanges]
  split
  · next h =>
    constructor
    · intro hc
      have := equalFrom_all (d := N) (i := 0) (by simpa using hc)
      exact ⟨h, fun n hn => by simpa only [Nat.zero_add] using this n hn⟩
    · rintro ⟨_, hall⟩
      exact equalFrom_true (d := N) (i := 0) (fun n hn => by simpa only [Nat.zero_add] using hall n hn)
  · next h =>
    constructor
    · intro hc; simp at hc
    · rintro ⟨h', _⟩; exact absurd h' h

theorem equalRanges_false (c : Nat → Bool) (N M : Nat) (h : N ≠ M) : (equalRanges c N M).1 = false := by
  simp only [equalRanges, if_neg h]

/-- [alg.equal]/4: at most `min(N, M)` applications of the predicate; no
applications if the lengths differ. -/
theorem equalRanges_complexity (c : Nat → Bool) (N M : Nat) :
    (equalRanges c N M).2 ≤ min N M := by
  simp only [equalRanges]
  split
  · next h => rw [h]; have := equalFrom_cost c M 0; simpa using this
  · simp

/-- [alg.equal]/1 for a comparison of two lists: `E n` compares `xs[n]` and `ys[n]`
(positions at or beyond either `last` give `false`). -/
def equalOf (o : Overload) (c : α → α → Bool) (xs ys : List α) : Bool × Nat :=
  equalRanges (fun n => At2 c xs ys n) xs.length ys.length

theorem equalOf_returns (o : Overload) (c : α → α → Bool) (xs ys : List α) :
    (equalOf o c xs ys).1 = true ↔ xs.length = ys.length ∧
      ∀ n, n < xs.length → At2 c xs ys n = true :=
  equalRanges_returns _ _ _

theorem equalOf_complexity (o : Overload) (c : α → α → Bool) (xs ys : List α) :
    (equalOf o c xs ys).2 ≤ min xs.length ys.length :=
  equalRanges_complexity _ _ _

theorem equalOf_complexity_zero (o : Overload) (c : α → α → Bool) (xs ys : List α) (h : xs.length ≠ ys.length) :
    (equalOf o c xs ys).2 = 0 := by
  simp only [equalOf, equalRanges, if_neg h]

/-! ## [alg.is.permutation] `is_permutation` -/

/-- The overloads of the synopsis of [alg.is.permutation]: `is_permutation(first1,
last1, first2, last2)` and `is_permutation(first1, last1, first2, last2, pred)`
(the two `std` forms and the `ranges` forms for each category). -/
def isPermutationOverloads : List Overload :=
  [ mkOverload2 "is_permutation" .std false .input false false false false,
    mkOverload2 "is_permutation" .std false .input false false true false,
    mkOverload2 "is_permutation" .ranges false .input true false false false,
    mkOverload2 "is_permutation" .ranges false .forward true false false false,
    mkOverload2 "is_permutation" .ranges false .bidirectional true false false false,
    mkOverload2 "is_permutation" .ranges false .randomAccess true false false false,
    mkOverload2 "is_permutation" .ranges false .input true false true false,
    mkOverload2 "is_permutation" .ranges false .forward true false true false,
    mkOverload2 "is_permutation" .ranges false .bidirectional true false true false,
    mkOverload2 "is_permutation" .ranges false .randomAccess true false true false ]

example : Overload.WellFormedAll isPermutationOverloads ∧ isPermutationOverloads.length = 10 ∧
    (isPermutationOverloads.map Overload.byRange) = [false, false, true, true, true, true, true, true, true, true] := by
  refine ⟨(allWellFormed_iff _).mp (by decide), by decide, by decide⟩

/-- Elementwise agreement of `xs` and `ys` under `c`. -/
def ListEq (c : α → α → Bool) (xs ys : List α) : Prop :=
  xs.length = ys.length ∧ ∀ n, n < xs.length → At2 c xs ys n = true

/-- [alg.is.permutation]/1 (Returns): `true` if `xs` and `ys` have the same length
and there is a permutation of `xs` that agrees elementwise with `ys`. -/
def IsPermutationSpec (c : α → α → Bool) (xs ys : List α) (b : Bool) : Prop :=
  b = true ↔ xs.length = ys.length ∧ ∃ ys', ys'.Perm ys ∧ ListEq c xs ys'

theorem decide_Classical (p : Prop) : @decide p (Classical.propDecidable p) = true ↔ p :=
  Iff.of_eq (@decide_eq_true_eq p (Classical.propDecidable p))

/-- [alg.is.permutation]/1: a `decide`d implementation of the specification. -/
noncomputable def isPermutation (c : α → α → Bool) (xs ys : List α) : Bool :=
  @decide _ (Classical.propDecidable (xs.length = ys.length ∧ ∃ ys', ys'.Perm ys ∧ ListEq c xs ys'))

theorem isPermutation_spec (c : α → α → Bool) (xs ys : List α) :
    IsPermutationSpec c xs ys (isPermutation c xs ys) := by
  unfold IsPermutationSpec
  constructor
  · intro h
    unfold isPermutation at h
    exact (decide_Classical _).mp h
  · intro h
    show @decide _ (Classical.propDecidable (xs.length = ys.length ∧ ∃ ys', ys'.Perm ys ∧ ListEq c xs ys')) = true
    exact (decide_Classical _).mpr h

end CppStd.Algorithms.Part03
