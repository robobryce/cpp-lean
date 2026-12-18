import CppStd.Algorithms.Part03.Find

/-!
# [alg.search], [alg.starts.with], [alg.ends.with]

Continues `CppStd.Algorithms.Part03.Find`: `search`, `search_n` and the `ranges`
`search` with a searcher ([alg.search]), then `starts_with` and `ends_with`.
Ranges are lists, iterators are positions and each algorithm returns its
result together with the number of evaluations of its expression.
-/

namespace CppStd.Algorithms.Part03

/-! ## [alg.search] Search -/

/-- The overloads of the synopsis of [alg.search]: `search(first1, last1, first2,
last2, pred)` for each category and `search(first1, last1, first2, last2, value,
pred, proj)` for each category (both `ranges`), `search_n(first, last, count,
value, pred)` and `search_n(first, last, count, value, pred, proj)` (both `std`
and `ranges`), and `search` with a searcher (`ranges`). -/
def searchOverloads : List Overload :=
  [ mkOverload2 "search" .ranges false .input true false true false,
    mkOverload2 "search" .ranges false .forward true false true false,
    mkOverload2 "search" .ranges false .bidirectional true false true false,
    mkOverload2 "search" .ranges false .randomAccess true false true false,
    mkOverload2 "search" .ranges false .input true false true true,
    mkOverload2 "search" .ranges false .forward true false true true,
    mkOverload2 "search" .ranges false .bidirectional true false true true,
    mkOverload2 "search" .ranges false .randomAccess true false true true,
    mkOverload2 "search_n" .std false .input false false true false,
    mkOverload2 "search_n" .ranges false .input true false true false,
    mkOverload2 "search_n" .ranges false .forward true false true false,
    mkOverload2 "search_n" .ranges false .bidirectional true false true false,
    mkOverload2 "search_n" .ranges false .randomAccess true false true false,
    mkOverload2 "search_n" .ranges false .input true false true true,
    mkOverload2 "search_n" .ranges false .forward true false true true,
    mkOverload2 "search_n" .ranges false .bidirectional true false true true,
    mkOverload2 "search_n" .ranges false .randomAccess true false true true ]

example : Overload.WellFormedAll searchOverloads ∧ searchOverloads.length = 17 ∧
    (searchOverloads.map Overload.name) =
      ["search", "search", "search", "search", "search", "search", "search", "search"] ++
      List.replicate 9 "search_n" := by
  refine ⟨(allWellFormed_iff _).mp (by decide), by decide, by decide⟩

/-- [alg.search]/2: whether the pattern `ys` occurs at position `k` of `xs`:
`pred(*(k + n), *(first2 + n))` for every `n < ys.length`; at most `ys.length`
comparisons. -/
def searchMatch (c : α → β → Bool) (xs : List α) (ys : List β) : Nat → Bool × Nat :=
  fun k => matchN (fun n => Pat c xs ys k n) ys.length 0

theorem searchMatch_iff (c : α → β → Bool) (xs : List α) (ys : List β) (k : Nat) :
    (searchMatch c xs ys k).1 = true ↔ ∀ n, n < ys.length → Pat c xs ys k n = true := by
  simp only [searchMatch]
  simpa only [Pat, Nat.zero_add] using matchN_iff (fun n => AtIdx c xs ys (k + n) n) ys.length 0

theorem searchMatch_cost (c : α → β → Bool) (xs : List α) (ys : List β) (k : Nat) :
    (searchMatch c xs ys k).2 ≤ ys.length := matchN_cost _ _ _

/-- A start position whose pattern extends beyond `last1` is not a match. -/
theorem searchMatch_ge {c : α → β → Bool} {xs : List α} {ys : List β} {k : Nat}
    (hM : 0 < ys.length) (hk : xs.length - ys.length + 1 ≤ k) :
    (searchMatch c xs ys k).1 = false := by
  have hn : xs.length ≤ k + (ys.length - 1) := by
    by_cases hge : ys.length ≤ xs.length
    · have heq : xs.length - ys.length + ys.length = xs.length := Nat.sub_add_cancel hge
      omega
    · omega
  refine matchN_false ⟨ys.length - 1, by omega, ?_⟩
  simpa only [Pat, AtIdx, Nat.zero_add] using
    At_ge (fun x => At (fun y => c x y) ys (ys.length - 1)) xs (k + (ys.length - 1)) (by omega)

/-- [alg.search]/1–2 (`std`): `search(first1, last1, first2, last2, ...)` returns
the first position `i` in `[first1, last1 - (last2 - first2)]` such that for every
`n < last2 - first2` the condition holds between `*(i + n)` and `*(first2 + n)`;
`first1` if the pattern is empty; otherwise `last1` if no such iterator is found
(including when the pattern is longer than the range). -/
def searchPos (c : α → β → Bool) (xs : List α) (ys : List β) : Nat × Nat :=
  if ys.length ≤ xs.length then
    findFrom (searchMatch c xs ys) (xs.length - ys.length + 1) 0
  else (xs.length, 0)

/-- [alg.search]/1 (`std`): the first `i` in `[first1, last1 - (last2 - first2)]`
such that `E(i + n, first2 + n)` holds for every `n < last2 - first2`, or the end
of that range. -/
theorem searchPos_returns (c : α → β → Bool) (xs : List α) (ys : List β) (h : ys.length ≤ xs.length) :
    FirstAt (fun k => (searchMatch c xs ys k).1) (xs.length - ys.length + 1) 0 (searchPos c xs ys).1 := by
  simp only [searchPos, if_pos h]
  simpa only [Nat.zero_add] using findFrom_first (searchMatch c xs ys) (xs.length - ys.length + 1) 0

/-- [alg.search]/1 (`std`): returns `first1` (position `0`) if the pattern is empty. -/
theorem searchPos_empty (c : α → β → Bool) (xs : List α) (ys : List β) (h : ys.length = 0) :
    (searchPos c xs ys).1 = 0 := by
  have hr := searchPos_returns c xs ys (by rw [h]; omega)
  obtain ⟨h1, h2, h3, h4⟩ := hr
  dsimp only at h3
  have hE0 : (searchMatch c xs ys 0).1 = true := by
    simp only [searchMatch, h]
    exact matchN_true (fun n hn => absurd hn (by omega))
  have hle : (searchPos c xs ys).1 ≤ 0 := by
    rcases Nat.lt_or_ge 0 (searchPos c xs ys).1 with hpos | hge
    · have := h3 0 (Nat.zero_le 0) hpos
      rw [hE0] at this
      simp at this
    · omega
  exact Nat.le_antisymm hle (Nat.zero_le _)

theorem searchPos_bounds (c : α → β → Bool) (xs : List α) (ys : List β) :
    (searchPos c xs ys).1 ≤ xs.length ∧
      (ys.length ≤ xs.length → (searchPos c xs ys).1 ≤ xs.length - ys.length + 1) := by
  by_cases h0 : ys.length = 0
  · rw [searchPos_empty c xs ys h0]
    exact ⟨Nat.zero_le _, fun _ => by omega⟩
  · simp only [searchPos]
    split
    · next h =>
      have hle := (findFrom_le (searchMatch c xs ys) (xs.length - ys.length + 1) 0).2
      rw [Nat.zero_add] at hle
      have h1 : xs.length - ys.length + ys.length = xs.length := Nat.sub_add_cancel h
      have hM : 0 < ys.length := Nat.pos_of_ne_zero h0
      exact ⟨by omega, fun _ => hle⟩
    · next h => exact ⟨Nat.le_refl _, fun hle => absurd hle h⟩

/-- [alg.search]/1 (`std`): returns `last1` if the pattern is longer than the range. -/
theorem searchPos_last (c : α → β → Bool) (xs : List α) (ys : List β) (h : xs.length < ys.length) :
    (searchPos c xs ys).1 = xs.length := by
  have h' : ¬ ys.length ≤ xs.length := by omega
  simp only [searchPos, if_neg h']

/-- [alg.search]/1 (`std`): if the pattern occurs at some position `i`, the result is
the first such position and the pattern occurs there. -/
theorem searchPos_found (c : α → β → Bool) (xs : List α) (ys : List β)
    (h : ∃ i, i + ys.length ≤ xs.length ∧ ∀ n, n < ys.length → Pat c xs ys i n = true) :
    (searchMatch c xs ys (searchPos c xs ys).1).1 = true := by
  obtain ⟨i, hi, hm⟩ := h
  have hle : ys.length ≤ xs.length := by omega
  have hi' : i ≤ xs.length - ys.length := by omega
  have hi'' : i < xs.length - ys.length + 1 := by omega
  have hr := searchPos_returns c xs ys hle
  obtain ⟨h1, h2, h3, h4⟩ := hr
  dsimp only at h3
  rcases h4 with h4 | h4
  · exact h4
  · have hmt : (searchMatch c xs ys i).1 = true := by
      have hm' : ∀ n, n < ys.length → AtIdx c xs ys (i + n) n = true := fun n hn => hm n hn
      simp only [searchMatch, Pat]
      exact matchN_true (fun n hn => by rw [Nat.zero_add]; exact hm' n hn)
    have hf := h3 i (Nat.zero_le i) (by rw [h4]; exact hi'')
    rw [hmt] at hf
    simp at hf

/-- [alg.search]/1 (`std`): a match at the returned position lies within the range. -/
theorem searchPos_found_le (c : α → β → Bool) (xs : List α) (ys : List β)
    (hm : (searchMatch c xs ys (searchPos c xs ys).1).1 = true) :
    (searchPos c xs ys).1 + ys.length ≤ xs.length := by
  by_cases hle : ys.length ≤ xs.length
  · by_cases hM : 0 < ys.length
    · obtain ⟨h1, h2, h3, h4⟩ := searchPos_returns c xs ys hle
      have hb := (searchPos_bounds c xs ys).2 hle
      have h1' : xs.length - ys.length + ys.length = xs.length := Nat.sub_add_cancel hle
      rcases Nat.lt_or_ge (searchPos c xs ys).1 (xs.length - ys.length + 1) with hlt | hge
      · calc (searchPos c xs ys).1 + ys.length
            ≤ (xs.length - ys.length + 1 - 1) + ys.length :=
              Nat.add_le_add_right (Nat.le_of_lt_succ hlt) _
          _ = xs.length := by
              rw [Nat.add_sub_cancel, Nat.sub_add_cancel hle]
      · rw [searchMatch_ge (c := c) (xs := xs) (ys := ys) (k := (searchPos c xs ys).1) hM
          (Nat.not_lt.mp (Nat.not_lt.mpr hge))] at hm
        simp at hm
    · rw [searchPos_empty c xs ys (Nat.eq_zero_of_not_pos hM)]
      omega
  · have hlt : xs.length < ys.length := Nat.lt_of_not_le hle
    have hM : 0 < ys.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    rw [searchPos_last c xs ys hlt] at hm
    have hf : (searchMatch c xs ys xs.length).1 = false := by
      simp only [searchMatch]
      refine matchN_false ⟨ys.length - 1, by omega, ?_⟩
      simpa only [Pat, AtIdx, Nat.zero_add] using
        At_ge (fun x => At (fun y => c x y) ys (ys.length - 1)) xs (xs.length + (ys.length - 1))
          (by omega)
    rw [hf] at hm
    simp at hm

/-- [alg.search]/2 (`ranges`): returns `{i, i + (last2 - first2)}` where `i` is the
first position at which the pattern occurs; `{last1, last1}` if no such iterator
exists. -/
def searchSubrange (c : α → β → Bool) (xs : List α) (ys : List β) : Nat × Nat :=
  if ys.length ≤ xs.length ∧ (searchMatch c xs ys (searchPos c xs ys).1).1 = true then
    ((searchPos c xs ys).1, (searchPos c xs ys).1 + ys.length)
  else (xs.length, xs.length)

/-- [alg.search]/2 (`ranges`): when the pattern occurs, the result is `{i, i + (last2 - first2)}`. -/
theorem searchSubrange_found (c : α → β → Bool) (xs : List α) (ys : List β)
    (h : ∃ i, i + ys.length ≤ xs.length ∧ ∀ n, n < ys.length → Pat c xs ys i n = true) :
    searchSubrange c xs ys = ((searchPos c xs ys).1, (searchPos c xs ys).1 + ys.length) := by
  have hle : ys.length ≤ xs.length := by
    obtain ⟨i, hi, _⟩ := h; omega
  simp only [searchSubrange, if_pos (And.intro hle (searchPos_found c xs ys h))]

/-- [alg.search]/2 (`ranges`): returns `{last1, last1}` if the pattern is longer
than the range. -/
theorem searchSubrange_last (c : α → β → Bool) (xs : List α) (ys : List β) (h : xs.length < ys.length) :
    searchSubrange c xs ys = (xs.length, xs.length) := by
  have h' : ¬ (ys.length ≤ xs.length ∧ (searchMatch c xs ys (searchPos c xs ys).1).1 = true) := by
    rintro ⟨hle, _⟩; omega
  simp only [searchSubrange, if_neg h']

/-- [alg.search]/2 (`ranges`): the result is empty iff the pattern does not occur. -/
theorem searchSubrange_notFound (c : α → β → Bool) (xs : List α) (ys : List β)
    (hne : xs.length ≠ 0 ∨ ys.length ≠ 0) :
    searchSubrange c xs ys = (xs.length, xs.length) ↔
      ¬ ∃ i, i + ys.length ≤ xs.length ∧ ∀ n, n < ys.length → Pat c xs ys i n = true := by
  constructor
  · intro hs
    simp only [searchSubrange] at hs
    by_cases hc : ys.length ≤ xs.length ∧ (searchMatch c xs ys (searchPos c xs ys).1).1 = true
    · rw [if_pos hc] at hs
      simp only [Prod.mk.injEq] at hs
      have h0 : ys.length = 0 := by omega
      rw [searchPos_empty c xs ys h0, Nat.zero_add] at hs
      rcases hne with h1 | h2
      · exact absurd hs.1.symm h1
      · exact absurd h0 h2
    · rintro ⟨i, hi, hm⟩
      rw [if_neg hc] at hs
      have := searchPos_found c xs ys ⟨i, hi, hm⟩
      exact hc ⟨by omega, this⟩
  · intro h
    have h' : ¬ (ys.length ≤ xs.length ∧ (searchMatch c xs ys (searchPos c xs ys).1).1 = true) := by
      rintro ⟨hle, hm⟩
      obtain ⟨h1, h2, h3, h4⟩ := searchPos_returns c xs ys hle
      dsimp only at h3
      rcases h4 with h4 | h4
      · have hmt := searchMatch_iff c xs ys _ |>.mp hm
        by_cases hM : 0 < ys.length
        · have hr' : (searchPos c xs ys).1 ≠ xs.length - ys.length + 1 := by
            intro heq
            rw [searchMatch_ge (c := c) (xs := xs) (ys := ys) (k := (searchPos c xs ys).1) hM
              (by rw [heq]; exact Nat.le_refl _)] at hm
            simp at hm
          have hb := (searchPos_bounds c xs ys).2 hle
          have h1 : xs.length - ys.length + ys.length = xs.length := Nat.sub_add_cancel hle
          refine h ⟨(searchPos c xs ys).1, ?_, hmt⟩
          rcases Nat.lt_or_ge (searchPos c xs ys).1 (xs.length - ys.length + 1) with hlt | hge
          · calc (searchPos c xs ys).1 + ys.length
                ≤ (xs.length - ys.length + 1 - 1) + ys.length :=
                  Nat.add_le_add_right (Nat.le_of_lt_succ hlt) _
              _ = xs.length := by
                  rw [Nat.add_sub_cancel, Nat.sub_add_cancel hle]
          · have hk : xs.length - ys.length + 1 ≤ (searchPos c xs ys).1 := by
              exact Nat.not_lt.mp (Nat.not_lt.mpr hge)
            rw [searchMatch_ge (c := c) (xs := xs) (ys := ys) (k := (searchPos c xs ys).1) hM hk] at hm
            simp at hm
        · rw [searchPos_empty c xs ys (Nat.eq_zero_of_not_pos hM)] at hmt
          exact h ⟨0, by rw [Nat.zero_add, Nat.eq_zero_of_not_pos hM]; exact Nat.zero_le _, hmt⟩
      · by_cases hM : 0 < ys.length
        · have hk : xs.length - ys.length + 1 ≤ (searchPos c xs ys).1 := by
            rw [h4]; exact Nat.le_refl _
          rw [searchMatch_ge (c := c) (xs := xs) (ys := ys) (k := (searchPos c xs ys).1) hM hk] at hm
          simp at hm
        · rw [searchPos_empty c xs ys (Nat.eq_zero_of_not_pos hM)] at h4
          exact absurd h4.symm (Nat.succ_ne_zero _)
    simp only [searchSubrange, if_neg h']

/-- Arithmetic: `last1 - first1 ≤ (last2 - first2) * (last1 - first1 - last2 + first2 + 1)`
when the pattern is non-empty. -/
theorem le_mul_sub_add_one {m n : Nat} (h1 : 1 ≤ m) : n ≤ m * (n - m + 1) := by
  by_cases h : m ≤ n
  · have hk : 1 ≤ n - m + 1 := by omega
    have hmul : m - 1 ≤ (m - 1) * (n - m + 1) := Nat.le_mul_of_pos_right _ hk
    have hs : m * (n - m + 1) = Nat.succ (m - 1) * (n - m + 1) := by
      rw [Nat.succ_eq_add_one]; congr 1; omega
    rw [hs, Nat.succ_mul]
    have h2 : m - 1 + (n - m + 1) = n := by omega
    omega
  · have h3 : n - m + 1 = 1 := by omega
    rw [h3]
    omega

/-- [alg.search]/4: at most `(last1 - first1 - last2 + first2 + 1) * (last2 - first2)`
applications of the predicate (none when the pattern is longer than the range). -/
theorem searchPos_complexity (c : α → β → Bool) (xs : List α) (ys : List β) :
    (searchPos c xs ys).2 ≤ ys.length * (xs.length - ys.length + 1) := by
  by_cases hle : ys.length ≤ xs.length
  · rw [searchPos, if_pos hle]
    exact findFrom_cost_le _ ys.length (fun k => searchMatch_cost c xs ys k) _ _
  · rw [searchPos, if_neg (by omega)]
    exact Nat.zero_le _


/-- The four overloads of `ranges::contains_subrange`: [alg.contains]/2,
`first2 == last2 || !ranges::search(first1, last1, first2, last2, pred, proj1, proj2).empty()`. -/
def containsSubrange (c : α → β → Bool) (xs : List α) (ys : List β) : Bool × Nat :=
  if ys.length = 0 then (true, 0)
  else
    let r := searchPos c xs ys
    (decide ((searchMatch c xs ys r.1).1), r.2)

theorem containsSubrange_empty (c : α → β → Bool) (xs : List α) (ys : List β) (h : ys.length = 0) :
    containsSubrange c xs ys = (true, 0) := by
  simp only [containsSubrange, if_pos h]

/-- [alg.contains]/2: for a non-empty pattern, `true` iff the pattern occurs in
`xs` (iff `ranges::search(...)` is not empty). -/
theorem containsSubrange_iff (c : α → β → Bool) (xs : List α) (ys : List β) (h : ys.length ≠ 0) :
    (containsSubrange c xs ys).1 = true ↔ ∃ i, i + ys.length ≤ xs.length ∧
      ∀ n, n < ys.length → Pat c xs ys i n = true := by
  simp only [containsSubrange, if_neg h]
  rw [decide_eq_true_eq]
  constructor
  · intro hm
    exact ⟨(searchPos c xs ys).1, searchPos_found_le c xs ys hm, (searchMatch_iff c xs ys _).mp hm⟩
  · rintro ⟨i, hi, hm⟩
    exact searchPos_found c xs ys ⟨i, hi, hm⟩

/-! ## [alg.search] `search_n`: a run of `count` matching elements -/

/-- `search_n` scans once, remembering the length `r` of the run of matching
elements ending just before `i`: `searchNFrom E count r d i` scans the `d`
positions from `i`, returning the start of the first run of `count` consecutive
positions satisfying `E` (or `i + d`), and the number of evaluations. -/
def searchNFrom (E : Nat → Bool) (count r : Nat) (d i : Nat) : Nat × Nat :=
  match d with
  | 0 => if r = count then (i - r, 0) else (i, 0)
  | d + 1 =>
    if r = count then (i - r, 0)
    else if E i then
      ((searchNFrom E count (r + 1) d (i + 1)).1, (searchNFrom E count (r + 1) d (i + 1)).2 + 1)
    else ((searchNFrom E count 0 d (i + 1)).1, (searchNFrom E count 0 d (i + 1)).2 + 1)

/-- [alg.search] `search_n`: at most one evaluation per position. -/
theorem searchNFrom_cost (E : Nat → Bool) (count r : Nat) : ∀ d i, (searchNFrom E count r d i).2 ≤ d := by
  intro d i
  induction d generalizing r i with
  | zero => simp only [searchNFrom]; split <;> exact Nat.le_refl _
  | succ d ih =>
    rw [searchNFrom]
    split
    · next h => simp
    · split
      · next h => dsimp only; have := ih (r + 1) (i + 1); omega
      · next h => dsimp only; have := ih 0 (i + 1); omega

/-- [alg.search] `search_n`: if `count` exceeds the number of positions left, no
run can be found and the result is `last`. -/
theorem searchNFrom_gt (E : Nat → Bool) (count r : Nat) :
    ∀ d i, count > d + r → searchNFrom E count r d i = (i + d, d) := by
  intro d i
  induction d generalizing r i with
  | zero =>
    intro h
    simp only [Nat.zero_add] at h
    simp only [searchNFrom, if_neg (fun (heq : r = count) => absurd heq (Nat.ne_of_lt (show r < count from h)))]
    rfl
  | succ d ih =>
    intro h
    rw [searchNFrom, if_neg (by omega)]
    split
    · next h =>
      rw [ih (r + 1) (i + 1) (by omega)]
      simp [Nat.add_assoc, Nat.add_comm 1 d]
    · next h =>
      rw [ih 0 (i + 1) (by omega)]
      simp [Nat.add_assoc, Nat.add_comm 1 d]

/-- The invariant of `searchNFrom`: the `r` positions ending just before `i`
satisfy `E`, and the position before them (if any) does not. -/
def RunBefore (E : Nat → Bool) (i r : Nat) : Prop :=
  (∀ k, k < r → E (i - 1 - k) = true) ∧ (0 < i - r → E (i - r - 1) = false)

/-- [alg.search] `search_n`: the outcome of a scan of `[0, n)` that found a run:
the run of `count` matching positions starts at `r`, lies within the range, and no
earlier run lies within the range. -/
def RunFound (E : Nat → Bool) (count n r : Nat) : Prop :=
  (matchN E count r).1 = true ∧ r + count ≤ n ∧ ∀ s, s + count ≤ n → s < r → (matchN E count s).1 = false

/-- [alg.search] `search_n`: the outcome of a scan of `[0, n)` that found no run:
the result is `n` (the position `last`) and no run starts within `[0, n - count]`. -/
def RunNotFound (E : Nat → Bool) (count n r : Nat) : Prop :=
  r = n ∧ ∀ s, s + count ≤ n → (matchN E count s).1 = false

/-- [alg.search] `search_n`: the specification of the scan. A scan of `d` positions
from `i`, carrying a run of `r` matching positions ending at `i - 1`, returns the
first run of `count` matching positions that lies in `[i - r, i + d)` or `i + d`;
every candidate start before `i - r` whose run ends by `i` is known not to match. -/
theorem searchNFrom_spec (E : Nat → Bool) (count r : Nat) :
    ∀ d i, r ≤ i → r ≤ count → RunBefore E i r →
      (∀ s, s + count ≤ i + 1 → s < i - r → (matchN E count s).1 = false) →
      RunFound E count (i + d) (searchNFrom E count r d i).1 ∨
        RunNotFound E count (i + d) (searchNFrom E count r d i).1 := by
  intro d i
  induction d generalizing r i with
  | zero =>
    intro hri hr hrun hnm
    by_cases hrc : r = count
    · rw [searchNFrom, if_pos hrc]
      left
      obtain ⟨h1, h2⟩ := hrun
      refine ⟨?_, by omega, fun s hs hlt => hnm s (by omega) (by omega)⟩
      refine matchN_true (fun n hn => ?_)
      have := h1 (r - 1 - n) (by omega)
      rw [show i - r + n = i - 1 - (r - 1 - n) by omega]
      exact this
    · rw [searchNFrom, if_neg hrc]
      right
      refine ⟨rfl, fun s hs => hnm s (by omega) (by omega)⟩
  | succ d ih =>
    intro hri hr hrun hnm
    rw [searchNFrom]
    by_cases hrc : r = count
    · rw [if_pos hrc]
      left
      obtain ⟨h1, h2⟩ := hrun
      refine ⟨?_, by omega, fun s hs hlt => hnm s (by omega) (by omega)⟩
      refine matchN_true (fun n hn => ?_)
      have := h1 (r - 1 - n) (by omega)
      rw [show i - r + n = i - 1 - (r - 1 - n) by omega]
      exact this
    · rw [if_neg hrc]
      by_cases hE : E i = true
      · rw [if_pos hE]
        have hrun' : RunBefore E (i + 1) (r + 1) := by
          obtain ⟨h1, h2⟩ := hrun
          refine ⟨fun k hk => ?_, ?_⟩
          · rcases Nat.eq_zero_or_pos k with rfl | hpos
            · simpa using hE
            · have := h1 (k - 1) (by omega)
              rw [show i + 1 - 1 - k = i - 1 - (k - 1) by omega]
              exact this
          · intro hpos
            have hpos' : 0 < i - r := by omega
            have := h2 hpos'
            rw [show i + 1 - (r + 1) - 1 = i - r - 1 by omega]
            exact this
        have hnm' : ∀ s, s + count ≤ (i + 1) + 1 → s < (i + 1) - (r + 1) →
            (matchN E count s).1 = false := by
          intro s hs hlt
          by_cases hc1 : s + count ≤ i + 1
          · exact hnm s hc1 (by omega)
          · obtain ⟨h1, h2⟩ := hrun
            have hpos : 0 < i - r := by omega
            have hf := h2 hpos
            refine matchN_false ⟨i - r - 1 - s, by omega, ?_⟩
            rw [show s + (i - r - 1 - s) = i - r - 1 by omega]
            exact hf
        obtain ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ := ih (r + 1) (i + 1) (by omega) (by omega) hrun' hnm'
        · exact Or.inl ⟨h1, by omega, fun s hs => h3 s (by omega)⟩
        · exact Or.inr ⟨by omega, fun s hs => h2 s (by omega)⟩
      · rw [if_neg hE]
        have hnm' : ∀ s, s + count ≤ (i + 1) + 1 → s < (i + 1) - 0 →
            (matchN E count s).1 = false := by
          intro s hs hlt
          rw [Nat.sub_zero] at hlt
          have hsle : s ≤ i := by omega
          by_cases hsi : s + count ≤ i
          · exact hnm s (by omega) (by omega)
          · refine matchN_false ⟨i - s, by omega, ?_⟩
            rw [show s + (i - s) = i by omega]
            simpa using hE
        obtain ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ :=
          ih 0 (i + 1) (by omega) (by omega) ⟨fun k hk => absurd hk (by omega), fun _ => by simpa using hE⟩ hnm'
        · exact Or.inl ⟨h1, by omega, fun s hs => h3 s (by omega)⟩
        · exact Or.inr ⟨by omega, fun s hs => h2 s (by omega)⟩

/-- [alg.search] `search_n`: the result of `search_n(first, last, count, value, ...)`
together with the number of applications. -/
def searchNPos (E : Nat → Bool) (count N : Nat) : Nat × Nat := searchNFrom E count 0 N 0

/-- [alg.search] `search_n`: returns the first iterator `i` in the range
`[first, last - count]` such that for every non-negative integer `n < count` the
condition `E` holds at `i + n`; `last` if no such iterator is found (also when
`count` exceeds `last - first`). -/
theorem searchNPos_returns (E : Nat → Bool) (count N : Nat) :
    (count ≤ N ∧ (RunFound E count N (searchNPos E count N).1 ∨
      RunNotFound E count N (searchNPos E count N).1)) ∨
      (N < count ∧ (searchNPos E count N).1 = N) := by
  by_cases hc : count ≤ N
  · left
    refine ⟨hc, ?_⟩
    have hr := searchNFrom_spec E count 0 N 0 (Nat.zero_le 0) (Nat.zero_le count)
      ⟨fun k hk => absurd hk (by omega), fun h => absurd h (by simp)⟩
      (fun s hs hlt => absurd hlt (by omega))
    simpa only [searchNPos, Nat.zero_add, Nat.sub_zero] using hr
  · right
    refine ⟨by omega, ?_⟩
    rw [searchNPos, searchNFrom_gt E count 0 N 0 (by omega)]
    simp

/-- [alg.search] `search_n`: when the run exists, the result is its first position
and the run lies within the range. -/
theorem searchNPos_found (E : Nat → Bool) (count N : Nat)
    (h : ∃ i, i + count ≤ N ∧ ∀ n, n < count → E (i + n) = true) :
    (matchN E count (searchNPos E count N).1).1 = true ∧ (searchNPos E count N).1 + count ≤ N := by
  obtain ⟨i, hi, hm⟩ := h
  have hle : count ≤ N := by omega
  have hm' : (matchN E count i).1 = true := matchN_true hm
  rcases searchNPos_returns E count N with ⟨_, hr⟩ | ⟨hc, _⟩
  · rcases hr with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · rw [h2 i hi] at hm'; simp at hm'
  · omega

/-- [alg.search] `search_n`: no run starts before the result within the range. -/
theorem searchNPos_first (E : Nat → Bool) (count N : Nat) :
    ∀ s, s + count ≤ N → s < (searchNPos E count N).1 → (matchN E count s).1 = false := by
  intro s hs hlt
  rcases searchNPos_returns E count N with ⟨_, hr⟩ | ⟨hc, hr'⟩
  · rcases hr with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact h3 s hs hlt
    · exact h2 s hs
  · rw [hr'] at hlt; omega

theorem searchNPos_le (E : Nat → Bool) (count N : Nat) : (searchNPos E count N).1 ≤ N := by
  rcases searchNPos_returns E count N with ⟨_, hr⟩ | ⟨hc, hr'⟩
  · rcases hr with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · omega
    · omega
  · omega

/-- [alg.search] `search_n` (`ranges`): returns `{i, i + count}` where `i` is the
first such iterator, or `{last, last}` if no such iterator is found. -/
def searchNSubrange (E : Nat → Bool) (count N : Nat) : Nat × Nat :=
  if (searchNPos E count N).1 + count ≤ N then
    ((searchNPos E count N).1, (searchNPos E count N).1 + count)
  else (N, N)

theorem searchNSubrange_found (E : Nat → Bool) (count N : Nat)
    (h : ∃ i, i + count ≤ N ∧ ∀ n, n < count → E (i + n) = true) :
    searchNSubrange E count N = ((searchNPos E count N).1, (searchNPos E count N).1 + count) := by
  simp only [searchNSubrange, if_pos (searchNPos_found E count N h).2]

/-- [alg.search] `search_n` (Returns): returns `{last, last}` if no such iterator
is found (including when `count` exceeds `last - first`). -/
theorem searchNSubrange_notFound (E : Nat → Bool) (count N : Nat)
    (h : ∀ i, i + count ≤ N → ¬ ∀ n, n < count → E (i + n) = true) :
    searchNSubrange E count N = (N, N) := by
  have h' : ¬ (searchNPos E count N).1 + count ≤ N := by
    intro hle
    rcases searchNPos_returns E count N with ⟨_, hr⟩ | ⟨hc, hr'⟩
    · rcases hr with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact absurd (matchN_all h1) (h _ h2)
      · rw [h1] at hle
        have hc0 : count = 0 := by omega
        subst hc0
        have := h2 N (Nat.le_refl N)
        rw [matchN_true (fun n hn => absurd hn (by omega))] at this
        simp at this
    · rw [hr'] at hle
      omega
  simp only [searchNSubrange, if_neg h']

/-- [alg.search] `search_n`: at most `last - first` applications of the predicate
and projection. -/
theorem searchNPos_complexity (E : Nat → Bool) (count N : Nat) :
    (searchNPos E count N).2 ≤ N := searchNFrom_cost E count 0 N 0

/-- [alg.search] `search_n` (`ranges`): the result is `{last, last}` or a non-empty
range `{i, i + count}` ending at most at `last`; the scan costs at most
`last - first` applications. -/
theorem searchNSubrange_bounds (E : Nat → Bool) (count N : Nat) :
    searchNSubrange E count N = (N, N) ∨
      ((searchNSubrange E count N).1 + count = (searchNSubrange E count N).2 ∧
        (searchNSubrange E count N).2 ≤ N) := by
  simp only [searchNSubrange]
  split
  · next h =>
    have := searchNPos_le E count N
    exact Or.inr ⟨rfl, by omega⟩
  · next h => exact Or.inl rfl

def searchWithSearcher (xs : List α) (searcher : List α → Nat × β) : Nat :=
  (searcher xs).1

/-! ## [alg.starts.with] Starts with -/

/-- The four overloads of the synopsis of [alg.starts.with]. -/
def startsWithOverloads : List Overload :=
  [ mkOverload2 "starts_with" .ranges false .input false false true true,
    mkOverload2 "starts_with" .ranges false .input true false true true,
    mkOverload2 "starts_with" .ranges true .randomAccess false false true true,
    mkOverload2 "starts_with" .ranges true .randomAccess true false true true ]

example : Overload.WellFormedAll startsWithOverloads ∧ startsWithOverloads.length = 4 := by
  exact ⟨(allWellFormed_iff _).mp (by decide), by decide⟩

/-- [alg.starts.with]/1: `ranges::starts_with(first1, last1, first2, last2, ...)` is
`ranges::mismatch(std::move(first1), last1, std::move(first2), last2, ...).in2 == last2`. -/
def startsWith (c : α → β → Bool) (xs : List α) (ys : List β) : Bool × Nat :=
  let r := mismatchPos (fun n => !(At2 c xs ys n)) (min xs.length ys.length)
  (decide ((r.1 : Nat) = ys.length), r.2)

/-- [alg.starts.with]/1: `in2 == last2` means the mismatch position in the second
range (or the common length, if there is no mismatch) is `last2`, i.e. the second
range is not longer than the first and every position of it matches. -/
theorem startsWith_iff (c : α → β → Bool) (xs : List α) (ys : List β) :
    (startsWith c xs ys).1 = true ↔ (ys.length ≤ xs.length ∧ ∀ n, n < ys.length → At2 c xs ys n = true) := by
  simp only [startsWith, decide_eq_true_eq]
  have hr := mismatchPos_returns (fun n => !(At2 c xs ys n)) (min xs.length ys.length)
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hr
  simp only [Nat.zero_le] at hr1
  constructor
  · intro he
    have hle : ys.length ≤ xs.length := by
      rw [← he]
      exact Nat.le_trans hr2 (Nat.min_le_left xs.length _)
    refine ⟨hle, fun n hn => ?_⟩
    have hlt : n < (mismatchPos (fun n => !(At2 c xs ys n)) (min xs.length ys.length)).1 := by
      rw [he]; exact hn
    have h3 : (!(At2 c xs ys n)) = false := hr3 n (Nat.zero_le n) hlt
    cases hA : At2 c xs ys n with
    | true => rfl
    | false => rw [hA] at h3; simp at h3
  · rintro ⟨hle, hm⟩
    have heq : min xs.length ys.length = ys.length := Nat.min_eq_right hle
    rw [heq] at hr2 hr4
    dsimp only at hr4
    rcases hr4 with hr4 | hr4
    · by_cases hlt : (mismatchPos (fun n => !(At2 c xs ys n)) ys.length).1 < ys.length
      · rw [hm _ hlt] at hr4
        simp at hr4
      · rw [heq]
        exact Nat.le_antisymm hr2 (Nat.not_lt.mp hlt)
    · rw [heq]
      exact hr4

/-- [alg.starts.with]/1: `true` when the second range is empty. -/
theorem startsWith_empty (c : α → β → Bool) (xs : List α) (ys : List β) (h : ys.length = 0) :
    (startsWith c xs ys).1 = true := by
  rw [startsWith_iff]; simp [h]

/-! ## [alg.ends.with] Ends with -/

/-- The four overloads of the synopsis of [alg.ends.with]; the iterator/sentinel
overloads require forward iterators or sized sentinels. -/
def endsWithOverloads : List Overload :=
  [ mkOverload2 "ends_with" .ranges false .input false false true true,
    mkOverload2 "ends_with" .ranges true .randomAccess false false true true,
    mkOverload2 "ends_with" .ranges false .input true false true true,
    mkOverload2 "ends_with" .ranges true .randomAccess true false true true ]

example : Overload.WellFormedAll endsWithOverloads ∧ endsWithOverloads.length = 4 := by
  exact ⟨(allWellFormed_iff _).mp (by decide), by decide⟩

/-- [alg.ends.with]/1–2: `N1 = last1 - first1`, `N2 = last2 - first2`;
`ranges::ends_with` returns `false` if `N1 < N2`, otherwise
`ranges::equal(first1 + (N1 - N2), last1, first2, last2, ...)`. -/
def endsWith (c : α → β → Bool) (xs : List α) (ys : List β) : Bool × Nat :=
  if xs.length < ys.length then (false, 0)
  else equalFrom (fun n => AtIdx c xs ys (xs.length - ys.length + n) 0) ys.length 0

/-- [alg.ends.with]/2: `false` if `N1 < N2`; otherwise the last `N2` elements of the
first range equal the second range. -/
theorem endsWith_iff (c : α → β → Bool) (xs : List α) (ys : List β) :
    (endsWith c xs ys).1 = true ↔
      (ys.length ≤ xs.length ∧ ∀ n, n < ys.length → AtIdx c xs ys (xs.length - ys.length + n) 0 = true) := by
  simp only [endsWith]
  split
  · next h =>
    constructor
    · intro hc; simp at hc
    · rintro ⟨hle, _⟩; omega
  · next h =>
    rw [equalFrom_iff]
    constructor
    · intro hc; exact ⟨by omega, fun n hn => by simpa using hc n hn⟩
    · rintro ⟨_, hc⟩; exact fun n hn => by simpa using hc n hn

theorem endsWith_short (c : α → β → Bool) (xs : List α) (ys : List β) (h : xs.length < ys.length) :
    (endsWith c xs ys).1 = false := by
  simp only [endsWith, if_pos h]

/-- [alg.ends.with]: no Complexity paragraph is given; the number of evaluations is
at most `N2` (the length of the second range). -/
theorem endsWith_complexity (c : α → β → Bool) (xs : List α) (ys : List β) :
    (endsWith c xs ys).2 ≤ ys.length := by
  simp only [endsWith]
  split
  · next h => simp
  · next h => exact equalFrom_cost _ _ _

/-- The `ranges::ends_with` overload for ranges: `N1 = ranges::distance(r1)`,
`N2 = ranges::distance(r2)`; the comparison is `ranges::equal(views::drop(ref_view(r1), N1 - N2), r2, ...)`. -/
def endsWithRanges (c : α → β → Bool) (xs : List α) (ys : List β) : Bool × Nat :=
  endsWith c xs ys

theorem endsWithRanges_eq (c : α → β → Bool) (xs : List α) (ys : List β) :
    endsWithRanges c xs ys = endsWith c xs ys := rfl

end CppStd.Algorithms.Part03
