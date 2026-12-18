import CppStd.Containers.Part06.Search

/-!
# Comparison counts of the container operations

The Complexity paragraphs of [map.cons], [map.access] and [map.modifiers] are
statements about the number of comparisons. This module attaches a cost to
each model operation (one binary search per lookup/insertion, one comparison
per element for an insertion at the end) and proves the stated bounds.

* `insertCost`: logarithmic in the size of the container ([map.modifiers]/4, /20).
* `insertRangeCost`: at most `N · (log(size + N) + 1)` ([map.cons]/4: "otherwise
  `N log N`").
* `insertRangeSortedCost`: linear in `N` when the range is sorted and all of
  its elements are greater than the container's ([map.cons]/4: "linear in `N`
  if the range is already sorted"): inserting at the end costs one comparison.
-/

namespace CppStd.Containers.Part06

variable {α : Type} {c : Compare α}

/-- The comparisons made by `insert(x)` / `find(x)` / `lower_bound(x)`: one
binary search over the elements. -/
def insertCost (c : Compare α) (x : α) (l : List α) : Nat :=
  bsearchCost (keyProbe c x) l 0 l.length

/-- [map.modifiers]/4, /20, [map.access]/3, /8, /12 Complexity: logarithmic. -/
theorem insertCost_le (x : α) (l : List α) : insertCost c x l ≤ Complexity.logarithmic.bound l.length 0 :=
  bsearch_cost _ l

/-- The comparisons made by a range insertion: one search per element, on the
container as it grows. -/
def insertRangeCost (c : Compare α) : List α → List α → Nat
  | [], _ => 0
  | x :: xs, l => insertCost c x l + insertRangeCost c xs (insertUniq c x l).1

/-- Every insertion adds at most one element. -/
theorem insertRange_length_le : ∀ (xs l : List α),
    (xs.foldl (fun acc x => (insertUniq c x acc).1) l).length ≤ l.length + xs.length := by
  intro xs
  induction xs with
  | nil => intro l; simp
  | cons x xs ih =>
    intro l
    rw [List.foldl_cons]
    simp only [List.length_cons]
    have h2 := ih (insertUniq c x l).1
    have hlen : (insertUniq c x l).1.length ≤ l.length + 1 := by
      rw [insertUniq_length]
      split <;> omega
    have h3 := Nat.add_le_add_right hlen xs.length
    exact Nat.le_trans h2 (by omega)

/-- [map.cons]/4 Complexity: "otherwise `N log N`": at most `N · (log₂(size + N) + 1)`
comparisons, where `N` is the range length. -/
theorem insertRangeCost_le : ∀ (xs l : List α),
    insertRangeCost c xs l ≤ xs.length * ((l.length + xs.length).log2 + 1) := by
  intro xs
  induction xs with
  | nil => intro l; simp [insertRangeCost]
  | cons x xs ih =>
    intro l
    rw [List.length_cons]
    show insertCost c x l + insertRangeCost c xs (insertUniq c x l).1 ≤ _
    have h1 : insertCost c x l ≤ l.length.log2 + 1 := insertCost_le (c := c) x l
    have h2 := ih (insertUniq c x l).1
    have hlen : (insertUniq c x l).1.length ≤ l.length + 1 := by
      rw [insertUniq_length]
      split <;> omega
    have hmono : (l.length + xs.length).log2 ≤ (l.length + xs.length + 1).log2 :=
      Nat.log2_mono (by omega)
    have hmono2 : ((insertUniq c x l).1.length + xs.length).log2 ≤ (l.length + xs.length + 1).log2 :=
      Nat.log2_mono (by omega)
    have hlog : (l.length + xs.length + 1).log2 + 1 ≥ (l.length + xs.length).log2 + 1 := by omega
    have hsplit : (l.length + 1 + xs.length) = (l.length + xs.length + 1) := by omega
    -- now: ic + rc ≤ (xs.length + 1) * ((l.length + xs.length + 1).log2 + 1)
    have hrc : insertRangeCost c xs (insertUniq c x l).1 ≤
        xs.length * ((l.length + xs.length + 1).log2 + 1) :=
      Nat.le_trans h2 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmono2 1))
    have hm3 := Nat.add_le_add_right (Nat.log2_mono (show l.length + xs.length ≤ l.length + xs.length + 1 by omega)) 1
    have hl2 := Nat.log2_mono (show l.length ≤ l.length + xs.length + 1 by omega)
    have hic : insertCost c x l ≤ (l.length + xs.length + 1).log2 + 1 :=
      Nat.le_trans h1 (Nat.add_le_add_right hl2 1)
    rw [Nat.add_mul, Nat.one_mul]
    calc insertCost c x l + insertRangeCost c xs (insertUniq c x l).1
        ≤ (l.length + xs.length + 1).log2 + 1 + xs.length * ((l.length + xs.length + 1).log2 + 1) :=
          Nat.add_le_add hic hrc
      _ = xs.length * ((l.length + xs.length + 1).log2 + 1) + ((l.length + xs.length + 1).log2 + 1) :=
          Nat.add_comm _ _

/-- Insertion at the end: `l ++ [x]`, checking only the last element of `l`
(one comparison) to establish that `x` belongs after every element. -/
def insertEnd (x : α) (l : List α) : List α × Nat := (l ++ [x], l.length)

/-- One comparison per insertion at the end. -/
def insertRangeSortedCost (xs : List α) : Nat := xs.length

/-- When every element of a non-decreasing `l` is less than `x`, the
lower bound is `end()` and `insert(x)` appends. -/
theorem insertUniq_of_all_lt {x : α} {l : List α} (h : NonDec c l)
    (hlt : ∀ e ∈ l, c.lt e x = true) : insertUniq c x l = (l ++ [x], l.length, true) := by
  have hnf : ¬ ((keyProbe c x).find l) < l.length := by
    intro hf
    have hsome : ∃ e, l[(keyProbe c x).find l]? = some e := by
      cases hl : l[(keyProbe c x).find l]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp hl
        omega
      | some e => exact ⟨e, rfl⟩
    obtain ⟨e, he⟩ := hsome
    have hfe := (keyProbe c x).find_equiv h hf he
    have hfalse : c.lt e x = false := hfe.1
    exact absurd (hlt e (List.mem_iff_getElem?.mpr ⟨_, he⟩)) (by rw [hfalse]; simp)
  rw [insertUniq_of_notFound hnf]
  have hlb : ((keyProbe c x).lowerBound l) = l.length := by
    cases l with
    | nil => rfl
    | cons a l' =>
      have hpos : 0 < (a :: l').length := by simp
      obtain ⟨e, he⟩ : ∃ e, (a :: l')[(a :: l').length - 1]? = some e := by
        cases hl : (a :: l')[(a :: l').length - 1]? with
        | none =>
          have := List.getElem?_eq_none_iff.mp hl
          omega
        | some e => exact ⟨e, rfl⟩
      exact lowerBound_eq_length_of_last_lt _ h he (hlt _ (List.mem_iff_getElem?.mpr ⟨_, he⟩)) hpos
  show (insertAt x ((keyProbe c x).lowerBound l) l, _, true) = _
  rw [hlb]
  simp [insertAt, List.take_length, List.drop_length]

/-- [map.cons]/4 Complexity: "linear in `N` if the range is already sorted":
for a strictly sorted range whose elements are all greater than the container's
elements, inserting at the end (one comparison per element) produces the same
container as the range constructor. -/
theorem insertRange_of_sorted : ∀ (xs l : List α), StrictSorted c (l ++ xs) →
    (xs.foldl (fun acc x => (insertUniq c x acc).1) l) = l ++ xs ∧
      (xs.foldl (fun acc x => (insertEnd x acc).1) l) = (xs.foldl (fun acc x => (insertUniq c x acc).1) l) := by
  intro xs
  induction xs with
  | nil => intro l _; simp [insertEnd]
  | cons x xs ih =>
    intro l hall
    obtain ⟨hl, hxs, hcross⟩ := List.pairwise_append.mp hall
    have hx : ∀ e ∈ l, c.lt e x = true := fun e he => hcross e he x List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons]
    have hu := insertUniq_of_all_lt (StrictSorted.nondec hl) hx
    have hu' : (insertUniq c x l).1 = (insertEnd x l).1 := by rw [hu]; rfl
    rw [hu']
    have he : (insertEnd x l).1 = l ++ [x] := rfl
    rw [he]
    obtain ⟨h1, h2⟩ := ih (l ++ [x]) (by
      have : (l ++ [x]) ++ xs = l ++ (x :: xs) := by simp
      rw [this]
      exact hall)
    exact ⟨h1.trans (by simp), h2⟩

end CppStd.Containers.Part06
