import CppStd.Algorithms.Part04.Common
import CppStd.Algorithms.Part04.Copy

/-!
# [alg.unique] Unique

`std::unique`, `std::unique_copy` and the `ranges` overloads `unique`,
`unique_copy`.

For every pair of consecutive elements `*(i - 1)` and `*i` in
`\range{first}{last}`, `E(*i)` is `*(i - 1) == *i` or `pred(*(i - 1), *i)`.
The algorithm eliminates the elements for which `E(*i)` is `true`; the test is
made against the *original* neighbour.
-/

namespace CppStd.Algorithms.Part04

/-- The pairwise predicate `pred(*(i - 1), *i)` (`std::unique` with `pred`,
`ranges::unique` with `comp`). -/
abbrev PairPred (α : Type) := α → α → Bool

/-- [alg.unique]/1 (Effects): eliminates all but the first element of every
group of consecutive equal (by `comp`) elements. `prev` is the original
predecessor of the first element of the list (`none` at `first`). -/
def uniqueKeptWith (comp : PairPred α) : Option α → List α → List α
  | _, [] => []
  | none, x :: xs => x :: uniqueKeptWith comp (some x) xs
  | some p, x :: xs =>
    if comp p x then uniqueKeptWith comp (some x) xs
    else x :: uniqueKeptWith comp (some x) xs

/-- The elements remaining after `unique`. -/
def uniqueKept (comp : PairPred α) (l : List α) : List α := uniqueKeptWith comp none l

/-- [alg.unique]/1 (Effects) for `comp = equality`: groups of consecutive
equal elements are reduced to their first element. -/
theorem uniqueKept_cons (comp : PairPred α) (p x : α) (xs : List α) :
    uniqueKeptWith comp (some p) (x :: xs) =
      (if comp p x then [] else [x]) ++ uniqueKeptWith comp (some x) xs := by
  simp only [uniqueKeptWith]
  by_cases h : comp p x = true
  · simp [h]
  · simp [h]

/-- The number of remaining elements ([alg.unique]/2: the returned end of the
resulting range is `first + K`). -/
def uniqueK (comp : PairPred α) (src : Range α) : Nat := (uniqueKept comp src.elems).length

/-- [alg.unique]/1 is stable ([algorithm.stable]): the remaining elements are a
subsequence of the original ones, whatever the predecessor `p` of the first
element. -/
theorem uniqueKeptWith_stable (comp : PairPred α) (p : Option α) (l : List α) :
    Subsequence l (uniqueKeptWith comp p l) := by
  induction l generalizing p with
  | nil => exact .nil _
  | cons x xs ih =>
    cases p with
    | none => exact .keep (ih (some x))
    | some q =>
      rw [uniqueKept_cons]
      by_cases h : comp q x = true
      · simp only [h, ite_true, List.nil_append]; exact .drop (ih (some x))
      · simp only [h, Bool.false_eq_true, ite_false, List.singleton_append]; exact .keep (ih (some x))

theorem uniqueKept_stable (comp : PairPred α) (l : List α) : Subsequence l (uniqueKept comp l) :=
  uniqueKeptWith_stable comp none l

/-- The number of remaining elements is at most `last - first`. -/
theorem uniqueK_le (comp : PairPred α) (src : Range α) : uniqueK comp src ≤ src.length := by
  simp only [uniqueK, Range.length]
  exact Subsequence.length_le (uniqueKept_stable comp src.elems)

/-- No two adjacent elements of the list satisfy `comp a b`. -/
def NoAdjacent (comp : PairPred α) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => (comp a b = false ∧ NoAdjacent comp (b :: l))

/-- If `comp` is never true on consecutive elements, nothing is removed. -/
theorem uniqueKept_never (comp : PairPred α) : ∀ (l : List α),
    NoAdjacent comp l → uniqueKept comp l = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    cases xs with
    | nil => rfl
    | cons y ys =>
      have h1 : comp x y = false := h.1
      have h2 : NoAdjacent comp (y :: ys) := h.2
      show uniqueKeptWith comp none (x :: y :: ys) = _
      rw [uniqueKeptWith, uniqueKept_cons]
      simp only [h1, Bool.false_eq_true, ite_false, List.singleton_append]
      have h3 := ih h2
      simp only [uniqueKept, uniqueKeptWith] at h3
      exact congrArg (List.cons x) h3

/-- [alg.unique]/2 (Returns): `first + K` (`std`); `{first + K, last}` (`ranges`). -/
def uniqueReturnStd (comp : PairPred α) (src : Range α) : Int := src.first + uniqueK comp src

def uniqueReturnRanges (comp : PairPred α) (src : Range α) : Subrange :=
  ⟨src.first + uniqueK comp src, src.last⟩

/-- [alg.unique]/3 (Complexity): exactly `max(0, last - first - 1)` applications
of `pred`. For an empty range, no applications are made. -/
def uniqueCount (src : Range α) : Nat := src.length - 1

/-! ## unique_copy -/

/-- [alg.unique]/4, [alg.unique]/6 (Effects): copies only the first element of
each group of consecutive equal (by `comp`) elements to `\range{result}{result + N}`,
where `N` is the number of such elements or `result_last - result`, whichever
is smaller. The comparison is always against the original predecessor. -/
def uniqueCopyWrites (comp : PairPred α) (g : α → β) (src : Range α) (cap : Nat) : List β :=
  ((uniqueKept comp src.elems).take cap).map g

/-- [alg.unique]/4: `N = min(last - first, result_last - result)`. -/
def uniqueCopyN (comp : PairPred α) (src : Range α) (cap : Nat) : Nat := min cap (uniqueK comp src)

/-- The Effects elementwise: the `i`th value written is the `i`th remaining
element, transformed by `g`. -/
theorem uniqueCopyWrites_writes (comp : PairPred α) (g : α → β) (src : Range α) (cap : Nat) :
    WritesAt (uniqueCopyN comp src cap)
      (fun i => ((uniqueKept comp src.elems)[i]?).map g) (uniqueCopyWrites comp g src cap) := by
  refine ⟨by simp only [uniqueCopyWrites, List.length_map, List.length_take, uniqueCopyN, uniqueK], ?_⟩
  intro i hi
  have hicap : i < cap := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  simp only [uniqueCopyWrites, List.getElem?_map, List.getElem?_take]
  rw [if_pos hicap]

/-- The post-state of the output range ([alg.unique]/4). -/
theorem uniqueCopy_post (comp : PairPred α) (g : α → β) (src : Range α) (out : Out β) (o' : Out β)
    (hcap : uniqueCopyN comp src out.cap ≤ out.cap) :
    WritesTo out (uniqueCopyN comp src out.cap) (fun i => ((uniqueKept comp src.elems)[i]?).map g) o' ↔
      o' = out.write (uniqueCopyWrites comp g src out.cap) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [WritesAt.unique hw (uniqueCopyWrites_writes comp g src out.cap)]
  · intro h
    exact ⟨_, uniqueCopyWrites_writes comp g src out.cap, h⟩

/-- [alg.unique]/4 is stable ([algorithm.stable]): the copied elements are a
subsequence of the original ones. -/
theorem uniqueCopy_stable (comp : PairPred α) (g : α → β) (src : Range α) (cap : Nat) :
    Subsequence (src.elems.map g) (uniqueCopyWrites comp g src cap) :=
  Subsequence.map g (Subsequence.take _ (uniqueKept_stable comp src.elems))

/-- The number of elements examined before the output range is exhausted (for
the `ranges` return value in the truncated case): the position just after the
`cap`-th remaining element, or `last` if there are fewer. -/
def uniqueExamined (comp : PairPred α) : Option α → Nat → List α → Nat
  | _, _, [] => 0
  | _, 0, _ => 0
  | none, cap + 1, x :: xs => uniqueExamined comp (some x) cap xs + 1
  | some p, cap + 1, x :: xs =>
    (uniqueExamined comp (some x) (if comp p x then cap + 1 else cap) xs) + 1

def uniqueCopy (comp : PairPred α) (src : Range α) (cap : Nat) : Nat :=
  uniqueExamined comp none cap src.elems

/-- [alg.unique]/5, [alg.unique]/7 (Returns): `result + N` (`std`);
`{last, result + N}` (`ranges`, plain); `{first + E, result + N}` when the
output range is too short, where `E` is the number of elements examined. -/
def uniqueCopyReturnStd (comp : PairPred α) (src : Range α) (out : Out β) (cap : Nat) : Int :=
  out.result + uniqueCopyN comp src cap

def uniqueCopyReturnRanges (comp : PairPred α) (src : Range α) (out : Out β) (cap : Nat) : InOutResult :=
  if uniqueCopyN comp src cap = uniqueK comp src then ⟨src.last, out.result + uniqueK comp src⟩
  else ⟨src.first + uniqueCopy comp src cap, out.result + uniqueCopyN comp src cap⟩

/-- [alg.unique]/5, [alg.unique]/7 (Complexity): exactly `last - first` applications
of `pred`. -/
def uniqueCopyCount (src : Range α) : Nat := src.length

/-- [alg.unique]/4 (Remarks): the two ranges may be the same: with
`cap = last - first` every remaining element is copied. -/
theorem uniqueCopy_in_place (comp : PairPred α) (src : Range α) :
    uniqueCopyWrites comp (fun x => x) src src.length = uniqueKept comp src.elems := by
  simp only [uniqueCopyWrites, List.map_id']
  refine List.take_of_length_le ?_
  rw [← uniqueK]
  exact uniqueK_le comp src

end CppStd.Algorithms.Part04
