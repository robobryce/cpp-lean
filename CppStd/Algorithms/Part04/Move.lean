import CppStd.Algorithms.Part04.Common
import CppStd.Algorithms.Part04.Copy

/-!
# [alg.move] Move and [alg.swap] Swap

`std::move`, `std::move` with an execution policy, `std::move_backward`,
`std::swap_ranges` and `std::iter_swap`, with their `ranges` overloads.

Moving is copying with the assignment `std::move(*(first + n))` (namespace
`std`) or `ranges::iter_move(first + n)` (namespace `ranges`); the draft
specifies the two algorithms by the same elementwise effects as `copy` and
`copy_backward`, so they are instances of those with `Assign := mv`.
-/

namespace CppStd.Algorithms.Part04

/-! ## move -/

/-- [alg.move]/1: `E(n)` is `std::move(*(first + n))` for the overload in
namespace `std` and `ranges::iter_move(first + n)` for the overloads in
namespace `ranges`: the moved value assigned through `result + n`. -/
abbrev Move (α β : Type) := Assign α β

/-- [alg.move]/1, [alg.move]/6: `N = last - first`, resp.
`min(last - first, result_last - result)`. -/
def moveN (src : Range α) (cap : Nat) : Nat := copyN src cap

/-- [alg.move]/3, [alg.move]/7 (Effects): moves the elements of
`\range{first}{first + N}` into `\range{result}{result + N}`; for each
non-negative integer `n < N`, performs `*(result + n) = E(n)`. -/
def moveWrites (mv : Move α β) (src : Range α) (cap : Nat) : List β :=
  copyWrites mv src cap

/-- The Effects elementwise. -/
theorem moveWrites_writes (mv : Move α β) (src : Range α) (cap : Nat) :
    WritesAt (moveN src cap) (fun i => (src.get? i).map mv) (moveWrites mv src cap) :=
  copyWrites_writes mv src cap

/-- [alg.move]/2, [alg.move]/5 (Preconditions): `result` is not in
`\range{first}{last}`; for the parallel overload, `\range{first}{last}` and
`\range{result}{result + N}` do not overlap. -/
def movePre (src : Range α) (out : Out β) (cap : Nat) : Prop := copyPre src out cap

/-- The post-state of the output range ([alg.move]/3). -/
theorem move_post (mv : Move α β) (src : Range α) (out : Out β) (o' : Out β)
    (hcap : moveN src out.cap ≤ out.cap) :
    WritesTo out (moveN src out.cap) (fun i => (src.get? i).map mv) o' ↔
      o' = out.write (moveWrites mv src out.cap) :=
  copy_post mv src out o' hcap

/-- [alg.move]/4, [alg.move]/8 (Returns): `result + N` for `std`;
`{last, result + N}` for `ranges` (plain overloads); `{first + N, result + N}`
for the parallel overloads. -/
def moveReturnStd (out : Out β) (N : Nat) : Int := copyReturnStd out N

def moveReturnRanges (src : Range α) (out : Out β) (cap : Nat) : InOutResult :=
  copyReturnRanges src out cap

theorem moveReturnRanges_plain (src : Range α) (out : Out β) :
    (moveReturnRanges src out src.length).in = src.last := copyReturnRanges_plain src out

/-- [alg.move]/5, [alg.move]/8 (Complexity): exactly `N` assignments. -/
theorem moveWrites_length (mv : Move α β) (src : Range α) (cap : Nat) :
    (moveWrites mv src cap).length = moveN src cap := copyWrites_length mv src cap

/-- If the source values are copied unchanged by the move (trivially movable
types), `move` writes the same values as `copy`. -/
theorem moveWrites_eq_copyWrites (src : Range α) (cap : Nat) :
    moveWrites (fun x => x) src cap = copyWrites (fun x => x) src cap := rfl

#guard moveWrites (fun x => x) (Range.ofList [1, 2, 3]) 2 = [1, 2]

/-! ## move_backward -/

/-- [alg.move]/9: `E(n)` is `std::move(*(last - n))` (namespace `std`) or
`ranges::iter_move(last - n)` (namespace `ranges`). -/
abbrev MoveBackward (α β : Type) := Assign α β

/-- [alg.move]/9, [alg.move]/14 (Effects): moves `\range{first}{last}` into
`\range{result - N}{result}` starting from `last - 1`: for each positive
integer `n ≤ N`, performs `*(result - n) = E(n)`. -/
def moveBackward (mv : MoveBackward α β) (src : Range α) (result : Int) : Out β :=
  copyBackward mv src result

/-- The Effects elementwise. -/
theorem moveBackward_effects (mv : MoveBackward α β) (src : Range α) (result : Int) :
    BackwardAt src.length result (fun i => (src.get? i).map mv) (moveBackward mv src result) :=
  copyBackward_effects mv src result

/-- [alg.move]/10 (Preconditions): `result` is not in `\range{first}{last}`. -/
def moveBackwardPre (src : Range α) (result : Int) : Prop := copyBackwardPre src result

/-- [alg.move]/12 (Returns): `result - N` for `std`; `{last, result - N}` for
`ranges`. -/
def moveBackwardReturnStd (src : Range α) (result : Int) : Int := copyBackwardReturnStd src result

def moveBackwardReturnRanges (src : Range α) (result : Int) : InOutResult :=
  copyBackwardReturnRanges src result

/-- [alg.move]/13 (Complexity): exactly `N` assignments. -/
theorem moveBackward_length (mv : MoveBackward α β) (src : Range α) (result : Int) :
    (moveBackward mv src result).elems.length = src.length := copyBackward_length mv src result

/-! ## swap_ranges -/

/-- [alg.swap]/3 (Effects): for each non-negative integer `n < M` performs
`swap(*(first1 + n), *(first2 + n))` (`ranges::iter_swap` for the overloads in
namespace `ranges`). Recursive on both lists: it stops when either is
exhausted, so `M = min(last1 - first1, last2 - first2)` elements are swapped.
Returns the post-states of `\range{first1}{last1}` and `\range{first2}{last2}`. -/
def swapLists : List α → List α → List α × List α
  | [], l2 => ([], l2)
  | l1, [] => (l1, [])
  | x :: xs, y :: ys =>
    let r := swapLists xs ys
    (y :: r.1, x :: r.2)

/-- [alg.swap]/1: `M = min(last1 - first1, last2 - first2)`; with
`last2 = first2 + (last1 - first1)` (the overloads in namespace `std` with no
parameter `last2`) this is `last1 - first1`. -/
def swapRangesM (r1 r2 : Range α) : Nat := min r1.length r2.length

theorem swapRangesM_plain (r1 r2 : Range α) (h : r2.length = r1.length) :
    swapRangesM r1 r2 = r1.length := by
  simp only [swapRangesM, h, Nat.min_eq_right (Nat.le_refl _)]

/-- The post-state of `\range{first1}{last1}` and `\range{first2}{last2}`. -/
def swapRanges (r1 r2 : Range α) : Range α × Range α :=
  let r := swapLists r1.elems r2.elems
  ({ r1 with elems := r.1 }, { r2 with elems := r.2 })

theorem swapLists_length (l1 l2 : List α) :
    (swapLists l1 l2).1.length = l1.length ∧ (swapLists l1 l2).2.length = l2.length := by
  induction l1, l2 using swapLists.induct with
  | case1 => simp [swapLists]
  | case2 => simp [swapLists]
  | case3 x xs y ys ih => simp only [swapLists, List.length_cons]; exact ⟨by omega, by omega⟩

/-- Elementwise effects: positions below `M` are exchanged, the rest is
unchanged. -/
theorem swapLists_get (l1 l2 : List α) (i : Nat) :
    ((swapLists l1 l2).1[i]? = if i < min l1.length l2.length then l2[i]? else l1[i]?) ∧
      ((swapLists l1 l2).2[i]? = if i < min l1.length l2.length then l1[i]? else l2[i]?) := by
  induction l1, l2 using swapLists.induct generalizing i with
  | case1 => simp [swapLists, Nat.min_eq_left (Nat.zero_le _)]
  | case2 => simp [swapLists, Nat.min_eq_right (Nat.zero_le _)]
  | case3 x xs y ys ih =>
    simp only [swapLists, List.length_cons]
    match i with
    | 0 => simp
    | i + 1 =>
      have hm : min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 := by omega
      have h := ih i
      simp only [List.getElem?_cons_succ, hm, Nat.succ_lt_succ_iff] at h ⊢
      by_cases hi : i < min xs.length ys.length
      · simp only [hi, ite_true] at h ⊢; exact h
      · simp only [hi, ite_false] at h ⊢; exact h

/-- The number of swaps is `M` ([alg.swap]/5). -/
theorem swapRanges_count (r1 r2 : Range α) : swapRangesM r1 r2 = min r1.length r2.length := rfl

/-- Swapping is an involution: swapping the resulting ranges again restores
the original ones. -/
theorem swapLists_twice (l1 l2 : List α) :
    swapLists (swapLists l1 l2).1 (swapLists l1 l2).2 = (l1, l2) := by
  induction l1, l2 using swapLists.induct with
  | case1 => simp [swapLists]
  | case2 => simp [swapLists]
  | case3 x xs y ys ih => simp only [swapLists, ih]

theorem swapRanges_twice (r1 r2 : Range α) :
    swapRanges (swapRanges r1 r2).1 (swapRanges r1 r2).2 = (r1, r2) := by
  have h := swapLists_twice r1.elems r2.elems
  simp only [swapRanges]
  rw [h]

/-- [alg.swap]/4 (Returns): `last2` for the overloads in namespace `std`;
`{first1 + M, first2 + M}` for the overloads in namespace `ranges`. -/
def swapRangesReturnStd (r1 r2 : Range α) : Int := r2.first + r1.length

def swapRangesReturnRanges (r1 r2 : Range α) : InInOutResult :=
  ⟨r1.first + swapRangesM r1 r2, r2.first + swapRangesM r1 r2, 0⟩

/-- [alg.swap]/2 (Preconditions): the two ranges `\range{first1}{last1}` and
`\range{first2}{last2}` do not overlap. -/
def swapRangesPre (r1 r2 : Range α) : Prop := Range.disjoint r1 r2

#guard (swapLists [1, 2, 3] [10, 20, 30, 40]).1 = [10, 20, 30]
#guard (swapLists [1, 2, 3] [10, 20, 30, 40]).2 = [1, 2, 3, 40]

/-! ## iter_swap -/

/-- [alg.swap]/6 (Effects): as if by `swap(*a, *b)`: the elements at positions
`a` and `b` are exchanged; every other element is unchanged. -/
def iterSwap (r : Range α) (a b : Nat) : Range α :=
  { r with elems := r.elems.modify a (fun x => (r.elems[b]?).getD x) |>.modify b (fun x => (r.elems[a]?).getD x) }

/-- [alg.swap]/6 (Preconditions): `a` and `b` are dereferenceable. -/
def iterSwapPre (r : Range α) (a b : Nat) : Prop := a < r.length ∧ b < r.length

/-- The exchanged positions hold each other's values; other positions are
unchanged. -/
theorem iterSwap_get (r : Range α) (a b : Nat) (ha : a < r.length) (hb : b < r.length)
    (hab : a ≠ b) :
    (iterSwap r a b).get? a = r.get? b ∧ (iterSwap r a b).get? b = r.get? a ∧
      ∀ j, j ≠ a → j ≠ b → (iterSwap r a b).get? j = r.get? j := by
  have ha' : a < r.elems.length := ha
  have hb' : b < r.elems.length := hb
  have hba : b ≠ a := fun h => hab h.symm
  simp only [iterSwap, Range.get?, List.getElem?_modify]
  simp only [List.getElem?_eq_getElem ha', List.getElem?_eq_getElem hb', hab, hba, Bool.false_eq_true,
    ite_false, if_pos rfl]
  simp only [Option.map_id, Option.map_some, Option.getD]
  refine ⟨rfl, rfl, ?_⟩
  · intro j hja hjb
    have hja' : a ≠ j := fun e => hja e.symm
    have hjb' : b ≠ j := fun e => hjb e.symm
    simp only [hja', hjb', Bool.false_eq_true, ite_false]
    simp

#guard (iterSwap (Range.ofList [1, 2, 3]) 0 2).elems = [3, 2, 1]

end CppStd.Algorithms.Part04
