import CppStd.Algorithms.Part04.Common
import CppStd.Algorithms.Part04.Copy

/-!
# [alg.reverse] Reverse and [alg.rotate] Rotate

`std::reverse`, `std::reverse_copy`, `std::rotate`, `std::rotate_copy` and the
`ranges` overloads `reverse`, `reverse_copy`, `rotate`, `rotate_copy`.
-/

namespace CppStd.Algorithms.Part04

/-! ## reverse -/

/-- [alg.reverse]/1 (Effects): for every non-negative integer `i < (last - first) / 2`,
exchanges `*(first + i)` and `*(last - i - 1)`. The post-state of the range:
the elements in reverse order. -/
def reverseWrites (l : List α) : List α := l.reverse

theorem reverseWrites_length (l : List α) : (reverseWrites l).length = l.length := List.length_reverse

/-- The Effects elementwise: position `i` holds the element that was at
`last - i - 1`. -/
theorem reverseWrites_get (l : List α) (i : Nat) (hi : i < l.length) :
    (reverseWrites l)[i]? = l[l.length - 1 - i]? := List.getElem?_reverse hi

/-- Reversing twice restores the original order ([alg.reverse]/2 (Complexity)
uses `(last - first) / 2` swaps, which are involutions). -/
theorem reverseWrites_twice (l : List α) : reverseWrites (reverseWrites l) = l := List.reverse_reverse l

/-- [alg.reverse]/3 (Returns): for the `ranges` overloads, `{last, last}`
(the returned iterator refers to the end of the reversed range). -/
def reverseReturnRanges (src : Range α) : Subrange := ⟨src.last, src.last⟩

/-- [alg.reverse]/4 (Preconditions): the type of `*first` meets the
`ValueSwappable` requirements ([alg.swap]/7). -/
def reversePre (swappable : Prop) : Prop := swappable

/-- [alg.reverse]/2 (Complexity): at most `(last - first) / 2` swaps. -/
def reverseSwapCount (src : Range α) : Nat := src.length / 2

/-! ## reverse_copy -/

/-- [alg.reverse]/5, [alg.reverse]/7 (Effects): for every non-negative integer
`i < N`, performs `*(result + N - 1 - i) = *(first + i)`, where
`N = min(last - first, result_last - result)`. -/
def reverseCopyWrites (src : Range α) (cap : Nat) : List α :=
  (src.elems.take (copyN src cap)).reverse

/-- The Effects elementwise. -/
theorem reverseCopyWrites_get (src : Range α) (cap : Nat) (i : Nat) (hi : i < copyN src cap) :
    (reverseCopyWrites src cap)[i]? = (src.elems.take (copyN src cap))[(copyN src cap) - 1 - i]? := by
  have hl : (src.elems.take (copyN src cap)).length = copyN src cap := by
    simp only [List.length_take, copyN, Range.length, Nat.min_comm]
    exact Nat.min_eq_right (Nat.min_le_right _ _)
  show (src.elems.take (copyN src cap)).reverse[i]? = _
  have h := List.getElem?_reverse (i := i) (show i < _ from hl ▸ hi)
  rw [hl] at h
  exact h

theorem reverseCopyWrites_length (src : Range α) (cap : Nat) :
    (reverseCopyWrites src cap).length = copyN src cap := by
  simp only [reverseCopyWrites, List.length_reverse, copyN, Range.length, List.length_take]
  exact Nat.min_eq_left (Nat.min_le_left _ _)

/-- [alg.reverse]/6, [alg.reverse]/8 (Returns): `result + N` (`std`);
`{last, result + N}` (`ranges`, plain); `{first + N, result + N}` (parallel). -/
def reverseCopyReturnStd (out : Out α) (N : Nat) : Int := copyReturnStd out N

def reverseCopyReturnRanges (src : Range α) (out : Out α) (cap : Nat) : InOutResult :=
  copyReturnRanges src out cap

/-- [alg.reverse]/9 (Complexity): exactly `N` assignments. -/
theorem reverseCopy_count (src : Range α) (cap : Nat) :
    (reverseCopyWrites src cap).length = copyN src cap :=
  reverseCopyWrites_length src cap

/-- The Effects as a `WritesAt`. -/
theorem reverseCopyWrites_writesAt (src : Range α) (cap : Nat) :
    WritesAt (copyN src cap)
      (fun i => (src.elems.take (copyN src cap))[(copyN src cap) - 1 - i]?)
      (reverseCopyWrites src cap) :=
  ⟨reverseCopyWrites_length src cap, fun i hi => reverseCopyWrites_get src cap i hi⟩

/-! ## rotate -/

/-- [alg.rotate]/1: `M = middle - first` and `N = last - middle`; a left
rotation by `M` positions: the elements of `\\range{middle}{last}` followed by
those of `\\range{first}{middle}`. -/
def rotateWrites (l : List α) (m : Nat) : List α := l.drop m ++ l.take m

/-- [alg.rotate]/1 (Effects): for each non-negative integer `i < last - first`,
places the element from position `first + i` into position
`first + (i + (last - middle)) % (last - first)`. Hence position `j` holds
the element from position `first + (j + M) % (last - first)`. -/
theorem rotateWrites_get (l : List α) (m : Nat) (hm : m ≤ l.length) (j : Nat) (hj : j < l.length) :
    (rotateWrites l m)[j]? = l[(j + m) % l.length]? := by
  simp only [rotateWrites, List.getElem?_append, List.length_drop]
  by_cases h1 : j < l.length - m
  · rw [if_pos h1, List.getElem?_drop, Nat.mod_eq_of_lt (by omega : j + m < l.length)]
    simp only [Nat.add_comm]
  · rw [if_neg h1, List.getElem?_take]
    have h2 : j - (l.length - m) < m := by omega
    rw [if_pos h2]
    have h3 : j + m = (j - (l.length - m)) + l.length := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j - (l.length - m) < l.length)]

theorem rotateWrites_length (l : List α) (m : Nat) : (rotateWrites l m).length = l.length := by
  simp only [rotateWrites, List.length_append, List.length_drop, List.length_take]; omega

/-- Rotating by zero positions does nothing. -/
theorem rotateWrites_zero (l : List α) : rotateWrites l 0 = l := by
  simp [rotateWrites]

/-- Rotating by `last - first` positions does nothing. -/
theorem rotateWrites_all (l : List α) : rotateWrites l l.length = l := by
  simp [rotateWrites]

/-- Rotating by `m` and then by `k` (with `m + k ≤ last - first`) is a
rotation by `m + k` positions. -/
theorem rotateWrites_twice (l : List α) (m k : Nat) (hm : m ≤ l.length) (hk : m + k ≤ l.length) :
    rotateWrites (rotateWrites l m) k = rotateWrites l (m + k) := by
  have h1 : k ≤ (l.drop m).length := by simp only [List.length_drop]; omega
  simp only [rotateWrites]
  simp only [List.take_append, List.drop_append, Nat.sub_eq_zero_of_le h1, List.take_zero, List.drop_zero]
  simp only [List.nil_append, List.drop_drop, List.append_nil]
  rw [List.take_add, Nat.add_comm m k, List.append_assoc]

/-- [alg.rotate]/2 (Returns): `first + (last - middle)` (`std`);
`{first + (last - middle), last}` (`ranges`, plain); the parallel overloads
return `{first, middle, last}`. -/
def rotateReturnStd (src : Range α) (m : Nat) : Int := src.first + m

def rotateReturnRanges (src : Range α) (m : Nat) : Subrange :=
  ⟨src.first + m, src.last⟩

/-- [alg.rotate]/4 (Preconditions): the type of `*first` meets the
`ValueSwappable`, `MoveConstructible` and `MoveAssignable` requirements and
`ForwardIterator` meets the `ForwardIterator` requirements. -/
def rotatePre (value : Prop) : Prop := value

/-- [alg.rotate]/3 (Complexity): at most `last - first` swaps. -/
def rotateSwapBound (src : Range α) : Nat := src.length

/-! ## rotate_copy -/

/-- [alg.rotate]/5, [alg.rotate]/7 (Effects): for every non-negative integer
`i < N`, performs `*(result + i) = *(first + (i + M) % (last - first))`, where
`M = middle - first` and `N = min(last - first, result_last - result)`. -/
def rotateCopyWrites (src : Range α) (m : Nat) (cap : Nat) : List α :=
  (rotateWrites src.elems m).take (copyN src cap)

/-- The Effects elementwise. -/
theorem rotateCopyWrites_get (src : Range α) (m : Nat) (cap : Nat) (i : Nat) (hi : i < copyN src cap) :
    (rotateCopyWrites src m cap)[i]? = (rotateWrites src.elems m)[i]? := by
  simp only [rotateCopyWrites, List.getElem?_take]
  rw [if_pos hi]

theorem rotateCopyWrites_length (src : Range α) (m : Nat) (cap : Nat) :
    (rotateCopyWrites src m cap).length = copyN src cap := by
  simp only [rotateCopyWrites, List.length_take, rotateWrites_length, copyN, Range.length]
  exact Nat.min_eq_left (Nat.min_le_left _ _)

/-- The Effects as a `WritesAt`. -/
theorem rotateCopyWrites_writesAt (src : Range α) (m : Nat) (cap : Nat) :
    WritesAt (copyN src cap) (fun i => (rotateWrites src.elems m)[i]?) (rotateCopyWrites src m cap) :=
  ⟨rotateCopyWrites_length src m cap, fun i hi => rotateCopyWrites_get src m cap i hi⟩

/-- [alg.rotate]/6 (Returns): `result + N` (`std`);
`{last, result + N}` (`ranges`, plain); `{first + N, result + N}` (parallel). -/
def rotateCopyReturnStd (out : Out α) (N : Nat) : Int := copyReturnStd out N

def rotateCopyReturnRanges (src : Range α) (out : Out α) (cap : Nat) : InOutResult :=
  copyReturnRanges src out cap

/-- [alg.rotate]/8 (Complexity): exactly `N` assignments. -/
theorem rotateCopy_count (src : Range α) (m : Nat) (cap : Nat) :
    (rotateCopyWrites src m cap).length = copyN src cap :=
  rotateCopyWrites_length src m cap

end CppStd.Algorithms.Part04
