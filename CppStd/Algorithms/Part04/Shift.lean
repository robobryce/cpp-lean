import CppStd.Algorithms.Part04.Common
import CppStd.Algorithms.Part04.Copy

/-!
# [alg.shift] Shift

`std::shift_left`, `std::shift_right` and the `ranges` overloads
`shift_left`, `shift_right`.
-/

namespace CppStd.Algorithms.Part04

/-- The non-negative count of positions shifted: `max(0, n)`. -/
def shiftNN (n : Int) : Nat := copyNM n

/-! ## shift_left -/

/-- [alg.shift]/1 (Preconditions): `n >= 0` is `true`; the type of `*first`
meets the `MoveAssignable` requirements and `ForwardIterator` meets the
`ForwardIterator` requirements. -/
def shiftLeftPre (n : Int) (moveAssignable : Prop) : Prop :=
  n ≥ 0 ∧ moveAssignable

/-- [alg.shift]/2 (Effects): if `n == 0` or `n >= last - first`, does nothing;
otherwise moves the element from position `first + n + i` into `first + i`
for each non-negative integer `i < (last - first) - n`. The first
`(last - first) - n` elements of the post-state are the last `N - n` elements
of the range; the remaining ones are in a valid but unspecified state. -/
def shiftLeftPost (src : Range α) (n : Int) (o' : Range α) : Prop :=
  let N := shiftNN n
  if N = 0 ∨ src.length ≤ N then o'.elems = src.elems
  else ∃ tail, tail.length = N ∧ o'.elems = src.elems.drop N ++ tail

/-- The Effects elementwise in the shifted case. -/
theorem shiftLeftPost_get (src : Range α) (n : Int) (o' : Range α) (h : shiftLeftPost src n o')
    (i : Nat) (hi : i + shiftNN n < src.length) :
    o'.elems[i]? = src.elems[i + shiftNN n]? := by
  by_cases h0 : shiftNN n = 0 ∨ src.length ≤ shiftNN n
  · rw [shiftLeftPost, if_pos h0] at h
    rw [h]
    have : shiftNN n = 0 := by
      rcases h0 with h0' | h1'
      · exact h0'
      · exact absurd (by omega : shiftNN n < src.length) (by omega)
    rw [this, Nat.add_zero]
  · rw [shiftLeftPost, if_neg h0] at h
    obtain ⟨tail, _, heq⟩ := h
    simp only [Range.length] at hi
    rw [heq, List.getElem?_append, List.length_drop, if_pos (by omega), List.getElem?_drop, Nat.add_comm]

/-- [alg.shift]/3 (Returns): `NEW_LAST = first + (last - first - n)` if
`n < last - first`, otherwise `first` (`std`); `{first, NEW_LAST}` (`ranges`). -/
def shiftLeftReturnStd (src : Range α) (n : Int) : Int :=
  if (n : Int) < src.length ∧ 0 ≤ n then src.first + (src.length - shiftNN n) else src.first

def shiftLeftReturnRanges (src : Range α) (n : Int) : Subrange :=
  ⟨src.first, shiftLeftReturnStd src n⟩

/-- [alg.shift]/4 (Complexity): at most `(last - first) - n` assignments. -/
def shiftLeftAssignments (src : Range α) (n : Int) : Nat := src.length - shiftNN n

/-! ## shift_right -/

/-- [alg.shift]/5 (Preconditions): `n >= 0` is `true`; the type of `*first`
meets the `MoveAssignable` requirements and `ForwardIterator` meets the
`BidirectionalIterator` or `ValueSwappable` requirements. -/
def shiftRightPre (n : Int) (moveAssignable : Prop) : Prop :=
  n ≥ 0 ∧ moveAssignable

/-- [alg.shift]/6 (Effects): if `n == 0` or `n >= last - first`, does nothing;
otherwise moves the element from position `first + i` into `first + n + i`
for each non-negative integer `i < (last - first) - n`, starting from
`i = (last - first) - n - 1` and proceeding to `i = 0` for the non-parallel
overloads in namespace `std` (with a bidirectional iterator) and `ranges`. -/
def shiftRightPost (src : Range α) (n : Int) (o' : Range α) : Prop :=
  let N := shiftNN n
  if N = 0 ∨ src.length ≤ N then o'.elems = src.elems
  else ∃ head, head.length = N ∧ o'.elems = head ++ src.elems.take (src.length - N)

/-- The Effects elementwise in the shifted case. -/
theorem shiftRightPost_get (src : Range α) (n : Int) (o' : Range α) (h : shiftRightPost src n o')
    (i : Nat) (hi : i + shiftNN n < src.length) :
    o'.elems[i + shiftNN n]? = src.elems[i]? := by
  by_cases h0 : shiftNN n = 0 ∨ src.length ≤ shiftNN n
  · rw [shiftRightPost, if_pos h0] at h
    rw [h]
    have : shiftNN n = 0 := by
      rcases h0 with h0' | h1'
      · exact h0'
      · exact absurd (by omega : shiftNN n < src.length) (by omega)
    rw [this, Nat.add_zero]
  · rw [shiftRightPost, if_neg h0] at h
    obtain ⟨head, hlen, heq⟩ := h
    simp only [Range.length] at hi
    rw [heq, List.getElem?_append, hlen, if_neg (by omega : ¬ i + shiftNN n < shiftNN n),
      List.getElem?_take, Nat.add_sub_cancel]
    simp only [Range.length, show i < src.elems.length - shiftNN n by omega, ite_true]

/-- [alg.shift]/7 (Returns): `NEW_FIRST = first + n` if `n < last - first`,
otherwise `last` (`std`); `{NEW_FIRST, last}` (`ranges`). -/
def shiftRightReturnStd (src : Range α) (n : Int) : Int :=
  if (n : Int) < src.length ∧ 0 ≤ n then src.first + shiftNN n else src.last

def shiftRightReturnRanges (src : Range α) (n : Int) : Subrange :=
  ⟨shiftRightReturnStd src n, src.last⟩

/-- [alg.shift]/8 (Complexity): at most `(last - first) - n` assignments. -/
def shiftRightAssignments (src : Range α) (n : Int) : Nat := src.length - shiftNN n

/-- Shifting left by `n` and then right by `n` (with `n < last - first`)
restores the first `last - first - n` elements; the last `n` elements are
unspecified. -/
theorem shiftLeftRight (src : Range α) (n : Int) (o' o'' : Range α)
    (h1 : shiftLeftPost src n o') (h2 : shiftRightPost o' n o'') (hn : shiftNN n < src.length) :
    ∀ i, i + shiftNN n < src.length → o''.elems[i + shiftNN n]? = src.elems[i + shiftNN n]? := by
  have hl : o'.length = src.length := by
    simp only [Range.length] at hn ⊢
    rw [shiftLeftPost] at h1
    by_cases h0 : shiftNN n = 0 ∨ src.length ≤ shiftNN n
    · rw [if_pos h0] at h1
      rw [h1]
    · rw [if_neg h0] at h1
      obtain ⟨tail, htail, heq⟩ := h1
      simp only [Range.length, heq, List.length_append, List.length_drop]
      omega
  intro i hi
  rw [shiftRightPost_get o' n o'' h2 i (by rw [hl]; exact hi)]
  rw [shiftLeftPost_get src n o' h1 i hi]

end CppStd.Algorithms.Part04
