import CppStd.Algorithms.Part04.Common
import CppStd.Algorithms.Part04.Copy

/-!
# [alg.remove] Remove

`std::remove`, `std::remove_if`, `std::remove_copy`, `std::remove_copy_if` and
the `ranges` overloads `remove`, `remove_if`, `remove_copy`, `remove_copy_if`.

For every element `x` in the range, `E(x)` is `x == value` (`remove`,
`remove_copy`) or `pred(x)` (`remove_if`, `remove_copy_if`). The algorithms
eliminate (`remove`, `remove_if`) or omit (`remove_copy`, `remove_copy_if`)
the elements for which `E(x)` is `true`.
-/

namespace CppStd.Algorithms.Part04

/-- [alg.remove]/1 (Effects): the elements that remain: those for which `E`
is `false`, in their original relative order ([alg.remove]/1 is stable,
[algorithm.stable]). -/
def removeKept (E : α → Bool) (l : List α) : List α := l.filter (fun x => !E x)

/-- [alg.remove]/1 is stable: the remaining elements are a subsequence of the
original ones. -/
theorem removeKept_stable (E : α → Bool) (l : List α) : Subsequence l (removeKept E l) :=
  Subsequence.filter _ l

/-- The number of remaining elements ([alg.remove]/2: the returned end of the
resulting range is `first + K`). -/
def removeK (E : α → Bool) (src : Range α) : Nat := (removeKept E src.elems).length

/-- [alg.remove]/1 (Effects): eliminates all the elements referred to by
iterator `i` in `\range{first}{last}` for which `E(*i)` holds. The first `K`
elements of the post-state are the remaining elements; the remaining
`last - first - K` elements are in a valid but unspecified state. -/
def RemovePost (E : α → Bool) (src : Range α) (o' : Range α) : Prop :=
  ∃ tail, tail.length = src.length - removeK E src ∧ o'.elems = removeKept E src.elems ++ tail

/-- The first `K` elements of the post-state are exactly the remaining ones. -/
theorem RemovePost_get (E : α → Bool) (src : Range α) (o' : Range α) (h : RemovePost E src o')
    (i : Nat) (hi : i < removeK E src) :
    o'.elems[i]? = (removeKept E src.elems)[i]? := by
  obtain ⟨tail, _, heq⟩ := h
  rw [heq, List.getElem?_append]
  have : i < (removeKept E src.elems).length := hi
  rw [if_pos this]

/-- [alg.remove]/2 (Returns): `first + K`, the end of the resulting range
(`std`); `{first + K, last}`, a subrange starting at the end of the
resulting range (`ranges`). -/
def removeReturnStd (E : α → Bool) (src : Range α) : Int := src.first + removeK E src

def removeReturnRanges (E : α → Bool) (src : Range α) : Subrange :=
  ⟨src.first + removeK E src, src.last⟩

/-- [alg.remove]/3 (Complexity): exactly `last - first` applications of the
predicate. -/
def removeCount (src : Range α) : Nat := src.length

/-- If no element satisfies `E`, the range is unchanged and `K = last - first`. -/
theorem removeKept_none (E : α → Bool) : ∀ l : List α, (∀ x ∈ l, E x = false) → removeKept E l = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    simp only [removeKept, List.filter_cons, h x List.mem_cons_self, Bool.not_false, ite_true]
    exact congrArg (List.cons x) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem removeReturnStd_none (E : α → Bool) (src : Range α) (h : ∀ x ∈ src.elems, E x = false) :
    removeK E src = src.length ∧ removeKept E src.elems = src.elems := by
  have hm : removeKept E src.elems = src.elems := removeKept_none E src.elems h
  exact ⟨by rw [removeK, Range.length, hm], hm⟩

/-- The predicate `E(x)` for the four algorithms. -/
def removeE (value : α) [BEq α] (x : α) : Bool := value == x

/-! ## remove_copy, remove_copy_if -/

/-- [alg.remove]/5, [alg.remove]/8 (Effects): copies only the elements for
which `E` is `false` to `\range{result}{result + N}`, where `N` is the number
of such elements or `result_last - result`, whichever is the smaller. -/
def removeCopy (E : α → Bool) (src : Range α) (cap : Nat) : List α × Nat :=
  copyIf (fun x => !E x) (fun x => x) src cap

/-- The Effects elementwise: the `i`th value written is the `i`th remaining
element. -/
theorem removeCopy_writes (E : α → Bool) (src : Range α) (cap : Nat) :
    WritesAt (copyIfN (fun x => !E x) src cap)
      (fun i => ((src.elems.filter (fun x => !E x))[i]?).map (fun x => x)) (removeCopy E src cap).1 :=
  copyIf_writes _ _ src cap

/-- [alg.remove]/5 is stable: the copied elements are a subsequence of the
original ones. -/
theorem removeCopy_stable (E : α → Bool) (src : Range α) (cap : Nat) :
    Subsequence src.elems ((removeCopy E src cap).1) := by
  rw [← List.map_id src.elems, removeCopy]
  exact copyIf_stable _ _ src cap

/-- [alg.remove]/6, [alg.remove]/9 (Returns): `result + N` (`std`);
`{last, result + N}` (`ranges`, plain); `{first + K, result + N}` when the
output range is too short. -/
def removeCopyReturnStd (E : α → Bool) (src : Range α) (out : Out α) (cap : Nat) : Int :=
  out.result + copyIfN (fun x => !E x) src cap

def removeCopyReturnRanges (E : α → Bool) (src : Range α) (out : Out α) (cap : Nat) : InOutResult :=
  copyIfReturnRanges (fun x => !E x) src out cap

/-- [alg.remove]/7, [alg.remove]/10 (Complexity): exactly `last - first`
applications of the predicate. -/
def removeCopyCount (src : Range α) : Nat := src.length

/-- [alg.remove]/5 (Remarks): the elements of the two ranges may be the same. -/
theorem removeCopy_in_place (E : α → Bool) (src : Range α) :
    (removeCopy E src src.length).1 = removeKept E src.elems := by
  rw [removeCopy, copyIf_writes_eq]
  have hn : copyIfN (fun x => !E x) src src.length = (List.filter (fun x => !E x) src.elems).length :=
    Nat.min_eq_right (List.length_filter_le _ _)
  rw [hn, List.take_of_length_le (Nat.le_refl _)]
  show List.map id (List.filter (fun x => !E x) src.elems) = removeKept E src.elems
  rw [List.map_id]
  rfl

end CppStd.Algorithms.Part04
