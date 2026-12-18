import CppStd.Algorithms.Part04.Common
import CppStd.Algorithms.Part04.Copy

/-!
# [alg.replace] Replace

`std::replace`, `std::replace_if`, `std::replace_copy`, `std::replace_copy_if`
and the `ranges` overloads `replace`, `replace_if`, `replace_copy`,
`replace_copy_if`.

For every element `x` in the range, `E(x)` is `x == old_value` (`replace`,
`replace_copy`) or `pred(x)` (`replace_if`, `replace_copy_if`). If `E(x)` is
`true`, `x` is replaced by `new_value`.
-/

namespace CppStd.Algorithms.Part04

/-- The replacement function: elements with `E` true are replaced by
`new_value`, the others are kept. -/
def replaced (E : α → Bool) (newValue : α) (x : α) : α := if E x then newValue else x

/-- [alg.replace]/1, [alg.replace]/3 (Effects): substitutes elements referred
by iterators `i` in `\range{first}{last}` for which `E(*i)` is `true` with
`new_value`: `*i = new_value`. The post-state of the range. -/
def replaceWrites (E : α → Bool) (newValue : α) (src : Range α) : List α :=
  src.elems.map (replaced E newValue)

/-- The Effects elementwise. -/
theorem replaceWrites_get (E : α → Bool) (newValue : α) (src : Range α) (i : Nat) :
    (replaceWrites E newValue src)[i]? = (src.elems[i]?).map (replaced E newValue) :=
  List.getElem?_map

/-- Elements for which `E` holds hold `new_value` afterwards. -/
theorem replaceWrites_replaced (E : α → Bool) (newValue : α) (src : Range α) (i : Nat) (x : α)
    (hx : src.get? i = some x) (hE : E x = true) :
    (replaceWrites E newValue src)[i]? = some newValue := by
  have hx' : src.elems[i]? = some x := hx
  simp only [replaceWrites_get, hx', Option.map_some, replaced]
  rw [hE]
  rfl

/-- Elements for which `E` does not hold are left unchanged. -/
theorem replaceWrites_kept (E : α → Bool) (newValue : α) (src : Range α) (i : Nat) (x : α)
    (hx : src.get? i = some x) (hE : E x = false) :
    (replaceWrites E newValue src)[i]? = some x := by
  have hx' : src.elems[i]? = some x := hx
  simp only [replaceWrites_get, hx', Option.map_some, replaced]
  rw [hE]
  rfl

/-- [alg.replace]/4, [alg.replace]/9 (Returns): `last` (`std`); `{last, last}`
for the `ranges` overloads (an empty `subrange` starting at `last`). -/
def replaceReturnStd (src : Range α) : Int := src.last

def replaceReturnRanges (src : Range α) : Subrange := ⟨src.last, src.last⟩

/-- [alg.replace]/5 (Complexity): exactly `last - first` applications of the
predicate. -/
theorem replaceWrites_count (E : α → Bool) (newValue : α) (src : Range α) :
    (replaceWrites E newValue src).length = src.length := by
  simp only [replaceWrites, Range.length, List.length_map]

/-- [alg.replace]/2 (Mandates): `new_value` is writable. -/
def replaceMandate (writable : Prop) : Requirement := makeMandate writable

/-! ## replace_copy, replace_copy_if -/

/-- [alg.replace]/6, [alg.replace]/10 (Effects): for each non-negative integer
`n < N`, performs `*(result + n) = E(*i) ? new_value : *(first + n)` where
`i` is `first + n`. -/
def replaceCopyWrites (E : α → Bool) (newValue : α) (src : Range α) (cap : Nat) : List α :=
  copyWrites (replaced E newValue) src cap

/-- The Effects elementwise. -/
theorem replaceCopyWrites_writes (E : α → Bool) (newValue : α) (src : Range α) (cap : Nat) :
    WritesAt (copyN src cap) (fun i => (src.get? i).map (replaced E newValue))
      (replaceCopyWrites E newValue src cap) :=
  copyWrites_writes _ src cap

/-- [alg.replace]/7, [alg.replace]/11 (Returns): `result + N` (`std`);
`{last, result + N}` (`ranges`, plain); `{first + N, result + N}` (parallel). -/
def replaceCopyReturnStd (out : Out α) (N : Nat) : Int := copyReturnStd out N

def replaceCopyReturnRanges (src : Range α) (out : Out α) (cap : Nat) : InOutResult :=
  copyReturnRanges src out cap

/-- [alg.replace]/8, [alg.replace]/12 (Complexity): exactly `N` applications. -/
theorem replaceCopyWrites_length (E : α → Bool) (newValue : α) (src : Range α) (cap : Nat) :
    (replaceCopyWrites E newValue src cap).length = copyN src cap :=
  copyWrites_length _ src cap

/-- [alg.replace]/7, [alg.replace]/11 (Remarks): the elements of the two
ranges may be the same, i.e. `result` may be `first`: then `replace_copy` is
`replace` restricted to the first `N` elements. -/
theorem replaceCopy_in_place (E : α → Bool) (newValue : α) (src : Range α) :
    replaceCopyWrites E newValue src src.length = replaceWrites E newValue src := by
  simp only [replaceCopyWrites, copyWrites, copyN, replaceWrites]
  rw [Nat.min_eq_left (Nat.le_refl _)]
  exact congrArg (List.map _) List.take_length

/-- [alg.replace]/6 (Preconditions): `\range{first}{last}` and
`\range{result}{result_last}` do not overlap (unless `result` is `first`). -/
def replaceCopyPre (src : Range α) (out : Out α) : Prop := src.notIn out.result ∨ out.result = src.first

/-- The predicate `E(x)` for the four algorithms. -/
def replaceE (old : α) [BEq α] (x : α) : Bool := old == x

/-- [alg.replace]/1 (Remarks): for `replace`, `E(x)` is `x == old_value`; `==`
is symmetric for `LawfulBEq`. -/
theorem replaceE_eq (old : α) [BEq α] (x : α) : replaceE old x = (old == x) := by
  rfl

end CppStd.Algorithms.Part04
