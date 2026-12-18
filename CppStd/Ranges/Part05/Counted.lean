import CppStd.Ranges.Part05.Model

/-!
# [range.counted] Counted view
-/

namespace CppStd.Ranges.Part05

/-! ## Overview -/

/-- [range.counted]/1: a counted range `[i, n)` for an iterator `i` (modeled as
an offset into the underlying range) and a non-negative integer `n`: the
elements from offset `start` on, at most `count` of them. -/
structure CountedRange (α : Type) where
  /-- The underlying range. -/
  base : Under α
  /-- The iterator `i`. -/
  start : Nat
  /-- The non-negative integer `n`. -/
  count : Nat
  deriving Repr

/-- [range.counted]/1: the elements of the counted range `[i, n)`. -/
def CountedRange.elems (c : CountedRange α) : List α := (c.base.elems.drop c.start).take c.count

/-- [range.counted]/1: the elements of a counted range are a contiguous slice
of the underlying range. -/
theorem CountedRange.elems_eq_slice (c : CountedRange α) :
    c.elems = (c.base.elems.drop c.start).take c.count := rfl

/-- [range.counted]/1: `ranges::size` of a counted range is at most `n`. -/
theorem CountedRange.elems_length_le (c : CountedRange α) : c.elems.length ≤ c.count := by
  simp [elems]
  omega

/-! ## `views::counted` -/

/-- [range.counted]/2: `T = decay_t<decltype((E))>` models
`contiguous_iterator`. -/
structure CountedFacts where
  /-- `T` models `contiguous_iterator`. -/
  contiguous : Bool
  /-- `T` models `random_access_iterator`. -/
  randomAccess : Bool
  deriving Repr

/-- [range.counted]/2: `decltype((F))` models `convertible_to<D>`. -/
def CountedConvertible (ok : Bool) : Prop := ok = true

/-- The result of `views::counted(E, F)`: a `span`, a `subrange` or a
`subrange` of a `counted_iterator`, all presenting the same elements. -/
inductive CountedResult (α : Type) where
  /-- `span(to_address(E), static_cast<size_t>(static_cast<D>(F)))`. -/
  | span (r : CountedRange α)
  /-- `subrange(E, E + static_cast<D>(F))`, `E` evaluated only once. -/
  | subrange (r : CountedRange α)
  /-- `subrange(counted_iterator(E, F), default_sentinel)`. -/
  | countedIterator (r : CountedRange α)
  deriving Repr

/-- The elements presented by a `views::counted` result. -/
def CountedResult.elems (x : CountedResult α) : List α :=
  match x with
  | .span r => r.elems
  | .subrange r => r.elems
  | .countedIterator r => r.elems

/-- [range.counted]/2: `views::counted(E, F)` is ill-formed when `decltype((F))`
does not model `convertible_to<iter_difference_t<T>>`. -/
def viewsCountedIllFormed (ok : Bool) : Bool := !ok

/-- [range.counted]/2: the customization point object `views::counted`. -/
def viewsCounted (u : Under α) (i n : Nat) (f : CountedFacts) : CountedResult α :=
  if f.contiguous then .span ⟨u, i, n⟩
  else if f.randomAccess then .subrange ⟨u, i, n⟩
  else .countedIterator ⟨u, i, n⟩

/-- [range.counted]/2: whichever branch is taken, the presented elements are
the counted range `[i, n)`. -/
theorem viewsCounted_elems (u : Under α) (i n : Nat) (f : CountedFacts) :
    (viewsCounted u i n f).elems = (u.elems.drop i).take n := by
  by_cases hc : f.contiguous = true
  · simp [viewsCounted, hc, CountedResult.elems, CountedRange.elems]
  · by_cases hra : f.randomAccess = true
    · simp [viewsCounted, hc, hra, CountedResult.elems, CountedRange.elems]
    · simp [viewsCounted, hc, hra, CountedResult.elems, CountedRange.elems]

/-- [range.counted]/2: a contiguous iterator yields a `span`. -/
theorem viewsCounted_span (u : Under α) (i n : Nat) (f : CountedFacts) (h : f.contiguous = true) :
    ∃ r, viewsCounted u i n f = .span r := by
  simp [viewsCounted, h]

/-- [range.counted]/2: a random access (non-contiguous) iterator yields a
`subrange`. -/
theorem viewsCounted_subrange (u : Under α) (i n : Nat) (f : CountedFacts)
    (h : f.contiguous = false) (hra : f.randomAccess = true) :
    ∃ r, viewsCounted u i n f = .subrange r := by
  simp [viewsCounted, h, hra]

/-- [range.counted]/2: any other iterator yields a `subrange` of a
`counted_iterator`. -/
theorem viewsCounted_countedIterator (u : Under α) (i n : Nat) (f : CountedFacts)
    (h : f.contiguous = false) (hra : f.randomAccess = false) :
    ∃ r, viewsCounted u i n f = .countedIterator r := by
  simp [viewsCounted, h, hra]

/-- [range.counted]/2: a counted range starting at the beginning with the full
count presents the whole range. -/
theorem CountedRange.elems_full (u : Under α) : (⟨u, 0, u.elems.length⟩ : CountedRange α).elems = u.elems := by
  simp [elems]

/-- [range.counted]/2: a zero count presents no elements. -/
theorem CountedRange.elems_zero (u : Under α) (i : Nat) : (⟨u, i, 0⟩ : CountedRange α).elems = [] := by
  simp [elems]

end CppStd.Ranges.Part05
