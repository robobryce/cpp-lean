/-
Copyright (c) 2025

Formalization of [range.cartesian.iterator] for `CppStd.Ranges.Part08`:
`operator++(int)` (/13).
-/
import CppStd.Ranges.Part08.Cartesian

/-!
# The two overloads of `operator++(int)`

[range.cartesian.iterator]/13 declares two member functions:

```
constexpr void operator++(int);
constexpr iterator operator++(int) requires forward_range<maybe-const<Const, First>> = default;
```

Both have *Effects*: `++*this`.  They are distinct overloads (they differ in
their requires-clause, so the second is more constrained and is selected
whenever it is available) and, crucially, they differ in what they *return*:
the defaulted one returns a copy of `*this` taken before the increment
([over.inc]), the other returns nothing.  `Cartesian.lean` only records the
requires-clause (`Member.postIncReturningIterator`).  This file formalizes
the results and proves the two overloads cannot be confused on the basis of
their effects alone.
-/

namespace CppStd.Ranges.Part08

open CartesianIterator

/-- [range.cartesian.iterator]/13 *Effects* of the unconstrained overload
`constexpr void operator++(int)`: `++*this`; the result is `void`. -/
def postIncVoid (sizes : List Int) (i : CartesianIterator) : Unit × CartesianIterator :=
  ((), inc sizes i)

/-- [range.cartesian.iterator]/13 *Effects* of the defaulted overload
`constexpr iterator operator++(int) requires forward_range<...> = default;`:
`++*this`, and the result ([over.inc]) is a copy of `*this` before the
increment. -/
def postIncIter (sizes : List Int) (i : CartesianIterator) : CartesianIterator × CartesianIterator :=
  (i, inc sizes i)

/-- [range.cartesian.iterator]/13: both overloads have the same *Effects* on
`*this`. -/
theorem postInc_effects (sizes : List Int) (i : CartesianIterator) :
    (postIncVoid sizes i).2 = (postIncIter sizes i).2 := rfl

/-- The defaulted overload returns the value of `*this` before the increment. -/
theorem postIncIter_fst (sizes : List Int) (i : CartesianIterator) : (postIncIter sizes i).1 = i := rfl

/-- `void` carries no information. -/
theorem unit_eq_unit (u : Unit) : u = () := rfl

/-- [range.cartesian.iterator]/13: the two overloads are distinguished by their
results, not only by their requires-clauses: no function reading the `void`
result can reproduce the `iterator` result of the defaulted overload on two
distinct iterators. -/
theorem postInc_overloads_distinguished {sizes : List Int} {i j : CartesianIterator}
    (hij : i.current ≠ j.current) (f : Unit → CartesianIterator) :
    ¬ (f (postIncVoid sizes i).1 = (postIncIter sizes i).1 ∧
      f (postIncVoid sizes j).1 = (postIncIter sizes j).1) := by
  rintro ⟨h1, h2⟩
  apply hij
  have hij' : i = j :=
    calc i = (postIncIter sizes i).1 := rfl
      _ = f (postIncVoid sizes i).1 := h1.symm
      _ = f (postIncVoid sizes j).1 := rfl
      _ = (postIncIter sizes j).1 := h2
      _ = j := rfl
  rw [hij']

/-- The defaulted overload is exactly the one whose requires-clause
`forward_range<maybe-const<Const, First>>` holds (when every `maybe-const<Const, V>`
is a range). -/
theorem postIncReturningIterator_available (Const : Bool) (First : ViewType) (Vs : List ViewType) :
    Member.available Const First Vs .postIncReturningIterator
      = (maybeConstPack Const First Vs).map (fun (f, _) => f.forward) := by
  simp only [Member.available]

theorem postIncReturningIterator_available' (Const : Bool) (First : ViewType) (Vs : List ViewType)
    (vs : List RangeConcepts) (h : Vs.mapM (·.maybeConst Const) = some vs) :
    Member.available Const First Vs .postIncReturningIterator
      = (First.maybeConst Const).map (fun f => f.forward) := by
  rw [postIncReturningIterator_available]
  simp only [maybeConstPack, h]
  cases First.maybeConst Const with
  | none => rfl
  | some f => rfl

end CppStd.Ranges.Part08
