import CppStd.Ranges.Part02.Common
import CppStd.Ranges.Part02.Subrange

/-!
# [range.dangling] Dangling iterator handling, [range.elementsof] Class template `elements_of`
-/

namespace CppStd.Ranges.Part02

/-! ## [range.dangling] -/

/-- `std::ranges::dangling` ([range.dangling]/1): an empty class with a
default constructor and a constructor from any argument list, both `noexcept`. -/
structure Dangling where
  deriving Repr, DecidableEq, Inhabited

namespace Dangling

/-- `constexpr dangling() noexcept = default;`. -/
def default : Dangling := ⟨⟩

/-- `constexpr dangling(auto&&...) noexcept {}`: constructible from any
argument of any type (and from no argument via the default constructor). -/
def of (_ : α) : Dangling := ⟨⟩

/-- Every `dangling` object is the same: the class has no state, so nothing
of the iterator it replaces can be observed through it. -/
theorem eq_default (d : Dangling) : d = Dangling.default := rfl

/-- `dangling` is constructible from a `dangling`: the constructor accepts
`auto&&...`. -/
theorem of_dangling (d : Dangling) : Dangling.of d = d := rfl

end Dangling

/-- [range.dangling]/3: for a type `R` that models `range`,
`borrowed_iterator_t<R>` is `iterator_t<R>` if `R` models `borrowed_range`,
otherwise `dangling`. -/
def borrowedIteratorT (borrowed : Bool) (iter : Type) : Type :=
  if borrowed then iter else Dangling

/-- [range.dangling]/3: `borrowed_subrange_t<R>` is `subrange<iterator_t<R>>`
if `R` models `borrowed_range`, otherwise `dangling`. -/
def borrowedSubrangeT (borrowed : Bool) (iter : Type) : Type :=
  if borrowed then Subrange iter iter .unsized else Dangling

theorem borrowedIteratorT_borrowed (iter : Type) : borrowedIteratorT true iter = iter := by
  simp [borrowedIteratorT]

theorem borrowedIteratorT_not_borrowed (iter : Type) : borrowedIteratorT false iter = Dangling := by
  simp [borrowedIteratorT]

theorem borrowedSubrangeT_borrowed (iter : Type) :
    borrowedSubrangeT true iter = Subrange iter iter .unsized := by simp [borrowedSubrangeT]

theorem borrowedSubrangeT_not_borrowed (iter : Type) :
    borrowedSubrangeT false iter = Dangling := by simp [borrowedSubrangeT]

/-- [range.dangling]/1: an algorithm that returns an iterator or a subrange
into a range argument returns `dangling` when the argument is an rvalue range
that does not model `borrowed_range`; an lvalue range always models
`borrowed_range` ([range.range]/`borrowed_range`: `R` models it when `R` is an
lvalue reference or `enable_borrowed_range<remove_cvref_t<R>>` is derived from
`true_type`). -/
def returnsDangling (isRvalue : Bool) (enableBorrowed : Bool) : Bool :=
  isRvalue && !enableBorrowed

theorem returnsDangling_of_lvalue (enableBorrowed : Bool) :
    returnsDangling false enableBorrowed = false := by simp [returnsDangling]

theorem returnsDangling_of_enabled (isRvalue : Bool) :
    returnsDangling isRvalue true = false := by simp [returnsDangling]

theorem returnsDangling_rvalue_not_enabled :
    returnsDangling true false = true := by simp [returnsDangling]

/-- `borrowed_range<R&&>` reduces to the `enable_borrowed_range` specialization
of the referenced type. -/
theorem returnsDangling_rvalue (enableBorrowed : Bool) :
    returnsDangling true enableBorrowed = !enableBorrowed := by simp [returnsDangling]

/-! ### The example of [range.dangling]/2 -/

/-- `f()` is an rvalue `vector<int>`, which does not model `borrowed_range` (no
`enable_borrowed_range` specialization); the lvalue `vec` and the
`subrange{vec}` do model it. -/
theorem example_dangling :
    returnsDangling true false = true ∧ returnsDangling false false = false ∧
      returnsDangling false true = false := by decide

/-- Consequently the result of `#1` has type `ranges::dangling` and the results
of `#2` and `#3` have type `vector<int>::iterator`. -/
theorem example_types :
    borrowedIteratorT false Nat = Dangling ∧ borrowedIteratorT true Nat = Nat := by
  simp [borrowedIteratorT]

/-! ## [range.elementsof] Class template `elements_of` -/

/-- `elements_of<R, Allocator>` ([range.elementsof]): encapsulates a range
and acts as a tag in overload sets to disambiguate when a range should be
treated as a sequence rather than as a single value. Both members are
`[[no_unique_address]]`. -/
structure ElementsOf (R : Type) (Allocator : Type) where
  /-- `[[no_unique_address]] R range;`. -/
  range : R
  /-- `[[no_unique_address]] Allocator allocator = Allocator();`. -/
  allocator : Allocator
  deriving Repr

/-- The constraint of the class template `template<range R, class Allocator =
allocator<byte>>`: `R` models `range` ([range.range]). -/
def ElementsOf.constraint (isRange : Bool) : Prop := isRange = true

/-- The deduction guide `elements_of(R&&, Allocator = Allocator()) ->
elements_of<R&&, Allocator>` ([temp.deduct.call]/5: a forwarding reference
deduces an rvalue reference type for an rvalue argument): the pair of deduced
type arguments is `(R&&, Allocator)` for an rvalue and `(R&, Allocator)` for
an lvalue. -/
def ElementsOf.deduced (isRvalue : Bool) (_R : Type) (Allocator : Type) : CppStd.RefKind × Type :=
  (if isRvalue then .rvalue else .lvalue, Allocator)

theorem ElementsOf.deduced_rvalue (R : Type) (A : Type) :
    ElementsOf.deduced true R A = (.rvalue, A) := by simp [ElementsOf.deduced]

theorem ElementsOf.deduced_lvalue (R : Type) (A : Type) :
    ElementsOf.deduced false R A = (.lvalue, A) := by simp [ElementsOf.deduced]

/-- A `tag` distinguishes the two meanings a range can have when yielded to a
`generator<any>` in the example of [range.elementsof]. -/
inductive Yield (R : Type) where
  /-- `co_yield r;`: yield `r` as a single value. -/
  | whole (r : R)
  /-- `co_yield ranges::elements_of(r);`: yield each element of `r`. -/
  | elements (r : R)
  deriving Repr

/-- The sequence of values produced by a yield into a `generator<V>`:
`whole` maps a range to the single value it is yielded as, `elem` maps an
element to a value. -/
def Yield.toList (whole : R → V) (elem : Elem → V) (toElems : R → List Elem) :
    Yield R → List V
  | .whole r => [whole r]
  | .elements r => (toElems r).map elem

/-- Example: yielding `elements_of(r)` yields each element; yielding `r`
yields one value (the range itself, as `any`). -/
example : Yield.toList (fun (r : List Nat) => Sum.inr r) Sum.inl id
    (Yield.elements [1, 2, 3] : Yield (List Nat)) = [Sum.inl 1, Sum.inl 2, Sum.inl 3] := rfl

example : Yield.toList (fun (r : List Nat) => Sum.inr r) Sum.inl id
    (Yield.whole [1, 2, 3] : Yield (List Nat)) = [Sum.inr [1, 2, 3]] := rfl

end CppStd.Ranges.Part02
