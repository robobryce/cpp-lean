import CppStd.Ranges.Part02.Common

/-!
# [view.interface] View interface

`view_interface<D>` ([view.interface.general]/1) is a helper for defining
view-like types that offer a container-like interface. Its members are
specified in terms of the range access functions of [range.access] applied to
`derived()`, which denotes the derived type `D`. The facts about `D` that the
requires-clauses and bodies use are collected in `DerivedOps`; one record
describes `D` and another the `const D` overloads.
-/

namespace CppStd.Ranges.Part02

/-- Exceptions thrown by members of `view_interface`. -/
inductive ViewInterfaceExn where
  /-- `std::out_of_range`, thrown by `at` ([view.interface.members] `at`). -/
  | outOfRange
  deriving Repr, DecidableEq

/-- The range access and iterator operations on a type `X` (either `D` or
`const D`) that the members of `view_interface<D>` use on `derived()`:
`ranges::begin`, `ranges::end`, `ranges::cbegin`, `ranges::cend`,
`ranges::size`, `ranges::distance`, `ranges::empty`, `ranges::prev`,
`to_address` ([range.access], [iterator.primitives]) and the iterator
operations `*`, `[]` and `==`. -/
structure DerivedOps (X : Type) where
  /-- `iterator_t<X>`. -/
  Iter : Type
  /-- `sentinel_t<X>`. -/
  Sent : Type
  /-- `range_reference_t<X>`. -/
  Elem : Type
  /-- Pointer type returned by `to_address`. -/
  Ptr : Type
  /-- `ranges::begin(derived())`. -/
  rangeBegin : X → Iter
  /-- `ranges::end(derived())`. -/
  rangeEnd : X → Sent
  /-- `ranges::cbegin(derived())`. -/
  rangeCbegin : X → Iter
  /-- `ranges::cend(derived())`. -/
  rangeCend : X → Sent
  /-- `i == s`. -/
  eq : Iter → Sent → Bool
  /-- `ranges::size(derived())`; meaningful when `sized`. -/
  rangeSize : X → Nat
  /-- `ranges::distance(derived())`. -/
  rangeDistance : X → Int
  /-- `ranges::empty(derived())`; `rangesEmpty_eq` ties it to `empty`. -/
  rangeEmpty : X → Bool
  /-- `*i`. -/
  deref : Iter → Elem
  /-- `to_address(i)`. -/
  toAddress : Iter → Ptr
  /-- `ranges::end(derived()) - ranges::begin(derived())`; meaningful when
  `sizedSentinel`. -/
  diff : X → Int
  /-- `ranges::prev(i)`; meaningful when `bidirectional`. -/
  prev : Iter → Iter
  /-- `i[n]`; meaningful when `randomAccess`. -/
  index : Iter → Int → Elem
  /-- `sentinel_t<X>` converted to `iterator_t<X>`; meaningful when
  `common` (then `same_as<sentinel_t<X>, iterator_t<X>>`). -/
  endAsIter : X → Iter
  /-- Width of `make-unsigned-like-t<range_difference_t<X>>` for
  `to-unsigned-like` ([expr.conv.integral]). -/
  width : UnsignedWidth
  /-- `sized_range<X>`. -/
  sized : Bool
  /-- `forward_range<X>`. -/
  forward : Bool
  /-- `input_range<X>`. -/
  inputRange : Bool
  /-- `contiguous_iterator<iterator_t<X>>`. -/
  contiguous : Bool
  /-- `sized_sentinel_for<sentinel_t<X>, iterator_t<X>>`. -/
  sizedSentinel : Bool
  /-- `bidirectional_range<X>`. -/
  bidirectional : Bool
  /-- `common_range<X>`. -/
  common : Bool
  /-- `random_access_range<X>`. -/
  randomAccess : Bool
  /-- Whether the requires-expression `requires { ranges::empty(derived()); }`
  of `operator bool` is satisfied ([range.access.empty]). -/
  emptyCallable : Bool
  /-- [range.access.empty]: when `D::empty()` (the `view_interface` member,
  whose requires-clause is `sized_range || forward_range`) is well-formed,
  `ranges::empty(E)` is `bool(auto(E).empty())`. -/
  rangesEmpty_eq : ∀ x, (sized = true ∨ forward = true) →
    rangeEmpty x = (if sized then rangeSize x == 0 else eq (rangeBegin x) (rangeEnd x))

/-! ## [view.interface.general] Members declared in the synopsis -/

namespace DerivedOps

/-- `empty()`: `if constexpr (sized_range<D>) return ranges::size(derived()) == 0;
else return ranges::begin(derived()) == ranges::end(derived());`
Its requires-clause is `sized_range<D> || forward_range<D>`. -/
def empty (o : DerivedOps X) (x : X) : Bool :=
  if o.sized then o.rangeSize x == 0 else o.eq (o.rangeBegin x) (o.rangeEnd x)

/-- The requires-clause of `empty()`. -/
def emptyRequires (o : DerivedOps X) : Bool := o.sized || o.forward

/-- `cbegin()`: `return ranges::cbegin(derived());`, requires `input_range`. -/
def cbegin (o : DerivedOps X) (x : X) : o.Iter := o.rangeCbegin x

/-- `cend()`: `return ranges::cend(derived());`, requires `input_range`. -/
def cend (o : DerivedOps X) (x : X) : o.Sent := o.rangeCend x

/-- `operator bool()`: `return !ranges::empty(derived());`, requires
`requires { ranges::empty(derived()); }`. -/
def toBool (o : DerivedOps X) (x : X) : Bool := !o.rangeEmpty x

/-- `data()`: `return to_address(ranges::begin(derived()));`, requires
`contiguous_iterator<iterator_t<D>>`. -/
def data (o : DerivedOps X) (x : X) : o.Ptr := o.toAddress (o.rangeBegin x)

/-- `size()`: `return to-unsigned-like(ranges::end(derived()) - ranges::begin(derived()));`,
requires `forward_range<D> && sized_sentinel_for<sentinel_t<D>, iterator_t<D>>`. -/
def sizeMember (o : DerivedOps X) (x : X) : Nat := toUnsignedLike o.width (o.diff x)

/-- `front()`: `return *ranges::begin(derived());`, requires `forward_range<D>`. -/
def front (o : DerivedOps X) (x : X) : o.Elem := o.deref (o.rangeBegin x)

/-- `back()`: `return *ranges::prev(ranges::end(derived()));`, requires
`bidirectional_range<D> && common_range<D>`. -/
def back (o : DerivedOps X) (x : X) : o.Elem := o.deref (o.prev (o.endAsIter x))

/-- `operator[](n)`: `return ranges::begin(derived())[n];`, requires
`random_access_range<D>`. -/
def opIndex (o : DerivedOps X) (x : X) (n : Int) : o.Elem := o.index (o.rangeBegin x) n

/-- `atMember(n)`: returns `(*this)[n]` and throws `out_of_range` if `n < 0` or
`n >= ranges::distance(derived())`; requires `random_access_range<D> &&
sized_range<D>` ([view.interface.members] `at`). -/
def atMember (o : DerivedOps X) (x : X) (n : Int) : Except ViewInterfaceExn o.Elem :=
  if n < 0 ∨ n ≥ o.rangeDistance x then .error .outOfRange else .ok (o.opIndex x n)

theorem at_ok_iff (o : DerivedOps X) (x : X) (n : Int) :
    o.atMember x n = .ok (o.opIndex x n) ↔ 0 ≤ n ∧ n < o.rangeDistance x := by
  unfold atMember
  by_cases h : n < 0 ∨ n ≥ o.rangeDistance x
  · constructor
    · intro he; rw [ite_eq_left h] at he; cases he
    · intro hc; rcases h with h | h <;> omega
  · constructor
    · intro _; omega
    · intro _; simp [h]

theorem at_throw_iff (o : DerivedOps X) (x : X) (n : Int) :
    o.atMember x n = .error .outOfRange ↔ n < 0 ∨ n ≥ o.rangeDistance x := by
  unfold atMember
  by_cases h : n < 0 ∨ n ≥ o.rangeDistance x
  · simp [h]
  · simp [h]

/-- Under the requires-clause of `operator bool`, and of `empty()`,
`operator bool` is `!empty()`. -/
theorem toBool_eq (o : DerivedOps X) (x : X) (h' : o.sized = true ∨ o.forward = true) :
    o.toBool x = !o.empty x := by
  simp only [toBool, o.rangesEmpty_eq x h', empty]

/-- `size()` is the difference converted to the unsigned type; for a
non-negative difference in range it is the difference itself. -/
theorem sizeMember_eq (o : DerivedOps X) (x : X) (h0 : 0 ≤ o.diff x)
    (hm : o.diff x < o.width.modulus) : o.sizeMember x = (o.diff x).toNat :=
  toUnsignedLike_of_lt o.width h0 hm

/-- The requires-clauses of every member of the synopsis ([view.interface.general]/1):
`member → requires`. -/
def Requires (o : DerivedOps X) : List (String × Bool) :=
  [("empty", o.emptyRequires), ("cbegin", o.inputRange), ("cend", o.inputRange),
   ("operator bool", o.emptyCallable), ("data", o.contiguous),
   ("size", o.forward && o.sizedSentinel), ("front", o.forward),
   ("back", o.bidirectional && o.common), ("operator[]", o.randomAccess),
   ("atMember", o.randomAccess && o.sized)]

theorem requires_empty (o : DerivedOps X) :
    ("empty", true) ∈ o.Requires ↔ o.sized = true ∨ o.forward = true := by
  simp [Requires, emptyRequires]

theorem requires_at (o : DerivedOps X) :
    ("atMember", true) ∈ o.Requires ↔ o.randomAccess = true ∧ o.sized = true := by
  simp [Requires]

-- The requires-clauses of `empty` and `cbegin` as recorded. -/
theorem requires_empty_mem (o : DerivedOps X) : ("empty", o.emptyRequires) ∈ o.Requires := by
  simp [Requires]

theorem requires_cbegin_mem (o : DerivedOps X) : ("cbegin", o.inputRange) ∈ o.Requires := by
  simp [Requires]

end DerivedOps

/-! ## [view.interface.general]/2 -/

/-- The constraint on the template parameter `D` of `view_interface<D>`
([view.interface.general]/1): `is_class_v<D> && same_as<D, remove_cv_t<D>>`. -/
def ViewInterfaceConstraint (isClass : Bool) (sameAsRemoveCV : Bool) : Bool :=
  isClass && sameAsRemoveCV

/-- [view.interface.general]/2: `D` may be an incomplete type, but before any
member of the resulting specialization other than special member functions is
referenced, `D` shall be complete and model
`derived_from<view_interface<D>>` and `view`. `complete` says whether `D` is
complete atMember the point of reference. -/
structure DerivedComplete (D : Type) where
  /-- Whether `D` is complete atMember the point where the member is referenced. -/
  complete : Prop
  /-- `derived_from<view_interface<D>>` ([concept.derived]). -/
  derivedFrom : Prop
  /-- `view<D>` ([range.view]). -/
  view : Prop

/-- The rule as a requirement: its violation makes the program ill-formed. -/
def memberReferenceRequirement (c : DerivedComplete D) : CppStd.Requirement :=
  ⟨c.complete ∧ c.derivedFrom ∧ c.view, .illFormed⟩

/-- Referencing a member when the three conditions hold satisfies the
requirement. -/
theorem memberReferenceRequirement_holds (c : DerivedComplete D)
    (h : c.complete) (h' : c.derivedFrom) (h'' : c.view) :
    (memberReferenceRequirement c).holds := ⟨h, h', h''⟩

/-- An incomplete `D` atMember the point of reference violates the requirement. -/
theorem noRequirementBeforeReference (c : DerivedComplete D)
    (h : ¬ c.complete) : ¬ (memberReferenceRequirement c).holds := by
  rintro ⟨hc, _, _⟩; exact h hc

/-! ## [view.interface.members] -/

/-- [view.interface.members] `front`/1: `!empty()` is `true` (a hard
precondition: undefined behavior otherwise). -/
def frontPre (o : DerivedOps X) (x : X) : BehaviorRequirement := hardExpects (!o.empty x = true)

/-- [view.interface.members] `front`/2: Equivalent to
`return *ranges::begin(derived());`. -/
theorem front_spec (o : DerivedOps X) (x : X) : o.front x = o.deref (o.rangeBegin x) := rfl

/-- [view.interface.members] `back`/1: `!empty()` is `true`. -/
def backPre (o : DerivedOps X) (x : X) : BehaviorRequirement := hardExpects (!o.empty x = true)

/-- [view.interface.members] `back`/2: Equivalent to
`return *ranges::prev(ranges::end(derived()));`. -/
theorem back_spec (o : DerivedOps X) (x : X) : o.back x = o.deref (o.prev (o.endAsIter x)) := rfl

/-- [view.interface.members] `at`/1: Returns `(*this)[n]`. -/
theorem at_returns (o : DerivedOps X) (x : X) (n : Int) {v} (h : o.atMember x n = .ok v) :
    v = o.opIndex x n := by
  by_cases hc : n < 0 ∨ n ≥ o.rangeDistance x
  · unfold DerivedOps.atMember at h; rw [ite_eq_left hc] at h; cases h
  · unfold DerivedOps.atMember at h; rw [ite_eq_right (by simp [hc]), Except.ok.injEq] at h; exact h.symm

/-- [view.interface.members] `at`/2: Throws `out_of_range` if `n < 0` is `true`
or `n >= ranges::distance(derived())` is `true`, and nothing otherwise. -/
theorem at_throws (o : DerivedOps X) (x : X) (n : Int) :
    (∃ e, o.atMember x n = .error e) ↔ n < 0 ∨ n ≥ o.rangeDistance x := by
  constructor
  · intro ⟨e, h⟩; exact (DerivedOps.at_throw_iff o x n).1 h
  · intro h; exact ⟨_, (DerivedOps.at_throw_iff o x n).2 h⟩

end CppStd.Ranges.Part02
