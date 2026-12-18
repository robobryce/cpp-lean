/-
Class template `std::span`, its deduction guides, subviews, observers, element
access, iterator support and the object-representation views
[draft containers.tex, [views.contiguous] through [span.objectrep]].

A span is modelled by its exposition-only members `data_` and `size_`
(together with its `ElementType` and `Extent` template arguments). Member
functions are functions on that abstract state; the draft's "Effects:
Equivalent to" clauses are the defining equations, and the hard preconditions
("hard-expects") become hypotheses of the total functions. Memory is a `Mem`
reading element values at addresses (see `Containers.Part10.Basic`).
-/
import CppStd.Containers.Part10.Basic

namespace CppStd.Containers.Part10

/-! ## Header `<span>` synopsis ([span.syn]) -/

/-- [span.syn]/1: `std::byte` ([cstd.syn]); an `std::span<const byte>` views
object representation. Identified by an entity id owned by the environment. -/
def byteType : QualType := .unqual (.enum ⟨1001⟩)

/-- [span.syn]/1: the alias `element_type` of a span. -/
abbrev Span.ElementType (ET : QualType) : QualType := ET

/-- [span.syn]/1: `value_type` is `remove_cv_t<ElementType>`. -/
abbrev Span.ValueType (ET : QualType) : QualType := ET.removeCV

/-- [span.syn]/1, exposition-only: `integral-constant-like<T>` is defined in
`Lang.integralConstantLike` ([span.syn]/1) and `maybe-static-ext<T>` in
`Lang.maybeStaticExt`.

[span.syn]/1: `ranges::enable_view<span<...>>` and
`ranges::enable_borrowed_range<span<...>>` are both `true` for every span. -/
def Span.enableView : Bool := true
def Span.enableBorrowedRange : Bool := true

/-! ## Class template `span` ([views.span], [span.overview]) -/

/-- [span.overview]/2, [views.span]/1: `span<ElementType, Extent>` is a view
over a contiguous sequence of objects owned by some other object. The abstract
state is the pair (`data_`, `size_`); the invariant records that a span with
static extent `E ≠ dynamic_extent` always has `size() == E`
(established by every constructor's hard precondition and preserved by every
subview, see `Span.make`). -/
structure Span (ET : QualType) (extent : Nat) where
  /-- The exposition-only members. -/
  rep : SpanRep
  /-- `extent == dynamic_extent || size() == extent`. -/
  inv : extent = dynamicExtent ∨ rep.size = extent
  deriving Repr

/-- Constructor for the abstract state; the fixed-extent case must carry the
size precondition. -/
def Span.make (ET : QualType) (extent : Nat) (p : Addr) (n : Nat)
    (h : extent = dynamicExtent ∨ n = extent) : Span ET extent := ⟨SpanRep.make p n, h⟩

/-- Every pair (`p`, `n`) is a valid dynamic-extent span state. -/
def Span.mkDyn (ET : QualType) (p : Addr) (n : Nat) : Span ET dynamicExtent :=
  Span.make ET dynamicExtent p n (Or.inl rfl)

/-- [span.overview]/2: All member functions of `span` have constant time
complexity. The model gives each as a closed-form function of (`data_`,
`size_`); `Span.constTime` records that the result depends on nothing else. -/
def Span.ConstTime (f : Span ET extent → α) : Prop :=
  ∀ s₁ s₂ : Span ET extent, s₁.rep = s₂.rep → f s₁ = f s₂

/-- [span.overview]/3: `span` is a trivially copyable, structural type: two
values are template-argument-equivalent iff their sizes and `data()` are. -/
def Span.TAEq (s₁ s₂ : Span ET extent) : Prop := s₁.rep.TAEq s₂.rep

theorem Span.TAEq.iff (s₁ s₂ : Span ET extent) :
    s₁.TAEq s₂ ↔ s₁.rep.size = s₂.rep.size ∧ s₁.rep.data = s₂.rep.data := Iff.rfl

/-- [span.overview]/3: copying a span preserves template-argument-equivalence
(the copy constructor is defaulted). -/
theorem Span.TAEq.refl (s : Span ET extent) : s.TAEq s := ⟨rfl, rfl⟩
theorem Span.TAEq.symm {s₁ s₂ : Span ET extent} (h : s₁.TAEq s₂) : s₂.TAEq s₁ :=
  ⟨h.1.symm, h.2.symm⟩
theorem Span.TAEq.trans {s₁ s₂ s₃ : Span ET extent} (h₁ : s₁.TAEq s₂) (h₂ : s₂.TAEq s₃) :
    s₁.TAEq s₃ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Template-argument-equivalence of two span states that only differ in the
proof of the invariant. -/
theorem Span.eq_of_rep_eq {s₁ s₂ : Span ET extent} (h : s₁.rep = s₂.rep) : s₁ = s₂ := by
  rcases s₁ with ⟨r₁, i₁⟩; rcases s₂ with ⟨r₂, i₂⟩
  have h' : r₁ = r₂ := h
  subst h'
  exact congrArg (Span.mk (ET := ET) (extent := extent) r₁) (Subsingleton.elim i₁ i₂)

/-- [span.overview]/4: `ElementType` is required to be a complete object type
that is not an abstract class type. -/
def Span.ElementTypeOk (L : Lang Ty) (ET : QualType) : Prop := L.validElementType ET

/-- [span.overview]/5: for a span `s`, any operation that invalidates a pointer
in `[s.data(), s.data() + s.size())` invalidates pointers, iterators and
references to elements of `s`. -/
def Span.InvalidatedBy (m m' : Mem α) (s : Span ET extent) : Prop :=
  s.rep.InvalidatedBy m m'

/-- [span.overview]/5: after such an operation the span is not a valid view
into the new memory. -/
theorem Span.invalidated_not_valid {m m' : Mem α} {s : Span ET extent}
    (h : s.InvalidatedBy m m') : ¬ s.rep.ValidIn m' := SpanRep.invalidated_not_valid h

/-! ### Member types ([views.span]/2 synopsis) -/

/-- `size_type` is `size_t`. -/
def Span.sizeType : IndexType := sizeTIndex
/-- `difference_type` is `ptrdiff_t`. -/
def Span.differenceType : IndexType := sizeTIndex
/-- `pointer` is `element_type*`. -/
def Span.Pointer (ET : QualType) : QualType := .unqual (.pointer ET)
/-- `const_pointer` is `const element_type*`. -/
def Span.ConstPointer (ET : QualType) : QualType := .unqual (.pointer (ET.addCV CV.c))
/-- `reference` is `element_type&`. -/
def Span.Reference (ET : QualType) : QualType := .unqual (.reference .lvalue ET)
/-- `const_reference` is `const element_type&`. -/
def Span.ConstReference (ET : QualType) : QualType := .unqual (.reference .lvalue (ET.addCV CV.c))
/-- `extent` is `Extent`. -/
def Span.Extent (extent : Nat) : Nat := extent

/-- [span.iterators]/1: the implementation-defined `span::iterator` is
characterized by its requirements: it models `contiguous_iterator`, meets the
`Cpp17RandomAccessIterator` requirements, is a constexpr iterator, its value
type is `value_type` and its reference type is `reference`. -/
structure Span.IteratorReq (L : Lang Ty) (It : Ty) (ET : QualType) : Prop where
  contiguous : L.modelsContiguousIterator It = true
  randomAccess : L.modelsRandomAccessIterator It = true
  constexpr : L.isConstexprIterator It = true
  valueType : L.valueType It = Span.ValueType ET
  reference : L.iterReference It = ET

/-- [span.iterators]/2: all requirements on container iterators apply as well;
in this model that is the conjunction of the above requirements, since the
container iterator requirements reference the same three concepts. -/
def Span.MeetsContainerIteratorReqs (L : Lang Ty) (It : Ty) (ET : QualType) : Prop :=
  Span.IteratorReq L It ET

/-! ### Observers ([span.obs]) -/

/-- [span.obs]/1: `size()` returns `size_`. -/
def Span.size (s : Span ET extent) : Nat := s.rep.size

/-- [span.obs]/2: `size_bytes()` returns `size() * sizeof(element_type)`. -/
def Span.sizeBytes (L : Lang Ty) (s : Span ET extent) : Nat := s.size * L.sizeof ET

/-- [span.obs]/3: `empty()` returns `size() == 0`. -/
def Span.empty (s : Span ET extent) : Bool := s.size == 0

/-- [span.elem]/5: `data()` returns `data_`. -/
def Span.data (s : Span ET extent) : Addr := s.rep.data

theorem Span.size_constTime : Span.ConstTime (Span.size (ET := ET) (extent := extent)) :=
  fun _ _ h => by simp only [Span.size, h]
theorem Span.data_constTime : Span.ConstTime (Span.data (ET := ET) (extent := extent)) :=
  fun _ _ h => by simp only [Span.data, h]
theorem Span.empty_constTime : Span.ConstTime (Span.empty (ET := ET) (extent := extent)) :=
  fun _ _ h => by simp only [Span.empty, Span.size, h]
theorem Span.sizeBytes_constTime (L : Lang Ty) :
    Span.ConstTime (Span.sizeBytes L (ET := ET) (extent := extent)) :=
  fun _ _ h => by simp only [Span.sizeBytes, Span.size, h]

/-- The invariant of the abstract state, as an equation on `size()`. -/
theorem Span.size_eq_extent (s : Span ET extent) (h : extent ≠ dynamicExtent) : s.size = extent := by
  rcases s.inv with h' | h'
  · exact absurd h' h
  · exact h'

theorem Span.mk_size (h : extent = dynamicExtent ∨ n = extent) :
    (Span.make ET extent p n h).size = n := rfl
theorem Span.mk_data (h : extent = dynamicExtent ∨ n = extent) :
    (Span.make ET extent p n h).data = p := rfl
theorem Span.mkDyn_size : (Span.mkDyn ET p n).size = n := rfl
theorem Span.mkDyn_data : (Span.mkDyn ET p n).data = p := rfl

/-- A span of fixed extent `0` is empty, whatever its data pointer. -/
theorem zero_ne_dynamicExtent : (0 : Nat) ≠ dynamicExtent :=
  fun h => Nat.lt_irrefl 0 (h ▸ dynamicExtent_pos)

theorem Span.empty_of_extent_zero {s : Span ET 0} : s.empty = true := by
  simp only [Span.empty, Span.size, beq_iff_eq]
  exact Span.size_eq_extent (extent := 0) s zero_ne_dynamicExtent

/-- A valid span over the memory `m`: all its elements are readable. -/
def Span.ValidIn (m : Mem α) (s : Span ET extent) : Prop := s.rep.ValidIn m

/-! ## Constructors, copy, and assignment ([span.cons]) -/

/-- The `explicit` specifier of the `(It, count)`, `(It, End)` and `(R&&)`
constructors: `explicit(extent != dynamic_extent) (this is an exposition-only
spelling: the condition `extent != dynamic_extent`). -/
def Span.explicit (extent : Nat) : Bool := extent != dynamicExtent

/-- [span.cons]/1: `constexpr span() noexcept`.
Constraints: `Extent == dynamic_extent || Extent == 0`.
Ensures: `size() == 0 && data() == nullptr`. Throws nothing. -/
def Span.default (ET : QualType) (extent : Nat) (h : extent = dynamicExtent ∨ extent = 0) :
    Span ET extent :=
  Span.make ET extent nullAddr 0 (by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h]))

theorem Span.default_size (h : extent = dynamicExtent ∨ extent = 0) :
    (Span.default ET extent h).size = 0 := rfl
theorem Span.default_data (h : extent = dynamicExtent ∨ extent = 0) :
    (Span.default ET extent h).data = nullAddr := rfl

/-- [span.cons]/2, Constraints: `It` satisfies `contiguous_iterator` and
`is_convertible_v<U(*)[], element_type(*)[]>` where `U` is
`remove_reference_t<iter_reference_t<It>>` (only qualification conversions are
allowed). -/
def Span.consIteratorConstraints (L : Lang Ty) (It : Ty) (ET : QualType) : Bool :=
  L.satisfiesContiguousIterator It && (decide (QualArrayConvertible (L.iterReference It) ET))

/-- [span.cons]/2: `constexpr explicit(extent != dynamic_extent) span(It first, size_type count)`.
Expects: `[first, first + count)` is a valid range and `It` models
`contiguous_iterator`. Hard-expects: `count == extent` if `extent` is not
`dynamic_extent`. Effects: `data_ = to_address(first)`, `size_ = count`.
Throws nothing. -/
def Span.consItCount (L : Lang Ty) (ET : QualType) (extent : Nat) (m : Mem α) (It : Ty)
    (first : Addr) (count : Nat)
    (_hc : L.satisfiesContiguousIterator It = true)
    (_hv : m.ValidRange first count) (_hm : L.modelsContiguousIterator It = true)
    (he : extent ≠ dynamicExtent → count = extent) : Span ET extent :=
  Span.make ET extent first count (by
    by_cases h : extent = dynamicExtent
    · exact Or.inl h
    · exact Or.inr (he h))

theorem Span.consItCount_data {α : Type} (m : Mem α) (hc : L.satisfiesContiguousIterator It = true)
    (hv : m.ValidRange first count) (hm : L.modelsContiguousIterator It = true)
    (he : extent ≠ dynamicExtent → count = extent) :
    (Span.consItCount L ET extent m It first count hc hv hm he).data = first := rfl
theorem Span.consItCount_size {α : Type} (m : Mem α) (hc : L.satisfiesContiguousIterator It = true)
    (hv : m.ValidRange first count) (hm : L.modelsContiguousIterator It = true)
    (he : extent ≠ dynamicExtent → count = extent) :
    (Span.consItCount L ET extent m It first count hc hv hm he).size = count := rfl
/-- The constructed span is a valid view into `m`. -/
theorem Span.consItCount_valid {α : Type} (m : Mem α) (hc : L.satisfiesContiguousIterator It = true)
    (hv : m.ValidRange first count) (hm : L.modelsContiguousIterator It = true)
    (he : extent ≠ dynamicExtent → count = extent) :
    (Span.consItCount L ET extent m It first count hc hv hm he).ValidIn m := hv

/-- [span.cons]/3, Constraints for `span(It first, End last)`: qualification
conversion from the iterator reference, `It` satisfies `contiguous_iterator`,
`End` satisfies `sized_sentinel_for<It>`, and `is_convertible_v<End, size_t>`
is false. -/
def Span.consIteratorSentinelConstraints (L : Lang Ty) (It End : Ty) (ET : QualType) : Bool :=
  (decide (QualArrayConvertible (L.iterReference It) ET)) &&
    L.satisfiesContiguousIterator It && L.satisfiesSizedSentinelFor End It &&
    !L.convertibleToSizeT End

/-- [span.cons]/3: `constexpr explicit(extent != dynamic_extent) span(It first, End last)`.
Expects: `[first, last)` is a valid range, `It` models `contiguous_iterator`,
`End` models `sized_sentinel_for<It>`. Hard-expects: `last - first == extent`
for a fixed extent. Effects: `data_ = to_address(first)`, `size_ = last - first`.
Throws: when and what `last - first` throws. -/
def Span.consItEnd (L : Lang Ty) (ET : QualType) (extent : Nat) (m : Mem α) (It End : Ty)
    (first last : Addr)
    (_hc : L.satisfiesContiguousIterator It = true)
    (_hs : L.satisfiesSizedSentinelFor End It = true)
    (_hv : m.ValidRange first (last.sub first))
    (_hm : L.modelsContiguousIterator It = true) (_hms : L.modelsSizedSentinelFor End It = true)
    (he : extent ≠ dynamicExtent → last.sub first = extent) : Span ET extent :=
  Span.make ET extent first (last.sub first) (by
    by_cases h : extent = dynamicExtent
    · exact Or.inl h
    · exact Or.inr (he h))

/-- [span.cons]/3: Throws specification: the operation propagates whatever
`last - first` throws. -/
def Span.consItEndThrows : Throws := .propagates .lastMinusFirst

theorem Span.consItEnd_data {α : Type} (m : Mem α) (hc : L.satisfiesContiguousIterator It = true)
    (hs : L.satisfiesSizedSentinelFor End It = true) (hv : m.ValidRange first (last.sub first))
    (hm : L.modelsContiguousIterator It = true) (hms : L.modelsSizedSentinelFor End It = true)
    (he : extent ≠ dynamicExtent → last.sub first = extent) :
    (Span.consItEnd L ET extent m It End first last hc hs hv hm hms he).data = first := rfl
theorem Span.consItEnd_size {α : Type} (m : Mem α) (hc : L.satisfiesContiguousIterator It = true)
    (hs : L.satisfiesSizedSentinelFor End It = true) (hv : m.ValidRange first (last.sub first))
    (hm : L.modelsContiguousIterator It = true) (hms : L.modelsSizedSentinelFor End It = true)
    (he : extent ≠ dynamicExtent → last.sub first = extent) :
    (Span.consItEnd L ET extent m It End first last hc hs hv hm hms he).size = last.sub first := rfl
theorem Span.consItEnd_valid {α : Type} (m : Mem α) (hc : L.satisfiesContiguousIterator It = true)
    (hs : L.satisfiesSizedSentinelFor End It = true) (hv : m.ValidRange first (last.sub first))
    (hm : L.modelsContiguousIterator It = true) (hms : L.modelsSizedSentinelFor End It = true)
    (he : extent ≠ dynamicExtent → last.sub first = extent) :
    (Span.consItEnd L ET extent m It End first last hc hs hv hm hms he).ValidIn m := hv

/-- [span.cons]/4, Constraints for the array constructors: `U` is
`remove_pointer_t<decltype(std::data(arr))>`; `extent == dynamic_extent || N
== extent` and `is_convertible_v<U(*)[], element_type(*)[]>` is true. -/
def Span.consArrayConstraints (_L : Lang Ty) (ET : QualType) (extent N : Nat) (U : QualType) : Bool :=
  (decide (extent = dynamicExtent ∨ N = extent)) && (decide (QualArrayConvertible U ET))

/-- [span.cons]/4: `constexpr span(type_identity_t<element_type> (&arr)[N]) noexcept`,
`span(array<T, N>&)` and `span(const array<T, N>&)`. Effects: constructs a span
that is a view over the supplied array. Ensures: `size() == N && data() ==
std::data(arr)`. -/
def Span.consArray (ET : QualType) (extent : Nat) (arr : Addr) (N : Nat)
    (_hc : extent = dynamicExtent ∨ N = extent) : Span ET extent :=
  Span.make ET extent arr N (by
    rcases _hc with h | h
    · exact Or.inl h
    · exact Or.inr h)

theorem Span.consArray_size (hc : extent = dynamicExtent ∨ N = extent) :
    (Span.consArray ET extent arr N hc).size = N := rfl
theorem Span.consArray_data (hc : extent = dynamicExtent ∨ N = extent) :
    (Span.consArray ET extent arr N hc).data = arr := rfl

/-- [span.cons]/5, Constraints for `span(R&& r)`: `U` is
`remove_reference_t<ranges::range_reference_t<R>>`; `R` satisfies
`contiguous_range` and `sized_range`; `R` satisfies `borrowed_range` or
`element_type` is const; `remove_cvref_t<R>` is neither a `span` nor an
`array` specialization nor an array type; and qualification conversion from
`U`. -/
def Span.consRangeConstraints (L : Lang Ty) (R : Ty) (ET : QualType) : Bool :=
  L.satisfiesContiguousRange R && L.satisfiesSizedRange R &&
    (L.satisfiesBorrowedRange R || ET.cv.const) &&
    !L.removeCvrefIsSpan R && !L.removeCvrefIsArray R && !L.isArray R &&
    (decide (QualArrayConvertible (L.rangeReference R) ET))

/-- [span.cons]/5: `constexpr explicit(extent != dynamic_extent) span(R&& r)`.
Expects: `R` models `contiguous_range` and `sized_range`; if `element_type`
is non-const, `R` models `borrowed_range`. Hard-expects: `ranges::size(r) ==
extent` for a fixed extent. Effects: `data_ = ranges::data(r)`, `size_ =
ranges::size(r)`. Throws: what and when `ranges::data(r)` and `ranges::size(r)`
throw. -/
def Span.consRange (L : Lang Ty) (ET : QualType) (extent : Nat) (r : Ty)
    (data : Addr) (size : Nat)
    (_hm : L.modelsContiguousRange r = true) (_hms : L.modelsSizedRange r = true)
    (_hb : ET.cv.const = true ∨ L.modelsBorrowedRange r = true)
    (he : extent ≠ dynamicExtent → size = extent) : Span ET extent :=
  Span.make ET extent data size (by
    by_cases h : extent = dynamicExtent
    · exact Or.inl h
    · exact Or.inr (he h))

/-- [span.cons]/5: Throws specification: the operation propagates whatever
`ranges::data(r)` and `ranges::size(r)` throw. -/
def Span.consRangeThrows : Throws → Throws
  | .propagates .rangesData => .propagates .rangesData
  | .propagates .rangesSize => .propagates .rangesSize
  | t => t

theorem Span.consRange_data (hm : L.modelsContiguousRange r = true) (hms : L.modelsSizedRange r = true)
    (hb : ET.cv.const = true ∨ L.modelsBorrowedRange r = true) (he : extent ≠ dynamicExtent → n = extent) :
    (Span.consRange L ET extent r p n hm hms hb he).data = p := rfl
theorem Span.consRange_size (hm : L.modelsContiguousRange r = true) (hms : L.modelsSizedRange r = true)
    (hb : ET.cv.const = true ∨ L.modelsBorrowedRange r = true) (he : extent ≠ dynamicExtent → n = extent) :
    (Span.consRange L ET extent r p n hm hms hb he).size = n := rfl

/-- [span.cons]/6: `constexpr span(const span& other) noexcept = default`.
Ensures: `other.size() == size() && other.data() == data()`. -/
def Span.copy (s : Span ET extent) : Span ET extent := s

theorem Span.copy_TAEq (s : Span ET extent) : (Span.copy s).TAEq s := ⟨rfl, rfl⟩

/-- [span.cons]/7, Constraints for the converting constructor: `extent ==
dynamic_extent || OtherExtent == dynamic_extent || extent == OtherExtent`, and
qualification conversion from `OtherElementType`. -/
def Span.consOtherConstraints (ET : QualType) (extent : Nat) (otherET : QualType) (otherExtent : Nat) : Bool :=
  (decide (extent = dynamicExtent ∨ otherExtent = dynamicExtent ∨ extent = otherExtent)) &&
    (decide (QualArrayConvertible otherET ET))

/-- [span.cons]/7: `constexpr explicit(seebelow) span(const span<OtherElementType, OtherExtent>& s) noexcept`.
Hard-expects: `s.size() == extent` if `extent` is not `dynamic_extent`.
Effects: constructs a span that is a view over `[s.data(), s.data() + s.size())`.
Ensures: `size() == s.size() && data() == s.data()`.
Remarks: `explicit` iff `extent != dynamic_extent && OtherExtent == dynamic_extent`. -/
def Span.consOtherExplicit (extent otherExtent : Nat) : Bool :=
  extent != dynamicExtent && otherExtent = dynamicExtent

def Span.consOther (ET : QualType) (extent : Nat) (s : Span otherET otherExtent)
    (he : extent ≠ dynamicExtent → s.size = extent) : Span ET extent :=
  Span.make ET extent s.data s.size (by
    by_cases h : extent = dynamicExtent
    · exact Or.inl h
    · exact Or.inr (he h))

theorem Span.consOther_size (he : extent ≠ dynamicExtent → s.size = extent) :
    (Span.consOther ET extent s he).size = s.size := rfl
theorem Span.consOther_data (he : extent ≠ dynamicExtent → s.size = extent) :
    (Span.consOther ET extent s he).data = s.data := rfl

/-- [span.cons]/8: `constexpr span& operator=(const span& other) noexcept = default`.
Ensures: `size() == other.size() && data() == other.data()`. -/
def Span.assign (_s other : Span ET extent) : Span ET extent := other

theorem Span.assign_TAEq (s other : Span ET extent) : (Span.assign s other).TAEq other := ⟨rfl, rfl⟩

/-! ## Deduction guides ([span.deduct]) -/

/-- [span.deduct]/1: `span(It, EndOrSize) -> span<remove_reference_t<iter_reference_t<It>>, maybe-static-ext<EndOrSize>>`,
with the constraint that `It` satisfies `contiguous_iterator`. -/
def Span.deductIteratorSentinel (L : Lang Ty) (It EndOrSize : Ty) : QualType × Nat :=
  (L.iterReference It, L.maybeStaticExt EndOrSize)

/-- [views.span]/2, the array deduction guides: `span(T (&)[N]) -> span<T, N>`,
`span(array<T, N>&) -> span<T, N>`, `span(const array<T, N>&) -> span<const T, N>`. -/
def Span.deductArray (T : QualType) (N : Nat) : QualType × Nat := (T, N)
def Span.deductConstArray (T : QualType) (N : Nat) : QualType × Nat := (T.addCV CV.c, N)

/-- [span.deduct]/2: `span(R&&) -> span<remove_reference_t<ranges::range_reference_t<R>>>`
(extent `dynamic_extent`), with the constraint that `R` satisfies
`contiguous_range`. -/
def Span.deductRange (L : Lang Ty) (R : Ty) : QualType × Nat :=
  (L.rangeReference R, dynamicExtent)

/-! ## Subviews ([span.sub]) -/

/-- [span.sub]/1: `constexpr span<element_type, Count> first() const`.
Mandates: `Count <= Extent`. Hard-expects: `Count <= size()`.
Effects: equivalent to `return R(data(), Count);`. -/
def Span.firstStatic (s : Span ET extent) (Count : Nat) (_h : Count ≤ s.size) : Span ET Count :=
  Span.make ET Count s.data Count (Or.inr rfl)

/-- [span.sub]/2: `constexpr span<element_type, Count> last() const`.
Mandates: `Count <= Extent`. Hard-expects: `Count <= size()`.
Effects: equivalent to `return R(data() + (size() - Count), Count);`. -/
def Span.lastStatic (s : Span ET extent) (Count : Nat) (_h : Count ≤ s.size) : Span ET Count :=
  Span.make ET Count (s.data.add (s.size - Count)) Count (Or.inr rfl)

/-- The Mandates `Count <= Extent` imply the hard precondition `Count <= size()`
for a fixed extent. -/
theorem Span.size_ge_Count_of_mandate {s : Span ET extent} {Count : Nat} (h : Count ≤ extent)
    (hd : extent ≠ dynamicExtent) : Count ≤ s.size := by
  show Count ≤ s.size
  rw [Span.size_eq_extent s hd]; exact h

/-- [span.sub]/3: the second template argument of the `span` returned by the
static `subspan`: `Count != dynamic_extent ? Count : (Extent != dynamic_extent ? Extent - Offset : dynamic_extent)`. -/
def Span.subspanExtent (extent Offset Count : Nat) : Nat :=
  if Count = dynamicExtent then (if extent = dynamicExtent then dynamicExtent else extent - Offset)
  else Count

/-- [span.sub]/3, Mandates: `Offset <= Extent && (Count == dynamic_extent || Count <= Extent - Offset)`. -/
def Span.subspanMandates (extent Offset Count : Nat) : Prop :=
  Offset ≤ extent ∧ (Count = dynamicExtent ∨ Count ≤ extent - Offset)

theorem Span.subspanExtent_fixed {extent Offset Count n : Nat} (hd : extent ≠ dynamicExtent) (hext : n = extent) :
    Span.subspanExtent extent Offset Count =
      (if Count = dynamicExtent then n - Offset else Count) := by
  unfold Span.subspanExtent
  by_cases h1 : Count = dynamicExtent
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right hd, hext]
  · rw [ite_eq_right h1, ite_eq_right h1]

theorem Span.subspanExtent_dyn {extent Offset Count : Nat} (hd : extent = dynamicExtent) :
    Span.subspanExtent extent Offset Count =
      (if Count = dynamicExtent then dynamicExtent else Count) := by
  unfold Span.subspanExtent
  by_cases h1 : Count = dynamicExtent
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left hd]
  · rw [ite_eq_right h1, ite_eq_right h1]

/-- [span.sub]/3: `constexpr span<element_type, seebelow> subspan() const`.
Hard-expects: `Offset <= size() && (Count == dynamic_extent || Count <= size() - Offset)`.
Effects: equivalent to `return span<ElementType, seebelow>(data() + Offset, Count != dynamic_extent ? Count : size() - Offset);`. -/
def Span.subspanStatic (s : Span ET extent) (Offset Count : Nat)
    (_h : Offset ≤ s.size ∧ (Count = dynamicExtent ∨ Count ≤ s.size - Offset)) :
    Span ET (Span.subspanExtent extent Offset Count) :=
  Span.make ET _ (s.data.add Offset) (if Count = dynamicExtent then s.size - Offset else Count) (by
    by_cases hd : extent = dynamicExtent
    · rw [Span.subspanExtent_dyn hd]
      by_cases h1 : Count = dynamicExtent
      · rw [ite_eq_left h1, ite_eq_left h1]; exact Or.inl rfl
      · rw [ite_eq_right h1, ite_eq_right h1]; exact Or.inr rfl
    · rw [Span.subspanExtent_fixed hd (Span.size_eq_extent s hd)]
      exact Or.inr rfl)

theorem Span.subspanStatic_data (s : Span ET extent) (Offset Count : Nat)
    (h : Offset ≤ s.size ∧ (Count = dynamicExtent ∨ Count ≤ s.size - Offset)) :
    (Span.subspanStatic s Offset Count h).data = s.data.add Offset := rfl

/-- [span.sub]/4: `constexpr span<element_type, dynamic_extent> first(size_type count) const`.
Hard-expects: `count <= size()`. Effects: `return R(data(), count);`. -/
def Span.first (s : Span ET extent) (count : Nat) (_h : count ≤ s.size) : Span ET dynamicExtent :=
  Span.mkDyn ET s.data count

/-- [span.sub]/5: `constexpr span<element_type, dynamic_extent> last(size_type count) const`.
Hard-expects: `count <= size()`. Effects: `return R(data() + (size() - count), count);`. -/
def Span.last (s : Span ET extent) (count : Nat) (_h : count ≤ s.size) : Span ET dynamicExtent :=
  Span.mkDyn ET (s.data.add (s.size - count)) count

/-- [span.sub]/6: `constexpr span<element_type, dynamic_extent> subspan(size_type offset, size_type count = dynamic_extent) const`.
Hard-expects: `offset <= size() && (count == dynamic_extent || count <= size() - offset)`.
Effects: `return R(data() + offset, count == dynamic_extent ? size() - offset : count);`. -/
def Span.subspan (s : Span ET extent) (offset count : Nat)
    (_h : offset ≤ s.size ∧ (count = dynamicExtent ∨ count ≤ s.size - offset)) :
    Span ET dynamicExtent :=
  Span.mkDyn ET (s.data.add offset) (if count = dynamicExtent then s.size - offset else count)

theorem Span.first_size (h : count ≤ s.size) : (Span.first s count h).size = count := rfl
theorem Span.first_data (h : count ≤ s.size) : (Span.first s count h).data = s.data := rfl
theorem Span.last_size (h : count ≤ s.size) : (Span.last s count h).size = count := rfl
theorem Span.last_data (h : count ≤ s.size) : (Span.last s count h).data = s.data.add (s.size - count) := rfl
theorem Span.subspan_data (h : offset ≤ s.size ∧ (count = dynamicExtent ∨ count ≤ s.size - offset)) :
    (Span.subspan s offset count h).data = s.data.add offset := rfl
theorem Span.subspan_size_count {s : Span ET extent} {offset count : Nat}
    (h : offset ≤ s.size) (hc : count ≠ dynamicExtent) (hc2 : count ≤ s.size - offset) :
    (Span.subspan s offset count ⟨h, Or.inr hc2⟩).size = count := by
  simp only [Span.subspan]; rw [ite_eq_right hc]; rfl
theorem Span.subspan_size_rest {s : Span ET extent} {offset : Nat}
    (h : offset ≤ s.size) :
    (Span.subspan s offset dynamicExtent ⟨h, Or.inl rfl⟩).size = s.size - offset := rfl

/-- Subviews of a valid span are valid. -/
theorem Span.first_valid {m : Mem α} {s : Span ET extent} (h : s.ValidIn m) (hc : count ≤ s.size) :
    (Span.first s count hc).ValidIn m := by
  unfold Span.ValidIn SpanRep.ValidIn Mem.ValidRange at h ⊢
  exact ⟨h.1, fun k hk => h.2 k (Nat.lt_of_lt_of_le hk hc)⟩
theorem Span.subspan_valid {m : Mem α} {s : Span ET extent} (h : s.ValidIn m) (ho : offset ≤ s.size)
    (hc : count = dynamicExtent ∨ count ≤ s.size - offset) :
    (Span.subspan s offset count ⟨ho, hc⟩).ValidIn m := by
  have hsize : (Span.subspan s offset count ⟨ho, hc⟩).rep.size =
      (if count = dynamicExtent then s.size - offset else count) := rfl
  have hdata : (Span.subspan s offset count ⟨ho, hc⟩).rep.data = s.data.add offset := rfl
  unfold Span.ValidIn SpanRep.ValidIn Mem.ValidRange at h ⊢
  rw [hsize, hdata]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h.1
  rw [ha] at h
  have hd : s.data = some a := ha
  rw [hd]
  refine ⟨rfl, fun k hk => ?_⟩
  have hk' : k + offset < s.size := by
    by_cases h1 : count = dynamicExtent
    · rw [ite_eq_left h1] at hk; omega
    · rw [ite_eq_right h1] at hk
      rcases hc with hc | hc
      · exact absurd hc h1
      · omega
  have hthis := h.2 (k + offset) hk'
  simp only [Mem.derefAdd, Addr.add, Option.map_some, Nat.add_assoc] at hthis ⊢
  rw [Nat.add_comm offset k]
  exact hthis

/-! ## Element access ([span.elem]) -/

/-- [span.elem]/1: `constexpr reference operator[](size_type idx) const`.
Hard-expects: `idx < size()`. Returns: `*(data() + idx)`. Throws nothing. -/
def Span.get (m : Mem α) (s : Span ET extent) (idx : Nat) : Option α := m.derefAdd s.data idx

theorem Span.get_eq_derefAdd (m : Mem α) (s : Span ET extent) (idx : Nat) :
    s.get m idx = m.derefAdd s.data idx := rfl

/-- A hard-precondition-satisfying `operator[]` on a valid span yields a
readable element. -/
theorem Span.get_isSome {m : Mem α} {s : Span ET extent} (h : s.ValidIn m) (hidx : idx < s.size) :
    (s.get m idx).isSome := by
  unfold Span.ValidIn SpanRep.ValidIn Mem.ValidRange at h
  exact h.2 idx hidx

/-- [span.elem]/2: `constexpr reference at(size_type idx) const`.
Returns: `*(data() + idx)`. Throws: `out_of_range` if `idx >= size()`. -/
def Span.at (m : Mem α) (s : Span ET extent) (idx : Nat) : Except Exception α :=
  if idx < s.size then
    match s.get m idx with
    | some v => Except.ok v
    | none => Except.error Exception.outOfRange
  else Except.error Exception.outOfRange

/-- `at` returns the element when the index is in range and the span is valid. -/
theorem Span.at_ok {m : Mem α} {s : Span ET extent} (hidx : idx < s.size) (v : α)
    (h : s.get m idx = some v) : s.at m idx = Except.ok v := by
  unfold Span.at
  rw [ite_eq_left hidx, h]

/-- `at` throws `out_of_range` exactly when `idx >= size()`. -/
theorem Span.at_throw_of_ge {m : Mem α} {s : Span ET extent} (hidx : ¬ idx < s.size) :
    s.at m idx = Except.error Exception.outOfRange := by
  unfold Span.at
  rw [ite_eq_right hidx]

/-- For a valid span, `at` never throws when the index is in range. -/
theorem Span.at_ok_of_lt {m : Mem α} {s : Span ET extent} (h : s.ValidIn m) (hidx : idx < s.size) :
    ∃ v, s.at m idx = Except.ok v := by
  have hs := Span.get_isSome h hidx
  unfold Span.at
  rw [ite_eq_left hidx]
  cases hv : s.get m idx with
  | some v => exact ⟨v, rfl⟩
  | none => rw [hv] at hs; simp at hs

/-- [span.elem]/3: `constexpr reference front() const`. Hard-expects: `empty()`
is false. Returns: `*data()`. Throws nothing. -/
def Span.front (m : Mem α) (s : Span ET extent) : Option α := m.deref s.data

/-- [span.elem]/4: `constexpr reference back() const`. Hard-expects: `empty()`
is false. Returns: `*(data() + (size() - 1))`. Throws nothing. -/
def Span.back (m : Mem α) (s : Span ET extent) : Option α := m.derefAdd s.data (s.size - 1)

theorem Span.front_eq (m : Mem α) (s : Span ET extent) : s.front m = m.deref s.data := rfl
theorem Span.back_eq (m : Mem α) (s : Span ET extent) : s.back m = m.derefAdd s.data (s.size - 1) := rfl

theorem Span.pos_of_not_empty {s : Span ET extent} (hne : s.empty = false) : 0 < s.size := by
  have h0 : s.size ≠ 0 := by
    intro h0
    simp only [Span.empty, h0] at hne
    exact absurd hne (by decide)
  omega

theorem Addr.add_zero (p : Addr) : p.add 0 = p := by
  cases p with
  | none => rfl
  | some a => rfl

theorem Span.front_isSome {m : Mem α} {s : Span ET extent} (h : s.ValidIn m) (hne : s.empty = false) :
    (s.front m).isSome := by
  unfold Span.ValidIn SpanRep.ValidIn Mem.ValidRange at h
  rw [Span.front_eq, ← Addr.add_zero s.data]
  exact h.2 0 (Span.pos_of_not_empty hne)

theorem Span.back_isSome {m : Mem α} {s : Span ET extent} (h : s.ValidIn m) (hne : s.empty = false) :
    (s.back m).isSome := by
  unfold Span.ValidIn SpanRep.ValidIn Mem.ValidRange at h
  exact h.2 _ (Nat.sub_lt (Span.pos_of_not_empty hne) (by decide))

/-! ## Iterator support ([span.iterators]) -/

/-- [span.iterators]/4: `constexpr iterator begin() const noexcept` returns an
iterator referring to the first element; for an empty span it equals `end()`.
Iterators are modelled by the address they refer to. -/
def Span.begin (s : Span ET extent) : Addr := s.data

/-- [span.iterators]/5: `constexpr iterator end() const noexcept` returns the
past-the-end iterator. -/
def Span.end (s : Span ET extent) : Addr := s.data.add s.size

/-- [span.iterators]/6, [span.iterators]/7: the reverse iterators, as the
`reverse_iterator` of `end()` and of `begin()`. -/
structure Span.ReverseIterator where
  /-- The underlying iterator. -/
  base : Addr

def Span.rbegin (s : Span ET extent) : Span.ReverseIterator := ⟨s.end⟩
def Span.rend (s : Span ET extent) : Span.ReverseIterator := ⟨s.begin⟩

theorem Span.begin_eq_end_of_empty {s : Span ET extent} (h : s.empty = true) : s.begin = s.end := by
  have h0 : s.size = 0 := by
    simp only [Span.empty, beq_iff_eq] at h
    simpa using h
  simp only [Span.end, Span.begin]
  unfold Addr.add
  cases hd : s.data with
  | none => rfl
  | some a => simp only [Option.map_some, h0, Nat.add_zero]

theorem Span.rbegin_base (s : Span ET extent) : (Span.rbegin s).base = s.end := rfl
theorem Span.rend_base (s : Span ET extent) : (Span.rend s).base = s.begin := rfl

/-- The `const_iterator` versions `cbegin`, `cend`, `crbegin`, `crend` return
the same values ([views.span]/2). -/
def Span.cbegin (s : Span ET extent) : Addr := s.begin
def Span.cend (s : Span ET extent) : Addr := s.end
def Span.crbegin (s : Span ET extent) : Span.ReverseIterator := s.rbegin
def Span.crend (s : Span ET extent) : Span.ReverseIterator := s.rend

/-! ## Views of object representation ([span.objectrep]) -/

/-- The extent of the span of bytes returned by `as_bytes` / `as_writable_bytes`:
`Extent == dynamic_extent ? dynamic_extent : sizeof(ElementType) * Extent`. -/
def Span.bytesExtent (L : Lang Ty) (ET : QualType) (extent : Nat) : Nat :=
  if extent = dynamicExtent then dynamicExtent else L.sizeof ET * extent

/-- [span.objectrep]/1: `as_bytes(span<ElementType, Extent>)` with the
constraint `is_volatile_v<ElementType> == false`. Effects: equivalent to
`return R{reinterpret_cast<const byte*>(s.data()), s.size_bytes()};`. -/
def Span.asBytes (L : Lang Ty) (s : Span ET extent) (_h : ET.cv.volatile = false) :
    Span (byteType.addCV CV.c) (Span.bytesExtent L ET extent) :=
  have hs : s.size * L.sizeof ET = s.size * L.sizeof ET := rfl
  Span.make _ _ s.data (s.size * L.sizeof ET) (by
    unfold Span.bytesExtent
    by_cases h1 : extent = dynamicExtent
    · rw [ite_eq_left h1]; exact Or.inl rfl
    · rw [ite_eq_right h1]
      rw [Span.size_eq_extent s h1]
      exact Or.inr (Nat.mul_comm _ _))

/-- [span.objectrep]/2: `as_writable_bytes(span<ElementType, Extent>)` with
the constraints `is_const_v<ElementType> == false` and
`is_volatile_v<ElementType> == false`. Effects: equivalent to
`return R{reinterpret_cast<byte*>(s.data()), s.size_bytes()};`. -/
def Span.asWritableBytes (L : Lang Ty) (s : Span ET extent) (_hc : ET.cv.const = false)
    (_h : ET.cv.volatile = false) :
    Span byteType (Span.bytesExtent L ET extent) :=
  Span.make _ _ s.data (s.size * L.sizeof ET) (by
    unfold Span.bytesExtent
    by_cases h1 : extent = dynamicExtent
    · rw [ite_eq_left h1]; exact Or.inl rfl
    · rw [ite_eq_right h1]
      rw [Span.size_eq_extent s h1]
      exact Or.inr (Nat.mul_comm _ _))

theorem Span.asBytes_data (L : Lang Ty) (s : Span ET extent) (h : ET.cv.volatile = false) :
    (Span.asBytes L s h).data = s.data := rfl
theorem Span.asBytes_size (L : Lang Ty) (s : Span ET extent) (h : ET.cv.volatile = false) :
    (Span.asBytes L s h).size = s.sizeBytes L := rfl
theorem Span.asWritableBytes_data (L : Lang Ty) (s : Span ET extent) (hc : ET.cv.const = false)
    (h : ET.cv.volatile = false) : (Span.asWritableBytes L s hc h).data = s.data := rfl
theorem Span.asWritableBytes_size (L : Lang Ty) (s : Span ET extent) (hc : ET.cv.const = false)
    (h : ET.cv.volatile = false) : (Span.asWritableBytes L s hc h).size = s.sizeBytes L := rfl

/-- `as_bytes` over a fixed-extent span has the fixed byte extent. -/
theorem Span.asBytes_fixed_extent (L : Lang Ty) (s : Span ET extent) (h : ET.cv.volatile = false)
    (hd : extent ≠ dynamicExtent) : (Span.asBytes L s h).size = L.sizeof ET * extent := by
  rw [Span.asBytes_size, Span.sizeBytes, Span.size_eq_extent s hd]
  exact Nat.mul_comm _ _

end CppStd.Containers.Part10
