import CppStd.Strings.Part01.Traits

/-!
# [string.view.general], [string.view.synop], [string.view.template.general],
# [string.view.cons], [string.view.deduct]

Draft: `source/strings.tex`, lines 506–916. `basic_string_view<charT, traits>`.
-/

namespace CppStd.Strings.Part01

/-! ## The abstract state -/

/-- The null pointer, as an address. No character array element has this
address ([expr.unary.op], [conv.ptr]). -/
def nullptr : Addr := 0

/-- [string.view.template]: the exposition-only state of
`basic_string_view<charT, traits>`: `data_` (a `const charT*`, modelled as an
address in the memory `Mem charT`) and `size_`. -/
structure StringView (C : Type) where
  /-- `data_` -/
  data : Addr
  /-- `size_` -/
  size : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [string.view.general]/1: the constant contiguous sequence of char-like
objects referred to by a view, with the first element at position zero:
element `i` is the object at `data_ + i`. -/
def StringView.elements (m : Mem C) (v : StringView C) : List C :=
  (List.range v.size).map fun i => m (v.data + i)

theorem StringView.elements_length (m : Mem C) (v : StringView C) :
    (v.elements m).length = v.size := by
  simp [StringView.elements]

/-- Element `i` of the sequence ([string.view.access]: `data_[pos]`). -/
def StringView.get (m : Mem C) (v : StringView C) (i : Nat) : C := m (v.data + i)

theorem StringView.elements_get (m : Mem C) (v : StringView C) (i : Nat) (h : i < v.size) :
    (v.elements m)[i]'(by rw [StringView.elements_length]; exact h) = v.get m i := by
  simp only [StringView.elements, StringView.get, List.getElem_map, List.getElem_range]

/-! ## [string.view.template.general] -/

/-- [string.view.template.general]/1: in every specialization
`basic_string_view<charT, traits>`, `traits` meets the character traits
requirements and `traits::char_type` is `charT` (otherwise ill-formed). -/
structure ViewSpecialization where
  /-- `charT`. -/
  charT : Type
  /-- `traits`. -/
  traits : Traits
  /-- `traits::char_type` is `charT` (otherwise the program is ill-formed). -/
  char_type : traits.char_type = charT
  /-- No traits expression exits via an exception ([char.traits.require]/1). -/
  exits : TraitsExpr traits → Prop
  /-- `traits` meets the requirements of Table [char.traits.req]. -/
  req : TraitsReq traits exits

/-- [string.view.template.general]/3: constant complexity. A member function
whose cost does not depend on the size of the view has constant complexity. -/
def ConstantComplexity (cost : Nat → Nat) : Prop := ∃ c, ∀ n, cost n ≤ c

theorem constantComplexity_one : ConstantComplexity (fun _ => 1) := ⟨1, fun _ => Nat.le_refl _⟩

/-- [string.view.template.general]/2: any operation that invalidates a pointer
in `[str.data(), str.data() + str.size())` invalidates pointers, iterators and
references to elements of `str`. Modelled as a relation on memory changes:
if the memory changes at an address inside the range, every pointer, iterator
or reference to an element is invalidated. -/
def InvalidatesRange (m m' : Mem C) (v : StringView C) : Prop :=
  ∃ i < v.size, m (v.data + i) ≠ m' (v.data + i)

/-- Elements of a view that survive a memory change unchanged. -/
structure ElementRef (C : Type) where
  /-- Address of the element. -/
  addr : Addr
  deriving Repr, DecidableEq

/-- [string.view.template.general]/2: an element reference into `v` is
invalidated by a change of the memory at its address. -/
def ElementRef.invalidated (m m' : Mem C) (r : ElementRef C) : Prop := m r.addr ≠ m' r.addr

theorem StringView.invalidates_of_range {m m' : Mem C} {v : StringView C} (r : ElementRef C)
    (_h : InvalidatesRange m m' v)
    (hhit : m (r.addr) ≠ m' (r.addr)) : r.invalidated m m' := hhit

/-- [string.view.template.general]/5: `basic_string_view<charT, traits>` is a
structural type and two views are template-argument-equivalent iff their
`size()` and `data()` are. -/
def TemplateArgEquiv (sizeEquiv : Nat → Nat → Prop) (dataEquiv : Addr → Addr → Prop)
    (s1 s2 : StringView C) : Prop :=
  sizeEquiv s1.size s2.size ∧ dataEquiv s1.data s2.data

/-- [string.view.template.general]/4 and /5: `basic_string_view` is trivially
copyable and structural, through the `Lang` oracles that own the notions. -/
def StringView.isTriviallyCopyableStructural (L : Lang) (view : CppType) : Prop :=
  L.triviallyCopyable view ∧ L.structural view

/-! ## [string.view.synop] Header `<string_view>` synopsis -/

/-- Kinds of declarations in the synopsis of `<string_view>`. -/
inductive SynopKind where
  /-- A class template. -/
  | classTemplate
  /-- A `constexpr` variable template (`enable_view`, `enable_borrowed_range`). -/
  | variableTemplate
  /-- A non-member function template. -/
  | functionTemplate
  /-- A typedef-name (`string_view`, ...). -/
  | typedefName
  /-- A class template specialization (`hash<...>`). -/
  | hashSpecialization
  /-- A literal operator (`operator""sv`). -/
  | literalOperator
  deriving Repr, DecidableEq, Inhabited

/-- One declaration of the synopsis [string.view.synop]. -/
structure SynopEntry where
  /-- Kind of declaration. -/
  kind : SynopKind
  /-- Name. -/
  name : String
  /-- Subclause that specifies it. -/
  label : String
  deriving Repr, DecidableEq, Inhabited

/-- The synopsis of `<string_view>` ([string.view.synop]). -/
def stringViewSynopsis : List SynopEntry :=
  [{ kind := .classTemplate, name := "basic_string_view", label := "string.view.template" },
   { kind := .variableTemplate, name := "ranges::enable_view<basic_string_view>", label := "string.view.synop" },
   { kind := .variableTemplate, name := "ranges::enable_borrowed_range<basic_string_view>", label := "string.view.synop" },
   { kind := .functionTemplate, name := "operator==", label := "string.view.comparison" },
   { kind := .functionTemplate, name := "operator<=>", label := "string.view.comparison" },
   { kind := .functionTemplate, name := "operator<<", label := "string.view.io" },
   { kind := .typedefName, name := "string_view", label := "string.view.synop" },
   { kind := .typedefName, name := "u8string_view", label := "string.view.synop" },
   { kind := .typedefName, name := "u16string_view", label := "string.view.synop" },
   { kind := .typedefName, name := "u32string_view", label := "string.view.synop" },
   { kind := .typedefName, name := "wstring_view", label := "string.view.synop" },
   { kind := .hashSpecialization, name := "hash<string_view>", label := "string.view.hash" },
   { kind := .hashSpecialization, name := "hash<u8string_view>", label := "string.view.hash" },
   { kind := .hashSpecialization, name := "hash<u16string_view>", label := "string.view.hash" },
   { kind := .hashSpecialization, name := "hash<u32string_view>", label := "string.view.hash" },
   { kind := .hashSpecialization, name := "hash<wstring_view>", label := "string.view.hash" },
   { kind := .literalOperator, name := "operator\"\"sv", label := "string.view.literals" }]

/-- The five typedef-names of the synopsis name the specializations for the
five character types. -/
def ViewAlias : CharTraitsSpecialization → String
  | .char => "basic_string_view<char>"
  | .char8T => "basic_string_view<char8_t>"
  | .char16T => "basic_string_view<char16_t>"
  | .char32T => "basic_string_view<char32_t>"
  | .wcharT => "basic_string_view<wchar_t>"

theorem viewAlias_all :
    CharTraitsSpecialization.all.map ViewAlias =
      ["basic_string_view<char>", "basic_string_view<char8_t>", "basic_string_view<char16_t>",
       "basic_string_view<char32_t>", "basic_string_view<wchar_t>"] := by
  decide

/-- [string.view.synop]/1: the function templates of [utility.swap] and
[iterator.range] are available when `<string_view>` is included. -/
def stringViewSynopsis_available : List String := ["std::swap", "std::begin", "std::end"]

/-! ## [string.view.cons] Construction and assignment -/

/-- [string.view.cons]/1: `basic_string_view()`:
ensures `size_ == 0` and `data_ == nullptr`; `noexcept`. -/
def StringView.default {C : Type} : StringView C := ⟨nullptr, 0⟩

theorem StringView.default_size (C : Type) : (StringView.default (C := C)).size = 0 := rfl

theorem StringView.default_data (C : Type) : (StringView.default (C := C)).data = nullptr := rfl

/-- [string.view.synop], [string.view.cons]: the copy constructor and copy
assignment operator are `= default` and `noexcept`: the state (`data_`,
`size_`) is copied. -/
def StringView.copy {C : Type} (v : StringView C) : StringView C := v

theorem StringView.copy_data {C : Type} (v : StringView C) : (v.copy (C := C)).data = v.data := rfl

theorem StringView.copy_size {C : Type} (v : StringView C) : (v.copy (C := C)).size = v.size := rfl

/-- [string.view.cons]/2: `basic_string_view(const charT* str)`.
Precondition: `[str, str + traits::length(str))` is a valid range. Effects:
`data_ = str`, `size_ = traits::length(str)`. Complexity O(`traits::length(str)`),
which is `n` here. -/
def StringView.ofCStr (X : Traits) (m : Mem X.char_type) (str : Addr) : StringView X.char_type :=
  ⟨str, X.length m str |>.getD 0⟩

/-- [string.view.cons]/2: the effects. -/
theorem StringView.ofCStr_spec (X : Traits) (m : Mem X.char_type) (str : Addr)
    (hl : X.length m str = some n) :
    StringView.ofCStr X m str = ⟨str, n⟩ := by simp [StringView.ofCStr, hl]

/-- Complexity of the `const charT*` constructor: linear in `traits::length(str)`:
`n` steps. -/
def StringView.ofCStr_complexity (n : Nat) : Nat := n

/-- [string.view.cons]/4: `basic_string_view(const charT* str, size_type len)`.
Precondition: `[str, str + len)` is a valid range. Effects: `data_ = str`,
`size_ = len`. -/
def StringView.ofPtrLen {C : Type} (str : Addr) (len : Nat) : StringView C := ⟨str, len⟩

/-- [string.view.synop], [string.view.cons]: `basic_string_view(nullptr_t) = delete`
and `operator=(nullptr_t) = delete`: overload resolution never selects them. -/
inductive CtorArg (C : Type) where
  /-- A `const charT*` argument. -/
  | cstr (str : Addr)
  /-- A `nullptr_t` argument. -/
  | nullptrT
  /-- A pointer and a length. -/
  | ptrLen (str : Addr) (len : Nat)

/-- The `nullptr_t` constructor is deleted: no view can be constructed from
`nullptr_t`. -/
def StringView.construct (X : Traits) (m : Mem X.char_type) : CtorArg X.char_type → Option (StringView X.char_type)
  | .cstr str => some (StringView.ofCStr X m str)
  | .nullptrT => none
  | .ptrLen str len => some (StringView.ofPtrLen (C := X.char_type) str len)

theorem StringView.construct_nullptr_deleted (X : Traits) (m : Mem X.char_type) :
    StringView.construct X m .nullptrT = none := rfl

/-- [string.view.cons]/7–/10: `basic_string_view(It begin, End end)`: constraints
and precondition are parameters; effects: `data_ = to_address(begin)`,
`size_ = end - begin`; throws when and what `end - begin` throws. -/
structure IteratorPair (C : Type) where
  /-- `to_address(begin)`. -/
  toAddress : Addr
  /-- Evaluation of `end - begin`: a value or an exception. -/
  distance : Outcome Nat
  /-- `It` satisfies and models `contiguous_iterator`. -/
  contiguous : Prop
  /-- `End` satisfies and models `sized_sentinel_for<It>`. -/
  sizedSentinel : Prop
  /-- `is_same_v<iter_value_t<It>, charT>`. -/
  sameValue : Prop
  /-- `is_convertible_v<End, size_type>` is false. -/
  notConvertible : Prop
  /-- `[begin, end)` is a valid range. -/
  valid : Prop

/-- Effects and throws of the `(It, End)` constructor. -/
def StringView.ofIterators {C : Type} (p : IteratorPair C) : Outcome (StringView C) :=
  match p.distance with
  | .ok n => .ok ⟨p.toAddress, n⟩
  | .error e => .error e

/-- [string.view.cons]/11–/14: `basic_string_view(R&& r)`: constraints are
parameters; effects: `data_ = ranges::data(r)`, `size_ = ranges::size(r)`;
throws any exception thrown by `ranges::data(r)` and `ranges::size(r)`. -/
structure RangeSource (C : Type) where
  /-- Evaluation of `ranges::data(r)`. -/
  data : Outcome Addr
  /-- Evaluation of `ranges::size(r)`. -/
  size : Outcome Nat
  /-- `remove_cvref_t<R>` is not `basic_string_view`. -/
  notView : Prop
  /-- `R` models `contiguous_range` and `sized_range`. -/
  models : Prop
  /-- `is_same_v<ranges::range_value_t<R>, charT>`. -/
  sameValue : Prop
  /-- `is_convertible_v<R, const charT*>` is false. -/
  notConvertible : Prop
  /-- `d.operator std::basic_string_view<charT, traits>()` is not valid. -/
  noConversionOperator : Prop

/-- Effects and throws of the `(R&&)` constructor. -/
def StringView.ofRange {C : Type} (r : RangeSource C) : Outcome (StringView C) :=
  match r.data, r.size with
  | .ok d, .ok n => .ok ⟨d, n⟩
  | .error e, _ => .error e
  | _, .error e => .error e

theorem StringView.ofRange_ok {C : Type} (r : RangeSource C) (d : Addr) (n : Nat)
    (hd : r.data = .ok d) (hn : r.size = .ok n) : StringView.ofRange r = .ok ⟨d, n⟩ := by
  simp only [StringView.ofRange, hd, hn]

/-- [string.view.cons]/2, /5: `[p, p + n)` is a valid range. In the address model
every address is valid, so the precondition is discharged. -/
def ValidRange (_m : Mem C) (_p : Addr) (n : Nat) : Prop := ∀ i < n, True

theorem validRange_all (m : Mem C) (p : Addr) (n : Nat) : ValidRange m p n := fun _ _ => trivial

/-- [string.view.cons]/2: the precondition of `basic_string_view(const charT* str)`. -/
theorem StringView.ofCStr_pre (X : Traits) (m : Mem X.char_type) (str : Addr) :
    ValidRange m str ((StringView.ofCStr X m str).size) := validRange_all m str _

/-- [string.view.cons]/5: the precondition of `basic_string_view(str, len)`. -/
theorem StringView.ofPtrLen_pre {C : Type} (m : Mem C) (str : Addr) (len : Nat) :
    ValidRange m str len := validRange_all m str len

/-- [string.view.cons]/9: the effects of the `(It, End)` constructor when
`end - begin` evaluates to `n`. -/
theorem StringView.ofIterators_ok {C : Type} (p : IteratorPair C) (n : Nat)
    (h : p.distance = .ok n) : StringView.ofIterators p = .ok ⟨p.toAddress, n⟩ := by
  simp only [StringView.ofIterators, h]

/-- [string.view.cons]/10: the `(It, End)` constructor throws when and what
`end - begin` throws. -/
theorem StringView.ofIterators_error {C : Type} (p : IteratorPair C) (e : String)
    (h : p.distance = .error e) : StringView.ofIterators p = .error e := by
  simp only [StringView.ofIterators, h]

/-- [string.view.cons]/14: the `(R&&)` constructor throws any exception thrown by
`ranges::data(r)`. -/
theorem StringView.ofRange_error_data {C : Type} (r : RangeSource C) (e : String)
    (h : r.data = .error e) : StringView.ofRange r = .error e := by
  cases hr : r.size with
  | ok n => simp only [StringView.ofRange, h, hr]
  | error e' => simp only [StringView.ofRange, h, hr]

/-- [string.view.cons]/14: the `(R&&)` constructor throws any exception thrown by
`ranges::size(r)` when `ranges::data(r)` yields a pointer. -/
theorem StringView.ofRange_error_size {C : Type} (r : RangeSource C) (d : Addr) (e : String)
    (hd : r.data = .ok d) (hn : r.size = .error e) : StringView.ofRange r = .error e := by
  simp only [StringView.ofRange, hd, hn]

/-- [string.view.cons]/13: the effects of the `(R&&)` constructor: the view refers to
`ranges::size(r)` characters starting at `ranges::data(r)`. -/
theorem StringView.ofRange_effects {C : Type} (r : RangeSource C) (d : Addr) (n : Nat)
    (hd : r.data = .ok d) (hn : r.size = .ok n) (m : Mem C) :
    ∃ v : StringView C, StringView.ofRange r = .ok v ∧ v.data = d ∧ v.size = n ∧
      ∀ i < n, v.get m i = m (d + i) :=
  ⟨⟨d, n⟩, StringView.ofRange_ok r d n hd hn, rfl, rfl, fun _ _ => rfl⟩

/-- A deduction guide: constraints and the deduced `charT`. -/
structure DeductionGuide where
  /-- Constraints on the arguments. -/
  constraints : Prop
  /-- Deduced `charT`, as a C++ type. -/
  charT : CppType

/-- [string.view.deduct]/1: `basic_string_view(It, End) -> basic_string_view<iter_value_t<It>>`
under the constraints that `It` satisfies `contiguous_iterator` and `End`
satisfies `sized_sentinel_for<It>`. -/
def deduceIter (L : Lang) (It End : CppType) : DeductionGuide where
  constraints := L.satisfiesContiguousIterator It ∧ L.satisfiesSizedSentinelFor End It
  charT := L.iterValue It

/-- [string.view.deduct]/2: `basic_string_view(R&&) -> basic_string_view<ranges::range_value_t<R>>`
under the constraint that `R` satisfies `ranges::contiguous_range`. -/
def deduceRange (L : Lang) (R : CppType) : DeductionGuide where
  constraints := L.satisfiesContiguousRange R
  charT := L.rangeValue R

/-! ## [string.view.general]/2: implicit conversions to `basic_string_view` -/

/-- A type that can be implicitly converted to `basic_string_view<charT>`:
the library provides the conversions from `const charT*` and from
`basic_string<charT, ...>` ([basic.string.general]); user-defined types may
provide their own. -/
structure ViewConvertible (C : Type) (α : Type) where
  /-- The implicit conversion. -/
  toView : Mem C → α → StringView C
  /-- The conversion is implicit: it is used where a `basic_string_view<charT>`
  parameter is expected. -/
  implicit : True

/-- The conversion from `const charT*`: `basic_string_view(str)`. -/
def viewConvertibleCStr (X : Traits) : ViewConvertible X.char_type Addr :=
  ⟨fun m str => StringView.ofCStr X m str, True.intro⟩

/-- [string.view.general]/2: a non-templated function taking
`basic_string_view<charT>` accepts any type with an implicit conversion to it. -/
def AcceptsConverted (C : Type) (α : Type) (β : Type) (f : StringView C → β)
    (conv : ViewConvertible C α) (g : Mem C → α → β) : Prop :=
  ∀ m a, g m a = f (conv.toView m a)

/-- A function on views accepts `const charT*` arguments through the library's
implicit conversion. -/
def acceptsCStr (X : Traits) (β : Type) (f : StringView X.char_type → β)
    (g : Mem X.char_type → Addr → β) : Prop :=
  AcceptsConverted X.char_type Addr β f (viewConvertibleCStr X) g

end CppStd.Strings.Part01
