import CppStd.Containers.Part12.Overview
import CppStd.Containers.Part12.Sub

/-!
# Constructors ([mdspan.mdspan.cons]): index packs, preconditions and the
deduction guides of [mdspan.mdspan.overview] (synopsis)

The `span`/`array` overloads of [mdspan.mdspan.cons]/5, /6 are the pack
constructor of /4 applied to a pack passed either as `std::span` or as
`std::array`; this file makes the argument form explicit (`IndexPack`), states
the "Expects" paragraphs of every constructor as a predicate on the
constructed object and formalizes the nine deduction guides as a deduction
function from the argument forms to the deduced `mdspan` specialization,
including their `requires` clauses.
-/

namespace CppStd.Containers.Part12

/-! ### Index packs ([mdspan.mdspan.cons]/4–/6) -/

/-- The form of the second argument of the pack constructors: a parameter
pack `OtherIndexTypes...` ([mdspan.mdspan.cons]/4), a `span<OtherIndexType,
N>` ([mdspan.mdspan.cons]/5) or a `const array<OtherIndexType, N>&`
([mdspan.mdspan.cons]/6). -/
inductive IndexPackKind where
  /-- `OtherIndexTypes... exts` -/
  | pack
  /-- `span<OtherIndexType, N> exts` -/
  | span
  /-- `const array<OtherIndexType, N>& exts` -/
  | array
  deriving Repr, DecidableEq, Inhabited

/-- An index pack: its form and its `N` values. -/
structure IndexPack where
  /-- the argument form -/
  kind : IndexPackKind
  /-- the index values -/
  values : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- `N` for an index pack. -/
def IndexPack.N (pk : IndexPack) : Nat := pk.values.length

/-- `(is_convertible_v<OtherIndexTypes, index_type> && ...)` and
`(is_nothrow_constructible_v<index_type, OtherIndexTypes> && ...)`
([mdspan.mdspan.cons]/4): each element of the pack is convertible to the
index type of the extents without loss, i.e. its value is representable as
`index_type` (`extents<IndexType>::index-cast` is the identity in the model).
For the `span`/`array` overloads the element type is `const OtherIndexType&`
and the requirement is the same for the referenced values. -/
def IndexPack.ConvertibleToIndexType (t : IntegerType) (pk : IndexPack) : Prop :=
  ∀ v ∈ pk.values, t.Representable (IntegerType.indexCast t v)

/-- `N == rank() || N == rank_dynamic()` ([mdspan.mdspan.cons]/4–/6). -/
def IndexPack.HasValidLength (e : Extents) (pk : IndexPack) : Prop :=
  pk.N = e.rank ∨ pk.N = e.rankDynamic

/-- A pack is convertible to the index type exactly when each of its values is
representable (`index-cast` is the identity in the model). -/
theorem indexPack_convertible_iff {t : IntegerType} {pk : IndexPack} :
    pk.ConvertibleToIndexType t ↔ ∀ v ∈ pk.values, t.Representable v := Iff.rfl

/-- `explicit(N != rank_dynamic())` for the `span` and `array` overloads
([mdspan.mdspan.cons]/5, /6): the constructor is explicit unless the pack
supplies exactly the dynamic extents. -/
def IndexPack.IsExplicit (e : Extents) (pk : IndexPack) : Bool := pk.N != e.rankDynamic

/-- The `span`/`array` constructor is the pack constructor of
[mdspan.mdspan.cons]/4 applied to the values of the pack; `extents_type(exts)`
constructs the extents from the `N` values just as
`extents_type(static_cast<index_type>(exts)...)` does. -/
def Mdspan.mkFromPack (p : Nat) (l : Layout) (acc : AccessorPolicy α) (e : Extents) (pk : IndexPack)
    (hN : pk.HasValidLength e) (hc : ConstructibleFromExtents l)
    (hacc : DefaultConstructible (accessor_type α)) : Mdspan α :=
  mkExts p l acc e pk.values hN hc hacc

theorem Mdspan.mkFromPack_eq_mkSpan (p : Nat) (l : Layout) (acc : AccessorPolicy α) (e : Extents)
    (pk : IndexPack) (hN : pk.HasValidLength e) (hc : ConstructibleFromExtents l)
    (hacc : DefaultConstructible (accessor_type α)) :
    mkFromPack p l acc e pk hN hc hacc = mkSpan p l acc e pk.values hN hc hacc := rfl

/-- `span` and `array` forms of the same pack give the same `mdspan`. -/
theorem Mdspan.mkFromPack_span_eq_array (p : Nat) (l : Layout) (acc : AccessorPolicy α) (e : Extents)
    (vals : List Nat) (hN : (⟨.pack, vals⟩ : IndexPack).HasValidLength e)
    (hc : ConstructibleFromExtents l) (hacc : DefaultConstructible (accessor_type α)) :
    mkFromPack p l acc e ⟨.span, vals⟩ hN hc hacc = mkFromPack p l acc e ⟨.array, vals⟩ hN hc hacc := rfl

/-- The `span` overload stores the pack's values as the dynamic extents. -/
theorem Mdspan.mkFromPack_extents (p : Nat) (l : Layout) (acc : AccessorPolicy α) (e : Extents)
    (pk : IndexPack) (hN : pk.HasValidLength e) (hc : ConstructibleFromExtents l)
    (hacc : DefaultConstructible (accessor_type α)) :
    (mkFromPack p l acc e pk hN hc hacc).map.ext = e.setDynamic pk.values :=
  mkExts_extents p l acc e pk.values hN hc hacc

/-! ### Preconditions of the constructors ([mdspan.mdspan.cons], "Expects") -/

namespace Mdspan

/-- "Expects: `[0, map_.required_span_size())` is an accessible range of
`ptr_` and `acc_`" for the object after the invocation of the constructor
([mdspan.mdspan.cons]/2, /5, /9, /13, /16, /18). -/
def AccessibleAfter (buf : List α) (m : Mdspan α) : Prop :=
  AccessibleRange buf m.acc m.ptr m.map.requiredSpanSize

/-- The object constructed from a data handle and a pack satisfies its
precondition when the range is accessible for the handle and the mapping
constructed from the pack. -/
theorem accessibleAfter_mkExts (buf : List α) (p : Nat) (l : Layout) (acc : AccessorPolicy α)
    (e : Extents) (exts : List Nat) (hN : exts.length = e.rank ∨ exts.length = e.rankDynamic)
    (hc : ConstructibleFromExtents l) (hacc : DefaultConstructible (accessor_type α))
    (h : AccessibleRange buf acc p (mappingOf l (e.setDynamic exts)).requiredSpanSize) :
    (mkExts p l acc e exts hN hc hacc).AccessibleAfter buf := h

/-- The object constructed from a data handle, a mapping and an accessor
satisfies its precondition when the range is accessible for them
([mdspan.mdspan.cons]/18). -/
theorem accessibleAfter_mkWithAccessor (buf : List α) (p : Nat) (m : LayoutMapping) (a : AccessorPolicy α)
    (h : AccessibleRange buf a p m.requiredSpanSize) :
    (mkWithAccessor p m a).AccessibleAfter buf := h

/-- [mdspan.mdspan.cons]/16: the precondition for the `(p, m)` constructor is
stated for the value-initialized accessor; the constructed object satisfies it
for the same accessor. -/
theorem accessibleAfter_mkMapping (buf : List α) (p : Nat) (m : LayoutMapping) (acc : AccessorPolicy α)
    (hacc : DefaultConstructible (accessor_type α))
    (h : AccessibleRange buf acc p m.requiredSpanSize) :
    (mkMapping p m acc hacc).AccessibleAfter buf := h

/-- [mdspan.mdspan.cons]/9: the precondition for the `(p, ext)` constructor. -/
theorem accessibleAfter_mkExtents (buf : List α) (p : Nat) (l : Layout) (acc : AccessorPolicy α) (ext : Extents)
    (hc : ConstructibleFromExtents l) (hacc : DefaultConstructible (accessor_type α))
    (h : AccessibleRange buf acc p (mappingOf l ext).requiredSpanSize) :
    (mkExtents p l acc ext hc hacc).AccessibleAfter buf := h

/-- [mdspan.mdspan.cons]/2: the precondition for the default constructor. -/
theorem accessibleAfter_default (buf : List α) (map : LayoutMapping) (acc : AccessorPolicy α)
    (h0 : 0 < map.ext.rankDynamic) (hacc : DefaultConstructible (accessor_type α))
    (h : AccessibleRange buf acc 0 map.requiredSpanSize) :
    (default map acc h0 hacc).AccessibleAfter buf := h

/-- [mdspan.mdspan.cons]/20: the converting constructor's precondition, for the
members after the invocation, i.e. for the converted object. -/
theorem accessibleAfter_convert (buf : List α) (m : LayoutMapping) (src : Mdspan α)
    (h : ConvertibleTo m src.acc src)
    (ha : AccessibleRange buf src.acc src.ptr m.requiredSpanSize) :
    (convert m src h).AccessibleAfter buf := ha

/-- The precondition of `operator[]` is implied by the constructor's
precondition: when the range is accessible, the handle for any
multidimensional index refers to an element of the buffer. -/
theorem offset_lt_length_of_accessibleAfter {buf : List α} {m : Mdspan α} (h : m.AccessibleAfter buf)
    {indices : List Nat} (hi : m.map.ext.IsIndexIn indices) :
    m.acc.offset m.ptr (m.map.call indices) < buf.length :=
  h _ (LayoutMapping.call_lt_requiredSpanSize m.map hi)

/-- For an accessor policy meeting the accessor requirements, this is the
statement that the element at the offset is within the buffer. -/
theorem ptr_add_call_lt_length_of_accessibleAfter [Inhabited α] {buf : List α} {m : Mdspan α}
    (ha : AccessorPolicyOK m.acc) (h : m.AccessibleAfter buf) {indices : List Nat}
    (hi : m.map.ext.IsIndexIn indices) : m.ptr + m.map.call indices < buf.length := by
  have := offset_lt_length_of_accessibleAfter h hi
  rwa [ha.1] at this

end Mdspan

/-! ### Deduction guides ([mdspan.mdspan.overview], synopsis) -/

/-- `remove_all_extents_t<T>` ([meta.unary.prop]): strips all array extents. -/
def removeAllExtents : CppType → CppType
  | .array q _ => removeAllExtents q.ty
  | t => t
termination_by t => sizeOf t
decreasing_by
  all_goals (cases q <;> simp [QualType.ty] <;> omega)

/-- `remove_reference_t<T>` ([meta.unary.prop]). -/
def removeReference : CppType → CppType
  | .reference _ q => q.ty
  | t => t

/-- `remove_pointer_t<T>` ([meta.unary.prop]). -/
def removePointer : CppType → CppType
  | .pointer q => q.ty
  | t => t

/-- `rank_v<T>` ([meta.unary.prop]): the number of array extents. -/
def rank_v : CppType → Nat
  | .array q _ => 1 + rank_v q.ty
  | _ => 0
termination_by t => sizeOf t
decreasing_by
  all_goals (cases q <;> simp [QualType.ty] <;> omega)

/-- `extent_v<T, 0>` for an array type. -/
def extent_v : CppType → Option Nat
  | .array _ b => b
  | _ => none

theorem rank_v_eq_zero_iff {t : CppType} : rank_v t = 0 ↔ t.isArray = false := by
  cases t <;> simp [rank_v, CppType.isArray]

/-- `rank_v<CArray> == 1` for `CArray = et[bound]` exactly when `et` is not
itself an array. -/
theorem rank_v_array_one_iff {et : CppType} {b : Option Nat} :
    rank_v (.array (QualType.unqual et) b) = 1 ↔ et.isArray = false := by
  have h1 : rank_v (.array (QualType.unqual et) b) = 1 + rank_v et := by
    simp only [rank_v, QualType.unqual, QualType.ty]
  rw [h1, ← rank_v_eq_zero_iff (t := et)]
  omega

theorem removeAllExtents_array {et : CppType} {b : Option Nat} :
    removeAllExtents (.array (QualType.unqual et) b) = removeAllExtents et := by
  simp only [removeAllExtents, QualType.unqual, QualType.ty]

/-- An `extents<IndexType, ExtentsPack...>` type: the index type and the
static extents (the template arguments). -/
structure ExtentsType where
  /-- `IndexType` -/
  indexType : IntegerType
  /-- `ExtentsPack...`: `dynamic_extent` (`none`) for each dynamic extent -/
  static : List StaticExtent
  deriving Repr, DecidableEq, Inhabited

/-- `extents<IndexType, ExtentsPack...>::rank()` -/
def ExtentsType.rank (t : ExtentsType) : Nat := t.static.length

/-- `extents<IndexType, ExtentsPack...>::rank_dynamic()` -/
def ExtentsType.rankDynamic (t : ExtentsType) : Nat := (t.static.filter (·.isNone)).length

/-- The `dextents<IndexType, N>` type: `N` dynamic extents. -/
def ExtentsType.dextents (it : IntegerType) (n : Nat) : ExtentsType := ⟨it, List.replicate n dynamic_extent⟩

@[simp] theorem ExtentsType.rankDynamic_replicate {it : IntegerType} {ss : List StaticExtent} :
    (⟨it, ss⟩ : ExtentsType).rankDynamic = (ss.filter (·.isNone)).length := rfl

theorem ExtentsType.rank_dextents (it : IntegerType) (n : Nat) :
    (ExtentsType.dextents it n).rank = n := by simp [ExtentsType.rank, ExtentsType.dextents]

theorem filter_isNone_replicate (n : Nat) :
    (List.replicate n (dynamic_extent : StaticExtent)).filter (·.isNone) = List.replicate n dynamic_extent := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dynamic_extent]

theorem ExtentsType.rankDynamic_dextents (it : IntegerType) (n : Nat) :
    (ExtentsType.dextents it n).rankDynamic = n := by
  simp only [ExtentsType.rankDynamic, ExtentsType.dextents, filter_isNone_replicate, List.length_replicate]

/-- The default-constructed object of an extents type: the dynamic extents
have the value zero. -/
def ExtentsType.defaultValue (t : ExtentsType) : Extents := ⟨t.static, List.replicate t.rankDynamic 0⟩

theorem ExtentsType.defaultValue_valid (t : ExtentsType) : t.defaultValue.Valid := by
  simp [ExtentsType.defaultValue, Extents.Valid, Extents.rankDynamic, ExtentsType.rankDynamic]

theorem ExtentsType.defaultValue_rankDynamic (t : ExtentsType) :
    t.defaultValue.rankDynamic = t.rankDynamic := by
  unfold Extents.rankDynamic ExtentsType.rankDynamic ExtentsType.defaultValue
  rfl

/-- `maybe-static-ext<Integrals>` ([mdspan.deds.submdspan] exposition): a
constant-wrapper-like integral gives a static extent, a run-time value gives
`dynamic_extent`. -/
def maybeStaticExt (c : CanonicalIndex) : StaticExtent := c.static

theorem maybeStaticExt_cw (v : Nat) : maybeStaticExt (.cw v) = some v := rfl
theorem maybeStaticExt_dyn (v : Nat) : maybeStaticExt (.dyn v) = dynamic_extent := rfl

/-- The accessor policy of the deduced `mdspan` type: `default_accessor<E>`
unless the argument is an accessor. -/
inductive AccessorKind where
  /-- `default_accessor<ElementType>` -/
  | default : AccessorKind
  /-- the `AccessorType` of the argument, with element type `α` -/
  | given (α : Type) : AccessorKind
  deriving Repr, Inhabited

/-- A deduced `mdspan<ElementType, Extents, LayoutPolicy, AccessorPolicy>`
specialization. -/
structure DeducedMdspan where
  /-- deduced `ElementType` -/
  element : CppType
  /-- deduced `Extents` -/
  extents : ExtentsType
  /-- deduced `LayoutPolicy` -/
  layout : Layout
  /-- deduced `AccessorPolicy` -/
  accessor : AccessorKind
  deriving Inhabited

/-- The argument forms of the nine deduction guides. -/
inductive DeductionArg where
  /-- `mdspan(CArray&)`: `CArray` is the array type `et[bound]` -/
  | cArray (et : CppType) (bound : Option Nat)
  /-- `mdspan(Pointer&&)`: `Pointer` is the type `p` -/
  | pointer (p : CppType)
  /-- `mdspan(ElementType*, Integrals...)`: `ints` are the `Integrals...`,
  each a `constant_wrapper` or a run-time index -/
  | ptrIntegrals (et : CppType) (ints : List CanonicalIndex)
  /-- `mdspan(ElementType*, span<OtherIndexType, N>)` -/
  | ptrSpan (et : CppType) (n : Nat)
  /-- `mdspan(ElementType*, const array<OtherIndexType, N>&)` -/
  | ptrArray (et : CppType) (n : Nat)
  /-- `mdspan(ElementType*, const extents<IndexType, ExtentsPack...>&)`: the
  extents type `it, e.static` of the object `e` -/
  | ptrExtents (et : CppType) (it : IntegerType) (e : Extents)
  /-- `mdspan(ElementType*, const MappingType&)`: the index type of
  `MappingType::extents_type` and the mapping -/
  | ptrMapping (et : CppType) (it : IntegerType) (m : LayoutMapping)
  /-- `mdspan(AccessorType::data_handle_type, const MappingType&, const
  AccessorType&)`: `et` is `AccessorType::element_type`, `α` the element type
  the accessor policy is a policy of -/
  | handleMappingAccessor (et : CppType) (it : IntegerType) (m : LayoutMapping) (α : Type)

/-- Decidable test for representability as a value of type `t`. -/
def IntegerType.representableB (t : IntegerType) (v : Nat) : Bool := Nat.ble v t.max

theorem IntegerType.representableB_iff (t : IntegerType) (v : Nat) :
    t.representableB v = true ↔ t.Representable v := by
  simp [representableB, Representable]

/-- The deduction: `size_t` is the implementation's `size_t`, given as the
integer type `sz`. The `requires` clauses select `none`. -/
def deduce (sz : IntegerType) : DeductionArg → Option DeducedMdspan
  | .cArray et bound =>
    -- requires (is_array_v<CArray> && rank_v<CArray> == 1)
    if et.isArray then none
    else some ⟨removeAllExtents et, ⟨sz, [bound]⟩, .right, .default⟩
  | .pointer p =>
    -- requires (is_pointer_v<remove_reference_t<Pointer>>)
    if (removeReference p).isPointer then
      some ⟨removePointer (removeReference p), ⟨sz, []⟩, .right, .default⟩
    else none
  | .ptrIntegrals et ints =>
    -- requires ((is_convertible_v<Integrals, size_t> && ...) && sizeof...(Integrals) > 0)
    if 0 < ints.length ∧ ints.all (fun i => IntegerType.representableB sz (IntegerType.indexCast sz i.value)) = true then
      some ⟨et, ⟨sz, ints.map maybeStaticExt⟩, .right, .default⟩
    else none
  | .ptrSpan et n => some ⟨et, ExtentsType.dextents sz n, .right, .default⟩
  | .ptrArray et n => some ⟨et, ExtentsType.dextents sz n, .right, .default⟩
  | .ptrExtents et it e => some ⟨et, ⟨it, e.static⟩, .right, .default⟩
  | .ptrMapping et it m => some ⟨et, ⟨it, m.ext.static⟩, m.layout, .default⟩
  | .handleMappingAccessor et it m _α => some ⟨et, ⟨it, m.ext.static⟩, m.layout, .given _α⟩

/-- `explicit` is part of only the `(ElementType*, Integrals...)` guide. -/
def DeductionArg.isExplicit : DeductionArg → Bool
  | .ptrIntegrals _ _ => true
  | _ => false

/-- The guide from a C array deduces `mdspan<remove_all_extents_t<CArray>,
extents<size_t, extent_v<CArray, 0>>>` ([mdspan.mdspan.overview], synopsis),
and is ill-formed for a non-array or a multi-dimensional array. -/
theorem deduce_cArray (sz : IntegerType) (et : CppType) (bound : Option Nat) :
    deduce sz (.cArray et bound) =
      if et.isArray then none
      else some ⟨removeAllExtents et, ⟨sz, [extent_v (.array (QualType.unqual et) bound)]⟩, .right, .default⟩ := by
  simp [deduce, extent_v]

/-- The guide from a pointer deduces `mdspan<remove_pointer_t<remove_reference_t<Pointer>>,
extents<size_t>>`, and is ill-formed when the operand is not a pointer after
reference removal. -/
theorem deduce_pointer (sz : IntegerType) (p : CppType) :
    deduce sz (.pointer p) =
      if (removeReference p).isPointer then
        some ⟨removePointer (removeReference p), ⟨sz, []⟩, .right, .default⟩
      else none := by
  simp [deduce]

theorem deduce_pointer_isSome_iff {sz : IntegerType} {p : CppType} :
    (deduce sz (.pointer p)).isSome ↔ (removeReference p).isPointer = true := by
  simp [deduce]

/-- A pointer to `T` deduces the element type `T` and the rank-zero extents. -/
theorem deduce_pointer_lvalue (sz : IntegerType) (q : QualType) :
    deduce sz (.pointer (.reference .lvalue (.mk {} (.pointer q)))) =
      some ⟨q.ty, ⟨sz, []⟩, .right, .default⟩ := by
  simp [deduce, removeReference, removePointer, CppType.isPointer, QualType.ty]

/-- The guide from a pointer and a pack of integrals deduces
`mdspan<ElementType, extents<size_t, maybe-static-ext<Integrals>...>>`; the
pack must be nonempty and every element convertible to `size_t`. -/
theorem deduce_ptrIntegrals (sz : IntegerType) (et : CppType) (ints : List CanonicalIndex) :
    deduce sz (.ptrIntegrals et ints) =
      if 0 < ints.length ∧ ints.all (fun i => IntegerType.representableB sz i.value) = true then
        some ⟨et, ⟨sz, ints.map maybeStaticExt⟩, .right, .default⟩
      else none := by
    simp [deduce, IntegerType.indexCast]

theorem deduce_ptrIntegrals_isSome_iff {sz : IntegerType} {et : CppType} {ints : List CanonicalIndex} :
    (deduce sz (.ptrIntegrals et ints)).isSome ↔
      0 < ints.length ∧ ∀ i ∈ ints, sz.Representable i.value := by
  rw [deduce_ptrIntegrals]
  split
  · next h =>
    simp only [Option.isSome_some, true_iff]
    refine ⟨h.1, fun i hi => ?_⟩
    have h2 := List.all_eq_true.mp h.2 i hi
    exact (IntegerType.representableB_iff _ _).mp h2
  · simp_all [List.all_eq_true, IntegerType.representableB_iff]

/-- An empty pack is ill-formed (`sizeof...(Integrals) > 0`). -/
theorem deduce_ptrIntegrals_nil (sz : IntegerType) (et : CppType) :
    deduce sz (.ptrIntegrals et []) = none := by simp [deduce]

/-- A pack element not representable in `size_t` is ill-formed. -/
theorem deduce_ptrIntegrals_unrepresentable {sz : IntegerType} {et : CppType} {ints : List CanonicalIndex}
    {i : CanonicalIndex} (hi : i ∈ ints) (h : ¬ sz.Representable i.value) :
    deduce sz (.ptrIntegrals et ints) = none := by
  have hn : ¬ (ints.all fun i => IntegerType.representableB sz (IntegerType.indexCast sz i.value)) := by
    simp only [IntegerType.indexCast, List.all_eq_true, IntegerType.representableB_iff]
    intro hall
    exact h (hall i hi)
  simp [deduce, hn]

/-- The guides from a pointer and a `span` or `array` of `N` indices deduce
`mdspan<ElementType, dextents<size_t, N>>`. -/
theorem deduce_ptrSpan (sz : IntegerType) (et : CppType) (n : Nat) :
    deduce sz (.ptrSpan et n) = some ⟨et, ExtentsType.dextents sz n, .right, .default⟩ := rfl

theorem deduce_ptrArray (sz : IntegerType) (et : CppType) (n : Nat) :
    deduce sz (.ptrArray et n) = some ⟨et, ExtentsType.dextents sz n, .right, .default⟩ := rfl

theorem deduce_ptrSpan_extents_rank (sz : IntegerType) (et : CppType) (n : Nat) :
    (deduce sz (.ptrSpan et n)).map (fun d => d.extents.rank) = some n := by
  simp only [deduce_ptrSpan, ExtentsType.rank, ExtentsType.dextents]
  simp

/-- The guide from a pointer and an `extents` object deduces
`mdspan<ElementType, extents<IndexType, ExtentsPack...>>`: the same extents
type as the argument's. -/
theorem deduce_ptrExtents (sz : IntegerType) (et : CppType) (it : IntegerType) (e : Extents) :
    deduce sz (.ptrExtents et it e) = some ⟨et, ⟨it, e.static⟩, .right, .default⟩ := rfl

/-- The guide from a pointer and a mapping deduces
`mdspan<ElementType, typename MappingType::extents_type,
typename MappingType::layout_type>`. -/
theorem deduce_ptrMapping (sz : IntegerType) (et : CppType) (it : IntegerType) (m : LayoutMapping) :
    deduce sz (.ptrMapping et it m) = some ⟨et, ⟨it, m.ext.static⟩, m.layout, .default⟩ := rfl

/-- The guide from a data handle, a mapping and an accessor deduces
`mdspan<typename AccessorType::element_type, typename MappingType::extents_type,
typename MappingType::layout_type, AccessorType>`. -/
theorem deduce_handleMappingAccessor (sz : IntegerType) (et : CppType) (it : IntegerType)
    (m : LayoutMapping) (α : Type) :
    deduce sz (.handleMappingAccessor et it m α) =
      some ⟨et, ⟨it, m.ext.static⟩, m.layout, .given α⟩ := rfl

/-- Every deduced specialization not deduced from a mapping uses
`layout_right` (the default `LayoutPolicy`). -/
theorem deduce_layout_default {a : DeductionArg} {sz : IntegerType} {d : DeducedMdspan}
    (hm : ∀ et it m α, a ≠ DeductionArg.ptrMapping et it m ∧ a ≠ DeductionArg.handleMappingAccessor et it m α)
    (h : deduce sz a = some d) : d.layout = Layout.right := by
  match a with
  | .cArray et b =>
    rw [deduce_cArray] at h
    split at h
    · exact absurd h (by simp)
    · rw [← Option.some.inj h]
  | .pointer p =>
    rw [deduce_pointer] at h
    split at h
    · rw [← Option.some.inj h]
    · exact absurd h (by simp)
  | .ptrIntegrals et ints =>
    rw [deduce_ptrIntegrals] at h
    split at h
    · rw [← Option.some.inj h]
    · exact absurd h (by simp)
  | .ptrSpan et n => rw [deduce_ptrSpan] at h; rw [← Option.some.inj h]
  | .ptrArray et n => rw [deduce_ptrArray] at h; rw [← Option.some.inj h]
  | .ptrExtents et it e => rw [deduce_ptrExtents] at h; rw [← Option.some.inj h]
  | .ptrMapping et it m => exact absurd rfl (hm et it m PUnit).1
  | .handleMappingAccessor et it m α => exact absurd rfl (hm et it m α).2

/-- The guide from a pointer and a mapping deduces `typename
MappingType::layout_type`. -/
theorem deduce_ptrMapping_layout (sz : IntegerType) (et : CppType) (it : IntegerType) (m : LayoutMapping) :
    (deduce sz (.ptrMapping et it m)).map (fun d => (d.layout, d.extents.static))
      = some (m.layout, m.ext.static) := rfl

/-- The guide from a handle, a mapping and an accessor deduces `typename
MappingType::layout_type` and the `AccessorType` itself. -/
theorem deduce_handleMappingAccessor_result (sz : IntegerType) (et : CppType) (it : IntegerType)
    (m : LayoutMapping) (α : Type) :
    (deduce sz (.handleMappingAccessor et it m α)).map (fun d => (d.layout, d.accessor, d.element))
      = some (m.layout, .given α, et) := rfl

/-- The element type deduced by the last guide is `AccessorType::element_type`
and its accessor policy is that accessor: for the model's `AccessorPolicy α`
the element type is `α`. -/
theorem deduce_handleMappingAccessor_accessor (sz : IntegerType) (et : CppType) (it : IntegerType)
    (m : LayoutMapping) (acc : AccessorPolicy α) :
    (deduce sz (.handleMappingAccessor et it m (AccessorPolicy.element_type acc))).map
        (fun d => d.accessor) = some (.given α) := rfl

/-- The deduced `mdspan` of the last guide is the type of the object built
from the very arguments of the deduction by the
`(data_handle_type, mapping_type, accessor_type)` constructor. -/
theorem deduce_handleMappingAccessor_ctor (sz : IntegerType) (et : CppType) (it : IntegerType)
    (m : LayoutMapping) (acc : AccessorPolicy α) (p : Nat) :
    (deduce sz (.handleMappingAccessor et it m (AccessorPolicy.element_type acc))).map
        (fun d => (d.extents.static, d.layout, d.accessor))
      = some ((Mdspan.mkWithAccessor p m acc).extents.static, (Mdspan.mkWithAccessor p m acc).map.layout, .given α) := rfl

/-- Example ([mdspan.mdspan.overview], synopsis): `mdspan(p, 2, 0)` with
`p` an `int*` deduces `mdspan<int, extents<size_t, 2, dynamic_extent>>`. -/
example : (deduce ⟨64, false⟩ (.ptrIntegrals (.fundamental .int) [CanonicalIndex.cw 2, .dyn 0])).map
      (fun d => d.extents.static) = some [some 2, dynamic_extent] := rfl

/-- Example: `mdspan(p, 2)` with a constant wrapper exceeding `size_t` is
ill-formed. -/
example : (deduce ⟨8, false⟩ (.ptrIntegrals (.fundamental .int) [CanonicalIndex.cw 257])).isNone = true := by
  decide

/-- Example: `mdspan(p)` with `p` a `double*` deduces `mdspan<double, extents<size_t>>`. -/
example : deduce ⟨64, false⟩ (.pointer (.reference .rvalue (.mk {} (.pointer (QualType.unqual (.fundamental .double))))))
    = some ⟨.fundamental .double, ⟨⟨64, false⟩, []⟩, .right, .default⟩ := rfl

/-- Example: `mdspan(arr)` for `int arr[3]` deduces
`mdspan<int, extents<size_t, 3>>`. -/
example : deduce ⟨64, false⟩ (.cArray (.fundamental .int) (some 3))
    = some ⟨.fundamental .int, ⟨⟨64, false⟩, [some 3]⟩, .right, .default⟩ := by
  rw [deduce_cArray]
  simp [removeAllExtents, CppType.isArray, extent_v]

end CppStd.Containers.Part12
