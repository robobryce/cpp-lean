import CppStd.Containers.Part12.Mdspan

/-!
# `submdspan` ([mdspan.sub]): slice specifiers, canonicalization, the
`submdspan_mapping` specializations and the `submdspan` function template.
-/

namespace CppStd.Containers.Part12

/-! ## `submdspan` ([mdspan.sub.overview])

The `submdspan` facilities create a new `mdspan` viewing a subset of the
elements of an existing input `mdspan`; the subset is determined by the
`SliceSpecifier` arguments ([mdspan.sub.overview]/1). Slice specifiers are
modeled at two levels: `SliceSpecifier` is the (run-time) argument as passed
to `submdspan`, and `CanonicalSlice` is the result of canonicalization
([mdspan.sub.canonical]). A canonical index type ([mdspan.sub.overview]/3) is
either `IndexType` (modeled by `dyn`) or `constant_wrapper<v>` (modeled by
`cw`); the static-ness is recorded since it determines the static extents of
the result. -/

/-- A canonical `submdspan` index type for `IndexType`: either `IndexType`
(`dyn v`) or `constant_wrapper<v>` (`cw v`). -/
structure CanonicalIndex where
  /-- the value -/
  value : Nat
  /-- `some v` when the type is `constant_wrapper<v>` -/
  static : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-- `constant_wrapper<v>` -/
def CanonicalIndex.cw (v : Nat) : CanonicalIndex := ⟨v, some v⟩

/-- A runtime value of `IndexType`. -/
def CanonicalIndex.dyn (v : Nat) : CanonicalIndex := ⟨v, none⟩

@[simp] theorem CanonicalIndex.cw_value (v : Nat) : (CanonicalIndex.cw v).value = v := rfl
@[simp] theorem CanonicalIndex.cw_static (v : Nat) : (CanonicalIndex.cw v).static = some v := rfl
@[simp] theorem CanonicalIndex.dyn_value (v : Nat) : (CanonicalIndex.dyn v).value = v := rfl
@[simp] theorem CanonicalIndex.dyn_static (v : Nat) : (CanonicalIndex.dyn v).static = none := rfl

/-- `S` models `integral-constant-like` -/
def CanonicalIndex.isCW (c : CanonicalIndex) : Bool := c.static.isSome

theorem CanonicalIndex.cw_isCW (v : Nat) : (CanonicalIndex.cw v).isCW := rfl

theorem CanonicalIndex.dyn_not_isCW (v : Nat) : ¬ (CanonicalIndex.dyn v).isCW := by
  simp [CanonicalIndex.isCW]

/-- The run-time slice specifiers of `submdspan` ([mdspan.sub.overview]/2,
[mdspan.sub.range.slices]). `full` is `full_extent_t` (or convertible), `index`
is an integer or `constant_wrapper` (collapsing), `extent` is an
`extent_slice`, `range` is a `range_slice` (stride `none` denotes the default
`constant_wrapper<1>`), `pair` is a two-element structured binding and `other`
is a type that is none of the kinds usable by `submdspan_mapping`
([mdspan.sub.map.sliceable]/1, `invalid_slices`). -/
inductive SliceSpecifier where
  /-- `full_extent_t` -/
  | full : SliceSpecifier
  /-- an index (collapsing) -/
  | index (v : CanonicalIndex) : SliceSpecifier
  /-- `extent_slice{offset, extent, stride}` -/
  | extent (offset extent stride : CanonicalIndex) : SliceSpecifier
  /-- `range_slice{first, last, stride}` -/
  | range (first last : CanonicalIndex) (stride : Option CanonicalIndex) : SliceSpecifier
  /-- a two-element pair `[first, last]` -/
  | pair (first last : CanonicalIndex) : SliceSpecifier
  /-- any other type -/
  | other : SliceSpecifier
  deriving Repr, DecidableEq, Inhabited

/-- `is-extent-slice<T>` -/
def SliceSpecifier.isExtentSlice (s : SliceSpecifier) : Bool :=
  match s with
  | .extent _ _ _ => true
  | _ => false

/-- `is-range-slice<T>` -/
def SliceSpecifier.isRangeSlice (s : SliceSpecifier) : Bool :=
  match s with
  | .range _ _ _ => true
  | _ => false

/-- A slice specifier is a `submdspan` slice type for `IndexType`
([mdspan.sub.overview]/2) when at least one of the listed conditions holds;
in the model, every kind but `other` qualifies. -/
def SliceSpecifier.IsSliceType (s : SliceSpecifier) : Prop := s ≠ .other

/-- The canonical slice types ([mdspan.sub.overview]/4): `full_extent_t`, a
canonical index type, or an `extent_slice` of canonical index types. -/
inductive CanonicalSlice where
  /-- `full_extent_t` -/
  | full : CanonicalSlice
  /-- a canonical index type (collapsing) -/
  | index (v : CanonicalIndex) : CanonicalSlice
  /-- `extent_slice` of canonical index types -/
  | extent (offset extent stride : CanonicalIndex) : CanonicalSlice
  deriving Repr, DecidableEq, Inhabited

/-- A collapsing slice type ([mdspan.sub.overview]/5): neither `full_extent_t`
nor a specialization of `extent_slice`. -/
def CanonicalSlice.collapsing (s : CanonicalSlice) : Bool :=
  match s with
  | .index _ => true
  | _ => false

/-- A unit-stride slice type ([mdspan.sub.overview]/6). -/
def CanonicalSlice.IsUnitStride (s : CanonicalSlice) : Prop :=
  s = .full ∨ ∃ o e st, s = .extent o e st ∧ st.static = some 1

theorem CanonicalSlice.full_isUnitStride : CanonicalSlice.full.IsUnitStride := Or.inl rfl

/-- Decidable test for being a unit-stride slice type. -/
def CanonicalSlice.unitStride (s : CanonicalSlice) : Bool :=
  match s with
  | .full => true
  | .index _ => false
  | .extent _ _ st => st.static == some 1

theorem CanonicalSlice.unitStride_iff (s : CanonicalSlice) :
    s.unitStride = true ↔ s.IsUnitStride := by
  cases s with
  | full => simp [unitStride, IsUnitStride]
  | index v => simp [unitStride, IsUnitStride]
  | extent o e st =>
    simp only [unitStride, IsUnitStride, beq_iff_eq]
    constructor
    · intro h
      exact Or.inr ⟨o, e, st, rfl, h⟩
    · rintro (h | ⟨o', e', st', h1, h2⟩)
      · exact absurd h (by simp)
      · injection h1 with _ _ h3
        subst h3
        exact h2

/-! ### Slice ranges and validity ([mdspan.sub.overview]/7–/9) -/

/-- Canonicalization of an index-like value ([mdspan.sub.helpers],
`canonical-index`): a constant wrapper stays a constant wrapper, anything
else becomes a dynamic (`IndexType`) index. -/
def canonicalIndex (s : CanonicalIndex) : CanonicalIndex :=
  match s.static with
  | some v => .cw v
  | none => .dyn s.value

theorem canonicalIndex_cw (v : Nat) : canonicalIndex (.cw v) = .cw v := rfl
theorem canonicalIndex_dyn (v : Nat) : canonicalIndex (.dyn v) = .dyn v := rfl

/-- The exposition-only helper `canonical-range-slice(offset, span, stride)`
([mdspan.sub.helpers]): the extent is `1 + (span - 1) / stride` for a
nonempty span and zero otherwise, with a default unit stride. -/
def canonicalRangeSliceHelper (offset : CanonicalIndex) (span : CanonicalIndex)
    (stride : Option CanonicalIndex) : CanonicalSlice :=
  .extent offset
    (.dyn (if span.value = 0 then 0 else 1 + (span.value - 1) / (stride.getD (.dyn 1)).value))
    (stride.getD (.dyn 1))

/-- Canonicalization of a `range_slice` ([mdspan.sub.range.slices]): a
`range_slice{first, span, stride}` is a full slice when it starts at zero and
covers the whole extent `ext` with a static unit stride, and otherwise denotes
the extent slice produced by `canonical-range-slice`. -/
def canonicalRangeSlice (ext : Nat) (first span : CanonicalIndex) (stride : Option CanonicalIndex) :
    CanonicalSlice :=
  if first.value = 0 ∧ stride = some (.cw 1) ∧ span.value = ext then .full
  else canonicalRangeSliceHelper first span stride

theorem canonicalRangeSlice_full {ext first span} (h0 : first.value = 0) (h1 : span.value = ext) :
    canonicalRangeSlice ext first span (some (.cw 1)) = .full := by
  simp [canonicalRangeSlice, h0, h1]

theorem canonicalRangeSlice_not_full {ext first span stride} (h : ¬ (first.value = 0 ∧ stride = some (.cw 1) ∧ span.value = ext)) :
    canonicalRangeSlice ext first span stride = canonicalRangeSliceHelper first span stride := by
  simp [canonicalRangeSlice, h]

/-- Canonicalization of a single slice specifier with respect to the extent of
the dimension it applies to ([mdspan.sub.range.slices]). -/
def canonicalSlice (s : SliceSpecifier) (ext : Nat) : Option CanonicalSlice :=
  match s with
  | .full => some .full
  | .index v => some (.index v)
  | .extent o e st => some (.extent o e st)
  | .range first last stride =>
    some (canonicalRangeSlice ext first (.dyn (last.value + 1 - first.value)) stride)
  | .pair first last => some (canonicalRangeSlice ext first (.dyn (last.value + 1 - first.value)) none)
  | .other => none

/-- Canonicalization of a pack of slice specifiers, consuming the extents of
the dimensions they apply to. A pack is canonicalizable when every element
is a slice type ([mdspan.sub.overview]/4). -/
def canonicalSlices : List SliceSpecifier → List Nat → Option (List CanonicalSlice)
  | [], _ => some []
  | s :: ss, exts =>
    match canonicalSlice s (exts.head? |>.getD 0), canonicalSlices ss exts.tail with
    | some c, some cs => some (c :: cs)
    | _, _ => none

theorem canonicalSlice_isSome {s : SliceSpecifier} {ext : Nat} (h : s.IsSliceType) :
    (canonicalSlice s ext).isSome := by
  cases s <;> simp [canonicalSlice, SliceSpecifier.IsSliceType] at h ⊢

theorem canonicalSlice_other (ext : Nat) : canonicalSlice .other ext = none := rfl

/-- Every element of a canonicalizable pack is a slice type. -/
theorem canonicalSlices_isSliceType {raw : List SliceSpecifier} {exts : List Nat}
    {cs : List CanonicalSlice} (h : canonicalSlices raw exts = some cs) :
    ∀ s ∈ raw, s.IsSliceType := by
  induction raw generalizing exts cs with
  | nil => simp
  | cons s ss ih =>
    simp only [canonicalSlices] at h
    cases h1 : canonicalSlice s (exts.head? |>.getD 0) with
    | none => rw [h1] at h; simp at h
    | some c =>
      cases h2 : canonicalSlices ss exts.tail with
      | none => rw [h1, h2] at h; simp at h
      | some cs' =>
        rw [h1, h2] at h
        simp only [Option.some.injEq] at h
        subst h
        intro s' hs'
        rcases List.mem_cons.mp hs' with hs' | hs'
        · rw [hs']
          cases s <;> simp [canonicalSlice, SliceSpecifier.IsSliceType] at h1 ⊢
        · exact ih h2 s' hs'

/-- A pack containing a non-slice type has no canonical form. -/
theorem canonicalSlices_eq_none_of_other {raw : List SliceSpecifier} {exts : List Nat}
    (h : ∃ s ∈ raw, s = SliceSpecifier.other) : canonicalSlices raw exts = none := by
  induction raw generalizing exts with
  | nil => simp at h
  | cons s ss ih =>
    rcases h with ⟨s', hs', hother⟩
    rcases List.mem_cons.mp hs' with hs' | hs'
    · rw [hs'] at hother
      simp only [canonicalSlices, hother, canonicalSlice]
    · simp only [canonicalSlices]
      cases h1 : canonicalSlice s (exts.head? |>.getD 0) with
      | none => rfl
      | some c =>
        rw [show canonicalSlices ss exts.tail = none from ih ⟨s', hs', hother⟩]

/-- Every pack of slice types has a canonical form. -/
theorem canonicalSlices_isSome {raw : List SliceSpecifier} {exts : List Nat}
    (h : ∀ s ∈ raw, s.IsSliceType) : (canonicalSlices raw exts).isSome := by
  induction raw generalizing exts with
  | nil => rfl
  | cons s ss ih =>
    simp only [canonicalSlices]
    have h1 := canonicalSlice_isSome (ext := exts.head? |>.getD 0) (h s List.mem_cons_self)
    cases h1' : canonicalSlice s (exts.head? |>.getD 0) with
    | none => rw [h1'] at h1; simp at h1
    | some c =>
      have h2 := ih (exts := exts.tail) (fun s' hs' => h s' (List.mem_cons_of_mem s hs'))
      cases h2' : canonicalSlices ss exts.tail with
      | none => rw [h2'] at h2; simp at h2
      | some cs' => simp

/-- A pack is canonicalizable exactly when it is a pack of slice types. -/
theorem canonicalSlices_eq_none_iff {raw : List SliceSpecifier} {exts : List Nat} :
    canonicalSlices raw exts = none ↔ ∃ s ∈ raw, s = SliceSpecifier.other := by
  constructor
  · intro h
    rcases Classical.em (∃ s ∈ raw, s = SliceSpecifier.other) with hc | hc
    · exact hc
    · have hs : ∀ s ∈ raw, s.IsSliceType := fun s hs' hs'' => hc ⟨s, hs', hs''⟩
      have hs' := canonicalSlices_isSome (exts := exts) hs
      rw [h] at hs'
      simp at hs'
  · exact canonicalSlices_eq_none_of_other

/-- The canonical form of a pack has one slice per specifier. -/
theorem canonicalSlices_length {raw : List SliceSpecifier} {exts : List Nat}
    {cs : List CanonicalSlice} (h : canonicalSlices raw exts = some cs) : cs.length = raw.length := by
  induction raw generalizing exts cs with
  | nil => simp only [canonicalSlices, Option.some.injEq] at h; subst h; rfl
  | cons s ss ih =>
    simp only [canonicalSlices] at h
    cases h1 : canonicalSlice s (exts.head? |>.getD 0) with
    | none => rw [h1] at h; simp at h
    | some c =>
      cases h2 : canonicalSlices ss exts.tail with
      | none => rw [h1, h2] at h; simp at h
      | some cs' =>
        rw [h1, h2] at h
        simp only [Option.some.injEq] at h
        subst h
        simp [ih h2]

/-- The `submdspan` slice range of `s` for the `k`th extent of `e`
([mdspan.sub.overview]/7), as a pair `(lower, upper)`. -/
def sliceRange (ext : Nat) (s : CanonicalSlice) : Nat × Nat :=
  match s with
  | .full => (0, ext)
  | .index v => (v.value, v.value + 1)
  | .extent o e st =>
    if e.value = 0 then (o.value, o.value) else (o.value, o.value + 1 + (e.value - 1) * st.value)

theorem sliceRange_full (ext : Nat) : sliceRange ext .full = (0, ext) := rfl

/-- The canonical constant `o` of a slice type ([mdspan.sub.overview]/8). -/
def sliceTypeOffset (s : CanonicalSlice) : Nat :=
  match s with
  | .extent o _ _ => o.static.getD 0
  | _ => 0

/-- The canonical constant `e` of a slice type ([mdspan.sub.overview]/8). -/
def sliceTypeExtent (s : CanonicalSlice) : Nat :=
  match s with
  | .extent _ e _ => e.static.getD 0
  | _ => 0

/-- The canonical constant `t` of a slice type ([mdspan.sub.overview]/8). -/
def sliceTypeStride (s : CanonicalSlice) : Nat :=
  match s with
  | .extent _ _ st => st.static.getD 1
  | _ => 1

/-- A valid `submdspan` slice type for the `k`th extent of `E`
([mdspan.sub.overview]/8), with `x` the static extent (`none` is
`dynamic_extent`). -/
def ValidSliceType (x : Option Nat) (s : CanonicalSlice) : Prop :=
  x.isNone ∨ (match s with
    | .extent _ _ _ =>
      sliceTypeOffset s ≤ x.getD 0 ∧ sliceTypeExtent s ≤ x.getD 0 ∧
        (1 < sliceTypeExtent s → 0 < sliceTypeStride s) ∧
        (0 < sliceTypeExtent s →
          sliceTypeOffset s + 1 + (sliceTypeExtent s - 1) * sliceTypeStride s ≤ x.getD 0)
    | .index v => v.value < x.getD 0
    | .full => True)

/-- A valid `submdspan` slice for the `k`th extent of `e`
([mdspan.sub.overview]/9): a valid slice type whose range is contained in
the `k`th interval, with a nonnegative extent and a positive stride unless
the extent is below two. -/
def ValidSlice (e : Extents) (k : Nat) (s : CanonicalSlice) : Prop :=
  ValidSliceType (e.staticExtent k) s ∧
    (let r := sliceRange (e.extent k) s; r.1 ≤ r.2 ∧ r.2 ≤ e.extent k) ∧
    (match s with
    | .extent _ e' st' => 0 ≤ e'.value ∧ (e'.value < 2 ∨ 0 < st'.value)
    | _ => True)

/-! ### `submdspan_mapping_result` ([mdspan.sub.map.result]) -/

/-- `submdspan_mapping_result<LayoutMapping>` ([mdspan.sub.map.result]/2) -/
structure SubmdspanMappingResult where
  /-- `mapping` -/
  mapping : LayoutMapping
  /-- `offset` -/
  offset : Nat
  deriving Repr, Inhabited

/-- `LayoutMapping` shall meet the layout mapping requirements
([mdspan.sub.map.result]/3). -/
def SubmdspanMappingResult.OK (r : SubmdspanMappingResult) : Prop :=
  r.mapping.MeetsLayoutMappingReqs r.mapping.obs

/-! ### Exposition-only helpers ([mdspan.sub.helpers]) -/

/-- `MAP_RANK(p, i)`: the number of elements `p...[j]` for `0 ≤ j < i` whose
types are not collapsing slice types ([mdspan.sub.helpers]/1). -/
def mapRank (slices : List CanonicalSlice) (i : Nat) : Nat :=
  ((slices.take i).filter (fun s => !s.collapsing)).length

theorem mapRank_zero (slices : List CanonicalSlice) : mapRank slices 0 = 0 := rfl

theorem mapRank_length (slices : List CanonicalSlice) :
    mapRank slices slices.length = (slices.filter (fun s => !s.collapsing)).length := by
  simp [mapRank, List.take_length]

/-- The rank indices `k` for which `slices...[k]` is not a collapsing slice
type, paired with the slice. -/
def nonCollapsing : List CanonicalSlice → List (Nat × CanonicalSlice)
  | [] => []
  | s :: ss =>
    let rest := (nonCollapsing ss).map (fun p => (p.1 + 1, p.2))
    if s.collapsing then rest else (0, s) :: rest

theorem length_nonCollapsing (slices : List CanonicalSlice) :
    (nonCollapsing slices).length = (slices.filter (fun s => !s.collapsing)).length := by
  induction slices with
  | nil => rfl
  | cons s ss ih =>
    simp only [nonCollapsing, List.filter_cons]
    cases hb : s.collapsing with
    | true => simp; exact ih
    | false => simp [ih]

/-- The number of non-collapsing slices is `MAP_RANK(slices, rank)`. -/
theorem length_nonCollapsing_rank (slices : List CanonicalSlice) :
    (nonCollapsing slices).length = mapRank slices slices.length := by
  rw [mapRank_length, length_nonCollapsing]

/-! ### `subextents` ([mdspan.sub.extents]) -/

/-- The static extent of the result for a non-collapsing slice
([mdspan.sub.extents]/4). -/
def subStatic (src : Extents) (k : Nat) (s : CanonicalSlice) : StaticExtent :=
  match s with
  | .full => src.static[k]!
  | .extent _ e _ => if e.static.isSome then e.static else none
  | .index _ => none

/-- The extent of the result for a non-collapsing slice
([mdspan.sub.extents]/5). -/
def subExtent (src : Extents) (k : Nat) (s : CanonicalSlice) : Nat :=
  match s with
  | .full => src.extent k
  | .extent _ e _ => e.value
  | .index _ => 0

/-- `subextents(src, slices...)` ([mdspan.sub.extents]): `SubExtents::rank()`
is `MAP_RANK(slices, rank)`; the `k`th non-collapsing slice contributes the
static extent of `src` for `full_extent_t`, the static extent value of an
`extent_slice` with a static extent type, and `dynamic_extent` otherwise,
and the extent `s.extent` for an `extent_slice`, or the length of the slice
range otherwise. -/
def subExtents (src : Extents) (slices : List CanonicalSlice) : Extents :=
  let pairs := nonCollapsing slices
  ⟨pairs.map (fun p => subStatic src p.1 p.2),
    (pairs.filter (fun p => (subStatic src p.1 p.2).isNone)).map (fun p => subExtent src p.1 p.2)⟩

/-- `SubExtents::rank()` equals `MAP_RANK(slices, Extents::rank())`
([mdspan.sub.extents]/4). -/
theorem subExtents_rank (src : Extents) (slices : List CanonicalSlice) :
    (subExtents src slices).rank = mapRank slices slices.length := by
  simp [subExtents, Extents.rank, length_nonCollapsing_rank]

theorem length_filter_map_isNone {β : Type} (f : β → StaticExtent) (g : β → Nat) (l : List β) :
    ((l.filter (fun p => (f p).isNone)).map g).length = ((l.map f).filter (·.isNone)).length := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : (f p).isNone = true
    · simp only [h, List.filter_cons, List.map_cons, List.length_cons, ite_true, ih]
    · simp only [h, List.filter_cons, List.map_cons, Bool.false_eq_true, ite_false, ih]

theorem subExtents_valid (src : Extents) (slices : List CanonicalSlice) :
    (subExtents src slices).Valid := by
  simp only [Extents.Valid, Extents.rankDynamic, subExtents]
  exact length_filter_map_isNone _ _ _

/-- The dynamic extent values of the result are the sub-extents of the
non-collapsing slices with a dynamic static extent. -/
theorem subExtents_dynamic (src : Extents) (slices : List CanonicalSlice) :
    (subExtents src slices).dynamic =
      ((nonCollapsing slices).filter (fun p => (subStatic src p.1 p.2).isNone)).map
        (fun p => subExtent src p.1 p.2) := rfl

/-! ### Common definitions for `submdspan_mapping` ([mdspan.sub.map.common]) -/

/-- The stride of the result for a non-collapsing slice: `stride(k) * s.stride`
for an `extent_slice` with `s.extent > 1`, otherwise `stride(k)`
([mdspan.sub.map.common]/5). -/
def strideFactor (s : CanonicalSlice) : Nat :=
  match s with
  | .extent _ e st => if 1 < e.value then match st.static with | some v => v | none => st.value else 1
  | _ => 1

/-- `sub_strides` -/
def subStrides (m : LayoutMapping) (slices : List CanonicalSlice) : List Nat :=
  (nonCollapsing slices).map (fun p => m.stride p.1 * strideFactor p.2)

/-- `ls`: the lower bound of the slice range of `slices...[ρ]` for extent `ρ`
([mdspan.sub.map.common]/6). -/
def lowerBounds (m : LayoutMapping) (slices : List CanonicalSlice) : List Nat :=
  (List.range m.ext.rank).map (fun k => (sliceRange (m.ext.extent k) slices[k]!).1)

/-- `offset` ([mdspan.sub.map.common]/7): `required_span_size()` if some
lower bound equals the extent, otherwise `operator()(ls...)`. -/
def submdspanOffset (m : LayoutMapping) (slices : List CanonicalSlice) : Nat :=
  if ((lowerBounds m slices).zip m.ext.extents).any (fun p => p.1 = p.2) then
    m.requiredSpanSize
  else
    m.call (lowerBounds m slices)

/-- `slices...[k]`, and `full_extent_t` when out of range. -/
def sliceAt (slices : List CanonicalSlice) (k : Nat) : CanonicalSlice :=
  slices[k]?.getD .full

/-- Every slice in the positions `a ≤ k < b` denotes `full_extent_t`. -/
def allFullRange (slices : List CanonicalSlice) (a b : Nat) : Bool :=
  (List.range' a (b - a)).all (fun k => (sliceAt slices k) == .full)

theorem allFullRange_iff (slices : List CanonicalSlice) (a b : Nat) :
    allFullRange slices a b = true ↔ ∀ k, a ≤ k → k < b → sliceAt slices k = .full := by
  unfold allFullRange
  rw [List.all_eq_true]
  constructor
  · intro h k hk1 hk2
    have := h k (List.mem_range'.mpr ⟨k - a, by omega, by omega⟩)
    simpa using this
  · intro h k hk
    simp only [beq_iff_eq]
    obtain ⟨i, hi, hk'⟩ := List.mem_range'.mp hk
    exact h k (by omega) (by omega)

/-- The smallest `p ≥ start` for which `slices...[p]` is a unit-stride slice
type; `length` when there is none (for `start ≤ length`). -/
def smallestUnitStrideFrom : List CanonicalSlice → Nat → Nat
  | [], _ => 0
  | s :: ss, 0 => if s.unitStride then 0 else 1 + smallestUnitStrideFrom ss 0
  | _ :: ss, p + 1 => 1 + smallestUnitStrideFrom ss p

/-- The largest `p < bound` for which `slices...[p]` is a unit-stride slice
type; `bound` when there is none. -/
def largestUnitStrideBelow (slices : List CanonicalSlice) (bound : Nat) : Nat :=
  (List.filter (fun p => (sliceAt slices p).unitStride) (List.range bound)).getLast?.getD bound

/-- The product of the static extents at the positions `ks`; `dynamic_extent`
(`none`) when any of them is `dynamic_extent`. -/
def staticProduct (e : Extents) (ks : List Nat) : Option Nat :=
  if ks.any (fun k => (e.staticExtent k).isNone) then none
  else some (ks.foldr (fun k acc => (e.staticExtent k).getD 0 * acc) 1)

/-- `S_static` for the padded layouts: `dynamic_extent` if the static padding
stride is `dynamic_extent` or some static extent is; otherwise the product of
the padding stride and the static extents. -/
def staticProductPad (pad : Option Nat) (e : Extents) (ks : List Nat) : Option Nat :=
  if pad.isNone then none else (staticProduct e ks).map (fun v => pad.getD 0 * v)

/-! ### Specializations of `submdspan_mapping` ([mdspan.sub.map]) -/

/-- The `layout_left` specialization ([mdspan.sub.map.left]). -/
def submdspanMappingLeft (m : LayoutMapping) (slices : List CanonicalSlice) : SubmdspanMappingResult :=
  let subExt := subExtents m.ext slices
  let subrank := subExt.rank
  let offset := submdspanOffset m slices
  if m.ext.rank = 0 then ⟨m, 0⟩
  else if subrank = 0 then ⟨layoutLeftMapping subExt, offset⟩
  else if allFullRange slices 0 (subrank - 1) = true ∧ (sliceAt slices (subrank - 1)).unitStride = true then
    ⟨layoutLeftMapping subExt, offset⟩
  else
    let p := smallestUnitStrideFrom slices 1
    let u := p - 1
    if p < slices.length ∧ (sliceAt slices 0).unitStride = true ∧
        allFullRange slices (u + 1) (u + subrank - 1) = true ∧ u + subrank - 1 < slices.length ∧
        (sliceAt slices (u + subrank - 1)).unitStride = true then
      ⟨layoutLeftPaddedMappingWithStride (staticProduct m.ext (List.range (u + 1))) subExt (m.stride (u + 1)), offset⟩
    else
      ⟨layoutStrideMapping subExt (subStrides m slices), offset⟩

/-- The `layout_right` specialization ([mdspan.sub.map.right]). -/
def submdspanMappingRight (m : LayoutMapping) (slices : List CanonicalSlice) : SubmdspanMappingResult :=
  let rank := m.ext.rank
  let subExt := subExtents m.ext slices
  let subrank := subExt.rank
  let offset := submdspanOffset m slices
  if rank = 0 then ⟨m, 0⟩
  else if subrank = 0 then ⟨layoutRightMapping subExt, offset⟩
  else if allFullRange slices (rank - subrank + 1) rank = true ∧ (sliceAt slices (rank - subrank)).unitStride = true then
    ⟨layoutRightMapping subExt, offset⟩
  else
    let p := largestUnitStrideBelow slices (rank - 1)
    let u := rank - 2 - p
    if p < rank - 1 ∧ (sliceAt slices (rank - 1)).unitStride = true ∧
        allFullRange slices (rank - subrank - u + 1) (rank - u - 1) = true ∧ rank - subrank - u < rank ∧
        (sliceAt slices (rank - subrank - u)).unitStride = true then
      ⟨layoutRightPaddedMappingWithStride (staticProduct m.ext (List.range' (rank - u - 1) (u + 1))) subExt
        (m.stride (rank - u - 2)), offset⟩
    else
      ⟨layoutStrideMapping subExt (subStrides m slices), offset⟩

/-- The `layout_stride` specialization ([mdspan.sub.map.stride]). -/
def submdspanMappingStride (m : LayoutMapping) (slices : List CanonicalSlice) : SubmdspanMappingResult :=
  if m.ext.rank = 0 then ⟨m, 0⟩
  else ⟨layoutStrideMapping (subExtents m.ext slices) (subStrides m slices), submdspanOffset m slices⟩

/-- The `layout_left_padded` specialization ([mdspan.sub.map.leftpad]). -/
def submdspanMappingLeftPadded (pad : Option Nat) (m : LayoutMapping) (slices : List CanonicalSlice) :
    SubmdspanMappingResult :=
  let subExt := subExtents m.ext slices
  let subrank := subExt.rank
  let offset := submdspanOffset m slices
  if m.ext.rank = 0 then ⟨m, 0⟩
  else if m.ext.rank = 1 ∨ subrank = 0 then ⟨layoutLeftMapping subExt, offset⟩
  else if subrank = 1 ∧ (sliceAt slices 0).unitStride = true then ⟨layoutLeftMapping subExt, offset⟩
  else
    let p := smallestUnitStrideFrom slices 1
    let u := p - 1
    if p < slices.length ∧ (sliceAt slices 0).unitStride = true ∧
        allFullRange slices (u + 1) (u + subrank - 1) = true ∧ u + subrank - 1 < slices.length ∧
        (sliceAt slices (u + subrank - 1)).unitStride = true then
      ⟨layoutLeftPaddedMappingWithStride (staticProductPad pad m.ext (List.range' 1 (u + 1))) subExt
        (m.stride (u + 1)), offset⟩
    else
      ⟨layoutStrideMapping subExt (subStrides m slices), offset⟩

/-- The `layout_right_padded` specialization ([mdspan.sub.map.rightpad]). -/
def submdspanMappingRightPadded (pad : Option Nat) (m : LayoutMapping) (slices : List CanonicalSlice) :
    SubmdspanMappingResult :=
  let rank := m.ext.rank
  let subExt := subExtents m.ext slices
  let subrank := subExt.rank
  let offset := submdspanOffset m slices
  if rank = 0 then ⟨m, 0⟩
  else if rank = 1 ∨ subrank = 0 then ⟨layoutRightMapping subExt, offset⟩
  else if subrank = 1 ∧ (sliceAt slices (rank - 1)).unitStride = true then ⟨layoutRightMapping subExt, offset⟩
  else
    let p := largestUnitStrideBelow slices (rank - 1)
    let u := rank - 2 - p
    if p < rank - 1 ∧ (sliceAt slices (rank - 1)).unitStride = true ∧
        allFullRange slices (rank - subrank - u + 1) (rank - u - 1) = true ∧ rank - subrank - u < rank ∧
        (sliceAt slices (rank - subrank - u)).unitStride = true then
      ⟨layoutRightPaddedMappingWithStride (staticProductPad pad m.ext (List.range' (rank - u - 1) (u + 1))) subExt
        (m.stride (rank - u - 2)), offset⟩
    else
      ⟨layoutStrideMapping subExt (subStrides m slices), offset⟩

/-- `submdspan_mapping(m, slices...)`: the exposition-only
`submdspan-mapping-impl` of the layout policy of `m`
([mdspan.sub.map.sliceable]/2, [mdspan.sub.map.common]). -/
def submdspanMapping (m : LayoutMapping) (slices : List CanonicalSlice) : SubmdspanMappingResult :=
  match m.layout with
  | .left => submdspanMappingLeft m slices
  | .right => submdspanMappingRight m slices
  | .stride => submdspanMappingStride m slices
  | .leftPadded pad => submdspanMappingLeftPadded pad m slices
  | .rightPadded pad => submdspanMappingRightPadded pad m slices

/-! ### Sliceable layout mapping requirements ([mdspan.sub.map.sliceable]) -/

/-- The strides of the result, by recursion over the slices and the strides of
`m` ([mdspan.sub.map.common]/5). -/
def subStridesOf : List Nat → List CanonicalSlice → List Nat
  | _, [] => []
  | [], _ :: _ => []
  | a :: st, s :: ss => if s.collapsing then subStridesOf st ss else (a * strideFactor s) :: subStridesOf st ss

/-- The offset of the sub-mapping plus the source offset of the lower bounds,
by recursion over the slices paired with the source strides. -/
def dotSkip (i : List Nat) : List (CanonicalSlice × Nat) → Nat
  | [] => 0
  | (s, a) :: rest =>
    if s.collapsing then dotSkip i rest
    else (i.headD 0) * (a * strideFactor s) + dotSkip i.tail rest

/-- The integer pack `j` of [mdspan.sub.map.sliceable]/3: `j...[ρ]` is the
lower bound of the slice range of `slices...[ρ]` plus, for a non-collapsing
slice, `i...[MAP_RANK(slices, ρ)]`, and zero for a collapsing slice. -/
def jList : List CanonicalSlice → List Nat → List Nat → List Nat
  | [], _, _ => []
  | _ :: _, [], _ => []
  | s :: ss, l :: lowers, i =>
    (l + if s.collapsing then 0 else i.headD 0) :: jList ss lowers (if s.collapsing then i else i.tail)

theorem jList_cons (s : CanonicalSlice) (ss : List CanonicalSlice) (l : Nat) (lowers i : List Nat) :
    jList (s :: ss) (l :: lowers) i =
      (l + if s.collapsing then 0 else i.headD 0) ::
        jList ss lowers (if s.collapsing then i else i.tail) := by
  rw [jList]

theorem jList_cons_collapsing {s : CanonicalSlice} (h : s.collapsing = true) (ss : List CanonicalSlice) (l : Nat)
    (lowers i : List Nat) : jList (s :: ss) (l :: lowers) i = l :: jList ss lowers i := by
  rw [jList_cons]
  simp only [h, ite_true, Nat.add_zero]

theorem jList_cons_not_collapsing {s : CanonicalSlice} (h : s.collapsing = false) (ss : List CanonicalSlice)
    (l : Nat) (lowers i : List Nat) :
    jList (s :: ss) (l :: lowers) i = (l + i.headD 0) :: jList ss lowers i.tail := by
  rw [jList_cons]
  simp only [h, Bool.false_eq_true, ite_false]

theorem jList_length (slices : List CanonicalSlice) (lowers i : List Nat) (h : lowers.length = slices.length) :
    (jList slices lowers i).length = slices.length := by
  induction slices generalizing lowers i with
  | nil => rw [jList]; simp
  | cons s ss ih =>
    cases lowers with
    | nil => simp at h
    | cons l ls =>
      simp only [List.length_cons] at h
      rw [jList_cons, List.length_cons, ih ls (if s.collapsing then i else i.tail) (by omega)]
      simp only [List.length_cons]

theorem getElem!_cons_succ' (i : List Nat) (m : Nat) : i[1 + m]! = i.tail[m]! := by
  cases i with
  | nil => rfl
  | cons b t => rw [Nat.add_comm, List.getElem!_cons_succ]; rfl

theorem dot_head_tail (i : List Nat) (x : Nat) (xs : List Nat) :
    dot i (x :: xs) = (i.headD 0) * x + dot i.tail xs := by
  cases i with
  | nil => simp [dot]
  | cons b i' => rfl

/-- A unit-stride slice contributes a factor of one. -/
theorem strideFactor_unitStride {s : CanonicalSlice} (h : s.IsUnitStride) : strideFactor s = 1 := by
  cases s with
  | full => rfl
  | index v => simp [CanonicalSlice.IsUnitStride] at h
  | extent o e st =>
    simp only [CanonicalSlice.IsUnitStride] at h
    rcases h with h' | ⟨o', e', st', h1, h2⟩
    · exact absurd h' (by simp)
    · rw [h1]
      simp only [strideFactor]
      split
      · simp [h2]
      · rfl

/-- `subStridesOf` in terms of `nonCollapsing`, when the strides cover the
slices. -/
theorem subStridesOf_eq (slices : List CanonicalSlice) (st : List Nat) (h : slices.length ≤ st.length) :
    subStridesOf st slices = (nonCollapsing slices).map (fun p => st[p.1]?.getD 0 * strideFactor p.2) := by
  induction slices generalizing st with
  | nil => cases st <;> rfl
  | cons s ss ih =>
    cases st with
    | nil => simp at h
    | cons a st' =>
      simp only [List.length_cons] at h
      have hmap : (((nonCollapsing ss).map (fun p => (p.1 + 1, p.2))).map
          (fun p : Nat × CanonicalSlice => (a :: st')[p.1]?.getD 0 * strideFactor p.2)) =
          (nonCollapsing ss).map (fun p => st'[p.1]?.getD 0 * strideFactor p.2) := by
        rw [List.map_map]
        exact List.map_congr_left (fun p _ => by rw [Function.comp_apply, List.getElem?_cons_succ])
      simp only [subStridesOf]
      cases hb : s.collapsing with
      | true =>
        simp only [ite_true, ih (st := st') (by omega)]
        simp only [nonCollapsing, hb, ite_true, hmap]
      | false =>
        simp only [ih (st := st') (by omega)]
        simp only [nonCollapsing, hb, Bool.false_eq_true, ite_false, List.map_cons, List.getElem?_cons_zero,
          Option.getD_some, hmap]

theorem subStrides_eq (m : LayoutMapping) (slices : List CanonicalSlice)
    (h : slices.length ≤ m.strides.length) :
    subStrides m slices = subStridesOf m.strides slices := by
  rw [subStrides, subStridesOf_eq slices (st := m.strides) h]
  rfl

/-- The dot product with an empty list of strides is zero. -/
theorem dot_nil_strides (i : List Nat) : dot i [] = 0 := by
  cases i <;> rfl

theorem subStridesOf_nil (st : List Nat) : subStridesOf st [] = [] := by
  cases st <;> rfl

theorem zip_nil_left (l : List Nat) : List.zip ([] : List CanonicalSlice) l = [] := by
  cases l <;> rfl

/-- The dot product with the sub-strides skips the collapsing slices. -/
theorem dot_subStridesOf (st : List Nat) (slices : List CanonicalSlice) (i : List Nat) :
    dot i (subStridesOf st slices) = dotSkip i (List.zip slices st) := by
  induction slices generalizing st i with
  | nil => rw [subStridesOf_nil, zip_nil_left, dot_nil_strides]; rfl
  | cons s ss ih =>
    cases st with
    | nil => simp only [subStridesOf, List.zip_nil_right, dot_nil_strides]; rfl
    | cons a st' =>
      simp only [subStridesOf, dotSkip, List.zip_cons_cons]
      cases hb : s.collapsing with
      | true => rw [ite_eq_left_of_eq_true _ _ (by simp), ih]; simp
      | false => rw [ite_eq_right_of_eq_false _ _ (by simp), dot_head_tail, ih]; simp

/-- The index pack of a sub-mapping, together with the offsets of the lower
bounds, reproduces the source offsets ([mdspan.sub.map.sliceable]/3) when
every non-collapsing slice is a unit-stride slice type. -/
theorem dotSkip_add_lowerBounds {slices : List CanonicalSlice}
    (H : ∀ k < slices.length, ¬ (sliceAt slices k).collapsing = true → (sliceAt slices k).IsUnitStride)
    (lowers st : List Nat) (h : lowers.length = slices.length) (i : List Nat) :
    dotSkip i (List.zip slices st) + dot lowers st = dot (jList slices lowers i) st := by
  induction slices generalizing lowers st i with
  | nil =>
    have hl : lowers = [] := List.eq_nil_of_length_eq_zero h
    subst hl
    cases st <;> (simp only [zip_nil_left, dot_nil_strides]; rfl)
  | cons s ss ih =>
    cases lowers with
    | nil => simp at h
    | cons l ls =>
      simp only [List.length_cons] at h
      cases st with
      | nil => rfl
      | cons a st' =>
        have H' : ∀ k < ss.length, ¬ (sliceAt ss k).collapsing = true → (sliceAt ss k).IsUnitStride := by
          intro k hk h'
          refine H (k + 1) (by simp [hk]) ?_
          rw [sliceAt, List.getElem?_cons_succ]
          exact h'
        rw [List.zip_cons_cons]
        show dotSkip i ((s, a) :: List.zip ss st') + (l * a + dot ls st') = _
        simp only [dotSkip]
        cases hb : s.collapsing with
        | true =>
          rw [jList_cons_collapsing hb]
          have e := ih H' ls st' (by simpa using h) i
          simp only [dot_cons, ite_true]
          omega
        | false =>
          have hc : ¬ s.collapsing = true := by rw [hb]; simp
          have hu : s.IsUnitStride := H 0 (by simp) hc
          rw [ite_eq_right_of_eq_false _ _ (by simp), strideFactor_unitStride hu, jList_cons_not_collapsing hb]
          have e := ih H' ls st' (by simpa using h) i.tail
          simp only [dot_cons]
          rw [Nat.mul_one, Nat.add_mul]
          omega

/-- The sliceable layout mapping requirements ([mdspan.sub.map.sliceable]/3). -/
structure MeetsSliceableMappingReqs (m : LayoutMapping) : Prop where
  /-- `M` meets the layout mapping requirements. -/
  layoutReqs : m.MeetsLayoutMappingReqs m.obs
  /-- `submdspan_mapping(m, invalid_slices...)` is ill-formed: a pack that is
  not a pack of slice types has no canonical form. -/
  invalid : ∀ raw : List SliceSpecifier, (∃ s ∈ raw, s = SliceSpecifier.other) → canonicalSlices raw m.ext.extents = none
  /-- `SM` meets the layout mapping requirements. -/
  resultReqs : ∀ slices : List CanonicalSlice, (submdspanMapping m slices).OK
  /-- `SM::extents_type::rank()` equals `MAP_RANK(slices, M_rank)`. -/
  resultRank : ∀ slices : List CanonicalSlice,
    (submdspanMapping m slices).mapping.ext.rank = mapRank slices m.ext.rank
  /-- `smr.mapping.extents() == subextents(m.extents(), slices...)`. -/
  resultExtents : ∀ slices : List CanonicalSlice,
    (submdspanMapping m slices).mapping.ext = subExtents m.ext slices
  /-- For every multidimensional index `i` of the result, `smr.mapping(i...) +
  smr.offset == m(j...)` for the pack `j` of [mdspan.sub.map.sliceable]/3. -/
  offsetEq : ∀ slices : List CanonicalSlice, slices.length = m.ext.rank →
    ((lowerBounds m slices).zip m.ext.extents).any (fun p => p.1 = p.2) = false →
    ∀ i : List Nat, (submdspanMapping m slices).mapping.ext.IsIndexIn i →
      (submdspanMapping m slices).mapping.call i + (submdspanMapping m slices).offset =
        m.call (jList slices (lowerBounds m slices) i)

/-- `sliceable-mapping` ([mdspan.sub.map.sliceable]/4): `submdspan_mapping(lm,
fe...)` is well-formed and has result type a specialization of
`submdspan_mapping_result`; in the model this holds for every mapping. -/
def SliceableMapping (m : LayoutMapping) : Prop := Nonempty (MeetsSliceableMappingReqs m)

/-! ### Common requirements of the `submdspan_mapping` specializations ([mdspan.sub.map.common]) -/

/-- The constraints of every `submdspan_mapping` overload
([mdspan.sub.map.common]/2): the pack has one slice per rank. -/
def SubmdspanMappingConstraints (m : LayoutMapping) (slices : List CanonicalSlice) : Prop :=
  slices.length = m.ext.rank

/-- The mandates of every `submdspan_mapping` overload
([mdspan.sub.map.common]/3): each slice is a valid slice type for its
dimension. -/
def SubmdspanMappingMandates (m : LayoutMapping) (slices : List CanonicalSlice) : Prop :=
  ∀ k < m.ext.rank, ValidSliceType (m.ext.staticExtent k) (sliceAt slices k)

/-- The (soft) preconditions of every `submdspan_mapping` overload
([mdspan.sub.map.common]/4): each slice is a valid slice for its dimension. -/
def SubmdspanMappingExpects (m : LayoutMapping) (slices : List CanonicalSlice) : Prop :=
  ∀ k < m.ext.rank, ValidSlice m.ext k (sliceAt slices k)

/-- The pack `ls` of [mdspan.sub.map.common]/7: the lower bound of the slice
range of each slice. -/
theorem lowerBounds_spec (m : LayoutMapping) (slices : List CanonicalSlice) {k : Nat} (hk : k < m.ext.rank) :
    (lowerBounds m slices)[k]! = (sliceRange (m.ext.extent k) (sliceAt slices k)).1 := by
  rw [lowerBounds]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp [hk]),
    Option.map_some, List.getElem_range, Option.getD_some, List.getElem!_eq_getElem?_getD, sliceAt]
  rfl

/-- `submdspan(src, slices...)` for an already canonicalized pack of slices:
the data handle is offset by `sub_map_result.offset` and the mapping is
`sub_map_result.mapping` ([mdspan.sub.sub]/7). -/
def submdspanWith (src : Mdspan α) (slices : List CanonicalSlice) : Mdspan α :=
  let r := submdspanMapping src.map slices
  { acc := src.acc, map := r.mapping, ptr := src.acc.offset src.ptr r.offset }

/-- The constraints of `submdspan` ([mdspan.sub.sub]/5): the pack has one
slice per rank, and the mapping models `sliceable-mapping`. -/
def SubmdspanConstraints (src : Mdspan α) (raw : List SliceSpecifier) : Prop :=
  raw.length = Mdspan.rank src ∧ SliceableMapping src.map

/-- The mandates of `submdspan` ([mdspan.sub.sub]/6): every specifier is a
slice type whose canonical form is a valid slice type for its dimension. -/
def SubmdspanMandates (src : Mdspan α) (raw : List SliceSpecifier) : Prop :=
  (∀ s ∈ raw, s.IsSliceType) ∧
    ∀ k < raw.length, ValidSliceType (src.map.ext.staticExtent k)
      (Option.getD (canonicalSlice (raw[k]!) (src.map.ext.extent k)) CanonicalSlice.full)

/-- The (soft) preconditions of `submdspan` ([mdspan.sub.sub]/7): each
canonical slice is a valid slice for its extent. -/
def SubmdspanExpects (src : Mdspan α) (slices : List CanonicalSlice) : Prop :=
  ∀ k < slices.length, ValidSlice (src.map.ext) k (sliceAt slices k)

/-- `submdspan(src, raw_slices...)` ([mdspan.sub.sub]/1): the canonical form
of the raw pack is computed by `canonical_slices` and passed to
`submdspanWith`. A pack that is not a pack of slice types has no canonical
form and yields `src` itself (the call is ill-formed). -/
def submdspan (src : Mdspan α) (raw : List SliceSpecifier) (_h : raw.length = Mdspan.rank src) : Mdspan α :=
  match _hc : canonicalSlices raw src.map.ext.extents with
  | some slices => submdspanWith src slices
  | none => src

/-- The defining equation of `submdspan` for a canonicalizable pack. -/
theorem submdspan_eq (src : Mdspan α) (raw : List SliceSpecifier) (slices : List CanonicalSlice)
    (h : raw.length = Mdspan.rank src) (hc : canonicalSlices raw src.map.ext.extents = some slices) :
    submdspan src raw h = submdspanWith src slices := by
  unfold submdspan
  split
  · rename_i hsome
    rw [hc] at hsome
    injection hsome with h
    subst h
    rfl
  · rename_i hnone
    exact absurd hnone (by rw [hc]; simp)

/-- Effects of `submdspan` ([mdspan.sub.sub]/7): the mapping is that of the
`submdspan_mapping` result and the data handle is the source handle offset by
the result offset. -/
theorem submdspanWith_data_handle (src : Mdspan α) (slices : List CanonicalSlice) :
    (submdspanWith src slices).ptr =
      src.acc.offset src.ptr (submdspanMapping src.map slices).offset := rfl

theorem submdspanWith_mapping (src : Mdspan α) (slices : List CanonicalSlice) :
    (submdspanWith src slices).map = (submdspanMapping src.map slices).mapping := rfl

theorem submdspanWith_accessor (src : Mdspan α) (slices : List CanonicalSlice) :
    (submdspanWith src slices).acc = src.acc := rfl

/-- The result of `submdspan` has the rank of the sub-mapping. -/
theorem submdspanWith_rank (src : Mdspan α) (slices : List CanonicalSlice) :
    Mdspan.rank (submdspanWith src slices) = (submdspanMapping src.map slices).mapping.ext.rank := rfl

/-- A pack of slice types is always canonicalizable, so `submdspan` on such a
pack computes `submdspanWith` on its canonical form. -/
theorem submdspan_of_sliceTypes {src : Mdspan α} {raw : List SliceSpecifier}
    (hs : ∀ s ∈ raw, s.IsSliceType) (h : raw.length = Mdspan.rank src) :
    ∃ slices, canonicalSlices raw src.map.ext.extents = some slices ∧
      submdspan src raw h = submdspanWith src slices := by
  cases hc' : canonicalSlices raw src.map.ext.extents with
  | none =>
    rcases canonicalSlices_eq_none_iff.mp hc' with ⟨s, hs', hs''⟩
    exact absurd hs'' (hs s hs')
  | some slices =>
    refine ⟨_, rfl, ?_⟩
    exact submdspan_eq src raw _ h hc'

/-! ### The `zero_surface` example ([mdspan.sub.sub]/8) -/

/-- A rank-3 `mdspan grid3d` with `layout_right` (row-major, `a[i][j][k]` at
`20 * i + 5 * j + k`) and extents `3 × 4 × 5`. -/
def grid3d : Mdspan Nat :=
  ⟨defaultAccessor, layoutRightMapping (Extents.ofLists [none, none, none] [3, 4, 5]), 0⟩

/-- `submdspan(grid3d, 0, full_extent, full_extent)`: `0` is a collapsing index
slice, so the result has rank 2 with extents `4 × 5`. -/
example : Mdspan.rank (submdspanWith grid3d [.index (.dyn 0), .full, .full]) = 2 := by decide

example : (submdspanWith grid3d [.index (.dyn 0), .full, .full]).map.ext.extents = [4, 5] := by rfl

/-- The surface `grid3d[0, i, j]` is reached with strides `5, 1` and no offset. -/
example : (submdspanWith grid3d [.index (.dyn 0), .full, .full]).ptr +
    (submdspanWith grid3d [.index (.dyn 0), .full, .full]).map.call [1, 2] = 5 * 1 + 2 := by decide

/-- `submdspan(grid3d, full_extent, full_extent, 2)` maps `(i, j)` to `a[i, j, 2]`,
that is `20 * i + 5 * j + 2`: the offset `2` moves the data handle. -/
example : (submdspanWith grid3d [.full, .full, .index (.dyn 2)]).ptr +
    (submdspanWith grid3d [.full, .full, .index (.dyn 2)]).map.call [1, 2] = 20 * 1 + 5 * 2 + 2 := by
  decide

/-- The `extent(0) - 1` surface `grid3d[2, i, j]` of the example starts at the
data handle offset `2 * 20`. -/
example : (submdspanWith grid3d [.index (.dyn 2), .full, .full]).ptr +
    (submdspanWith grid3d [.index (.dyn 2), .full, .full]).map.call [1, 2] = 40 + 5 * 1 + 2 := by
  decide

/-- The same slices through the raw `submdspan` interface: `0` is a
collapsing index slice, so the result has rank 2. -/
example : Mdspan.rank (submdspan grid3d [.index (.dyn 0), .full, .full] rfl) = 2 := by
  rw [submdspan_eq grid3d _ [.index (.dyn 0), .full, .full] rfl (by decide)]
  decide

/-- `canonical_slices` canonicalizes a range covering the whole extent to
`full_extent_t`. -/
example : canonicalRangeSlice 5 (.dyn 0) (.dyn 5) (some (.cw 1)) = .full := by
  simp [canonicalRangeSlice]

end CppStd.Containers.Part12
