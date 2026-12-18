import CppStd.Numerics.Part06.Packed
import CppStd.Numerics.Part06.Helpers

/-!
# In-place transformations

The read-only views of [linalg.scaled], [linalg.conj], [linalg.transp] and
[linalg.conjtransposed]: `scaled(alpha, x)`, `conjugated(x)`, `transposed(a)`
and `conjugate_transposed(a)` wrap an `mdspan` without copying its data and
transform the elements on access. Each is modelled as a view of the same store
together with the element transformation, or (for `transposed`) as a view with
the transposed mapping.

* [linalg.scaled.scaledaccessor]: `scaled_accessor` scales on access and
  delegates `offset` to the nested accessor.
* [linalg.scaled.scaled]: `scaled(alpha, x)[i] == alpha * x[i]` (the example).
* [linalg.conj.conjugatedaccessor], [linalg.conj.conjugated]: conjugation on
  access; `conjugated(conjugated(a))` has the elements of `a`.
* [linalg.transp.helpers], [linalg.transp.layout.transpose],
  [linalg.transp.transposed]: the transposed mapping swaps indices, extents and
  strides; `transposed(transposed(a))` is `a` again.
* [linalg.conjtransposed]: `conjugate_transposed(a) = conjugated(transposed(a))`.
-/

namespace CppStd.Numerics.Part06

/-! ### [linalg.scaled.scaledaccessor] `scaled_accessor` -/

/-- `scaled_accessor<ScalingFactor, NestedAccessor>` ([linalg.scaled.scaledaccessor]):
an accessor policy which upon access produces scaled elements. -/
structure ScaledAccessor (α Handle : Type) where
  /-- `scaling-factor`. -/
  scalingFactor : α
  /-- `nested-accessor`. -/
  nested : Accessor α Handle

/-- [linalg.scaled.scaledaccessor]/3: `scaling_factor()`. -/
theorem ScaledAccessor.scaling_factor (a : ScaledAccessor α Handle) :
    a.scalingFactor = a.scalingFactor := rfl

/-- [linalg.scaled.scaledaccessor]/3: `access(p, i)` returns
`scaling_factor() * typename NestedAccessor::element_type(nested-accessor.access(p, i))`. -/
def ScaledAccessor.access [Mul α] (a : ScaledAccessor α Handle) (p : Handle) (i : Nat) : α :=
  a.scalingFactor * a.nested.access p i

/-- [linalg.scaled.scaledaccessor]/4: `offset(p, i)` returns
`nested-accessor.offset(p, i)`. -/
def ScaledAccessor.offset (a : ScaledAccessor α Handle) (p : Handle) (i : Nat) : Handle :=
  a.nested.offset p i

/-- `scaled_accessor` as an `Accessor` policy ([linalg.scaled.scaledaccessor]). -/
def ScaledAccessor.toAccessor [Mul α] (a : ScaledAccessor α Handle) : Accessor α Handle where
  access := fun p i => a.scalingFactor * a.nested.access p i
  offset := a.offset

/-- `access` is the scaled nested access. -/
theorem ScaledAccessor.toAccessor_access [Mul α] (a : ScaledAccessor α Handle) (p : Handle)
    (i : Nat) : a.toAccessor.access p i = a.scalingFactor * a.nested.access p i := rfl

/-- `offset` is the nested offset. -/
theorem ScaledAccessor.toAccessor_offset [Mul α] (a : ScaledAccessor α Handle) (p : Handle) (i : Nat) :
    a.toAccessor.offset p i = a.nested.offset p i := rfl

/-- [linalg.scaled.scaledaccessor]/2 (constructor): `scaled_accessor(s, a)`
direct-non-list-initializes the factor with `s` and the nested accessor with `a`. -/
def scaledAccessor (s : α) (nested : Accessor α Handle) : ScaledAccessor α Handle where
  scalingFactor := s
  nested := nested

/-! ### [linalg.scaled.scaled] `scaled` -/

/-- A read-only view whose elements are transformed on access: the result of
`scaled`, `conjugated` or `conjugate_transposed`. -/
structure TransformedView (α : Type) where
  /-- The underlying `mdspan`. -/
  base : View α
  /-- The element transformation applied on access. -/
  f : α → α

/-- `get` of a transformed view: `f` applied to the underlying element. -/
def TransformedView.get (σ : Store α) (v : TransformedView α) (idx : List Nat) : α :=
  v.f (σ (v.base.offset idx))

/-- The domain is that of the underlying view ([linalg.scaled.scaled]/1). -/
def TransformedView.InDomain (v : TransformedView α) (idx : List Nat) : Prop :=
  v.base.InDomain idx

theorem TransformedView.inDomain_iff (v : TransformedView α) (idx : List Nat) :
    v.InDomain idx ↔ v.base.InDomain idx := Iff.rfl

/-- The extents are those of the underlying view. -/
def TransformedView.extents (v : TransformedView α) : Extents := v.base.extents

/-- An `mdspan` seen as a transformed view with the identity transformation. -/
def View.toTransformed (v : View α) : TransformedView α where
  base := v
  f := id

theorem View.get_toTransformed (σ : Store α) (v : View α) (idx : List Nat) :
    v.toTransformed.get σ idx = v.get σ idx := rfl

/-- Composition of a transformed view with a further element transformation:
`conjugated(scaled(alpha, x))` etc. -/
def TransformedView.comp (g : α → α) (v : TransformedView α) : TransformedView α where
  base := v.base
  f := g ∘ v.f

theorem TransformedView.comp_get (σ : Store α) (g : α → α) (v : TransformedView α) (idx : List Nat) :
    (v.comp g).get σ idx = g (v.get σ idx) := rfl

theorem TransformedView.comp_extents (g : α → α) (v : TransformedView α) :
    (v.comp g).extents = v.extents := rfl

theorem TransformedView.comp_inDomain (g : α → α) (v : TransformedView α) (idx : List Nat) :
    (v.comp g).InDomain idx ↔ v.InDomain idx := Iff.rfl

/-- [linalg.scaled.scaled]/1–2: `scaled(alpha, x)` returns a read-only `mdspan`
with the same domain as `x` representing the elementwise product of `alpha`
with each element of `x`. -/
def scaled [Mul α] (alpha : α) (x : View α) : TransformedView α :=
  x.toTransformed.comp (fun e => alpha * e)

/-- The example of [linalg.scaled.scaled]/3: `x_scaled[i] == 5.0 * x[i]`. -/
theorem scaled_get [Mul α] (σ : Store α) (alpha : α) (x : View α) (idx : List Nat) :
    (scaled alpha x).get σ idx = alpha * x.get σ idx := rfl

/-- `scaled` preserves the domain and the extents. -/
theorem scaled_extents [Mul α] (alpha : α) (x : View α) :
    (scaled alpha x).extents = x.extents := rfl

theorem scaled_inDomain [Mul α] (alpha : α) (x : View α) (idx : List Nat) :
    (scaled alpha x).InDomain idx ↔ x.InDomain idx := Iff.rfl

/-- `add(scaled(alpha, x), y, z)` computes `z = alpha * x + y`: the addend
`z - y` reads the scaled elements (see `add` in [linalg.algs.blas1.add]). -/
theorem scaled_add_get [Mul α] [Add α] (σ : Store α) (alpha : α) (x y : View α)
    (idx : List Nat) :
    (scaled alpha x).get σ idx + y.get σ idx = alpha * x.get σ idx + y.get σ idx := rfl

/-- Scaling by `alpha` then by `beta` is scaling by `beta * alpha`. -/
theorem scaled_scaled [Mul α] (σ : Store α) (alpha beta : α) (x : View α) (idx : List Nat) :
    ((scaled alpha x).comp (fun e => beta * e)).get σ idx = beta * (alpha * x.get σ idx) := rfl

/-! ### [linalg.conj.conjugatedaccessor] `conjugated_accessor` -/

/-- `conjugated_accessor<NestedAccessor>` ([linalg.conj.conjugatedaccessor]): an
accessor policy which upon access produces conjugate elements. -/
structure ConjugatedAccessor (α Handle : Type) where
  /-- `nested-accessor_`. -/
  nested : Accessor α Handle

/-- [linalg.conj.conjugatedaccessor]/3: `access(p, i)` returns
`conj-if-needed(typename NestedAccessor::element_type(nested-accessor_.access(p, i)))`. -/
def ConjugatedAccessor.access [Conj α] (a : ConjugatedAccessor α Handle) (p : Handle)
    (i : Nat) : α :=
  Conj.conj (a.nested.access p i)

/-- [linalg.conj.conjugatedaccessor]/4: `offset(p, i)` returns
`nested-accessor_.offset(p, i)`. -/
def ConjugatedAccessor.offset (a : ConjugatedAccessor α Handle) (p : Handle) (i : Nat) : Handle :=
  a.nested.offset p i

/-- `conjugated_accessor` as an `Accessor` policy. -/
def ConjugatedAccessor.toAccessor [Conj α] (a : ConjugatedAccessor α Handle) :
    Accessor α Handle where
  access := a.access
  offset := a.offset

theorem ConjugatedAccessor.toAccessor_access [Conj α] (a : ConjugatedAccessor α Handle)
    (p : Handle) (i : Nat) : a.toAccessor.access p i = Conj.conj (a.nested.access p i) := rfl

theorem ConjugatedAccessor.toAccessor_offset [Conj α] (a : ConjugatedAccessor α Handle)
    (p : Handle) (i : Nat) : a.toAccessor.offset p i = a.nested.offset p i := rfl

/-- [linalg.conj.conjugatedaccessor]/2 (constructor). -/
def conjugatedAccessor (nested : Accessor α Handle) : ConjugatedAccessor α Handle where
  nested := nested

/-! ### [linalg.conj.conjugated] `conjugated` -/

/-- [linalg.conj.conjugated]/2: `conjugated(a)` returns a read-only `mdspan`
with the same domain as `a` whose elements are the conjugates of the elements
of `a`: the conjugation is applied on top of whatever transformation `a`
already applies (a specialization of `conjugated_accessor` nests its accessor). -/
def conjugated [Conj α] (a : TransformedView α) : TransformedView α :=
  a.comp Conj.conj

/-- [linalg.conj.conjugated]/3 (example): `a_conj[i] == conj(a[i])`. -/
theorem conjugated_get [Conj α] (σ : Store α) (a : TransformedView α) (idx : List Nat) :
    (conjugated a).get σ idx = Conj.conj (a.get σ idx) := rfl

theorem conjugated_extents [Conj α] (a : TransformedView α) :
    (conjugated a).extents = a.extents := rfl

theorem conjugated_inDomain [Conj α] (a : TransformedView α) (idx : List Nat) :
    (conjugated a).InDomain idx ↔ a.InDomain idx := Iff.rfl

/-- `conjugated` of an `mdspan` with `accessor_basic`. -/
theorem conjugated_toTransformed_get [Conj α] (σ : Store α) (a : View α) (idx : List Nat) :
    (conjugated a.toTransformed).get σ idx = Conj.conj (a.get σ idx) := rfl

/-- [linalg.conj.conjugated]/2: conjugating twice gives the elements of the
nested accessor's `mdspan` (the example's `a_conj_conj[i] == a[i]`), since
`conj-if-needed` is an involution. -/
theorem conjugated_conjugated_get [Conj α] (σ : Store α) (a : TransformedView α) (idx : List Nat) :
    (conjugated (conjugated a)).get σ idx = a.get σ idx := by
  rw [conjugated, TransformedView.comp_get]
  exact Conj.conj_conj _

/-- [linalg.conj.conjugated]/2: for an arithmetic element type `conj-if-needed`
is the identity, so `conjugated(a)` is `a` itself (the real example:
`a_conj[i] == a[i]`). -/
theorem conjugated_arithmetic [Conj α] (h : ∀ e : α, Conj.conj e = e) (σ : Store α)
    (a : TransformedView α) (idx : List Nat) : (conjugated a).get σ idx = a.get σ idx := by
  rw [conjugated, TransformedView.comp_get]
  simp only [TransformedView.get, h]

/- The example for `complex<double>`: `a_conj[i] == conj(a[i])` and
`a_conj_conj[i] == a[i]`. -/
#guard (conjugated (α := Complex Int)
    (View.mk (LayoutMapping.layoutRight2 3 4) 0 (MdspanProps.mk false false false)).toTransformed).f
    (Complex.mk 3 4) = Complex.mk 3 (-4)
#guard Complex.conj (Complex.mk 3 (-4)) = Complex.mk 3 4

/-! ### [linalg.transp.helpers] `transpose-extents` -/

/-- [linalg.transp.helpers]/2–3: `transpose-extents(in)` returns
`extents<IndexType, InputExtent1, InputExtent0>(in.extent(1), in.extent(0))`. -/
def transposeExtents (e : Extents) : Extents := e.swap01

theorem transposeExtents_extents (e : Extents) (h : e.rank = 2) (r : Nat) (hr : r < 2) :
    (transposeExtents e).extent r = e.extent (1 - r) := by
  rw [transposeExtents]
  have := Extents.extent_swap01 (e := e) h r hr
  omega

theorem transposeExtents_rank (e : Extents) (h : e.rank = 2) : (transposeExtents e).rank = 2 := by
  simp only [transposeExtents, Extents.swap01]
  cases e with
  | nil => simp [Extents.rank] at h
  | cons a l =>
    cases l with
    | nil => simp [Extents.rank] at h
    | cons b l =>
      cases l with
      | nil => rfl
      | cons c l => simp [Extents.rank] at h

/-- [linalg.transp.transposed]/3: the transposed of the transposed extents is
the original extents (`a_t_t.extent(0) == a.extent(0)`). -/
theorem transposeExtents_transposeExtents (e : Extents) (h : e.rank = 2) :
    transposeExtents (transposeExtents e) = e := by
  simp only [transposeExtents, Extents.swap01]
  cases e with
  | nil => simp [Extents.rank] at h
  | cons a l =>
    cases l with
    | nil => simp [Extents.rank] at h
    | cons b l =>
      cases l with
      | nil => rfl
      | cons c l => simp [Extents.rank] at h

/-! ### [linalg.transp.layout.transpose] `layout_transpose` -/

/-- `layout_transpose<Layout>::mapping<Extents>` ([linalg.transp.layout.transpose]):
a mapping that swaps the two indices, extents and strides of the nested mapping. -/
structure TransposeMapping where
  /-- `nested-mapping_`. -/
  nested : LayoutMapping
  /-- `extents_` (the transposed extents). -/
  extents : Extents
  /-- `extents_` is `transpose-extents(nested.extents())`. -/
  extents_transposed : extents = transposeExtents nested.extents
  /-- The nested mapping has rank 2. -/
  nested_rank : nested.extents.rank = 2

/-- `operator()(ind0, ind1)` returns `nested-mapping_(ind1, ind0)`. -/
def TransposeMapping.index (m : TransposeMapping) (idx : List Nat) : Nat :=
  match idx with
  | [i, j] => m.nested.index [j, i]
  | _ => 0

/-- `required_span_size()` is that of the nested mapping. -/
def TransposeMapping.required_span_size (m : TransposeMapping) : Nat :=
  m.nested.required_span_size

/-- The `is_*()` observers are those of the nested mapping. -/
def TransposeMapping.is_unique (m : TransposeMapping) : Bool := m.nested.is_unique
def TransposeMapping.is_exhaustive (m : TransposeMapping) : Bool := m.nested.is_exhaustive
def TransposeMapping.is_strided (m : TransposeMapping) : Bool := m.nested.is_strided

/-- `stride(r)` returns `nested-mapping_.stride(r == 0 ? 1 : 0)`; the
precondition is `is_strided()` and `r < 2`. -/
def TransposeMapping.stride (m : TransposeMapping) (r : Nat) : Nat :=
  m.nested.stride (if r = 0 then 1 else 0)

/-- `is_always_unique()` etc. are those of the nested mapping type. -/
def TransposeMapping.traits (m : TransposeMapping) : LayoutTraits :=
  { is_always_unique := m.nested.traits.is_always_unique
    is_always_exhaustive := m.nested.traits.is_always_exhaustive
    is_always_strided := m.nested.traits.is_always_strided }

/-- `layout_transpose<Layout>::mapping<Extents>` as a `LayoutMapping`. -/
def TransposeMapping.toLayoutMapping (m : TransposeMapping) : LayoutMapping where
  extents := m.extents
  index := m.index
  required_span_size := m.required_span_size
  is_unique := m.is_unique
  is_exhaustive := m.is_exhaustive
  is_strided := m.is_strided
  stride := m.stride
  traits := m.traits

/-- The constructor: `mapping(map)` initializes `nested-mapping_` with `map`
and `extents_` with `transpose-extents(map.extents())`. -/
def transposeMapping (nested : LayoutMapping) (h : nested.extents.rank = 2) : TransposeMapping where
  nested := nested
  extents := transposeExtents nested.extents
  extents_transposed := rfl
  nested_rank := h

theorem transposeMapping_index (nested : LayoutMapping) (h : nested.extents.rank = 2) (i j : Nat) :
    (transposeMapping nested h).index [i, j] = nested.index [j, i] := rfl

theorem transposeMapping_required_span_size (nested : LayoutMapping) (h : nested.extents.rank = 2) :
    (transposeMapping nested h).required_span_size = nested.required_span_size := rfl

theorem transposeMapping_is_unique (nested : LayoutMapping) (h : nested.extents.rank = 2) :
    (transposeMapping nested h).is_unique = nested.is_unique := rfl

theorem transposeMapping_is_exhaustive (nested : LayoutMapping) (h : nested.extents.rank = 2) :
    (transposeMapping nested h).is_exhaustive = nested.is_exhaustive := rfl

theorem transposeMapping_is_strided (nested : LayoutMapping) (h : nested.extents.rank = 2) :
    (transposeMapping nested h).is_strided = nested.is_strided := rfl

/-- `stride(r)` swaps the strides of rank 0 and 1 (`a.stride(0) == a_t.stride(1)`). -/
theorem transposeMapping_stride (nested : LayoutMapping) (h : nested.extents.rank = 2)
    {r : Nat} (hr : r < 2) :
    (transposeMapping nested h).stride r = nested.stride (1 - r) := by
  simp only [TransposeMapping.stride, transposeMapping]
  by_cases hr0 : r = 0
  · simp [hr0]
  · have h1 : 1 - r = 0 := by omega
    rw [if_neg hr0, h1]

/-- [linalg.transp.layout.transpose]/4: `operator==` compares the nested
mappings: `x.nested-mapping_ == y.nested-mapping_`. -/
def TransposeMapping.sameNested (x y : TransposeMapping) : Prop := x.nested = y.nested

theorem transposeMapping_sameNested (nested nested' : LayoutMapping) (h : nested.extents.rank = 2)
    (h' : nested'.extents.rank = 2) :
    (transposeMapping nested h).sameNested (transposeMapping nested' h') ↔ nested = nested' :=
  Iff.rfl

/-- Transposing twice gives back the nested mapping's action: the example's
`a_t_t[row, col] == a[row, col]`. -/
theorem transposeMapping_transposeMapping_index (nested : LayoutMapping) (h : nested.extents.rank = 2)
    (i j : Nat) :
    (transposeMapping (transposeMapping nested h).toLayoutMapping
      (by rw [transposeMapping, TransposeMapping.toLayoutMapping]; exact transposeExtents_rank _ h)).index
        [i, j] = nested.index [i, j] := rfl

/-! ### [linalg.transp.transposed] `transposed` -/

/-- [linalg.transp.transposed]/1–3: `transposed(a)` returns an `mdspan` with the
transposed mapping, accessing the input matrix's data in place. -/
def transposed (a : View α) (h : a.rank = 2) : View α where
  mapping := (transposeMapping a.mapping (by simpa [View.rank, LayoutMapping.rank] using h)).toLayoutMapping
  base := a.base
  props := a.props

/-- The example of [linalg.transp.transposed]/4: `a_t[col, row] == a[row, col]`. -/
theorem transposed_get (σ : Store α) (a : View α) (h : a.rank = 2) (i j : Nat) :
    (transposed a h).get σ [j, i] = a.get σ [i, j] := rfl

/-- `num_rows == a_t.extent(1)` and `num_cols == a_t.extent(0)`. -/
theorem transposed_extent (a : View α) (h : a.rank = 2) {r : Nat} (hr : r < 2) :
    (transposed a h).extent r = a.extent (1 - r) := by
  exact transposeExtents_extents _ (show a.mapping.extents.rank = 2 from h) r hr

/-- `a.stride(0) == a_t.stride(1)` and `a.stride(1) == a_t.stride(0)`. -/
theorem transposed_stride (a : View α) (h : a.rank = 2) {r : Nat} (hr : r < 2) :
    (transposed a h).stride r = a.stride (1 - r) := by
  exact transposeMapping_stride a.mapping (show a.mapping.extents.rank = 2 from h) hr

theorem transposed_mapping (a : View α) (h : a.rank = 2) :
    (transposed a h).mapping =
      (transposeMapping a.mapping (by simpa [View.rank, LayoutMapping.rank] using h)).toLayoutMapping :=
  rfl

theorem transposed_rank (a : View α) (h : a.rank = 2) : (transposed a h).rank = 2 :=
  transposeExtents_rank _ (show a.mapping.extents.rank = 2 from h)

/-- The transposed view accesses the same data: same base and same span. -/
theorem transposed_base (a : View α) (h : a.rank = 2) : (transposed a h).base = a.base := rfl

/-- [linalg.transp.transposed]/4: `transposed(transposed(a))` has the elements
of `a` (`a_t_t[row, col] == a[row, col]`). -/
theorem transposed_transposed_get (σ : Store α) (a : View α) (h : a.rank = 2) (i j : Nat) :
    (transposed (transposed a h) (transposeExtents_rank _ (by simpa [View.rank, LayoutMapping.rank]
      using h))).get σ [i, j] = a.get σ [i, j] := rfl

/-- `transposed` preserves the uniqueness, exhaustiveness and stridedness
observers. -/
theorem transposed_is_unique (a : View α) (h : a.rank = 2) :
    (transposed a h).mapping.is_unique = a.mapping.is_unique := by
  exact transposeMapping_is_unique a.mapping (show a.mapping.extents.rank = 2 from h)

theorem transposed_is_exhaustive (a : View α) (h : a.rank = 2) :
    (transposed a h).mapping.is_exhaustive = a.mapping.is_exhaustive := by
  exact transposeMapping_is_exhaustive a.mapping (show a.mapping.extents.rank = 2 from h)

theorem transposed_is_strided (a : View α) (h : a.rank = 2) :
    (transposed a h).mapping.is_strided = a.mapping.is_strided := by
  exact transposeMapping_is_strided a.mapping (show a.mapping.extents.rank = 2 from h)

/-- `layout_transpose` of a `layout_blas_packed` mapping ([linalg.transp.transposed]/2,
`ReturnLayout`): the opposite triangle and storage order. -/
theorem packedCaseA_swap (t : Triangle) (so : StorageOrder) :
    packedCaseA t.swap so.swap = packedCaseA t so := by
  cases t <;> cases so <;> decide

/-- The transposed of a packed layout is the packed layout with the opposite
triangle and the opposite storage order: both index the same elements. -/
theorem packedIndex_transposed (N : Nat) (t : Triangle) (so : StorageOrder) (i j : Nat) :
    packedIndex N t.swap so.swap i j = packedIndex N t so i j := by
  by_cases h : i > j
  · rw [packedIndex_of_gt N t so h, packedIndex_of_gt N t.swap so.swap h,
      packedIndex_of_le N t so (by omega), packedIndex_of_le N t.swap so.swap (by omega),
      packedCaseA_swap]
  · rw [packedIndex_of_le N t so h, packedIndex_of_le N t.swap so.swap h, packedCaseA_swap]

/-! ### [linalg.conjtransposed] `conjugate_transposed` -/

/-- [linalg.conjtransposed]/1: `conjugate_transposed(a)` is
`conjugated(transposed(a))`. -/
def conjugate_transposed [Conj α] (a : View α) (h : a.rank = 2) : TransformedView α :=
  conjugated (transposed a h).toTransformed

/-- The example of [linalg.conjtransposed]/2: `a[row, col] == conj(a_ct[col, row])`. -/
theorem conjugate_transposed_get [Conj α] (σ : Store α) (a : View α) (h : a.rank = 2) (i j : Nat) :
    (conjugate_transposed a h).get σ [j, i] = Conj.conj (a.get σ [i, j]) := rfl

/-- `conjugate_transposed` of an already transformed view: transposes the base
and conjugates on top of the existing transformation (this is how
`conjugate_transposed(conjugate_transposed(a))` nests). -/
def conjugate_transposedT [Conj α] (a : TransformedView α) (h : a.base.rank = 2) :
    TransformedView α :=
  (transposed a.base h).toTransformed.comp (Conj.conj ∘ a.f)

/-- With an involution, `conjugate_transposed` applied twice gives back the
elements of `a` (`a_ct_ct[row, col] == a[row, col]`). -/
theorem conjugate_transposed_conjugated_get [Conj α]
    (hconj : ∀ e : α, Conj.conj (Conj.conj e) = e) (σ : Store α) (a : View α) (h : a.rank = 2)
    (i j : Nat) :
    (conjugate_transposedT (conjugate_transposed a h) (transposed_rank a h)).get σ [i, j] =
      a.get σ [i, j] := by
  show Conj.conj (Conj.conj ((transposed (transposed a h) (transposed_rank a h)).get σ [i, j])) =
    a.get σ [i, j]
  rw [transposed_get σ (transposed a h) (transposed_rank a h) j i, transposed_get σ a h i j]
  exact hconj _

/-- The extents and strides are those of the transpose. -/
theorem conjugate_transposed_extents [Conj α] (a : View α) (h : a.rank = 2) :
    (conjugate_transposed a h).extents = transposeExtents a.extents := rfl

end CppStd.Numerics.Part06
