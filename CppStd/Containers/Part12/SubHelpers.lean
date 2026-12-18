import CppStd.Containers.Part12.Sub

/-!
# Exposition-only helpers of `submdspan` ([mdspan.sub.helpers])

`Sub.lean` gives the helpers `canonical-index`, `canonical-range-slice`
and `canonical-slice` their simplified effect clauses. This file adds what
was missing: the Mandates and Expects of `canonical-index<IndexType>` on the
representability of the `index-cast` values in `IndexType`
([mdspan.sub.helpers]/7, /8), the full definition of `canonical-range-slice`
with its `StrideType`, `stride`, `extent-value` and `extent`
([mdspan.sub.helpers]/11), its mandates and precondition
([mdspan.sub.helpers]/12, /13) and the per-branch effects of
`canonical-slice` ([mdspan.sub.helpers]/16) with its mandate
([mdspan.sub.helpers]/15), together with the preservation of
representability through canonicalization.
-/

namespace CppStd.Containers.Part12

/-! ### `canonical-index` ([mdspan.sub.helpers]/6–/9) -/

/-- `S::value` for a constant wrapper, the value itself otherwise. -/
def CanonicalIndex.staticValue (s : CanonicalIndex) : Nat := s.static.getD s.value

/-- Mandates of `canonical-index<IndexType>(S s)` ([mdspan.sub.helpers]/7):
if `S` models `integral-constant-like`, then `extents<IndexType>::index-cast(S::value)`
is representable as a value of `IndexType`. -/
def CanonicalIndexMandate (t : IntegerType) (s : CanonicalIndex) : Prop :=
  s.isCW = true → t.Representable (IntegerType.indexCast t s.staticValue)

/-- Expects of `canonical-index<IndexType>(s)` ([mdspan.sub.helpers]/8):
`extents<IndexType>::index-cast(std::move(s))` is representable as a value of
`IndexType`. -/
def CanonicalIndexExpects (t : IntegerType) (s : CanonicalIndex) : Prop :=
  t.Representable (IntegerType.indexCast t s.value)

/-- The mandate is the precondition restricted to constant wrappers, whose
value is `S::value`. -/
theorem canonicalIndexMandate_iff (t : IntegerType) (s : CanonicalIndex) :
    CanonicalIndexMandate t s ↔ (s.isCW = true → t.Representable (IntegerType.indexCast t s.staticValue)) :=
  Iff.rfl

/-- For a constant wrapper the mandate is representability of `S::value`. -/
theorem canonicalIndexMandate_cw {t : IntegerType} {v : Nat} :
    CanonicalIndexMandate t (.cw v) ↔ t.Representable (IntegerType.indexCast t v) :=
  ⟨fun h => h rfl, fun h _ => h⟩

/-- A run-time index always satisfies the mandate (there is no static value). -/
theorem canonicalIndexMandate_dyn (t : IntegerType) (v : Nat) : CanonicalIndexMandate t (.dyn v) := by
  intro h; exact absurd h (CanonicalIndex.dyn_not_isCW v)

/-- A canonical index is normalized when its value is its static value (if
any); indices built from `cw` and `dyn` are normalized, and so are the
results of `canonical-index`. -/
def CanonicalIndex.Normalized (c : CanonicalIndex) : Prop := c.value = c.staticValue

theorem CanonicalIndex.normalized_cw (v : Nat) : (CanonicalIndex.cw v).Normalized := rfl
theorem CanonicalIndex.normalized_dyn (v : Nat) : (CanonicalIndex.dyn v).Normalized := rfl

theorem CanonicalIndex.Normalized.staticValue {c : CanonicalIndex} (h : c.Normalized) :
    c.staticValue = c.value := h.symm

/-- For a normalized index the precondition implies the mandate. -/
theorem canonicalIndexMandate_of_expects {t : IntegerType} {s : CanonicalIndex} (hn : s.Normalized)
    (h : CanonicalIndexExpects t s) : CanonicalIndexMandate t s := by
  show s.isCW = true → _
  intro _
  show t.Representable (IntegerType.indexCast t s.staticValue)
  rw [CanonicalIndex.Normalized.staticValue hn]
  exact h

/-- Effects ([mdspan.sub.helpers]/9): the result is `cw<IndexType(S::value)>`
for `integral-constant-like` `S` and `IndexType(std::move(s))` otherwise;
in both cases the value is the `index-cast` of `S::value` respectively of
the operand's value. -/
theorem canonicalIndex_effects (t : IntegerType) (s : CanonicalIndex) :
    (canonicalIndex s).value = IntegerType.indexCast t s.staticValue := by
  unfold canonicalIndex CanonicalIndex.staticValue
  cases hst : s.static <;> rfl

/-- Effects for a constant wrapper: the result is `cw<IndexType(S::value)>`. -/
theorem canonicalIndex_cw_value {s : CanonicalIndex} (v : Nat) (hv : s.static = some v) :
    canonicalIndex s = .cw v := by
  unfold canonicalIndex
  rw [hv]

/-- The result has the same static-ness as the operand. -/
theorem canonicalIndex_isCW (s : CanonicalIndex) : (canonicalIndex s).isCW = s.isCW := by
  unfold canonicalIndex CanonicalIndex.isCW
  cases hst : s.static <;> rfl

theorem canonicalIndex_normalized (c : CanonicalIndex) : (canonicalIndex c).Normalized := by
  unfold canonicalIndex
  cases hst : c.static <;> simp [CanonicalIndex.Normalized, CanonicalIndex.staticValue]

/-- Canonicalization preserves the precondition. -/
theorem canonicalIndex_preserves_expects (t : IntegerType) {s : CanonicalIndex}
    (hn : s.Normalized) (h : CanonicalIndexExpects t s) : CanonicalIndexExpects t (canonicalIndex s) := by
  show t.Representable (IntegerType.indexCast t (canonicalIndex s).value)
  rw [canonicalIndex_effects t s, CanonicalIndex.Normalized.staticValue hn]
  exact h

/-- The result has the same static value as the operand. -/
theorem canonicalIndex_static (s : CanonicalIndex) : (canonicalIndex s).static = s.static := by
  unfold canonicalIndex
  cases hst : s.static <;> rfl

/-- Canonicalization preserves the mandate. -/
theorem canonicalIndex_preserves_mandate (t : IntegerType) {s : CanonicalIndex}
    (h : CanonicalIndexMandate t s) : CanonicalIndexMandate t (canonicalIndex s) := by
  intro hc
  have hs : s.isCW = true := by rw [← canonicalIndex_isCW]; exact hc
  have h' := h hs
  unfold CanonicalIndex.staticValue at h'
  unfold CanonicalIndex.isCW at hs
  cases hst : s.static with
  | none => rw [hst] at hs; exact absurd hs (by simp)
  | some v =>
    rw [hst] at h'
    show t.Representable (IntegerType.indexCast t (canonicalIndex s).staticValue)
    unfold CanonicalIndex.staticValue
    rw [canonicalIndex_cw_value v hst]
    exact h'

/-- A normalized index is fixed by canonicalization. -/
theorem canonicalIndex_id_of_normalized {c : CanonicalIndex} (h : c.Normalized) :
    canonicalIndex c = c := by
  unfold canonicalIndex
  cases hst : c.static with
  | none =>
    have hc : c = CanonicalIndex.mk c.value c.static := rfl
    rw [hst] at hc
    rw [hc]
    rfl
  | some v =>
    have hv : c.value = v := by
      unfold CanonicalIndex.Normalized CanonicalIndex.staticValue at h
      rw [hst] at h
      simpa using h
    subst hv
    have hc : c = CanonicalIndex.mk c.value c.static := rfl
    rw [hst] at hc
    rw [hc]
    rfl

/-- Example: a constant wrapper whose value is not representable in an 8-bit
`IndexType` violates the mandate. -/
example : ¬ CanonicalIndexMandate ⟨8, false⟩ (.cw 257) := by
  intro h
  have h2 := h rfl
  simp only [CanonicalIndex.staticValue, CanonicalIndex.cw_static, Option.getD_some,
    IntegerType.Representable, IntegerType.indexCast] at h2
  exact absurd h2 (by decide)

/-- Example: `cw<200>` satisfies the precondition for an 8-bit `IndexType`. -/
example : CanonicalIndexExpects ⟨8, false⟩ (.cw 200) := by
  unfold CanonicalIndexExpects IntegerType.Representable IntegerType.indexCast
  decide

/-! ### `canonical-range-slice` ([mdspan.sub.helpers]/10–/14) -/

/-- `StrideType` ([mdspan.sub.helpers]/11): `constant_wrapper<IndexType(1)>`
if `StrideTypes` is an empty pack or `SpanType` denotes
`constant_wrapper<IndexType(0)>`, otherwise `StrideTypes...[0]`. -/
def crsStrideType (span : CanonicalIndex) (strides : List CanonicalIndex) : CanonicalIndex :=
  match strides with
  | [] => .cw 1
  | s :: _ => if span = CanonicalIndex.cw 0 then .cw 1 else s

/-- `stride` ([mdspan.sub.helpers]/11): `StrideType()` if `StrideType` is a
constant wrapper, otherwise `IndexType(1)` if `span == 0`, otherwise
`strides...[0]`. -/
def crsStride (span : CanonicalIndex) (strides : List CanonicalIndex) : CanonicalIndex :=
  if (crsStrideType span strides).isCW then crsStrideType span strides
  else if span.value = 0 then .dyn 1
  else strides.headD (.dyn 1)

/-- `extent-value` ([mdspan.sub.helpers]/11): `1 + (span - 1) / stride` if
`span != 0`, and `0` otherwise. -/
def crsExtentValue (span : CanonicalIndex) (strides : List CanonicalIndex) : Nat :=
  if span.value = 0 then 0 else 1 + (span.value - 1) / (crsStride span strides).value

/-- `extent` ([mdspan.sub.helpers]/11): `cw<IndexType(extent-value)>` if both
`SpanType` and `StrideType` are constant wrappers, and `IndexType(extent-value)`
otherwise. -/
def crsExtent (span : CanonicalIndex) (strides : List CanonicalIndex) : CanonicalIndex :=
  if span.isCW && (crsStrideType span strides).isCW then .cw (crsExtentValue span strides)
  else .dyn (crsExtentValue span strides)

/-- Returns `extent_slice{.offset = offset, .extent = extent, .stride = stride}`
([mdspan.sub.helpers]/14). -/
def canonicalRangeSliceFull (offset : CanonicalIndex) (span : CanonicalIndex)
    (strides : List CanonicalIndex) : CanonicalSlice :=
  .extent offset (crsExtent span strides) (crsStride span strides)

/-- Mandates ([mdspan.sub.helpers]/12): `sizeof...(StrideTypes) <= 1`, and if
`StrideType` is a constant wrapper then `StrideType::value > 0`. -/
def CrsMandates (span : CanonicalIndex) (strides : List CanonicalIndex) : Prop :=
  strides.length ≤ 1 ∧
    ((crsStrideType span strides).isCW = true → 0 < (crsStrideType span strides).value)

/-- Expects ([mdspan.sub.helpers]/13): `stride > 0`. -/
def CrsExpects (span : CanonicalIndex) (strides : List CanonicalIndex) : Prop :=
  0 < (crsStride span strides).value

theorem crsStrideType_empty (span : CanonicalIndex) : crsStrideType span [] = .cw 1 := rfl

/-- `SpanType` denotes `constant_wrapper<IndexType(0)>`: the stride type is
the default unit stride. -/
theorem crsStrideType_cw_zero (s : CanonicalIndex) (ss : List CanonicalIndex) :
    crsStrideType (.cw 0) (s :: ss) = .cw 1 := by
  simp [crsStrideType]

/-- Otherwise the stride type is the first stride of the pack. -/
theorem crsStrideType_cons {span : CanonicalIndex} (h : ¬ span = CanonicalIndex.cw 0)
    (s : CanonicalIndex) (ss : List CanonicalIndex) :
    crsStrideType span (s :: ss) = s := by
  simp [crsStrideType, h]

/-- A run-time span is never `constant_wrapper<IndexType(0)>`. -/
theorem dyn_ne_cw_zero (v : Nat) : ¬ (CanonicalIndex.dyn v = CanonicalIndex.cw 0) := by
  intro h
  have := congrArg CanonicalIndex.static h
  simp at this

/-- `stride` is the constant wrapper `StrideType` when that is a constant wrapper. -/
theorem crsStride_cw {span : CanonicalIndex} {strides : List CanonicalIndex}
    (h : (crsStrideType span strides).isCW = true) : crsStride span strides = crsStrideType span strides := by
  unfold crsStride
  rw [h]
  rfl

/-- With an empty pack the stride is the static unit stride. -/
theorem crsStride_empty (span : CanonicalIndex) : crsStride span [] = .cw 1 := by
  unfold crsStride
  simp [crsStrideType, CanonicalIndex.isCW]

/-- With a run-time first stride and a nonzero span, the stride is that stride. -/
theorem crsStride_cons {span : CanonicalIndex} {s : CanonicalIndex} {ss : List CanonicalIndex}
    (hs : ¬ s.isCW = true) (hnz : span.value ≠ 0) (h0 : ¬ span = CanonicalIndex.cw 0) :
    crsStride span (s :: ss) = s := by
  unfold crsStride
  rw [crsStrideType_cons h0]
  rw [ite_eq_right hs, ite_eq_right hnz]
  rfl

/-- With a run-time first stride and a zero span, the stride is `IndexType(1)`. -/
theorem crsStride_cons_zero {span : CanonicalIndex} {s : CanonicalIndex} {ss : List CanonicalIndex}
    (hs : ¬ s.isCW = true) (hz : span.value = 0) (h0 : ¬ span = CanonicalIndex.cw 0) :
    crsStride span (s :: ss) = .dyn 1 := by
  unfold crsStride
  rw [crsStrideType_cons h0]
  rw [ite_eq_right hs, ite_eq_left hz]

/-- `extent-value` is zero exactly when the span is empty. -/
theorem crsExtentValue_eq_zero_iff (span : CanonicalIndex) (strides : List CanonicalIndex) :
    crsExtentValue span strides = 0 ↔ span.value = 0 := by
  unfold crsExtentValue
  split <;> simp_all

/-- For a nonempty span, `extent-value` is positive. -/
theorem crsExtentValue_pos {span : CanonicalIndex} {strides : List CanonicalIndex}
    (h : 0 < span.value) : 0 < crsExtentValue span strides := by
  unfold crsExtentValue
  split
  · omega
  · rw [Nat.add_comm]
    exact Nat.succ_pos _

/-- For a nonempty span, `extent-value <= span`: the extent of a strided slice
never exceeds the span it covers. -/
theorem crsExtentValue_le {span : CanonicalIndex} {strides : List CanonicalIndex}
    (h : span.value ≠ 0) : crsExtentValue span strides ≤ span.value := by
  unfold crsExtentValue
  rw [ite_eq_right h]
  have h1 : (span.value - 1) / (crsStride span strides).value ≤ span.value - 1 := Nat.div_le_self _ _
  have h2 : 0 < span.value := Nat.pos_of_ne_zero h
  rw [Nat.add_comm]
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h1 (Nat.sub_lt h2 (by decide)))

/-- `extent` is a constant wrapper when both the span and the stride type are. -/
theorem crsExtent_cw {span : CanonicalIndex} {strides : List CanonicalIndex}
    (hs : span.isCW = true) (hst : (crsStrideType span strides).isCW = true) :
    crsExtent span strides = .cw (crsExtentValue span strides) := by
  unfold crsExtent
  rw [hs, hst]
  rfl

/-- `extent` is a run-time index otherwise. -/
theorem crsExtent_dyn {span : CanonicalIndex} {strides : List CanonicalIndex}
    (h : ¬ (span.isCW = true ∧ (crsStrideType span strides).isCW = true)) :
    crsExtent span strides = .dyn (crsExtentValue span strides) := by
  unfold crsExtent
  rw [ite_eq_right (show ¬ ((span.isCW && (crsStrideType span strides).isCW) = true) from by simpa using h)]

/-- Mandates: the empty pack satisfies them. -/
theorem crsMandates_empty (span : CanonicalIndex) : CrsMandates span [] :=
  ⟨by simp, fun _ => Nat.zero_lt_one⟩

/-- Mandates: a pack of one constant-wrapper stride satisfies them when its
value is positive. -/
theorem crsMandates_cons_cw {span : CanonicalIndex} {s : CanonicalIndex}
    (hpos : 0 < s.value) (h0 : ¬ span = CanonicalIndex.cw 0) : CrsMandates span [s] := by
  refine ⟨by simp, fun _ => ?_⟩
  rw [crsStrideType_cons h0]
  exact hpos

/-- Mandates: a pack of one run-time stride satisfies them vacuously. -/
theorem crsMandates_cons_dyn {span : CanonicalIndex} {s : CanonicalIndex}
    (h : ¬ s.isCW = true) (h0 : ¬ span = CanonicalIndex.cw 0) : CrsMandates span [s] := by
  refine ⟨by simp, fun hs => ?_⟩
  rw [crsStrideType_cons h0] at hs
  exact absurd hs h

/-- A pack of two strides violates the mandates. -/
theorem not_crsMandates_two (span s1 s2 : CanonicalIndex) : ¬ CrsMandates span [s1, s2] := by
  rintro ⟨h, _⟩
  simp at h

/-- Expects: with the empty pack the stride is `cw<1>`. -/
theorem crsExpects_empty (span : CanonicalIndex) : CrsExpects span [] := by
  unfold CrsExpects
  rw [crsStride_empty]
  decide

/-- Expects: with a positive run-time first stride and a nonempty span the
stride is positive. -/
theorem crsExpects_cons {span : CanonicalIndex} {s : CanonicalIndex} {ss : List CanonicalIndex}
    (hs : ¬ s.isCW = true) (hnz : span.value ≠ 0) (hpos : 0 < s.value)
    (h0 : ¬ span = CanonicalIndex.cw 0) : CrsExpects span (s :: ss) := by
  unfold CrsExpects
  rw [crsStride_cons hs hnz h0]
  exact hpos

/-- Expects: with a run-time first stride and a zero span the stride is `1`. -/
theorem crsExpects_cons_zero {span : CanonicalIndex} {s : CanonicalIndex} {ss : List CanonicalIndex}
    (hs : ¬ s.isCW = true) (hz : span.value = 0) (h0 : ¬ span = CanonicalIndex.cw 0) :
    CrsExpects span (s :: ss) := by
  unfold CrsExpects
  rw [crsStride_cons_zero hs hz h0]
  decide

/-- The extent of the result is positive exactly when the span is nonempty. -/
theorem crsExtent_pos_iff (span : CanonicalIndex) (strides : List CanonicalIndex) :
    0 < (crsExtent span strides).value ↔ 0 < span.value := by
  have key : (crsExtent span strides).value = crsExtentValue span strides := by
    by_cases h1 : span.isCW = true
    · by_cases h2 : (crsStrideType span strides).isCW = true
      · rw [crsExtent_cw h1 h2]; rfl
      · rw [crsExtent_dyn (by simp [h2])]; rfl
    · rw [crsExtent_dyn (by simp [h1])]; rfl
  rw [key]
  simp only [Nat.pos_iff_ne_zero, Ne, crsExtentValue_eq_zero_iff]

/-- The static case: a constant-wrapper span of `5` with the default stride
gives the static extent `5`. -/
example : canonicalRangeSliceFull (.dyn 0) (.cw 5) [] = .extent (.dyn 0) (.cw 5) (.cw 1) := rfl

/-- The static case with a static stride `2`: the extent is `1 + (5 - 1) / 2 = 3`. -/
example : canonicalRangeSliceFull (.dyn 0) (.cw 5) [.cw 2] = .extent (.dyn 0) (.cw 3) (.cw 2) := rfl

/-- An empty constant-wrapper span gives extent `cw<0>` and the unit stride. -/
example : canonicalRangeSliceFull (.dyn 0) (.cw 0) [.dyn 7] = .extent (.dyn 0) (.cw 0) (.cw 1) := rfl

/-- The dynamic case: a run-time span of `5` with a run-time stride `2`
gives the run-time extent `3`. -/
example : canonicalRangeSliceFull (.dyn 0) (.dyn 5) [.dyn 2] = .extent (.dyn 0) (.dyn 3) (.dyn 2) := by
  unfold canonicalRangeSliceFull
  rw [crsStride_cons (by simp [CanonicalIndex.isCW]) (by simp) (dyn_ne_cw_zero 5)]
  rw [crsExtent_dyn (by simp [CanonicalIndex.isCW, crsStrideType_cons (dyn_ne_cw_zero 5)])]
  rfl

/-- A zero run-time span with a run-time stride gives extent `0` and stride
`IndexType(1)`. -/
example : canonicalRangeSliceFull (.dyn 0) (.dyn 0) [.dyn 7] = .extent (.dyn 0) (.dyn 0) (.dyn 1) := by
  unfold canonicalRangeSliceFull
  rw [crsStride_cons_zero (by simp [CanonicalIndex.isCW]) (by simp) (dyn_ne_cw_zero 0)]
  rw [crsExtent_dyn (by simp [CanonicalIndex.isCW, crsStrideType_cons (dyn_ne_cw_zero 0)])]
  rfl

/-- Relation to `canonicalRangeSliceHelper` of `Sub.lean`: for a run-time
span and a pack of one stride the full helper is the simplified one (the
extent is a run-time index and the stride is the pack's stride). -/
theorem canonicalRangeSliceFull_eq_helper (offset span s : CanonicalIndex)
    (hd : ¬ span.isCW = true) (hnz : span.value ≠ 0) (h0 : ¬ span = CanonicalIndex.cw 0) :
    canonicalRangeSliceFull offset span [s] = canonicalRangeSliceHelper offset span (some s) := by
  have hst : crsStrideType span [s] = s := crsStrideType_cons h0 s []
  have hstride : crsStride span [s] = s := by
    by_cases hs : s.isCW = true
    · rw [crsStride_cw (by rw [hst]; exact hs), hst]
    · rw [crsStride_cons hs hnz h0]
  unfold canonicalRangeSliceFull canonicalRangeSliceHelper
  rw [crsExtent_dyn (fun hcon => hd hcon.1)]
  simp only [crsExtentValue, hstride, Option.getD_some]

/-! ### `canonical-slice` ([mdspan.sub.helpers]/15–/17) -/

/-- Mandates of `canonical-slice<IndexType>(S s)` ([mdspan.sub.helpers]/15):
`S` is a `submdspan` slice type for `IndexType`. -/
def canonicalSliceMandate (s : SliceSpecifier) : Prop := s.IsSliceType

/-- The index values occurring in a slice specifier. -/
def SliceSpecifier.indices : SliceSpecifier → List CanonicalIndex
  | .full => []
  | .index v => [v]
  | .extent o e st => [o, e, st]
  | .range first last stride => [first, last] ++ stride.toList
  | .pair first last => [first, last]
  | .other => []

/-- The index values occurring in a canonical slice. -/
def CanonicalSlice.indices : CanonicalSlice → List CanonicalIndex
  | .full => []
  | .index v => [v]
  | .extent o e st => [o, e, st]

/-- Every index value of a specifier is representable as a value of `IndexType`
after `index-cast`: the precondition of every `canonical-index` applied
inside `canonical-slice` ([mdspan.sub.helpers]/8). For a range or a pair of
bounds the precondition also applies to the span `last + 1 - first` and to
the default unit stride `cw<1>`. -/
def SliceSpecifier.RepresentableIn (t : IntegerType) (s : SliceSpecifier) : Prop :=
  match s with
  | .full => True
  | .index v => t.Representable (IntegerType.indexCast t v.value)
  | .extent o e st =>
      t.Representable (IntegerType.indexCast t o.value) ∧ t.Representable (IntegerType.indexCast t e.value) ∧
        t.Representable (IntegerType.indexCast t st.value)
  | .range first last stride =>
      t.Representable (IntegerType.indexCast t first.value) ∧ t.Representable (IntegerType.indexCast t last.value) ∧
        t.Representable (IntegerType.indexCast t (last.value + 1 - first.value)) ∧
        (match stride with
        | some st => t.Representable (IntegerType.indexCast t st.value)
        | none => t.Representable (IntegerType.indexCast t 1))
  | .pair first last =>
      t.Representable (IntegerType.indexCast t first.value) ∧ t.Representable (IntegerType.indexCast t last.value) ∧
        t.Representable (IntegerType.indexCast t (last.value + 1 - first.value)) ∧
        t.Representable (IntegerType.indexCast t 1)
  | .other => True

/-- Every index value of a canonical slice is representable as a value of
`IndexType`. -/
def CanonicalSlice.RepresentableIn (t : IntegerType) (c : CanonicalSlice) : Prop :=
  ∀ x ∈ c.indices, t.Representable (IntegerType.indexCast t x.value)

/-- Effects of `canonical-slice<IndexType>(S s)` ([mdspan.sub.helpers]/16):
`full_extent_t` when `S` is convertible to it, `canonical-index(s)` when `S`
is convertible to `IndexType`, the member-wise `canonical-index` of an
`extent_slice`, and for a `range_slice` or a pair of bounds the canonical
range slice of `[first, last)` with the canonicalized stride. -/
def canonicalSliceFull (s : SliceSpecifier) (ext : Nat) : Option CanonicalSlice :=
  match s with
  | .full => some .full
  | .index v => some (.index (canonicalIndex v))
  | .extent o e st => some (.extent (canonicalIndex o) (canonicalIndex e) (canonicalIndex st))
  | .range first last stride =>
      some (canonicalRangeSlice ext (canonicalIndex first)
        (.dyn ((canonicalIndex last).value + 1 - (canonicalIndex first).value)) (canonicalIndex <$> stride))
  | .pair first last =>
      some (canonicalRangeSlice ext (canonicalIndex first)
        (.dyn ((canonicalIndex last).value + 1 - (canonicalIndex first).value)) none)
  | .other => none

theorem canonicalSliceFull_full (ext : Nat) : canonicalSliceFull .full ext = some .full := rfl

theorem canonicalSliceFull_index (v : CanonicalIndex) (ext : Nat) :
    canonicalSliceFull (.index v) ext = some (.index (canonicalIndex v)) := rfl

theorem canonicalSliceFull_extent (o e st : CanonicalIndex) (ext : Nat) :
    canonicalSliceFull (.extent o e st) ext =
      some (.extent (canonicalIndex o) (canonicalIndex e) (canonicalIndex st)) := rfl

theorem canonicalSliceFull_range (first last : CanonicalIndex) (stride : Option CanonicalIndex) (ext : Nat) :
    canonicalSliceFull (.range first last stride) ext =
      some (canonicalRangeSlice ext (canonicalIndex first)
        (.dyn ((canonicalIndex last).value + 1 - (canonicalIndex first).value)) (canonicalIndex <$> stride)) := rfl

theorem canonicalSliceFull_pair (first last : CanonicalIndex) (ext : Nat) :
    canonicalSliceFull (.pair first last) ext =
      some (canonicalRangeSlice ext (canonicalIndex first)
        (.dyn ((canonicalIndex last).value + 1 - (canonicalIndex first).value)) none) := rfl

/-- A specifier that is not a `submdspan` slice type violates the mandate and
has no canonical slice. -/
theorem canonicalSliceFull_other (ext : Nat) : canonicalSliceFull .other ext = none := rfl

theorem canonicalSliceFull_eq_none_iff (s : SliceSpecifier) (ext : Nat) :
    canonicalSliceFull s ext = none ↔ ¬ canonicalSliceMandate s := by
  cases s <;> simp [canonicalSliceFull, canonicalSliceMandate, SliceSpecifier.IsSliceType]

/-- The mandate of `canonical-slice` is exactly the condition that the
specifier has a canonical slice. -/
theorem canonicalSliceMandate_iff_isSome (s : SliceSpecifier) (ext : Nat) :
    canonicalSliceMandate s ↔ (canonicalSliceFull s ext).isSome = true := by
  by_cases hm : canonicalSliceMandate s
  · have h : canonicalSliceFull s ext ≠ none := fun hn => ((canonicalSliceFull_eq_none_iff s ext).mp hn) hm
    cases hc : canonicalSliceFull s ext with
    | none => exact absurd hc h
    | some c => exact ⟨fun _ => rfl, fun _ => hm⟩
  · have hnone : canonicalSliceFull s ext = none := (canonicalSliceFull_eq_none_iff s ext).mpr hm
    rw [hnone]
    simp [hm]

/-- When every index of the specifier is normalized (in particular when the
specifier was built from `cw` and `dyn` values only), the effects of
`canonical-slice` agree with the simplified `canonicalSlice` of `Sub.lean`. -/
theorem canonicalSliceFull_eq_canonicalSlice (s : SliceSpecifier) (ext : Nat)
    (h : ∀ c ∈ s.indices, c.Normalized) : canonicalSliceFull s ext = canonicalSlice s ext := by
  have hnorm (c : CanonicalIndex) (hc : c ∈ s.indices) : canonicalIndex c = c := canonicalIndex_id_of_normalized (h c hc)
  cases s with
  | full => rfl
  | index v => simp only [canonicalSliceFull, canonicalSlice, hnorm v (by simp [SliceSpecifier.indices])]
  | extent o e st =>
    simp only [canonicalSliceFull, canonicalSlice, hnorm o (by simp [SliceSpecifier.indices]),
      hnorm e (by simp [SliceSpecifier.indices]), hnorm st (by simp [SliceSpecifier.indices])]
  | range first last stride =>
    simp only [canonicalSliceFull, canonicalSlice, hnorm first (by simp [SliceSpecifier.indices]),
      hnorm last (by simp [SliceSpecifier.indices])]
    cases stride with
    | none => rfl
    | some st =>
      rw [show ((canonicalIndex <$> (some st) : Option CanonicalIndex)) = some (canonicalIndex st) from rfl,
        hnorm st (by simp [SliceSpecifier.indices])]
  | pair first last =>
    simp only [canonicalSliceFull, canonicalSlice, hnorm first (by simp [SliceSpecifier.indices]),
      hnorm last (by simp [SliceSpecifier.indices])]
  | other => rfl

/-- The extent value of the simplified helper never exceeds the span. -/
theorem canonicalRangeSliceHelper_extent_le (span : CanonicalIndex) (stride : Option CanonicalIndex) :
    (if span.value = 0 then 0 else 1 + (span.value - 1) / (stride.getD (.dyn 1)).value) ≤ span.value := by
  split
  · omega
  · have := Nat.div_le_self (span.value - 1) (stride.getD (.dyn 1)).value
    omega

/-- Representability of an extent slice is representability of each of its
three indices. -/
theorem CanonicalSlice.representableIn_extent (t : IntegerType) (o e st : CanonicalIndex) :
    (CanonicalSlice.extent o e st).RepresentableIn t ↔
      t.Representable (IntegerType.indexCast t o.value) ∧ t.Representable (IntegerType.indexCast t e.value) ∧
        t.Representable (IntegerType.indexCast t st.value) := by
  constructor
  · intro hall
    exact ⟨hall o (by simp [CanonicalSlice.indices]), hall e (by simp [CanonicalSlice.indices]),
      hall st (by simp [CanonicalSlice.indices])⟩
  · intro hrep x hx
    simp only [CanonicalSlice.indices, List.mem_cons] at hx
    rcases hx with rfl | rfl | hlast
    · exact hrep.1
    · exact hrep.2.1
    · rcases hlast with rfl | hfalse
      · exact hrep.2.2
      · exact absurd hfalse (by simp)

theorem CanonicalSlice.representableIn_index (t : IntegerType) (v : CanonicalIndex) :
    (CanonicalSlice.index v).RepresentableIn t ↔ t.Representable (IntegerType.indexCast t v.value) := by
  constructor
  · intro hall; exact hall v (by simp [CanonicalSlice.indices])
  · intro h x hx
    simp only [CanonicalSlice.indices, List.mem_singleton] at hx
    exact hx ▸ h

theorem CanonicalSlice.representableIn_full (t : IntegerType) : CanonicalSlice.full.RepresentableIn t := by
  intro _ hx
  exact absurd hx List.not_mem_nil

/-- Representability of the canonical range slice of `[first, last)` from the
representability of `first`, of the span and of the stride. -/
theorem canonicalRangeSlice_representable (t : IntegerType) (ext : Nat) (first span : CanonicalIndex)
    (stride : Option CanonicalIndex)
    (hf : t.Representable (IntegerType.indexCast t first.value))
    (hs : t.Representable (IntegerType.indexCast t span.value))
    (hst : t.Representable (IntegerType.indexCast t (stride.getD (.dyn 1)).value)) :
    (canonicalRangeSlice ext first span stride).RepresentableIn t := by
  unfold canonicalRangeSlice
  split
  · exact CanonicalSlice.representableIn_full t
  · rw [canonicalRangeSliceHelper, CanonicalSlice.representableIn_extent]
    refine ⟨hf, ?_, hst⟩
    unfold IntegerType.Representable at hs ⊢
    simp only [IntegerType.indexCast, CanonicalIndex.dyn]
    have hs' : span.value ≤ t.max := hs
    split
    · exact Nat.zero_le t.max
    · next hc =>
      have hle := canonicalRangeSliceHelper_extent_le span stride
      rw [ite_eq_right hc] at hle
      exact Nat.le_trans hle hs'

/-- Canonicalization preserves representability of all index values: when
the specifier's indices (and the span of a range) are representable in
`IndexType`, and its indices are normalized, so are those of its canonical
slice. -/
theorem canonicalSliceFull_representable (t : IntegerType) (s : SliceSpecifier) (ext : Nat)
    (h : s.RepresentableIn t) (hn : ∀ c ∈ s.indices, c.Normalized) (hm : canonicalSliceMandate s) :
    ∃ c, canonicalSliceFull s ext = some c ∧ c.RepresentableIn t := by
  have hnorm (c : CanonicalIndex) (hc : c ∈ s.indices) : canonicalIndex c = c :=
    canonicalIndex_id_of_normalized (hn c hc)
  cases s with
  | full => exact ⟨.full, rfl, CanonicalSlice.representableIn_full t⟩
  | index v =>
    refine ⟨_, rfl, ?_⟩
    rw [CanonicalSlice.representableIn_index, hnorm v (by simp [SliceSpecifier.indices])]
    exact h
  | extent o e st =>
    refine ⟨_, rfl, ?_⟩
    rw [CanonicalSlice.representableIn_extent, hnorm o (by simp [SliceSpecifier.indices]),
      hnorm e (by simp [SliceSpecifier.indices]), hnorm st (by simp [SliceSpecifier.indices])]
    exact h
  | range first last stride =>
    refine ⟨_, rfl, ?_⟩
    refine canonicalRangeSlice_representable t ext _ _ _ (by rw [hnorm first (by simp [SliceSpecifier.indices])]; exact h.1)
      (by rw [hnorm last (by simp [SliceSpecifier.indices]), hnorm first (by simp [SliceSpecifier.indices])]; exact h.2.2.1) ?_
    cases stride with
    | none => simpa using h.2.2.2
    | some st =>
      rw [show ((canonicalIndex <$> (some st) : Option CanonicalIndex)) = some (canonicalIndex st) from rfl,
        hnorm st (by simp [SliceSpecifier.indices])]
      exact h.2.2.2
  | pair first last =>
    refine ⟨_, rfl, ?_⟩
    refine canonicalRangeSlice_representable t ext _ _ _ (by rw [hnorm first (by simp [SliceSpecifier.indices])]; exact h.1)
      (by rw [hnorm last (by simp [SliceSpecifier.indices]), hnorm first (by simp [SliceSpecifier.indices])]; exact h.2.2.1) ?_
    simpa using h.2.2.2
  | other => exact absurd hm (by simp [canonicalSliceMandate, SliceSpecifier.IsSliceType])

end CppStd.Containers.Part12
