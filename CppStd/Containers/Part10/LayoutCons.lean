/-
The constructors of `layout_left::mapping` and `layout_right::mapping`
([mdspan.layout.left.cons], [mdspan.layout.right.cons]) that the earlier
modules only represent through their `explicit` expressions: the converting
constructor from `layout_stride::mapping<OtherExtents>` ([mdspan.layout.left.cons]/5,
[mdspan.layout.right.cons]/5) and the one from a padded mapping
([mdspan.layout.left.cons]/4, [mdspan.layout.right.cons]/4), together with the
`explicit(!is_convertible_v<OtherExtents, extents_type>)` expression of the
constructor from the same layout ([mdspan.layout.left.cons]/2, /3).

The `layout_stride::mapping` member functions the preconditions consult are
minimal local definitions naming [mdspan.layout.stride] as their owner. The
main theorem states the intent of the constructor: when `other` satisfies the
precondition (its strides are the product strides of its extents) and
`extents_` is initialized from `other.extents()`, the constructed mapping and
`other` map every multidimensional index to the same offset.
-/
import CppStd.Containers.Part10.LayoutReqmts

namespace CppStd.Containers.Part10

/-! ## Products of equal extents -/

/-- Equal `extents` values (as `operator==` of [mdspan.extents.cmp]) have equal
`fwd-prod-of-extents` at every rank index. -/
theorem Extents.Eq.fwdProdOfExtents {a b : Extents} (h : a.Eq b) (k : Nat) :
    a.fwdProdOfExtents k = b.fwdProdOfExtents k := by
  obtain ⟨hr, he⟩ := Extents.eq_iff a b |>.mp h
  unfold Extents.fwdProdOfExtents
  rw [list_prod_range, list_prod_range]
  refine prodRange_congr _ _ (fun r => ?_) k
  by_cases hlt : r < b.rank
  · exact he r hlt
  · rw [a.extent_of_le_rank (by omega), b.extent_of_le_rank (Nat.le_of_not_lt hlt)]

/-- Equal `extents` values have equal `rev-prod-of-extents`. -/
theorem Extents.Eq.revProdOfExtents {a b : Extents} (h : a.Eq b) (k : Nat) :
    a.revProdOfExtents k = b.revProdOfExtents k := by
  obtain ⟨hr, he⟩ := Extents.eq_iff a b |>.mp h
  unfold Extents.revProdOfExtents
  rw [hr, list_prod_range, list_prod_range]
  refine prodRange_congr _ _ (fun r => ?_) _
  by_cases hr' : k + 1 + r < b.rank
  · exact he _ hr'
  · rw [a.extent_of_le_rank (by rw [hr]; omega), b.extent_of_le_rank (Nat.le_of_not_lt hr')]

/-- `m(0, ..., 0)` is `0` for `layout_left::mapping`. -/
theorem LayoutLeftMapping.call_zero (E : Extents) (m : LayoutLeftMapping E) :
    m.call (List.replicate E.rank 0) = 0 := by
  unfold LayoutLeftMapping.call callOf toFun
  have h : (fun k => (List.replicate E.rank 0).getD k 0 * stridesOf (extentsList m.extents) k) =
      fun _ => (0 : Nat) := by
    funext k
    rw [getD_replicate]
    simp
  rw [h]
  show ((List.range (extentsList m.extents).length).map (Function.const _ 0)).sum = 0
  rw [List.map_const]
  induction List.range (extentsList m.extents).length with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- `m(0, ..., 0)` is `0` for `layout_right::mapping`. -/
theorem LayoutRightMapping.call_zero (E : Extents) (m : LayoutRightMapping E) :
    m.call (List.replicate E.rank 0) = 0 := by
  unfold LayoutRightMapping.call callOf
  have h : (fun k => (List.replicate E.rank 0).getD (m.extents.rank - 1 - k) 0 *
      stridesOf (mirrorList m.extents) k) = fun _ => (0 : Nat) := by
    funext k
    rw [getD_replicate]
    simp
  rw [h]
  show ((List.range (mirrorList m.extents).length).map (Function.const _ 0)).sum = 0
  rw [List.map_const]
  induction List.range (mirrorList m.extents).length with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- [mdspan.layout.left.obs]/2 with [mdspan.layout.left.cons]/5: the value of
`layout_left::mapping` on an index is `Σ_r i_r * m.stride(r)`. -/
theorem LayoutLeftMapping.call_eq_sum (E : Extents) (m : LayoutLeftMapping E) (i : List Nat)
    (hi : E.space.IsIndex i) :
    m.call i = ((List.range E.rank).map fun r => i.getD r 0 * m.strideOf r).sum := by
  rw [LayoutLeftMapping.call_eq_affine E m i hi, LayoutLeftMapping.call_zero, Nat.zero_add]

/-- [mdspan.layout.right.obs]/2 with [mdspan.layout.right.cons]/5: the value of
`layout_right::mapping` on an index is `Σ_r i_r * m.stride(r)`. -/
theorem LayoutRightMapping.call_eq_sum (E : Extents) (m : LayoutRightMapping E) (i : List Nat)
    (hi : E.space.IsIndex i) :
    m.call i = ((List.range E.rank).map fun r => i.getD r 0 * m.strideOf r).sum := by
  rw [LayoutRightMapping.call_eq_affine E m i hi, LayoutRightMapping.call_zero, Nat.zero_add]

/-! ## The members of `layout_stride::mapping` consulted by the constructors ([mdspan.layout.stride]) -/

/-- [mdspan.layout.stride.obs]/2: `operator()` is
`((static_cast<index_type>(std::move(i)) * stride(P)) + ... + 0)`. -/
def LayoutStrideMapping.call (other : LayoutStrideMapping OtherE) (idx : List Nat) : Nat :=
  ((List.range other.extents.rank).map fun k => idx.getD k 0 * other.strides.getD k 0).sum

/-- [mdspan.layout.stride.expo]: `REQUIRED-SPAN-SIZE(e, strides)` is `1` if the
rank is 0, `0` if the index space is empty, and otherwise `1` plus the sum of
`(e.extent(r) - 1) * strides[r]`. -/
def LayoutStrideMapping.requiredSpanSize (other : LayoutStrideMapping OtherE) : Nat :=
  if other.extents.rank = 0 then 1
  else if other.extents.space.size = 0 then 0
  else 1 + ((List.range other.extents.rank).map fun r =>
    (other.extents.extent r - 1) * other.strides.getD r 0).sum

/-- [mdspan.layout.stride.obs]/3: `stride(r)` returns `strides_[r]`. -/
def LayoutStrideMapping.strideOf (other : LayoutStrideMapping OtherE) (r : Nat) : Nat :=
  other.strides.getD r 0

/-- Sums of products agree when the factors agree pointwise. -/
theorem sum_mul_congr (n : Nat) (f g : Nat → Nat) (h : ∀ k, k < n → f k = g k) :
    ((List.range n).map f).sum = ((List.range n).map g).sum :=
  congrArg List.sum (List.map_congr_left (fun x hx => h x (List.mem_range.mp hx)))

/-! ## `layout_left::mapping` constructors -/

namespace LayoutLeftMapping

/-- [mdspan.layout.left.cons]/2: `explicit(!is_convertible_v<OtherExtents, extents_type>)`
for the constructor from `mapping<OtherExtents>`; likewise for /3. -/
def consOtherExplicit (L : Lang Ty) (E OtherE : Extents) : Bool :=
  !(L.extentsConvertible E.indexType E.static OtherE.indexType OtherE.static)

/-- [mdspan.layout.left.cons]/5, Constraints: `is_constructible_v<extents_type, OtherExtents>`. -/
def consStrideConstraints (L : Lang Ty) (E : Extents) (other : LayoutStrideMapping OtherE) : Prop :=
  L.extentsConstructible E.indexType E.static other.extents.indexType other.extents.static = true

/-- [mdspan.layout.left.cons]/5, Expects: if `extents_type::rank() > 0`, then
for all `r` in `[0, rank())`, `other.stride(r)` equals
`other.extents().fwd-prod-of-extents(r)`; and `other.required_span_size()` is
representable as `index_type`. -/
def consStrideExpects (E : Extents) (other : LayoutStrideMapping OtherE) : Prop :=
  (E.rank = 0 ∨ ∀ r, r < E.rank → other.strideOf r = other.extents.fwdProdOfExtents r) ∧
    other.requiredSpanSize ≤ E.indexType.max

/-- The precondition implies that the strides of `other` are the product strides
of its own extents at every rank index. -/
theorem consStrideExpects_strides {E : Extents} {other : LayoutStrideMapping OtherE}
    (h : consStrideExpects E other) (hr : E.rank = other.extents.rank) (r : Nat) (hlt : r < other.extents.rank) :
    other.strideOf r = other.extents.fwdProdOfExtents r := by
  rcases h.1 with h0 | hall
  · rw [h0] at hr
    exact absurd hlt (by rw [← hr]; omega)
  · exact hall r (by rw [hr]; exact hlt)

/-- [mdspan.layout.left.cons]/5: `constexpr explicit(seebelow) mapping(const layout_stride::mapping<OtherExtents>& other)`.
Effects: direct-non-list-initializes `extents_` with `other.extents()`, i.e.
`extents_` is the `extents_type` converted from `other.extents()`
(`Extents.fromOther`, which equals `other.extents()` by [mdspan.extents.cons]/1). -/
def consStride (L : Lang Ty) (E : Extents) (other : LayoutStrideMapping OtherE)
    (_hc : consStrideConstraints L E other) (_he : consStrideExpects E other) : LayoutLeftMapping E :=
  ⟨E, rfl⟩

/-- [mdspan.layout.left.cons]/5, Remarks: the expression inside `explicit` is
`!(extents_type::rank() == 0 && is_convertible_v<OtherExtents, extents_type>)`. -/
theorem consStride_explicit (L : Lang Ty) (E : Extents) (OtherE : Extents) :
    LayoutLeftMapping.consStrideExplicit L E OtherE =
      !(E.rank = 0 && L.extentsConvertible E.indexType E.static OtherE.indexType OtherE.static) := rfl

/-- For a rank-0 `extents_type` the constructor is `explicit` unless
`OtherExtents` converts to `extents_type`. -/
theorem consStrideExplicit_rank_zero (L : Lang Ty) (E : Extents) (OtherE : Extents) (h : E.rank = 0) :
    LayoutLeftMapping.consStrideExplicit L E OtherE =
      !(L.extentsConvertible E.indexType E.static OtherE.indexType OtherE.static) := by
  simp only [LayoutLeftMapping.consStrideExplicit, h, decide_true, Bool.true_and]

/-- [mdspan.layout.left.cons]/5: the constructed mapping agrees with `other` on
every index when `extents_` equals `other.extents()` as an `extents` value
(which is what the effects clause achieves through [mdspan.extents.cons]/1). -/
theorem consStride_call_eq (L : Lang Ty) (E : Extents) (other : LayoutStrideMapping OtherE)
    (hc : consStrideConstraints L E other) (he : consStrideExpects E other)
    (hE : E.Eq other.extents) (i : List Nat) (hi : E.space.IsIndex i) :
    (consStride L E other hc he).call i = other.call i := by
  obtain ⟨hr, _⟩ := Extents.eq_iff E other.extents |>.mp hE
  rw [LayoutLeftMapping.call_eq_sum E _ i hi]
  unfold LayoutStrideMapping.call
  rw [hr]
  refine congrArg List.sum (List.map_congr_left (fun k hk => ?_))
  have hkE : k < E.rank := by rw [hr]; exact List.mem_range.mp hk
  have h1 : (consStride L E other hc he).strideOf k = E.fwdProdOfExtents k :=
    LayoutLeftMapping.strideOf_eq _ _ (Nat.le_of_lt hkE)
  rw [h1, Extents.Eq.fwdProdOfExtents hE k,
    ← consStrideExpects_strides he hr k (List.mem_range.mp hk), LayoutStrideMapping.strideOf]

/-- [mdspan.layout.left.cons]/4: the constructor from
`layout_left_padded<S>::mapping`. Constraints: `is-layout-left-padded-mapping-of`
and `is_constructible_v<extents_type, LayoutLeftPaddedMapping::extents_type>`. -/
def consPaddedConstraints (L : Lang Ty) (E : Extents) (S : Nat) (other : LayoutLeftPaddedMapping OtherE S) : Prop :=
  L.extentsConstructible E.indexType E.static other.extents.indexType other.extents.static = true

/-- [mdspan.layout.left.cons]/4, Mandates: if the rank is greater than one,
`Extents::static_extent(0)` is not `dynamic_extent` and the padded mapping's
`static-padding-stride` is not `dynamic_extent`, then they are equal. -/
def consPaddedMandates (E : Extents) (S : Nat) : Prop :=
  1 < E.rank → E.staticExtent 0 ≠ dynamicExtent → S ≠ dynamicExtent → E.staticExtent 0 = S

/-- [mdspan.layout.left.cons]/4, Expects: if `extents_type::rank() > 1`, then
`other.stride(1)` equals `other.extents().extent(0)`, and
`other.required_span_size()` is representable as `index_type`. -/
def consPaddedExpects (E : Extents) (_S : Nat) (other : LayoutLeftPaddedMapping OtherE S) : Prop :=
  (E.rank ≤ 1 ∨ other.stride 1 = other.extents.extent 0) ∧
    other.requiredSpanSize ≤ E.indexType.max

/-- [mdspan.layout.left.cons]/4: `constexpr explicit(!is_convertible_v<..., extents_type>) mapping(const LayoutLeftPaddedMapping&)`.
Effects: `extents_` is `other.extents()`. -/
def consPadded (L : Lang Ty) (E : Extents) (S : Nat) (other : LayoutLeftPaddedMapping OtherE S)
    (_hc : consPaddedConstraints L E S other) (_hm : consPaddedMandates E S)
    (_he : consPaddedExpects E S other) : LayoutLeftMapping E := ⟨E, rfl⟩

/-- [mdspan.layout.left.cons]/4: `explicit(!is_convertible_v<typename LayoutLeftPaddedMapping::extents_type, extents_type>)`. -/
def consPaddedExplicit (L : Lang Ty) (E : Extents) (_S : Nat) (OtherE : Extents) : Bool :=
  !(L.extentsConvertible E.indexType E.static OtherE.indexType OtherE.static)

/-- `consPadded` is a layout_left mapping over the padded mapping's extents. -/
theorem consPadded_extents (L : Lang Ty) (E : Extents) (S : Nat) (other : LayoutLeftPaddedMapping OtherE S)
    (hc : consPaddedConstraints L E S other) (hm : consPaddedMandates E S)
    (he : consPaddedExpects E S other) : (consPadded L E S other hc hm he).extents = E := rfl

end LayoutLeftMapping

/-! ## `layout_right::mapping` constructors -/

namespace LayoutRightMapping

/-- [mdspan.layout.right.cons]/2: `explicit(!is_convertible_v<OtherExtents, extents_type>)`. -/
def consOtherExplicit (L : Lang Ty) (E OtherE : Extents) : Bool :=
  !(L.extentsConvertible E.indexType E.static OtherE.indexType OtherE.static)

/-- [mdspan.layout.right.cons]/5, Constraints: `is_constructible_v<extents_type, OtherExtents>`. -/
def consStrideConstraints (L : Lang Ty) (E : Extents) (other : LayoutStrideMapping OtherE) : Prop :=
  L.extentsConstructible E.indexType E.static other.extents.indexType other.extents.static = true

/-- [mdspan.layout.right.cons]/5, Expects: if `extents_type::rank() > 0`, then
for all `r` in `[0, rank())`, `other.stride(r)` equals
`other.extents().rev-prod-of-extents(r)`; and `other.required_span_size()` is
representable as `index_type`. -/
def consStrideExpects (E : Extents) (other : LayoutStrideMapping OtherE) : Prop :=
  (E.rank = 0 ∨ ∀ r, r < E.rank → other.strideOf r = other.extents.revProdOfExtents r) ∧
    other.requiredSpanSize ≤ E.indexType.max

theorem consStrideExpects_strides {E : Extents} {other : LayoutStrideMapping OtherE}
    (h : consStrideExpects E other) (hr : E.rank = other.extents.rank) (r : Nat) (hlt : r < other.extents.rank) :
    other.strideOf r = other.extents.revProdOfExtents r := by
  rcases h.1 with h0 | hall
  · rw [h0] at hr
    exact absurd hlt (by rw [← hr]; omega)
  · exact hall r (by rw [hr]; exact hlt)

/-- [mdspan.layout.right.cons]/5: `constexpr explicit(seebelow) mapping(const layout_stride::mapping<OtherExtents>& other) noexcept`.
Effects: `extents_` is `other.extents()`. -/
def consStride (L : Lang Ty) (E : Extents) (other : LayoutStrideMapping OtherE)
    (_hc : consStrideConstraints L E other) (_he : consStrideExpects E other) : LayoutRightMapping E :=
  ⟨E, rfl⟩

/-- [mdspan.layout.right.cons]/5, Remarks: `!(extents_type::rank() == 0 && is_convertible_v<OtherExtents, extents_type>)`. -/
theorem consStride_explicit (L : Lang Ty) (E : Extents) (OtherE : Extents) :
    LayoutRightMapping.consStrideExplicit L E OtherE =
      !(E.rank = 0 && L.extentsConvertible E.indexType E.static OtherE.indexType OtherE.static) := rfl

/-- [mdspan.layout.right.cons]/5: the constructed mapping agrees with `other` on
every index when `extents_` equals `other.extents()` as an `extents` value. -/
theorem consStride_call_eq (L : Lang Ty) (E : Extents) (other : LayoutStrideMapping OtherE)
    (hc : consStrideConstraints L E other) (he : consStrideExpects E other)
    (hE : E.Eq other.extents) (i : List Nat) (hi : E.space.IsIndex i) :
    (consStride L E other hc he).call i = other.call i := by
  obtain ⟨hr, _⟩ := Extents.eq_iff E other.extents |>.mp hE
  rw [LayoutRightMapping.call_eq_sum E _ i hi]
  unfold LayoutStrideMapping.call
  rw [hr]
  refine congrArg List.sum (List.map_congr_left (fun k hk => ?_))
  have hkE : k < E.rank := by rw [hr]; exact List.mem_range.mp hk
  have h1 : (consStride L E other hc he).strideOf k = E.revProdOfExtents k :=
    LayoutRightMapping.strideOf_eq _ _ hkE
  rw [h1, Extents.Eq.revProdOfExtents hE k,
    ← consStrideExpects_strides he hr k (List.mem_range.mp hk), LayoutStrideMapping.strideOf]

/-- [mdspan.layout.right.cons]/4: the constructor from
`layout_right_padded<S>::mapping`. -/
def consPaddedConstraints (L : Lang Ty) (E : Extents) (S : Nat) (other : LayoutRightPaddedMapping OtherE S) : Prop :=
  L.extentsConstructible E.indexType E.static other.extents.indexType other.extents.static = true

/-- [mdspan.layout.right.cons]/4, Mandates: if the rank is greater than one,
`Extents::static_extent(rank() - 1)` is not `dynamic_extent` and the padding
stride is not `dynamic_extent`, then they are equal. -/
def consPaddedMandates (E : Extents) (S : Nat) : Prop :=
  1 < E.rank → E.staticExtent (E.rank - 1) ≠ dynamicExtent → S ≠ dynamicExtent →
    E.staticExtent (E.rank - 1) = S

/-- [mdspan.layout.right.cons]/4, Expects: if `extents_type::rank() > 1`, then
`other.stride(extents_type::rank() - 2)` equals `other.extents().extent(rank() - 1)`,
and `other.required_span_size()` is representable as `index_type`. -/
def consPaddedExpects (E : Extents) (_S : Nat) (other : LayoutRightPaddedMapping OtherE S) : Prop :=
  (E.rank ≤ 1 ∨ other.stride (E.rank - 2) = other.extents.extent (E.rank - 1)) ∧
    other.requiredSpanSize ≤ E.indexType.max

/-- [mdspan.layout.right.cons]/4: the constructor itself; effects: `extents_`
is `other.extents()`. -/
def consPadded (L : Lang Ty) (E : Extents) (S : Nat) (other : LayoutRightPaddedMapping OtherE S)
    (_hc : consPaddedConstraints L E S other) (_hm : consPaddedMandates E S)
    (_he : consPaddedExpects E S other) : LayoutRightMapping E := ⟨E, rfl⟩

/-- [mdspan.layout.right.cons]/4: `explicit(!is_convertible_v<typename LayoutRightPaddedMapping::extents_type, extents_type>)`. -/
def consPaddedExplicit (L : Lang Ty) (E : Extents) (_S : Nat) (OtherE : Extents) : Bool :=
  !(L.extentsConvertible E.indexType E.static OtherE.indexType OtherE.static)

theorem consPadded_extents (L : Lang Ty) (E : Extents) (S : Nat) (other : LayoutRightPaddedMapping OtherE S)
    (hc : consPaddedConstraints L E S other) (hm : consPaddedMandates E S)
    (he : consPaddedExpects E S other) : (consPadded L E S other hc hm he).extents = E := rfl

/-- The mandate for `layout_right` is about the last (rightmost) extent: for
`extents` with static extents `[3, 4]` and padding stride `4` it is satisfied. -/
example : LayoutRightMapping.consPaddedMandates (⟨sizeTIndex, [3, 4], []⟩ : Extents) 4 := by
  intro _ _ _
  decide

end LayoutRightMapping

end CppStd.Containers.Part10
