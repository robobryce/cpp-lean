import CppStd.Containers.Part11.Stride

/-!
# [mdspan.layout.leftpad], [mdspan.layout.rightpad]
Class templates `layout_left_padded::mapping` and `layout_right_padded::mapping`

The draft specifies the two class templates by mirror-image text: every
paragraph of [mdspan.layout.rightpad] is the corresponding paragraph of
[mdspan.layout.leftpad] with dimension `0` replaced by `rank_ - 1`,
dimension `1` by `rank_ - 2`, `stride-1` by `stride-rm2`, and `layout_left`
exchanged with `layout_right`.  They are therefore specified together,
generically over a `Side`.
-/

namespace CppStd.Containers.Part11

/-- Which of the two padded layouts: `layout_left_padded`
([mdspan.layout.leftpad]) or `layout_right_padded` ([mdspan.layout.rightpad]). -/
inductive Side where
  | left | right
  deriving Repr, DecidableEq

/-- A condition stated only for the case that a `size_t` quantity "does not
equal `dynamic_extent`": holds vacuously for `none`. -/
def whenStatic (o : Option Nat) (P : Nat → Prop) : Prop :=
  match o with
  | some p => P p
  | none => True

instance (o : Option Nat) (P : Nat → Prop) [∀ n, Decidable (P n)] : Decidable (whenStatic o P) := by
  unfold whenStatic; split <;> infer_instance

namespace Padded

/-- The padded dimension: `0` for `layout_left_padded` (whose padding widens
`extent(0)`, [mdspan.layout.leftpad.overview]/1) and `rank_ - 1` for
`layout_right_padded` ([mdspan.layout.rightpad.overview]/1). -/
def padDim : Side → Nat → Nat
  | .left, _ => 0
  | .right, rank => rank - 1

/-- The dimension whose stride is the padding stride: `stride(1)`
([mdspan.layout.leftpad.overview]/1) or `stride(rank_ - 2)`
([mdspan.layout.rightpad.overview]/1). -/
def strideDim : Side → Nat → Nat
  | .left, _ => 1
  | .right, rank => rank - 2

/-- The extents of all dimensions other than the padded one: `k` in
`[1, rank_)` for left, `[0, rank_ - 1)` for right. -/
def others : Side → List Nat → List Nat
  | .left, l => l.drop 1
  | .right, l => l.dropLast

/-- [mdspan.layout.leftpad.overview]/4, [mdspan.layout.rightpad.overview]/4:
the pack `P_rank`: empty if `rank_` is zero, `0zu` if `rank_` is one,
otherwise `0zu, 1zu, ..., rank_ - 1`. -/
def pRank (rank : Nat) : List Nat := List.range rank

example : pRank 0 = [] ∧ pRank 1 = [0] ∧ pRank 4 = [0, 1, 2, 3] := by decide

/-- A specialization `layout_{left,right}_padded<PaddingValue>::mapping<Extents>`:
`padding_value` (`none` is `dynamic_extent`) and `extents_type`
([mdspan.layout.leftpad.overview], [mdspan.layout.rightpad.overview]
synopses). -/
structure MappingType where
  paddingValue : Option Nat
  extentsType : ExtentsType
  deriving Repr, DecidableEq

/-- Synopsis: `first-static-extent = extents_type::static_extent(0)`
([mdspan.layout.leftpad.overview]) and
`last-static-extent = extents_type::static_extent(rank_ - 1)`
([mdspan.layout.rightpad.overview]). -/
def edgeStaticExtent (side : Side) (T : ExtentsType) : StaticExtent :=
  T.staticExtent (padDim side T.rank)

/-- "The product of `LEAST-MULTIPLE-AT-LEAST(pad, ext.extent(padded dim))`
and all values `ext.extent(k)`" for the other dimensions `k`; `lm` is the
least multiple. -/
def paddedSize (side : Side) (lm : Nat) (ext : List Nat) : Nat := lm * prod (others side ext)

/-- [mdspan.layout.leftpad.overview]/5, [mdspan.layout.rightpad.overview]/5
(*Mandates*), the four bullets:
* if `rank_dynamic() == 0`, the size of the index space `Extents()` is
  representable as `index_type`;
* if `padding_value != dynamic_extent`, it is representable as `index_type`;
* if `rank_ > 1` and neither `padding_value` nor the first/last static extent
  is `dynamic_extent`, `LEAST-MULTIPLE-AT-LEAST` of the two is representable
  as `size_t` and as `index_type`;
* if `rank_ > 1`, `padding_value != dynamic_extent` and all static extents
  are static, the product of that least multiple and the other static
  extents is representable as `size_t` and as `index_type`. -/
def Mandates (C : Ctx) (side : Side) (M : MappingType) : Prop :=
  let T := M.extentsType
  let e := Extents.default T
  (T.rankDynamic = 0 → e.repIndex C e.size) ∧
  whenStatic M.paddingValue (fun p => e.repIndex C p) ∧
  (1 < T.rank → whenStatic M.paddingValue fun p => whenStatic (edgeStaticExtent side T) fun f =>
      C.repSize (leastMultipleAtLeast p f) ∧ e.repIndex C (leastMultipleAtLeast p f)) ∧
  (1 < T.rank → T.rankDynamic = 0 → whenStatic M.paddingValue fun p =>
      let total := paddedSize side (leastMultipleAtLeast p (e.extent (padDim side T.rank))) e.ext
      C.repSize total ∧ e.repIndex C total)

instance (C : Ctx) (side : Side) (M : MappingType) : Decidable (Mandates C side M) := by
  unfold Mandates; infer_instance

/-- [mdspan.layout.leftpad.overview]/2 and /5,
[mdspan.layout.rightpad.overview]/2 and /5 as the translation-time verdict on
a specialization whose `Extents` argument is `arg`. -/
def conformance (C : Ctx) (side : Side) (paddingValue : Option Nat) (arg : TypeArg) : Conformance :=
  match arg with
  | .extents T => if Mandates C side ⟨paddingValue, T⟩ then .wellFormed else .illFormed
  | .other _ => .illFormed

/-- [mdspan.layout.leftpad.overview]/3, [mdspan.layout.rightpad.overview]/3:
the mapping is a trivially copyable type that models `regular`. -/
def typeProperties : TypeProperties :=
  { triviallyCopyable := true, copyable := true, semiregular := true, regular := true }

/-- Synopses of [mdspan.layout.leftpad.overview] and
[mdspan.layout.rightpad.overview]: `is_always_unique()`,
`is_always_strided()`, `is_unique()` and `is_strided()` return `true`. -/
def constantObservers : StrideMapping.ConstantObservers := ⟨true, true, true, true⟩

/-! ## Exposition-only members ([mdspan.layout.leftpad.expo], [mdspan.layout.rightpad.expo]) -/

/-- [mdspan.layout.leftpad.expo]/1, [mdspan.layout.rightpad.expo]/1:
`static-padding-stride` is `0` if `rank_` is zero or one; otherwise
`dynamic_extent` (`none`) if `padding_value` or the first/last static extent
is `dynamic_extent`; otherwise
`LEAST-MULTIPLE-AT-LEAST(padding_value, first/last-static-extent)`. -/
def staticPaddingStride (side : Side) (M : MappingType) : Option Nat :=
  if M.extentsType.rank ≤ 1 then some 0
  else match M.paddingValue, edgeStaticExtent side M.extentsType with
    | some p, some f => some (leastMultipleAtLeast p f)
    | _, _ => none

/-- Abstract state of a padded mapping: its `padding_value`, the
exposition-only `extents_`, and the exposition-only `stride-1`
([mdspan.layout.leftpad.overview]) / `stride-rm2`
([mdspan.layout.rightpad.overview]), whose default member initializer is
`static-padding-stride` (which is `0` whenever a constructor leaves it
untouched, i.e. when `rank_ ≤ 1`). -/
structure Mapping where
  paddingValue : Option Nat
  /-- `extents_` -/
  extents : Extents
  /-- `stride-1` / `stride-rm2` -/
  padStride : Nat
  deriving Repr, DecidableEq

/-- The specialization a mapping object belongs to. -/
def Mapping.type (m : Mapping) : MappingType := ⟨m.paddingValue, m.extents.ty⟩

/-- `rank_`. -/
def Mapping.rank (m : Mapping) : Nat := m.extents.rank

/-! ## Constructors ([mdspan.layout.leftpad.cons], [mdspan.layout.rightpad.cons]) -/

/-- The padding stride a constructor computes from the padded extent `x`:
`x` itself if `padding_value` is `dynamic_extent`, otherwise
`LEAST-MULTIPLE-AT-LEAST(padding_value, x)`
([mdspan.layout.leftpad.cons]/2, [mdspan.layout.rightpad.cons]/2). -/
def padStrideFor (paddingValue : Option Nat) (x : Nat) : Nat :=
  match paddingValue with
  | none => x
  | some p => leastMultipleAtLeast p x

/-- [mdspan.layout.leftpad.cons]/1, [mdspan.layout.rightpad.cons]/1
(*Preconditions* of `mapping(const extents_type& ext)`): the size of the
index space `ext` is representable as `index_type`; and if `rank_ > 1` and
`padding_value != dynamic_extent`, both
`LEAST-MULTIPLE-AT-LEAST(padding_value, ext.extent(padded dim))` and its
product with the other extents are representable as `index_type`. -/
def ExtCtorPre (C : Ctx) (side : Side) (paddingValue : Option Nat) (ext : Extents) : Prop :=
  ext.repIndex C ext.size ∧
  (1 < ext.rank → whenStatic paddingValue fun p =>
    ext.repIndex C (leastMultipleAtLeast p (ext.extent (padDim side ext.rank)))) ∧
  (1 < ext.rank → whenStatic paddingValue fun p =>
    ext.repIndex C
      (paddedSize side (leastMultipleAtLeast p (ext.extent (padDim side ext.rank))) ext.ext))

instance (C : Ctx) (side : Side) (pv : Option Nat) (ext : Extents) :
    Decidable (ExtCtorPre C side pv ext) := by
  unfold ExtCtorPre; infer_instance

/-- [mdspan.layout.leftpad.cons]/2, [mdspan.layout.rightpad.cons]/2
(*Effects*): `extents_` is `ext`; if `rank_ > 1`, the padding stride is
`ext.extent(padded dim)` when `padding_value` is `dynamic_extent` and
`LEAST-MULTIPLE-AT-LEAST(padding_value, ext.extent(padded dim))` otherwise. -/
def extCtor (side : Side) (paddingValue : Option Nat) (ext : Extents) : Mapping :=
  ⟨paddingValue, ext,
    if 1 < ext.rank then padStrideFor paddingValue (ext.extent (padDim side ext.rank)) else 0⟩

/-- Synopses: `constexpr mapping() noexcept : mapping(extents_type{}) {}`. -/
def defaultCtor (side : Side) (M : MappingType) : Mapping :=
  extCtor side M.paddingValue (Extents.default M.extentsType)

/-- [mdspan.layout.leftpad.cons]/4, [mdspan.layout.rightpad.cons]/4
(*Constraints* of `mapping(const extents_type&, OtherIndexType padding)`). -/
def padCtorConstraints (c : IndexConv) : Bool := c.ok

/-- [mdspan.layout.leftpad.cons]/3 and /5, [mdspan.layout.rightpad.cons]/3
and /5 (*Preconditions*), with `pad = extents_type::index-cast(padding)`:
`pad` is representable as `index_type` and greater than zero; if `rank_ > 1`,
`LEAST-MULTIPLE-AT-LEAST(pad, ext.extent(padded dim))` and its product with
the other extents are representable as `index_type`; and if `padding_value`
is not `dynamic_extent` it equals `pad`. -/
def PadCtorPre (C : Ctx) (side : Side) (paddingValue : Option Nat) (ext : Extents)
    (pad : Int) : Prop :=
  let lm := leastMultipleAtLeast pad.toNat (ext.extent (padDim side ext.rank))
  ext.repIndex C pad ∧ 0 < pad ∧
  (1 < ext.rank → ext.repIndex C lm) ∧
  (1 < ext.rank → ext.repIndex C (paddedSize side lm ext.ext)) ∧
  whenStatic paddingValue fun p => (p : Int) = pad

instance (C : Ctx) (side : Side) (pv : Option Nat) (ext : Extents) (pad : Int) :
    Decidable (PadCtorPre C side pv ext pad) := by
  unfold PadCtorPre; infer_instance

/-- [mdspan.layout.leftpad.cons]/6, [mdspan.layout.rightpad.cons]/6
(*Effects*): `extents_` is `ext` and, if `rank_ > 1`, the padding stride is
`LEAST-MULTIPLE-AT-LEAST(pad, ext.extent(padded dim))`. -/
def padCtor (side : Side) (paddingValue : Option Nat) (ext : Extents) (pad : Int) : Mapping :=
  ⟨paddingValue, ext,
    if 1 < ext.rank then leastMultipleAtLeast pad.toNat (ext.extent (padDim side ext.rank))
    else 0⟩

/-- The strides of the unpadded layout of the same side, owned by
[mdspan.layout.left.obs] (`stride(i) = fwd-prod-of-extents(i)`) and
[mdspan.layout.right.obs] (`stride(i) = rev-prod-of-extents(i)`). -/
def plainStride : Side → Extents → Nat → Nat
  | .left, e, r => e.fwdProd r
  | .right, e, r => e.revProd r

/-- [mdspan.layout.leftpad.cons]/7, [mdspan.layout.rightpad.cons]/7
(*Constraints* of the constructor from `layout_left::mapping<OtherExtents>` /
`layout_right::mapping<OtherExtents>`):
`is_constructible_v<extents_type, OtherExtents>`. -/
def plainCtorConstraints (M : MappingType) (O : ExtentsType) : Bool :=
  M.extentsType.constructibleFrom O

/-- [mdspan.layout.leftpad.cons]/8, [mdspan.layout.rightpad.cons]/8
(*Mandates*): if `OtherExtents::rank() > 1`, then
`static-padding-stride == dynamic_extent ||
 OtherExtents::static_extent(padded dim) == dynamic_extent ||
 static-padding-stride == OtherExtents::static_extent(padded dim)`. -/
def plainCtorMandates (side : Side) (M : MappingType) (O : ExtentsType) : Bool :=
  decide (O.rank ≤ 1) ||
    (let sps := staticPaddingStride side M
     let oe := O.staticExtent (padDim side M.extentsType.rank)
     sps.isNone || oe.isNone || sps == oe)

/-- [mdspan.layout.leftpad.cons]/9, [mdspan.layout.rightpad.cons]/9
(*Preconditions*): if `rank_ > 1` and `padding_value != dynamic_extent`,
`other.stride(padding-stride dim)` equals
`LEAST-MULTIPLE-AT-LEAST(padding_value, index-cast(other.extents().extent(padded dim)))`;
and `other.required_span_size()` (the size of `other`'s index space) is
representable as `index_type`. -/
def PlainCtorPre (C : Ctx) (side : Side) (M : MappingType) (other : Extents) : Prop :=
  let rank := M.extentsType.rank
  (1 < rank → whenStatic M.paddingValue fun p =>
    plainStride side other (strideDim side rank) =
      leastMultipleAtLeast p (other.extent (padDim side rank))) ∧
  (Extents.convert M.extentsType other).repIndex C other.size

instance (C : Ctx) (side : Side) (M : MappingType) (other : Extents) :
    Decidable (PlainCtorPre C side M other) := by
  unfold PlainCtorPre; infer_instance

/-- [mdspan.layout.leftpad.cons]/10, [mdspan.layout.rightpad.cons]/10
(*Effects*): equivalent to `mapping(other.extents())`. -/
def plainCtor (side : Side) (M : MappingType) (other : Extents) : Mapping :=
  extCtor side M.paddingValue (Extents.convert M.extentsType other)

/-- Synopses: the constructor from the unpadded layout is
`explicit(!is_convertible_v<OtherExtents, extents_type>)`. -/
def plainCtorExplicit (C : Ctx) (M : MappingType) (O : ExtentsType) : Bool :=
  !M.extentsType.convertibleFrom C O

/-- [mdspan.layout.leftpad.cons]/11, [mdspan.layout.rightpad.cons]/11
(*Constraints* of the constructor from `layout_stride::mapping<OtherExtents>`). -/
def strideCtorConstraints (M : MappingType) (O : ExtentsType) : Bool :=
  M.extentsType.constructibleFrom O

/-- The rank indices `r` over which the third bullet of
[mdspan.layout.leftpad.cons]/12 (`[2, rank_)`) and
[mdspan.layout.rightpad.cons]/12 (`[0, rank_ - 2)`) quantifies. -/
def outerDims : Side → Nat → List Nat
  | .left, rank => (List.range rank).drop 2
  | .right, rank => List.range (rank - 2)

/-- `fwd-prod-of-extents(r)` (left) / `rev-prod-of-extents(r)` (right) of
[mdspan.extents.expo], as used in the same bullet. -/
def sideProd : Side → Extents → Nat → Nat
  | .left, e, r => e.fwdProd r
  | .right, e, r => e.revProd r

/-- [mdspan.layout.leftpad.cons]/12, [mdspan.layout.rightpad.cons]/12
(*Preconditions*):
* if `rank_ > 1` and `padding_value != dynamic_extent`, the padding stride of
  `other` equals `LEAST-MULTIPLE-AT-LEAST(padding_value, extent(padded dim))`;
* if `rank_ > 0`, `other.stride(padded dim)` equals 1;
* if `rank_ > 2`, for every outer dimension `r`, `other.stride(r)` equals
  `(prod-of-extents(r) / extent(padded dim)) * other.stride(padding-stride dim)`;
* `other.required_span_size()` is representable as `index_type`. -/
def StrideCtorPre (C : Ctx) (side : Side) (M : MappingType) (other : StrideMapping) : Prop :=
  let rank := M.extentsType.rank
  let pd := padDim side rank
  let sd := strideDim side rank
  (1 < rank → whenStatic M.paddingValue fun p =>
    other.stride sd = (leastMultipleAtLeast p (other.extents.extent pd) : Nat)) ∧
  (0 < rank → other.stride pd = 1) ∧
  (2 < rank → ∀ r ∈ outerDims side rank,
    other.stride r =
      ((sideProd side other.extents r / other.extents.extent pd : Nat) : Int) * other.stride sd) ∧
  (Extents.convert M.extentsType other.extents).repIndex C other.requiredSpanSize

instance (C : Ctx) (side : Side) (M : MappingType) (other : StrideMapping) :
    Decidable (StrideCtorPre C side M other) := by
  unfold StrideCtorPre; infer_instance

/-- [mdspan.layout.leftpad.cons]/13, [mdspan.layout.rightpad.cons]/13
(*Effects*): `extents_` is `other.extents()` and, if `rank_ > 1`, the
padding stride is `other.stride(padding-stride dim)`. -/
def strideCtor (side : Side) (M : MappingType) (other : StrideMapping) : Mapping :=
  let rank := M.extentsType.rank
  ⟨M.paddingValue, Extents.convert M.extentsType other.extents,
    if 1 < rank then (other.stride (strideDim side rank)).toNat else 0⟩

/-- [mdspan.layout.leftpad.cons]/14, [mdspan.layout.rightpad.cons]/14
(*Remarks*): the `explicit` expression is
`!(rank_ == 0 && is_convertible_v<OtherExtents, extents_type>)`. -/
def strideCtorExplicit (C : Ctx) (M : MappingType) (O : ExtentsType) : Bool :=
  !(M.extentsType.rank == 0 && M.extentsType.convertibleFrom C O)

/-- `is-layout-left-padded-mapping-of` for the left side,
`is-layout-right-padded-mapping-of` for the right ([mdspan.layout.general]/2). -/
def isSamePadded : Side → LayoutKind → Bool
  | .left, k => k.isLeftPadded
  | .right, k => k.isRightPadded

/-- The mirror-image test, or `is-mapping-of` the opposite unpadded layout:
the first bullet of [mdspan.layout.leftpad.cons]/20 and
[mdspan.layout.rightpad.cons]/20. -/
def isOppositeLayout : Side → LayoutKind → Bool
  | .left, k => k.isRightPadded || k == .right
  | .right, k => k.isLeftPadded || k == .left

/-- [mdspan.layout.leftpad.cons]/15, [mdspan.layout.rightpad.cons]/15
(*Constraints* of the constructor from a padded mapping of the same side):
it is such a mapping and its extents type is constructible to
`extents_type`. -/
def samePaddedCtorConstraints (side : Side) (M : MappingType) (kind : LayoutKind)
    (O : ExtentsType) : Bool :=
  isSamePadded side kind && M.extentsType.constructibleFrom O

/-- [mdspan.layout.leftpad.cons]/16, [mdspan.layout.rightpad.cons]/16
(*Mandates*): if `rank_ > 1`, then `padding_value == dynamic_extent ||
Other::padding_value == dynamic_extent || padding_value == Other::padding_value`. -/
def samePaddedCtorMandates (M : MappingType) (otherPadding : Option Nat) : Bool :=
  decide (M.extentsType.rank ≤ 1) ||
    M.paddingValue.isNone || otherPadding.isNone || M.paddingValue == otherPadding

/-- [mdspan.layout.leftpad.cons]/17, [mdspan.layout.rightpad.cons]/17
(*Preconditions*): if `rank_ > 1` and `padding_value != dynamic_extent`,
`other.stride(padding-stride dim)` equals
`LEAST-MULTIPLE-AT-LEAST(padding_value, index-cast(other.extent(padded dim)))`;
and `other.required_span_size()` is representable as `index_type`. -/
def SamePaddedCtorPre (C : Ctx) (side : Side) (M : MappingType) (other : MappingView) : Prop :=
  let rank := M.extentsType.rank
  (1 < rank → whenStatic M.paddingValue fun p =>
    other.stride (strideDim side rank) =
      (leastMultipleAtLeast p (other.extents.extent (padDim side rank)) : Nat)) ∧
  (Extents.convert M.extentsType other.extents).repIndex C other.requiredSpanSize

instance (C : Ctx) (side : Side) (M : MappingType) (other : MappingView) :
    Decidable (SamePaddedCtorPre C side M other) := by
  unfold SamePaddedCtorPre; infer_instance

/-- [mdspan.layout.leftpad.cons]/18, [mdspan.layout.rightpad.cons]/18
(*Effects*): `extents_` is `other.extents()` and, if `rank_ > 1`, the padding
stride is `other.stride(padding-stride dim)`. -/
def samePaddedCtor (side : Side) (M : MappingType) (other : MappingView) : Mapping :=
  let rank := M.extentsType.rank
  ⟨M.paddingValue, Extents.convert M.extentsType other.extents,
    if 1 < rank then (other.stride (strideDim side rank)).toNat else 0⟩

/-- [mdspan.layout.leftpad.cons]/19, [mdspan.layout.rightpad.cons]/19
(*Remarks*): the `explicit` expression is
`!is_convertible_v<Other::extents_type, extents_type> || rank_ > 1 &&
(padding_value != dynamic_extent || Other::padding_value == dynamic_extent)`. -/
def samePaddedCtorExplicit (C : Ctx) (M : MappingType) (O : ExtentsType)
    (otherPadding : Option Nat) : Bool :=
  !M.extentsType.convertibleFrom C O ||
    (decide (1 < M.extentsType.rank) && (M.paddingValue.isSome || otherPadding.isNone))

/-- [mdspan.layout.leftpad.cons]/20, [mdspan.layout.rightpad.cons]/20
(*Constraints* of the constructor from a mapping of the opposite side): the
argument is a padded mapping of the opposite side or the opposite unpadded
layout; `rank_` is zero or one; and its extents type is constructible to
`extents_type`. -/
def oppositeCtorConstraints (side : Side) (M : MappingType) (kind : LayoutKind)
    (O : ExtentsType) : Bool :=
  isOppositeLayout side kind && decide (M.extentsType.rank ≤ 1) &&
    M.extentsType.constructibleFrom O

/-- [mdspan.layout.leftpad.cons]/21, [mdspan.layout.rightpad.cons]/21
(*Preconditions*): `other.required_span_size()` is representable as
`index_type`. -/
def OppositeCtorPre (C : Ctx) (M : MappingType) (other : MappingView) : Prop :=
  (Extents.convert M.extentsType other.extents).repIndex C other.requiredSpanSize

instance (C : Ctx) (M : MappingType) (other : MappingView) :
    Decidable (OppositeCtorPre C M other) := by
  unfold OppositeCtorPre; infer_instance

/-- [mdspan.layout.leftpad.cons]/22, [mdspan.layout.rightpad.cons]/22
(*Effects*): `extents_` is `other.extents()`; the padding stride keeps its
default member initializer, `static-padding-stride`, which is 0 because
`rank_ ≤ 1`. -/
def oppositeCtor (M : MappingType) (other : MappingView) : Mapping :=
  ⟨M.paddingValue, Extents.convert M.extentsType other.extents, 0⟩

/-- [mdspan.layout.leftpad.cons]/23, [mdspan.layout.rightpad.cons]/23
(*Remarks*): the `explicit` expression is
`!is_convertible_v<Other::extents_type, extents_type>`. -/
def oppositeCtorExplicit (C : Ctx) (M : MappingType) (O : ExtentsType) : Bool :=
  !M.extentsType.convertibleFrom C O

/-- The constructors declared in the synopses of
[mdspan.layout.leftpad.overview] and [mdspan.layout.rightpad.overview]. -/
inductive Ctor where
  | default | copy | extents | extentsPadding | plainLayout | layoutStride
  | samePadded | oppositePadded
  deriving Repr, DecidableEq

/-- Synopses: which constructors are declared `noexcept`: the default and
copy constructors and the one from the opposite-side mapping. -/
def Ctor.isNoexcept : Ctor → Bool
  | .default | .copy | .oppositePadded => true
  | _ => false

/-! ## Observers ([mdspan.layout.leftpad.obs], [mdspan.layout.rightpad.obs]) -/

/-- [mdspan.layout.leftpad.obs]/8, [mdspan.layout.rightpad.obs]/8
(*Preconditions* of `stride(r)`): `r` is smaller than `rank_`. -/
def StridePre (m : Mapping) (r : Nat) : Prop := r < m.rank

instance (m : Mapping) (r : Nat) : Decidable (StridePre m r) := inferInstanceAs (Decidable (_ < _))

/-- [mdspan.layout.leftpad.obs]/9: `stride(r)` is 1 if `r` is zero,
`stride-1` if `r` is one, otherwise the product of `stride-1` and
`extents_.extent(k)` for `k` in `[1, r)`.
[mdspan.layout.rightpad.obs]/9: 1 if `r` is `rank_ - 1`, `stride-rm2` if `r`
is `rank_ - 2`, otherwise the product of `stride-rm2` and `extents_.extent(k)`
for `k` in `[r + 1, rank_ - 1)`. -/
def stride (side : Side) (m : Mapping) (r : Nat) : Nat :=
  match side with
  | .left =>
    if r = 0 then 1 else if r = 1 then m.padStride
    else m.padStride * prod ((m.extents.ext.take r).drop 1)
  | .right =>
    if r = m.rank - 1 then 1 else if r = m.rank - 2 then m.padStride
    else m.padStride * prod ((m.extents.ext.take (m.rank - 1)).drop (r + 1))

/-- [mdspan.layout.leftpad.obs]/1, [mdspan.layout.rightpad.obs]/1:
`strides()` returns `array<index_type, rank_>({stride(P_rank)...})`. -/
def strides (side : Side) (m : Mapping) : List Int :=
  (pRank m.rank).map fun r => (stride side m r : Int)

/-- [mdspan.layout.leftpad.obs]/3, [mdspan.layout.rightpad.obs]/3
(*Constraints* of `operator()`). -/
def applyConstraints (rank : Nat) (indices : List IndexConv) : Bool :=
  indices.length == rank && indices.all IndexConv.ok

/-- [mdspan.layout.leftpad.obs]/4, [mdspan.layout.rightpad.obs]/4
(*Preconditions* of `operator()`): `index-cast(idxs)` is a multidimensional
index in `extents()`. -/
def ApplyPre (m : Mapping) (idxs : List Int) : Prop := m.extents.IsMultiIndex idxs

instance (m : Mapping) (idxs : List Int) : Decidable (ApplyPre m idxs) :=
  inferInstanceAs (Decidable (Extents.IsMultiIndex _ _))

/-- [mdspan.layout.leftpad.obs]/5, [mdspan.layout.rightpad.obs]/5:
`operator()` returns
`((static_cast<index_type>(idxs) * stride(P_rank)) + ... + 0)`. -/
def apply (side : Side) (m : Mapping) (idxs : List Int) : Int := dot idxs (strides side m)

/-- [mdspan.layout.leftpad.obs]/2, [mdspan.layout.rightpad.obs]/2:
`required_span_size()` is 0 if the index space `extents_` is empty, otherwise
`(*this)(extents_.extent(P_rank) - index_type(1)...) + 1`. -/
def requiredSpanSize (side : Side) (m : Mapping) : Int :=
  if m.extents.size = 0 then 0
  else apply side m (m.extents.ext.map fun (x : Nat) => (x : Int) - 1) + 1

/-- [mdspan.layout.leftpad.obs]/6, [mdspan.layout.rightpad.obs]/6:
`is_always_exhaustive()` is `true` if `rank_` is zero or one; otherwise, if
neither `static-padding-stride` nor the first/last static extent is
`dynamic_extent`, whether they are equal; otherwise `false`. -/
def isAlwaysExhaustive (side : Side) (M : MappingType) : Bool :=
  if M.extentsType.rank ≤ 1 then true
  else match staticPaddingStride side M, edgeStaticExtent side M.extentsType with
    | some s, some f => s == f
    | _, _ => false

/-- [mdspan.layout.leftpad.obs]/7: `is_exhaustive()` is `true` if `rank_` is
zero or one, otherwise `extents_.extent(0) == stride(1)`;
[mdspan.layout.rightpad.obs]/7: otherwise
`extents_.extent(rank_ - 1) == stride(rank_ - 2)`. -/
def isExhaustive (side : Side) (m : Mapping) : Bool :=
  decide (m.rank ≤ 1) ||
    m.extents.extent (padDim side m.rank) == stride side m (strideDim side m.rank)

/-- [mdspan.layout.leftpad.obs]/10, [mdspan.layout.rightpad.obs]/10
(*Constraints* of `operator==`): the other operand is a padded mapping of the
same side with the same rank. -/
def eqConstraints (side : Side) (M : MappingType) (kind : LayoutKind) (O : ExtentsType) : Bool :=
  isSamePadded side kind && O.rank == M.extentsType.rank

/-- [mdspan.layout.leftpad.obs]/11, [mdspan.layout.rightpad.obs]/11:
`x == y` is `true` iff `x.extents() == y.extents()` and
`rank_ < 2 || x.stride(sd) == y.stride(sd)` for the padding-stride
dimension `sd`. -/
def eq (side : Side) (x : Mapping) (y : MappingView) : Bool :=
  x.extents.eqv y.extents &&
    (decide (x.rank < 2) ||
      (stride side x (strideDim side x.rank) : Int) == y.stride (strideDim side x.rank))

/-- A padded mapping seen through the layout mapping interface
([mdspan.layout.reqmts]). -/
def toView (side : Side) (m : Mapping) : MappingView where
  kind := match side with
    | .left => .leftPadded m.paddingValue
    | .right => .rightPadded m.paddingValue
  extents := m.extents
  apply := apply side m
  stride := fun r => stride side m r
  requiredSpanSize := requiredSpanSize side m
  isAlwaysUnique := true
  isAlwaysExhaustive := isAlwaysExhaustive side m.type
  isAlwaysStrided := true

/-! ## Checks -/

private def intExt (ext : List Nat) : Extents := ⟨⟨.int, ext.map fun _ => none⟩, ext⟩

-- layout_left_padded<4> over a 3 × 5 × 2 index space: columns padded to 4
#guard (extCtor .left (some 4) (intExt [3, 5, 2])).padStride = 4
#guard strides .left (extCtor .left (some 4) (intExt [3, 5, 2])) = [1, 4, 20]
#guard requiredSpanSize .left (extCtor .left (some 4) (intExt [3, 5, 2])) = 39
#guard apply .left (extCtor .left (some 4) (intExt [3, 5, 2])) [2, 4, 1] = 38
#guard !isExhaustive .left (extCtor .left (some 4) (intExt [3, 5, 2]))
#guard ExtCtorPre sampleCtx .left (some 4) (intExt [3, 5, 2])
-- dynamic padding value: no padding is added, the layout is that of layout_left
#guard strides .left (extCtor .left none (intExt [3, 5, 2])) = [1, 3, 15]
#guard isExhaustive .left (extCtor .left none (intExt [3, 5, 2]))
#guard requiredSpanSize .left (extCtor .left none (intExt [3, 5, 2])) = 30
-- layout_right_padded<4> over 2 × 5 × 3: rows padded to 4
#guard (extCtor .right (some 4) (intExt [2, 5, 3])).padStride = 4
#guard strides .right (extCtor .right (some 4) (intExt [2, 5, 3])) = [20, 4, 1]
#guard requiredSpanSize .right (extCtor .right (some 4) (intExt [2, 5, 3])) = 39
#guard strides .right (extCtor .right none (intExt [2, 5, 3])) = [15, 3, 1]
#guard isExhaustive .right (extCtor .right none (intExt [2, 5, 3]))
-- rank 0 and rank 1: the padding stride is unused
#guard strides .left (extCtor .left (some 4) (intExt [7])) = [1]
#guard requiredSpanSize .left (extCtor .left (some 4) (intExt [7])) = 7
#guard requiredSpanSize .right (extCtor .right (some 4) (intExt [])) = 1
#guard requiredSpanSize .left (extCtor .left (some 4) (intExt [3, 0])) = 0
-- constructor with a run-time padding
#guard PadCtorPre sampleCtx .left none (intExt [3, 5]) 8
#guard (padCtor .left none (intExt [3, 5]) 8).padStride = 8
#guard ¬ PadCtorPre sampleCtx .left (some 4) (intExt [3, 5]) 8
#guard ¬ PadCtorPre sampleCtx .left none (intExt [3, 5]) 0
-- static-padding-stride and is_always_exhaustive
#guard staticPaddingStride .left ⟨some 4, ⟨.int, [some 3, none]⟩⟩ = some 4
#guard staticPaddingStride .left ⟨some 4, ⟨.int, [none, some 3]⟩⟩ = none
#guard staticPaddingStride .right ⟨some 4, ⟨.int, [none, some 3]⟩⟩ = some 4
#guard staticPaddingStride .left ⟨none, ⟨.int, [some 3]⟩⟩ = some 0
#guard isAlwaysExhaustive .left ⟨some 4, ⟨.int, [some 8, none]⟩⟩
#guard !isAlwaysExhaustive .left ⟨some 4, ⟨.int, [some 3, none]⟩⟩
#guard !isAlwaysExhaustive .left ⟨none, ⟨.int, [some 3, none]⟩⟩
#guard isAlwaysExhaustive .right ⟨none, ⟨.int, [some 3]⟩⟩
-- Mandates
#guard Mandates sampleCtx .left ⟨some 4, ⟨.int, [some 3, some 5]⟩⟩
#guard ¬ Mandates sampleCtx .left ⟨some (2 ^ 40), ⟨.int, [none, none]⟩⟩
#guard ¬ Mandates sampleCtx .left ⟨some 65536, ⟨.int, [some 3, some 65536]⟩⟩
#guard conformance sampleCtx .right (some 4) (.other ⟨0⟩) = .illFormed
-- conversions
#guard PlainCtorPre sampleCtx .left ⟨some 4, ⟨.int, [none, none]⟩⟩ (intExt [8, 5])
#guard ¬ PlainCtorPre sampleCtx .left ⟨some 4, ⟨.int, [none, none]⟩⟩ (intExt [3, 5])
#guard plainCtorMandates .left ⟨some 4, ⟨.int, [some 8, none]⟩⟩ ⟨.int, [some 8, none]⟩
#guard !plainCtorMandates .left ⟨some 4, ⟨.int, [none, none]⟩⟩ ⟨.int, [some 8, none]⟩ = false
#guard StrideCtorPre sampleCtx .left ⟨some 4, ⟨.int, [none, none, none]⟩⟩
  ⟨intExt [3, 5, 2], [1, 4, 20]⟩
#guard ¬ StrideCtorPre sampleCtx .left ⟨some 4, ⟨.int, [none, none, none]⟩⟩
  ⟨intExt [3, 5, 2], [1, 4, 24]⟩
#guard StrideCtorPre sampleCtx .right ⟨some 4, ⟨.int, [none, none, none]⟩⟩
  ⟨intExt [2, 5, 3], [20, 4, 1]⟩
#guard strideCtor .left ⟨some 4, ⟨.int, [none, none, none]⟩⟩ ⟨intExt [3, 5, 2], [1, 4, 20]⟩ =
  extCtor .left (some 4) (intExt [3, 5, 2])
#guard eq .left (extCtor .left (some 4) (intExt [3, 5]))
  (toView .left (padCtor .left none (intExt [3, 5]) 4))
#guard !eq .left (extCtor .left (some 4) (intExt [3, 5]))
  (toView .left (padCtor .left none (intExt [3, 5]) 8))
#guard samePaddedCtorExplicit sampleCtx ⟨some 4, ⟨.int, [none, none]⟩⟩ ⟨.int, [none, none]⟩ none
#guard !samePaddedCtorExplicit sampleCtx ⟨none, ⟨.int, [none, none]⟩⟩ ⟨.int, [none, none]⟩
  (some 4)
#guard oppositeCtorConstraints .left ⟨some 4, ⟨.int, [none]⟩⟩ (.rightPadded none) ⟨.int, [some 3]⟩
#guard !oppositeCtorConstraints .left ⟨some 4, ⟨.int, [none, none]⟩⟩ .right ⟨.int, [none, none]⟩

/-! ## Derived properties -/

theorem getD_of_wf : ∀ {st : List StaticExtent} {ext : List Nat} {r f : Nat},
    ext.length = st.length →
    (st.zip ext).all (fun (s, x) => s.isNone || s == some x) = true →
    st.getD r none = some f → ext.getD r 0 = f
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | s :: st, x :: ext, 0, f, _, hall, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    simp at h
    subst h
    have h1 := hall.1
    simp at h1
    simp [h1]
  | s :: st, x :: ext, r + 1, f, hl, hall, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    simpa using getD_of_wf (st := st) (ext := ext) (r := r) (by simpa using hl) hall.2
      (by simpa using h)

/-- [mdspan.layout.leftpad.expo]/2, [mdspan.layout.rightpad.expo]/2
(*Recommended practice*: "implementations should not store this value if
`static-padding-stride` is not `dynamic_extent`"): this is sound for the
constructor from extents, because the padding stride it establishes is then
always the compile-time constant `static-padding-stride`. -/
theorem extCtor_padStride_eq_static {side : Side} {pv : Option Nat} {ext : Extents}
    (hwf : ext.WF) {v : Nat} (h : staticPaddingStride side ⟨pv, ext.ty⟩ = some v) :
    (extCtor side pv ext).padStride = v := by
  unfold staticPaddingStride at h
  simp only [extCtor, Extents.rank]
  by_cases hr : ext.ty.rank ≤ 1
  · have : ¬ 1 < ext.ty.rank := by omega
    simp only [hr, ite_true, Option.some.injEq] at h
    simp [this, h]
  · have hr' : 1 < ext.ty.rank := by omega
    simp only [hr, ite_false] at h
    simp only [hr', ite_true]
    cases pv with
    | none => simp at h
    | some p =>
      cases hf : edgeStaticExtent side ext.ty with
      | none => simp [hf] at h
      | some f =>
        simp only [hf, Option.some.injEq] at h
        have := getD_of_wf hwf.1 hwf.2 hf
        simp only [padStrideFor, Extents.extent]
        rw [this]; exact h

/-- [mdspan.layout.leftpad.overview]/1: with no padding (padding stride equal
to `extent(0)`), `layout_left_padded` has the strides of
`layout_left::mapping`, i.e. `fwd-prod-of-extents(r)`. -/
theorem stride_left_eq_fwdProd {m : Mapping} (hne : m.extents.ext ≠ [])
    (h : m.padStride = m.extents.extent 0) (r : Nat) :
    stride .left m r = m.extents.fwdProd r := by
  cases hx : m.extents.ext with
  | nil => exact absurd hx hne
  | cons a t =>
    simp only [Extents.extent, hx, List.getD_cons_zero] at h
    simp only [stride, Extents.fwdProd, hx, h]
    match r with
    | 0 => simp [prod]
    | 1 => simp [prod]
    | r + 2 => simp [prod]

/-- [mdspan.layout.leftpad.overview]/3, [mdspan.layout.rightpad.overview]/3
(`regular`): `operator==` is reflexive. -/
theorem eq_refl (side : Side) (m : Mapping) : eq side m (toView side m) = true := by
  simp [eq, toView, Extents.eqv]

/-- [mdspan.layout.leftpad.obs]/11, [mdspan.layout.rightpad.obs]/11 between
two padded mappings of the same side: equality of the extents and, for rank
at least 2, of the padding strides. -/
theorem eq_toView_iff (side : Side) (x y : Mapping) :
    eq side x (toView side y) = true ↔
      x.extents.ext = y.extents.ext ∧
        (x.rank < 2 ∨ stride side x (strideDim side x.rank) =
          stride side y (strideDim side x.rank)) := by
  simp only [eq, toView, Extents.eqv, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.imp id (fun h => by exact_mod_cast h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.imp id (fun h => by exact_mod_cast h)⟩

/-- The layout mapping requirement that `required_span_size()` bounds the
mapped indices ([mdspan.layout.reqmts]) holds for both padded layouts: every
multidimensional index in `extents()` is mapped into
`[0, required_span_size())`. -/
theorem apply_lt_requiredSpanSize (side : Side) (m : Mapping) {idxs : List Int}
    (hi : ApplyPre m idxs) :
    0 ≤ apply side m idxs ∧ apply side m idxs < requiredSpanSize side m := by
  have hs : ∀ x ∈ strides side m, (0 : Int) ≤ x := by
    intro x hx
    simp only [strides, List.mem_map] at hx
    obtain ⟨r, _, rfl⟩ := hx
    exact Int.natCast_nonneg _
  have hb := StrideMapping.dot_bounds hi hs
  have hpos := InBounds.prod_pos hi
  have hsz : m.extents.size ≠ 0 := by unfold Extents.size; omega
  simp only [requiredSpanSize, hsz, ite_false, apply]
  omega

end Padded

/-! ## The two class templates -/

/-- [mdspan.layout.leftpad]: `layout_left_padded<PaddingValue>::mapping<Extents>`
is the padded mapping of side `left`: padded dimension 0, padding stride
`stride-1 = stride(1)`. -/
abbrev LeftPaddedMapping := Padded.Mapping

/-- [mdspan.layout.rightpad]:
`layout_right_padded<PaddingValue>::mapping<Extents>` is the padded mapping
of side `right`: padded dimension `rank_ - 1`, padding stride
`stride-rm2 = stride(rank_ - 2)`. -/
abbrev RightPaddedMapping := Padded.Mapping

namespace LeftPaddedMapping
/-- [mdspan.layout.leftpad.obs]/9: `stride(r)`. -/
abbrev stride (m : LeftPaddedMapping) (r : Nat) : Nat := Padded.stride .left m r
/-- [mdspan.layout.leftpad.obs]/5: `operator()`. -/
abbrev apply (m : LeftPaddedMapping) (i : List Int) : Int := Padded.apply .left m i
/-- [mdspan.layout.leftpad.obs]/2: `required_span_size()`. -/
abbrev requiredSpanSize (m : LeftPaddedMapping) : Int := Padded.requiredSpanSize .left m
/-- [mdspan.layout.leftpad.obs]/7: `is_exhaustive()`. -/
abbrev isExhaustive (m : LeftPaddedMapping) : Bool := Padded.isExhaustive .left m
end LeftPaddedMapping

namespace RightPaddedMapping
/-- [mdspan.layout.rightpad.obs]/9: `stride(r)`. -/
abbrev stride (m : RightPaddedMapping) (r : Nat) : Nat := Padded.stride .right m r
/-- [mdspan.layout.rightpad.obs]/5: `operator()`. -/
abbrev apply (m : RightPaddedMapping) (i : List Int) : Int := Padded.apply .right m i
/-- [mdspan.layout.rightpad.obs]/2: `required_span_size()`. -/
abbrev requiredSpanSize (m : RightPaddedMapping) : Int := Padded.requiredSpanSize .right m
/-- [mdspan.layout.rightpad.obs]/7: `is_exhaustive()`. -/
abbrev isExhaustive (m : RightPaddedMapping) : Bool := Padded.isExhaustive .right m
end RightPaddedMapping

end CppStd.Containers.Part11
