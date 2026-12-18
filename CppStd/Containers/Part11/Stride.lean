import CppStd.Containers.Part11.Basic

/-!
# [mdspan.layout.stride] Class template `layout_stride::mapping`
-/

namespace CppStd.Containers.Part11

/-! ## [mdspan.layout.stride.overview] -/

/-- A type used as a template argument, as far as `is-extents`
([mdspan.layout.stride.expo]/3) can tell: either a specialization
`extents<IndexType, Args...>` or some other type. -/
inductive TypeArg where
  | extents (T : ExtentsType)
  | other (id : EntityId)
  deriving Repr, DecidableEq

/-- [mdspan.layout.stride.expo]/3: the exposition-only variable template
`is-extents<T>`: `true` exactly for specializations of `extents`. -/
def isExtents : TypeArg → Bool
  | .extents _ => true
  | .other _ => false

/-- [mdspan.layout.stride.overview]/2, [mdspan.layout.leftpad.overview]/2,
[mdspan.layout.rightpad.overview]/2: if the template argument `Extents` of
the mapping is not a specialization of `extents`, the program is
ill-formed. -/
def extentsArgConformance (arg : TypeArg) : Conformance :=
  if isExtents arg then .wellFormed else .illFormed

example : extentsArgConformance (.extents ⟨.int, [none, some 3]⟩) = .wellFormed := by decide
example : extentsArgConformance (.other ⟨7⟩) = .illFormed := by decide

/-- [mdspan.layout.stride.overview]/1 and synopsis: `layout_stride` provides
a layout mapping "where the strides are user-defined": the abstract state of
`layout_stride::mapping<Extents>` is the exposition-only members `extents_`
and `strides_`, the latter an arbitrary user-supplied array. -/
structure StrideMapping where
  /-- `extents_` -/
  extents : Extents
  /-- `strides_`, an `array<index_type, rank_>` -/
  strides : List Int
  deriving Repr, DecidableEq

namespace StrideMapping

/-- Class invariant implied by the synopsis: `strides_` has `rank_`
elements and `extents_` is a valid `extents_type` object. -/
def WF (m : StrideMapping) : Prop := m.extents.WF ∧ m.strides.length = m.extents.ext.length

instance (m : StrideMapping) : Decidable m.WF := inferInstanceAs (Decidable (_ ∧ _))

/-- [mdspan.layout.stride.overview] synopsis: `rank_ = extents_type::rank()`. -/
def rank (m : StrideMapping) : Nat := m.extents.rank

/-- [mdspan.layout.stride.overview]/3: `layout_stride::mapping<E>` is a
trivially copyable type that models `regular`. -/
def typeProperties : TypeProperties :=
  { triviallyCopyable := true, copyable := true, semiregular := true, regular := true }

/-- [mdspan.layout.stride.overview]/4 (*Mandates*): if
`Extents::rank_dynamic() == 0`, the size of the multidimensional index space
`Extents()` is representable as a value of type `Extents::index_type`. -/
def Mandates (C : Ctx) (T : ExtentsType) : Prop :=
  T.rankDynamic = 0 → (Extents.default T).repIndex C (Extents.default T).size

instance (C : Ctx) (T : ExtentsType) : Decidable (Mandates C T) :=
  inferInstanceAs (Decidable (_ → _))

/-- [mdspan.layout.stride.overview]/2 and /4 as a translation-time verdict on
the specialization `layout_stride::mapping<Extents>`. -/
def conformance (C : Ctx) (arg : TypeArg) : Conformance :=
  match arg with
  | .extents T => if Mandates C T then .wellFormed else .illFormed
  | .other _ => .illFormed

/-- [mdspan.layout.stride.overview] synopsis: the members defined in the
class body with constant results: `is_always_unique()`, `is_always_strided()`,
`is_unique()` and `is_strided()` all return `true`. -/
structure ConstantObservers where
  isAlwaysUnique : Bool
  isAlwaysStrided : Bool
  isUnique : Bool
  isStrided : Bool
  deriving Repr, DecidableEq

/-- The values the synopsis gives to the constant observers. -/
def constantObservers : ConstantObservers := ⟨true, true, true, true⟩

/-- [mdspan.layout.stride.overview] synopsis: `stride(i)` returns
`strides_[i]`. -/
def stride (m : StrideMapping) (i : Nat) : Int := m.strides.getD i 0

end StrideMapping

/-! ## [mdspan.layout.stride.expo] -/

/-- [mdspan.layout.stride.expo]/1: `REQUIRED-SPAN-SIZE(e, strides)` is `1` if
`e.rank() == 0`; otherwise `0` if the size of the index space `e` is 0;
otherwise 1 plus the sum of the products of `(e.extent(r) - 1)` and
`index-cast(strides[r])` over all `r` in `[0, e.rank())`.  Strides are given
already converted by `index-cast` ([mdspan.extents.expo]). -/
def requiredSpanSizeOf (e : Extents) (strides : List Int) : Int :=
  if e.rank = 0 then 1
  else if e.size = 0 then 0
  else 1 + dot (e.ext.map fun (x : Nat) => (x : Int) - 1) strides

/-- [mdspan.layout.stride.expo]/2: `OFFSET(m)` is `m()` if the rank is 0;
otherwise `0` if the size of the index space is 0; otherwise `m(z...)` for the
multidimensional index `z` all of whose elements are 0. -/
def offsetOf (m : MappingView) : Int :=
  if m.extents.rank = 0 then m.apply []
  else if m.extents.size = 0 then 0
  else m.apply (List.replicate m.extents.rank 0)

/-- A static member function `M::f()` as inspected by `layout-mapping-alike`:
whether `{ M::f() } -> same_as<bool>` holds, whether the call is a constant
expression (so that `bool_constant<M::f()>::value` is valid), and its value. -/
structure StaticBoolMember where
  returnsBool : Bool
  isConstantExpression : Bool
  value : Bool
  deriving Repr, DecidableEq

/-- What `layout-mapping-alike` looks at in a type `M`: the nested type
`M::extents_type` and the three static member functions, each of which may be
absent. -/
structure MappingTypeDesc where
  kind : LayoutKind
  extentsType : Option TypeArg
  isAlwaysStrided : Option StaticBoolMember
  isAlwaysExhaustive : Option StaticBoolMember
  isAlwaysUnique : Option StaticBoolMember
  deriving Repr, DecidableEq

/-- [mdspan.layout.stride.expo]/4: the exposition-only concept
`layout-mapping-alike<M>`: `is-extents<M::extents_type>`, the three
`is_always_*` static member functions exist, return exactly `bool`, and are
usable in constant expressions. -/
def layoutMappingAlike (M : MappingTypeDesc) : Bool :=
  (match M.extentsType with | some t => isExtents t | none => false) &&
  [M.isAlwaysStrided, M.isAlwaysExhaustive, M.isAlwaysUnique].all fun
    | some f => f.returnsBool && f.isConstantExpression
    | none => false

/-- The description of a well-behaved mapping type, for checks. -/
def MappingTypeDesc.ofFlags (kind : LayoutKind) (T : ExtentsType)
    (strided exhaustive unique : Bool) : MappingTypeDesc :=
  ⟨kind, some (.extents T), some ⟨true, true, strided⟩, some ⟨true, true, exhaustive⟩,
    some ⟨true, true, unique⟩⟩

example : layoutMappingAlike (.ofFlags .left ⟨.int, [none]⟩ true true true) = true := by decide
/-- [mdspan.layout.stride.expo]/4 note: a non-`bool` return type or a
non-constant function fails the concept. -/
example : layoutMappingAlike
    { MappingTypeDesc.ofFlags .other ⟨.int, [none]⟩ true true true with
      isAlwaysUnique := some ⟨false, true, true⟩ } = false := by decide
example : layoutMappingAlike
    { MappingTypeDesc.ofFlags .other ⟨.int, [none]⟩ true true true with
      extentsType := some (.other ⟨0⟩) } = false := by decide

/-! ## [mdspan.layout.stride.cons] -/

namespace StrideMapping

/-- [mdspan.layout.right.obs] (owning subclause): for `layout_right::mapping`,
`required_span_size()` is the size of the index space and `stride(d)` is
`rev-prod-of-extents(d)`.  Needed by the default constructor. -/
def layoutRightStride (e : Extents) (d : Nat) : Int := e.revProd d

/-- [mdspan.layout.stride.cons]/1 (*Preconditions* of `mapping()`):
`layout_right::mapping<extents_type>().required_span_size()` is representable
as a value of type `index_type`. -/
def defaultCtorPre (C : Ctx) (T : ExtentsType) : Prop :=
  (Extents.default T).repIndex C (Extents.default T).size

instance (C : Ctx) (T : ExtentsType) : Decidable (defaultCtorPre C T) :=
  inferInstanceAs (Decidable (Extents.repIndex _ _ _))

/-- [mdspan.layout.stride.cons]/2 (*Effects* of `mapping()`): `extents_` is
`extents_type()` and `strides_[d]` is
`layout_right::mapping<extents_type>().stride(d)` for all `d` in
`[0, rank_)`. -/
def defaultCtor (T : ExtentsType) : StrideMapping :=
  let e := Extents.default T
  ⟨e, (List.range T.rank).map (layoutRightStride e)⟩

/-- The strides-uniqueness precondition, third bullet of
[mdspan.layout.stride.cons]/4: if `rank_ > 0`, there is a permutation `P` of
`[0, rank_)` with `s[pᵢ] >= s[pᵢ₋₁] * e.extent(pᵢ₋₁)` for all `i` in
`[1, rank_)`. -/
def StridesNonOverlapping (e : Extents) (s : List Int) : Prop :=
  0 < e.rank → ExistsPerm e.rank
    (adjAll fun p q => decide (s.getD q 0 ≥ s.getD p 0 * (e.extent p : Int)))

instance (e : Extents) (s : List Int) : Decidable (StridesNonOverlapping e s) :=
  inferInstanceAs (Decidable (_ → _))

/-- [mdspan.layout.stride.cons]/3 (*Constraints* of
`mapping(const extents_type&, span<OtherIndexType, rank_>)` and the `array`
overload): `is_convertible_v<const OtherIndexType&, index_type>` and
`is_nothrow_constructible_v<index_type, const OtherIndexType&>`. -/
def stridesCtorConstraints (c : IndexConv) : Bool := c.ok

/-- [mdspan.layout.stride.cons]/4 (*Preconditions*): every stride converted to
`index_type` is greater than 0; `REQUIRED-SPAN-SIZE(e, s)` is representable as
`index_type`; and the permutation condition `StridesNonOverlapping`.  (`s` has
`rank_` elements by its type.) -/
structure StridesCtorPre (C : Ctx) (e : Extents) (s : List Int) : Prop where
  length_eq : s.length = e.rank
  positive : ∀ x ∈ s, 0 < x
  representable : e.repIndex C (requiredSpanSizeOf e s)
  nonOverlapping : StridesNonOverlapping e s

instance (C : Ctx) (e : Extents) (s : List Int) : Decidable (StridesCtorPre C e s) :=
  decidable_of_iff (s.length = e.rank ∧ (∀ x ∈ s, 0 < x) ∧
      e.repIndex C (requiredSpanSizeOf e s) ∧ StridesNonOverlapping e s)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- [mdspan.layout.stride.cons]/5 (*Effects*): `extents_` is `e` and
`strides_[d]` is `as_const(s[d])` (converted to `index_type`) for all `d`. -/
def stridesCtor (e : Extents) (s : List Int) : StrideMapping := ⟨e, s⟩

/-- [mdspan.layout.stride.cons]/6 (*Constraints* of
`mapping(const StridedLayoutMapping&)`): `layout-mapping-alike`,
`is_constructible_v<extents_type, StridedLayoutMapping::extents_type>`,
`is_always_unique()` and `is_always_strided()`. -/
def convCtorConstraints (T : ExtentsType) (M : MappingTypeDesc) : Bool :=
  layoutMappingAlike M &&
  (match M.extentsType with
   | some (.extents O) => T.constructibleFrom O
   | _ => false) &&
  (match M.isAlwaysUnique with | some f => f.value | none => false) &&
  (match M.isAlwaysStrided with | some f => f.value | none => false)

/-- [mdspan.layout.stride.cons]/7 (*Preconditions*): `StridedLayoutMapping`
meets the layout mapping requirements ([mdspan.layout.reqmts], supplied as
`meetsLayoutMappingReqs`); `other.stride(r) > 0` for every rank index `r`;
`other.required_span_size()` is representable as `index_type`; and
`OFFSET(other) == 0`. -/
structure ConvCtorPre (C : Ctx) (T : ExtentsType) (meetsLayoutMappingReqs : Prop)
    (other : MappingView) : Prop where
  reqmts : meetsLayoutMappingReqs
  positive : ∀ r, r < T.rank → 0 < other.stride r
  representable : (Extents.convert T other.extents).repIndex C other.requiredSpanSize
  offset_zero : offsetOf other = 0

/-- [mdspan.layout.stride.cons]/8 (*Effects*): `extents_` is
`other.extents()` and `strides_[d]` is `other.stride(d)` for all `d` in
`[0, rank_)`. -/
def convCtor (T : ExtentsType) (other : MappingView) : StrideMapping :=
  ⟨Extents.convert T other.extents, (List.range T.rank).map other.stride⟩

/-- [mdspan.layout.stride.cons]/9 (*Remarks*): the expression inside
`explicit`:
`!(is_convertible_v<StridedLayoutMapping::extents_type, extents_type> &&
(is-mapping-of<layout_left, ·> || is-mapping-of<layout_right, ·> ||
is-layout-left-padded-mapping-of<·> || is-layout-right-padded-mapping-of<·> ||
is-mapping-of<layout_stride, ·>))`. -/
def convCtorExplicit (C : Ctx) (T O : ExtentsType) (kind : LayoutKind) : Bool :=
  !(T.convertibleFrom C O &&
    (kind == .left || kind == .right || kind.isLeftPadded || kind.isRightPadded ||
      kind == .stride))

/-- [mdspan.layout.stride.overview] synopsis: the constructors of
`layout_stride::mapping`. -/
inductive Ctor where
  | default | copy | extentsSpan | extentsArray | stridedMapping
  deriving Repr, DecidableEq

/-- [mdspan.layout.stride.overview] synopsis: every constructor is declared
`noexcept`. -/
def Ctor.isNoexcept : Ctor → Bool := fun _ => true

/-- Consequence of violating a *Preconditions* element of this subclause:
undefined behavior ([structure.specifications]/3, [res.on.expects]). -/
def preconditionViolation : BehaviorClass := .undefined

/-! ## [mdspan.layout.stride.obs] -/

/-- [mdspan.layout.stride.obs]/1: `required_span_size()` returns
`REQUIRED-SPAN-SIZE(extents(), strides_)`. -/
def requiredSpanSize (m : StrideMapping) : Int := requiredSpanSizeOf m.extents m.strides

/-- [mdspan.layout.stride.obs]/2 (*Constraints* of `operator()`):
`sizeof...(Indices) == rank_`, and every index type is convertible and
nothrow-constructible to `index_type`. -/
def applyConstraints (rank : Nat) (indices : List IndexConv) : Bool :=
  indices.length == rank && indices.all IndexConv.ok

/-- [mdspan.layout.stride.obs]/3 (*Preconditions* of `operator()`):
`extents_type::index-cast(i)` is a multidimensional index in `extents_`. -/
def ApplyPre (m : StrideMapping) (i : List Int) : Prop := m.extents.IsMultiIndex i

instance (m : StrideMapping) (i : List Int) : Decidable (m.ApplyPre i) :=
  inferInstanceAs (Decidable (Extents.IsMultiIndex _ _))

/-- [mdspan.layout.stride.obs]/4 (*Effects* of `operator()`): returns
`((static_cast<index_type>(i) * stride(P)) + ... + 0)`. -/
def apply (m : StrideMapping) (i : List Int) : Int := dot i m.strides

/-- [mdspan.layout.stride.obs]/5: `is_always_exhaustive()` returns `true` if
`rank_` is 0 or some `static_extent(r)` is 0, otherwise `false`. -/
def isAlwaysExhaustive (T : ExtentsType) : Bool :=
  T.rank == 0 || T.static.any (· == some 0)

/-- [mdspan.layout.stride.obs]/6: `is_exhaustive()` is true if `rank_` or the
size of the index space is 0; otherwise true iff there is a permutation `P`
of `[0, rank_)` with `stride(p₀) = 1` and
`stride(pᵢ) = stride(pᵢ₋₁) * extents().extent(pᵢ₋₁)` for `i` in `[1, rank_)`. -/
def IsExhaustive (m : StrideMapping) : Prop :=
  m.rank = 0 ∨ m.extents.size = 0 ∨
    ExistsPerm m.rank fun P =>
      (match P.head? with | some p0 => m.stride p0 == 1 | none => false) &&
      adjAll (fun p q => m.stride q == m.stride p * (m.extents.extent p : Int)) P

instance (m : StrideMapping) : Decidable m.IsExhaustive :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- `is_exhaustive()` as the `bool` it returns. -/
def isExhaustive (m : StrideMapping) : Bool := decide m.IsExhaustive

/-- [mdspan.layout.stride.obs]/7 (*Constraints* of `operator==`):
`layout-mapping-alike<OtherMapping>`, equal ranks, and
`OtherMapping::is_always_strided()`. -/
def eqConstraints (T : ExtentsType) (M : MappingTypeDesc) : Bool :=
  layoutMappingAlike M &&
  (match M.extentsType with
   | some (.extents O) => T.rank == O.rank
   | _ => false) &&
  (match M.isAlwaysStrided with | some f => f.value | none => false)

/-- [mdspan.layout.stride.obs]/8 (*Preconditions* of `operator==`):
`OtherMapping` meets the layout mapping requirements
([mdspan.layout.policy.reqmts] / [mdspan.layout.reqmts]); these are owned by
another subclause and enter as the proposition `meetsLayoutMappingReqs`.
Violation is undefined behavior. -/
def eqBehavior (meetsLayoutMappingReqs : Prop) [Decidable meetsLayoutMappingReqs] :
    BehaviorClass :=
  if meetsLayoutMappingReqs then .defined else .undefined

/-- [mdspan.layout.stride.obs]/9: `x == y` is true iff
`x.extents() == y.extents()`, `OFFSET(y) == 0`, and
`x.stride(r) == y.stride(r)` for every `r` in `[0, x.extents().rank())`. -/
def eq (x : StrideMapping) (y : MappingView) : Bool :=
  x.extents.eqv y.extents && offsetOf y == 0 &&
    (List.range x.rank).all fun r => x.stride r == y.stride r

/-- A `layout_stride::mapping` seen through the layout mapping interface. -/
def toView (m : StrideMapping) : MappingView where
  kind := .stride
  extents := m.extents
  apply := m.apply
  stride := m.stride
  requiredSpanSize := m.requiredSpanSize
  isAlwaysUnique := true
  isAlwaysExhaustive := isAlwaysExhaustive m.extents.ty
  isAlwaysStrided := true

/-! ### Checks and derived properties -/

/-- A rank-2 `3 × 4` extents with `int` indices, both dynamic. -/
private def e34 : Extents := ⟨⟨.int, [none, none]⟩, [3, 4]⟩

#guard e34.WF
-- column-major strides (1, 3) and row-major strides (4, 1) are exhaustive
#guard StridesCtorPre sampleCtx e34 [1, 3]
#guard StridesCtorPre sampleCtx e34 [4, 1]
#guard (stridesCtor e34 [1, 3]).isExhaustive
#guard (stridesCtor e34 [4, 1]).isExhaustive
#guard (stridesCtor e34 [4, 1]).requiredSpanSize = 12
-- padded strides are valid but not exhaustive
#guard StridesCtorPre sampleCtx e34 [1, 5]
#guard !(stridesCtor e34 [1, 5]).isExhaustive
#guard (stridesCtor e34 [1, 5]).requiredSpanSize = 18
#guard (stridesCtor e34 [1, 5]).apply [2, 3] = 17
-- overlapping strides violate the permutation precondition
#guard ¬ StridesCtorPre sampleCtx e34 [1, 2]
#guard ¬ StridesCtorPre sampleCtx e34 [0, 3]
-- the default constructor uses the `layout_right` strides
#guard (defaultCtor ⟨.int, [some 2, some 3, some 4]⟩).strides = [12, 4, 1]
#guard (defaultCtor ⟨.int, [some 2, some 3, some 4]⟩).isExhaustive
#guard (defaultCtor ⟨.int, [some 2, none, some 4]⟩).requiredSpanSize = 0
#guard isAlwaysExhaustive ⟨.int, []⟩ ∧ isAlwaysExhaustive ⟨.int, [none, some 0]⟩ ∧
  !isAlwaysExhaustive ⟨.int, [some 2, some 3]⟩
#guard requiredSpanSizeOf ⟨⟨.int, []⟩, []⟩ [] = 1
-- representability: 70000 × 70000 `int` elements do not fit
#guard ¬ StridesCtorPre sampleCtx ⟨⟨.int, [none, none]⟩, [70000, 70000]⟩ [1, 70000]
#guard StridesCtorPre sampleCtx ⟨⟨.long, [none, none]⟩, [70000, 70000]⟩ [1, 70000]
#guard (stridesCtor e34 [1, 3]).eq (stridesCtor e34 [1, 3]).toView
#guard !(stridesCtor e34 [1, 3]).eq (stridesCtor e34 [1, 5]).toView
#guard convCtor ⟨.long, [some 3, none]⟩ (stridesCtor e34 [1, 5]).toView =
  ⟨⟨⟨.long, [some 3, none]⟩, [3, 4]⟩, [1, 5]⟩
-- /9: converting from layout_stride of convertible extents is implicit;
-- narrowing the index type or an unknown mapping kind makes it explicit
#guard !convCtorExplicit sampleCtx ⟨.long, [none]⟩ ⟨.int, [some 3]⟩ .stride
#guard convCtorExplicit sampleCtx ⟨.int, [none]⟩ ⟨.long, [none]⟩ .stride
#guard convCtorExplicit sampleCtx ⟨.long, [none]⟩ ⟨.int, [some 3]⟩ .other

theorem dot_replicate_zero (n : Nat) (s : List Int) : dot (List.replicate n 0) s = 0 := by
  induction n generalizing s with
  | zero => cases s <;> simp [dot]
  | succ n ih => cases s <;> simp [dot, List.replicate_succ, ih]

/-- For a `layout_stride::mapping`, `OFFSET(m)` is 0 (so the `OFFSET(y) == 0`
conjunct of [mdspan.layout.stride.obs]/9 always holds between two
`layout_stride` mappings). -/
theorem offsetOf_toView (m : StrideMapping) : offsetOf m.toView = 0 := by
  simp only [offsetOf, toView, apply]
  by_cases h : m.extents.rank = 0
  · simp [h, dot]
  · by_cases h' : m.extents.size = 0
    · simp [h, h']
    · simp [h, h', dot_replicate_zero]

@[simp] theorem toView_extents (m : StrideMapping) : m.toView.extents = m.extents := rfl
@[simp] theorem toView_stride (m : StrideMapping) : m.toView.stride = m.stride := rfl

theorem list_eq_of_getD_eq : ∀ {a b : List Int}, a.length = b.length →
    (∀ r, r < a.length → a.getD r 0 = b.getD r 0) → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, hr => by
    have h0 := hr 0 (by simp)
    simp at h0
    have := list_eq_of_getD_eq (a := a) (b := b) (by simpa using h)
      (fun r hr' => by simpa using hr (r + 1) (by simpa using hr'))
    rw [h0, this]

/-- [mdspan.layout.stride.overview]/3 (`regular`): between two well-formed
`layout_stride` mappings of the same specialization, `operator==`
([mdspan.layout.stride.obs]/9) is equality of the abstract state. -/
theorem eq_toView_iff {x y : StrideMapping} (hx : x.WF) (hy : y.WF)
    (hty : x.extents.ty = y.extents.ty) : x.eq y.toView = true ↔ x = y := by
  constructor
  · intro h
    simp only [eq, Bool.and_eq_true, offsetOf_toView, List.all_eq_true, List.mem_range,
      beq_iff_eq, Extents.eqv, toView_extents, toView_stride] at h
    obtain ⟨⟨he, _⟩, hs⟩ := h
    have hext : x.extents = y.extents := by
      cases hxe : x.extents; cases hye : y.extents
      simp_all
    have hlen : x.strides.length = y.strides.length := by rw [hx.2, hy.2, he]
    have hrank : x.rank = x.strides.length := by
      simp [rank, Extents.rank, ExtentsType.rank, hx.2, hx.1.1]
    have hstr : x.strides = y.strides :=
      list_eq_of_getD_eq hlen (fun r hr => hs r (by rw [hrank]; exact hr))
    cases x; cases y; simp_all
  · rintro rfl
    simp [eq, offsetOf_toView, Extents.eqv]

theorem dot_bounds : ∀ {idx : List Int} {ext : List Nat} {s : List Int},
    InBounds idx ext → (∀ x ∈ s, 0 ≤ x) →
    0 ≤ dot idx s ∧ dot idx s ≤ dot (ext.map fun (x : Nat) => (x : Int) - 1) s
  | [], [], s, _, _ => by cases s <;> simp [dot]
  | [], _ :: _, _, h, _ => by simp [InBounds] at h
  | _ :: _, [], _, h, _ => by simp [InBounds] at h
  | i :: is, e :: es, [], _, _ => by simp [dot]
  | i :: is, e :: es, x :: s, h, hs => by
    have ih := dot_bounds (s := s) h.2.2 (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have hx : 0 ≤ x := hs x List.mem_cons_self
    have h1 : 0 ≤ i * x := Int.mul_nonneg h.1 hx
    have h2 : i * x ≤ ((e : Int) - 1) * x :=
      Int.mul_le_mul_of_nonneg_right (by have := h.2.1; omega) hx
    simp only [dot, List.map_cons]
    omega

/-- The layout mapping requirement that `required_span_size()` bounds the
mapped indices ([mdspan.layout.reqmts]) holds for `layout_stride`: with
non-negative strides, every multidimensional index of a mapping of nonzero
rank is mapped into `[0, required_span_size())`. -/
theorem apply_lt_requiredSpanSize {m : StrideMapping} (hrank : m.rank ≠ 0)
    (hs : ∀ x ∈ m.strides, 0 ≤ x) {i : List Int} (hi : m.ApplyPre i) :
    0 ≤ m.apply i ∧ m.apply i < m.requiredSpanSize := by
  have hb := dot_bounds hi hs
  have hpos := InBounds.prod_pos hi
  have hsz : m.extents.size ≠ 0 := by unfold Extents.size; omega
  have hr : m.extents.rank ≠ 0 := hrank
  simp only [apply, requiredSpanSize, requiredSpanSizeOf, hr, hsz, ite_false]
  omega

end StrideMapping

end CppStd.Containers.Part11
