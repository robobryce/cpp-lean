import CppStd.Numerics.Part08.Basic

/-!
# [simd.traits]: Type traits

`alignment`, `rebind` and `resize` are class templates whose member `value`
resp. `type` is present only under conditions on their template arguments;
where present, the member denotes an implementation-chosen quantity. Each is
modelled by an `Option`-valued function on the arguments, with the presence
condition proved to be exactly the one the draft states.
-/

namespace CppStd.Numerics.Part08

/-! ## Specializations of `basic_vec` and `basic_mask` -/

/-- A specialization of `basic_vec<T, Abi>` or `basic_mask<Bytes, Abi>`: the
argument of the traits `rebind` and `resize`. -/
inductive DataType where
  /-- `basic_vec<T, A>` -/
  | vec (T : VecElem) (A : AbiTag)
  /-- `basic_mask<Bytes, A>` -/
  | mask (bytes : Nat) (A : AbiTag)
  deriving Repr, DecidableEq, Inhabited

/-- [simd.expos.defn]/3, /4: the width `size()` of the specialization: its
`simd-size-v` resp. `mask-size-v`. -/
def DataType.width (I : SimdImpl) : DataType → Nat
  | .vec T A => I.vecWidth T A
  | .mask b A => I.maskWidth b A

/-- [simd.general]/3, [simd.overview]/1, [simd.mask.overview]: a data-parallel
type is an *enabled* specialization. A disabled specialization has width `0`
([simd.expos.defn]/3, /4); an enabled one has at least one element
([simd.general]/5). -/
def DataType.isDataParallel (I : SimdImpl) (D : DataType) : Bool := D.width I != 0

/-- [simd.overview]/1: `basic_vec<T, A>` is a data-parallel type iff enabled. -/
theorem DataType.isDataParallel_vec_iff (I : SimdImpl) (T : VecElem) (A : AbiTag) :
    (DataType.vec T A).isDataParallel I = true ↔ I.isEnabled T A = true := by
  simp [DataType.isDataParallel, DataType.width, I.width_eq_zero_iff T A, Ne]

/-- `V::value_type` of a `basic_vec` specialization ([simd.class]); `none`
for a `basic_mask`, which has no `value_type` of element type. -/
def DataType.valueType : DataType → Option VecElem
  | .vec T _ => some T
  | .mask _ _ => none

/-- [simd.expos.defn]/5: `mask-element-size<basic_mask<Bytes, A>>` is `Bytes`. -/
def DataType.maskElementSize : DataType → Option Nat
  | .vec _ _ => none
  | .mask b _ => some b

/-! ## `alignment` ([simd.traits]) -/

/-- [simd.traits]/1: `alignment<basic_vec<T, A>, U>::value` is present iff
`U` is a vectorizable type (the first argument is a `basic_vec` specialization
by construction); [simd.traits]/2: where present it is an unspecified `N`. -/
def alignmentValue (I : SimdImpl) (T : VecElem) (A : AbiTag) (U : VecElem) : Option Nat :=
  if I.isVectorizable U then some (I.alignment T A U) else none

theorem alignmentValue_isSome_iff (I : SimdImpl) (T : VecElem) (A : AbiTag) (U : VecElem) :
    (alignmentValue I T A U).isSome = true ↔ I.isVectorizable U = true := by
  simp [alignmentValue]

theorem alignmentValue_eq_none_iff (I : SimdImpl) (T : VecElem) (A : AbiTag) (U : VecElem) :
    alignmentValue I T A U = none ↔ I.isVectorizable U = false := by
  simp [alignmentValue]

/-- [simd.syn]: `alignment_v<T, U>` is `alignment<T, U>::value`. -/
def alignmentV (I : SimdImpl) (T : VecElem) (A : AbiTag) (U : VecElem) : Nat :=
  (alignmentValue I T A U).getD 0

theorem alignmentV_eq_of_eq_some {I : SimdImpl} {T A U n} (h : alignmentValue I T A U = some n) :
    alignmentV I T A U = n := by simp [alignmentV, h]

/-- `integral_constant<size_t, N>` for the base characteristic of a
`BinaryTypeTrait` ([meta.help]; local minimal model). -/
inductive SizeTConstant where
  /-- `integral_constant<size_t, n>` -/
  | integralConstantSizeT (n : Nat)
  deriving Repr, DecidableEq

/-- A type trait with a base characteristic `integral_constant<size_t, N>`
([meta.help], [meta.rng]); local minimal model: the trait has `::value` and
its base characteristic `::type` is determined by `::value`. -/
structure SizeTTrait where
  /-- `::value` -/
  value : Nat
  /-- The base characteristic `::type`. -/
  base : SizeTConstant
  /-- The base characteristic is `integral_constant<size_t, value>`. -/
  base_eq : base = .integralConstantSizeT value

/-- [simd.traits]/2: `alignment<basic_vec<T, A>, U>`, when its `value` is
present, as a `BinaryTypeTrait` with base characteristic
`integral_constant<size_t, N>` for the unspecified `N` of `SimdImpl.alignment`. -/
def alignmentTrait (I : SimdImpl) (T : VecElem) (A : AbiTag) (U : VecElem) : Option SizeTTrait :=
  (alignmentValue I T A U).map fun n => ⟨n, .integralConstantSizeT n, rfl⟩

theorem alignmentTrait_value_eq (I : SimdImpl) (T : VecElem) (A : AbiTag) (U : VecElem) :
    ∀ t ∈ alignmentTrait I T A U, t.value = I.alignment T A U ∧
      t.base = .integralConstantSizeT (I.alignment T A U) := by
  simp [alignmentTrait, alignmentValue]

/-- [simd.traits]/2 note: `value` identifies the alignment restrictions on
pointers used for (converting) loads and stores for the given type `T` on
arrays of type `U`; the value is a function of `T`, `A` and `U` only. -/
theorem alignmentValue_deterministic (I : SimdImpl) (T : VecElem) (A : AbiTag) (U : VecElem)
    (n₁ n₂ : Nat) (h₁ : alignmentValue I T A U = some n₁) (h₂ : alignmentValue I T A U = some n₂) :
    n₁ = n₂ := by rw [← alignmentV_eq_of_eq_some h₁, ← alignmentV_eq_of_eq_some h₂]

/-! ## `rebind` ([simd.traits]) -/

/-- [simd.traits]/3: let `Abi1` be an ABI tag such that
`basic_vec<T, Abi1>::size()` equals `V::size()` (if `V` is a `basic_vec`) or
`basic_mask<sizeof(T), Abi1>::size()` equals `V::size()` (if `V` is a
`basic_mask`). The draft's condition for presence ([simd.traits]/1) is that
`deduce-abi-t<T, V::size()>` names an ABI tag, so `Abi1` is that tag. -/
def rebindAbi (I : SimdImpl) (T : VecElem) (V : DataType) : Option AbiTag :=
  I.deduce T (V.width I)

/-- [simd.traits]/4: the type named by `rebind<T, V>::type` for a given
`Abi1`: `basic_vec<T, Abi1>` if `V` is a `basic_vec`, `basic_mask<sizeof(T),
Abi1>` if `V` is a `basic_mask`. -/
def rebindResult (I : SimdImpl) (T : VecElem) (V : DataType) (A : AbiTag) : DataType :=
  match V with
  | .vec _ _ => .vec T A
  | .mask _ _ => .mask (I.sizeOf T) A

/-- [simd.traits]/4: the member `type` of `rebind<T, V>`; `none` if absent. -/
def rebindType (I : SimdImpl) (T : VecElem) (V : DataType) : Option DataType :=
  (rebindAbi I T V).map (rebindResult I T V)

/-- [simd.syn]: `rebind_t<T, V>` is `rebind<T, V>::type`. -/
def rebindT (I : SimdImpl) (T : VecElem) (V : DataType) : Option DataType := rebindType I T V

/-- [simd.traits]/2, /4: the type `Abi1` exists and has the width of `V`. -/
theorem rebindAbi_width (I : SimdImpl) (T : VecElem) (V : DataType) {A : AbiTag}
    (h : rebindAbi I T V = some A) :
      (match V with
       | .vec _ _ => I.vecWidth T A
       | .mask _ _ => I.maskWidth (I.sizeOf T) A) = V.width I := by
  have hd : I.deduce T (V.width I) = some A := h
  have hv := I.deduce_sound' hd
  have hw : I.vecWidth T A = V.width I := I.deduce_width T _ A hd
  have he := I.isEnabled_of_deduce hd
  have hm := I.mask_size_of_enabled he
  cases V with
  | vec T' A' => exact hw
  | mask b A' => exact hm.trans (by exact hw)

/-- The type named by `rebind<T, V>::type` has the same width as `V`. -/
theorem rebindType_width (I : SimdImpl) (T : VecElem) (V : DataType) {D : DataType}
    (h : rebindType I T V = some D) : D.width I = V.width I := by
  simp only [rebindType, Option.map_eq_some_iff] at h
  obtain ⟨A, h1, h2⟩ := h
  cases V <;> simp only [rebindResult] at h2
  · subst h2; exact rebindAbi_width I T _ h1
  · subst h2; exact rebindAbi_width I T _ h1

/-- [simd.traits]/1: `type` is present iff `V` is a data-parallel type, `T` is
a vectorizable type and `deduce-abi-t<T, V::size()>` names an ABI tag. Since
`deduce-abi-t` names a tag only for vectorizable `T` with positive `N`, and
positive width is exactly being a data-parallel type, all three conditions
reduce to the third. -/
theorem rebindType_eq_none_iff (I : SimdImpl) (T : VecElem) (V : DataType) :
    rebindType I T V = none ↔ I.deduce T (V.width I) = none := by
  simp [rebindType, rebindAbi]

theorem rebindType_eq_some_iff (I : SimdImpl) (T : VecElem) (V : DataType) :
    (∃ D, rebindType I T V = some D) ↔
      V.isDataParallel I = true ∧ I.isVectorizable T = true ∧
        ∃ A, I.deduce T (V.width I) = some A := by
  constructor
  · rintro ⟨D, h⟩
    have hr := rebindType_width I T V h
    obtain ⟨A, hA⟩ : ∃ A, rebindAbi I T V = some A := by
      simp only [rebindType, Option.map_eq_some_iff] at h
      obtain ⟨A, h1, -⟩ := h
      exact ⟨A, h1⟩
    have hv := I.deduce_sound' (show I.deduce T (V.width I) = some A from hA)
    refine ⟨by simp [DataType.isDataParallel, Nat.pos_iff_ne_zero.mp hv.2.1], hv.1, A, hA⟩
  · rintro ⟨hdp, -, ⟨A, hA⟩⟩
    exact ⟨rebindResult I T V A, by simp [rebindType, rebindAbi, hA]⟩

/-- If `V` is a disabled specialization, `rebind<T, V>::type` is absent, since
`V::size()` is `0` and `deduce-abi-t<T, 0>` names no tag. -/
theorem rebindType_eq_none_of_disabled (_I : SimdImpl) (T : VecElem) (V : DataType)
    (h : V.isDataParallel I = false) : rebindType I T V = none := by
  have h0 : V.width I = 0 := by simpa [DataType.isDataParallel, DataType.width, Ne] using h
  rw [rebindType_eq_none_iff, h0]
  cases hd : I.deduce T 0 with
  | none => rfl
  | some A =>
    have hv := I.deduce_sound' hd
    simp at hv

/-! ## `resize` ([simd.traits]) -/

/-- [simd.traits]/1: the constraint on `Abi1`: `simd-size-v<V::value_type, Abi1>`
equals `N` if `V` is a `basic_vec` specialization, otherwise
`mask-size-v<mask-element-size<V>, Abi1>` equals `N`. -/
def resizeSatisfies (I : SimdImpl) (V : DataType) (N : Nat) (A : AbiTag) : Bool :=
  match V with
  | .vec T _ => I.vecWidth T A == N
  | .mask b _ => I.maskWidth b A == N

/-- [simd.traits]/3: the type named by `resize<N, V>::type` for a given `Abi1`:
`basic_vec<V::value_type, Abi1>` or `basic_mask<mask-element-size<V>, Abi1>`. -/
def DataType.resizedTo (_I : SimdImpl) (V : DataType) (A : AbiTag) : DataType :=
  match V with
  | .vec T _ => .vec T A
  | .mask b _ => .mask b A

/-- [simd.traits]/2, /3: `resize<N, V>::type` is present iff `V` is a
data-parallel type and some ABI tag of the implementation satisfies the
constraint on `Abi1`; where present it names `V.resizedTo Abi1` for the first
such tag (any such tag is allowed by the draft). -/
def resizeType (I : SimdImpl) (N : Nat) (V : DataType) : Option DataType :=
  if V.isDataParallel I then
    match I.tags.filter (resizeSatisfies I V N) with
    | A :: _ => some (V.resizedTo I A)
    | [] => none
  else none

/-- [simd.syn]: `resize_t<N, V>` is `resize<N, V>::type`. -/
def resizeT (I : SimdImpl) (N : Nat) (V : DataType) : Option DataType := resizeType I N V

theorem resizeType_isSome_iff (I : SimdImpl) (N : Nat) (V : DataType) :
    (∃ D, resizeType I N V = some D) ↔
      V.isDataParallel I = true ∧ ∃ A ∈ I.tags, resizeSatisfies I V N A = true := by
  simp only [resizeType]
  split
  · rename_i hdp
    constructor
    · rintro ⟨D, h⟩
      cases hl : I.tags.filter (resizeSatisfies I V N) with
      | nil => rw [hl] at h; simp at h
      | cons B _ =>
        rw [hl] at h
        simp only [Option.some.injEq] at h
        obtain ⟨h1, h2⟩ := List.mem_filter.mp (show B ∈ I.tags.filter (resizeSatisfies I V N) by rw [hl]; simp)
        exact ⟨hdp, B, h1, by simpa using h2⟩
    · rintro ⟨-, A, hA, hS⟩
      have hm : A ∈ I.tags.filter (resizeSatisfies I V N) :=
        List.mem_filter.mpr ⟨hA, by simpa using hS⟩
      cases hl : I.tags.filter (resizeSatisfies I V N) with
      | nil => rw [hl] at hm; simp at hm
      | cons B _ => exact ⟨V.resizedTo I B, by simp⟩
  · rename_i h
    simp [h]

/-- [simd.traits]/3: the type named by `resize<N, V>::type` has width `N`. -/
theorem resizeType_width (I : SimdImpl) (N : Nat) (V : DataType) {D : DataType}
    (h : resizeType I N V = some D) : D.width I = N := by
  simp only [resizeType] at h
  split at h
  · rename_i hdp
    cases hl : I.tags.filter (resizeSatisfies I V N) with
    | nil => rw [hl] at h; simp at h
    | cons B _ =>
      rw [hl] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨-, h2⟩ := List.mem_filter.mp (show B ∈ I.tags.filter (resizeSatisfies I V N) by rw [hl]; simp)
      simp only [resizeSatisfies] at h2
      cases V <;> simp only [DataType.resizedTo, DataType.width] at h2 ⊢ <;> exact beq_iff_eq.mp h2
  · simp at h

/-- The `Abi1` chosen by `resize` is an ABI tag satisfying the constraint of
[simd.traits]/1. -/
theorem resizeType_satisfies (I : SimdImpl) (N : Nat) (V : DataType) {D : DataType}
    (h : resizeType I N V = some D) : ∃ A ∈ I.tags, D = V.resizedTo I A ∧ resizeSatisfies I V N A = true := by
  simp only [resizeType] at h
  split at h
  · rename_i hdp
    cases hl : I.tags.filter (resizeSatisfies I V N) with
    | nil => rw [hl] at h; simp at h
    | cons B _ =>
      rw [hl] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2⟩ := List.mem_filter.mp (show B ∈ I.tags.filter (resizeSatisfies I V N) by rw [hl]; simp)
      exact ⟨B, h1, rfl, by simpa using h2⟩
  · simp at h

/-- [simd.traits]/2: if `V` is not a data-parallel type (a disabled
specialization, width `0`), `resize<N, V>::type` is absent. -/
theorem resizeType_eq_none_of_disabled (_I : SimdImpl) (N : Nat) (V : DataType)
    (h : V.isDataParallel I = false) : resizeType I N V = none := by
  simp [resizeType, h]

/-- `resize<0, V>::type`, if present, names a disabled specialization, since
only a width-`0` (disabled) tag satisfies the constraint. -/
theorem resizeType_zero_disabled (I : SimdImpl) (V : DataType) {D : DataType}
    (h : resizeType I 0 V = some D) : D.isDataParallel I = false := by
  simp [DataType.isDataParallel, resizeType_width I 0 V h]

end CppStd.Numerics.Part08
