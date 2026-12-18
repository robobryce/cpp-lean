import CppStd.Core

/-!
# Parameters and abstract state for [simd]

The subclauses of this unit use the vocabulary of [simd.general] and
[simd.expos] (vectorizable types, data-parallel types, ABI tags,
`simd-size-v`, `deduce-abi-t`, `native-abi`). Those subclauses belong to other
units, so their definitions are re-stated here as minimal local definitions,
and everything implementation-defined or unspecified in them becomes a field
of the structure `SimdImpl`.

The abstract state of a `basic_vec` object of width `n` is `Vec α n`: `n`
elements indexed by `Fin n` ([simd.general]/5). A `basic_mask` object is a
`Mask n`.
-/

namespace CppStd.Numerics.Part08

/-! ## [simd.general]/2: vectorizable types -/

/-- [simd.general]/2: an element type of a data-parallel type ("vectorizable
type"). The three constructors are the three bullets: standard integer types
and character types; `float`, `double` and the extended floating-point types
(if defined, [basic.extended.fp]); and `complex<T>` for a vectorizable
floating-point type `T`. -/
inductive VecElem where
  /-- A standard integer type or character type ([basic.fundamental]). -/
  | int (f : Fundamental)
  /-- `float`, `double` or an extended floating-point type. -/
  | fp (f : Fundamental)
  /-- `complex<f>` where `f` is a floating-point type. -/
  | complex (f : Fundamental)
  deriving Repr, DecidableEq, Inhabited

/-- [simd.general]/2, bullets 2 and 3: a vectorizable floating-point type is
`float`, `double`, or an extended floating-point type that the implementation
defines ([basic.extended.fp], "if defined"). -/
def isVectorizableFp (extFloatDefined : Nat → Bool) : Fundamental → Bool
  | .float | .double => true
  | .extFloat id => extFloatDefined id
  | _ => false

/-- [simd.general]/2: the set of vectorizable types. -/
def isVectorizable (extFloatDefined : Nat → Bool) : VecElem → Bool
  | .int f => f.isStandardSigned || f.isStandardUnsigned || f.isCharacter
  | .fp f => isVectorizableFp extFloatDefined f
  | .complex f => isVectorizableFp extFloatDefined f

theorem isVectorizable_int_iff (d : Nat → Bool) (f : Fundamental) :
    isVectorizable d (.int f) = true ↔
      (f.isStandardSigned || f.isStandardUnsigned || f.isCharacter) = true := Iff.rfl

theorem isVectorizable_fp_iff (d : Nat → Bool) (f : Fundamental) :
    isVectorizable d (.fp f) = isVectorizableFp d f := rfl

theorem isVectorizable_complex_iff (d : Nat → Bool) (f : Fundamental) :
    isVectorizable d (.complex f) = isVectorizableFp d f := rfl

/-- `complex<T>` is vectorizable only if `T` is a floating-point type. -/
theorem isVectorizable_complex_floatingPoint (d : Nat → Bool) (f : Fundamental)
    (h : isVectorizable d (.complex f) = true) : f.isFloatingPoint = true := by
  cases f <;> simp [isVectorizable, isVectorizableFp, Fundamental.isFloatingPoint] at h ⊢

/-- Standard integer and character types, `float`, `double` and `complex<float>`
are vectorizable whatever extended floating-point types are defined. -/
theorem int_vectorizable (d : Nat → Bool) : isVectorizable d (.int .int) = true := by rfl
theorem char_vectorizable (d : Nat → Bool) : isVectorizable d (.int .char) = true := by rfl
theorem unsignedLong_vectorizable (d : Nat → Bool) : isVectorizable d (.int .unsignedLong) = true := by rfl
theorem double_vectorizable (d : Nat → Bool) : isVectorizable d (.fp .double) = true := by rfl
theorem complexFloat_vectorizable (d : Nat → Bool) : isVectorizable d (.complex .float) = true := by rfl

/-- `bool`, `long double` and `complex<int>` are not vectorizable. -/
theorem bool_not_vectorizable (d : Nat → Bool) : isVectorizable d (.int .bool) = false := by rfl
theorem longDouble_not_vectorizable (d : Nat → Bool) : isVectorizable d (.fp .longDouble) = false := by rfl
theorem complexInt_not_vectorizable (d : Nat → Bool) : isVectorizable d (.complex .int) = false := by rfl

/-- `std::float32_t` is vectorizable only if the implementation defines it. -/
theorem isVectorizable_extFloat_iff (d : Nat → Bool) (id : Nat) :
    isVectorizable d (.fp (.extFloat id)) = d id := rfl

/-! ## [simd.expos.abi]/1: ABI tags -/

/-- An ABI tag type ([simd.expos.abi]/1): "a type that indicates a choice of
size and binary representation for objects of data-parallel type". Modelled by
an identifier; the implementation's tag types are abstract names. -/
structure AbiTag where
  /-- Identifies the tag type. -/
  id : Nat
  deriving Repr, DecidableEq, Inhabited

/-! ## [simd.overview]/1 and [simd.expos.abi]: implementation parameters -/

/-- `basic_vec<T, A>` is denoted by `deduce-abi-t<T, N>` for some `N` in the
range [1, 64] ([simd.overview]/1, first bullet). -/
def deducedInRange (deduce : VecElem → Nat → Option AbiTag) (T : VecElem) (A : AbiTag) : Bool :=
  (List.range 64).any (fun k => deduce T (k + 1) == some A)

/-- [simd.overview]/1: whether `basic_vec<T, A>` is *enabled*: `T` is a
vectorizable type and `A` is denoted by `deduce-abi-t<T, N>` for some `N` in
[1, 64], or (`T` vectorizable, no such `N`) the implementation enables it. -/
def isEnabledWith (extFloatDefined : Nat → Bool)
    (deduce : VecElem → Nat → Option AbiTag) (enabledOther : VecElem → AbiTag → Bool)
    (T : VecElem) (A : AbiTag) : Bool :=
  isVectorizable extFloatDefined T && (deducedInRange deduce T A || enabledOther T A)

/-- The implementation-defined and unspecified choices of [simd.expos.abi],
[simd.expos.defn] and [simd.overview]/1 that the subclauses of this unit rely
on. -/
structure SimdImpl where
  /-- Extended floating-point types that are defined ([basic.extended.fp]). -/
  extFloatDefined : Nat → Bool
  /-- [simd.expos.abi]/4: `deduce-abi-t<T, N>`. Names an ABI tag iff `T` is a
  vectorizable type, `N > 0` and `N` is not larger than `maxWidth T`. -/
  deduce : VecElem → Nat → Option AbiTag
  /-- Implementation-defined maximum width for `vec` and `mask`. -/
  maxWidth : VecElem → Nat
  /-- [simd.expos.abi]/4: the maximum is not smaller than 64. -/
  maxWidth_ge : ∀ T, 64 ≤ maxWidth T
  /-- [simd.expos.abi]/4: `deduce-abi-t<T, N>` names a tag only under its
  conditions. -/
  deduce_sound : ∀ T N A, deduce T N = some A →
    isVectorizable extFloatDefined T = true ∧ 0 < N ∧ N ≤ maxWidth T
  /-- [simd.expos.abi]/4: under the same conditions it names a tag. -/
  deduce_complete : ∀ T N, isVectorizable extFloatDefined T = true → 0 < N → N ≤ maxWidth T →
    ∃ A, deduce T N = some A
  /-- [simd.expos.defn]/3: `simd-size-v<T, A>`, the width of `basic_vec<T, A>`
  if enabled, `0` otherwise. -/
  vecWidth : VecElem → AbiTag → Nat
  /-- [simd.expos.abi]/6: `simd-size-v<T, deduce-abi-t<T, N>>` equals `N`. -/
  deduce_width : ∀ T N A, deduce T N = some A → vecWidth T A = N
  /-- [simd.expos.abi]/6: `basic_vec<T, deduce-abi-t<T, N>>` is enabled. -/
  deduce_enabled : ∀ T N A, deduce T N = some A →
    isEnabledWith extFloatDefined deduce enabledOther T A = true
  /-- [simd.expos.abi]/4: every width of an enabled `basic_vec<T, A>` is at
  most the implementation-defined maximum for `T`, since `deduce-abi-t<T, N>`
  names a tag for exactly the supported widths `N`. -/
  width_le_max : ∀ T A, 0 < vecWidth T A → vecWidth T A ≤ maxWidth T
  /-- [simd.overview]/1, third bullet: whether a specialization with
  vectorizable `T` whose `A` is no `deduce-abi-t<T, N>` with `N` in [1, 64]
  is enabled. -/
  enabledOther : VecElem → AbiTag → Bool
  /-- Enabled specializations have at least one element ([simd.general]/5). -/
  width_pos : ∀ T A, isEnabledWith extFloatDefined deduce enabledOther T A = true → 0 < vecWidth T A
  /-- Disabled specializations have `simd-size-v` equal to `0`. -/
  width_zero : ∀ T A, isEnabledWith extFloatDefined deduce enabledOther T A = false → vecWidth T A = 0
  /-- [simd.expos.abi]/7: `native-abi<T>`. -/
  nativeAbi : VecElem → AbiTag
  /-- [simd.expos.abi]/7: `basic_vec<T, native-abi<T>>` is enabled. -/
  native_enabled : ∀ T, isEnabledWith extFloatDefined deduce enabledOther T (nativeAbi T) = true
  /-- `sizeof(T)` for the element type, the first argument of `mask_type`. -/
  sizeOf : VecElem → Nat
  sizeOf_pos : ∀ T, 0 < sizeOf T
  /-- [simd.expos.defn]/4: `mask-size-v<Bytes, A>`. -/
  maskWidth : Nat → AbiTag → Nat
  /-- [simd.overview]/1: if `basic_vec<T, A>` is enabled, `mask_type` is an
  enabled `basic_mask` specialization and `size()` equals `mask_type::size()`. -/
  mask_size : ∀ T A, isEnabledWith extFloatDefined deduce enabledOther T A = true →
    maskWidth (sizeOf T) A = vecWidth T A
  /-- [simd.traits]/2: the unspecified `N` with base characteristic
  `integral_constant<size_t, N>` of `alignment<basic_vec<T, A>, U>::value`. -/
  alignment : VecElem → AbiTag → VecElem → Nat
  /-- [simd.overview]/3: the unspecified non-array object type that
  `real-type` denotes when `T` is not a specialization of `complex`. -/
  realTypeOther : VecElem → AbiTag → VecElem
  realTypeOther_vec : ∀ T A, isVectorizable extFloatDefined (realTypeOther T A) = true
  /-- The ABI tag types the implementation defines ([simd.expos.abi]/3). -/
  tags : List AbiTag
  /-- Every enabled `basic_vec` specialization uses a defined tag. -/
  tags_complete : ∀ T A, isEnabledWith extFloatDefined deduce enabledOther T A = true → A ∈ tags
  /-- Every enabled `basic_mask` specialization (positive width, [simd.expos.defn]/4)
  uses a defined tag. -/
  tags_mask_complete : ∀ b A, 0 < maskWidth b A → A ∈ tags

namespace SimdImpl

/-- [simd.overview]/1: `basic_vec<T, A>` is enabled. -/
def isEnabled (I : SimdImpl) (T : VecElem) (A : AbiTag) : Bool :=
  isEnabledWith I.extFloatDefined I.deduce I.enabledOther T A

/-- [simd.general]/2 under this implementation. -/
abbrev isVectorizable (I : SimdImpl) (T : VecElem) : Bool := CppStd.Numerics.Part08.isVectorizable I.extFloatDefined T

/-- [simd.expos.abi]/1: the implementation-defined maximum `N`. -/
theorem deduce_sound' (I : SimdImpl) {T N A} (h : I.deduce T N = some A) :
    CppStd.Numerics.Part08.isVectorizable I.extFloatDefined T = true ∧ 0 < N ∧ N ≤ I.maxWidth T :=
  I.deduce_sound T N A h

/-- [simd.expos.abi]/6: a denoted ABI tag yields an enabled vector. -/
theorem isEnabled_of_deduce (I : SimdImpl) {T N A} (h : I.deduce T N = some A) :
    I.isEnabled T A = true := I.deduce_enabled T N A h

/-- [simd.overview]/1, first bullet: if `basic_vec<T, A>` is enabled because
`A` is `deduce-abi-t<T, N>` for an `N` in [1, 64], then such an `N` exists. -/
theorem deducedInRange_of_deduce (I : SimdImpl) {T N A} (h : I.deduce T N = some A)
    (hN1 : 1 ≤ N) (hN64 : N ≤ 64) : deducedInRange I.deduce T A = true := by
  simp only [deducedInRange, List.any_eq_true]
  refine ⟨N - 1, ?_, ?_⟩
  · simp only [List.mem_range]; omega
  · have hN : N - 1 + 1 = N := by omega
    simp [hN, h]

/-- [simd.overview]/1: an enabled specialization with vectorizable `T` is
either denoted by `deduce-abi-t<T, N>` for an `N` in [1, 64] or enabled by
the implementation. -/
theorem enabled_cases (I : SimdImpl) {T A} (h : I.isEnabled T A = true) :
    deducedInRange I.deduce T A = true ∨ I.enabledOther T A = true := by
  simp only [isEnabled, isEnabledWith, Bool.and_eq_true, Bool.or_eq_true] at h
  exact h.2

/-- [simd.overview]/1, second bullet: `basic_vec<T, A>` is disabled if `T` is
not a vectorizable type. -/
theorem isEnabled_false_of_not_vectorizable (I : SimdImpl) {T A}
    (h : I.isVectorizable T = false) : I.isEnabled T A = false := by
  have h' : CppStd.Numerics.Part08.isVectorizable I.extFloatDefined T = false := h
  simp [isEnabled, isEnabledWith, h']

/-- [simd.expos.defn]/3: `simd-size-v<T, A>` is `0` exactly when the
specialization is disabled. -/
theorem width_eq_zero_iff (I : SimdImpl) (T : VecElem) (A : AbiTag) :
    I.vecWidth T A = 0 ↔ I.isEnabled T A = false := by
  cases h : I.isEnabled T A with
  | true => simp [Nat.pos_iff_ne_zero.mp (I.width_pos T A h)]
  | false => simp [I.width_zero T A h]

/-- Enabled specializations have width at least one. -/
theorem width_pos_of_enabled (I : SimdImpl) {T A} (h : I.isEnabled T A = true) :
    0 < I.vecWidth T A := I.width_pos T A h

/-- [simd.expos.abi]/7: `basic_vec<T, native-abi<T>>` is enabled, so it has
positive width. -/
theorem native_width_pos (I : SimdImpl) (T : VecElem) : 0 < I.vecWidth T (I.nativeAbi T) :=
  I.width_pos T (I.nativeAbi T) (I.native_enabled T)

/-- Distinct widths give distinct ABI tags: `deduce-abi-t<T, N>` determines `N`. -/
theorem deduce_inj (I : SimdImpl) {T N M A} (h1 : I.deduce T N = some A)
    (h2 : I.deduce T M = some A) : N = M := by
  rw [← I.deduce_width T N A h1, ← I.deduce_width T M A h2]

/-- [simd.expos.abi]/6: for a vectorizable `T` and `0 < N ≤ maxWidth T`,
`deduce-abi-t<T, N>` names a tag `A` with `simd-size-v<T, A> = N`. -/
theorem deduce_exists (I : SimdImpl) (T : VecElem) (N : Nat)
    (hv : I.isVectorizable T = true) (h0 : 0 < N) (hm : N ≤ I.maxWidth T) :
    ∃ A, I.deduce T N = some A ∧ I.vecWidth T A = N := by
  have hv' : CppStd.Numerics.Part08.isVectorizable I.extFloatDefined T = true := hv
  obtain ⟨A, h⟩ := I.deduce_complete T N hv' h0 hm
  exact ⟨A, h, I.deduce_width T N A h⟩

/-- [simd.overview]/1: if `basic_vec<T, A>` is enabled then `T` is vectorizable. -/
theorem isVectorizable_of_enabled (I : SimdImpl) {T A} (h : I.isEnabled T A = true) :
    I.isVectorizable T = true := by
  simp only [isEnabled, isEnabledWith, Bool.and_eq_true, Bool.or_eq_true] at h
  exact h.1

/-- [simd.overview]/1: an enabled `basic_vec<T, A>` has the width of its
`mask_type`: `basic_mask<sizeof(T), A>::size()`. -/
theorem mask_size_of_enabled (I : SimdImpl) {T A} (h : I.isEnabled T A = true) :
    I.maskWidth (I.sizeOf T) A = I.vecWidth T A := I.mask_size T A h

end SimdImpl

/-! ## [simd.general]/5, [simd.general]/7: data-parallel objects -/

/-- Abstract state of an object of data-parallel type whose element type has
values in `α` and whose width is `n` ([simd.general]/5): `n` elements, indexed
from `0` to `n - 1`. -/
structure Vec (α : Type u) (n : Nat) where
  /-- The element at index `i`. -/
  get : Fin n → α

/-- An object of `basic_mask` type of width `n`: one `bool` per index. -/
abbrev Mask (n : Nat) := Vec Bool n

/-- The elements of a data-parallel object as a list, index `0` first. -/
def Vec.toList {α : Type u} {n : Nat} (v : Vec α n) : List α := (List.finRange n).map v.get

theorem Vec.toList_length {α : Type u} {n : Nat} (v : Vec α n) : v.toList.length = n := by
  simp [Vec.toList, List.length_finRange]

theorem Vec.toList_get {α : Type u} {n : Nat} (v : Vec α n) (i : Fin n) :
    v.toList.get ⟨i, by simp [Vec.toList_length v]⟩ = v.get i := by
  simp [Vec.toList, List.getElem_finRange]

/-- Extensionality: two data-parallel objects with equal elements are equal. -/
theorem Vec.ext {α : Type u} {n : Nat} {v w : Vec α n} (h : ∀ i, v.get i = w.get i) : v = w := by
  cases v with | mk g =>
  cases w with | mk g' =>
  have : g = g' := funext h
  simp [this]

theorem Vec.get_eq_of_toList_eq {α : Type u} {n : Nat} {v w : Vec α n}
    (h : v.toList = w.toList) (i : Fin n) : v.get i = w.get i :=
  (List.map_inj_left.1 h) i (List.mem_finRange i)

/-- Equality of data-parallel objects is decidable through their element lists. -/
instance {α : Type u} {n : Nat} [DecidableEq α] : DecidableEq (Vec α n) :=
  fun v w =>
    if h : v.toList = w.toList then isTrue (Vec.ext (Vec.get_eq_of_toList_eq h))
    else isFalse fun e => h (congrArg Vec.toList e)

theorem Vec.eq_of_toList_eq {α : Type u} {n : Nat} {v w : Vec α n} (h : v.toList = w.toList) :
    v = w := Vec.ext (Vec.get_eq_of_toList_eq h)

instance {α : Type u} {n : Nat} [Inhabited α] : Inhabited (Vec α n) := ⟨⟨fun _ => default⟩⟩

instance {α : Type u} {n : Nat} : GetElem (Vec α n) Nat α (fun _ i => i < n) where
  getElem v i h := v.get ⟨i, h⟩

/-- [simd.general]/6: a *unary element-wise operation* applies `f` to every
element; each application is unsequenced relative to the others, which for the
pure element operations modelled here means the result is the elementwise image. -/
def Vec.map {α β : Type u} {n : Nat} (f : α → β) (v : Vec α n) : Vec β n :=
  ⟨fun i => f (v.get i)⟩

/-- [simd.general]/6: a *binary element-wise operation* applies `f` to
corresponding elements of two data-parallel objects of the same width. -/
def Vec.map2 {α β γ : Type u} {n : Nat} (f : α → β → γ) (a : Vec α n) (b : Vec β n) : Vec γ n :=
  ⟨fun i => f (a.get i) (b.get i)⟩

/-- Every element is `a`: the result of converting a scalar to a vector. -/
def Vec.const {α : Type u} (n : Nat) (a : α) : Vec α n := ⟨fun _ => a⟩

/-- The data-parallel object whose `i`th element is `g i`. -/
def Vec.generate {α : Type u} (n : Nat) (g : Fin n → α) : Vec α n := ⟨g⟩

@[simp] theorem Vec.map_get {α β n} (f : α → β) (v : Vec α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := rfl

@[simp] theorem Vec.map2_get {α β γ n} (f : α → β → γ) (a : Vec α n) (b : Vec β n) (i : Fin n) :
    (Vec.map2 f a b).get i = f (a.get i) (b.get i) := rfl

@[simp] theorem Vec.const_get {α n} (a : α) (i : Fin n) : (Vec.const n a).get i = a := rfl

@[simp] theorem Vec.generate_get {α n} (g : Fin n → α) (i : Fin n) : (Vec.generate n g).get i = g i := rfl

theorem Vec.map_map {α β γ n} (f : α → β) (g : β → γ) (v : Vec α n) :
    (v.map f).map g = v.map (g ∘ f) := Vec.ext fun _ => rfl

theorem Vec.map_const {α β n} (f : α → β) (a : α) : (Vec.const n a).map f = Vec.const n (f a) :=
  Vec.ext fun _ => rfl

theorem Vec.toList_map {α β n} (f : α → β) (v : Vec α n) :
    (v.map f).toList = v.toList.map f := by
  simp [Vec.toList]

/-- [simd.general]/7: the *selected indices* of a mask `m` are the indices
`i` in [0, `m.size()`) with `m[i]` `true`. -/
def Mask.selectedIndices {n : Nat} (m : Mask n) : List (Fin n) :=
  (List.finRange n).filter m.get

theorem Mask.mem_selectedIndices {n : Nat} (m : Mask n) (i : Fin n) :
    i ∈ m.selectedIndices ↔ m.get i = true := by
  simp [Mask.selectedIndices]

/-- A mask selects every index iff it is `true` everywhere. -/
theorem Mask.selectedIndices_eq_all {n : Nat} (m : Mask n) :
    m.selectedIndices = List.finRange n ↔ ∀ i, m.get i = true := by
  constructor
  · intro h i
    have : i ∈ m.selectedIndices := by rw [h]; exact List.mem_finRange i
    exact (Mask.mem_selectedIndices m i).1 this
  · intro h
    simp [Mask.selectedIndices, h]

end CppStd.Numerics.Part08
