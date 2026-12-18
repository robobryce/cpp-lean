import CppStd.Numerics.Part08.Traits
import CppStd.Numerics.Part08.Iterator

/-!
# [simd.class], [simd.overview]: Class template `basic_vec`

A `basic_vec<T, Abi>` object of width `n` with element type `α` is modelled
by `Vec α n` ([simd.general]/5); the class members specified in this unit are
given in `Ctor`, `Subscr`, `ComplexAccess` and `Unary`. This file states the
class synopsis as data, the enabled/disabled distinction and its consequences
([simd.overview]/1), and the definition of `real-type` ([simd.overview]/3).
-/

namespace CppStd.Numerics.Part08

/-- [simd.overview]: `basic_vec<T, Abi>` objects have the element values of
their `value_type` `T`, here `α`, and the width `simd-size-v<T, Abi`. -/
abbrev BasicVec (α : Type u) (n : Nat) := Vec α n

/-- [simd.class]: the class synopsis of `basic_vec`: each member with the
subclause that specifies it. -/
def basicVecSynopsis : List (String × String) :=
  [ ("value_type", "simd.overview"), ("mask_type", "simd.overview"), ("abi_type", "simd.overview"),
    ("iterator", "simd.overview"), ("const_iterator", "simd.overview"),
    ("begin", "simd.overview"), ("end", "simd.overview"), ("cbegin", "simd.overview"),
    ("cend", "simd.overview"), ("size", "simd.overview"), ("basic_vec", "simd.overview"),
    ("basic_vec", "simd.ctor"), ("basic_vec", "simd.ctor"), ("basic_vec", "simd.ctor"),
    ("basic_vec", "simd.ctor"), ("basic_vec", "simd.ctor"), ("basic_vec", "simd.ctor"),
    ("operator[]", "simd.subscr"), ("operator[]", "simd.subscr"),
    ("real", "simd.complex.access"), ("imag", "simd.complex.access"),
    ("real", "simd.complex.access"), ("imag", "simd.complex.access"),
    ("operator++", "simd.unary"), ("operator++", "simd.unary"), ("operator--", "simd.unary"),
    ("operator--", "simd.unary"), ("operator!", "simd.unary"), ("operator~", "simd.unary"),
    ("operator+", "simd.unary"), ("operator-", "simd.unary"),
    ("operator+", "simd.binary"), ("operator-", "simd.binary"), ("operator*", "simd.binary"),
    ("operator/", "simd.binary"), ("operator%", "simd.binary"), ("operator&", "simd.binary"),
    ("operator|", "simd.binary"), ("operator^", "simd.binary"), ("operator<<", "simd.binary"),
    ("operator>>", "simd.binary"), ("operator<<", "simd.binary"), ("operator>>", "simd.binary"),
    ("operator+=", "simd.cassign"), ("operator-=", "simd.cassign"), ("operator*=", "simd.cassign"),
    ("operator/=", "simd.cassign"), ("operator%=", "simd.cassign"), ("operator&=", "simd.cassign"),
    ("operator|=", "simd.cassign"), ("operator^=", "simd.cassign"), ("operator<<=", "simd.cassign"),
    ("operator>>=", "simd.cassign"), ("operator<<=", "simd.cassign"), ("operator>>=", "simd.cassign"),
    ("operator==", "simd.comparison"), ("operator!=", "simd.comparison"),
    ("operator>=", "simd.comparison"), ("operator<=", "simd.comparison"),
    ("operator>", "simd.comparison"), ("operator<", "simd.comparison"),
    ("simd-select-impl", "simd.cond") ]

/-- The members of the class synopsis that this unit specifies
([simd.ctor], [simd.subscr], [simd.complex.access], [simd.unary]) and the
module giving their specification. -/
theorem basicVecSynopsis_inRange :
    ∀ m ∈ basicVecSynopsis, m.2 ∈ ["simd.overview", "simd.ctor", "simd.subscr", "simd.complex.access",
      "simd.unary", "simd.binary", "simd.cassign", "simd.comparison", "simd.cond"] := by
  decide

/-- Every `basic_vec` member of the synopsis is a constructor: the defaulted
default constructor owned by [simd.overview], the rest owned by [simd.ctor]. -/
theorem basicVecSynopsis_ctors :
    (basicVecSynopsis.filter fun m => m.1 == "basic_vec").all
      (fun m => m.2 == "simd.ctor" || m.2 == "simd.overview") := by
  decide

/-! ## [simd.overview]/1: enabled and disabled specializations -/

/-- [simd.overview]/1: the members present in `basic_vec<T, A>`. If the
specialization is disabled, only `value_type`, `abi_type` and `mask_type` are
present and the default constructor, destructor, copy constructor and copy
assignment are deleted; otherwise every member of the synopsis is present. -/
def basicVecMembers (I : SimdImpl) (T : VecElem) (A : AbiTag) : List String :=
  if I.isEnabled T A then basicVecSynopsis.map Prod.fst |>.eraseDups
  else ["value_type", "abi_type", "mask_type"]

/-- A disabled specialization has exactly the three members. -/
theorem basicVecMembers_disabled {I : SimdImpl} {T : VecElem} {A : AbiTag}
    (h : I.isEnabled T A = false) : basicVecMembers I T A = ["value_type", "abi_type", "mask_type"] := by
  simp [basicVecMembers, h]

/-- An enabled specialization has every member of the synopsis. -/
theorem basicVecMembers_enabled {I : SimdImpl} {T : VecElem} {A : AbiTag}
    (h : I.isEnabled T A = true) (m : String × String) (hm : m ∈ basicVecSynopsis) :
    m.1 ∈ basicVecMembers I T A := by
  unfold basicVecMembers
  simp only [h, ite_true, List.mem_eraseDups, List.mem_map]
  exact ⟨m, hm, rfl⟩

/-- [simd.overview]/1: a disabled specialization has no default constructor,
destructor, copy constructor or copy assignment, so no object of it can be
created or destroyed; in the model no abstract state is associated with it:
its width is `0`. -/
theorem disabled_width_zero {I : SimdImpl} {T : VecElem} {A : AbiTag}
    (h : I.isEnabled T A = false) : I.vecWidth T A = 0 := I.width_zero T A h

/-- [simd.overview]/1: an enabled `basic_vec<T, A>` is trivially copyable, so
copying an object copies its elements unchanged. -/
def BasicVec.copy {α : Type u} {n : Nat} (v : BasicVec α n) : BasicVec α n := v

theorem BasicVec.copy_eq {α : Type u} {n : Nat} (v : BasicVec α n) : v.copy = v := rfl

/-- [simd.overview]/1: default-initialization of a `basic_vec` object
default-initializes all elements. Each element receives some
default-initialized value of `T`, given element by element. -/
def BasicVec.defaultInit {α : Type u} (n : Nat) (elemDefault : Fin n → α) : BasicVec α n :=
  Vec.generate n elemDefault

/-- [simd.overview]/1: value-initialization value-initializes all elements
([dcl.init.general]): every element is the value-initialized `T()`. -/
def BasicVec.valueInit {α : Type u} [Inhabited α] (n : Nat) : BasicVec α n :=
  Vec.const n default

theorem BasicVec.defaultInit_get {α : Type u} {n : Nat} (d : Fin n → α) (i : Fin n) :
    (BasicVec.defaultInit n d).get i = d i := rfl

theorem BasicVec.valueInit_get {α : Type u} [Inhabited α] {n : Nat} (i : Fin n) :
    (BasicVec.valueInit (α := α) n).get i = (default : α) := rfl

/-- [simd.class]: `static constexpr integral_constant<simd-size-type,
simd-size-v<T, Abi>> size{};`: `basic_vec<T, A>::size()` is `simd-size-v<T, A>`. -/
def basicVecSize (I : SimdImpl) (T : VecElem) (A : AbiTag) : Nat := I.vecWidth T A

/-- [simd.overview]/1: if `basic_vec<T, A>` is enabled then `mask_type` is an
enabled `basic_mask` specialization and `size()` equals `mask_type::size()`. -/
theorem basicVecSize_eq_mask_size {I : SimdImpl} {T : VecElem} {A : AbiTag}
    (h : I.isEnabled T A = true) :
    basicVecSize I T A = I.maskWidth (I.sizeOf T) A ∧ 0 < I.maskWidth (I.sizeOf T) A := by
  have h1 := I.mask_size_of_enabled h
  exact ⟨h1.symm, by rw [h1]; exact I.width_pos_of_enabled h⟩

/-- [simd.class]: `using mask_type = basic_mask<sizeof(T), Abi>;`. -/
def basicVecMaskType (I : SimdImpl) (T : VecElem) (A : AbiTag) : DataType :=
  .mask (I.sizeOf T) A

theorem basicVecMaskType_width {I : SimdImpl} {T : VecElem} {A : AbiTag} (h : I.isEnabled T A = true) :
    (basicVecMaskType I T A).width I = basicVecSize I T A := I.mask_size_of_enabled h

/-- [simd.class]: `using iterator = simd-iterator<basic_vec>;` and
`using const_iterator = simd-iterator<const basic_vec>;`. -/
abbrev BasicVec.Iterator (α : Type u) (n : Nat) := SimdIterator α n false
abbrev BasicVec.ConstIterator (α : Type u) (n : Nat) := SimdIterator α n true

/-- [simd.overview]: `constexpr iterator begin() noexcept { return {*this, 0}; }`:
an iterator with `data_` addressing `*this` and `offset_` `0`. -/
def BasicVec.begin (α : Type u) (n : Nat) (addr : Nat) : BasicVec.Iterator α n :=
  SimdIterator.mk' α n addr 0

/-- [simd.overview]: `constexpr const_iterator begin() const noexcept { return {*this, 0}; }`
and `cbegin()`: a `const_iterator` to the first element. -/
def BasicVec.cbegin {α : Type u} {n : Nat} (addr : Nat) : BasicVec.ConstIterator α n :=
  (SimdIterator.mk' α n addr 0).toConst

/-- [simd.overview]: `constexpr default_sentinel_t end() const noexcept { return {}; }` and
`cend()`. -/
def BasicVec.end : DefaultSentinel := {}

/-- `begin()` is at offset `0` and dereferences to the first element. -/
theorem BasicVec.begin_offset {α : Type u} {n : Nat} (addr : Nat) : (BasicVec.begin α n addr).offset = 0 :=
  rfl

theorem BasicVec.begin_atEnd_iff {α : Type u} {n : Nat} (addr : Nat) (h : 0 < n) :
    (BasicVec.begin α n addr).atEnd = false := by
  simp only [SimdIterator.atEnd, BasicVec.begin, SimdIterator.mk']
  have : (0 : Int) ≠ (n : Int) := by omega
  simp [this]

/-- The sentinel `end()` compares equal to `begin() + size()`
([simd.iterator] `operator==(simd-iterator, default_sentinel_t)`). -/
theorem BasicVec.begin_add_size_eq_end {α : Type u} {n : Nat} (addr : Nat)
    (h : OffsetInRange n ((BasicVec.begin α n addr).offset + (n : Int))) :
    ((BasicVec.begin α n addr).addEq (n : Int) h).atEnd = true := by
  simp only [BasicVec.begin, SimdIterator.addEq, SimdIterator.atEnd, SimdIterator.mk', Int.zero_add,
    beq_iff_eq]

/-- [simd.class]: `using value_type = T;` and `using abi_type = Abi;`. -/
def basicVecValueType (T : VecElem) (_A : AbiTag) : VecElem := T
def basicVecAbiType (_T : VecElem) (A : AbiTag) : AbiTag := A

/-! ## `vec<T, N>` ([simd.syn]) -/

/-- [simd.syn]: `vec<T, N>` is `basic_vec<T, deduce-abi-t<T, N>>`. -/
def vecTag (I : SimdImpl) (T : VecElem) (N : Nat) : Option AbiTag := I.deduce T N

/-- [simd.expos.abi]/6: `vec<T, N>::size()` is `N` when `deduce-abi-t<T, N>`
names a tag. -/
theorem vec_size {I : SimdImpl} {T : VecElem} {N : Nat} {A : AbiTag} (h : vecTag I T N = some A) :
    basicVecSize I T A = N ∧ I.isEnabled T A = true :=
  ⟨I.deduce_width T N A h, I.isEnabled_of_deduce h⟩

/-- The default template argument `N = simd-size-v<T, native-abi<T>>` names
an enabled `vec`. -/
theorem vec_native {I : SimdImpl} (T : VecElem) : I.isEnabled T (I.nativeAbi T) = true :=
  I.native_enabled T

/-! ## [simd.overview]/3: `real-type` -/

/-- The `value_type` of `rebind_t<f, V>` when present ([simd.traits]/4). -/
def rebindValueType (I : SimdImpl) (f : Fundamental) (V : DataType) : VecElem :=
  ((rebindType I (.fp f) V).map (fun D => (D.valueType).getD (.fp f))).getD (.fp f)

/-- [simd.overview]/3: the exposition-only member `real-type`. If `T` is a
specialization of `complex<f>`, it denotes `rebind_t<f, basic_vec<T, Abi>>`
(whose `value_type` is `f`); otherwise an unspecified non-array object type. -/
def realType (I : SimdImpl) (T : VecElem) (A : AbiTag) : VecElem :=
  match T with
  | .complex f => rebindValueType I f (.vec T A)
  | _ => I.realTypeOther T A

/-- If `basic_vec<complex<f>, A>` is enabled and its width is a supported
width for `f`, `rebind_t<f, basic_vec<complex<f>, A>>` exists: `complex<f>` is
vectorizable, hence so is `f`, and `deduce-abi-t<f, width>` names a tag. -/
theorem rebindType_complex {I : SimdImpl} {f : Fundamental} {A : AbiTag}
    (he : I.isEnabled (.complex f) A = true)
    (hm : I.vecWidth (.complex f) A ≤ I.maxWidth (.fp f)) :
    ∃ A', I.deduce (.fp f) (I.vecWidth (.complex f) A) = some A' := by
  have hv : I.isVectorizable (.complex f) = true := I.isVectorizable_of_enabled he
  have hvf : I.isVectorizable (.fp f) = true := hv
  have hw : 0 < I.vecWidth (.complex f) A := I.width_pos_of_enabled he
  obtain ⟨A', hA', -⟩ := I.deduce_exists (.fp f) (I.vecWidth (.complex f) A) hvf hw hm
  exact ⟨A', hA'⟩

/-- [simd.overview]/3: for enabled `basic_vec<complex<f>, A>`, `real-type`
denotes `rebind_t<f, basic_vec<complex<f>, A>>`, whose `value_type` is `f`;
so `real-type` is `f`. -/
theorem realType_complex_eq {I : SimdImpl} {f : Fundamental} {A : AbiTag}
    (he : I.isEnabled (.complex f) A = true)
    (hm : I.vecWidth (.complex f) A ≤ I.maxWidth (.fp f)) :
    realType I (.complex f) A = .fp f := by
  obtain ⟨A', hA'⟩ := rebindType_complex he hm
  have hrt : rebindType I (.fp f) (.vec (.complex f) A) = some (.vec (.fp f) A') := by
    unfold rebindType rebindAbi
    rw [show DataType.width I (DataType.vec (VecElem.complex f) A) = I.vecWidth (VecElem.complex f) A from rfl,
      hA']
    rfl
  simp only [realType, hrt, rebindValueType, Option.map_some, DataType.valueType, Option.getD_some]

/-- If `T` is not a specialization of `complex`, `real-type` is the
implementation's unspecified non-array object type. -/
theorem realType_not_complex {I : SimdImpl} {T : VecElem} {A : AbiTag}
    (h : ∀ f, T ≠ VecElem.complex f) : realType I T A = I.realTypeOther T A := by
  cases T with
  | int f => rfl
  | fp f => rfl
  | complex f => exact absurd rfl (h f)

/-- [simd.overview]/3: `real-type` is always a vectorizable type: `f` when
`T` is `complex<f>` (whenever `real-type` names the `rebind_t`), or the
implementation's choice otherwise. -/
theorem realType_vectorizable {I : SimdImpl} {T : VecElem} {A : AbiTag}
    (hv : I.isVectorizable T = true) : I.isVectorizable (realType I T A) = true := by
  cases T with
  | int f => exact I.realTypeOther_vec _ _
  | fp f => exact I.realTypeOther_vec _ _
  | complex f =>
      have hvf : I.isVectorizable (.fp f) = true := hv
      simp only [realType, rebindValueType]
      cases h : rebindType I (.fp f) (.vec (.complex f) A) with
      | none => exact hvf
      | some D =>
          simp only [rebindType, Option.map_eq_some_iff, rebindResult] at h
          obtain ⟨A', -, h2⟩ := h
          subst h2
          simp only [Option.map_some, Option.getD_some, DataType.valueType]
          exact hvf

/-- The `real-type` of an enabled `basic_vec<complex<f>, A>` has the width of
`basic_vec<complex<f>, A>` (as the `rebind_t` of [simd.traits] has). -/
theorem realType_width {I : SimdImpl} {f : Fundamental} {A : AbiTag}
    (he : I.isEnabled (.complex f) A = true)
    (hm : I.vecWidth (.complex f) A ≤ I.maxWidth (.fp f)) :
    ∃ A', I.vecWidth (realType I (.complex f) A) A' = I.vecWidth (.complex f) A := by
  obtain ⟨A', hA'⟩ := rebindType_complex he hm
  exact ⟨A', by rw [realType_complex_eq he hm]; exact I.deduce_width _ _ _ hA'⟩

end CppStd.Numerics.Part08
