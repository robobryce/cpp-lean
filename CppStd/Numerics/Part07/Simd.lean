import CppStd.Core

/-!
# [simd] Data-parallel types: [simd.general], [simd.expos]

The definitions of [simd.general] (vectorizable type, data-parallel type,
element type, width, element-wise operation, selected indices,
value-preserving conversion) and the exposition-only entities of
[simd.expos.defn] and [simd.expos.abi]. Implementation-defined and
unspecified choices are fields of `SimdImpl`.
-/

namespace CppStd.Numerics.Part07

/-! ## Types -/

/-- The arithmetic types relevant to [simd.general]/2 ([basic.fundamental],
[basic.extended.fp]). -/
inductive Arith where
  | bool
  | char | char8 | char16 | char32 | wchar
  | schar | short | int | long | longLong
  | uchar | ushort | uint | ulong | ulongLong
  | float | double | longDouble
  | float16 | float32 | float64 | float128 | bfloat16
  deriving Repr, DecidableEq, Inhabited

namespace Arith

/-- Standard signed integer types ([basic.fundamental]/1). -/
def isStandardSigned : Arith → Bool
  | schar | short | int | long | longLong => true
  | _ => false

/-- Standard unsigned integer types ([basic.fundamental]/2). -/
def isStandardUnsigned : Arith → Bool
  | uchar | ushort | uint | ulong | ulongLong => true
  | _ => false

/-- Standard integer types ([basic.fundamental]/1–2); `bool` is not one. -/
def isStandardInteger (a : Arith) : Bool := a.isStandardSigned || a.isStandardUnsigned

/-- Character types ([basic.fundamental]/11). -/
def isCharacter : Arith → Bool
  | char | char8 | char16 | char32 | wchar => true
  | _ => false

/-- Integral types ([basic.fundamental]/11): `bool`, character types and
integer types. -/
def isIntegral (a : Arith) : Bool := a == bool || a.isCharacter || a.isStandardInteger

/-- Floating-point types ([basic.fundamental]/12, [basic.extended.fp]). -/
def isFloatingPoint (a : Arith) : Bool := !a.isIntegral

end Arith

/-- Which of the extended floating-point types named in [simd.general]/2 the
implementation defines ([basic.extended.fp]: each is defined only if the
implementation supports the corresponding ISO/IEC 60559 format). -/
structure ExtendedFp where
  float16 : Bool
  float32 : Bool
  float64 : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Candidate element types: arithmetic types, `complex<T>` ([complex]), and
any other type (identified by a number). -/
inductive ElemTy where
  | arith (a : Arith)
  | complex (t : ElemTy)
  | other (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [simd.general]/2, first two items and the qualifier of the third:
whether an arithmetic type is vectorizable. `float` and `double` are;
`long double`, `bool`, `std::float128_t` and `std::bfloat16_t` are not;
`std::float16_t`, `std::float32_t`, `std::float64_t` are if defined. -/
def Arith.vectorizable (fp : ExtendedFp) : Arith → Bool
  | .float | .double => true
  | .float16 => fp.float16
  | .float32 => fp.float32
  | .float64 => fp.float64
  | a => a.isStandardInteger || a.isCharacter

/-- [simd.general]/2: the set of *vectorizable types* comprises
* all standard integer types, character types, and the types `float` and
  `double`;
* `std::float16_t`, `std::float32_t`, and `std::float64_t` if defined; and
* `complex<T>` where `T` is a vectorizable floating-point type. -/
def ElemTy.vectorizable (fp : ExtendedFp) : ElemTy → Bool
  | .arith a => a.vectorizable fp
  | .complex (.arith a) => a.isFloatingPoint && a.vectorizable fp
  | _ => false

section
private def noExt : ExtendedFp := ⟨false, false, false⟩
private def allExt : ExtendedFp := ⟨true, true, true⟩

#guard (ElemTy.arith .int).vectorizable noExt
#guard (ElemTy.arith .char8).vectorizable noExt
#guard (ElemTy.arith .double).vectorizable noExt
#guard !(ElemTy.arith .bool).vectorizable allExt
#guard !(ElemTy.arith .longDouble).vectorizable allExt
#guard !(ElemTy.arith .float128).vectorizable allExt
#guard !(ElemTy.arith .float16).vectorizable noExt
#guard (ElemTy.arith .float16).vectorizable allExt
#guard (ElemTy.complex (.arith .float)).vectorizable noExt
#guard (ElemTy.complex (.arith .float32)).vectorizable allExt
#guard !(ElemTy.complex (.arith .int)).vectorizable allExt
#guard !(ElemTy.complex (.complex (.arith .float))).vectorizable allExt
#guard !(ElemTy.complex (.arith .longDouble)).vectorizable allExt
end

/-- [simd.general]/2: the vectorizable arithmetic types are exactly the
standard integer types, the character types, `float`, `double` and the
defined ones among `float16_t`, `float32_t`, `float64_t`. -/
theorem Arith.vectorizable_iff (fp : ExtendedFp) (a : Arith) :
    a.vectorizable fp = true ↔
      a.isStandardInteger = true ∨ a.isCharacter = true ∨ a = .float ∨ a = .double ∨
      (a = .float16 ∧ fp.float16 = true) ∨ (a = .float32 ∧ fp.float32 = true) ∨
      (a = .float64 ∧ fp.float64 = true) := by
  cases a <;> simp [Arith.vectorizable, Arith.isStandardInteger, Arith.isStandardSigned,
    Arith.isStandardUnsigned, Arith.isCharacter]

/-- [simd.general]/2, third item: a vectorizable `complex<T>` has a
vectorizable floating-point `T`. -/
theorem ElemTy.vectorizable_complex (fp : ExtendedFp) (t : ElemTy)
    (h : (ElemTy.complex t).vectorizable fp = true) :
    ∃ a, t = .arith a ∧ a.isFloatingPoint = true ∧ a.vectorizable fp = true := by
  cases t with
  | arith a =>
    simp only [ElemTy.vectorizable, Bool.and_eq_true] at h
    exact ⟨a, rfl, h.1, h.2⟩
  | complex _ => simp [ElemTy.vectorizable] at h
  | other _ => simp [ElemTy.vectorizable] at h

/-- Types as they appear in [simd.expos]: element types, the specializations
`basic_vec<T, Abi>` and `basic_mask<Bytes, Abi>` ([simd.overview],
[simd.mask.overview]) for a type `Abi` of ABI-tag arguments, and any other
type. -/
inductive Ty (Abi : Type) where
  | elem (t : ElemTy)
  | basicVec (t : ElemTy) (abi : Abi)
  | basicMask (bytes : Nat) (abi : Abi)
  | other (id : Nat)
  deriving Repr, DecidableEq

/-! ## The implementation's choices -/

/-- The implementation-defined and unspecified choices of [simd.general] and
[simd.expos], with the constraints the draft places on them.

`Abi` is the set of types usable as the `Abi` template argument; an *ABI
tag* ([simd.expos.abi]/1: "a type that indicates a choice of size and binary
representation for objects of data-parallel type") is an element of it for
which `isAbiTag` holds. -/
structure SimdImpl where
  /-- Types that can be supplied as `Abi`. -/
  Abi : Type
  /-- [simd.expos.abi]/1,3: which of them are ABI tag types ("an
  implementation defines ABI tag types as necessary for the following
  aliases"). -/
  isAbiTag : Abi → Bool
  /-- [basic.extended.fp]: which extended floating-point types are defined. -/
  extFp : ExtendedFp
  /-- `sizeof(T)` for arithmetic types ([expr.sizeof]; implementation-defined). -/
  sizeofArith : Arith → Nat
  /-- [simd.general]/4–5 with [simd.overview]: `some w` when
  `basic_vec<T, Abi>` is enabled, `w` being its width; `none` when disabled. -/
  vecWidth : ElemTy → Abi → Option Nat
  /-- [simd.general]/4–5 with [simd.mask.overview]: likewise for
  `basic_mask<Bytes, Abi>`. -/
  maskWidth : Nat → Abi → Option Nat
  /-- [simd.general]/5: "A data-parallel type consists of one or more
  elements". -/
  vecWidth_pos : ∀ t a w, vecWidth t a = some w → 0 < w
  /-- [simd.general]/5 for masks. -/
  maskWidth_pos : ∀ b a w, maskWidth b a = some w → 0 < w
  /-- [simd.general]/5: the element type is "an underlying vectorizable
  type" ([simd.overview]: `basic_vec<T, Abi>` is disabled if `T` is not
  vectorizable). -/
  vec_enabled_vectorizable : ∀ t a w, vecWidth t a = some w → t.vectorizable extFp = true
  /-- [simd.expos.defn]/1: *simd-size-type* is an alias for a signed integer
  type. -/
  simdSizeType : Arith
  simdSizeType_signed : simdSizeType.isStandardSigned = true
  /-- [simd.expos.defn]/2: *integer-from*`<Bytes>` is an alias for a signed
  integer type `T` such that `sizeof(T)` equals `Bytes` (`none` when there
  is no such type, in which case the alias is not usable). -/
  integerFrom : Nat → Option Arith
  integerFrom_spec : ∀ b t, integerFrom b = some t →
    t.isStandardSigned = true ∧ sizeofArith t = b
  /-- [simd.expos.abi]/4: the implementation-defined maximum for `N`, which
  "can differ depending on `T`". -/
  maxWidth : ElemTy → Nat
  /-- [simd.expos.abi]/4: the maximum "is not smaller than 64". -/
  maxWidth_ge : ∀ t, 64 ≤ maxWidth t
  /-- [simd.expos.abi]/4: the type named by *deduce-abi-t*`<T, N>` (`N` is of
  the signed type *simd-size-type*). -/
  deduceAbi : ElemTy → Int → Abi
  /-- [simd.expos.abi]/4: *deduce-abi-t*`<T, N>` names an ABI tag type if and
  only if `T` is a vectorizable type, `N` is greater than zero, and `N` is
  not larger than the implementation-defined maximum; otherwise it names an
  unspecified type (which is therefore not an ABI tag type). -/
  deduceAbi_isAbiTag : ∀ t n, isAbiTag (deduceAbi t n) = true ↔
    (t.vectorizable extFp = true ∧ 0 < n ∧ n ≤ maxWidth t)
  /-- [simd.expos.abi]/5: if *deduce-abi-t*`<T, N>` names an ABI tag type,
  `basic_vec<T, deduce-abi-t<T, N>>` is enabled and
  *simd-size-v*`<T, deduce-abi-t<T, N>>` equals `N`. -/
  deduceAbi_width : ∀ t n, isAbiTag (deduceAbi t n) = true →
    vecWidth t (deduceAbi t n) = some n.toNat
  /-- [simd.expos.abi]/6: *native-abi*`<T>`, an implementation-defined alias. -/
  nativeAbi : ElemTy → Abi
  /-- [simd.expos.abi]/6: *native-abi*`<T>` is an alias "for an ABI tag". -/
  nativeAbi_isAbiTag : ∀ t, isAbiTag (nativeAbi t) = true
  /-- [simd.expos.abi]/6: "`basic_vec<T, native-abi<T>>` is an enabled
  specialization". This is stated for vectorizable `T`, since by
  [simd.overview] no specialization with a non-vectorizable `T` is enabled
  (`vec_enabled_vectorizable`). -/
  nativeAbi_enabled : ∀ t, t.vectorizable extFp = true → (vecWidth t (nativeAbi t)).isSome = true
  /-- [simd.expos.defn]/6–7: *deduced-vec-t*`<T>` is `decltype(x + x)` for an
  lvalue `x` of type `const T`; the result of overload resolution for `+`
  ([over.match.oper], [simd.binary]) is supplied here (`none` when `x + x`
  is ill-formed). -/
  plusResult : Ty Abi → Option (Ty Abi)
  /-- [simd.expos]: whether `static_cast<To>(declval<From>())` is a valid
  expression ([expr.static.cast]). -/
  staticCastValid : Ty Abi → Ty Abi → Bool

namespace SimdImpl

variable (I : SimdImpl)

/-! ## [simd.general] -/

/-- [simd.general]/3–4: each specialization of `basic_vec` or `basic_mask`
is either enabled or disabled. -/
def enabled : Ty I.Abi → Bool
  | .basicVec t a => (I.vecWidth t a).isSome
  | .basicMask b a => (I.maskWidth b a).isSome
  | _ => false

/-- [simd.general]/3: "The term *data-parallel type* refers to all enabled
specializations of the `basic_vec` and `basic_mask` class templates." -/
def isDataParallel (T : Ty I.Abi) : Bool := I.enabled T

/-- [simd.general]/5: the *width* of a data-parallel type, "a constant for
each data-parallel type". -/
def width : Ty I.Abi → Option Nat
  | .basicVec t a => I.vecWidth t a
  | .basicMask b a => I.maskWidth b a
  | _ => none

/-- [simd.general]/5: the *element type* of a data-parallel type: `T` for
`basic_vec<T, Abi>`; the elements of a `basic_mask` are of type `bool`
([simd.mask.overview]). -/
def elementType : Ty I.Abi → Option ElemTy
  | .basicVec t a => if (I.vecWidth t a).isSome then some t else none
  | .basicMask b a => if (I.maskWidth b a).isSome then some (.arith .bool) else none
  | _ => none

/-- [simd.general]/3,5: exactly the data-parallel types have a width. -/
theorem isDataParallel_iff_width (T : Ty I.Abi) :
    I.isDataParallel T = true ↔ ∃ w, I.width T = some w := by
  cases T <;> simp [isDataParallel, enabled, width, Option.isSome_iff_exists]

/-- [simd.general]/5: a data-parallel type consists of one or more elements. -/
theorem width_pos (T : Ty I.Abi) (w : Nat) (h : I.width T = some w) : 0 < w := by
  cases T with
  | basicVec t a => exact I.vecWidth_pos t a w h
  | basicMask b a => exact I.maskWidth_pos b a w h
  | elem _ => simp [width] at h
  | other _ => simp [width] at h

/-- [simd.general]/5: the element type of a `basic_vec` data-parallel type
is vectorizable. -/
theorem elementType_vectorizable (t : ElemTy) (a : I.Abi)
    (h : I.isDataParallel (.basicVec t a) = true) : t.vectorizable I.extFp = true := by
  simp only [isDataParallel, enabled, Option.isSome_iff_exists] at h
  obtain ⟨w, hw⟩ := h
  exact I.vec_enabled_vectorizable t a w hw

end SimdImpl

/-- [simd.general]/3,5: a *data-parallel object*, an object of data-parallel
type: its elements, "indexed from 0 to width − 1". `ε` is the type of
element values. -/
structure DataParallel (ε : Type) (width : Nat) where
  elem : Fin width → ε

namespace DataParallel

variable {ε : Type} {w : Nat}

@[ext] theorem ext' {a b : DataParallel ε w} (h : ∀ i, a.elem i = b.elem i) : a = b := by
  cases a; cases b; congr; funext i; exact h i

/-- The elements in index order. -/
def toList (v : DataParallel ε w) : List ε := List.ofFn v.elem

/-- A data-parallel object from a list of exactly `w` elements. -/
def ofList (l : List ε) (h : l.length = w) : DataParallel ε w := ⟨fun i => l[i.val]'(h ▸ i.isLt)⟩

/-- [simd.general]/6: a *unary element-wise operation* "applies a unary
operation to each element of a data-parallel object". -/
def unaryElementWise {δ : Type} (f : ε → δ) (v : DataParallel ε w) : DataParallel δ w :=
  ⟨fun i => f (v.elem i)⟩

/-- [simd.general]/6: a *binary element-wise operation* "applies a binary
operation to corresponding elements of two data-parallel objects". -/
def binaryElementWise {δ γ : Type} (f : ε → δ → γ) (a : DataParallel ε w)
    (b : DataParallel δ w) : DataParallel γ w :=
  ⟨fun i => f (a.elem i) (b.elem i)⟩

/-- [simd.general]/6: an *element-wise operation* "applies a specified
operation to the elements of one or more data-parallel objects": an `n`-ary
operation applied index by index. -/
def elementWise {n : Nat} {δ : Type} (f : (Fin n → ε) → δ)
    (args : Fin n → DataParallel ε w) : DataParallel δ w :=
  ⟨fun i => f fun k => (args k).elem i⟩

/-- A unary element-wise operation is the 1-ary case of an element-wise
operation ([simd.general]/6). -/
theorem unaryElementWise_eq {δ : Type} (f : ε → δ) (v : DataParallel ε w) :
    unaryElementWise f v = elementWise (n := 1) (fun x => f (x 0)) (fun _ => v) := rfl

/-- A binary element-wise operation (on one element type) is the 2-ary case
([simd.general]/6). -/
theorem binaryElementWise_eq {δ : Type} (f : ε → ε → δ) (a b : DataParallel ε w) :
    binaryElementWise f a b =
      elementWise (n := 2) (fun x => f (x 0) (x 1)) (fun k => if k = 0 then a else b) := rfl

/-- [simd.general]/6: "Each such application is unsequenced with respect to
the others." An evaluation schedule is an order in which the `w`
applications are carried out; `evalInOrder` runs the applications in that
order, writing each result to its index. -/
def evalInOrder {δ : Type} (f : ε → δ) (v : DataParallel ε w) (init : DataParallel δ w)
    (order : List (Fin w)) : DataParallel δ w :=
  order.foldl (fun acc i => ⟨fun j => if j = i then f (v.elem i) else acc.elem j⟩) init

/-- [simd.general]/6: because the applications are unsequenced, a
(side-effect-free) element-wise operation yields the same result for every
schedule that performs each application: the result does not depend on the
order. -/
theorem evalInOrder_eq {δ : Type} (f : ε → δ) (v : DataParallel ε w) (init : DataParallel δ w)
    (order : List (Fin w)) (h : ∀ i, i ∈ order) :
    evalInOrder f v init order = unaryElementWise f v := by
  have key : ∀ (order : List (Fin w)) (init : DataParallel δ w) (j : Fin w),
      (evalInOrder f v init order).elem j =
        if j ∈ order then f (v.elem j) else init.elem j := by
    intro order
    induction order with
    | nil => intro init j; simp [evalInOrder]
    | cons i rest ih =>
      intro init j
      have := ih ⟨fun j => if j = i then f (v.elem i) else init.elem j⟩ j
      simp only [evalInOrder, List.foldl_cons] at this ⊢
      rw [this]
      by_cases hj : j ∈ rest
      · simp [hj]
      · by_cases hji : j = i
        · subst hji; simp
        · simp [hj, hji]
  apply ext'
  intro j
  rw [key]
  simp [h j, unaryElementWise]

/-- [simd.general]/7: given a mask object `mask`, the *selected indices*
"signify the integers `i` in the range `[0, mask.size())` for which
`mask[i]` is `true`". -/
def selectedIndices (mask : DataParallel Bool w) : List (Fin w) :=
  (List.finRange w).filter mask.elem

/-- [simd.general]/7: given a data-parallel object `data`, the *selected
elements* "signify the elements `data[i]` for all selected indices `i`". -/
def selectedElements (mask : DataParallel Bool w) (data : DataParallel ε w) : List ε :=
  (selectedIndices mask).map data.elem

/-- [simd.general]/7: characterization of the selected indices. -/
theorem mem_selectedIndices (mask : DataParallel Bool w) (i : Fin w) :
    i ∈ selectedIndices mask ↔ mask.elem i = true := by
  simp [selectedIndices]

/-- [simd.general]/7: characterization of the selected elements. -/
theorem mem_selectedElements (mask : DataParallel Bool w) (data : DataParallel ε w) (x : ε) :
    x ∈ selectedElements mask data ↔ ∃ i, mask.elem i = true ∧ data.elem i = x := by
  simp [selectedElements, selectedIndices]

#guard (binaryElementWise (· + ·) (ofList [1, 2, 3, 4] rfl) (ofList [10, 20, 30, 40] rfl)).toList
  = [11, 22, 33, 44]
#guard (unaryElementWise (fun x : Int => -x) (ofList [1, 2, 3] rfl)).toList = [-1, -2, -3]
#guard (selectedIndices (ofList [true, false, true, true] rfl)).map Fin.val = [0, 2, 3]
#guard selectedElements (ε := Nat) (ofList [true, false, true, true] rfl) (ofList [5, 6, 7, 8] rfl)
  = [5, 7, 8]
#guard (evalInOrder (· * 2) (ofList [1, 2, 3] rfl) (ofList [0, 0, 0] rfl) [2, 0, 1]).toList
  = [2, 4, 6]

end DataParallel

/-- [simd.general]/8: "The conversion from an arithmetic type `U` to a
vectorizable type `T` is *value-preserving* if all possible values of `U`
can be represented with type `T`." `values t` is the set of values of type
`t` within a common domain `V` of mathematical values. -/
def ValuePreserving {τ V : Type} (values : τ → V → Prop) (U T : τ) : Prop :=
  ∀ v, values U v → values T v

/-- [simd.general]/8: being value-preserving is reflexive and transitive. -/
theorem ValuePreserving.refl {τ V : Type} (values : τ → V → Prop) (T : τ) :
    ValuePreserving values T T := fun _ h => h

theorem ValuePreserving.trans {τ V : Type} {values : τ → V → Prop} {A B C : τ}
    (h₁ : ValuePreserving values A B) (h₂ : ValuePreserving values B C) :
    ValuePreserving values A C := fun v h => h₂ v (h₁ v h)

/-- The representation of an integer type: signedness and width in bits
([basic.fundamental]/1–5: two's complement, range `-2^(N-1) … 2^(N-1)-1`
for signed and `0 … 2^N-1` for unsigned types of width `N`). -/
structure IntRep where
  signed : Bool
  bits : Nat
  deriving Repr, DecidableEq

/-- The smallest value of an integer type ([basic.fundamental]/1,2). -/
def IntRep.min (r : IntRep) : Int := if r.signed then -(2 ^ (r.bits - 1)) else 0

/-- The largest value of an integer type ([basic.fundamental]/1,2). -/
def IntRep.max (r : IntRep) : Int := if r.signed then 2 ^ (r.bits - 1) - 1 else 2 ^ r.bits - 1

/-- The values of an integer type. -/
def IntRep.values (r : IntRep) (v : Int) : Prop := r.min ≤ v ∧ v ≤ r.max

/-- [simd.general]/8 for integer types, decided on the bounds. -/
def valuePreservingInt (U T : IntRep) : Bool := decide (T.min ≤ U.min) && decide (U.max ≤ T.max)

/-- The decision procedure is sound for [simd.general]/8. -/
theorem valuePreservingInt_sound (U T : IntRep) (h : valuePreservingInt U T = true) :
    ValuePreserving IntRep.values U T := by
  simp only [valuePreservingInt, Bool.and_eq_true, decide_eq_true_eq] at h
  intro v hv
  exact ⟨Int.le_trans h.1 hv.1, Int.le_trans hv.2 h.2⟩

/-- The decision procedure is complete for [simd.general]/8 when `U` has at
least one value (`min ≤ max`). -/
theorem valuePreservingInt_complete (U T : IntRep) (hU : U.min ≤ U.max)
    (h : ValuePreserving IntRep.values U T) : valuePreservingInt U T = true := by
  simp only [valuePreservingInt, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨(h U.min ⟨Int.le_refl _, hU⟩).1, (h U.max ⟨hU, Int.le_refl _⟩).2⟩

-- `int` → `long long` and `unsigned short` → `int` are value-preserving;
-- `unsigned` → `int`, `int` → `unsigned` and `long long` → `int` are not.
#guard valuePreservingInt ⟨true, 32⟩ ⟨true, 64⟩
#guard valuePreservingInt ⟨false, 16⟩ ⟨true, 32⟩
#guard !valuePreservingInt ⟨false, 32⟩ ⟨true, 32⟩
#guard !valuePreservingInt ⟨true, 32⟩ ⟨false, 32⟩
#guard !valuePreservingInt ⟨true, 64⟩ ⟨true, 32⟩

/-- The templates specified in subclause [simd] that a program could attempt
to specialize (those named in this unit's range and the two class templates
of [simd.overview] and [simd.mask.overview]; `other` stands for every other
template of the subclause). -/
inductive SimdTemplate where
  | basicVec | basicMask | other (id : Nat)
  deriving Repr, DecidableEq

/-- A declaration in a program, as far as [simd.general]/9 is concerned. -/
inductive ProgramDecl where
  /-- An explicit specialization of a [simd] template. -/
  | explicitSpecialization (t : SimdTemplate)
  /-- A partial specialization of a [simd] template. -/
  | partialSpecialization (t : SimdTemplate)
  /-- Any other declaration. -/
  | unrelated
  deriving Repr, DecidableEq

/-- [simd.general]/9: "If a program declares an explicit or partial
specialization of any of the templates specified in subclause [simd], the
program is ill-formed, no diagnostic required." -/
def specializationConformance (program : List ProgramDecl) : Conformance :=
  if program.all (· == .unrelated) then .wellFormed else .illFormedNDR

/-- [simd.general]/9 as a `Requirement`. -/
def noUserSpecializations (program : List ProgramDecl) : Requirement where
  holds := ∀ d ∈ program, d = .unrelated
  onViolation := .illFormedNDR

theorem specializationConformance_wellFormed_iff (program : List ProgramDecl) :
    specializationConformance program = .wellFormed ↔ (noUserSpecializations program).holds := by
  simp only [specializationConformance, noUserSpecializations]
  split <;> rename_i h
  · simp only [List.all_eq_true, beq_iff_eq] at h; simpa using h
  · simp only [List.all_eq_true, beq_iff_eq] at h; simp [h]

#guard specializationConformance [.unrelated, .unrelated] = .wellFormed
#guard specializationConformance [.unrelated, .explicitSpecialization .basicVec] = .illFormedNDR
#guard specializationConformance [.partialSpecialization (.other 3)] = .illFormedNDR

/-! ## [simd.expos] and [simd.expos.defn] -/

/-- [simd.expos], synopsis: the exposition-only load and store flag types
declared here and specified in [simd.flags]: *convert-flag*,
*aligned-flag*, *overaligned-flag*`<N>`. -/
inductive ExposFlag where
  | convert
  | aligned
  | overaligned (n : Nat)
  deriving Repr, DecidableEq

namespace SimdImpl

variable (I : SimdImpl)

/-- [simd.expos.defn]/3: *simd-size-v*`<T, Abi>` "denotes the width of
`basic_vec<T, Abi>` if the specialization `basic_vec<T, Abi>` is enabled, or
`0` otherwise". -/
def simdSizeV (T : ElemTy) (abi : I.Abi) : Nat := (I.vecWidth T abi).getD 0

/-- [simd.expos.defn]/4: *mask-size-v*`<Bytes, Abi>` "denotes the width of
`basic_mask<Bytes, Abi>` if the specialization `basic_mask<Bytes, Abi>` is
enabled, or `0` otherwise". -/
def maskSizeV (bytes : Nat) (abi : I.Abi) : Nat := (I.maskWidth bytes abi).getD 0

/-- [simd.expos.defn]/3 with [simd.general]/5: *simd-size-v* is nonzero
exactly for enabled specializations. -/
theorem simdSizeV_pos_iff (T : ElemTy) (abi : I.Abi) :
    0 < I.simdSizeV T abi ↔ I.enabled (.basicVec T abi) = true := by
  simp only [simdSizeV, enabled]
  cases h : I.vecWidth T abi with
  | none => simp
  | some w => simpa using I.vecWidth_pos T abi w h

/-- [simd.expos.defn]/4 with [simd.general]/5: likewise for *mask-size-v*. -/
theorem maskSizeV_pos_iff (bytes : Nat) (abi : I.Abi) :
    0 < I.maskSizeV bytes abi ↔ I.enabled (.basicMask bytes abi) = true := by
  simp only [maskSizeV, enabled]
  cases h : I.maskWidth bytes abi with
  | none => simp
  | some w => simpa using I.maskWidth_pos bytes abi w h

/-- [simd.expos.defn]/5: *mask-element-size*`<basic_mask<Bytes, Abi>>` "has
the value `Bytes`" (no value is specified for other arguments). -/
def maskElementSize : Ty I.Abi → Option Nat
  | .basicMask bytes _ => some bytes
  | _ => none

/-- [simd.expos]: the concept *explicitly-convertible-to*`<From, To>`:
`requires { static_cast<To>(declval<From>()); }`. -/
def explicitlyConvertibleTo (From To : Ty I.Abi) : Bool := I.staticCastValid From To

/-- [simd.expos.defn]/6–7: *deduced-vec-t*`<T>` is an alias for
`decltype(x + x)` where `x` denotes an lvalue of type `const T`. -/
def deducedVecT (T : Ty I.Abi) : Option (Ty I.Abi) := I.plusResult T

/-- `is_default_constructible_v<V>` for the specializations of `basic_vec`
and `basic_mask`: enabled specializations are default constructible,
disabled ones have a deleted default constructor ([simd.overview],
[simd.mask.overview]). -/
def defaultConstructible (V : Ty I.Abi) : Bool := I.enabled V

/-- [simd.expos]: the concept *simd-vec-type*`<V>`:
`same_as<V, basic_vec<typename V::value_type, typename V::abi_type>> &&
is_default_constructible_v<V>`. -/
def simdVecType : Ty I.Abi → Bool
  | V@(.basicVec _ _) => I.defaultConstructible V
  | _ => false

/-- [simd.expos]: the concept *simd-mask-type*`<V>`:
`same_as<V, basic_mask<mask-element-size<V>, typename V::abi_type>> &&
is_default_constructible_v<V>`. -/
def simdMaskType : Ty I.Abi → Bool
  | V@(.basicMask _ _) => I.defaultConstructible V
  | _ => false

/-- `V::value_type` for a `basic_vec` specialization ([simd.overview]). -/
def valueType : Ty I.Abi → Option ElemTy
  | .basicVec t _ => some t
  | _ => none

/-- `floating_point<T>` ([concepts.arithmetic]) on element types. -/
def _root_.CppStd.Numerics.Part07.ElemTy.isFloatingPoint : ElemTy → Bool
  | .arith a => a.isFloatingPoint
  | _ => false

/-- `integral<T>` ([concepts.arithmetic]) on element types. -/
def _root_.CppStd.Numerics.Part07.ElemTy.isIntegral : ElemTy → Bool
  | .arith a => a.isIntegral
  | _ => false

/-- [simd.expos]: the concept *simd-floating-point*`<V>`:
*simd-vec-type*`<V> && floating_point<typename V::value_type>`. -/
def simdFloatingPoint (V : Ty I.Abi) : Bool :=
  I.simdVecType V && ((I.valueType V).map ElemTy.isFloatingPoint).getD false

/-- [simd.expos]: the concept *simd-integral*`<V>`:
*simd-vec-type*`<V> && integral<typename V::value_type>`. -/
def simdIntegral (V : Ty I.Abi) : Bool :=
  I.simdVecType V && ((I.valueType V).map ElemTy.isIntegral).getD false

/-- [simd.expos]: *simd-complex-value-type*`<V>` is
`V::value_type::value_type`. -/
def simdComplexValueType (V : Ty I.Abi) : Option ElemTy :=
  match I.valueType V with
  | some (.complex t) => some t
  | _ => none

/-- [simd.expos]: the concept *simd-complex*`<V>`: *simd-vec-type*`<V> &&
same_as<typename V::value_type, complex<simd-complex-value-type<V>>>`. -/
def simdComplex (V : Ty I.Abi) : Bool :=
  I.simdVecType V &&
    (match I.valueType V, I.simdComplexValueType V with
     | some vt, some c => vt == .complex c
     | _, _ => false)

/-- [simd.expos]: the concept *math-floating-point*`<T>`:
*simd-floating-point*`<deduced-vec-t<T>>`. -/
def mathFloatingPoint (T : Ty I.Abi) : Bool :=
  match I.deducedVecT T with
  | some V => I.simdFloatingPoint V
  | none => false

/-- [simd.expos]: *simd-vec-type* holds exactly for the enabled
specializations of `basic_vec`. -/
theorem simdVecType_iff (V : Ty I.Abi) :
    I.simdVecType V = true ↔ ∃ t a, V = .basicVec t a ∧ (I.vecWidth t a).isSome = true := by
  cases V with
  | basicVec t a =>
    show (I.vecWidth t a).isSome = true ↔ _
    constructor
    · intro h; exact ⟨t, a, rfl, h⟩
    · rintro ⟨t', a', heq, h⟩; cases heq; exact h
  | elem _ => simp [simdVecType]
  | basicMask _ _ => simp [simdVecType]
  | other _ => simp [simdVecType]

/-- [simd.expos]: *simd-mask-type* holds exactly for the enabled
specializations of `basic_mask`, whose first argument is then
*mask-element-size*`<V>` ([simd.expos.defn]/5). -/
theorem simdMaskType_iff (V : Ty I.Abi) :
    I.simdMaskType V = true ↔
      ∃ b a, V = .basicMask b a ∧ I.maskElementSize V = some b ∧
        (I.maskWidth b a).isSome = true := by
  cases V with
  | basicMask b a =>
    show (I.maskWidth b a).isSome = true ↔ _
    constructor
    · intro h; exact ⟨b, a, rfl, rfl, h⟩
    · rintro ⟨b', a', heq, -, h⟩; cases heq; exact h
  | elem _ => simp [simdMaskType]
  | basicVec _ _ => simp [simdMaskType]
  | other _ => simp [simdMaskType]

/-- [simd.expos] with [simd.general]/2,5: a type satisfying
*simd-vec-type* is a data-parallel type; the three refinements are mutually
exclusive, and a *simd-complex* type has a vectorizable floating-point
complex value type. -/
theorem simdVecType_dataParallel (V : Ty I.Abi) (h : I.simdVecType V = true) :
    I.isDataParallel V = true := by
  cases V <;> simp_all [simdVecType, defaultConstructible, isDataParallel]

theorem simdComplex_valueType (V : Ty I.Abi) (h : I.simdComplex V = true) :
    ∃ a, I.simdComplexValueType V = some (.arith a) ∧ a.isFloatingPoint = true ∧
      a.vectorizable I.extFp = true := by
  cases V with
  | basicVec t abi =>
    simp only [simdComplex, Bool.and_eq_true] at h
    have hen := (I.simdVecType_iff _).1 h.1
    obtain ⟨t', a', heq, hsome⟩ := hen
    cases heq
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
    have hv := I.vec_enabled_vectorizable t abi w hw
    cases t with
    | complex c =>
      obtain ⟨a, rfl, h1, h2⟩ := ElemTy.vectorizable_complex _ _ hv
      exact ⟨a, rfl, h1, h2⟩
    | arith _ => simp [simdComplexValueType, valueType] at h
    | other _ => simp [simdComplexValueType, valueType] at h
  | elem _ => simp [simdComplex, simdVecType] at h
  | basicMask _ _ => simp [simdComplex, simdVecType] at h
  | other _ => simp [simdComplex, simdVecType] at h

theorem simdFloatingPoint_not_integral (V : Ty I.Abi) (h : I.simdFloatingPoint V = true) :
    I.simdIntegral V = false := by
  cases V with
  | basicVec t abi =>
    cases t with
    | arith a =>
      simp only [simdFloatingPoint, valueType, Option.map, Option.getD, ElemTy.isFloatingPoint,
        Arith.isFloatingPoint, Bool.and_eq_true, Bool.not_eq_true'] at h
      simp [simdIntegral, valueType, ElemTy.isIntegral, h.2]
    | complex _ => simp [simdIntegral, valueType, ElemTy.isIntegral]
    | other _ => simp [simdIntegral, valueType, ElemTy.isIntegral]
  | elem _ => simp [simdIntegral, simdVecType]
  | basicMask _ _ => simp [simdIntegral, simdVecType]
  | other _ => simp [simdIntegral, simdVecType]

end SimdImpl

/-- A callable of type `BinaryOperation` as [simd.expos.defn]/8 views it:
for every width (i.e. for `basic_vec<T, Abi>` with any ABI tag `Abi`),
whether it can be invoked with two such arguments returning the same type,
and the result if so. `ε` is the type of values of `T`. -/
structure BinaryOperation (ε : Type) where
  invoke : (w : Nat) → Option (DataParallel ε w → DataParallel ε w → DataParallel ε w)

/-- [simd.expos.defn]/8, the syntactic part of the concept
*reduction-binary-operation*`<BinaryOperation, T>`:
`requires (const BinaryOperation binary_op, const vec<T, 1> v)
{ { binary_op(v, v) } -> same_as<vec<T, 1>>; }`. -/
def BinaryOperation.satisfiesReduction {ε : Type} (op : BinaryOperation ε) : Bool :=
  (op.invoke 1).isSome

/-- [simd.expos.defn]/8: types `BinaryOperation` and `T` model
*reduction-binary-operation* only if
* `BinaryOperation` is a binary element-wise operation and the operation is
  commutative;
* an object of type `BinaryOperation` can be invoked with two arguments of
  type `basic_vec<T, Abi>`, with unspecified ABI tag `Abi`, returning a
  `basic_vec<T, Abi>`. -/
structure BinaryOperation.ModelsReduction {ε : Type} (op : BinaryOperation ε) : Prop where
  /-- The requires-expression is satisfied. -/
  satisfied : op.satisfiesReduction = true
  /-- Invocable at every width (unspecified ABI tag). -/
  invocable : ∀ w, (op.invoke w).isSome = true
  /-- It is a binary element-wise operation, and the operation is commutative. -/
  elementWise : ∃ f : ε → ε → ε, (∀ x y, f x y = f y x) ∧
    ∀ w g, op.invoke w = some g → ∀ a b, g a b = DataParallel.binaryElementWise f a b

/-- The `BinaryOperation` that applies `f` element-wise at every width
(e.g. `std::plus<>`). -/
def BinaryOperation.ofElementOp {ε : Type} (f : ε → ε → ε) : BinaryOperation ε :=
  ⟨fun _ => some (DataParallel.binaryElementWise f)⟩

/-- [simd.expos.defn]/8: a commutative operation applied element-wise models
*reduction-binary-operation*. -/
theorem BinaryOperation.ofElementOp_models {ε : Type} (f : ε → ε → ε)
    (comm : ∀ x y, f x y = f y x) : (BinaryOperation.ofElementOp f).ModelsReduction where
  satisfied := rfl
  invocable _ := rfl
  elementWise := ⟨f, comm, by
    intro w g hg a b
    simp only [ofElementOp, Option.some.injEq] at hg
    rw [← hg]⟩

/-- [simd.expos.defn]/8: integer addition (`std::plus<>` on `vec<int, N>`)
models the concept. -/
example : (BinaryOperation.ofElementOp (· + · : Int → Int → Int)).ModelsReduction :=
  BinaryOperation.ofElementOp_models _ Int.add_comm

/-- [simd.expos.defn]/8: a modelled operation commutes on data-parallel
objects of every width. -/
theorem BinaryOperation.ModelsReduction.comm {ε : Type} {op : BinaryOperation ε}
    (h : op.ModelsReduction) (w : Nat) (g) (hg : op.invoke w = some g)
    (a b : DataParallel ε w) : g a b = g b a := by
  obtain ⟨f, hc, hf⟩ := h.elementWise
  rw [hf w g hg, hf w g hg]
  apply DataParallel.ext'
  intro i
  exact hc _ _

/-- [simd.expos.defn]/8: subtraction satisfies the requires-expression but
does not model the concept (it is not commutative). -/
example : (BinaryOperation.ofElementOp (· - · : Int → Int → Int)).satisfiesReduction = true ∧
    ¬ (BinaryOperation.ofElementOp (· - · : Int → Int → Int)).ModelsReduction := by
  refine ⟨rfl, fun h => ?_⟩
  have := h.comm 1 _ rfl ⟨fun _ => 1⟩ ⟨fun _ => 0⟩
  have := congrArg (fun v => v.elem 0) this
  simp [DataParallel.binaryElementWise] at this

/-! ## [simd.expos.abi] -/

namespace SimdImpl

variable (I : SimdImpl)

/-- [simd.expos.abi]/1, note: "The ABI tag, together with a given element
type, implies the width." -/
def abiWidth (T : ElemTy) (abi : I.Abi) : Option Nat := I.vecWidth T abi

/-- [simd.expos.abi]/4: *deduce-abi-t*`<T, N>` names an ABI tag for every
vectorizable `T` and every `N` from 1 to 64, whatever the
implementation-defined maximum. -/
theorem deduceAbi_upTo64 (T : ElemTy) (hT : T.vectorizable I.extFp = true) (n : Int)
    (h0 : 0 < n) (h64 : n ≤ 64) : I.isAbiTag (I.deduceAbi T n) = true :=
  (I.deduceAbi_isAbiTag T n).2
    ⟨hT, h0, Int.le_trans h64 (Int.ofNat_le.2 (I.maxWidth_ge T))⟩

/-- [simd.expos.abi]/4: for non-vectorizable `T` or `N ≤ 0`,
*deduce-abi-t*`<T, N>` is not an ABI tag type. -/
theorem deduceAbi_not_tag (T : ElemTy) (n : Int)
    (h : T.vectorizable I.extFp = false ∨ n ≤ 0) : I.isAbiTag (I.deduceAbi T n) = false := by
  cases hh : I.isAbiTag (I.deduceAbi T n) with
  | false => rfl
  | true =>
    have := (I.deduceAbi_isAbiTag T n).1 hh
    rcases h with h | h
    · rw [this.1] at h; cases h
    · exact absurd this.2.1 (Int.not_lt.2 h)

/-- [simd.expos.abi]/5: *simd-size-v*`<T, deduce-abi-t<T, N>>` equals `N`. -/
theorem simdSizeV_deduceAbi (T : ElemTy) (n : Int)
    (h : I.isAbiTag (I.deduceAbi T n) = true) :
    (I.simdSizeV T (I.deduceAbi T n) : Int) = n := by
  have hpos := ((I.deduceAbi_isAbiTag T n).1 h).2.1
  simp only [simdSizeV, I.deduceAbi_width T n h, Option.getD_some]
  exact Int.toNat_of_nonneg (Int.le_of_lt hpos)

/-- [simd.expos.abi]/5: `basic_vec<T, deduce-abi-t<T, N>>` is enabled. -/
theorem enabled_deduceAbi (T : ElemTy) (n : Int) (h : I.isAbiTag (I.deduceAbi T n) = true) :
    I.enabled (.basicVec T (I.deduceAbi T n)) = true := by
  simp [enabled, I.deduceAbi_width T n h]

/-- [simd.expos.abi]/5: such a specialization satisfies *simd-vec-type*. -/
theorem simdVecType_deduceAbi (T : ElemTy) (n : Int)
    (h : I.isAbiTag (I.deduceAbi T n) = true) :
    I.simdVecType (.basicVec T (I.deduceAbi T n)) = true :=
  I.enabled_deduceAbi T n h

/-- [simd.expos.abi]/6: `basic_vec<T, native-abi<T>>` has a positive width
for vectorizable `T`. -/
theorem simdSizeV_nativeAbi_pos (T : ElemTy) (hT : T.vectorizable I.extFp = true) :
    0 < I.simdSizeV T (I.nativeAbi T) :=
  (I.simdSizeV_pos_iff T _).2 (I.nativeAbi_enabled T hT)

end SimdImpl

/-! ### Example of [simd.expos.abi]/6

"Consider a target architecture supporting the ABI tags `__simd128` and
`__simd256`, where hardware support for `__simd256` exists only for
floating-point types. The implementation therefore defines
*native-abi*`<T>` as an alias for `__simd256` if `T` is a floating-point
type, and `__simd128` otherwise." -/

/-- The ABI-argument types of the example implementation: the two register
tags, a fixed-size tag for each width (for *deduce-abi-t*), and a type that
is not an ABI tag. -/
inductive ExampleAbi where
  | simd128
  | simd256
  | fixed (n : Nat)
  | notATag
  deriving Repr, DecidableEq

/-- Sizes of the arithmetic types on the example target (LP64). -/
def exampleSizeof : Arith → Nat
  | .bool | .char | .char8 | .schar | .uchar => 1
  | .char16 | .short | .ushort | .float16 | .bfloat16 => 2
  | .char32 | .wchar | .int | .uint | .float | .float32 => 4
  | .long | .ulong | .longLong | .ulongLong | .double | .float64 => 8
  | .longDouble | .float128 => 16

/-- `sizeof` of a vectorizable element type on the example target. -/
def exampleElemSize : ElemTy → Nat
  | .arith a => exampleSizeof a
  | .complex (.arith a) => 2 * exampleSizeof a
  | _ => 0

/-- Widths of `basic_vec` on the example target: `__simd256` only for
floating-point element types. -/
def exampleVecWidth (t : ElemTy) (abi : ExampleAbi) : Option Nat :=
  if t.vectorizable ⟨false, false, false⟩ then
    match abi with
    | .simd128 => some (16 / exampleElemSize t)
    | .simd256 => if t.isFloatingPoint then some (32 / exampleElemSize t) else none
    | .fixed n => if 0 < n ∧ n ≤ 64 then some n else none
    | .notATag => none
  else none

theorem exampleElemSize_bounds (t : ElemTy) (h : t.vectorizable ⟨false, false, false⟩ = true) :
    0 < exampleElemSize t ∧ exampleElemSize t ≤ 16 := by
  match t with
  | .arith a => cases a <;> simp_all [exampleElemSize, exampleSizeof, ElemTy.vectorizable,
      Arith.vectorizable, Arith.isStandardInteger, Arith.isStandardSigned,
      Arith.isStandardUnsigned, Arith.isCharacter]
  | .complex (.arith a) => cases a <;> simp_all [exampleElemSize, exampleSizeof,
      ElemTy.vectorizable, Arith.vectorizable, Arith.isFloatingPoint, Arith.isIntegral,
      Arith.isStandardInteger, Arith.isStandardSigned, Arith.isStandardUnsigned,
      Arith.isCharacter]
  | .complex (.complex _) => simp [ElemTy.vectorizable] at h
  | .complex (.other _) => simp [ElemTy.vectorizable] at h
  | .other _ => simp [ElemTy.vectorizable] at h

/-- The implementation of the example in [simd.expos.abi]/6: it satisfies
every constraint of `SimdImpl`. -/
def exampleImpl : SimdImpl where
  Abi := ExampleAbi
  isAbiTag a := a != .notATag
  extFp := ⟨false, false, false⟩
  sizeofArith := exampleSizeof
  vecWidth := exampleVecWidth
  maskWidth b abi :=
    if b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8 ∨ b = 16 then
      match abi with
      | .simd128 => some (16 / b)
      | .simd256 => if b = 16 then some 2 else if b = 1 then none else some (32 / b)
      | .fixed n => if 0 < n ∧ n ≤ 64 then some n else none
      | .notATag => none
    else none
  vecWidth_pos t a w h := by
    unfold exampleVecWidth at h
    split at h
    · rename_i hv
      have hb := exampleElemSize_bounds t hv
      cases a with
      | simd128 =>
        simp only [Option.some.injEq] at h; subst h
        exact Nat.div_pos hb.2 hb.1
      | simd256 =>
        simp only at h
        split at h
        · simp only [Option.some.injEq] at h; subst h
          exact Nat.div_pos (by omega) hb.1
        · cases h
      | fixed n =>
        simp only at h
        split at h
        · simp only [Option.some.injEq] at h; omega
        · cases h
      | notATag => cases h
    · cases h
  maskWidth_pos b a w h := by
    split at h
    · rename_i hb
      cases a with
      | simd128 =>
        simp only [Option.some.injEq] at h; subst h
        rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
      | simd256 =>
        simp only at h
        rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp at h <;> omega
      | fixed n =>
        simp only at h
        split at h
        · simp only [Option.some.injEq] at h; omega
        · cases h
      | notATag => cases h
    · cases h
  vec_enabled_vectorizable t a w h := by
    unfold exampleVecWidth at h
    split at h
    · assumption
    · cases h
  simdSizeType := .int
  simdSizeType_signed := rfl
  integerFrom
    | 1 => some .schar
    | 2 => some .short
    | 4 => some .int
    | 8 => some .long
    | _ => none
  integerFrom_spec b t h := by
    split at h <;> cases h <;> exact ⟨rfl, rfl⟩
  maxWidth _ := 64
  maxWidth_ge _ := Nat.le_refl _
  deduceAbi t n :=
    if t.vectorizable ⟨false, false, false⟩ ∧ 0 < n ∧ n ≤ 64 then .fixed n.toNat else .notATag
  deduceAbi_isAbiTag t n := by
    split
    · rename_i h; exact ⟨fun _ => h, fun _ => by simp⟩
    · rename_i h; exact ⟨fun hh => absurd hh (by simp), fun hh => absurd hh h⟩
  deduceAbi_width t n h := by
    by_cases hc : t.vectorizable ⟨false, false, false⟩ = true ∧ 0 < n ∧ n ≤ 64
    · have h1 : 0 < n.toNat ∧ n.toNat ≤ 64 := by omega
      have h2 : 0 < n ∧ n ≤ 64 := hc.2
      simp [exampleVecWidth, hc.1, h1, h2]
    · simp [if_neg hc] at h
  nativeAbi t := if t.isFloatingPoint then .simd256 else .simd128
  nativeAbi_isAbiTag t := by split <;> rfl
  nativeAbi_enabled t h := by
    by_cases hf : t.isFloatingPoint = true
    · simp [exampleVecWidth, h, hf]
    · simp [exampleVecWidth, h, hf]
  plusResult
    | .elem (.arith a) => some (.elem (.arith a))
    | .elem t => some (.elem t)
    | V@(.basicVec _ _) => some V
    | _ => none
  staticCastValid a b := a == b

-- [simd.expos.abi]/6, example: *native-abi* is `__simd256` for
-- floating-point types and `__simd128` otherwise.
#guard id (α := ExampleAbi) (exampleImpl.nativeAbi (.arith .float)) == .simd256
#guard id (α := ExampleAbi) (exampleImpl.nativeAbi (.arith .double)) == .simd256
#guard id (α := ExampleAbi) (exampleImpl.nativeAbi (.arith .int)) == .simd128
#guard id (α := ExampleAbi) (exampleImpl.nativeAbi (.arith .char)) == .simd128
-- [simd.expos.abi]/1, note: the tag and the element type imply the width.
#guard exampleImpl.abiWidth (.arith .float) .simd256 = some 8
#guard exampleImpl.abiWidth (.arith .double) .simd256 = some 4
#guard exampleImpl.abiWidth (.arith .int) .simd128 = some 4
#guard exampleImpl.abiWidth (.arith .schar) .simd128 = some 16
-- "hardware support for `__simd256` exists only for floating-point types":
-- [simd.expos.defn]/3, *simd-size-v* is 0 for the disabled specialization.
#guard exampleImpl.simdSizeV (.arith .int) .simd256 = 0
#guard !exampleImpl.enabled (.basicVec (.arith .int) .simd256)
#guard exampleImpl.simdSizeV (.arith .bool) .simd128 = 0
-- [simd.expos.abi]/4–5.
#guard exampleImpl.isAbiTag (exampleImpl.deduceAbi (.arith .int) 7)
#guard exampleImpl.simdSizeV (.arith .int) (exampleImpl.deduceAbi (.arith .int) 7) = 7
#guard !exampleImpl.isAbiTag (exampleImpl.deduceAbi (.arith .int) 0)
#guard !exampleImpl.isAbiTag (exampleImpl.deduceAbi (.arith .int) 65)
#guard !exampleImpl.isAbiTag (exampleImpl.deduceAbi (.arith .bool) 4)
-- [simd.expos] concepts.
#guard exampleImpl.simdVecType (.basicVec (.arith .float) .simd256)
#guard exampleImpl.simdFloatingPoint (.basicVec (.arith .float) .simd256)
#guard !exampleImpl.simdIntegral (.basicVec (.arith .float) .simd256)
#guard exampleImpl.simdIntegral (.basicVec (.arith .uint) .simd128)
#guard exampleImpl.simdComplex (.basicVec (.complex (.arith .float)) .simd128)
#guard exampleImpl.simdComplexValueType (.basicVec (.complex (.arith .float)) .simd128)
  = some (.arith .float)
#guard !exampleImpl.simdVecType (.basicMask 4 .simd128)
#guard exampleImpl.simdMaskType (.basicMask 4 .simd128)
#guard exampleImpl.maskElementSize (.basicMask 4 .simd128) = some 4
#guard exampleImpl.maskSizeV 4 .simd128 = 4
#guard exampleImpl.maskSizeV 3 .simd128 = 0
#guard exampleImpl.mathFloatingPoint (.basicVec (.arith .double) .simd256)
#guard !exampleImpl.mathFloatingPoint (.elem (.arith .double))
#guard exampleImpl.integerFrom 4 = some .int

end CppStd.Numerics.Part07
