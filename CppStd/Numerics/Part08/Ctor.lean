import CppStd.Numerics.Part08.Class
import CppStd.Numerics.Part08.Flags

/-!
# [simd.ctor]: `basic_vec` constructors

Each constructor is specified by a constraint on the argument type (a
`Bool`-valued predicate on a description of the argument), an effect on the
abstract state (a function producing the `Vec` of elements), and remarks
(`explicit`-ness, the number and order of generator invocations). Conversions
`static_cast<value_type>(u)` are parameters of the argument description; whether
such a conversion is value-preserving is, for arithmetic types, a property of
the implementation's integer widths ([simd.general]/8).
-/

namespace CppStd.Numerics.Part08

/-! ## Value-preserving conversions ([simd.general]/8) -/

/-- [simd.general]/8: the conversion from an arithmetic type `f` to a
vectorizable type `t` is *value-preserving* if all possible values of `f` can
be represented with type `t`. -/
def ValuePreserving (I : Implementation) (f t : Fundamental) : Prop :=
  ∀ v, I.representable f v → I.representable t v

theorem ValuePreserving.trans {I : Implementation} {a b c : Fundamental}
    (h₁ : ValuePreserving I a b) (h₂ : ValuePreserving I b c) : ValuePreserving I a c :=
  fun v hv => h₂ v (h₁ v hv)

/-- A signed type is not `bool`. -/
theorem ne_bool_of_signed {I : Implementation} {a : Fundamental} (h : I.isSigned a = true) :
    a ≠ Fundamental.bool := by intro h'; subst h'; simp [Implementation.isSigned, Fundamental.isSignedInteger, Fundamental.isStandardSigned] at h

/-- [conv.rank]: a signed type admits every value of a signed type no wider
than it, so the conversion is value-preserving. -/
theorem ValuePreserving.mono_signed {I : Implementation} {a b : Fundamental}
    (hwa : 0 < I.width a) (hsa : I.isSigned a = true) (hsb : I.isSigned b = true)
    (hw : I.width a ≤ I.width b) : ValuePreserving I a b := by
  have hbb : b ≠ Fundamental.bool := ne_bool_of_signed hsb
  have hwb : 0 < I.width b := Nat.lt_of_lt_of_le hwa hw
  intro v hv
  simp only [Implementation.representable, ne_bool_of_signed hsa, hsa, ite_false] at hv
  have hpow : (2 : Int) ^ (I.width a - 1) ≤ 2 ^ (I.width b - 1) := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega) (show I.width a - 1 ≤ I.width b - 1 by omega)
    exact_mod_cast h
  simp only [Implementation.representable, hbb, hsb, ite_false]
  obtain ⟨h1, h2⟩ := hv
  constructor <;> omega

/-- An unsigned type admits every value of an unsigned type no wider than it. -/
theorem ValuePreserving.mono_unsigned {I : Implementation} {a b : Fundamental}
    (hba : a ≠ Fundamental.bool) (hbb : b ≠ Fundamental.bool)
    (hsa : I.isSigned a = false) (hsb : I.isSigned b = false)
    (hw : I.width a ≤ I.width b) : ValuePreserving I a b := by
  intro v hv
  simp only [Implementation.representable, hba, hsa, ite_false] at hv
  have hpow : (2 : Int) ^ I.width a ≤ 2 ^ I.width b := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega) hw
    exact_mod_cast h
  simp only [Implementation.representable, hbb, hsb, ite_false]
  obtain ⟨h1, h2⟩ := hv
  constructor <;> omega

/-- `int` has positive width ([basic.fundamental] Table). -/
theorem Implementation.width_int_pos (I : Implementation) : 0 < I.width .int :=
  Nat.lt_of_lt_of_le (by omega) I.width_int

/-- `short` has positive width. -/
theorem Implementation.width_short_pos (I : Implementation) : 0 < I.width .short :=
  Nat.lt_of_lt_of_le (by omega) I.width_short

/-- `int` to `long` is value-preserving ([basic.fundamental]/4). -/
theorem ValuePreserving.int_long (I : Implementation) : ValuePreserving I .int .long :=
  ValuePreserving.mono_signed (Implementation.width_int_pos I) rfl rfl I.width_mono.2.2.1

/-- `short` to `int` is value-preserving. -/
theorem ValuePreserving.short_int (I : Implementation) : ValuePreserving I .short .int :=
  ValuePreserving.mono_signed (Implementation.width_short_pos I) rfl rfl I.width_mono.2.1

/-- `unsigned int` to `unsigned long` is value-preserving. -/
theorem ValuePreserving.uint_ulong (I : Implementation) : ValuePreserving I .unsignedInt .unsignedLong :=
  ValuePreserving.mono_unsigned (by decide) (by decide) rfl rfl
    (show I.width (.toUnsigned .int) ≤ I.width (.toUnsigned .long) by rw [I.width_unsigned .int, I.width_unsigned .long]; exact I.width_mono.2.2.1)

/-- Value-preservation is decidable for the types `CppStd.Core` knows: a
conversion is value-preserving iff every value in the source range is in the
target range; this is a *check* for the bounded integral types via the widths. -/
def valuePreservingBool (I : Implementation) (f t : Fundamental) : Bool :=
  if I.isSigned f = I.isSigned t then I.width f ≤ I.width t
  else if I.isSigned f = false then (2 ^ I.width f : Int) ≤ 2 ^ (I.width t - 1)
  else False

/-- Unsigned-to-signed is value-preserving only if the signed type is wider. -/
theorem valuePreservingBool_unsigned_signed {I : Implementation} {f t : Fundamental}
    (hf : I.isSigned f = false) (ht : I.isSigned t = true) :
    valuePreservingBool I f t = true ↔ (2 : Int) ^ I.width f ≤ 2 ^ (I.width t - 1) := by
  simp [valuePreservingBool, hf, ht]

/-! ## `basic_vec(U&& value)` ([simd.ctor]) -/

/-- Description of an argument type `From = remove_cvref_t<U>` for the
constructor `basic_vec(U&& value)`: the conversion used for each element and
the facts [simd.ctor]/2 constrains. -/
structure FromDesc (α : Type u) (F : Type v) where
  /-- `U` satisfies `convertible_to<value_type>`: `static_cast<value_type>(u)`. -/
  conv : F → α
  /-- `From` is an arithmetic type ([basic.fundamental]/14). -/
  isArithmetic : Bool
  /-- The conversion `From → value_type` is value-preserving ([simd.general]/8). -/
  valuePreserving : Bool
  /-- `From` satisfies the exposition-only concept `constexpr-wrapper-like`
  ([simd.syn] helpers): a type with a `static constexpr` member `value`. -/
  isWrapper : Bool
  /-- If a wrapper, `remove_cvref_t<decltype(From::value)>` is an arithmetic type. -/
  valueIsArithmetic : Bool
  /-- If a wrapper, `From::value` is representable by `value_type`. -/
  valueRepresentable : Bool

/-- [simd.ctor]/2: the constraints of `basic_vec(U&& value)`: either `From` is
neither arithmetic nor a wrapper, or `From` is arithmetic and the conversion is
value-preserving, or `From` is a wrapper whose `value` is arithmetic and
representable by `value_type`. -/
def FromDesc.constraintsHold (d : FromDesc α F) : Bool :=
  (!d.isArithmetic && !d.isWrapper) || (d.isArithmetic && d.valuePreserving) ||
    (d.isWrapper && d.valueIsArithmetic && d.valueRepresentable)

/-- [simd.ctor]/3, Effects: initializes each element to the value of the
argument after conversion to `value_type`. -/
def FromDesc.construct (d : FromDesc α F) (n : Nat) (u : F) : Vec α n :=
  Vec.const n (d.conv u)

theorem FromDesc.construct_get (d : FromDesc α F) (n : Nat) (u : F) (i : Fin n) :
    (d.construct n u).get i = d.conv u := rfl

/-- Example: an arithmetic `From` with non-value-preserving conversion does
not satisfy the constraints; with a value-preserving conversion it does. -/
example : ({ conv := (fun (_ : Int) => (0 : Int)), isArithmetic := true, valuePreserving := false, isWrapper := false, valueIsArithmetic := false, valueRepresentable := false} : FromDesc Int Int).constraintsHold = false := by decide

example : ({ conv := (fun (_ : Int) => (0 : Int)), isArithmetic := true, valuePreserving := true, isWrapper := false, valueIsArithmetic := false, valueRepresentable := false} : FromDesc Int Int).constraintsHold = true := by decide

example : ({ conv := (fun (_ : Int) => (0 : Int)), isArithmetic := false, valuePreserving := false, isWrapper := true, valueIsArithmetic := true, valueRepresentable := false} : FromDesc Int Int).constraintsHold = false := by decide

/-- For an arithmetic `From` (which is never a `constexpr-wrapper-like` type,
since arithmetic types have no static data members), the constraints require a
value-preserving conversion ([simd.ctor]/2, second bullet). -/
theorem FromDesc.constraintsHold_arithmetic {d : FromDesc α F} (h : d.isArithmetic = true)
    (hw : d.isWrapper = false) (hc : d.constraintsHold = true) : d.valuePreserving = true := by
  simp only [FromDesc.constraintsHold, h, hw, Bool.not_true, Bool.not_false,
    Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true, Bool.false_and] at hc
  exact hc

/-- For a wrapper `From` that is not arithmetic, the constraints require
`value` to be arithmetic and representable (third bullet). -/
theorem FromDesc.constraintsHold_wrapper {d : FromDesc α F} (ha : d.isArithmetic = false)
    (hw : d.isWrapper = true) (hc : d.constraintsHold = true) :
    d.valueIsArithmetic = true ∧ d.valueRepresentable = true := by
  simp only [FromDesc.constraintsHold, ha, hw, Bool.not_true, Bool.not_false, Bool.false_and,
    Bool.false_or, Bool.true_and, Bool.and_eq_true] at hc
  exact hc

/-! ## `basic_vec(const basic_vec<U, UAbi>& x)` ([simd.ctor]) -/

/-- Description of the element type `U` of the argument for the converting
constructor: `static_cast<T>(x[i])` and the facts that determine `explicit`. -/
structure ConvDesc (α : Type u) (β : Type v) where
  /-- `static_cast<T>(u)` ([simd.ctor]/5). -/
  cast : β → α
  /-- The conversion `U → value_type` is value-preserving. -/
  valuePreserving : Bool
  /-- `U` and `value_type` are both integral types. -/
  bothIntegral : Bool
  /-- `U` and `value_type` are both floating-point types. -/
  bothFloating : Bool
  /-- The conversion rank of `U` ([conv.rank]) is greater than that of `value_type`. -/
  rankGreater : Bool

/-- [simd.ctor]/6, Remarks: the expression inside `explicit` is `true` if the
conversion is not value-preserving, or both types are integral (floating-point)
and `U`'s rank is greater. -/
def ConvDesc.isExplicit (d : ConvDesc α β) : Bool :=
  !d.valuePreserving || (d.bothIntegral && d.rankGreater) || (d.bothFloating && d.rankGreater)

/-- [simd.ctor]/5, Effects: initializes the `i`th element with
`static_cast<T>(x[i])` for all `i` in [0, size()). The constraint
`simd-size-v<U, UAbi> == size()` ([simd.ctor]/4) is the shared width `n`. -/
def ConvDesc.construct (d : ConvDesc α β) {n : Nat} (x : Vec β n) : Vec α n := x.map d.cast

theorem ConvDesc.construct_get (d : ConvDesc α β) {n : Nat} (x : Vec β n) (i : Fin n) :
    (d.construct x).get i = d.cast (x.get i) := rfl

/-- A value-preserving conversion between types of equal rank is implicit. -/
theorem ConvDesc.not_explicit_of_preserving {d : ConvDesc α β} (hv : d.valuePreserving = true)
    (hr : d.rankGreater = false) : d.isExplicit = false := by
  simp [ConvDesc.isExplicit, hv, hr]

/-- A non-value-preserving conversion makes the constructor explicit. -/
theorem ConvDesc.explicit_of_not_preserving {d : ConvDesc α β} (hv : d.valuePreserving = false) :
    d.isExplicit = true := by simp [ConvDesc.isExplicit, hv]

/-- [conv.rank] (local minimal definition): the integer conversion rank of the
standard types with the same signedness is ordered by width. -/
def intRank : Fundamental → Nat
  | .signedChar | .unsignedChar | .char | .short | .unsignedShort => 1
  | .int | .unsignedInt => 2
  | .long | .unsignedLong => 3
  | .longLong | .unsignedLongLong => 4
  | _ => 0

/-- `long` to `int` has greater rank and both are integral: explicit. -/
example : ({ cast := (fun (x : Int) => x), valuePreserving := true, bothIntegral := true, bothFloating := false, rankGreater := intRank .long > intRank .int} : ConvDesc Int Int).isExplicit = true := by decide

/-- `int` to `long` is not explicit. -/
example : ({ cast := (fun (x : Int) => x), valuePreserving := true, bothIntegral := true, bothFloating := false, rankGreater := intRank .int > intRank .long} : ConvDesc Int Int).isExplicit = false := by decide

/-! ## `basic_vec(G&& gen)` ([simd.ctor]) -/

/-- [simd.ctor]/9, Effects and /10 Remarks: initializes the `i`th element with
`static_cast<value_type>(gen(integral_constant<simd-size-type, i>()))`; the
generator is invoked exactly once for each `i`, in increasing order. The
result pairs the vector with the log of invocations. -/
def generateLogged {α : Type u} {F : Type v} (conv : F → α) (n : Nat) (g : Fin n → F) :
    Vec α n × List (Fin n) :=
  (Vec.generate n (fun i => conv (g i)), List.finRange n)

theorem generateLogged_fst_get {α F} (conv : F → α) (n : Nat) (g : Fin n → F) (i : Fin n) :
    (generateLogged conv n g).1.get i = conv (g i) := rfl

theorem generateLogged_log {α F} (conv : F → α) (n : Nat) (g : Fin n → F) :
    (generateLogged conv n g).2 = List.finRange n := rfl

/-- [simd.ctor]/10: the generator is invoked exactly once per index. -/
theorem generateLogged_log_nodup {α F} (conv : F → α) (n : Nat) (g : Fin n → F) :
    (generateLogged conv n g).2.Nodup := by
  rw [generateLogged_log]; exact List.nodup_finRange n

/-- [simd.ctor]/10: invocations are in increasing order of `i`. -/
theorem generateLogged_log_sorted {α F} (conv : F → α) (n : Nat) (g : Fin n → F) :
    (generateLogged conv n g).2.Pairwise (fun a b => a.val < b.val) := by
  rw [generateLogged_log]; exact List.pairwise_lt_finRange n

/-! ## `basic_vec(R&& r, flags<Flags...>)` and the mask overload ([simd.ctor]) -/

/-- A contiguous sized range `r` of `size(r)` elements of a vectorizable type
`β` whose `data(r)` starts at address `addr`. -/
structure Range (β : Type v) (n : Nat) where
  /-- `ranges::data(r)` at the start address. -/
  addr : Nat
  /-- `ranges::data(r)[i]`. -/
  values : Vec β n

/-- Description of `R`'s value type for the range constructors. -/
structure RangeDesc (α : Type u) (β : Type v) (n : Nat) where
  /-- `static_cast<T>(data(r)[i])`: `range_value_t<R>` is `explicitly-convertible-to<T>`. -/
  cast : β → α
  /-- The conversion `range_value_t<R> → value_type` is value-preserving. -/
  valuePreserving : Bool
  /-- `alignment_v<basic_vec<T, Abi>, range_value_t<R>>`. -/
  alignment : Nat
  /-- The value of a default-initialized `T()` for masked-out elements. -/
  default : α
  /-- The mask argument (`mask_type(true)` for the overload without one). -/
  mask : Mask n

/-- [simd.ctor]/13, Mandates: if `Flags` does not contain `convert-flag`, the
conversion from `range_value_t<R>` to `value_type` is value-preserving. -/
def RangeDesc.mandateHolds (d : RangeDesc α β n) (f : Flags) : Bool :=
  f.types .convert || d.valuePreserving

/-- [simd.ctor]/14, Preconditions: with `aligned-flag`, `ranges::data(r)` is
aligned by `alignment_v<basic_vec, range_value_t<R>>`; with
`overaligned-flag<N>`, by `N`. -/
def RangeDesc.preconditionsHold (d : RangeDesc α β n) (f : Flags) (r : Range β n) : Prop :=
  (f.types .aligned = true → r.addr % d.alignment = 0) ∧
    ∀ N, f.types (.overaligned N) = true → r.addr % N = 0

/-- [simd.ctor]/15, Effects: initializes the `i`th element with
`mask[i] ? static_cast<T>(ranges::data(r)[i]) : T()`. -/
def RangeDesc.load (d : RangeDesc α β n) (r : Range β n) : Vec α n :=
  Vec.generate n (fun i => if d.mask.get i then d.cast (r.values.get i) else d.default)

theorem RangeDesc.load_get (d : RangeDesc α β n) (r : Range β n) (i : Fin n) :
    (d.load r).get i = if d.mask.get i then d.cast (r.values.get i) else d.default := rfl

/-- [simd.ctor]/11: for the overload with no mask argument, `mask` is
`mask_type(true)`: every element is loaded. -/
def RangeDesc.allTrue (d : RangeDesc α β n) : RangeDesc α β n := { d with mask := Vec.const n true }

theorem RangeDesc.load_allTrue (d : RangeDesc α β n) (r : Range β n) :
    (d.allTrue).load r = r.values.map d.cast := Vec.ext fun i => by simp [RangeDesc.load, RangeDesc.allTrue]

/-- With an all-false mask every element is `T()`. -/
theorem RangeDesc.load_allFalse (d : RangeDesc α β n) (r : Range β n) :
    ({ d with mask := Vec.const n false }).load r = Vec.const n d.default :=
  Vec.ext fun i => by simp [RangeDesc.load]

/-- An empty pack of flags satisfies the mandate only if the conversion is
value-preserving. -/
theorem RangeDesc.mandateHolds_default (d : RangeDesc α β n) :
    d.mandateHolds flagDefault = d.valuePreserving := by
  simp [RangeDesc.mandateHolds, flagDefault]

/-- `flag_convert` satisfies the mandate. -/
theorem RangeDesc.mandateHolds_convert (d : RangeDesc α β n) :
    d.mandateHolds (flagDefault.or flagConvert) = true := by
  simp [RangeDesc.mandateHolds, Flags.or, flagConvert]

/-- [simd.ctor]/14: an aligned range satisfies the preconditions of any pack
that contains only `aligned-flag` and `convert-flag`. -/
theorem RangeDesc.preconditions_aligned (d : RangeDesc α β n) (r : Range β n)
    (h : r.addr % d.alignment = 0) :
    d.preconditionsHold (flagDefault.or flagAligned |>.or flagConvert) r := by
  refine ⟨fun _ => h, ?_⟩
  intro N hN
  simp [Flags.or, flagDefault, flagAligned, flagConvert] at hN

#guard (Vec.toList (({ cast := (fun (x : Int) => x + 1), valuePreserving := true, alignment := 8, default := 0, mask := Vec.generate 4 (fun i => i.val % 2 == 0) } : RangeDesc Int Int 4).load { addr := 0, values := Vec.generate 4 (fun i => (i.val : Int)) })) == [1, 0, 3, 0]
#guard (Vec.toList (({ cast := (fun (x : Int) => x + 1), valuePreserving := true, alignment := 8, default := 0, mask := Vec.const 4 true } : RangeDesc Int Int 4).load { addr := 0, values := Vec.generate 4 (fun i => (i.val : Int)) })) == [1, 2, 3, 4]

/-! ## Deduction guides ([simd.ctor]) -/

/-- [simd.ctor]/16, /17: `basic_vec(R&& r, Ts...)` deduces
`vec<ranges::range_value_t<R>, static_cast<simd-size-type>(ranges::size(r))>`:
the tag `deduce-abi-t<T, size(r)>`, present when `T` is vectorizable and
`size(r)` is a positive width not above the maximum. -/
def rangeDeduction (I : SimdImpl) (T : VecElem) (len : Nat) : Option AbiTag := I.deduce T len

theorem rangeDeduction_isSome {I : SimdImpl} {T : VecElem} {len : Nat}
    (hv : I.isVectorizable T = true) (h0 : 0 < len) (hm : len ≤ I.maxWidth T) :
    ∃ A, rangeDeduction I T len = some A := I.deduce_complete T len hv h0 hm

/-- The deduced type has width `size(r)`. -/
theorem rangeDeduction_width {I : SimdImpl} {T : VecElem} {len : Nat} {A : AbiTag}
    (h : rangeDeduction I T len = some A) : I.vecWidth T A = len := I.deduce_width T len A h

/-- [simd.ctor]/18, /19: `basic_vec(basic_mask<Bytes, Abi> k)` deduces
`decltype(+k)`, the vector type produced by unary `+` on a mask
([simd.mask.class]); the constraint is that the mask specialization is
enabled and that type is valid. -/
def maskDeduction (plus : DataType → Option DataType) (I : SimdImpl) (bytes : Nat) (A : AbiTag) :
    Option DataType :=
  if 0 < I.maskWidth bytes A then plus (.mask bytes A) else none

/-- A deduction succeeds exactly when the mask is enabled and `+k` is valid. -/
theorem maskDeduction_eq_some {plus : DataType → Option DataType} {I : SimdImpl} {bytes : Nat}
    {A : AbiTag} {D : DataType} :
    maskDeduction plus I bytes A = some D ↔ 0 < I.maskWidth bytes A ∧ plus (.mask bytes A) = some D := by
  unfold maskDeduction
  split
  · rename_i h
    exact ⟨fun h' => ⟨h, h'⟩, fun ⟨_, h'⟩ => h'⟩
  · rename_i h
    constructor
    · intro h'; simp at h'
    · intro h'; exact absurd h'.1 h


/-! ## `basic_vec(const real-type& reals, const real-type& imags = {})` ([simd.ctor]) -/

/-- The structure that makes an element type `α` a `complex<β>`-like type: the
`value_type` is `complex<β>` ([simd.expos] `simd-complex`). -/
structure ComplexElem (α β : Type u) where
  /-- `value_type(re, im)` ([simd.ctor]/21). -/
  make : β → β → α
  /-- `x.real()`. -/
  re : α → β
  /-- `x.imag()`. -/
  im : α → β
  /-- `value_type(re, im)` has the given real and imaginary parts. -/
  re_mk : ∀ a b, re (make a b) = a
  /-- See `re_mk`. -/
  im_mk : ∀ a b, im (make a b) = b
  /-- Every value of the element type is `value_type(re, im)` of its parts. -/
  mk_surj : ∀ x, ∃ a b, make a b = x

/-- [simd.ctor]/20, Constraints: `simd-complex<basic_vec>` is modeled: the
element type is `complex<real-type>`; here `α` with the `ComplexElem`
structure. Effects ([simd.ctor]/21): the `i`th element is
`value_type(reals[i], imags[i])`. -/
def ComplexElem.construct (c : ComplexElem α β) {n : Nat} (reals : Vec β n) (imags : Vec β n) :
    Vec α n :=
  Vec.generate n (fun i => c.make (reals.get i) (imags.get i))

/-- The default argument `imags = {}`: a value-initialized `real-type` vector,
all of whose elements are `T()` (here `default`). -/
def ComplexElem.constructDefault (c : ComplexElem α β) [Inhabited β] {n : Nat} (reals : Vec β n) :
    Vec α n :=
  c.construct reals (BasicVec.valueInit (α := β) n)

theorem ComplexElem.construct_get (c : ComplexElem α β) {n : Nat} (reals : Vec β n) (imags : Vec β n)
    (i : Fin n) : (c.construct reals imags).get i = c.make (reals.get i) (imags.get i) := rfl

/-- Round trip: constructing from the real and imaginary parts of a vector of
complex values gives back the vector. -/
theorem ComplexElem.construct_re_im (c : ComplexElem α β) {n : Nat} (v : Vec α n) :
    c.construct (v.map c.re) (v.map c.im) = v := by
  refine Vec.ext fun i => ?_
  show c.make (c.re (v.get i)) (c.im (v.get i)) = v.get i
  obtain ⟨a, b, hab⟩ := c.mk_surj (v.get i)
  rw [← hab, c.re_mk, c.im_mk]

end CppStd.Numerics.Part08
