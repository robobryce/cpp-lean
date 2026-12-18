import CppStd.Core
import CppStd.Memory.Part01.Basic
import CppStd.Memory.Part01.Align

/-!
# [ptrtag] Pointer tagging

In this file pointer values are natural numbers (addresses) with `0` the
null pointer value, and tag values are natural numbers (the value of an
unsigned tag, or `to_underlying` of an enumeration tag).
-/

namespace CppStd.Memory.Part01

/-! ## Bit utilities ([bit.pow.two], [bit.count]) -/

/-- [ptrtag.pair.general]/5 (supporting definition): `std::bit_width(x)` ([bit.pow.two]): `0` if `x == 0`, otherwise one plus
the base-2 logarithm of `x`. -/
def bitWidth (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- [ptrtag.pair.general]/5 (supporting definition): A value fits in `k` bits iff its bit width is at most `k`. -/
theorem bitWidth_le_iff (n k : Nat) : bitWidth n ≤ k ↔ n < 2 ^ k := by
  unfold bitWidth
  split
  · rename_i h; subst h; simp [Nat.two_pow_pos]
  · rename_i h
    rw [Nat.succ_le_iff]
    exact Nat.log2_lt h

#guard [0, 1, 2, 3, 4, 7, 8, 255, 256].map bitWidth == [0, 1, 2, 2, 3, 3, 4, 8, 9]

/-- [ptrtag.bits]/7 (supporting definition): Helper for `countrZero`, with fuel. -/
def countrZeroAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 1 then 0 else 1 + countrZeroAux fuel (n / 2)

/-- [ptrtag.bits]/7 (supporting definition): `std::countr_zero(x)` ([bit.count]) for non-zero `x`: the number of
consecutive `0` bits starting from the least significant bit. -/
def countrZero (n : Nat) : Nat := countrZeroAux n n

/-- [ptrtag.bits]/7: `countrZeroAux` on a power of two, given enough fuel. -/
theorem countrZeroAux_two_pow : ∀ (a fuel : Nat), a < fuel → countrZeroAux fuel (2 ^ a) = a
  | 0, fuel + 1, _ => by simp [countrZeroAux]
  | a + 1, fuel + 1, h => by
    have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
    have ih := countrZeroAux_two_pow a fuel (by omega)
    simp only [countrZeroAux, h2]
    have : 2 * 2 ^ a % 2 = 0 := Nat.mul_mod_right 2 _
    have hd : 2 * 2 ^ a / 2 = 2 ^ a := Nat.mul_div_cancel_left _ (by decide)
    rw [hd, ih]
    simp only [show ¬ (2 * 2 ^ a % 2 = 1) by omega, ↓reduceIte]; omega

/-- [ptrtag.bits]/7 (supporting definition): `countr_zero(2^a) = a`. -/
theorem countrZero_two_pow (a : Nat) : countrZero (2 ^ a) = a :=
  countrZeroAux_two_pow a _ Nat.lt_two_pow_self

#guard [1, 2, 4, 8, 12, 4096].map countrZero == [0, 1, 2, 3, 2, 12]

/-! ## [ptrtag.bits] -/

/-- [ptrtag.bits], [ptrtag.pair.tagops]: the implementation-defined and
unspecified choices of the pointer-tagging facility.

* `maxPointerBitsAvailable`: [ptrtag.bits]/1, the implementation-defined
  limit of usable bits for pointer tagging.
* `pointerBitsAvailable`: [ptrtag.bits]/5, the implementation-defined number
  of unused bits in a pointer pointing to a hypothetical object with the
  given alignment.
* `encode bits ptr tag`: [ptrtag.pair.tagops]/2, the unspecified value
  `tagged_pointer()` returns for an object of a specialization with
  `bits_requested == bits` representing `(ptr, tag)` (an invalid pointer
  value, as an address-sized number).
* `decode bits p`: [ptrtag.pair.tagops]/3, the pair `from_tagged(p)` of a
  specialization with `bits_requested == bits` produces.
* `InvalidPtrOp`, `applyOp`: the "non-arithmetic operations on invalid
  pointers with implementation-defined behavior" ([basic.compound]) of
  [ptrtag.bits]/2. -/
structure PtrTagImpl where
  maxPointerBitsAvailable : Nat
  pointerBitsAvailable : Nat → Nat
  encode : Nat → Nat → Nat → Nat
  decode : Nat → Nat → Nat × Nat
  InvalidPtrOp : Type
  applyOp : InvalidPtrOp → Nat → Nat

/-- [ptrtag.bits]/3, [ptrtag.pair.cons]/2, [ptrtag.pair.overalign]/1
*Constant When*: a call is a constant subexpression exactly when the
preconditions are met. -/
def constantWhen (pre : Prop) [Decidable pre] : Bool := decide pre

/-- [ptrtag.bits]/4 *Preconditions* of `pointer_bits_available(alignment)`:
`alignment` is a power of two. The behavior is undefined otherwise. -/
def pointerBitsAvailableBehavior (alignment : Nat) : BehaviorClass :=
  if isPowerOfTwo alignment then .defined else .undefined

/-- [ptrtag.bits]/3: `pointer_bits_available(alignment)` is a constant
subexpression when its precondition is met. -/
def pointerBitsAvailableIsConstant (alignment : Nat) : Bool :=
  constantWhen (isPowerOfTwo alignment = true)

/-- [ptrtag.bits]/6 *Recommended practice*: the result is non-zero for
`alignment` values larger than `1`. -/
def PtrTagImpl.FollowsRecommendedPractice (impl : PtrTagImpl) : Prop :=
  ∀ a, IsPowerOfTwo a → 1 < a → impl.pointerBitsAvailable a ≠ 0

/-- [ptrtag.pair.tagops]/2: the conditions under which a specialization
with `bits_requested == bits` must be able to recover `(ptr, tag)`: for
some alignment value `A`, `pointer_bits_available(A) >= bits`, `ptr` is
sufficiently aligned for `A` (a null `ptr` counts as aligned, cf.
[ptrtag.pair.overalign]/2), and `tag-bit-width(tag) <= bits`. -/
def Recoverable (impl : PtrTagImpl) (bits ptr tag : Nat) : Prop :=
  (∃ a, IsPowerOfTwo a ∧ bits ≤ impl.pointerBitsAvailable a ∧ ptr % a = 0) ∧
    bitWidth tag ≤ bits

/-- [ptrtag.pair.tagops]/2–3: the guarantee linking `tagged_pointer()` and
`from_tagged`: if `tp` is the tagged pointer of an object (of a
specialization with `srcBits`) representing `(ptr, tag)`, then for any
specialization `DP` (with `bits`) for which `(ptr, tag)` is recoverable,
`DP::from_tagged(tp)` represents `(ptr, tag)`. -/
def PtrTagImpl.RoundTrips (impl : PtrTagImpl) : Prop :=
  ∀ srcBits bits ptr tag, Recoverable impl bits ptr tag →
    impl.decode bits (impl.encode srcBits ptr tag) = (ptr, tag)

/-- [ptrtag.bits]/2 *Remarks*: a non-zero `max_pointer_bits_available`
indicates that non-arithmetic operations on invalid pointers preserve
sufficient information: for an object `tp` of a specialization `TP` and a
pointer value `q` that results from applying a sequence of such operations
to `tp.tagged_pointer()`, `tp` is equal to `TP::from_tagged(q)`. -/
def PtrTagImpl.PreservesTags (impl : PtrTagImpl) : Prop :=
  impl.maxPointerBitsAvailable ≠ 0 →
    ∀ (ops : List impl.InvalidPtrOp) bits ptr tag,
      impl.decode bits (ops.foldl (fun q op => impl.applyOp op q) (impl.encode bits ptr tag)) =
        impl.decode bits (impl.encode bits ptr tag)

/-- [ptrtag.bits]/7 (note): the implementation found "on most platforms":
`pointer_bits_available(a) = min(countr_zero(a), max_pointer_bits_available)`,
the tag stored in the low bits of the address, and invalid-pointer
operations (copies) that preserve the value. -/
def typicalImpl (maxBits : Nat) : PtrTagImpl where
  maxPointerBitsAvailable := maxBits
  pointerBitsAvailable a := min (countrZero a) maxBits
  encode _ ptr tag := ptr + tag
  decode bits p := (p / 2 ^ bits * 2 ^ bits, p % 2 ^ bits)
  InvalidPtrOp := Unit
  applyOp _ q := q

/-- [ptrtag.bits]/6–7: the typical implementation follows the recommended
practice whenever any bits are available at all. -/
theorem typicalImpl_recommended (maxBits : Nat) (h : 0 < maxBits) :
    (typicalImpl maxBits).FollowsRecommendedPractice := by
  rintro a ⟨k, rfl⟩ h1
  show min (countrZero (2 ^ k)) maxBits ≠ 0
  rw [countrZero_two_pow]
  have : k ≠ 0 := by rintro rfl; simp at h1
  omega

/-- [ptrtag.pair.tagops]/2–3: the typical implementation satisfies the
round-trip guarantee. -/
theorem typicalImpl_roundTrips (maxBits : Nat) : (typicalImpl maxBits).RoundTrips := by
  rintro _ bits ptr tag ⟨⟨a, ⟨k, rfl⟩, hb, hal⟩, htag⟩
  have hb' : bits ≤ min (countrZero (2 ^ k)) maxBits := hb
  rw [countrZero_two_pow] at hb'
  have hk : bits ≤ k := by omega
  have hdiv : 2 ^ bits ∣ ptr :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_of_mod_eq_zero hal)
  obtain ⟨c, rfl⟩ := hdiv
  have ht : tag < 2 ^ bits := (bitWidth_le_iff _ _).mp htag
  have hpos : 0 < 2 ^ bits := Nat.two_pow_pos bits
  show ((2 ^ bits * c + tag) / 2 ^ bits * 2 ^ bits, (2 ^ bits * c + tag) % 2 ^ bits) = _
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mul_add_div hpos, Nat.div_eq_of_lt ht,
    Nat.add_zero, Nat.mul_comm]

/-- [ptrtag.bits]/2: the typical implementation preserves tags. -/
theorem typicalImpl_preservesTags (maxBits : Nat) : (typicalImpl maxBits).PreservesTags := by
  intro _ ops bits ptr tag
  have : ∀ q, ops.foldl (fun q op => (typicalImpl maxBits).applyOp op q) q = q := by
    induction ops with
    | nil => intro q; rfl
    | cons _ _ ih => intro q; exact ih q
  rw [this]

-- [ptrtag.bits]/7 on a platform with 3 usable bits:
#guard [1, 2, 4, 8, 16, 64].map (typicalImpl 3).pointerBitsAvailable == [0, 1, 2, 3, 3, 3]
-- tag 5 stored in a pointer to an 8-aligned object and recovered
#guard (typicalImpl 3).decode 3 ((typicalImpl 3).encode 3 0x1000 5) == (0x1000, 5)

/-! ## [ptrtag.pair.general] -/

/-- [memory.syn]: exposition-only `bits-available<T>` =
`pointer_bits_available(alignof(T))`. -/
def bitsAvailable (impl : PtrTagImpl) (alignofT : Nat) : Nat :=
  impl.pointerBitsAvailable alignofT

/-- [memory.syn]: exposition-only `element-of<U>` =
`pointer_traits<U>::element_type`. -/
def elementOf (env : TypeEnv) (u : QualType) : Option QualType :=
  (pointerTraits env u).map (·.elementType)

/-- [ptrtag.pair.general]/1 (supporting definition): The type-trait facts the concept *tagging-compatible-pointee* uses
([concept.convertible], [meta.unary.cat], [meta.unary.comp], [meta.rel]). -/
structure PointeeTraits where
  /-- `convertible_to<From, To>` -/
  convertibleTo : QualType → QualType → Bool
  isScalar : QualType → Bool
  isUnion : QualType → Bool
  /-- `is_pointer_interconvertible_base_of_v<Base, Derived>` -/
  pointerInterconvertibleBaseOf : QualType → QualType → Bool

/-- [ptrtag.pair.general] synopsis: the exposition-only concept
`tagging-compatible-pointee<U, PtrT, BitsRequested, Alignment>`:
`convertible_to<U*, PtrT> && pointer_bits_available(Alignment) >= BitsRequested &&
(is_void_v<E> || is_scalar_v<E> || is_union_v<E> ||
is_pointer_interconvertible_base_of_v<E, U>)` with `E = element-of<PtrT>`.
`alignment` defaults to `alignof(U)` at the use sites. -/
def taggingCompatiblePointee (env : TypeEnv) (tr : PointeeTraits) (impl : PtrTagImpl)
    (u ptrT : QualType) (bitsRequested alignment : Nat) : Bool :=
  match elementOf env ptrT with
  | none => false
  | some e =>
    tr.convertibleTo (ptrTo u) ptrT &&
    decide (bitsRequested ≤ impl.pointerBitsAvailable alignment) &&
    (e.ty.isVoid || tr.isScalar e || tr.isUnion e || tr.pointerInterconvertibleBaseOf e u)

/-- [ptrtag.pair.general]/5: exposition-only `tag-bit-width(v)`:
`bit_width(to_underlying(v))` if `T` is an enumeration, otherwise
`bit_width(v)`. Tag values are represented by that (underlying) value, so
both cases are `bitWidth`. -/
def tagBitWidth (v : Nat) : Nat := bitWidth v

/-- [ptrtag.pair.general]/2: an object of class
`pointer_tag_pair<Ptr, BitsRequested, TagT>` "represents a pair of pointer
value of type `Ptr` and tag value of type `TagT`". The `bits` index is the
static member `bits_requested`. -/
structure PointerTagPair (bits : Nat) where
  ptr : Nat
  tagValue : Nat
  deriving Repr, DecidableEq

/-- [ptrtag.pair.general] synopsis: `static constexpr unsigned
bits_requested = BitsRequested`. -/
def PointerTagPair.bitsRequested {bits : Nat} (_ : PointerTagPair bits) : Nat := bits

/-- [ptrtag.pair.general] synopsis: the member types of
`pointer_tag_pair<Ptr, BitsRequested, TagT>`. -/
structure PointerTagPairTypes where
  /-- `pointer_type = Ptr` -/
  pointerType : QualType
  /-- `element_type = pointer_traits<Ptr>::element_type` -/
  elementType : QualType
  /-- `tagged_pointer_type` ([ptrtag.pair.tagops]/1) -/
  taggedPointerType : QualType
  /-- `tag_type = TagT` -/
  tagType : QualType

/-- [ptrtag.pair.tagops]/1: `tagged_pointer_type` denotes *cv* `void*` for
*cv* such that `pointer_type` denotes *cv* `U*` for some type `U`. -/
def taggedPointerType (ptr : QualType) : Option QualType :=
  (pointee? ptr).map fun p => ptrTo (.mk p.cv (.fundamental .void))

/-- [ptrtag.pair.general] synopsis: the member types. -/
def pointerTagPairTypes (env : TypeEnv) (ptr tagT : QualType) : Option PointerTagPairTypes :=
  match elementOf env ptr, taggedPointerType ptr with
  | some e, some tp => some ⟨ptr, e, tp, tagT⟩
  | _, _ => none

-- `pointer_tag_pair<const int*>`: `tagged_pointer_type` is `const void*`.
example : taggedPointerType (ptrTo Example.constInt) =
    some (ptrTo (.mk CV.c (.fundamental .void))) := rfl
example : (pointerTagPairTypes Example.env (ptrTo Example.constInt) Example.int).map
    (·.elementType) = some Example.constInt := rfl

/-- [ptrtag.pair.general]/3: "each specialization `PT` of
`pointer_tag_pair` is a trivially copyable type that models `copyable`
such that `sizeof(PT)` is equal to `sizeof(Ptr)` and `alignof(PT)` is equal
to `alignof(Ptr)`" — a requirement on the implementation's layout of the
specialization `pt` with pointer type `ptr`. (`copyable` is given as a
parameter, [concepts.object].) -/
structure LayoutRequirement (tp : TypeProps) (copyable : QualType → Bool)
    (ptr pt : QualType) : Prop where
  triviallyCopyable : tp.triviallyCopyable pt = true
  copyable : copyable pt = true
  sizeof_eq : tp.sizeof pt = tp.sizeof ptr
  alignof_eq : tp.alignof pt = tp.alignof ptr

/-- [ptrtag.pair.general]/4 (supporting definition): `is_unsigned_v` ([meta.unary.comp]) on fundamental types: `bool`, the
unsigned integer types, `char8_t`, `char16_t`, `char32_t`, and `char` /
`wchar_t` when the implementation makes them unsigned. -/
def isUnsignedV (impl : Implementation) (f : Fundamental) : Bool :=
  f.isUnsignedInteger || f == .bool || f == .char8T || f == .char16T || f == .char32T ||
    (f == .char && !impl.charIsSigned) || (f == .wcharT && !impl.wcharIsSigned)

/-- [ptrtag.pair.general]/4 *Mandates* for `pointer_tag_pair<Ptr,
BitsRequested, TagT>`, as the list of the six conditions:
1. `is_same_v<remove_cvref_t<Ptr>, Ptr>`;
2. `is_same_v<remove_cvref_t<TagT>, TagT>`;
3. `is_pointer_v<Ptr> && !is_function_v<remove_pointer_t<Ptr>>`;
4. `is_unsigned_v<UT>`, `UT` being `underlying_type_t<TagT>` if `TagT` is an
   enumeration type (`underlying`), and `TagT` otherwise;
5. `sizeof(TagT) <= sizeof(void*)`;
6. `BitsRequested <= max_pointer_bits_available`. -/
def pointerTagPairMandateList (impl : Implementation) (pt : PtrTagImpl)
    (underlying : EntityId → Option Fundamental) (sizeofTag sizeofVoidPtr : Nat)
    (ptr tagT : QualType) (bitsRequested : Nat) : List Bool :=
  let noCvRef (t : QualType) : Bool :=
    !t.cv.const && !t.cv.volatile && !(t.ty matches .reference ..)
  [ noCvRef ptr,
    noCvRef tagT,
    (match ptr.ty with
     | .pointer p => !p.ty.isFunction
     | _ => false),
    (match tagT.ty with
     | .fundamental f => isUnsignedV impl f
     | .enum e => (underlying e).any (isUnsignedV impl)
     | _ => false),
    decide (sizeofTag ≤ sizeofVoidPtr),
    decide (bitsRequested ≤ pt.maxPointerBitsAvailable) ]

/-- [ptrtag.pair.general]/4: the program is ill-formed unless all the
*Mandates* hold. -/
def pointerTagPairMandates (impl : Implementation) (pt : PtrTagImpl)
    (underlying : EntityId → Option Fundamental) (sizeofTag sizeofVoidPtr : Nat)
    (ptr tagT : QualType) (bitsRequested : Nat) : Conformance :=
  if (pointerTagPairMandateList impl pt underlying sizeofTag sizeofVoidPtr ptr tagT
      bitsRequested).all id then .wellFormed else .illFormed

-- `pointer_tag_pair<int*, 2, unsigned>` on a 64-bit platform with 3 available bits:
example (impl : Implementation) :
    pointerTagPairMandates impl (typicalImpl 3) (fun _ => none) 4 8
      (ptrTo Example.int) (.mk {} (.fundamental .unsignedInt)) 2 = .wellFormed := rfl
-- a signed tag type violates the fourth bullet:
example (impl : Implementation) :
    pointerTagPairMandates impl (typicalImpl 3) (fun _ => none) 4 8
      (ptrTo Example.int) Example.int 2 = .illFormed := rfl
-- requesting more bits than `max_pointer_bits_available` violates the sixth:
example (impl : Implementation) :
    pointerTagPairMandates impl (typicalImpl 3) (fun _ => none) 4 8
      (ptrTo Example.int) (.mk {} (.fundamental .unsignedInt)) 4 = .illFormed := rfl
-- a pointer to function violates the third:
example (impl : Implementation) :
    pointerTagPairMandates impl (typicalImpl 3) (fun _ => none) 4 8
      (ptrTo (.mk {} (.function Example.int [] false {} none false)))
      (.mk {} (.fundamental .unsignedInt)) 0 = .illFormed := rfl

/-- [ptrtag.pair.general] synopsis, deduction guides and default template
arguments: `pointer_tag_pair(Ptr*)` and `pointer_tag_pair(Ptr*, TagT)`
deduce `BitsRequested = bits-available<element-of<Ptr*>>`, i.e.
`pointer_bits_available(alignof(Ptr))`, and the former deduces
`TagT = unsigned`. Returns `(BitsRequested, TagT)`. -/
def deducedArguments (impl : PtrTagImpl) (alignofPointee : Nat) (tagT : Option QualType) :
    Nat × QualType :=
  (bitsAvailable impl alignofPointee, tagT.getD (.mk {} (.fundamental .unsignedInt)))

namespace PointerTagPair
variable {bits : Nat}

/-! ## [ptrtag.pair.accessors] -/

/-- [ptrtag.pair.accessors]/1: `pointer()` returns the pointer value
represented by `*this`. -/
def pointer (p : PointerTagPair bits) : Nat := p.ptr

/-- [ptrtag.pair.accessors]/2: `tag()` returns the tag value represented by
`*this`. -/
def tag (p : PointerTagPair bits) : Nat := p.tagValue

/-- [ptrtag.pair.general]/2: a `pointer_tag_pair` is determined by its
pointer value and its tag value. -/
theorem ext_accessors (p q : PointerTagPair bits) (hp : p.pointer = q.pointer)
    (ht : p.tag = q.tag) : p = q := by
  cases p; cases q; simp_all [pointer, tag]

/-! ## [ptrtag.pair.cons] -/

/-- [ptrtag.pair.cons]/1: the default constructor. *Postconditions*:
`pointer()` is equal to `nullptr` and `tag()` is equal to `TagT()`. -/
def default : PointerTagPair bits := ⟨0, 0⟩

/-- [ptrtag.pair.cons]/1. -/
theorem default_post : (default : PointerTagPair bits).pointer = 0 ∧
    (default : PointerTagPair bits).tag = 0 := ⟨rfl, rfl⟩

/-- [ptrtag.pair.cons]/3 *Preconditions* of `pointer_tag_pair(U* p,
tag_type t)` and `pointer_tag_pair(nullptr_t p, tag_type t)`: `p` is not a
pointer past the end of an object ([basic.compound]), and
`tag-bit-width(t) <= bits_requested`. -/
def MkPre (pastTheEnd : Nat → Prop) (bits p t : Nat) : Prop :=
  ¬ pastTheEnd p ∧ tagBitWidth t ≤ bits

/-- [ptrtag.pair.cons]/2–5: `pointer_tag_pair(p, t)`. *Postconditions*:
`pointer()` is equal to `p` and `tag()` is equal to `t`. *Throws*: nothing
(the function is total). The template constructor is constrained by
`taggingCompatiblePointee … alignof(U)`. -/
def mk' (p t : Nat) : PointerTagPair bits := ⟨p, t⟩

/-- [ptrtag.pair.cons]/4. -/
theorem mk'_post (p t : Nat) :
    (mk' p t : PointerTagPair bits).pointer = p ∧ (mk' p t : PointerTagPair bits).tag = t :=
  ⟨rfl, rfl⟩

/-- [ptrtag.pair.cons]/2–3: the behavior of the constructor call:
undefined when the preconditions are not met; and the call is a constant
subexpression exactly when they are (`constantWhen`). -/
def mkBehavior (pastTheEnd : Nat → Prop) (bits p t : Nat)
    [Decidable (MkPre pastTheEnd bits p t)] : BehaviorClass × Bool :=
  (if MkPre pastTheEnd bits p t then .defined else .undefined,
    constantWhen (MkPre pastTheEnd bits p t))

/-- [ptrtag.pair.cons]/1: the default-constructed value satisfies the
tag-width precondition for every `bits_requested`. -/
theorem default_tag_fits : tagBitWidth (default : PointerTagPair bits).tag ≤ bits := by
  simp [default, tag, tagBitWidth, bitWidth]

/-! ## [ptrtag.pair.overalign] -/

/-- [ptrtag.pair.overalign]/2 *Preconditions* of
`from_overaligned<PromisedAlignment>(p, t)`: `p` is not a pointer past the
end of an object; `p == nullptr || is_sufficiently_aligned<PromisedAlignment>(p)`;
`tag-bit-width(t) <= bits_requested`. -/
def FromOveralignedPre (pastTheEnd : Nat → Prop) (bits promisedAlignment p t : Nat) : Prop :=
  ¬ pastTheEnd p ∧ (p = 0 ∨ p % promisedAlignment = 0) ∧ tagBitWidth t ≤ bits

/-- [ptrtag.pair.overalign]/3–4: `from_overaligned` returns an object `ptp`
such that `ptp.pointer()` is equal to `p` and `ptp.tag()` is equal to `t`;
throws nothing. It is constrained by
`taggingCompatiblePointee … PromisedAlignment`. -/
def fromOveraligned (_promisedAlignment : Nat) (p t : Nat) : PointerTagPair bits := ⟨p, t⟩

/-- [ptrtag.pair.overalign]/3. -/
theorem fromOveraligned_post (a p t : Nat) :
    (fromOveraligned a p t : PointerTagPair bits).pointer = p ∧
    (fromOveraligned a p t : PointerTagPair bits).tag = t := ⟨rfl, rfl⟩

/-- [ptrtag.pair.overalign]/1–2: behavior and constant-ness of the call. -/
def fromOveralignedBehavior (pastTheEnd : Nat → Prop) (bits a p t : Nat)
    [Decidable (FromOveralignedPre pastTheEnd bits a p t)] : BehaviorClass × Bool :=
  (if FromOveralignedPre pastTheEnd bits a p t then .defined else .undefined,
    constantWhen (FromOveralignedPre pastTheEnd bits a p t))

/-- [ptrtag.pair.overalign]: when the constraint
(`pointer_bits_available(PromisedAlignment) >= bits_requested`) and the
preconditions hold, the resulting pair is recoverable from its tagged
pointer by the same specialization. -/
theorem fromOveraligned_recoverable (impl : PtrTagImpl) (pastTheEnd : Nat → Prop)
    (a p t : Nat) (ha : IsPowerOfTwo a) (hc : bits ≤ impl.pointerBitsAvailable a)
    (hpre : FromOveralignedPre pastTheEnd bits a p t) :
    Recoverable impl bits (fromOveraligned a p t : PointerTagPair bits).pointer
      (fromOveraligned a p t : PointerTagPair bits).tag := by
  obtain ⟨_, hal, ht⟩ := hpre
  refine ⟨⟨a, ha, hc, ?_⟩, ht⟩
  rcases hal with h | h
  · show p % a = 0
    rw [h]; exact Nat.zero_mod a
  · exact h

/-! ## [ptrtag.pair.tagops] -/

/-- [ptrtag.pair.tagops]/2: `tagged_pointer()` returns the (unspecified)
encoded value chosen by the implementation. -/
def taggedPointer (impl : PtrTagImpl) (p : PointerTagPair bits) : Nat :=
  impl.encode bits p.pointer p.tag

/-- [ptrtag.pair.tagops]/3: `from_tagged(p)`. If `p` is not the tagged
pointer of a suitable object the represented values are unspecified
(whatever `decode` yields). -/
def fromTagged (impl : PtrTagImpl) (p : Nat) : PointerTagPair bits :=
  ⟨(impl.decode bits p).1, (impl.decode bits p).2⟩

/-- [ptrtag.pair.tagops]/2–3: for an implementation meeting the round-trip
guarantee, if `sp` (of any specialization) represents a recoverable pair
for the destination specialization, `DP::from_tagged(sp.tagged_pointer())`
has `sp`'s pointer and tag. -/
theorem fromTagged_taggedPointer (impl : PtrTagImpl) (h : impl.RoundTrips) {srcBits : Nat}
    (sp : PointerTagPair srcBits) (hr : Recoverable impl bits sp.pointer sp.tag) :
    (fromTagged impl (sp.taggedPointer impl) : PointerTagPair bits).pointer = sp.pointer ∧
    (fromTagged impl (sp.taggedPointer impl) : PointerTagPair bits).tag = sp.tag := by
  have := h srcBits bits sp.pointer sp.tag hr
  simp [fromTagged, taggedPointer, pointer, tag, this] at *

/-- [ptrtag.pair.tagops]/2–3 within one specialization: `from_tagged` is a
left inverse of `tagged_pointer` on recoverable pairs. -/
theorem fromTagged_taggedPointer_self (impl : PtrTagImpl) (h : impl.RoundTrips)
    (sp : PointerTagPair bits) (hr : Recoverable impl bits sp.pointer sp.tag) :
    fromTagged impl (sp.taggedPointer impl) = sp :=
  ext_accessors _ _ (fromTagged_taggedPointer impl h sp hr).1
    (fromTagged_taggedPointer impl h sp hr).2

/-- [ptrtag.bits]/2: with a non-zero `max_pointer_bits_available`, a
tagged pointer that went through any sequence of the implementation's
non-arithmetic invalid-pointer operations still yields `tp`. -/
theorem fromTagged_after_ops (impl : PtrTagImpl) (h : impl.RoundTrips)
    (hp : impl.PreservesTags) (hmax : impl.maxPointerBitsAvailable ≠ 0)
    (tp : PointerTagPair bits) (hr : Recoverable impl bits tp.pointer tp.tag)
    (ops : List impl.InvalidPtrOp) :
    fromTagged impl (ops.foldl (fun q op => impl.applyOp op q) (tp.taggedPointer impl)) = tp := by
  have h1 := hp hmax ops bits tp.pointer tp.tag
  have h2 := fromTagged_taggedPointer_self impl h tp hr
  unfold fromTagged taggedPointer at *
  rw [h1]; exact h2

/-! ## [ptrtag.pair.swap] -/

/-- [ptrtag.pair.swap]/1: `swap(o)` exchanges the values of `*this` and
`o`; the result is the new `(*this, o)`. -/
def swap (self o : PointerTagPair bits) : PointerTagPair bits × PointerTagPair bits :=
  (o, self)

/-- [ptrtag.pair.swap]/1: swapping twice restores both objects. -/
theorem swap_swap (a b : PointerTagPair bits) :
    swap (swap a b).1 (swap a b).2 = (a, b) := rfl

/-! ## [ptrtag.pair.comp] -/

/-- [ptrtag.pair.comp]/1: `operator<=>`, equivalent to
`pair(lhs.pointer(), lhs.tag()) <=> pair(rhs.pointer(), rhs.tag())`
([pairs.spec]: compare `first`, and if equivalent compare `second`).
`ptrCmp` is the three-way comparison of pointer values — unspecified for
unrelated pointers (/2 note) — and `tagCmp` that of `tag_type`. -/
def compare3 (ptrCmp tagCmp : Nat → Nat → Ordering) (lhs rhs : PointerTagPair bits) :
    Ordering :=
  match ptrCmp lhs.pointer rhs.pointer with
  | .eq => tagCmp lhs.tag rhs.tag
  | c => c

/-- [ptrtag.pair.comp]/3: `operator==`, equivalent to
`pair(lhs.pointer(), lhs.tag()) == pair(rhs.pointer(), rhs.tag())`. -/
def beq (lhs rhs : PointerTagPair bits) : Bool :=
  lhs.pointer == rhs.pointer && lhs.tag == rhs.tag

/-- [ptrtag.pair.comp]/3: `operator==` is equality of the represented
pairs. -/
theorem beq_iff (a b : PointerTagPair bits) : beq a b = true ↔ a = b := by
  cases a; cases b; simp [beq, pointer, tag]

/-- [ptrtag.pair.comp]/1, /3: with address order on pointers and the
built-in order on tags, `<=>` yields `equal` exactly when `==` is true. -/
theorem compare3_eq_iff (a b : PointerTagPair bits) :
    compare3 Ord.compare Ord.compare a b = .eq ↔ beq a b = true := by
  cases a with | mk p1 t1 => cases b with | mk p2 t2 =>
  simp only [compare3, beq, pointer, tag]
  rcases Nat.lt_trichotomy p1 p2 with h | h | h
  · have : Ord.compare p1 p2 = .lt := Nat.compare_eq_lt.mpr h
    simp [this]; omega
  · subst h
    have : Ord.compare p1 p1 = .eq := Nat.compare_eq_eq.mpr rfl
    simp
  · have : Ord.compare p1 p2 = .gt := Nat.compare_eq_gt.mpr h
    simp [this]; omega

/-- [ptrtag.pair.comp]/2, /4 *Recommended practice*: "directly compare the
internal bit representations" when the tag comparison is the built-in one.
The internal bit representation is modelled by `taggedPointer`. -/
def beqRepresentation (impl : PtrTagImpl) (lhs rhs : PointerTagPair bits) : Bool :=
  lhs.taggedPointer impl == rhs.taggedPointer impl

/-- [ptrtag.pair.comp]/4: comparing representations implements `operator==`
on recoverable pairs for any round-tripping implementation. -/
theorem beqRepresentation_eq_beq (impl : PtrTagImpl) (h : impl.RoundTrips)
    (a b : PointerTagPair bits) (ha : Recoverable impl bits a.pointer a.tag)
    (hb : Recoverable impl bits b.pointer b.tag) :
    beqRepresentation impl a b = beq a b := by
  rw [Bool.eq_iff_iff, beq_iff]
  simp only [beqRepresentation, beq_iff_eq]
  constructor
  · intro he
    rw [← fromTagged_taggedPointer_self impl h a ha, ← fromTagged_taggedPointer_self impl h b hb,
      he]
  · rintro rfl; rfl

/-- [ptrtag.pair.comp]/2: comparing representations as integers. -/
def compare3Representation (impl : PtrTagImpl) (lhs rhs : PointerTagPair bits) : Ordering :=
  Ord.compare (lhs.taggedPointer impl) (rhs.taggedPointer impl)

-- [ptrtag.pair.comp]/2 on the typical implementation: the two agree.
#guard
  let ps : List (PointerTagPair 3) := [⟨0, 0⟩, ⟨0, 5⟩, ⟨8, 0⟩, ⟨8, 7⟩, ⟨16, 1⟩, ⟨64, 2⟩]
  ps.all fun a => ps.all fun b =>
    compare3Representation (typicalImpl 3) a b == compare3 Ord.compare Ord.compare a b

/-! ## [ptrtag.pair.get] -/

/-- [memory.syn]: `tuple_size<pointer_tag_pair<…>>` is
`integral_constant<size_t, 2>`. -/
def tupleSize : Nat := 2

/-- [memory.syn]: `tuple_element<0, PT>::type` is `Ptr` and
`tuple_element<1, PT>::type` is `TagT` (also for `const PT`). -/
def tupleElement (ptr tagT : QualType) : Nat → Option QualType
  | 0 => some ptr
  | 1 => some tagT
  | _ => none

/-- [ptrtag.pair.get]/1 *Mandates*: `I < 2`. -/
def getMandates (i : Nat) : Conformance := if i < 2 then .wellFormed else .illFormed

/-- [ptrtag.pair.get]/2 *Returns*: `p.pointer()` if `I` is equal to zero,
`p.tag()` otherwise. -/
def get (i : Nat) (p : PointerTagPair bits) : Nat :=
  if i = 0 then p.pointer else p.tag

/-- [ptrtag.pair.get]/1 with [memory.syn]: `get<I>` is well-formed exactly
for the indices that have a `tuple_element`, i.e. `I < tuple_size`. -/
theorem getMandates_iff (ptr tagT : QualType) (i : Nat) :
    getMandates i = .wellFormed ↔ (tupleElement ptr tagT i).isSome = true ∧ i < tupleSize := by
  unfold getMandates tupleSize
  match i with
  | 0 => simp [tupleElement]
  | 1 => simp [tupleElement]
  | n + 2 => simp [tupleElement]

/-- [ptrtag.pair.get]/2: structured bindings `auto [p, t] = ptp` yield the
pointer and the tag, which determine the pair. -/
theorem get_determines (a b : PointerTagPair bits) (h0 : get 0 a = get 0 b)
    (h1 : get 1 a = get 1 b) : a = b :=
  ext_accessors a b (by simpa [get] using h0) (by simpa [get] using h1)

end PointerTagPair

end CppStd.Memory.Part01
