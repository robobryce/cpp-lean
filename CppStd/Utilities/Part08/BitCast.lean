import CppStd.Core

/-!
# [bit.general], [bit.syn], [bit.cast], [bit.byteswap]
-/

namespace CppStd.Utilities.Part08

/-! ## [bit.syn] Header `<bit>` synopsis -/

/-- [bit.syn]: the function templates declared by `<bit>` ([bit.general]/1:
"components to access, manipulate and process both individual bits and bit
sequences"). -/
inductive BitFunction where
  | bit_cast | byteswap
  | has_single_bit | bit_ceil | bit_floor | bit_width
  | shl | shr
  | rotl | rotr
  | countl_zero | countl_one | countr_zero | countr_one | popcount
  | bit_reverse | bit_repeat | bit_compress | bit_expand
  deriving Repr, DecidableEq

/-- [bit.syn]: every function template of `<bit>`, in synopsis order. -/
def BitFunction.all : List BitFunction :=
  [.bit_cast, .byteswap, .has_single_bit, .bit_ceil, .bit_floor, .bit_width, .shl, .shr,
   .rotl, .rotr, .countl_zero, .countl_one, .countr_zero, .countr_one, .popcount,
   .bit_reverse, .bit_repeat, .bit_compress, .bit_expand]

/-- [bit.syn] Auxiliary lemma. -/
theorem BitFunction.mem_all (f : BitFunction) : f ∈ BitFunction.all := by
  cases f <;> decide

/-- [bit.syn]: the subclause that specifies each function. -/
def BitFunction.subclause : BitFunction → String
  | .bit_cast => "bit.cast"
  | .byteswap => "bit.byteswap"
  | .has_single_bit | .bit_ceil | .bit_floor | .bit_width => "bit.pow.two"
  | .shl | .shr => "bit.shift"
  | .rotl | .rotr => "bit.rotate"
  | .countl_zero | .countl_one | .countr_zero | .countr_one | .popcount => "bit.count"
  | .bit_reverse | .bit_repeat | .bit_compress | .bit_expand => "bit.permute"

/-- [bit.syn]: which declarations are `noexcept`: all but `bit_ceil` and
`bit_repeat` (which have preconditions; they are specified "*Throws:*
Nothing" instead, [bit.pow.two]/7, [bit.permute]/9). -/
def BitFunction.isNoexcept : BitFunction → Bool
  | .bit_ceil | .bit_repeat => false
  | _ => true

/-- [bit.syn]: all declarations are `constexpr`, and the header is "all
freestanding". -/
structure SynopsisProps where
  isConstexpr : Bool
  freestanding : Bool
  deriving Repr, DecidableEq

/-- [bit.syn]: properties common to every declaration of the header
(including `enum class endian`). -/
def bitSynopsisProps : SynopsisProps := ⟨true, true⟩

/-- Result type of a `<bit>` function template in terms of its template
parameters ([bit.syn]). -/
inductive BitResultType where
  /-- `To` -/
  | to
  /-- `T` -/
  | t
  | bool
  | int
  deriving Repr, DecidableEq

/-- [bit.syn]: return type of each function template. -/
def BitFunction.resultType : BitFunction → BitResultType
  | .bit_cast => .to
  | .has_single_bit => .bool
  | .bit_width | .countl_zero | .countl_one | .countr_zero | .countr_one | .popcount => .int
  | _ => .t

/-- The kinds of *Constraints:* elements in [bit]. -/
inductive BitConstraint where
  /-- [bit.cast]/1. -/
  | sameSizeTriviallyCopyable
  /-- [bit.byteswap]/1: `T` models `integral`. -/
  | integral
  /-- [bit.shift]/2, /4: each of `T` and `S` is a signed or unsigned integer
  type. -/
  | signedOrUnsignedInteger
  /-- All others: `T` is an unsigned integer type ([basic.fundamental]). -/
  | unsignedInteger
  deriving Repr, DecidableEq

/-- The *Constraints:* element of each function ([bit.cast]/1,
[bit.byteswap]/1, [bit.pow.two]/1,4,9,11, [bit.shift]/2,4, [bit.rotate]/2,5,
[bit.count]/2,4,6,8,10, [bit.permute]/2,5,11,14). -/
def BitFunction.constraint : BitFunction → BitConstraint
  | .bit_cast => .sameSizeTriviallyCopyable
  | .byteswap => .integral
  | .shl | .shr => .signedOrUnsignedInteger
  | _ => .unsignedInteger

/-- Whether a (cv-unqualified) type satisfies a single-type constraint.
"Unsigned integer type" is the [basic.fundamental]/2 term: it excludes `bool`
and the character types `char`, `wchar_t`, `char8_t`, `char16_t`, `char32_t`.
For `sameSizeTriviallyCopyable` see `bitCastConstraints`. -/
def BitConstraint.satisfiedBy : BitConstraint → CppType → Bool
  | .integral, t => t.isIntegral
  | .signedOrUnsignedInteger, .fundamental f => f.isSignedInteger || f.isUnsignedInteger
  | .unsignedInteger, .fundamental f => f.isUnsignedInteger
  | _, _ => false

/-- [bit.pow.two]/1 etc.: `popcount(true)`, `popcount('a')` and `popcount(1)`
do not satisfy the constraints; `popcount(1u)` does; `byteswap` accepts any
integral type. -/
example :
    BitConstraint.unsignedInteger.satisfiedBy (Fundamental.bool : CppType) = false ∧
    BitConstraint.unsignedInteger.satisfiedBy (Fundamental.char : CppType) = false ∧
    BitConstraint.unsignedInteger.satisfiedBy (Fundamental.int : CppType) = false ∧
    BitConstraint.unsignedInteger.satisfiedBy (Fundamental.unsignedInt : CppType) = true ∧
    BitConstraint.unsignedInteger.satisfiedBy (Fundamental.unsignedChar : CppType) = true ∧
    BitConstraint.integral.satisfiedBy (Fundamental.char16T : CppType) = true ∧
    BitConstraint.signedOrUnsignedInteger.satisfiedBy (Fundamental.long : CppType) = true ∧
    BitConstraint.signedOrUnsignedInteger.satisfiedBy (Fundamental.bool : CppType) = false := by
  decide

/-! ## [bit.cast] -/

/-- The facts about a type that [bit.cast] consults: `sizeof`
([expr.sizeof]), `is_trivially_copyable_v` ([meta.unary.prop]), whether it
has constexpr-unknown representation ([expr.const.core]). -/
structure BitCastTypeInfo where
  sizeofBytes : Nat
  triviallyCopyable : Bool
  constexprUnknownRepresentation : Bool
  deriving Repr, DecidableEq

/-- [bit.cast]/1 (*Constraints:*): `sizeof(To) == sizeof(From)`, and both are
trivially copyable. -/
def bitCastConstraints (to from_ : BitCastTypeInfo) : Bool :=
  to.sizeofBytes == from_.sizeofBytes && to.triviallyCopyable && from_.triviallyCopyable

/-- [bit.cast]/2 (*Constant When:*): neither `To` nor `From` has
constexpr-unknown representation. -/
def bitCastConstantWhen (to from_ : BitCastTypeInfo) : Bool :=
  !to.constexprUnknownRepresentation && !from_.constexprUnknownRepresentation

/-- [bit.cast]/3: the state of the smallest object enclosing a bit of the
object representation of `from`. -/
inductive EnclosingObjectState where
  /-- Within its lifetime, holding a determinate, non-erroneous value. -/
  | determinate
  | notWithinLifetime
  /-- Has an indeterminate value ([basic.indet]). -/
  | indeterminateValue
  /-- Has an erroneous value ([basic.indet]). -/
  | erroneousValue
  deriving Repr, DecidableEq

/-- [bit.cast]/3: one bit of the object representation of `from`. -/
structure SourceBit where
  bit : Bool
  /-- Whether the bit belongs to the value representation of `from` (as
  opposed to padding). -/
  inValueRepresentation : Bool
  enclosing : EnclosingObjectState
  deriving Repr, DecidableEq

/-- [bit.cast]/3: classification of a bit of the result's value
representation. -/
inductive ResultBitKind where
  | determinate | indeterminate | erroneous
  deriving Repr, DecidableEq

/-- [bit.cast]/3: "A bit in the value representation of the result is
indeterminate if it does not correspond to a bit in the value representation
of `from` or corresponds to a bit for which the smallest enclosing object is
not within its lifetime or has an indeterminate value. A bit ... is erroneous
if it corresponds to a bit for which the smallest enclosing object has an
erroneous value." -/
def SourceBit.kind (b : SourceBit) : ResultBitKind :=
  if !b.inValueRepresentation then .indeterminate
  else match b.enclosing with
    | .determinate => .determinate
    | .notWithinLifetime | .indeterminateValue => .indeterminate
    | .erroneousValue => .erroneous

/-- [bit.cast]/3: a smallest object `u` of the result (the result itself if
scalar, otherwise a scalar object nested within it, implicitly created per
[intro.object]): the positions of the bits of its value representation
within the result, and whether `u` is of unsigned ordinary character type or
`std::byte` type. -/
structure ResultObject where
  valueBits : List Nat
  isUCharOrByte : Bool
  deriving Repr, DecidableEq

/-- [bit.cast]/3: the layout of `To`: its size in bits and its smallest
objects. Bit positions not listed in any `valueBits` are padding bits. -/
structure ResultLayout where
  sizeBits : Nat
  objects : List ResultObject
  deriving Repr, DecidableEq

/-- [bit.cast] (auxiliary) Positions of the value representation of the result. -/
def ResultLayout.valuePositions (l : ResultLayout) : List Nat :=
  l.objects.flatMap (·.valueBits)

/-- [bit.cast]/3 (*Returns:*): `res` is a possible object representation of
the result: "Each bit of the value representation of the result is equal to
the corresponding bit in the object representation of `from`. Padding bits of
the result are unspecified." -/
def BitCastResult (l : ResultLayout) (src : List SourceBit) (res : List Bool) : Prop :=
  res.length = l.sizeBits ∧ src.length = l.sizeBits ∧
    ∀ i, i ∈ l.valuePositions → res[i]? = (src[i]?).map (·.bit)

/-- [bit.cast]/3: the result is unique when `To` has no padding bits. -/
theorem BitCastResult.unique_of_no_padding {l : ResultLayout} {src : List SourceBit}
    {r r' : List Bool} (hnp : ∀ i, i < l.sizeBits → i ∈ l.valuePositions)
    (h : BitCastResult l src r) (h' : BitCastResult l src r') : r = r' := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l.sizeBits
  · rw [h.2.2 i (hnp i hi), h'.2.2 i (hnp i hi)]
  · rw [List.getElem?_eq_none (by have := h.1; omega),
      List.getElem?_eq_none (by have := h'.1; omega)]

/-- [bit.cast]/3: the bits of `from` themselves are a possible result. -/
theorem bitCastResult_src (l : ResultLayout) (src : List SourceBit)
    (h : src.length = l.sizeBits) : BitCastResult l src (src.map (·.bit)) :=
  ⟨by simp [h], h, fun i _ => by simp⟩

/-- [bit.cast]/3: what happens to one smallest object `u` of the result. -/
inductive ObjectOutcome where
  /-- `u` acquires the (determinate) value representation produced. -/
  | value
  /-- `u` (of unsigned ordinary character or `std::byte` type) has an
  indeterminate value. -/
  | indeterminateValue
  /-- `u` (of unsigned ordinary character or `std::byte` type) has an
  erroneous value. -/
  | erroneousValue
  | undefinedBehavior
  /-- "the behavior is erroneous, and the result is as specified above". -/
  | erroneousBehavior
  deriving Repr, DecidableEq

/-- [bit.cast]/3: the three-bullet rule. "For each bit `b` in the value
representation of the result that is indeterminate or erroneous, let `u` be
the smallest object containing that bit: if `u` is of unsigned ordinary
character type or `std::byte` type, `u` has an indeterminate value if any of
the bits in its value representation are indeterminate, or otherwise has an
erroneous value; otherwise, if `b` is indeterminate, the behavior is
undefined; otherwise, the behavior is erroneous". -/
def ResultObject.outcome (src : List SourceBit) (u : ResultObject) : ObjectOutcome :=
  let kinds := u.valueBits.map (fun i => match src[i]? with
    | some b => b.kind
    | none => .indeterminate)
  if kinds.all (· == .determinate) then .value
  else if u.isUCharOrByte then
    if kinds.any (· == .indeterminate) then .indeterminateValue else .erroneousValue
  else if kinds.any (· == .indeterminate) then .undefinedBehavior
  else .erroneousBehavior

/-- [bit.cast]/3: "The result does not otherwise contain any indeterminate or
erroneous values": only objects of unsigned ordinary character type or
`std::byte` type end up with one. -/
theorem ResultObject.outcome_value_kinds (src : List SourceBit) (u : ResultObject)
    (h : u.outcome src = .indeterminateValue ∨ u.outcome src = .erroneousValue) :
    u.isUCharOrByte = true := by
  unfold ResultObject.outcome at h
  simp only at h
  cases hu : u.isUCharOrByte with
  | true => rfl
  | false =>
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
    rcases h with h | h <;> (repeat' split at h) <;> simp at h

/-- [bit.cast]/3: the behavior of a `bit_cast` call. `receivesValue u` says
whether the value representation produced is a value of `u`'s type ("if any
such object does not receive a value, the behavior is undefined"); it is
consulted for objects all of whose bits are determinate. -/
def bitCastBehavior (l : ResultLayout) (src : List SourceBit)
    (receivesValue : ResultObject → Bool) : BehaviorClass :=
  let outs := l.objects.map (fun u => (u, u.outcome src))
  if outs.any (fun p => p.2 == .undefinedBehavior || (p.2 == .value && !receivesValue p.1))
  then .undefined
  else if outs.any (fun p => p.2 == .erroneousBehavior) then .erroneous
  else .defined

section BitCastChecks

/-- [bit.cast] Test fixture for the checks below. -/
private def good (b : Bool) : SourceBit := ⟨b, true, .determinate⟩
/-- [bit.cast] Test fixture for the checks below. -/
private def pad : SourceBit := ⟨false, false, .determinate⟩
/-- [bit.cast] Test fixture for the checks below. -/
private def uninit : SourceBit := ⟨false, true, .indeterminateValue⟩
/-- [bit.cast] Test fixture for the checks below. -/
private def err : SourceBit := ⟨true, true, .erroneousValue⟩
/-- [bit.cast] (auxiliary) A 2-bit "byte" model: `To` is one scalar of 4 bits. -/
private def scalar4 (uchar : Bool) : ResultLayout := ⟨4, [⟨[0, 1, 2, 3], uchar⟩]⟩
/-- [bit.cast] (auxiliary) `To` is an array of two unsigned-char-like objects of 2 bits. -/
private def bytes2 : ResultLayout := ⟨4, [⟨[0, 1], true⟩, ⟨[2, 3], true⟩]⟩

-- Fully determinate source: defined.
#guard bitCastBehavior (scalar4 false) [good true, good false, good true, good true]
  (fun _ => true) == .defined
-- A source padding bit feeding a non-byte scalar: undefined.
#guard bitCastBehavior (scalar4 false) [good true, pad, good true, good true]
  (fun _ => true) == .undefined
-- An erroneous source feeding a non-byte scalar: erroneous behavior.
#guard bitCastBehavior (scalar4 false) [good true, err, good true, good true]
  (fun _ => true) == .erroneous
-- Indeterminate dominates erroneous.
#guard bitCastBehavior (scalar4 false) [uninit, err, good true, good true]
  (fun _ => true) == .undefined
-- Into unsigned char / std::byte objects: no undefined or erroneous behavior, the
-- affected objects have indeterminate resp. erroneous values, the others a value.
#guard bitCastBehavior bytes2 [uninit, err, err, good true] (fun _ => true) == .defined
#guard bytes2.objects.map (·.outcome [uninit, err, err, good true])
  == [.indeterminateValue, .erroneousValue]
#guard bytes2.objects.map (·.outcome [good true, good true, pad, good true])
  == [.value, .indeterminateValue]
-- A value representation that is not a value of the type (e.g. a `bool` other than 0/1).
#guard bitCastBehavior (scalar4 false) [good true, good true, good true, good true]
  (fun _ => false) == .undefined
-- [bit.cast]/1: `bit_cast<float>(uint32)`-like sizes agree; a size mismatch fails.
#guard bitCastConstraints ⟨4, true, false⟩ ⟨4, true, false⟩
#guard !bitCastConstraints ⟨8, true, false⟩ ⟨4, true, false⟩
#guard !bitCastConstraints ⟨4, true, false⟩ ⟨4, false, false⟩

end BitCastChecks

/-! ## [bit.byteswap] -/

/-- [bit.byteswap]/1–2: `T` models `integral` (*Constraints:*; failing it
removes the template from overload resolution, reported as `none`) and `T`
does not have padding bits (*Mandates:*; failing it is ill-formed).
`hasPaddingBits` is the implementation's choice ([basic.types.general]). -/
def byteswapCheck (hasPaddingBits : Fundamental → Bool) (t : CppType) : Option Conformance :=
  match t with
  | .fundamental f =>
    if f.isIntegral then
      some (if hasPaddingBits f then .illFormed else .wellFormed)
    else none
  | _ => none

/-- [bit.byteswap]/3: "Let the sequence `R` comprise the bytes of the object
representation of `value` in reverse order." An object representation is
the list of its bytes. -/
def byteswapR {Byte : Type} (objectRepresentation : List Byte) : List Byte :=
  objectRepresentation.reverse

/-- [bit.byteswap]/4 (*Returns:*) as a relation on object representations:
"each byte in the object representation of `v` is equal to the byte in the
corresponding position in `R`". -/
def ByteswapReturns {Byte : Type} (value v : List Byte) : Prop :=
  v.length = value.length ∧ ∀ i : Nat, v[i]? = (byteswapR value)[i]?

/-- [bit.byteswap]/4: the result is unique and is `R`. -/
theorem byteswapReturns_iff {Byte : Type} (value v : List Byte) :
    ByteswapReturns value v ↔ v = byteswapR value := by
  constructor
  · intro h; exact List.ext_getElem? h.2
  · intro h; subst h; exact ⟨by simp [byteswapR], fun _ => rfl⟩

/-- [bit.byteswap]: swapping twice restores the object representation. -/
theorem byteswapR_involutive {Byte : Type} (r : List Byte) : byteswapR (byteswapR r) = r :=
  List.reverse_reverse r

/-- [bit.byteswap]: a one-byte object is unchanged. -/
theorem byteswapR_single {Byte : Type} (b : Byte) : byteswapR [b] = [b] := rfl

/-- The `n` bytes (each `< 2 ^ charBit`) of the object representation of the
value `x` of a padding-free `n`-byte integer, least significant byte first.
(For a signed type, `x` is the two's-complement encoding, [basic.fundamental]/3.) -/
def toBytesLE (charBit : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % 2 ^ charBit :: toBytesLE charBit n (x / 2 ^ charBit)

/-- [bit.byteswap] (auxiliary) Inverse of `toBytesLE`. -/
def ofBytesLE (charBit : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => b + 2 ^ charBit * ofBytesLE charBit bs

/-- [bit.byteswap] Auxiliary lemma. -/
theorem toBytesLE_length (cb n x : Nat) : (toBytesLE cb n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [toBytesLE, ih]

/-- [bit.byteswap] Auxiliary lemma. -/
theorem toBytesLE_lt (cb n x : Nat) : ∀ b ∈ toBytesLE cb n x, b < 2 ^ cb := by
  induction n generalizing x with
  | zero => simp [toBytesLE]
  | succ n ih =>
    intro b hb
    simp only [toBytesLE, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    · exact ih _ b hb

/-- [bit.byteswap] Auxiliary lemma. -/
theorem toBytesLE_ofBytesLE (cb : Nat) (bs : List Nat) (h : ∀ b ∈ bs, b < 2 ^ cb) :
    toBytesLE cb bs.length (ofBytesLE cb bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b < 2 ^ cb := h b (by simp)
    have hpos : 0 < 2 ^ cb := Nat.pow_pos (by decide)
    simp only [List.length_cons, toBytesLE, ofBytesLE]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.add_mul_div_left _ _ hpos,
      Nat.div_eq_of_lt hb, Nat.zero_add, ih (fun x hx => h x (by simp [hx]))]

/-- [bit.byteswap] Auxiliary lemma. -/
theorem ofBytesLE_toBytesLE (cb n x : Nat) (h : x < 2 ^ (cb * n)) :
    ofBytesLE cb (toBytesLE cb n x) = x := by
  induction n generalizing x with
  | zero => simp at h; subst h; rfl
  | succ n ih =>
    simp only [toBytesLE, ofBytesLE]
    have hx : x / 2 ^ cb < 2 ^ (cb * n) := by
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add]
      have : cb + cb * n = cb * (n + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [this]; exact h
    rw [ih _ hx]
    exact Nat.mod_add_div x (2 ^ cb)

/-- [bit.byteswap]/3–4 on values: the value of the `n`-byte padding-free
integer whose object representation is that of `x` reversed. (Independent of
the implementation's byte order: reversing commutes with reading the bytes in
the opposite order.) -/
def byteswapValue (charBit n x : Nat) : Nat :=
  ofBytesLE charBit (byteswapR (toBytesLE charBit n x))

/-- [bit.byteswap]: `byteswap(byteswap(x)) == x`. -/
theorem byteswapValue_involutive (cb n x : Nat) (h : x < 2 ^ (cb * n)) :
    byteswapValue cb n (byteswapValue cb n x) = x := by
  unfold byteswapValue
  have hlen : (byteswapR (toBytesLE cb n x)).length = n := by
    simp [byteswapR, toBytesLE_length]
  have hlt : ∀ b ∈ byteswapR (toBytesLE cb n x), b < 2 ^ cb := by
    intro b hb
    exact toBytesLE_lt cb n x b (by simpa [byteswapR] using hb)
  have := toBytesLE_ofBytesLE cb _ hlt
  rw [hlen] at this
  rw [this, byteswapR_involutive, ofBytesLE_toBytesLE cb n x h]

/-- [bit.byteswap]/4 for an object with value `x` under implementation `I`:
the size in bytes is `width / CHAR_BIT` (no padding bits, by the *Mandates:*
element). -/
def byteswap (I : Implementation) (t : Fundamental) (x : Nat) : Nat :=
  byteswapValue I.charBit (I.width t / I.charBit) x

#guard byteswapValue 8 2 0x1234 == 0x3412
#guard byteswapValue 8 4 0x12345678 == 0x78563412
#guard byteswapValue 8 8 0x0102030405060708 == 0x0807060504030201
#guard byteswapValue 8 1 0xab == 0xab
#guard byteswapValue 16 2 0x12345678 == 0x56781234
#guard byteswapCheck (fun _ => false) (Fundamental.int : CppType) == some .wellFormed
#guard byteswapCheck (fun f => f == .bool) (Fundamental.bool : CppType) == some .illFormed
#guard byteswapCheck (fun _ => false) (Fundamental.double : CppType) == none

end CppStd.Utilities.Part08
