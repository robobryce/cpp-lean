import CppStd.Basic.Part04.Fundamental

/-!
# [basic.fundamental]/4 and /18: padding bits of integer types, ISO C
constraints, and the reflection recommendation

[basic.fundamental]/4: the value representation of a signed or unsigned
integer type comprises `N` bits; each set of values for any padding bits is an
alternative representation of the value; padding bits have unspecified value
but cannot cause traps (in contrast to ISO C 6.2.6.2); the signed and unsigned
integer types satisfy the constraints of ISO C 5.3.5.3.2.
[basic.fundamental]/18 (Recommended): implementations should not represent
other constructs as values of type `std::meta::info`.
-/

namespace CppStd.Basic.Part04

set_option linter.unusedVariables false
set_option linter.defProp false

/-! ## Object bits and the value determined by the value bits -/

/-- The bits of an object of a fundamental integer type, indexed by their
linear position `i < sizeof(T) * bitsPerByte` ([basic.types.general]/2). -/
abbrev ObjectBits := Nat → Bool

/-- The number of bits in the object representation of `T` in a layout. -/
def objectBitCount (L : TypeLayout) (T : CppType) : Nat := (L.sizeOf T).getD 0 * L.bitsPerByte

/-- The `i`-th bit of the object representation of `T`, as a bit position. -/
def objectBitPos (L : TypeLayout) (i : Nat) : BitPos := ⟨i / L.bitsPerByte, i % L.bitsPerByte⟩

/-- The `i`-th object bit is an object bit of `T` whenever `i` is in range. -/
theorem objectBitPos_mem (L : TypeLayout) {T : CppType} {n : Nat} (hn : L.sizeOf T = some n)
    {i : Nat} (hi : i < n * L.bitsPerByte) : L.IsObjectBit T (objectBitPos L i) := by
  have hb := L.bitsPerByte_ge
  have hpos : 0 < L.bitsPerByte := by omega
  refine ⟨n, hn, (Nat.div_lt_iff_lt_mul hpos).mpr hi, Nat.mod_lt _ hpos⟩

/-- The number of positions `i < k` that are value bits. -/
def countValueBits (isVal : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countValueBits isVal k + (if isVal k then 1 else 0)

/-- The value determined by the value bits among positions `i < k`, read as a
base-2 numeral with the value bits in increasing position order (least
significant first), added to `acc`; `rank` is the number of value bits already
read before the first of them. -/
def pack (isVal bits : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k + 1, rank, acc =>
      if isVal k then
        pack isVal bits k (rank + 1) (acc + (if bits k then 2 ^ rank else 0))
      else pack isVal bits k rank acc

/-- [basic.fundamental]/4: each set of values for any padding bits in the
object representation is an alternative representation of the value specified
by the value representation — the value determined by an object's bits depends
only on its value bits. -/
theorem pack_congr (isVal : Nat → Bool) (bits bits' : Nat → Bool)
    (h : ∀ i, isVal i = true → bits i = bits' i) :
    ∀ k rank acc, pack isVal bits k rank acc = pack isVal bits' k rank acc := by
  intro k
  induction k with
  | zero => intro rank acc; rfl
  | succ k ih =>
      intro rank acc
      by_cases hv : isVal k = true
      · simp only [pack, hv, ↓reduceIte]
        rw [h k hv]
        exact ih (rank + 1) (acc + (if bits' k then 2 ^ rank else 0))
      · simp only [pack, hv]
        exact ih rank acc

/-- The value bits of an integer type, by linear position. -/
def IntegerValueRepr.isVal (L : TypeLayout) (t : Fundamental) : Nat → Bool :=
  fun i => L.isValueBit (.fundamental t) (objectBitPos L i)

/-- The packed value is at most the initial accumulator plus `2^(rank + number
of value bits) - 2^rank`: `cv` value bits starting at exponent `rank` add less
than `2^rank · (2^cv − 1)`. -/
theorem pack_le (isVal bits : Nat → Bool) :
    ∀ k rank acc, pack isVal bits k rank acc ≤
      acc + (2 ^ (rank + countValueBits isVal k) - 2 ^ rank) := by
  intro k
  induction k with
  | zero => intro rank acc; simp [pack, countValueBits]
  | succ k ih =>
      intro rank acc
      by_cases hv : isVal k = true
      · have hx : (if bits k then 2 ^ rank else 0) ≤ 2 ^ rank := by
          cases bits k <;> simp
        have h1 := ih (rank + 1) (acc + (if bits k then 2 ^ rank else 0))
        have hpow : 2 ^ ((rank + 1) + countValueBits isVal k) = 2 ^ (rank + countValueBits isVal k) * 2 := by
          rw [show (rank + 1) + countValueBits isVal k = (rank + countValueBits isVal k) + 1 from by omega]
          exact Nat.pow_succ _ _
        have hpow' : 2 ^ (rank + 1) = 2 ^ rank * 2 := Nat.pow_succ _ _
        have heq : 2 ^ (rank + (countValueBits isVal k + 1)) = 2 ^ ((rank + 1) + countValueBits isVal k) := by
          congr 1; omega
        simp only [pack, hv, countValueBits, ↓reduceIte]
        have hRX : 2 ^ rank ≤ 2 ^ (rank + countValueBits isVal k) :=
          Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        rw [heq, hpow]
        rw [hpow, hpow'] at h1
        omega
      · simp only [pack, hv, countValueBits]
        exact ih rank acc

/-- [basic.fundamental]/4: the value representation of a signed or unsigned
integer type comprises `N` bits, `N` the width of the type. -/
structure IntegerValueRepr (L : TypeLayout) (I : Implementation) where
  /-- For every signed or unsigned integer type, exactly `N` of the bits of its
  object representation are value bits. -/
  valueBitCount_eq_width : ∀ t, (t.isSignedInteger = true ∨ t.isUnsignedInteger = true) →
    L.sizeOf (.fundamental t) ≠ none ∧
      countValueBits (IntegerValueRepr.isVal L t) (objectBitCount L (.fundamental t)) = I.width t

namespace IntegerValueRepr

/-- `2^(m+1) = 2 · 2^m` as integers. -/
theorem two_pow_succ_Int (m : Nat) : ((2 ^ (m + 1) : Nat) : Int) = 2 * ((2 ^ m : Nat) : Int) := by
  rw [Nat.pow_succ]
  push_cast
  omega

/-- The unsigned value determined by the value bits of an object of type `t`. -/
def unsignedValue (L : TypeLayout) (t : Fundamental) (bits : ObjectBits) : Nat :=
  pack (isVal L t) bits (objectBitCount L (.fundamental t)) 0 0

/-- The signed value determined by the value bits of an object of type `t`: the
two's complement value of the unsigned value ([basic.fundamental]/3). -/
def signedValue (L : TypeLayout) (I : Implementation) (t : Fundamental) (bits : ObjectBits) : Int :=
  let u := unsignedValue L t bits
  if (2 ^ (I.width t - 1) : Nat) ≤ u then (u : Int) - (2 ^ I.width t : Nat) else (u : Int)

/-- [basic.fundamental]/4: two objects whose value bits agree have the same
value, whatever their padding bits: the padding bits are alternative
representations of the value. -/
theorem padding_alternative (L : TypeLayout) (t : Fundamental) (bits bits' : ObjectBits)
    (h : ∀ i, L.isValueBit (.fundamental t) (objectBitPos L i) = true → bits i = bits' i) :
    unsignedValue L t bits = unsignedValue L t bits' :=
  pack_congr _ _ _ h _ _ _

/-- If two objects agree on every object bit they have the same value. -/
theorem same_bits_same_value (L : TypeLayout) (t : Fundamental) (bits bits' : ObjectBits)
    (h : ∀ i, bits i = bits' i) : unsignedValue L t bits = unsignedValue L t bits' :=
  padding_alternative L t bits bits' (fun i _ => h i)

/-- The value determined by `N` value bits is below `2^N`. -/
theorem unsignedValue_lt (R : IntegerValueRepr L I) (t : Fundamental)
    (hi : t.isSignedInteger = true ∨ t.isUnsignedInteger = true) (bits : ObjectBits) :
    unsignedValue L t bits < 2 ^ I.width t := by
  obtain ⟨hn, hc⟩ := R.valueBitCount_eq_width t hi
  change pack (isVal L t) bits (objectBitCount L (.fundamental t)) 0 0 < 2 ^ I.width t
  have h := pack_le (isVal L t) bits (objectBitCount L (.fundamental t)) 0 0
  simp only [Nat.zero_add, Nat.pow_zero] at h
  rw [hc] at h
  have := Nat.two_pow_pos (I.width t)
  omega

/-- Corresponding signed and unsigned types have the same size and the same
value bits ([basic.fundamental]/3), so they determine the same unsigned
value from the same bits. -/
theorem unsignedValue_toUnsigned (S : SignedUnsignedLayout I) {t : Fundamental}
    (ht : t.isSignedInteger = true) (bits : ObjectBits) :
    unsignedValue S.toTypeLayout (Fundamental.toUnsigned t) bits =
      unsignedValue S.toTypeLayout t bits := by
  simp only [unsignedValue, objectBitCount]
  have hs := S.same_size t ht
  have hv := S.same_valueBits t ht
  have hval : isVal S.toTypeLayout (Fundamental.toUnsigned t) = isVal S.toTypeLayout t :=
    funext (fun i => hv _)
  rw [hs, hval]

/-- [basic.fundamental]/4: padding bits cannot cause traps — whatever the
padding bits of an object of unsigned integer type, the value they surround
is representable, so reading the object is defined. -/
theorem unsigned_noTrap (R : IntegerValueRepr L I) {t : Fundamental}
    (hu : t.isUnsignedInteger = true) (bits : ObjectBits) :
    I.representable t (unsignedValue L t bits) := by
  have hs : I.isSigned t = false := by
    cases t with
    | unsignedChar | unsignedShort | unsignedInt | unsignedLong | unsignedLongLong | extUnsigned _ => rfl
    | _ => exact absurd hu (fun h' => Bool.noConfusion h')
  have htb : t ≠ .bool := by
    intro hb; subst hb; exact absurd hu (fun h' => Bool.noConfusion h')
  rw [representable_unsigned I t htb hs]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (unsignedValue_lt R t (Or.inr hu) bits)⟩

/-- [basic.fundamental]/4: padding bits of an object of signed integer type
cannot cause traps — the two's complement value of its value bits is
representable. -/
theorem signed_noTrap (R : IntegerValueRepr L I) {t : Fundamental} (hw : 0 < I.width t)
    (hs : t.isSignedInteger = true) (bits : ObjectBits) :
    I.representable t (signedValue L I t bits) := by
  have hs' : I.isSigned t = true := by
    cases t with
    | signedChar | short | int | long | longLong | extSigned _ => rfl
    | _ => exact absurd hs (fun h' => Bool.noConfusion h')
  have htb : t ≠ .bool := by
    intro hb; subst hb; exact absurd hs (fun h' => Bool.noConfusion h')
  rw [representable_signed I t htb hs']
  have hlt := unsignedValue_lt R t (Or.inl hs) bits
  have hpow : ((2 ^ (I.width t - 1) : Nat) : Int) = 2 ^ (I.width t - 1) := Int.natCast_pow _ _
  have hsplit : ((2 ^ I.width t : Nat) : Int) = 2 * ((2 ^ (I.width t - 1) : Nat) : Int) := by
    have h := two_pow_succ_Int (I.width t - 1)
    rwa [show I.width t - 1 + 1 = I.width t from by omega] at h
  simp only [signedValue]
  split
  · have hu : ((2 ^ (I.width t - 1) : Nat) : Int) ≤ (unsignedValue L t bits : Int) :=
      Int.ofNat_le.mpr (by assumption)
    have hu' : (unsignedValue L t bits : Int) < ((2 ^ I.width t : Nat) : Int) := Int.ofNat_lt.mpr hlt
    rw [hpow] at hu
    rw [hsplit] at hu'
    omega
  · rename_i hlt'
    have hu : (unsignedValue L t bits : Int) < ((2 ^ (I.width t - 1) : Nat) : Int) :=
      Int.ofNat_lt.mpr (Nat.lt_of_not_le hlt')
    have hu' : (unsignedValue L t bits : Int) < ((2 ^ I.width t : Nat) : Int) := Int.ofNat_lt.mpr hlt
    rw [hpow] at hu
    rw [hsplit] at hu'
    omega

/-- All-zero value bits pack to the initial accumulator. -/
theorem pack_false (isVal : Nat → Bool) : ∀ k rank acc, pack isVal (fun _ => false) k rank acc = acc := by
  intro k
  induction k with
  | zero => intro rank acc; rfl
  | succ k ih => intro rank acc; by_cases hv : isVal k = true <;> simp [pack, hv, ih]

/-- The value of an object with all value bits zero is zero. -/
theorem signedValue_zero (L : TypeLayout) (I : Implementation) (t : Fundamental) :
    signedValue L I t (fun _ => false) = 0 := by
  have hz : unsignedValue L t (fun _ => false) = 0 := pack_false _ _ _ _
  have hpos := Nat.two_pow_pos (I.width t - 1)
  simp only [signedValue, hz]
  split <;> omega

end IntegerValueRepr

/-! ## Padding bits have unspecified value and do not trap -/

/-- [basic.fundamental]/4 (note): padding bits have unspecified value, but
cannot cause traps, in contrast to ISO C 6.2.6.2, where padding bits may be
trap representations. Reading an object bit is an operation on an object whose
bits are given; the structure says how each read behaves. -/
structure PaddingBitSemantics (L : TypeLayout) (I : Implementation) (t : Fundamental) where
  /-- The behavior of reading the `i`-th bit of an object of type `t` whose
  object representation is `bits`. -/
  bitBehavior : ObjectBits → Nat → BehaviorClass
  /-- The behavior of reading the value of an object of type `t`. -/
  valueBehavior : ObjectBits → BehaviorClass
  /-- Reading a value bit is defined. -/
  valueBit_defined : ∀ bits i, L.isValueBit (.fundamental t) (objectBitPos L i) = true →
    bitBehavior bits i = .defined
  /-- Reading a padding bit yields an unspecified value. -/
  paddingBit_unspecified : ∀ bits i, L.IsPaddingBit (.fundamental t) (objectBitPos L i) →
    bitBehavior bits i = .unspecified
  /-- Reading a bit of an integer object never traps: the behavior is neither
  undefined nor erroneous, whatever the padding bits. -/
  bit_noTrap : ∀ bits i, bitBehavior bits i ≠ .undefined ∧ bitBehavior bits i ≠ .erroneous
  /-- Reading the value of an integer object never traps, whatever the
  padding bits: the value is one of the representable values. -/
  value_defined : ∀ bits, valueBehavior bits = .defined

/-- The canonical observation of an integer object: value bits are read as
they are, padding bits read as unspecified; no read traps, since the value bits
determine a representable value. -/
def canonicalPaddingSemantics (R : IntegerValueRepr L I) (t : Fundamental)
    (hi : t.isSignedInteger = true ∨ t.isUnsignedInteger = true) (hw : 0 < I.width t) :
    PaddingBitSemantics L I t where
  bitBehavior := fun bits i =>
    if L.isValueBit (.fundamental t) (objectBitPos L i) then .defined else .unspecified
  valueBehavior := fun _ => .defined
  valueBit_defined := by intro bits i h; simp [h]
  paddingBit_unspecified := by
    intro bits i hp
    have hv : L.isValueBit (.fundamental t) (objectBitPos L i) = false := by
      cases hb : L.isValueBit (.fundamental t) (objectBitPos L i) with
      | true => exact absurd hb hp.2
      | false => rfl
    simp [hv]
  bit_noTrap := by
    intro bits i
    split
    · exact ⟨fun h => BehaviorClass.noConfusion h, fun h => BehaviorClass.noConfusion h⟩
    · exact ⟨fun h => BehaviorClass.noConfusion h, fun h => BehaviorClass.noConfusion h⟩
  value_defined := fun _ => rfl

/-- The canonical semantics reads the value as the (signed or unsigned) value
determined by the value bits, which is representable for any padding bits. -/
theorem canonicalPaddingSemantics_reads_value (R : IntegerValueRepr L I) {t : Fundamental}
    (hu : t.isUnsignedInteger = true) (bits : ObjectBits) :
    I.representable t (IntegerValueRepr.unsignedValue L t bits) :=
  IntegerValueRepr.unsigned_noTrap R hu bits

/-! ## The constraints of ISO C 5.3.5.3.2 -/

/-- [basic.fundamental]/4 (note): the signed and unsigned integer types
satisfy the constraints given in ISO C 5.3.5.3.2 for integer types: each
signed integer type has a corresponding (but different) unsigned type of the
same amount of storage and alignment; the unsigned type has range
`[0, 2^N - 1]` and the signed type `[-2^(N-1), 2^(N-1) - 1]`; the standard
signed types have at least the minimum widths of Table
[basic.fundamental.width]; the unsigned type has the same width `N`. -/
structure IsoCIntegerConstraints (I : Implementation) (L : TypeLayout) where
  /-- Corresponding signed and unsigned integer types have the same amount of
  storage (same size) and the same alignment requirements, and are different
  types. -/
  same_storage_align : ∀ t, t.isSignedInteger = true →
    L.sizeOf (.fundamental (Fundamental.toUnsigned t)) = L.sizeOf (.fundamental t) ∧
      L.alignOf (.fundamental (Fundamental.toUnsigned t)) = L.alignOf (.fundamental t) ∧
      Fundamental.toUnsigned t ≠ t
  /-- Same width. -/
  same_width : ∀ t, t.isSignedInteger = true → I.width (Fundamental.toUnsigned t) = I.width t
  /-- Unsigned types range over `0` to `2^N - 1`. -/
  unsigned_range : ∀ t v, t.isUnsignedInteger = true →
    (I.representable t v ↔ 0 ≤ v ∧ v < (2 ^ I.width t : Int))
  /-- Signed types range over `-2^(N-1)` to `2^(N-1) - 1`. -/
  signed_range : ∀ t v, t.isSignedInteger = true →
    (I.representable t v ↔ -(2 ^ (I.width t - 1) : Int) ≤ v ∧ v < 2 ^ (I.width t - 1))
  /-- Minimum widths of the standard signed integer types. -/
  minimum_widths : 8 ≤ I.width .signedChar ∧ 16 ≤ I.width .short ∧ 16 ≤ I.width .int ∧
    32 ≤ I.width .long ∧ 64 ≤ I.width .longLong

/-- Every layout of the C++ signed and unsigned integer types
(`SignedUnsignedLayout`) satisfies the ISO C constraints. -/
def SignedUnsignedLayout.toIsoCConstraints (S : SignedUnsignedLayout I) : IsoCIntegerConstraints I S.toTypeLayout where
  same_storage_align := by
    intro t ht
    refine ⟨S.same_size t ht, S.same_align t ht, toUnsigned_ne t ht⟩
  same_width := fun t _ => I.width_unsigned t
  unsigned_range := by
    intro t v hu
    have htb : t ≠ .bool := by
      intro hb; subst hb; exact absurd hu (fun h' => Bool.noConfusion h')
    have hs : I.isSigned t = false := by
      cases t with
      | unsignedChar | unsignedShort | unsignedInt | unsignedLong | unsignedLongLong | extUnsigned _ => rfl
      | _ => exact absurd hu (fun h' => Bool.noConfusion h')
    rw [Implementation.representable, if_neg htb, hs]
    split
    · rename_i h; exact absurd h (fun h' => Bool.noConfusion h')
    · exact Iff.rfl
  signed_range := by
    intro t v hs
    have htb : t ≠ .bool := by
      intro hb; subst hb; exact absurd hs (fun h' => Bool.noConfusion h')
    have hs' : I.isSigned t = true := by
      cases t with
      | signedChar | short | int | long | longLong | extSigned _ => rfl
      | _ => exact absurd hs (fun h' => Bool.noConfusion h')
    rw [Implementation.representable, if_neg htb, hs']
    split
    · exact Iff.rfl
    · rename_i h; exact absurd rfl h
  minimum_widths := ⟨I.width_schar, I.width_short, I.width_int, I.width_long, I.width_llong⟩

/-! ## [basic.fundamental]/18: reflections should represent only the listed constructs -/

/-- Constructs of this document that [basic.fundamental]/18 (Recommended) says
implementations should not represent as values of type `std::meta::info`. -/
inductive OtherConstruct where
  /-- A using-declarator ([namespace.udecl]). -/
  | usingDeclarator
  /-- A partial template specialization ([temp.spec.partial]). -/
  | partialTemplateSpecialization
  /-- An attribute ([dcl.attr.grammar]). -/
  | attribute
  /-- A placeholder type ([dcl.spec.auto]). -/
  | placeholderType
  /-- A statement ([stmt.stmt]). -/
  | statement
  /-- An expression ([expr]). -/
  | expression
  deriving Repr, DecidableEq, Inhabited

/-- [basic.fundamental]/17: every non-null reflection represents one of the
following constructs (the 21 list items in order). -/
inductive RepresentedConstruct where
  /-- A value of scalar type ([temp.param]). -/
  | value
  /-- An object with static storage duration ([basic.stc]). -/
  | staticObject
  /-- A variable ([basic.pre]). -/
  | variable
  /-- A structured binding ([dcl.struct.bind]). -/
  | structuredBinding
  /-- A function ([dcl.fct]). -/
  | function
  /-- A function parameter. -/
  | functionParameter
  /-- An enumerator ([dcl.enum]). -/
  | enumerator
  /-- An annotation ([dcl.attr.grammar]). -/
  | annotation
  /-- A type alias ([dcl.typedef]). -/
  | typeAlias
  /-- A type ([basic.types]). -/
  | type
  /-- A class member ([class.mem]). -/
  | classMember
  /-- An unnamed bit-field ([class.bit]). -/
  | unnamedBitField
  /-- A class template ([temp.pre]). -/
  | classTemplate
  /-- A function template. -/
  | functionTemplate
  /-- A variable template. -/
  | variableTemplate
  /-- An alias template ([temp.alias]). -/
  | aliasTemplate
  /-- A concept ([temp.concept]). -/
  | concept
  /-- A namespace alias ([namespace.alias]). -/
  | namespaceAlias
  /-- A namespace ([basic.namespace.general]). -/
  | namespace
  /-- A direct base class relationship ([class.derived.general]). -/
  | directBase
  /-- A data member description ([class.mem.general]). -/
  | dataMemberDescription
  /-- Any other construct ([basic.fundamental]/18). -/
  | other (oc : OtherConstruct)
  deriving Repr, DecidableEq, Inhabited

/-- The 21 constructs a reflection may represent, in the order of the list. -/
def listedConstructs : List RepresentedConstruct :=
  [.value, .staticObject, .variable, .structuredBinding, .function, .functionParameter,
   .enumerator, .annotation, .typeAlias, .type, .classMember, .unnamedBitField, .classTemplate,
   .functionTemplate, .variableTemplate, .aliasTemplate, .concept, .namespaceAlias, .namespace,
   .directBase, .dataMemberDescription]

theorem listedConstructs_length : listedConstructs.length = 21 := by decide

/-- None of the listed constructs is an "other" construct. -/
theorem listedConstructs_not_other (c : RepresentedConstruct) (oc : OtherConstruct)
    (h : c ∈ listedConstructs) : c ≠ .other oc := by
  cases c with
  | other oc' => exact absurd h (by simp [listedConstructs])
  | _ => exact fun he => RepresentedConstruct.noConfusion he

/-- A model of `std::meta::info` ([basic.fundamental]/17): what each value
represents. -/
structure ReflectionModel (V : Type) where
  /-- What each value represents; `none` is the null reflection. -/
  represents : V → Option RepresentedConstruct
  /-- There is a unique null reflection. -/
  null_unique : ∃ z, represents z = none ∧ ∀ v, represents v = none → v = z

/-- [basic.fundamental]/18 (Recommended): implementations should not represent
other constructs specified in this document as values of type
`std::meta::info`, so no value represents an "other" construct. -/
def RecommendedReflections (M : ReflectionModel V) : Prop := ∀ v oc, M.represents v ≠ some (.other oc)

/-- Every reflection of a recommended model represents a listed construct. -/
theorem recommended_listed (M : ReflectionModel V) (h : RecommendedReflections M) (v : V)
    (c : RepresentedConstruct) (hc : M.represents v = some c) : c ∈ listedConstructs := by
  cases c with
  | other oc => exact absurd hc (h v oc)
  | _ => simp [listedConstructs]

/-- The null reflection of a recommended model. -/
theorem recommended_null (M : ReflectionModel V) : ∃ z, M.represents z = none :=
  ⟨M.null_unique.choose, M.null_unique.choose_spec.1⟩

/-- Translation of a represented construct to the coarse `ReflectionTarget` of
[basic.fundamental]/17: null, entity, direct base class relationship, data
member, or "other". -/
def RepresentedConstruct.toTarget : Option RepresentedConstruct → ReflectionTarget
  | none => .null
  | some (.directBase) => .directBase ⟨0⟩
  | some (.dataMemberDescription) => .dataMember ⟨0⟩
  | some (.other _) => .other
  | some _ => .entity ⟨0⟩

/-- No value of a recommended model translates to an "other" target. -/
theorem recommendedReflections_toTarget (M : ReflectionModel V) (h : RecommendedReflections M) (v : V) :
    RepresentedConstruct.toTarget (M.represents v) ≠ .other := by
  cases hr : M.represents v with
  | none => simp [RepresentedConstruct.toTarget]
  | some c =>
      cases c with
      | other oc => exact absurd hr (h v oc)
      | _ => simp [RepresentedConstruct.toTarget]

/-- A recommended model is also recommended in the sense of
`RecommendedReflectionRepr` on the coarse targets. -/
theorem recommendedReflections_recommendedRepr (M : ReflectionModel V) (h : RecommendedReflections M)
    (f : Unit → V) : RecommendedReflectionRepr (fun a => RepresentedConstruct.toTarget (M.represents (f a))) :=
  fun a => recommendedReflections_toTarget M h _

/-! The example of [basic.fundamental]/17: each of the reflections `r1` … `r21`
represents the construct in the comment. -/
namespace ReflectionExample

/-- The `std::meta::info` values of the example, `r1` … `r21`. -/
abbrev V := Nat

/-- The example's reflections: `r i` (for `i < 21`) represents the `i`-th
listed construct; there is no other value. -/
def represents (v : V) : Option RepresentedConstruct :=
  if v = 21 then none else some (List.get listedConstructs ⟨v % 21, Nat.mod_lt _ (by decide)⟩)

/-- The example's model: the 21 reflections of the example, `r(i+1) = represents i`,
and one null reflection. -/
def model : ReflectionModel V where
  represents := represents
  null_unique := ⟨21, by simp [represents], fun v hv => by
    simp only [represents] at hv
    split at hv
    · rename_i h; exact h
    · exact absurd hv (by simp)⟩

/-- The example's reflections are all of listed constructs. -/
theorem model_recommended : RecommendedReflections model := by
  intro v oc hv
  simp only [model, represents] at hv
  split at hv
  · exact absurd hv (by simp)
  · exact listedConstructs_not_other _ oc (List.get_mem listedConstructs _) (Option.some.inj hv)

/-- `r10 = ^^S` represents a type; `r20 = bases_of(^^S, ctx)[0]` represents a
direct base class relationship; `r21 = data_member_spec(^^int, ...)` represents
a data member description; `r7 = ^^Enum::A` represents an enumerator. -/
example : model.represents 9 = some .type := by decide
example : model.represents 19 = some .directBase := by decide
example : model.represents 20 = some .dataMemberDescription := by decide
example : model.represents 6 = some .enumerator := by decide
/-- The example's `r12 = members_of(^^S, ctx)[1]` represents an unnamed bit-field. -/
example : model.represents 11 = some .unnamedBitField := by decide
/-- The null reflection of the example. -/
example : model.represents 21 = none := by decide

end ReflectionExample

end CppStd.Basic.Part04
