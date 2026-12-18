import CppStd.Iterators.Part02.Concepts

/-!
# Integer-class types ([iterator.concept.winc]/2–12)

An integer-class type is a member of an implementation-defined set of types
that behave as integer types. The set is a parameter (`IntegerClasses`),
constrained by the draft: each member has a width exceeding every integral
type of the same signedness, and the conversions, arithmetic and
`numeric_limits` behaviour are those of the hypothetical extended integer
type `B(I)` of the same signedness and width.
-/

namespace CppStd.Iterators.Part02

open CppStd

/-- The implementation-defined set of integer-class types
([iterator.concept.winc]/2) together with the implementation whose integral
types they must outwidth. -/
structure IntegerClasses (L : Lang) where
  /-- The implementation whose integral types are outwidthed. -/
  impl : Implementation
  /-- Every member of the set, with its signedness and width. -/
  members : List (QualType × IntegerClass)
  /-- `integerClass` is exactly membership in this set. -/
  member_iff : ∀ T c, L.integerClass T = some c ↔ (T, c) ∈ members
  /-- /3: the width of an integer-class type is greater than that of every
  integral type of the same signedness. -/
  width_gt : ∀ p ∈ members, ∀ f : Fundamental, f.isIntegral = true →
    isSignedType (QualType.unqual (.fundamental f)) = p.2.signed →
      (impl.width f) < p.2.width

/-- `B(I)` (/5): the hypothetical extended integer type of the same signedness
and width as the integer-class type `I`; for an integral type `J`, `B(J)` is
`J` itself. Covers [iterator.concept.winc]/5. -/
def bOf (L : Lang) (c : IntegerClass) : Fundamental :=
  if c.signed then .extSigned c.width else .extUnsigned c.width

/-- The range of representable values of an integer-class type ([iterator.concept.winc]/3):
`[-2^(N-1), 2^(N-1)-1]` or `[0, 2^N-1]`. -/
def IntegerClass.representable (c : IntegerClass) (v : Int) : Prop :=
  if c.signed then -(2 : Int) ^ (c.width - 1) ≤ v ∧ v ≤ 2 ^ (c.width - 1) - 1
  else 0 ≤ v ∧ v ≤ 2 ^ c.width - 1

/-- The width of an integer-class type is positive, so the ranges are nonempty. -/
def IntegerClass.widthPos (c : IntegerClass) : Prop := 0 < c.width

/-- /6: conversions between integer-like types: the result is the unique value
of the destination type congruent to the source modulo `2^N`, where `N` is the
  Covers [iterator.concept.winc]/6.
destination width; no exception is thrown. -/
def convertTo (c : IntegerClass) (v : Int) : Int :=
  if c.signed then
    let n := (2 : Int) ^ c.width
    let r := v % n
    if r < 2 ^ (c.width - 1) then r else r - n
  else v % 2 ^ c.width

/-- The converted value lies in the range of the destination type when the
width is positive: for unsigned types the result is `v mod 2^N`. -/
theorem convertTo_unsigned_in_range {c : IntegerClass} (h : 0 < c.width) (v : Int) (hu : c.signed = false) :
    IntegerClass.representable c (convertTo c v) := by
  have hn : (0 : Int) < 2 ^ c.width := Int.pow_pos (by decide)
  have hb : (2 : Int) ^ c.width ≠ 0 := fun h0 => by rw [h0] at hn; simp at hn
  have hr := Int.emod_nonneg v hb
  have hlt : v % (2 : Int) ^ c.width < 2 ^ c.width := Int.emod_lt_of_pos v hn
  show IntegerClass.representable c (convertTo c v)
  unfold convertTo IntegerClass.representable
  rw [hu]
  simp only [ite_false]
  exact ⟨hr, by omega⟩

/-- /7: the conversions are "as if" through `B(I)`; `a++` and `a--` yield
prvalues equal to the prior value and add or subtract 1. -/
def IntegerClass.postInc (c : IntegerClass) (a : Int) : Int × Int :=
  (a, convertTo c (a + 1))

def IntegerClass.postDec (c : IntegerClass) (a : Int) : Int × Int :=
  (a, convertTo c (a - 1))

/-- /10: an expression of integer-class type is contextually convertible to
`bool` as if by `bool(E != I(0))`. -/
def IntegerClass.toBool (c : IntegerClass) (a : Int) : Bool := a != convertTo c 0

/-- [iterator.concept.winc]/10: a value-initialized object of integer-class type has value 0. -/
theorem IntegerClass.value_init_zero (c : IntegerClass) : convertTo c 0 = 0 := by
  unfold convertTo
  split
  · have h1 : (0 : Int) < 2 ^ (c.width - 1) := Int.pow_pos (by decide)
    simp [h1]
  · simp [Int.zero_emod]

/-- /13: `numeric_limits<I>` agrees with `numeric_limits<B(I)>`, each static
member `m` having the same value and each function `f` returning
`I(numeric_limits<B(I)>::f())`. -/
structure NumericLimits (F : Type) where
  /-- `min()`, `max()`, `lowest()` … -/
  lowest : Int
  max : Int
  isSigned : Bool
  digits : Nat
  deriving Inhabited

/-- The `numeric_limits` of an integer-class type `I` derived from those of
  Covers [iterator.concept.winc]/11.
`B(I)`: integer members agree, function results are converted to `I`. -/
def numericLimitsOfClass (c : IntegerClass) (b : NumericLimits Fundamental) : NumericLimits IntegerClass :=
  { lowest := convertTo c b.lowest, max := convertTo c b.max, isSigned := b.isSigned, digits := b.digits }

/-- /11: all integer-class types model `regular` and
`three_way_comparable<strong_ordering>`; these are requirements on the
implementation, stated as a predicate on the oracle. -/
def IntegerClasses.regular (L : Lang) (S : IntegerClasses L) : Prop :=
  ∀ p ∈ S.members, L.regular p.1 = true ∧ L.threeWayComparable p.1 = true

/-- /14: for two integer-like types with at least one integer-class type,
`common_type_t<I1, I2>` is an integer-class type at least as wide as both, and
signed if both are signed. -/
def commonTypeValid (L : Lang) (commonType : QualType → QualType → Option QualType) : Prop :=
  ∀ I1 I2, L.isIntegerLike I1 = true → L.isIntegerLike I2 = true →
    ((L.integerClassOf I1).isSome ∨ (L.integerClassOf I2).isSome) →
      ∃ c, commonType I1 I2 = some c ∧ ∃ ic, L.integerClassOf c = some ic ∧
        (∀ i1, L.integerClassOf I1 = some i1 → i1.width ≤ ic.width) ∧
        (∀ i2, L.integerClassOf I2 = some i2 → i2.width ≤ ic.width) ∧
        (L.isSignedIntegerLike I1 = true → L.isSignedIntegerLike I2 = true → ic.signed = true)

/-- [iterator.concept.winc]/9: `numeric_limits` shall be specialized for each
integer-class type; each specialization is usable in constant expressions and
has the members of `numeric_limits<B(I)>` with the same values. -/
def numericLimitsSpecializationRequirement (L : Lang) (S : IntegerClasses L)
    (numericLimitsOfI : QualType → NumericLimits IntegerClass)
    (numericLimitsOfB : Fundamental → NumericLimits Fundamental) : CppStd.Requirement :=
  { holds := ∀ p ∈ S.members, numericLimitsOfI p.1 = numericLimitsOfClass p.2 (numericLimitsOfB (bOf L p.2))
  , onViolation := .illFormed }

/-- The requirement is satisfied exactly when every integer-class member's
`numeric_limits` specialization agrees with `B(I)`'s, member by member. -/
theorem numericLimitsSpecializationRequirement_iff {L : Lang} {S : IntegerClasses L}
    {numericLimitsOfI : QualType → NumericLimits IntegerClass} {numericLimitsOfB : Fundamental → NumericLimits Fundamental} :
    (numericLimitsSpecializationRequirement L S numericLimitsOfI numericLimitsOfB).holds ↔
      ∀ p ∈ S.members, numericLimitsOfI p.1 = numericLimitsOfClass p.2 (numericLimitsOfB (bOf L p.2)) := Iff.rfl

/-- [iterator.concept.winc]/11 consequence: under the requirement, the integer members of
`numeric_limits<I>` for an integer-class type `I` equal those of `B(I)`. -/
theorem numericLimitsSpecialization_members {L : Lang} {S : IntegerClasses L}
    {numericLimitsOfI : QualType → NumericLimits IntegerClass} {numericLimitsOfB : Fundamental → NumericLimits Fundamental}
    (h : (numericLimitsSpecializationRequirement L S numericLimitsOfI numericLimitsOfB).holds)
    {p : QualType × IntegerClass} (hp : p ∈ S.members) :
    (numericLimitsOfI p.1).digits = (numericLimitsOfB (bOf L p.2)).digits ∧
      (numericLimitsOfI p.1).isSigned = (numericLimitsOfB (bOf L p.2)).isSigned := by
  have := h p hp
  rw [this]
  exact ⟨rfl, rfl⟩

/-- The `numeric_limits` specialization of an integer-class type agrees with
that of `B(I)`: integer members are equal and function results are converted. -/
theorem numericLimitsOfClass_agree (c : IntegerClass) (b : NumericLimits Fundamental) :
    (numericLimitsOfClass c b).digits = b.digits ∧ (numericLimitsOfClass c b).isSigned = b.isSigned := ⟨rfl, rfl⟩

/-- [iterator.concept.winc]/7: `a++` yields the prior value and `a--` likewise. -/
theorem IntegerClass.postInc_prior (c : IntegerClass) (a : Int) : (c.postInc a).1 = a := rfl

theorem IntegerClass.postDec_prior (c : IntegerClass) (a : Int) : (c.postDec a).1 = a := rfl

/-- [iterator.concept.winc]/8: an expression `E` of integer-class type is
contextually convertible to `bool` as if by `bool(E != I(0))`. -/
theorem IntegerClass.toBool_ne_zero (c : IntegerClass) (a : Int) : c.toBool a = (a != convertTo c 0) := rfl

end CppStd.Iterators.Part02
