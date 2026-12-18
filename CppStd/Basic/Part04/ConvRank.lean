import CppStd.Core
import CppStd.Basic.Part04.Fundamental
import CppStd.Basic.Part04.ExtendedFP

/-!
# [conv.rank] Conversion ranks

The integer conversion rank and the floating-point conversion rank and
subrank, used in the definitions of the integral promotions
([conv.prom]) and the usual arithmetic conversions
([expr.arith.conv]).
-/

namespace CppStd.Basic.Part04

/-! ## Integer conversion rank ([conv.rank]/1) -/

/-- [conv.rank]/1: every integer type has an integer conversion rank, a
natural number, subject to the rules of the paragraph. -/
structure IntegerConversionRank (I : Implementation) (U : UnderlyingTypes I) (C : CharacterTypes I U) where
  /-- The rank of each integer type. -/
  rank : Fundamental → Nat
  /-- No two signed integer types have the same rank, even if they have the
  same representation. -/
  signed_injective : ∀ s₁ s₂, s₁.isSignedInteger = true → s₂.isSignedInteger = true →
    rank s₁ = rank s₂ → s₁ = s₂
  /-- The rank of a signed integer type is greater than the rank of any
  signed integer type with a smaller width. -/
  signed_width : ∀ s₁ s₂, s₁.isSignedInteger = true → s₂.isSignedInteger = true →
    I.width s₁ < I.width s₂ → rank s₁ < rank s₂
  /-- The rank of `long long int` is greater than the rank of `long int`,
  which is greater than the rank of `int`, which is greater than the rank of
  `short int`, which is greater than the rank of `signed char`. -/
  standard_chain : rank .signedChar < rank .short ∧ rank .short < rank .int ∧
    rank .int < rank .long ∧ rank .long < rank .longLong
  /-- The rank of any unsigned integer type equals the rank of the
  corresponding signed integer type. -/
  unsigned_eq_signed : ∀ t, t.isSignedInteger = true → rank (Fundamental.toUnsigned t) = rank t
  /-- The rank of any standard integer type is greater than the rank of any
  extended integer type with the same width. -/
  standard_gt_extended : ∀ s e, (s.isStandardSigned = true ∨ s.isStandardUnsigned = true) →
    (e.isSignedInteger = true ∨ e.isUnsignedInteger = true) →
    e.isStandardSigned = false → e.isStandardUnsigned = false →
    I.width s = I.width e → rank e < rank s
  /-- The rank of `bool` is less than the rank of all other integer types. -/
  bool_lt_all : ∀ t, t.isIntegral = true → t ≠ .bool → rank .bool < rank t
  /-- The ranks of the character types equal the ranks of their corresponding
  underlying types ([basic.fundamental]/7–9). -/
  char_eq_underlying : ∀ t u, U.underlying t = some u → rank t = rank u
  /-- The rank of any extended signed integer type relative to another
  extended signed integer type with the same width is
  implementation-defined, but still subject to the other rules. -/
  extended_order_implDefined : BehaviorClass := .implementationDefined

/-- Transitivity ([conv.rank]/1, last bullet): for all integer types `T1`,
`T2`, `T3`, if `T1` has greater rank than `T2` and `T2` has greater rank than
`T3`, then `T1` has greater rank than `T3`. Ranks are natural numbers. -/
theorem IntegerConversionRank.rank_trans (R : IntegerConversionRank I U C) (t₁ t₂ t₃ : Fundamental)
    (h₁ : R.rank t₂ < R.rank t₁) (h₂ : R.rank t₃ < R.rank t₂) : R.rank t₃ < R.rank t₁ :=
  Nat.lt_trans h₂ h₁

/-- "Greater rank" is a strict partial order on integer types. -/
def IntegerConversionRank.greaterRank (R : IntegerConversionRank I U C) (t₁ t₂ : Fundamental) : Prop :=
  R.rank t₂ < R.rank t₁

theorem IntegerConversionRank.greaterRank_irrefl (R : IntegerConversionRank I U C) (t : Fundamental) :
    ¬R.greaterRank t t := fun h => Nat.lt_irrefl _ h

theorem IntegerConversionRank.greaterRank_trans (R : IntegerConversionRank I U C) (t₁ t₂ t₃ : Fundamental)
    (h₁ : R.greaterRank t₁ t₂) (h₂ : R.greaterRank t₂ t₃) : R.greaterRank t₁ t₃ :=
  Nat.lt_trans h₂ h₁

/-- The rank of `long long int` is greater than that of `signed char`. -/
theorem IntegerConversionRank.longLong_gt_signedChar (R : IntegerConversionRank I U C) :
    R.rank .signedChar < R.rank .longLong := by
  have := R.standard_chain
  omega

/-- The rank of `long int` is greater than that of `short int`. -/
theorem IntegerConversionRank.long_gt_short (R : IntegerConversionRank I U C) :
    R.rank .short < R.rank .long := by
  have := R.standard_chain
  omega

/-- The rank of every standard signed type other than `bool` exceeds the
rank of `bool`. -/
theorem IntegerConversionRank.bool_lt_standardSigned (R : IntegerConversionRank I U C)
    (t : Fundamental) (h : t.isStandardSigned = true) : R.rank .bool < R.rank t := by
  rw [← isStandardSigned'_eq] at h
  have hi : t.isIntegral = true := by
    rw [← isIntegral'_eq]; cases t <;> simp_all [isIntegral', isStandardSigned']
  have hne : t ≠ .bool := by
    intro he; rw [he] at h; exact Bool.noConfusion h
  exact R.bool_lt_all t hi hne

/-- The rank of `unsigned long long int` equals that of `long long int`. -/
theorem IntegerConversionRank.unsignedLongLong_eq (R : IntegerConversionRank I U C) :
    R.rank .unsignedLongLong = R.rank .longLong := R.unsigned_eq_signed .longLong rfl

/-- The rank of every unsigned integer type equals that of its signed
counterpart; the signed counterpart of a standard unsigned type is a standard
signed type. -/
theorem IntegerConversionRank.unsigned_toSigned (R : IntegerConversionRank I U C) (t : Fundamental)
    (h : t.isStandardUnsigned = true) : R.rank t = R.rank (Fundamental.toSigned t) := by
  rw [← isStandardUnsigned'_eq] at h
  have hs : (Fundamental.toSigned t).isSignedInteger = true := by
    rw [isSignedInteger_iff]
    cases t <;> simp_all [Fundamental.toSigned, isStandardUnsigned'] <;> decide
  rw [← R.unsigned_eq_signed _ hs]
  cases t <;> simp_all [Fundamental.toSigned, isStandardUnsigned'] <;> try rfl

/-- Ranks of distinct standard signed types are distinct: no two signed
integer types have the same rank. -/
theorem IntegerConversionRank.standardSigned_distinct (R : IntegerConversionRank I U C)
    (s₁ s₂ : Fundamental) (h₁ : s₁.isStandardSigned = true) (h₂ : s₂.isStandardSigned = true)
    (hne : s₁ ≠ s₂) : R.rank s₁ ≠ R.rank s₂ := fun he => hne (R.signed_injective s₁ s₂
  ((isSignedInteger_iff s₁).mpr (Or.inl ((mem_standardSignedTypes_iff s₁).mpr h₁)))
  ((isSignedInteger_iff s₂).mpr (Or.inl ((mem_standardSignedTypes_iff s₂).mpr h₂))) he)

/-- A signed type of smaller width has smaller rank. -/
theorem IntegerConversionRank.signed_width_lt (R : IntegerConversionRank I U C) (s₁ s₂ : Fundamental)
    (h₁ : s₁.isSignedInteger = true) (h₂ : s₂.isSignedInteger = true) (hw : I.width s₁ < I.width s₂) :
    R.rank s₁ < R.rank s₂ := R.signed_width s₁ s₂ h₁ h₂ hw

/-- Extended integer types with the same width as a standard integer type
have strictly smaller rank. -/
theorem IntegerConversionRank.extended_lt_standard (R : IntegerConversionRank I U C) (s e : Fundamental)
    (hs : s.isStandardSigned = true) (he : e.isSignedInteger = true)
    (he' : e.isStandardSigned = false) (he'' : e.isStandardUnsigned = false)
    (hw : I.width s = I.width e) : R.rank e < R.rank s :=
  R.standard_gt_extended s e (Or.inl hs) (Or.inl he) he' he'' hw

/-- A standard integer type has at least as great a rank as an extended type
of the same width; since widths of standard signed types are non-decreasing,
an extended type of width equal to `long long int` has the smallest rank among
signed types of that width. -/
theorem IntegerConversionRank.standard_le_of_le_width (R : IntegerConversionRank I U C) (s e : Fundamental)
    (hs : s.isStandardSigned = true) (he : e.isSignedInteger = true) (he' : e.isStandardSigned = false)
    (he'' : e.isStandardUnsigned = false)
    (hw : I.width e ≤ I.width s) : R.rank e < R.rank s ∨ I.width e < I.width s := by
  rcases Nat.lt_or_ge (I.width e) (I.width s) with h | h
  · right; exact h
  · have heq : I.width s = I.width e := Nat.le_antisymm h hw
    left; exact R.extended_lt_standard s e hs he he' he'' heq

/-- `bool` has the smallest rank among integer types. -/
theorem IntegerConversionRank.bool_min (R : IntegerConversionRank I U C) (t : Fundamental)
    (h : t.isIntegral = true) : R.rank .bool ≤ R.rank t := by
  by_cases hne : t = .bool
  · rw [hne]; exact Nat.le_refl _
  · exact Nat.le_of_lt (R.bool_lt_all t h hne)

/-- [conv.rank]/1: the rank of an extended signed integer type relative to
another extended signed integer type of the same width is
implementation-defined; the implementation's choice is a strict weak order
on each such group, subject to the other rules (so it refines the rank). -/
structure ExtendedSignedOrder (R : IntegerConversionRank I U C) where
  /-- The implementation's ordering of extended signed integer types. -/
  lt : Fundamental → Fundamental → Prop
  /-- Only extended signed types of the same width are related. -/
  lt_same_width : ∀ e₁ e₂, lt e₁ e₂ → (∃ i, e₁ = .extSigned i) ∧ (∃ i, e₂ = .extSigned i) ∧ I.width e₁ = I.width e₂
  /-- It is irreflexive and transitive. -/
  lt_irrefl : ∀ e, ¬lt e e
  lt_trans : ∀ e₁ e₂ e₃, lt e₁ e₂ → lt e₂ e₃ → lt e₁ e₃
  /-- It is subject to the rank rules: a smaller rank means `lt`. -/
  lt_of_rank_lt : ∀ e₁ e₂, (∃ i, e₁ = .extSigned i) → (∃ i, e₂ = .extSigned i) →
    I.width e₁ = I.width e₂ → R.rank e₁ < R.rank e₂ → lt e₁ e₂
  /-- The implementation-defined behavior class of this choice. -/
  behaviorClass : BehaviorClass := .implementationDefined

/-- The rank of `char` equals the rank of its underlying type, so `char`
ranks with `signed char` or `unsigned char`. -/
theorem IntegerConversionRank.char_eq_charUnderlying (R : IntegerConversionRank I U C) :
    R.rank .char = R.rank U.charUnderlying := R.char_eq_underlying .char _ C.char.1

/-- Every character type has an underlying type, which is an integer type. -/
theorem characterTypes_underlying (C : CharacterTypes I U) (t : Fundamental) (ht : t ∈ characterTypes) :
    ∃ u, (u.isSignedInteger = true ∨ u.isUnsignedInteger = true) ∧ U.underlying t = some u := by
  cases t with
  | char => exact ⟨U.charUnderlying, U.underlying_isInteger _ _ C.char.1, C.char.1⟩
  | wcharT => obtain ⟨u, hu, hw⟩ := C.wchar; exact ⟨u, hu, hw⟩
  | char8T => exact ⟨.unsignedChar, Or.inr rfl, C.char8⟩
  | char16T => obtain ⟨u, hu, _, hw⟩ := C.char16; exact ⟨u, Or.inr hu, hw⟩
  | char32T => obtain ⟨u, hu, _, hw⟩ := C.char32; exact ⟨u, Or.inr hu, hw⟩
  | _ => simp [characterTypes] at ht

/-- The character types have the ranks of their underlying types, which are
integer types, so each character type ranks equal to some signed or unsigned
integer type. -/
theorem IntegerConversionRank.character_eq_some_integer (R : IntegerConversionRank I U C)
    (t : Fundamental) (ht : t ∈ characterTypes) : ∃ u, (u.isSignedInteger = true ∨ u.isUnsignedInteger = true) ∧
      R.rank t = R.rank u := by
  obtain ⟨u, hu, hw⟩ := characterTypes_underlying C t ht
  exact ⟨u, hu, R.char_eq_underlying t u hw⟩

/-! ## Floating-point conversion rank ([conv.rank]/2) -/

/-- The standard floating-point types `float`, `double`, `long double`
([basic.fundamental]/13). -/
def isStandardFloat' : Fundamental → Bool
  | .float | .double | .longDouble => true
  | _ => false

/-- The standard floating-point types are floating-point types. -/
theorem isStandardFloat'_floating (t : Fundamental) (h : isStandardFloat' t = true) :
    t.isFloatingPoint = true := by cases t <;> simp_all [isStandardFloat', Fundamental.isFloatingPoint]

/-- [conv.rank]/2: the set of values of a floating-point type ([basic.fundamental]/12),
modelled as a predicate on floating-point values. -/
abbrev FloatValueSet := FloatValue → Prop

/-- [conv.rank]/2: every floating-point type has a floating-point conversion
rank defined by the rules of the paragraph. -/
structure FloatConversionRank (I : Implementation) where
  /-- The set of values of each floating-point type. -/
  values : Fundamental → FloatValueSet
  /-- The rank of each floating-point type. -/
  rank : Fundamental → Nat
  /-- The rank of a floating-point type `T` is greater than the rank of any
  floating-point type whose set of values is a proper subset of the set of
  values of `T`. -/
  subset_lt : ∀ t₁ t₂, t₁.isFloatingPoint = true → t₂.isFloatingPoint = true →
    (∀ v, values t₂ v → values t₁ v) → (∃ v, values t₁ v ∧ ¬values t₂ v) → rank t₂ < rank t₁
  /-- The rank of `long double` is greater than the rank of `double`, which is
  greater than the rank of `float`. -/
  standard_chain : rank .float < rank .double ∧ rank .double < rank .longDouble
  /-- Two extended floating-point types with the same set of values have
  equal ranks. -/
  ext_same_values : ∀ e₁ e₂, (∃ i, e₁ = .extFloat i) → (∃ i, e₂ = .extFloat i) →
    (∀ v, values e₁ v ↔ values e₂ v) → rank e₁ = rank e₂
  /-- An extended floating-point type with the same set of values as exactly
  one cv-unqualified standard floating-point type has a rank equal to the rank
  of that type. -/
  ext_one_standard : ∀ e s, (∃ i, e = .extFloat i) → isStandardFloat' s = true →
    (∀ v, values e v ↔ values s v) → rank e = rank s
  /-- An extended floating-point type with the same set of values as more than
  one cv-unqualified standard floating-point type has a rank equal to the rank
  of `double`. -/
  ext_several_standard : ∀ e, (∃ i, e = .extFloat i) →
    (∃ s₁ s₂, isStandardFloat' s₁ = true ∧ isStandardFloat' s₂ = true ∧ s₁ ≠ s₂ ∧
      (∀ v, values e v ↔ values s₁ v) ∧ (∀ v, values e v ↔ values s₂ v)) →
    rank e = rank .double

/-- Greater floating-point conversion rank. -/
def FloatConversionRank.greaterRank (R : FloatConversionRank I) (t₁ t₂ : Fundamental) : Prop :=
  R.rank t₂ < R.rank t₁

/-- "Greater rank" is a strict partial order on floating-point types. -/
theorem FloatConversionRank.greaterRank_irrefl (R : FloatConversionRank I) (t : Fundamental) :
    ¬R.greaterRank t t := fun h => Nat.lt_irrefl _ h

theorem FloatConversionRank.greaterRank_trans (R : FloatConversionRank I) (t₁ t₂ t₃ : Fundamental)
    (h₁ : R.greaterRank t₁ t₂) (h₂ : R.greaterRank t₂ t₃) : R.greaterRank t₁ t₃ :=
  Nat.lt_trans h₂ h₁

/-- The rank of `long double` is greater than that of `float`. -/
theorem FloatConversionRank.longDouble_gt_float (R : FloatConversionRank I) :
    R.rank .float < R.rank .longDouble := by have := R.standard_chain; omega

/-- An extended type whose values are a proper subset of another type's values
has smaller rank. -/
theorem FloatConversionRank.ext_subset_lt (R : FloatConversionRank I) (e t : Fundamental)
    (he : ∃ i, e = .extFloat i) (ht : t.isFloatingPoint = true)
    (hsub : ∀ v, R.values e v → R.values t v) (hproper : ∃ v, R.values t v ∧ ¬R.values e v) :
    R.rank e < R.rank t :=
  R.subset_lt t e ht (by rcases he with ⟨i, rfl⟩; rfl) hsub hproper

/-- Two extended types with the same values have the same rank, so "greater
rank" is irreflexive and asymmetric on them. -/
theorem FloatConversionRank.ext_same_values_not_greater (R : FloatConversionRank I) (e₁ e₂ : Fundamental)
    (h₁ : ∃ i, e₁ = .extFloat i) (h₂ : ∃ i, e₂ = .extFloat i) (hv : ∀ v, R.values e₁ v ↔ R.values e₂ v) :
    ¬R.greaterRank e₁ e₂ ∧ ¬R.greaterRank e₂ e₁ := by
  have h := R.ext_same_values e₁ e₂ h₁ h₂ hv
  unfold FloatConversionRank.greaterRank
  rw [h]
  exact ⟨fun hl => Nat.lt_irrefl _ hl, fun hl => Nat.lt_irrefl _ hl⟩

/-- The ranks of two floating-point types `T1` and `T2` are unordered if the
set of values of `T1` is neither a subset nor a superset of the set of values
of `T2` ([conv.rank]/2 note): the subset rule does not apply in either
direction. -/
def FloatConversionRank.unordered (R : FloatConversionRank I) (t₁ t₂ : Fundamental) : Prop :=
  (∃ v, R.values t₁ v ∧ ¬R.values t₂ v) ∧ (∃ v, R.values t₂ v ∧ ¬R.values t₁ v)

/-- Unordered types are not ordered by the subset rule. -/
theorem FloatConversionRank.unordered_not_subset (R : FloatConversionRank I) (t₁ t₂ : Fundamental)
    (h : R.unordered t₁ t₂) : ¬(∀ v, R.values t₁ v → R.values t₂ v) ∧ ¬(∀ v, R.values t₂ v → R.values t₁ v) := by
  obtain ⟨⟨v₁, h₁, h₁'⟩, ⟨v₂, h₂, h₂'⟩⟩ := h
  refine ⟨fun s => h₁' (s v₁ h₁), fun s => h₂' (s v₂ h₂)⟩

/-! ## Floating-point conversion subrank ([conv.rank]/3) -/

/-- [conv.rank]/3: floating-point types that have equal floating-point
conversion ranks are ordered by floating-point conversion subrank, which forms
a total order among types with equal ranks. -/
structure FloatConversionSubrank (R : FloatConversionRank I) (S : ExtFPSupport) where
  /-- The subrank of each floating-point type. -/
  subrank : Fundamental → Nat
  /-- The subrank is a total order among types with equal rank: for two
  floating-point types of equal rank, one has a greater subrank than the other
  or they are equal (and equal subrank means equal type). -/
  total_on_equal_rank : ∀ t₁ t₂, t₁.isFloatingPoint = true → t₂.isFloatingPoint = true →
    R.rank t₁ = R.rank t₂ → subrank t₁ < subrank t₂ ∨ subrank t₂ < subrank t₁ ∨ t₁ = t₂
  /-- The types `std::float16_t`, `std::float32_t`, `std::float64_t` and
  `std::float128_t` ([stdfloat.syn]) have a greater conversion subrank than
  any standard floating-point type with equal conversion rank. -/
  named_gt_standard : ∀ n s f, S.alias n = some f → isStandardFloat' s = true →
    R.rank f = R.rank s → subrank s < subrank f
  /-- Otherwise, the conversion subrank order is implementation-defined. -/
  otherwise_implDefined : BehaviorClass := .implementationDefined

/-- Greater conversion subrank. -/
def FloatConversionSubrank.greaterSubrank (S : FloatConversionSubrank R E) (t₁ t₂ : Fundamental) : Prop :=
  S.subrank t₂ < S.subrank t₁

/-- Subrank is transitive and irreflexive (it is an order on naturals). -/
theorem FloatConversionSubrank.greaterSubrank_irrefl (S : FloatConversionSubrank R E) (t : Fundamental) :
    ¬S.greaterSubrank t t := fun h => Nat.lt_irrefl _ h

theorem FloatConversionSubrank.greaterSubrank_trans (S : FloatConversionSubrank R E) (t₁ t₂ t₃ : Fundamental)
    (h₁ : S.greaterSubrank t₁ t₂) (h₂ : S.greaterSubrank t₂ t₃) : S.greaterSubrank t₁ t₃ :=
  Nat.lt_trans h₂ h₁

/-- Total order among types of equal rank: for any two floating-point types of
equal rank, exactly one of "greater subrank", "lesser subrank", "same type"
holds. -/
theorem FloatConversionSubrank.trichotomy (S : FloatConversionSubrank R E) (t₁ t₂ : Fundamental)
    (h₁ : t₁.isFloatingPoint = true) (h₂ : t₂.isFloatingPoint = true) (hr : R.rank t₁ = R.rank t₂) :
    S.greaterSubrank t₁ t₂ ∨ S.greaterSubrank t₂ t₁ ∨ t₁ = t₂ := by
  unfold FloatConversionSubrank.greaterSubrank
  rcases S.total_on_equal_rank t₁ t₂ h₁ h₂ hr with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

/-- The named types have greater subrank than any standard type of equal
rank. -/
theorem FloatConversionSubrank.named_types_gt_standard (S : FloatConversionSubrank R E)
    (n : NamedFormat) (f : Fundamental) (hf : E.alias n = some f) (s : Fundamental)
    (hs : isStandardFloat' s = true) (hr : R.rank f = R.rank s) : S.greaterSubrank f s :=
  S.named_gt_standard n s f hf hs hr

/-- [conv.rank]/4 (note): the floating-point conversion rank and subrank are
used in the definition of the usual arithmetic conversions
([expr.arith.conv]). The usual arithmetic conversions pick, for two
floating-point operands of equal rank, the operand type with greater subrank;
this is the property of rank and subrank that definition relies on. -/
structure UsualArithmeticFloatConversions (R : FloatConversionRank I)
    (S : FloatConversionSubrank R E) where
  /-- The common floating-point type chosen for two operands. -/
  common : Fundamental → Fundamental → Fundamental
  /-- It does not depend on operand order. -/
  common_symm : ∀ t₁ t₂, common t₁ t₂ = common t₂ t₁
  /-- The common type of a type with itself is that type. -/
  common_refl : ∀ t, common t t = t
  /-- For operands of equal rank, the type with greater subrank is chosen. -/
  equal_rank_chooses_greater_subrank : ∀ t₁ t₂, t₁.isFloatingPoint = true → t₂.isFloatingPoint = true →
    R.rank t₁ = R.rank t₂ → S.greaterSubrank t₁ t₂ → common t₁ t₂ = t₁
  /-- Otherwise, the type with greater rank is chosen. -/
  chooses_greater_rank : ∀ t₁ t₂, t₁.isFloatingPoint = true → t₂.isFloatingPoint = true →
    R.greaterRank t₁ t₂ → common t₁ t₂ = t₁

/-- The common type is one of the operands whenever their ranks are comparable
or their subranks are. -/
theorem UsualArithmeticFloatConversions.common_is_operand (U : UsualArithmeticFloatConversions R S)
    (t₁ t₂ : Fundamental) (h₁ : t₁.isFloatingPoint = true) (h₂ : t₂.isFloatingPoint = true) :
    U.common t₁ t₂ = t₁ ∨ U.common t₁ t₂ = t₂ := by
  rcases Nat.lt_trichotomy (R.rank t₁) (R.rank t₂) with h | h | h
  · rw [U.common_symm]; exact Or.inr (U.chooses_greater_rank t₂ t₁ h₂ h₁ h)
  · by_cases hsub : S.greaterSubrank t₁ t₂
    · exact Or.inl (U.equal_rank_chooses_greater_subrank t₁ t₂ h₁ h₂ h hsub)
    · rcases S.trichotomy t₁ t₂ h₁ h₂ h with h' | h' | h'
      · exact absurd h' hsub
      · rw [U.common_symm]; exact Or.inr (U.equal_rank_chooses_greater_subrank t₂ t₁ h₂ h₁ h.symm h')
      · subst h'; exact Or.inl (U.common_refl _)
  · exact Or.inl (U.chooses_greater_rank t₁ t₂ h₁ h₂ h)

end CppStd.Basic.Part04
