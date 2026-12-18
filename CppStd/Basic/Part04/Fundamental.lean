import CppStd.Basic.Part04.TypesGeneral

/-!
# [basic.fundamental] Fundamental types (part 1: integer types)

Signed, unsigned and character types, widths, the two's complement
representation, base-2 representation and underlying types.
-/

namespace CppStd.Basic.Part04

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Standard signed and unsigned integer types ([basic.fundamental]/1–2) -/

/-- [basic.fundamental]/1: the five standard signed integer types, in the order
in which each provides at least as much storage as those preceding it. -/
def standardSignedTypes : List Fundamental :=
  [.signedChar, .short, .int, .long, .longLong]

/-- [basic.fundamental]/2: the standard unsigned integer types, each the
corresponding (but different) type of the signed type at the same position. -/
def standardUnsignedTypes : List Fundamental :=
  [.unsignedChar, .unsignedShort, .unsignedInt, .unsignedLong, .unsignedLongLong]

theorem standardSignedTypes_nodup : standardSignedTypes.Nodup := by decide
theorem standardUnsignedTypes_nodup : standardUnsignedTypes.Nodup := by decide

/-- Explicitly enumerated copies of Core's predicates on fundamental types,
which reduce on every constructor. -/
def isCharacter' : Fundamental → Bool
  | .char | .wcharT | .char8T | .char16T | .char32T => true
  | .void | .nullptrT | .bool | .signedChar | .unsignedChar | .short | .unsignedShort | .int
    | .unsignedInt | .long | .unsignedLong | .longLong | .unsignedLongLong
    | .extSigned _ | .extUnsigned _ | .float | .double | .longDouble | .extFloat _ | .metaInfo => false

def isStandardSigned' : Fundamental → Bool
  | .signedChar | .short | .int | .long | .longLong => true
  | .void | .nullptrT | .bool | .char | .unsignedChar | .char8T | .char16T | .char32T | .wcharT
    | .unsignedShort | .unsignedInt | .unsignedLong | .unsignedLongLong
    | .extSigned _ | .extUnsigned _ | .float | .double | .longDouble | .extFloat _ | .metaInfo => false

def isStandardUnsigned' : Fundamental → Bool
  | .unsignedChar | .unsignedShort | .unsignedInt | .unsignedLong | .unsignedLongLong => true
  | .void | .nullptrT | .bool | .char | .signedChar | .char8T | .char16T | .char32T | .wcharT
    | .short | .int | .long | .longLong | .extSigned _ | .extUnsigned _ | .float | .double
    | .longDouble | .extFloat _ | .metaInfo => false

def isSignedInteger' : Fundamental → Bool
  | .signedChar | .short | .int | .long | .longLong | .extSigned _ => true
  | .void | .nullptrT | .bool | .char | .unsignedChar | .char8T | .char16T | .char32T | .wcharT
    | .unsignedShort | .unsignedInt | .unsignedLong | .unsignedLongLong | .extUnsigned _ | .float
    | .double | .longDouble | .extFloat _ | .metaInfo => false

def isUnsignedInteger' : Fundamental → Bool
  | .unsignedChar | .unsignedShort | .unsignedInt | .unsignedLong | .unsignedLongLong
    | .extUnsigned _ => true
  | .void | .nullptrT | .bool | .char | .signedChar | .char8T | .char16T | .char32T | .wcharT
    | .short | .int | .long | .longLong | .extSigned _ | .float | .double | .longDouble
    | .extFloat _ | .metaInfo => false

def isFloatingPoint' : Fundamental → Bool
  | .float | .double | .longDouble | .extFloat _ => true
  | .void | .nullptrT | .bool | .char | .signedChar | .unsignedChar | .char8T | .char16T | .char32T
    | .wcharT | .short | .unsignedShort | .int | .unsignedInt | .long | .unsignedLong | .longLong
    | .unsignedLongLong | .extSigned _ | .extUnsigned _ | .metaInfo => false

theorem isCharacter'_eq (t : Fundamental) : isCharacter' t = t.isCharacter := by cases t <;> rfl
theorem isStandardSigned'_eq (t : Fundamental) : isStandardSigned' t = t.isStandardSigned := by cases t <;> rfl
theorem isStandardUnsigned'_eq (t : Fundamental) : isStandardUnsigned' t = t.isStandardUnsigned := by cases t <;> rfl
theorem isSignedInteger'_eq (t : Fundamental) : isSignedInteger' t = t.isSignedInteger := by cases t <;> rfl
theorem isUnsignedInteger'_eq (t : Fundamental) : isUnsignedInteger' t = t.isUnsignedInteger := by cases t <;> rfl
theorem isFloatingPoint'_eq (t : Fundamental) : isFloatingPoint' t = t.isFloatingPoint := by cases t <;> rfl

/-- [basic.fundamental]/11: the integral types, enumerated. -/
def isIntegral' : Fundamental → Bool
  | .bool | .char | .wcharT | .char8T | .char16T | .char32T | .signedChar | .unsignedChar
    | .short | .unsignedShort | .int | .unsignedInt | .long | .unsignedLong | .longLong
    | .unsignedLongLong | .extSigned _ | .extUnsigned _ => true
  | .void | .nullptrT | .float | .double | .longDouble | .extFloat _ | .metaInfo => false

theorem isIntegral'_eq (t : Fundamental) : isIntegral' t = t.isIntegral := by cases t <;> rfl
theorem isCharacter_true_iff (t : Fundamental) : t.isCharacter = true ↔ isCharacter' t = true := by
  rw [isCharacter'_eq]
theorem isSignedInteger_true_iff (t : Fundamental) : t.isSignedInteger = true ↔ isSignedInteger' t = true := by
  rw [isSignedInteger'_eq]
theorem isUnsignedInteger_true_iff (t : Fundamental) : t.isUnsignedInteger = true ↔ isUnsignedInteger' t = true := by
  rw [isUnsignedInteger'_eq]

/-- [basic.fundamental]/14: arithmetic types are the integral and the
floating-point types. -/
theorem isArithmetic_eq (t : Fundamental) : t.isArithmetic = ((t == .bool) || isCharacter' t ||
    isStandardSigned' t || isSignedInteger' t || isUnsignedInteger' t || isFloatingPoint' t) := by
  cases t <;> simp [Fundamental.isArithmetic, Fundamental.isIntegral, Fundamental.isCharacter, Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, Fundamental.isFloatingPoint, isCharacter', isStandardSigned', isStandardUnsigned', isSignedInteger', isUnsignedInteger', isFloatingPoint']

theorem mem_standardSignedTypes_iff (t : Fundamental) :
    t ∈ standardSignedTypes ↔ t.isStandardSigned = true := by
  cases t <;> simp [standardSignedTypes, Fundamental.isCharacter, Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, isCharacter', isStandardSigned', isStandardUnsigned', isSignedInteger', isUnsignedInteger']

theorem mem_standardUnsignedTypes_iff (t : Fundamental) :
    t ∈ standardUnsignedTypes ↔ t.isStandardUnsigned = true := by
  cases t <;> simp [standardUnsignedTypes, Fundamental.isCharacter, Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, isCharacter', isStandardSigned', isStandardUnsigned', isSignedInteger', isUnsignedInteger']

/-- The corresponding unsigned type of a standard signed type is standard,
and conversely. -/
theorem toUnsigned_mem (t : Fundamental) (h : t.isStandardSigned = true) :
    Fundamental.toUnsigned t ∈ standardUnsignedTypes := by
  rw [mem_standardUnsignedTypes_iff]
  cases t <;> simp_all [Fundamental.toUnsigned, Fundamental.isCharacter, Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, isCharacter', isStandardSigned', isStandardUnsigned', isSignedInteger', isUnsignedInteger']

theorem toSigned_mem (t : Fundamental) (h : t.isStandardUnsigned = true) :
    Fundamental.toSigned t ∈ standardSignedTypes := by
  rw [mem_standardSignedTypes_iff]
  cases t <;> simp_all [Fundamental.toSigned, Fundamental.isCharacter, Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, isCharacter', isStandardSigned', isStandardUnsigned', isSignedInteger', isUnsignedInteger']

/-- [basic.fundamental]/1–2: the standard and extended signed integer types are
collectively the signed integer types; likewise for unsigned. -/
theorem isSignedInteger_iff (t : Fundamental) :
    t.isSignedInteger = true ↔ t ∈ standardSignedTypes ∨ ∃ i, t = .extSigned i := by
  cases t <;> simp [standardSignedTypes, Fundamental.isCharacter, Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, isCharacter', isStandardSigned', isStandardUnsigned', isSignedInteger', isUnsignedInteger']

theorem isUnsignedInteger_iff (t : Fundamental) :
    t.isUnsignedInteger = true ↔ t ∈ standardUnsignedTypes ∨ ∃ i, t = .extUnsigned i := by
  cases t <;> simp [standardUnsignedTypes, Fundamental.isCharacter, Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, isCharacter', isStandardSigned', isStandardUnsigned', isSignedInteger', isUnsignedInteger']

/-- The corresponding unsigned type of a signed integer type is a different
type ([basic.fundamental]/2). -/
theorem toUnsigned_ne (t : Fundamental) (h : t.isSignedInteger = true) :
    Fundamental.toUnsigned t ≠ t := by
  cases t <;> simp_all [Fundamental.toUnsigned, Fundamental.isCharacter, Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, isCharacter', isStandardSigned', isStandardUnsigned', isSignedInteger', isUnsignedInteger']

/-- Each standard signed type provides at least as much storage as those
preceding it in the list ([basic.fundamental]/1): widths are non-decreasing
along the list, and never below the minimum width of Table
[basic.fundamental.width]. -/
theorem widths_nondecreasing (I : Implementation) :
    I.width .signedChar ≤ I.width .short ∧ I.width .short ≤ I.width .int ∧
      I.width .int ≤ I.width .long ∧ I.width .long ≤ I.width .longLong :=
  I.width_mono

/-- Table [basic.fundamental.width]: minimum width of each standard signed
integer type. -/
def minimumWidth : List (Fundamental × Nat) :=
  [(.signedChar, 8), (.short, 16), (.int, 16), (.long, 32), (.longLong, 64)]

/-- The width of each standard signed integer type shall not be less than the
value in Table [basic.fundamental.width]. -/
theorem width_ge_minimumWidth (I : Implementation) :
    ∀ p ∈ minimumWidth, p.2 ≤ I.width p.1 := by
  simp [minimumWidth, I.width_schar, I.width_short, I.width_int, I.width_long, I.width_llong]

/-- The table lists each standard signed integer type exactly once. -/
theorem minimumWidth_dom : (minimumWidth.map Prod.fst) = standardSignedTypes := by decide

/-- An unsigned integer type has the same width as the corresponding signed
integer type ([basic.fundamental]/2). -/
theorem width_toUnsigned (I : Implementation) (t : Fundamental) :
    I.width (Fundamental.toUnsigned t) = I.width t := I.width_unsigned t

/-! ### Representable values and arithmetic -/

/-- [basic.fundamental]/1: the range of representable values of a signed
integer type is `-2^(N-1)` to `2^(N-1) - 1` (inclusive), `N` the width. -/
theorem representable_signed (I : Implementation) (t : Fundamental)
    (htb : t ≠ .bool) (h : I.isSigned t = true) (v : Int) :
    I.representable t v ↔ -(2 ^ (I.width t - 1) : Int) ≤ v ∧ v < 2 ^ (I.width t - 1) := by
  rw [Implementation.representable, if_neg htb, if_pos h]

/-- [basic.fundamental]/2: the range of representable values of an unsigned
integer type is `0` to `2^N - 1` (inclusive). -/
theorem representable_unsigned (I : Implementation) (t : Fundamental)
    (htb : t ≠ .bool) (h : I.isSigned t = false) (v : Int) :
    I.representable t v ↔ 0 ≤ v ∧ v < 2 ^ I.width t := by
  rw [Implementation.representable, if_neg htb, h]
  rfl

/-- Unsigned arithmetic is performed modulo `2^N` ([basic.fundamental]/2). -/
def addMod (N : Nat) (a b : Nat) : Nat := (a + b) % 2 ^ N

theorem addMod_lt (N : Nat) (a b : Nat) : addMod N a b < 2 ^ N :=
  Nat.mod_lt _ (Nat.two_pow_pos N)

theorem addMod_nonneg (N : Nat) (a b : Nat) : (0 : Int) ≤ addMod N a b := by omega

/-- Unsigned arithmetic does not overflow: the result always lies in the
range of representable values. -/
theorem addMod_representable (I : Implementation) (t : Fundamental)
    (htb : t ≠ .bool) (h : I.isSigned t = false) (a b : Nat) : I.representable t (addMod (I.width t) a b) := by
  rw [representable_unsigned I t htb h]
  exact ⟨by omega, Int.ofNat_lt.mpr (addMod_lt _ _ _)⟩

/-- Signed arithmetic: the result is the mathematical sum when it is
representable; overflow yields undefined behavior ([basic.fundamental]/2, note;
[expr.pre]). -/
def signedAddBehavior (I : Implementation) (t : Fundamental) (a b : Int) : BehaviorClass :=
  if I.representable t (a + b) then .defined else .undefined

def signedAdd (I : Implementation) (t : Fundamental) (a b : Int) : Option Int :=
  if I.representable t (a + b) then some (a + b) else none

theorem signedAdd_overflow_undefined (I : Implementation) (t : Fundamental) (a b : Int)
    (h : signedAdd I t a b = none) : signedAddBehavior I t a b = .undefined := by
  simp only [signedAdd] at h
  simp only [signedAddBehavior]
  split at h
  · exact absurd h (by simp)
  · simp [*]

/-- No overflow when the result is representable. -/
theorem signedAdd_of_representable (I : Implementation) (t : Fundamental) (a b : Int)
    (h : I.representable t (a + b)) : signedAdd I t a b = some (a + b) := by
  simp only [signedAdd, h, if_true]

theorem signedAddBehavior_defined (I : Implementation) (t : Fundamental) (a b : Int)
    (h : I.representable t (a + b)) : signedAddBehavior I t a b = .defined := by
  simp only [signedAddBehavior, h, if_true]

/-- Unsigned arithmetic does not overflow: the modular sum of any two values
is representable, so the behavior is defined. -/
theorem unsignedAddModBehavior (I : Implementation) (t : Fundamental)
    (htb : t ≠ .bool) (h : I.isSigned t = false) (a b : Nat) :
    signedAddBehavior I t (addMod (I.width t) a b) 0 = .defined :=
  signedAddBehavior_defined I t _ _ (addMod_representable I t htb h a b)

/-! ## Two's complement representation ([basic.fundamental]/3) -/

/-- `2^N` as an integer; definitionally equal to the `Int` power. -/
def twoPow (N : Nat) : Int := ((2 ^ N : Nat) : Int)

theorem twoPow_pos (N : Nat) : 0 < twoPow N := by
  have := Nat.two_pow_pos N
  exact Int.ofNat_lt.mpr this

theorem twoPow_eq (N : Nat) : twoPow N = 2 ^ N := rfl

theorem twoPow_succ (m : Nat) : twoPow (m + 1) = 2 * twoPow m := by
  simp only [twoPow, Nat.pow_succ, Int.natCast_mul]
  omega

/-- The unsigned value congruent to a signed value modulo `2^N`. -/
def unsignedOf (N : Nat) (x : Int) : Nat := Int.toNat (x % twoPow N)

theorem unsignedOf_lt (N : Nat) (x : Int) : unsignedOf N x < 2 ^ N := by
  have hne : twoPow N ≠ 0 := by
    exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos N))
  rw [unsignedOf, Int.toNat_lt (Int.emod_nonneg x hne)]
  exact Int.emod_lt_of_pos x (twoPow_pos N)

theorem unsignedOf_congruent (N : Nat) (x : Int) : (unsignedOf N x : Int) = x % twoPow N :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by
    exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos N))))

/-- Example of [basic.fundamental]/3: the value `-1` of a signed integer type
has the same representation as the largest value of the corresponding unsigned
type. -/
theorem unsignedOf_neg_one (N : Nat) (h : 0 < N) : unsignedOf N (-1) = 2 ^ N - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hm : (1 : Int) < twoPow (m + 1) := by
    rw [twoPow_succ]
    have := twoPow_pos m
    omega
  simp only [unsignedOf, Int.neg_emod_eq_sub_emod, Int.sub_zero]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rw [Int.toNat_sub'' (by omega) (by omega)]
  simp only [twoPow, Int.toNat_natCast, Int.toNat_one]

/-- [basic.fundamental]/3: an unsigned integer type has the same object
representation, value representation and alignment requirements as the
corresponding signed integer type. -/
structure SignedUnsignedLayout (I : Implementation) extends TypeLayout where
  /-- Same object representation (size in bytes). -/
  same_size : ∀ t, t.isSignedInteger = true → sizeOf (.fundamental (Fundamental.toUnsigned t)) = sizeOf (.fundamental t)
  /-- Same value representation (set of value bits). -/
  same_valueBits : ∀ t, t.isSignedInteger = true →
    ∀ p, isValueBit (.fundamental (Fundamental.toUnsigned t)) p = isValueBit (.fundamental t) p
  /-- Same alignment requirements ([basic.align]). -/
  same_align : ∀ t, t.isSignedInteger = true →
    alignOf (.fundamental (Fundamental.toUnsigned t)) = alignOf (.fundamental t)

/-! ### Base-2 representation ([basic.fundamental]/5) -/

/-- The base-2 representation of a natural number with `N` coefficients:
`x = x₀·2⁰ + x₁·2¹ + … + x_{N-1}·2^{N-1}`, least significant first. -/
def base2 : Nat → Nat → List Bool
  | 0, _ => []
  | N + 1, x => (x % 2 == 1) :: base2 N (x / 2)

/-- The value of a list of coefficients, least significant first. -/
def valueOf : List Bool → Nat
  | [] => 0
  | b :: r => (if b then 1 else 0) + 2 * valueOf r

theorem base2_length : ∀ N x, (base2 N x).length = N := by
  intro N
  induction N with
  | zero => intro x; rfl
  | succ N ih => intro x; simp [base2, ih]

theorem split_mod (x m : Nat) (hm : 0 < m) : x % (2 * m) = x % 2 + 2 * ((x / 2) % m) := by
  have h1 := Nat.div_add_mod x 2
  have h2 := Nat.div_add_mod (x / 2) m
  rw [Nat.mod_eq_sub_mul_div, Nat.mod_eq_sub_mul_div, ← Nat.div_div_eq_div_mul, Nat.mul_assoc]
  omega

/-- The coefficients of the base-2 representation of `x` with `N` bits denote
`x` modulo `2^N`; for `x < 2^N` they denote `x`. -/
theorem valueOf_base2 : ∀ N x, valueOf (base2 N x) = x % 2 ^ N := by
  intro N
  induction N with
  | zero => intro x; simp [base2, valueOf, Nat.mod_one]
  | succ N ih =>
      intro x
      simp only [base2, valueOf, ih, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ N) 2, split_mod x (2 ^ N) (Nat.two_pow_pos N)]
      by_cases h : x % 2 = 1 <;> simp [h] <;> omega

theorem valueOf_bound : ∀ l : List Bool, valueOf l < 2 ^ l.length := by
  intro l
  induction l with
  | nil => simp [valueOf]
  | cons b r ih => cases b <;> simp [valueOf, List.length_cons, Nat.pow_succ] <;> omega

theorem valueOf_injective : ∀ {l₁ l₂ : List Bool}, valueOf l₁ = valueOf l₂ → l₁.length = l₂.length → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ h hl; cases l₂ with | nil => rfl | cons b r => simp [valueOf] at hl
  | cons b₁ r₁ ih =>
      intro l₂ h hl
      cases l₂ with
      | nil => simp [valueOf] at hl
      | cons b₂ r₂ =>
          simp only [valueOf, List.length_cons] at h hl
          have hb : b₁ = b₂ := by
            cases b₁ <;> cases b₂ <;> simp_all <;> omega
          cases hb
          have : valueOf r₁ = valueOf r₂ := by omega
          exact congrArg _ (ih this (by omega))

/-- [basic.fundamental]/5: each value `x` of an unsigned integer type with
width `N` has a unique representation `x = x₀2⁰ + … + x_{N-1}2^{N-1}`. -/
theorem base2_injective (N x y : Nat) (hx : x < 2 ^ N) (hy : y < 2 ^ N) :
    base2 N x = base2 N y ↔ x = y := by
  have e1 : valueOf (base2 N x) = x := by rw [valueOf_base2, Nat.mod_eq_of_lt hx]
  have e2 : valueOf (base2 N y) = y := by rw [valueOf_base2, Nat.mod_eq_of_lt hy]
  constructor
  · intro h
    have hv : valueOf (base2 N x) = valueOf (base2 N y) := congrArg valueOf h
    rw [e1] at hv
    rw [e2] at hv
    exact hv
  · intro h; rw [h]

/-- The representation exists and denotes the value. -/
theorem base2_value (N x : Nat) (hx : x < 2 ^ N) : valueOf (base2 N x) = x := by
  rw [valueOf_base2, Nat.mod_eq_of_lt hx]

/-- Every coefficient vector of length `N` is the base-2 representation of a
value below `2^N`. -/
theorem base2_valueOf (l : List Bool) : base2 l.length (valueOf l) = l := by
  have h := valueOf_bound l
  refine valueOf_injective (l₁ := base2 l.length (valueOf l)) ?_ (by rw [base2_length])
  rw [base2_value l.length (valueOf l) h]

/-- The base-2 representation of zero is all zero coefficients. -/
theorem base2_zero (N : Nat) : base2 N 0 = List.replicate N false := by
  induction N with
  | zero => rfl
  | succ N ih => simp [base2, ih, List.replicate_succ]

/-- The base-2 representation of the largest value is all one coefficients. -/
theorem base2_max (N : Nat) : base2 N (2 ^ N - 1) = List.replicate N true := by
  induction N with
  | zero => rfl
  | succ N ih =>
      simp only [base2, List.replicate_succ, ih, List.cons.injEq, and_true]
      have hp := Nat.two_pow_pos N
      have e1 : (2 ^ (N + 1) - 1) % 2 = 1 := by
        rw [Nat.pow_succ]; omega
      have e2 : (2 ^ (N + 1) - 1) / 2 = 2 ^ N - 1 := by
        rw [Nat.pow_succ]; omega
      rw [e1, e2]
      simp [ih]

/-- [basic.fundamental]/5: the base-2 representation of a value of signed
integer type is the base-2 representation of the congruent value of the
corresponding unsigned integer type. -/
def signedBase2 (I : Implementation) (t : Fundamental) (x : Int) : List Bool :=
  base2 (I.width t) (unsignedOf (I.width t) x)

/-- Hence `-1` is represented by all ones. -/
theorem signedBase2_neg_one (I : Implementation) (t : Fundamental) (h : 0 < I.width t) :
    signedBase2 I t (-1) = List.replicate (I.width t) true := by
  rw [signedBase2, unsignedOf_neg_one _ h, base2_max]

/-- [basic.fundamental]/5: the standard signed and standard unsigned integer
types are collectively the standard integer types; extended signed and extended
unsigned integer types are the extended integer types. -/
def standardIntegerTypes : List Fundamental := standardSignedTypes ++ standardUnsignedTypes

theorem isStandardInteger (t : Fundamental) : t ∈ standardIntegerTypes ↔
    t.isStandardSigned = true ∨ t.isStandardUnsigned = true := by
  simp [standardIntegerTypes, or_comm, mem_standardSignedTypes_iff, mem_standardUnsignedTypes_iff]

/-- [basic.fundamental]/5 (and /1–2): the extended integer types. -/
def isExtendedIntegerType (t : Fundamental) : Bool :=
  match t with
  | .extSigned _ | .extUnsigned _ => true
  | _ => false

/-! ## Underlying types ([basic.fundamental]/6–10) -/

/-- [basic.fundamental]/6: a fundamental type specified to have a signed or
unsigned integer type as its underlying type has the same object representation,
value representation, alignment requirements and range of representable values
as the underlying type, and each value has the same representation in both
types. -/
structure UnderlyingTypes (I : Implementation) extends SignedUnsignedLayout I where
  /-- The underlying type of each fundamental type that is specified to have
  one; `none` otherwise. -/
  underlying : Fundamental → Option Fundamental
  underlying_isInteger : ∀ t u, underlying t = some u → (u.isSignedInteger = true ∨ u.isUnsignedInteger = true)
  /-- Same object representation. -/
  underlying_size : ∀ t u, underlying t = some u → sizeOf (.fundamental t) = sizeOf (.fundamental u)
  /-- Same value representation. -/
  underlying_valueBits : ∀ t u, underlying t = some u →
    ∀ p, isValueBit (.fundamental t) p = isValueBit (.fundamental u) p
  /-- Same alignment requirements. -/
  underlying_align : ∀ t u, underlying t = some u → alignOf (.fundamental t) = alignOf (.fundamental u)
  /-- Same range of representable values. -/
  same_range : ∀ t u, underlying t = some u → ∀ v, I.representable t v ↔ I.representable u v
  /-- Each value has the same representation in both types: the base-2
  representations agree. -/
  same_bits : ∀ t u, underlying t = some u → ∀ v, signedBase2 I t v = signedBase2 I u v

namespace UnderlyingTypes

/-- [basic.fundamental]/7: `char` is a distinct type that has an
implementation-defined choice of `signed char` or `unsigned char` as its
underlying type. -/
def charUnderlying (U : UnderlyingTypes I) : Fundamental :=
  match U.underlying .char with
  | some u => u
  | none => .signedChar

/-- The implementation-defined choice of the underlying type of `char`. -/
def charIsSignedChar (U : UnderlyingTypes I) : Bool := U.charUnderlying = .signedChar

end UnderlyingTypes

/-- [basic.fundamental]/7–9: the underlying types of `char`, `wchar_t`,
`char8_t`, `char16_t` and `char32_t`, and of `bool` ([basic.fundamental]/10),
as implementation choices constrained by the draft. -/
structure CharacterTypes (I : Implementation) (U : UnderlyingTypes I) where
  /-- `char` has `signed char` or `unsigned char` as its underlying type. -/
  char : U.underlying .char = some U.charUnderlying ∧
    (U.charUnderlying = .signedChar ∨ U.charUnderlying = .unsignedChar)
  /-- `wchar_t` has a signed or unsigned integer type as its underlying type. -/
  wchar : ∃ u, (u.isSignedInteger = true ∨ u.isUnsignedInteger = true) ∧ U.underlying .wcharT = some u
  /-- `char8_t` has underlying type `unsigned char`. -/
  char8 : U.underlying .char8T = some .unsignedChar
  /-- `char16_t` has underlying type `std::uint_least16_t` ([cstdint]): an
  unsigned integer type of width at least 16. -/
  char16 : ∃ u, u.isUnsignedInteger = true ∧ 16 ≤ I.width u ∧ U.underlying .char16T = some u
  /-- `char32_t` has underlying type `std::uint_least32_t`. -/
  char32 : ∃ u, u.isUnsignedInteger = true ∧ 32 ≤ I.width u ∧ U.underlying .char32T = some u
  /-- `bool` has an implementation-defined unsigned integer type as its
  underlying type. -/
  bool : ∃ u, u.isUnsignedInteger = true ∧ U.underlying .bool = some u

/-- [basic.fundamental]/7: the ordinary character types. -/
def ordinaryCharacterTypes : List Fundamental := [.char, .signedChar, .unsignedChar]

/-- [basic.fundamental]/7: the narrow character types: the ordinary character
types and `char8_t`. -/
def narrowCharacterTypes : List Fundamental := ordinaryCharacterTypes ++ [.char8T]

/-- [basic.fundamental]/11: the character types. -/
def characterTypes : List Fundamental := [.char, .wcharT, .char8T, .char16T, .char32T]

theorem characterTypes_isCharacter (t : Fundamental) : t ∈ characterTypes ↔ t.isCharacter = true := by
  cases t <;> simp [characterTypes, Fundamental.isCharacter, Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, isCharacter', isStandardSigned', isStandardUnsigned', isSignedInteger', isUnsignedInteger']

/-- [basic.fundamental]/7: for narrow character types, each possible bit
pattern of the object representation represents a distinct value: there are no
padding bits, so `valueOf` of the object representation injects into values. -/
structure NarrowCharacterRepr (L : TypeLayout) (I : Implementation) (U : UnderlyingTypes I)
    extends CharacterTypes I U where
  /-- A narrow character type has no padding bits: every bit of its object
  representation is a value bit. -/
  no_padding : ∀ t ∈ narrowCharacterTypes, ∀ p, L.isValueBit (.fundamental t) p = true ↔
    ∃ n, L.sizeOf (.fundamental t) = some n ∧ p.byte < n ∧ p.bit < L.bitsPerByte
  /-- Each possible bit pattern of the object representation of a narrow
  character type represents a distinct value: the value is `valueOf` of the
  bits, which is injective on patterns of equal length. -/
  pattern_value : ∀ t ∈ narrowCharacterTypes, ∀ pat : List Bool,
    pat.length = L.bitsPerByte * (L.sizeOf (.fundamental t)).getD 0 →
    ∃ v, I.representable t v ∧ base2 pat.length (unsignedOf pat.length v) = pat

/-- Distinct bit patterns of the object representation of a narrow character
type represent distinct values. -/
theorem NarrowCharacterRepr.distinct_patterns (L : TypeLayout) (I : Implementation)
    (U : UnderlyingTypes I) (N : NarrowCharacterRepr L I U) {t : Fundamental}
    (ht : t ∈ narrowCharacterTypes) {pat pat' : List Bool}
    (hl : pat.length = L.bitsPerByte * (L.sizeOf (.fundamental t)).getD 0)
    (hl' : pat'.length = L.bitsPerByte * (L.sizeOf (.fundamental t)).getD 0)
    (h : pat ≠ pat') {v v' : Int}
    (hv : I.representable t v ∧ base2 pat.length (unsignedOf pat.length v) = pat)
    (hv' : I.representable t v' ∧ base2 pat'.length (unsignedOf pat'.length v') = pat') :
    v ≠ v' := by
  intro he
  rw [← he] at hv'
  rw [hl'] at hv'
  rw [hl] at hv
  exact h (hv.2.symm.trans hv'.2)

/-- [basic.fundamental]/11: integral types — the character types, `bool`, the
signed and unsigned integer types, and cv-qualified versions thereof. -/
def integralTypes : List Fundamental :=
  characterTypes ++ [.bool] ++ standardSignedTypes ++ standardUnsignedTypes

/-- Every type listed as an integral type is integral. -/
theorem integralTypes_isIntegral (t : Fundamental) (h : t ∈ integralTypes) : t.isIntegral = true := by
  rw [← isIntegral'_eq]
  cases t <;> simp_all [integralTypes, isIntegral', List.mem_cons, List.mem_singleton,
    characterTypes, standardSignedTypes, standardUnsignedTypes, reduceCtorEq]

/-- Conversely, an integral type is a character type, `bool`, or a signed or
unsigned integer type (the extended integer types included). -/
theorem isIntegral_classify (t : Fundamental) (h : t.isIntegral = true) :
    isCharacter' t = true ∨ t = .bool ∨ isSignedInteger' t = true ∨ isUnsignedInteger' t = true := by
  rw [← isIntegral'_eq] at h
  cases t <;> simp_all [isIntegral', isCharacter', isSignedInteger', isUnsignedInteger']

/-- "A synonym for integral type is integer type" ([basic.fundamental]/11). -/
def isIntegerType (t : Fundamental) : Bool := t.isIntegral

theorem integerType_iff_integralType (t : Fundamental) : t.isIntegral = isIntegerType t := rfl

/-- Enumerations are not integral ([basic.fundamental]/11, note). -/
theorem enum_not_integral (id : EntityId) : (CppType.enum id).isIntegral = false := rfl

/-- [basic.fundamental]/11: if the bits in the value representation of an
object of integer type all have value zero, the object contains the value
`false` if it is of type `bool` and zero otherwise. -/
theorem allZeroBits_is_zero (I : Implementation) (t : Fundamental)
    (htb : t ≠ .bool) (v : Int) (hN : 0 < I.width t)
    (hr : I.representable t v)
    (h : signedBase2 I t v = List.replicate (I.width t) false) : v = 0 := by
  rw [signedBase2, ← base2_zero] at h
  rw [base2_injective _ _ 0 (unsignedOf_lt _ v) (Nat.two_pow_pos _)] at h
  have hz : v % twoPow (I.width t) = 0 := by
    rw [← unsignedOf_congruent, h]
    rfl
  have hpow : twoPow (I.width t) = 2 * ((2 ^ (I.width t - 1) : Nat) : Int) := by
    simp only [twoPow]
    rw [show I.width t = (I.width t - 1) + 1 from by omega, Nat.pow_succ]
    push_cast
    omega
  rw [Implementation.representable, if_neg htb] at hr
  split at hr
  · have hr' : -(2 ^ (I.width t - 1)) ≤ v ∧ v < 2 ^ (I.width t - 1) := hr
    have hp2 : ((2 ^ (I.width t - 1) : Nat) : Int) = (2 : Int) ^ (I.width t - 1) := Int.natCast_pow _ _
    have hA : (0 : Int) < 2 ^ (I.width t - 1) := hp2 ▸ Int.ofNat_lt.mpr (Nat.two_pow_pos _)
    by_cases hv0 : v < 0
    · have e1 : v % twoPow (I.width t) = v + twoPow (I.width t) := by
        rw [← Int.add_emod_right]
        apply Int.emod_eq_of_lt
        · rw [hpow]; omega
        · rw [hpow]; omega
      rw [hz] at e1
      omega
    · rw [Int.emod_eq_of_lt (by omega) (by rw [hpow]; omega)] at hz
      omega
  · have hr' : (0 : Int) ≤ v ∧ v < twoPow (I.width t) := hr
    have hm : (0 : Int) < twoPow (I.width t) := twoPow_pos _
    rw [Int.emod_eq_of_lt hr'.1 hr'.2] at hz
    omega

/-- For `bool`, the zero value representation is the value `false`
([basic.fundamental]/11); `bool` holds exactly the values 0 and 1
([basic.fundamental]/10). -/
theorem bool_values (I : Implementation) (v : Int) : I.representable .bool v ↔ v = 0 ∨ v = 1 := by
  simp [Implementation.representable]

/-! ## Floating-point types, `void`, `std::nullptr_t` and `std::meta::info`
([basic.fundamental]/12–19) -/

/-- [basic.fundamental]/12: the three distinct standard floating-point types. -/
def standardFloatTypes : List Fundamental := [.float, .double, .longDouble]

/-- They are pairwise distinct. -/
theorem standardFloatTypes_distinct : standardFloatTypes.Pairwise (· ≠ ·) := by
  simp [standardFloatTypes]

/-- The standard floating-point types are floating-point types. -/
theorem standardFloatTypes_isFloatingPoint (t : Fundamental) (h : t ∈ standardFloatTypes) :
    t.isFloatingPoint = true := by
  rw [← isFloatingPoint'_eq]; cases t <;> simp_all [standardFloatTypes, isFloatingPoint']

/-- The extended floating-point types are the `extFloat` types; the standard
and extended floating-point types are collectively the floating-point types. -/
theorem isFloatingPoint_iff (t : Fundamental) :
    t.isFloatingPoint = true ↔ t ∈ standardFloatTypes ∨ ∃ i, t = .extFloat i := by
  rw [← isFloatingPoint'_eq]
  cases t <;> simp [standardFloatTypes, isFloatingPoint']

/-- Additional implementation-specific types representing floating-point values
that are not defined to be extended floating-point types are not
floating-point types ([basic.fundamental]/12). -/
theorem other_types_not_floatingPoint (id : EntityId) : (CppType.enum id).isFloatingPoint = false := rfl

/-- A finite floating-point value: a sign, a significand and an exponent. -/
structure FloatValue where
  /-- The value is negative. -/
  negative : Bool
  /-- Significand. -/
  significand : Nat
  /-- Exponent. -/
  exponent : Int
  deriving Repr, DecidableEq, Inhabited

/-- An abstract floating-point value; the infinities and NaNs are separate. -/
inductive FPValue where
  /-- A finite value. -/
  | finite (v : FloatValue)
  /-- Negative infinity. -/
  | negInf
  /-- Positive infinity. -/
  | posInf
  /-- Not a number. -/
  | nan
  deriving Repr, DecidableEq, Inhabited

/-- An ordering of finite floating-point values, owned by ISO/IEC 60559. -/
structure FloatOrder where
  /-- `a ≤ b` for finite values. -/
  le : FloatValue → FloatValue → Prop
  /-- Reflexive. -/
  le_refl : ∀ a, le a a
  /-- Antisymmetric. -/
  le_antisymm : ∀ a b, le a b → le b a → a = b
  /-- Transitive. -/
  le_trans : ∀ a b c, le a b → le b c → le a c
  /-- Total. -/
  le_total : ∀ a b, le a b ∨ le b a

/-- [basic.fundamental]/12: `double` provides at least as much precision as
`float`, and `long double` at least as much as `double`; the set of values of
`float` is a subset of the set of values of `double`, which is a subset of the
set of values of `long double`. Except as specified in [basic.extended.fp],
the object and value representations and accuracy of operations of
floating-point types are implementation-defined. -/
structure FloatValueSets where
  /-- The set of values of each floating-point type. -/
  values : Fundamental → FPValue → Prop
  /-- The precision (number of significant bits) of each floating-point type. -/
  precision : Fundamental → Nat
  /-- `double` provides at least as much precision as `float`. -/
  double_ge_float : precision .double ≥ precision .float
  /-- `long double` provides at least as much precision as `double`. -/
  longDouble_ge_double : precision .longDouble ≥ precision .double
  /-- The values of `float` are values of `double`. -/
  float_subset_double : ∀ v, values .float v → values .double v
  /-- The values of `double` are values of `long double`. -/
  double_subset_longDouble : ∀ v, values .double v → values .longDouble v
  /-- Representation and accuracy of operations are implementation-defined. -/
  representation_implDefined : BehaviorClass := .implementationDefined

/-- The values of `float` are values of `long double`. -/
theorem FloatValueSets.float_subset_longDouble (F : FloatValueSets) (v : FPValue) :
    F.values .float v → F.values .longDouble v :=
  fun h => F.double_subset_longDouble v (F.float_subset_double v h)

/-- Precision is non-decreasing along the standard floating-point types. -/
theorem FloatValueSets.longDouble_ge_float (F : FloatValueSets) : F.precision .longDouble ≥ F.precision .float :=
  Nat.le_trans F.double_ge_float F.longDouble_ge_double

/-- [basic.fundamental]/13: the minimum range of representable values of a
floating-point type runs from the most negative finite value representable in
the type through the most positive finite value representable in it; if an
infinity is representable the range extends to all real numbers of that sign. -/
structure FloatRange (F : FloatValueSets) (O : FloatOrder) where
  /-- The most negative finite value representable in a floating-point type. -/
  lowest : Fundamental → FloatValue
  /-- The most positive finite value representable in a floating-point type. -/
  highest : Fundamental → FloatValue
  /-- Both bounds are representable finite values of the type. -/
  bounds_representable : ∀ t, t.isFloatingPoint = true →
    F.values t (.finite (lowest t)) ∧ F.values t (.finite (highest t))
  /-- Every finite value of the type lies within the bounds. -/
  finite_in_range : ∀ t v, t.isFloatingPoint = true → F.values t (.finite v) →
    O.le (lowest t) v ∧ O.le v (highest t)
  /-- Whether negative infinity is representable in a type. -/
  negInf : Fundamental → Bool
  /-- Whether positive infinity is representable in a type. -/
  posInf : Fundamental → Bool
  /-- If an infinity is representable, it is a value of the type. -/
  inf_values : ∀ t, negInf t = true → F.values t .negInf
  posInf_values : ∀ t, posInf t = true → F.values t .posInf
  /-- Infinities are not finite values, so they are not subject to the bounds. -/
  inf_not_finite : ∀ t, negInf t = true → ¬F.values t (.finite (lowest t)) ∨ F.values t .negInf

/-- [basic.fundamental]/15: a type `cv void` is an incomplete type that cannot
be completed; such a type has an empty set of values. -/
theorem void_incomplete (ctx : TypeContext) (c : CV) :
    isIncompleteType ctx (.mk c (.fundamental .void)) = true := rfl

/-- [basic.types.general]/7: `void` is never an object type. -/
theorem void_not_objectType' (c : CV) : CppType.isObjectType (.fundamental .void) = false := rfl

/-- `void` has an empty set of values ([basic.fundamental]/15): no bit of the
object representation of `void` is a value bit, since `void` has no object
representation. -/
def VoidNoValueBits (L : TypeLayout) : Prop := ∀ p, L.isValueBit (.fundamental .void) p = false

/-- Any layout in which `void` has no size (as every `ContextLayout` requires,
[basic.types.general]/4) gives `void` no value bits. -/
theorem void_no_value_bits (L : TypeLayout) (h : L.sizeOf (.fundamental .void) = none) :
    VoidNoValueBits L := by
  intro p
  cases hb : L.isValueBit (.fundamental .void) p with
  | true =>
      obtain ⟨n, hn, _, _⟩ := L.isValueBit_mem _ p hb
      rw [h] at hn
      cases hn
  | false => rfl

/-- `void` cannot be completed in any context, so it has no value bits in any
context layout. -/
theorem void_no_value_bits_context (ctx : TypeContext) (L : ContextLayout ctx) :
    VoidNoValueBits L.toTypeLayout :=
  void_no_value_bits L.toTypeLayout (ContextLayout.void_size_unknown L)

/-- [basic.fundamental]/16: the types denoted by `cv std::nullptr_t` are
distinct types. -/
theorem cv_nullptrT_distinct (c₁ c₂ : CV) (h : c₁ ≠ c₂) :
    (QualType.mk c₁ (.fundamental .nullptrT)) ≠ QualType.mk c₂ (.fundamental .nullptrT) := by
  intro he; exact h (QualType.mk.injEq .. |>.mp he).1

/-- The only value of type `std::nullptr_t` is the null pointer constant. -/
inductive NullptrValue where
  /-- The null pointer constant. -/
  | null
  deriving Repr, DecidableEq, Inhabited

/-- A prvalue of type `std::nullptr_t` is a null pointer constant
([basic.fundamental]/16); such values participate in the pointer and
pointer-to-member conversions ([conv.ptr], [conv.mem]). -/
theorem nullptrValue_unique (v : NullptrValue) : v = .null := by cases v; rfl

/-- [basic.fundamental]/17: a value of type `std::meta::info` is called a
reflection; there exists a unique null reflection; every other reflection is a
representation of some entity, direct base class relationship, or
non-static data member ([meta.define.static]). -/
inductive ReflectionTarget where
  /-- The null reflection. -/
  | null
  /-- Represents an entity ([intro.entity]). -/
  | entity (id : EntityId)
  /-- Represents a direct base class relationship ([class.derived]). -/
  | directBase (id : EntityId)
  /-- Represents a non-static data member ([class.mem]). -/
  | dataMember (id : EntityId)
  /-- Some other construct ([basic.fundamental]/18). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- Facts about reflections ([meta.define.static]). -/
structure MetaInfoFacts where
  /-- What each reflection represents. -/
  represents : Unit → ReflectionTarget := fun _ => .null
  /-- Exactly one value is the null reflection. -/
  null_unique : ∀ a b, represents a = .null → represents b = .null → a = b
  /-- Every other reflection represents an entity, a direct base relationship
  or a non-static data member. -/
  other_represents : ∀ a, represents a ≠ .null →
    (∃ id, represents a = .entity id) ∨ (∃ id, represents a = .directBase id) ∨
      (∃ id, represents a = .dataMember id)

/-- [basic.fundamental]/18 (Recommended): implementations should not represent
other constructs specified in the document (such as `using-declarators`,
template parameter objects, or structured bindings) as reflections. -/
def RecommendedReflectionRepr (represents : Unit → ReflectionTarget) : Prop :=
  ∀ a, represents a ≠ .other

/-- [basic.fundamental]/19: the types described in this subclause are called
fundamental types: exactly the `fundamental` constructor of `CppType`. -/
def isFundamentalType : CppType → Bool
  | .fundamental _ => true
  | _ => false

/-- Fundamental types are exactly the applications of `CppType.fundamental`. -/
theorem isFundamentalType_iff (t : CppType) : isFundamentalType t = true ↔ ∃ f, t = .fundamental f := by
  cases t <;> simp [isFundamentalType]

/-- A compound type: any type that is not fundamental ([basic.compound]/1). -/
def isCompound : CppType → Bool
  | .fundamental _ => false
  | _ => true

/-- A type is fundamental or compound, exclusively. -/
theorem fundamental_xor_compound (t : CppType) : isFundamentalType t = !isCompound t := by
  cases t <;> simp [isFundamentalType, isCompound]

/-- Compound types are not fundamental. -/
theorem compound_not_fundamental (t : CppType) (h : isCompound t = true) : isFundamentalType t = false := by
  cases t <;> simp_all [isCompound, isFundamentalType]

