import CppStd.Expressions.Part01.DecEq

/-!
# Parameters owned by other subclauses

Quantities that [expr] uses but that are defined elsewhere in the draft:
integer and floating-point conversion ranks ([conv.rank]), underlying types of
the character types ([basic.fundamental]), class relationships
([class.derived], [class.access], [class.member.lookup], [class.mi]) and
value representations ([basic.compound]). Each is an explicit structure whose
fields are the constraints the draft places on it.
-/

namespace CppStd.Expressions.Part01

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false


/-! ## Integer conversion rank ([conv.rank]/1) -/

/-- [conv.rank]/1: integer conversion rank of every integer type, as a total
function, together with the properties the draft states for it. -/
structure IntRanks (I : Implementation) where
  rank : Fundamental → Nat
  /-- Underlying type of each character type ([basic.fundamental]/7, /9). -/
  underlying : Fundamental → Fundamental
  /-- The rank of any unsigned integer type equals the rank of the
  corresponding signed integer type. -/
  rank_toUnsigned : ∀ t, rank (Fundamental.toUnsigned t) = rank t
  /-- signed char < short < int < long < long long. -/
  lt_schar_short : rank .signedChar < rank .short
  lt_short_int : rank .short < rank .int
  lt_int_long : rank .int < rank .long
  lt_long_llong : rank .long < rank .longLong
  /-- The rank of a signed integer type exceeds that of every signed integer
  type with a smaller width. -/
  rank_width : ∀ t u, t.isSignedInteger → u.isSignedInteger → I.width u < I.width t →
    rank u < rank t
  /-- No two signed integer types have the same rank. -/
  signed_inj : ∀ t u, t.isSignedInteger → u.isSignedInteger → rank t = rank u → t = u
  /-- The rank of `bool` is less than the rank of all other integer types. -/
  bool_least : ∀ t, t.isIntegral → t ≠ .bool → rank .bool < rank t
  /-- The ranks of the character types equal the ranks of their underlying
  types. -/
  rank_char : ∀ t, t.isCharacter → rank t = rank (underlying t)
  /-- `char` has the underlying type `signed char` or `unsigned char`
  ([basic.fundamental]/7). -/
  underlying_char : underlying .char = if I.charIsSigned then .signedChar else .unsignedChar
  /-- `char8_t` has underlying type `unsigned char` ([basic.fundamental]/9). -/
  underlying_char8 : underlying .char8T = .unsignedChar
  /-- The underlying type of every character type is an integer type. -/
  underlying_integral : ∀ t, t.isCharacter → (underlying t).isIntegral

namespace IntRanks

variable {I : Implementation} (R : IntRanks I)

/-- Rank of an integral type, viewed through `Fundamental`. -/
def rankOf (t : Fundamental) : Nat := R.rank t

theorem rank_int_pos : 0 < R.rank .int := by
  have := R.lt_short_int
  omega

theorem lt_bool_int : R.rank .bool < R.rank .int := by
  have := R.bool_least .int (by decide) (by decide)
  exact this

theorem lt_schar_int : R.rank .signedChar < R.rank .int := by
  have := R.lt_schar_short; have := R.lt_short_int; omega

theorem lt_uchar_int : R.rank .unsignedChar < R.rank .int := by
  have h : R.rank .unsignedChar = R.rank .signedChar := by
    have h := R.rank_toUnsigned .signedChar
    simp only [Fundamental.toUnsigned] at h
    exact h
  have h2 := R.lt_schar_int
  omega

theorem lt_char_int : R.rank .char < R.rank .int := by
  rw [R.rank_char .char (by decide), R.underlying_char]
  split
  · exact R.lt_schar_int
  · exact R.lt_uchar_int

theorem lt_int_llong : R.rank .int < R.rank .longLong := by
  have := R.lt_int_long; have := R.lt_long_llong; omega

/-- Rank is a strict order on the standard integer types ([conv.rank]/1). -/
theorem rank_trans {a b c : Fundamental} (h₁ : R.rank a < R.rank b) (h₂ : R.rank b < R.rank c) :
    R.rank a < R.rank c := by omega

end IntRanks

/-! ## Floating-point conversion rank and subrank ([conv.rank]/2) -/

/-- [conv.rank]/2: floating-point conversion rank and subrank of every
floating-point type. -/
structure FPRanks where
  rank : Fundamental → Nat
  subrank : Fundamental → Nat
  /-- rank float < rank double < rank long double. -/
  lt_float_double : rank .float < rank .double
  lt_double_longDouble : rank .double < rank .longDouble
  /-- The subrank of long double exceeds that of double, which exceeds that of
  float. -/
  subrank_lt : subrank .float < subrank .double ∧ subrank .double < subrank .longDouble
  /-- Types with equal rank are comparable by subrank. -/
  subrank_total : ∀ t u, t.isFloatingPoint → u.isFloatingPoint → rank t = rank u →
    subrank t ≤ subrank u ∨ subrank u ≤ subrank t

/-! ## Class relationships ([class.derived], [class.access], [class.member.lookup], [class.mi], [dcl.init.ref]) -/

/-- Facts about class types that [expr] and [conv] need, as parameters. -/
structure Hierarchy where
  /-- `isBase B D`: `B` is a direct or indirect base class of `D`
  ([class.derived]). -/
  isBase : EntityId → EntityId → Bool
  /-- `isVirtualBase B D`: `B` is a transitively virtual base class of `D`
  ([class.mi]). -/
  isVirtualBase : EntityId → EntityId → Bool
  /-- `isAccessible B D`: `B` is an accessible base class of `D`
  ([class.access]). -/
  isAccessible : EntityId → EntityId → Bool
  /-- `isAmbiguous B D`: the base class `B` of `D` is ambiguous
  ([class.member.lookup]). -/
  isAmbiguous : EntityId → EntityId → Bool
  /-- `referenceRelated C1 C2`: `C1` is reference-related to `C2`
  ([dcl.init.ref]): the same type or a base/derived class thereof. -/
  referenceRelated : EntityId → EntityId → Bool
  /-- `containsMember C m`: class `C` contains the member `m`
  ([class.mem]). -/
  containsMember : EntityId → EntityId → Bool
  /-- Reference-relatedness is reflexive and symmetric. -/
  referenceRelated_refl : ∀ c, referenceRelated c c = true
  referenceRelated_symm : ∀ c d, referenceRelated c d = referenceRelated d c
  /-- Every base class is reference-related to its derived class. -/
  referenceRelated_base : ∀ b d, isBase b d = true → referenceRelated b d = true

/-- Whether a type is complete ([basic.types]); a parameter of [expr]. -/
abbrev Complete := CppType → Bool

/-- Whether a class type is abstract ([class.abstract]); a parameter. -/
abbrev Abstract := EntityId → Bool

/-! ## Pointer values ([basic.compound]) -/

/-- A pointer to object type is either a null pointer value or points to an
object along a path of base-class subobjects. -/
inductive PointerValue where
  /-- The null pointer value of some pointer type ([basic.compound]/4). -/
  | null
  /-- Pointer to object `o` (or its subobject reached by `path`). -/
  | obj (o : Nat) (path : List EntityId)
  deriving Repr, DecidableEq

/-- A pointer to member ([dcl.mptr]) is either the null member pointer value
or designates a member of a class. -/
inductive MemberPointerValue where
  | null
  /-- Designates member `m` declared in class `c`. -/
  | mem (c : EntityId) (m : EntityId)
  deriving Repr, DecidableEq

theorem PointerValue.null_distinguishable (o : Nat) (p : List EntityId) :
    PointerValue.null ≠ PointerValue.obj o p := by intro h; cases h

theorem MemberPointerValue.null_distinguishable (c m : EntityId) :
    MemberPointerValue.null ≠ MemberPointerValue.mem c m := by intro h; cases h

/-! ## Integer values of integral types -/

section IntLemmas

/-- For a signed integer type of width `N`, `H = 2^(N-1)` and the modulus is
`P = 2^N = 2 * H`; the representable values are `[-H, H)`. -/
theorem emod_of_signed_range {P H r : Int} (hP : P = 2 * H) (hr : -H ≤ r ∧ r < H) :
    r % P = if r < 0 then r + P else r := by
  split
  · have h1 : 0 ≤ r + P := by omega
    have h2 : r + P < P := by omega
    rw [← Int.add_emod_right]
    exact Int.emod_eq_of_lt h1 h2
  · have h1 : 0 ≤ r := by omega
    have h2 : r < P := by omega
    exact Int.emod_eq_of_lt h1 h2

theorem emod_of_unsigned_range {P r : Int} (hr : 0 ≤ r ∧ r < P) : r % P = r :=
  Int.emod_eq_of_lt hr.1 hr.2

/-- Reduction modulo `P` is injective on the `2^N` consecutive values of a
signed or unsigned integer type: the basis of "the unique value of the
destination type" in [conv.integral]/3. -/
theorem emod_inj_signed {P H r s : Int} (hP : P = 2 * H) (hr : -H ≤ r ∧ r < H)
    (hs : -H ≤ s ∧ s < H) (h : r % P = s % P) : r = s := by
  rw [emod_of_signed_range hP hr, emod_of_signed_range hP hs] at h
  split at h
  · split at h
    · omega
    · omega
  · split at h
    · omega
    · omega

end IntLemmas

/-- Lower bound of the range of representable values of `t`: `0` for `bool`
and unsigned types, `-2^(N-1)` for signed types. -/
def rangeMin (I : Implementation) (t : Fundamental) : Int :=
  if t = .bool ∨ ¬ I.isSigned t then 0 else -(2 ^ (I.width t - 1))

/-- Upper bound (inclusive) of the range of representable values of `t`. -/
def rangeMax (I : Implementation) (t : Fundamental) : Int :=
  if t = .bool then 1
  else if I.isSigned t then 2 ^ (I.width t - 1) - 1 else 2 ^ I.width t - 1

theorem range_nonempty (I : Implementation) (t : Fundamental) : rangeMin I t ≤ rangeMax I t := by
  unfold rangeMin rangeMax
  by_cases hb : t = .bool
  · rw [ite_eq_left hb, ite_eq_left (Or.inl hb)]; simp
  · rw [ite_eq_right hb]
    by_cases hs : I.isSigned t = true
    · rw [ite_eq_right (by simp [hb, hs]), ite_eq_left hs]
      have h1 : (1 : Int) ≤ 2 ^ (I.width t - 1) := by exact_mod_cast Nat.one_le_two_pow
      omega
    · rw [ite_eq_left (Or.inr hs), ite_eq_right (by simp [hs])]
      have h1 : (1 : Int) ≤ 2 ^ I.width t := by exact_mod_cast Nat.one_le_two_pow
      omega

theorem representable_iff_range (I : Implementation) (t : Fundamental) (v : Int) :
    CppStd.Implementation.representable I t v ↔ rangeMin I t ≤ v ∧ v ≤ rangeMax I t := by
  unfold CppStd.Implementation.representable rangeMin rangeMax
  by_cases hb : t = .bool
  · subst hb
    constructor
    · intro h
      rcases h with rfl | rfl <;> simp
    · intro h
      simp only [ite_eq_left rfl, true_or, ite_true, ite_eq_left (Or.inl rfl)] at h
      by_cases hv : v = 0
      · exact Or.inl hv
      · exact Or.inr (by omega)
  · rw [ite_eq_right hb, ite_eq_right hb]
    by_cases hs : I.isSigned t = true
    · have hd : ¬ (t = .bool ∨ ¬ I.isSigned t = true) := by
        rintro (h | h)
        · exact hb h
        · rw [hs] at h; exact h rfl
      rw [ite_eq_right hd, ite_eq_left hs]
      simp only [hs, Bool.true_eq, ite_true]
      omega
    · have hs' : I.isSigned t = false := by simpa using hs
      have hd : t = .bool ∨ ¬ I.isSigned t = true := Or.inr (by simp [hs'])
      rw [ite_eq_left hd, ite_eq_right (by simp [hs'])]
      simp only [hs', Bool.false_eq_true, ite_false, ite_true]
      omega

/-- `S` can represent all the values of `U`. -/
def representsAll (I : Implementation) (s u : Fundamental) : Bool :=
  rangeMin I s ≤ rangeMin I u && rangeMax I u ≤ rangeMax I s

theorem representsAll_iff (I : Implementation) (s u : Fundamental) :
    representsAll I s u = true ↔ ∀ v, CppStd.Implementation.representable I u v →
      CppStd.Implementation.representable I s v := by
  unfold representsAll
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · intro h v hv
    rw [representable_iff_range] at hv ⊢
    exact ⟨by omega, by omega⟩
  · intro h
    have hmin : CppStd.Implementation.representable I u (rangeMin I u) := by
      rw [representable_iff_range]; exact ⟨Int.le_refl _, range_nonempty I u⟩
    have hmax : CppStd.Implementation.representable I u (rangeMax I u) := by
      rw [representable_iff_range]; exact ⟨range_nonempty I u, Int.le_refl _⟩
    have h₁ := representable_iff_range I s (rangeMin I u) |>.mp (h _ hmin)
    have h₂ := representable_iff_range I s (rangeMax I u) |>.mp (h _ hmax)
    exact ⟨h₁.1, h₂.2⟩

theorem representsAll_refl (I : Implementation) (t : Fundamental) :
    representsAll I t t = true := by
  simp [representsAll]

theorem representsAll_trans (I : Implementation) {r s t : Fundamental}
    (h₁ : representsAll I r s = true) (h₂ : representsAll I s t = true) :
    representsAll I r t = true := by
  unfold representsAll at *
  simp only [decide_eq_true_eq, Bool.and_eq_true] at *
  omega

/-- The modulus of [conv.integral]/3: `2^N`, where `N` is the width of the
destination type (`bool` excluded, see [conv.bool]). -/
def modulus (I : Implementation) (t : Fundamental) : Nat := 2 ^ I.width t

theorem modulus_pos (I : Implementation) (t : Fundamental) : 0 < modulus I t := by
  unfold modulus; exact Nat.pow_pos (by decide)

theorem modulus_ne_zero (I : Implementation) (t : Fundamental) : (modulus I t : Int) ≠ 0 := by
  exact Int.ne_of_gt (by exact_mod_cast modulus_pos I t)

/-- The half-range `H = 2^(N-1)` of a signed type of width `N`. -/
def halfRange (I : Implementation) (t : Fundamental) : Int := 2 ^ (I.width t - 1)

theorem halfRange_pos (I : Implementation) (t : Fundamental) : 0 < halfRange I t := by
  unfold halfRange
  exact_mod_cast Nat.pow_pos (by decide : 0 < 2)

theorem modulus_eq_two_half (I : Implementation) (t : Fundamental) (hpos : 0 < I.width t) :
    (modulus I t : Int) = 2 * halfRange I t := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
  unfold modulus halfRange
  rw [hk, Nat.pow_succ, Nat.succ_sub_one]
  push_cast
  omega

theorem range_bool (I : Implementation) :
    rangeMin I .bool = 0 ∧ rangeMax I .bool = 1 := by
  simp [rangeMin, rangeMax]

theorem range_signed (I : Implementation) (t : Fundamental) (hs : I.isSigned t = true)
    (hb : t ≠ .bool) :
    rangeMin I t = -halfRange I t ∧ rangeMax I t = halfRange I t - 1 := by
  unfold rangeMin rangeMax halfRange
  rw [ite_eq_right (by simp [hb, hs]), ite_eq_right hb, hs]
  simp

theorem range_unsigned (I : Implementation) (t : Fundamental) (hs : I.isSigned t = false)
    (hb : t ≠ .bool) :
    rangeMin I t = 0 ∧ rangeMax I t = modulus I t - 1 := by
  unfold rangeMin rangeMax modulus
  rw [ite_eq_left (Or.inr (by simp [hs])), ite_eq_right hb, hs]
  simp

/-- [conv.integral]/3 (and [conv.bool]/1 for `bool`): the value of the
destination type obtained from the source integer value `v`. -/
def convertIntegral (I : Implementation) (dest : Fundamental) (v : Int) : Int :=
  if dest = .bool then if v = 0 then 0 else 1
  else if I.isSigned dest ∧ halfRange I dest ≤ v % modulus I dest
    then v % modulus I dest - modulus I dest else v % modulus I dest

theorem convertIntegral_representable (I : Implementation) (dest : Fundamental)
    (hpos : 0 < I.width dest) (v : Int) :
    CppStd.Implementation.representable I dest (convertIntegral I dest v) := by
  unfold convertIntegral
  by_cases hb : dest = .bool
  · subst hb
    rw [ite_eq_left rfl]
    by_cases hv : v = 0
    · rw [ite_eq_left hv]; simp [CppStd.Implementation.representable]
    · rw [ite_eq_right hv]; simp [CppStd.Implementation.representable]
  · rw [ite_eq_right hb, representable_iff_range]
    have hm0 : 0 ≤ v % modulus I dest := Int.emod_nonneg v (modulus_ne_zero I dest)
    have hm1 : v % modulus I dest < modulus I dest :=
      Int.emod_lt_of_pos v (by exact_mod_cast modulus_pos I dest)
    rw [modulus_eq_two_half I dest hpos] at hm0 hm1 ⊢
    split
    · rename_i hs
      obtain ⟨hrm, hrM⟩ := range_signed I dest hs.1 hb
      rw [hrm, hrM]
      omega
    · rename_i h
      by_cases hsign : I.isSigned dest = true
      · obtain ⟨hrm, hrM⟩ := range_signed I dest hsign hb
        rw [hrm, hrM]
        have hlt : ¬ halfRange I dest ≤ v % (2 * halfRange I dest) := fun hge => h ⟨hsign, hge⟩
        omega
      · obtain ⟨hrm, hrM⟩ := range_unsigned I dest (by simpa using hsign) hb
        rw [hrm, hrM, modulus_eq_two_half I dest hpos]
        omega

theorem convertIntegral_congruent (I : Implementation) (dest : Fundamental) (hb : dest ≠ .bool)
    (v : Int) : convertIntegral I dest v % modulus I dest = v % modulus I dest := by
  have key : ∀ r : Int, r = v % modulus I dest ∨ r = v % modulus I dest - modulus I dest →
      r % modulus I dest = v % modulus I dest := by
    intro r hr
    rcases hr with hr | hr
    · rw [hr]
      exact Int.emod_emod_of_dvd v (Int.dvd_refl (modulus I dest))
    · rw [hr]
      rw [Int.sub_emod_right]
      exact Int.emod_emod_of_dvd v (Int.dvd_refl (modulus I dest))
  unfold convertIntegral
  rw [ite_eq_right hb]
  split
  · apply key; omega
  · apply key; omega

theorem convertIntegral_bool (I : Implementation) (v : Int) :
    convertIntegral I .bool v = if v = 0 then 0 else 1 := by
  unfold convertIntegral; rw [ite_eq_left rfl]

/-- [conv.integral]/3: the converted value is *the unique* representable value
of the destination type congruent to the source value. -/
theorem convertIntegral_unique (I : Implementation) (dest : Fundamental) (hb : dest ≠ .bool)
    (hpos : 0 < I.width dest) {r : Int} (hr : CppStd.Implementation.representable I dest r)
    {v : Int} (hc : r % modulus I dest = v % modulus I dest) : r = convertIntegral I dest v := by
  rw [representable_iff_range] at hr
  have hm0 : 0 ≤ v % modulus I dest := Int.emod_nonneg v (modulus_ne_zero I dest)
  have hm1 : v % modulus I dest < modulus I dest :=
    Int.emod_lt_of_pos v (by exact_mod_cast modulus_pos I dest)
  rw [modulus_eq_two_half I dest hpos] at hm0 hm1 hc
  unfold convertIntegral
  rw [ite_eq_right hb, modulus_eq_two_half I dest hpos]
  cases hsign : I.isSigned dest
  · obtain ⟨hrm, hrM⟩ := range_unsigned I dest hsign hb
    rw [hrm, hrM, modulus_eq_two_half I dest hpos] at hr
    rw [emod_of_unsigned_range (by omega)] at hc
    rw [ite_eq_right (by simp [hsign])]
    omega
  · obtain ⟨hrm, hrM⟩ := range_signed I dest hsign hb
    rw [hrm, hrM] at hr
    rw [emod_of_signed_range rfl (by omega)] at hc
    split at hc
    · rename_i hrneg
      have hge : halfRange I dest ≤ v % (2 * halfRange I dest) := by omega
      rw [ite_eq_left ⟨rfl, hge⟩]
      omega
    · rename_i hrpos
      have hlt : ¬ halfRange I dest ≤ v % (2 * halfRange I dest) := by omega
      rw [ite_eq_right (fun h => hlt h.2)]
      omega

/-! ## A concrete implementation for examples -/

/-- An LP64 implementation: 8-bit bytes, 16-bit `short`, 32-bit `int`,
64-bit `long` and `long long`, plain `char` signed, `wchar_t` as `int`. -/
def lp64 : Implementation where
  charBit := 8
  charBit_ge := by decide
  width
    | .bool => 1
    | .char | .signedChar | .unsignedChar => 8
    | .short | .unsignedShort => 16
    | .int | .unsignedInt => 32
    | .long | .unsignedLong | .longLong | .unsignedLongLong => 64
    | .extSigned i => 64 + i
    | .extUnsigned i => 64 + i
    | t => 32
  charIsSigned := true
  wcharIsSigned := true
  width_schar := by decide
  width_short := by decide
  width_int := by decide
  width_long := by decide
  width_llong := by decide
  width_mono := by decide
  width_unsigned := by intro t; cases t <;> rfl

/-- Integer conversion ranks on an implementation with no extended integer
types of rank below `long long`. -/
def lp64Ranks : IntRanks lp64 where
  rank
    | .bool => 1
    | .char | .signedChar | .unsignedChar => 8
    | .short | .unsignedShort => 16
    | .int | .unsignedInt | .wcharT | .char16T | .char32T => 32
    | .char8T => 8
    | .long | .unsignedLong => 64
    | .longLong | .unsignedLongLong => 65
    | .extSigned i | .extUnsigned i => 100 + i
    | t => 0
  underlying
    | .char => .signedChar
    | .char8T => .unsignedChar
    | .wcharT | .char16T | .int => .int
    | .char32T => .unsignedInt
    | t => t
  rank_toUnsigned := by intro t; cases t <;> rfl
  lt_schar_short := by decide
  lt_short_int := by decide
  lt_int_long := by decide
  lt_long_llong := by decide
  rank_width := by
    intro t u ht hu hw
    cases t <;> cases u <;> simp_all [lp64, Fundamental.isSignedInteger, Fundamental.isStandardSigned] <;> omega
  signed_inj := by
    intro t u _ _ h
    cases t <;> cases u <;> simp_all [lp64, Fundamental.isSignedInteger, Fundamental.isStandardSigned] <;> omega
  bool_least := by
    intro t ht _
    cases t <;> simp_all [lp64, Fundamental.isIntegral, Fundamental.isCharacter,
      Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, Fundamental.isStandardSigned,
      Fundamental.isStandardUnsigned] <;> omega
  rank_char := by intro t _; cases t <;> rfl
  underlying_char := by rfl
  underlying_char8 := by rfl
  underlying_integral := by
    intro t ht
    cases t <;> simp_all [Fundamental.isCharacter, Fundamental.isIntegral,
      Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.isSignedInteger,
      Fundamental.isUnsignedInteger]

/-- Floating-point ranks of the three standard types ([conv.rank]/2). -/
def stdFPRanks : FPRanks where
  rank
    | .float => 1 | .double => 2 | .longDouble => 3 | .extFloat i => 2 + i
    | t => 0
  subrank
    | .float => 1 | .double => 2 | .longDouble => 3 | t => 0
  lt_float_double := by decide
  lt_double_longDouble := by decide
  subrank_lt := by decide
  subrank_total := by intro t u _ _ _; cases t <;> cases u <;> simp

/- Example ([conv.integral]/3): on an LP64 implementation `-1` converted to
`unsigned char` is `255`, and `300` converted to `signed char` is `44`. -/
#guard convertIntegral lp64 .unsignedChar (-1) = 255
#guard convertIntegral lp64 .signedChar 300 = 44
#guard convertIntegral lp64 .int (-1) = -1
#guard convertIntegral lp64 .bool 2 = 1

end CppStd.Expressions.Part01
