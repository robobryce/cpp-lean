import CppStd.Core
import CppStd.Expressions.Part04.Common

/-!
# Integral values under the built-in operators

The implementation parameters beyond `CppStd.Implementation` that the
operators of [expr.unary]–[expr.rel] need, the value range of an integral
type, the reduction of an integer to a type's range ([expr.shift]/2's
"congruent modulo 2^N"), truncating division ([expr.mul]/4), integral
promotion ([conv.prom]) and the usual arithmetic conversions ([expr.arith.conv]).

The last two are owned by other units of [expr]; they are given here as
minimal local definitions because the operators of this unit are specified in
terms of them.
-/

namespace CppStd.Expressions.Part04

open CppStd

/-- Implementation parameters of the operators of [expr.mul], [expr.add] and [expr.shift]. -/
structure ArithImpl extends Implementation, ExprParams where
  /-- [conv.rank]/1: rank of each integral type. Standard types are ordered
  as the draft requires; the rank of extended types is implementation-defined. -/
  rank : Fundamental → Nat
  rank_bool : rank .bool < rank .char
  rank_char : rank .signedChar = rank .char ∧ rank .unsignedChar = rank .char
  rank_short : rank .char < rank .short
  rank_int : rank .short < rank .int
  rank_long : rank .int < rank .long
  rank_llong : rank .long < rank .longLong
  /-- [conv.rank]/1: an unsigned type has the same rank as its signed counterpart. -/
  rank_unsigned : ∀ t, t.isSignedInteger → rank (Fundamental.toUnsigned t) = rank t
  /-- Widths are positive ([basic.fundamental]/3). -/
  width_pos : ∀ t, 0 < width t

/-- The types subject to integral promotion ([conv.prom]/1–7). -/
def isPromotable : Fundamental → Bool
  | .bool | .char | .signedChar | .unsignedChar | .char16T | .char32T | .wcharT | .short => true
  | _ => false

namespace ArithImpl

variable (A : ArithImpl)

/-! ### Value range and reduction modulo `2^N` -/

/-- [basic.fundamental]/1–2: the closed interval of representable values of an
integral type; `none` for types that are not integral. -/
def range (t : Fundamental) : Option (Int × Int) :=
  if t = .bool then some (0, 1)
  else if t.isIntegral then
    if A.isSigned t then some (-(2 ^ (A.width t - 1) : Int), 2 ^ (A.width t - 1) - 1)
    else some (0, 2 ^ A.width t - 1)
  else none

theorem half_pow_pos (t : Fundamental) : (1 : Int) ≤ 2 ^ (A.width t - 1) := by
  exact_mod_cast Nat.two_pow_pos (A.width t - 1)

theorem pow_pos (t : Fundamental) : (0 : Int) < 2 ^ A.width t := by
  exact_mod_cast Nat.two_pow_pos (A.width t)

/-- Signed or unsigned integer type (not `bool`): the types whose range is an
interval of width `2^N`. -/
def isIntegerType (t : Fundamental) : Bool := t.isSignedInteger || t.isUnsignedInteger

theorem isIntegerType_integral {t : Fundamental} (h : isIntegerType t) : t.isIntegral := by
  simp only [isIntegerType, Bool.or_eq_true] at h
  rcases h with h | h
  · simp [Fundamental.isIntegral, h]
  · simp [Fundamental.isIntegral, h]

theorem two_pow_split (t : Fundamental) :
    (2 : Int) ^ A.width t = 2 ^ (A.width t - 1) + 2 ^ (A.width t - 1) := by
  have e : A.width t - 1 + 1 = A.width t := by have := A.width_pos t; omega
  rw [← e]
  simp only [Nat.add_sub_cancel]
  rw [Int.pow_succ']
  omega

theorem range_mem {t lo hi} (h : A.range t = some (lo, hi)) : A.representable t v ↔ lo ≤ v ∧ v ≤ hi := by
  unfold Implementation.representable range at *
  split at h
  · rename_i hb
    injection h with h; injection h with h1 h2
    rw [if_pos hb]
    subst h1; subst h2
    omega
  · rename_i hb
    rw [if_neg hb]
    split at h
    · rename_i hi
      split at h
      · rename_i hs
        injection h with h; injection h with h1 h2
        have := A.half_pow_pos t
        have hpow := A.two_pow_split t
        rw [if_pos hs]
        subst h1; subst h2
        omega
      · rename_i hs
        rw [if_neg hs]
        injection h with h; injection h with h1 h2
        have := A.pow_pos t
        have hpow := A.two_pow_split t
        subst h1; subst h2
        omega
    · exact absurd h (by simp)

theorem range_mem' {t lo hi} (h : A.range t = some (lo, hi)) (hv : lo ≤ v ∧ v ≤ hi) :
    A.representable t v := (range_mem A h).2 hv

/-- [expr.shift]/2, [expr.unary.op]/7: the unique value congruent to `v` modulo
`2^N` (N the width of `t`) lying in the range of the integral type `t`. -/
def wrap (t : Fundamental) (v : Int) : Int :=
  if A.isSigned t then
    if v % (2 ^ A.width t) < 2 ^ (A.width t - 1) then v % (2 ^ A.width t)
    else v % (2 ^ A.width t) - 2 ^ A.width t
  else v % (2 ^ A.width t)

theorem range_signed (t : Fundamental) (ht : isIntegerType t) (hs : A.isSigned t = true) :
    A.range t = some (-(2 ^ (A.width t - 1) : Int), 2 ^ (A.width t - 1) - 1) := by
  have hb : t ≠ Fundamental.bool := by intro h; subst h; exact absurd ht (by decide)
  simp [range, hs, hb, isIntegerType_integral ht]

theorem range_unsigned (t : Fundamental) (ht : isIntegerType t) (hs : A.isSigned t = false) :
    A.range t = some (0, 2 ^ A.width t - 1) := by
  have hb : t ≠ Fundamental.bool := by intro h; subst h; exact absurd ht (by decide)
  simp [range, hs, hb, isIntegerType_integral ht]

theorem emod_bounds (t : Fundamental) (v : Int) :
    0 ≤ v % (2 ^ A.width t) ∧ v % (2 ^ A.width t) < 2 ^ A.width t :=
  ⟨Int.emod_nonneg v (by have := A.pow_pos t; omega), Int.emod_lt_of_pos v (A.pow_pos t)⟩

theorem wrap_range (t : Fundamental) (v : Int) (hs : A.isSigned t = true) :
    -(2 ^ (A.width t - 1) : Int) ≤ A.wrap t v ∧ A.wrap t v < 2 ^ (A.width t - 1) := by
  have hp := A.half_pow_pos t
  have hb := A.emod_bounds t v
  have hpow := A.two_pow_split t
  unfold wrap
  simp only [hs, ite_true]
  split
  · omega
  · omega

theorem wrap_representable (t : Fundamental) (v : Int) (ht : isIntegerType t) :
    A.representable t (A.wrap t v) := by
  unfold Implementation.representable
  have hbool : ¬ t = Fundamental.bool := by
    intro h; subst h
    exact absurd ht (by decide)
  rw [if_neg hbool]
  split
  · rename_i hs
    exact A.wrap_range t v hs
  · rename_i hs
    have hs' : A.isSigned t = false := by cases h : A.isSigned t <;> simp_all
    have hb' := A.emod_bounds t v
    unfold wrap
    rw [hs']
    split
    · rename_i hc
      exact absurd hc (by simp)
    · exact ⟨by omega, by have := A.half_pow_pos t; omega⟩

/-- For a negative value not less than `-X`, `v % (2X) = v + 2X`. -/
theorem emod_neg_add (v M X : Int) (hM : M = X + X) (_hX : 0 ≤ X) (hneg : v < 0) (hlo : -X ≤ v) :
    v % M = v + M := by
  rw [Int.emod_eq_add_self_emod]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem wrap_eq_self (t : Fundamental) (v : Int) (ht : isIntegerType t) (hv : A.representable t v) :
    A.wrap t v = v := by
  have hb := A.emod_bounds t v
  have hp := A.half_pow_pos t
  have hpp := A.pow_pos t
  have hpow := A.two_pow_split t
  have hbool : ¬ t = Fundamental.bool := by
    intro h; subst h
    exact absurd ht (by decide)
  unfold Implementation.representable at hv
  rw [if_neg hbool] at hv
  split at hv
  · rename_i hs
    unfold wrap
    rw [hs]
    simp only [reduceIte]
    split
    · rename_i hlt
      have hpos : 0 ≤ v := by
        by_cases h0 : 0 ≤ v
        · exact h0
        · have := emod_neg_add v (2 ^ A.width t) (2 ^ (A.width t - 1)) hpow (by omega) (by omega) (by omega)
          omega
      exact Int.emod_eq_of_lt hpos (by omega)
    · rename_i hlt
      have hneg : v < 0 := by
        by_cases h0 : 0 ≤ v
        · have hvm : v % (2 ^ A.width t) = v := Int.emod_eq_of_lt h0 (by omega)
          rw [hvm] at hlt
          omega
        · omega
      rw [emod_neg_add v (2 ^ A.width t) (2 ^ (A.width t - 1)) hpow (by omega) hneg (by omega)]
      omega
  · rename_i hs
    have hs' : A.isSigned t = false := by cases h : A.isSigned t <;> simp_all
    unfold wrap
    rw [hs']
    split
    · rename_i hc
      exact absurd hc (by simp)
    · exact Int.emod_eq_of_lt (by omega) (by omega)

/-! ### Truncating division ([expr.mul]/4) -/

end ArithImpl

/-- [expr.mul]/4: the quotient of `a` by `b` with the fractional part discarded
(truncation toward zero). -/
def tdiv (a b : Int) : Int := ((a.natAbs / b.natAbs : Nat) : Int) * (a.sign * b.sign)

/-- [expr.mul]/4: the remainder of `a` divided by `b`; it has the sign of `a`. -/
def tmod (a b : Int) : Int := ((a.natAbs % b.natAbs : Nat) : Int) * a.sign

theorem sign_ne_zero (a : Int) (h : a ≠ 0) : a.sign = 1 ∨ a.sign = -1 := by
  rcases Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg with ⟨p, n⟩
  have hlt : 0 < a ∨ a < 0 := by omega
  rcases hlt with h | h
  · exact Or.inl (p h)
  · exact Or.inr (n h)

/-- [expr.mul]/4: `b * (a/b) + a%b = a` for natural numbers. -/
theorem nat_div_add_mod (na nb : Nat) (_h : 0 < nb) :
    ((nb : Int) * ((na / nb : Nat) : Int) + ((na % nb : Nat) : Int)) = (na : Int) := by
  calc ((nb : Int) * ((na / nb : Nat) : Int) + ((na % nb : Nat) : Int))
      = (((nb * (na / nb) + na % nb : Nat) : Int)) := by
        simp only [Int.natCast_add, Int.natCast_mul]
    _ = (na : Int) := by rw [Nat.div_add_mod na nb]

theorem sign_sq (b : Int) (hb : b ≠ 0) : b.sign * b.sign = 1 := by
  rcases sign_ne_zero b hb with h | h
  · rw [h, Int.mul_one]
  · rw [h]; simp

theorem tdiv_mul_add_tmod (b : Int) (hb : b ≠ 0) (a : Int) : tdiv a b * b + tmod a b = a := by
  have ha := Int.sign_mul_natAbs a
  have hbs := Int.sign_mul_natAbs b
  have hnb := Int.natAbs_pos.mpr hb
  have hn := nat_div_add_mod a.natAbs b.natAbs hnb
  have hs := sign_sq b hb
  have q : ((a.natAbs / b.natAbs : Nat) : Int) * a.sign * (b.natAbs : Int)
      = a.sign * ((b.natAbs : Int) * ((a.natAbs / b.natAbs : Nat) : Int)) := by
    rw [Int.mul_comm ((a.natAbs / b.natAbs : Nat) : Int) a.sign,
      Int.mul_assoc a.sign ((a.natAbs / b.natAbs : Nat) : Int) (b.natAbs : Int),
      Int.mul_comm ((a.natAbs / b.natAbs : Nat) : Int) (b.natAbs : Int)]
  have e1 : tdiv a b * b = ((a.natAbs / b.natAbs : Nat) : Int) * a.sign * (b.natAbs : Int) := by
    unfold tdiv
    calc ((a.natAbs / b.natAbs : Nat) : Int) * (a.sign * b.sign) * b
        = ((a.natAbs / b.natAbs : Nat) : Int) * (a.sign * b.sign)
            * (b.sign * (b.natAbs : Int)) := congrArg _ hbs.symm
      _ = ((a.natAbs / b.natAbs : Nat) : Int) * (a.sign * (b.sign * b.sign) * (b.natAbs : Int)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (a.sign * b.sign) b.sign (b.natAbs : Int),
          Int.mul_assoc a.sign b.sign b.sign]
      _ = ((a.natAbs / b.natAbs : Nat) : Int) * a.sign * (b.natAbs : Int) := by rw [hs, Int.mul_one, Int.mul_assoc]
  rw [e1]
  unfold tmod
  calc ((a.natAbs / b.natAbs : Nat) : Int) * a.sign * (b.natAbs : Int)
        + ((a.natAbs % b.natAbs : Nat) : Int) * a.sign
      = a.sign * ((b.natAbs : Int) * ((a.natAbs / b.natAbs : Nat) : Int))
        + ((a.natAbs % b.natAbs : Nat) : Int) * a.sign := by rw [q]
    _ = a.sign * ((b.natAbs : Int) * ((a.natAbs / b.natAbs : Nat) : Int))
        + a.sign * ((a.natAbs % b.natAbs : Nat) : Int) :=
        congrArg (fun x => a.sign * ((b.natAbs : Int) * ((a.natAbs / b.natAbs : Nat) : Int)) + x)
          (Int.mul_comm ((a.natAbs % b.natAbs : Nat) : Int) a.sign)
    _ = a.sign * (((b.natAbs : Int) * ((a.natAbs / b.natAbs : Nat) : Int))
        + ((a.natAbs % b.natAbs : Nat) : Int)) := (Int.mul_add a.sign _ _).symm
    _ = a.sign * (a.natAbs : Int) := by rw [hn]
    _ = a := ha


namespace ArithImpl

variable (A : ArithImpl)

/-- `|a| ≤ k` for a natural `k` expressed through the absolute value. -/
theorem natAbs_le_iff (a : Int) (k : Int) : ((a.natAbs : Nat) : Int) ≤ k ↔ (-k ≤ a ∧ a ≤ k) := by
  constructor
  · intro h
    rw [← Int.sign_mul_natAbs a]
    have hn : (0 : Int) ≤ ((a.natAbs : Nat) : Int) := Int.natCast_nonneg _
    by_cases h0 : a = 0
    · rw [h0]
      simp
      omega
    · rcases sign_ne_zero a h0 with h1 | h1
      · rw [h1]; omega
      · rw [h1]; omega
  · rintro ⟨h1, h2⟩
    rw [← Int.sign_mul_natAbs a]
    have hn : (0 : Int) ≤ ((a.natAbs : Nat) : Int) := Int.natCast_nonneg _
    by_cases h0 : a = 0
    · rw [h0] at h1 h2 ⊢
      simp
      omega
    · rcases sign_ne_zero a h0 with h1' | h1'
      · rw [h1']; omega
      · rw [h1']; omega

/-- The remainder is smaller in magnitude than the divisor. -/
theorem tmod_abs_lt (b : Int) (hb : b ≠ 0) (a : Int) : (tmod a b).natAbs < b.natAbs := by
  have hnb := Int.natAbs_pos.mpr hb
  by_cases h0 : a = 0
  · have hz : tmod 0 b = 0 := by simp [tmod]
    subst h0
    rw [hz]
    simpa using hnb
  · have hlt := Nat.mod_lt a.natAbs hnb
    rcases sign_ne_zero a h0 with h | h
    · unfold tmod
      rw [Int.natAbs_mul, Int.natAbs_natCast, h, Int.natAbs_one, Nat.mul_one]
      omega
    · unfold tmod
      have hn : (-1 : Int).natAbs = 1 := rfl
      rw [Int.natAbs_mul, Int.natAbs_natCast, h, hn, Nat.mul_one]
      omega

/-- The remainder has the sign of the dividend (or is zero). -/
theorem tmod_sign (a b : Int) (_hb : b ≠ 0) : (tmod a b).sign = a.sign ∨ tmod a b = 0 := by
  by_cases h0 : a.natAbs % b.natAbs = 0
  · right
    simp [tmod, h0]
  · have ha : a ≠ 0 := by
      intro h; subst h; simp at h0
    have hpos : 0 < ((a.natAbs % b.natAbs : Nat) : Int) := by omega
    left
    rcases sign_ne_zero a ha with h | h
    · unfold tmod
      rw [h, Int.mul_one]
      exact Int.sign_eq_one_of_pos hpos
    · unfold tmod
      rw [h, Int.sign_mul, Int.sign_eq_one_of_pos hpos, Int.one_mul, Int.sign_neg_one]

theorem tmod_nonneg_of_nonneg (a b : Int) (_hb : b ≠ 0) (ha : 0 ≤ a) : 0 ≤ tmod a b := by
  by_cases h0 : a = 0
  · subst h0
    simp [tmod]
  · have hpos : 0 < a := by omega
    unfold tmod
    rw [Int.sign_eq_one_of_pos hpos, Int.mul_one]
    exact Int.natCast_nonneg _

/-- `wrap` only depends on the operand modulo `2^N`. -/
theorem wrap_congr (t : Fundamental) (v w : Int) (h : v % 2 ^ A.width t = w % 2 ^ A.width t) :
    A.wrap t v = A.wrap t w := by
  unfold wrap
  rw [h]

/-- The reduced value is congruent to the operand modulo `2^N`. -/
theorem wrap_emod (t : Fundamental) (v : Int) : A.wrap t v % 2 ^ A.width t = v % 2 ^ A.width t := by
  unfold wrap
  split
  · split
    · rw [Int.emod_emod]
    · rw [Int.sub_emod_right, Int.emod_emod]
  · rw [Int.emod_emod]

/-! ### Integral promotion ([conv.prom]) and usual arithmetic conversions ([expr.arith.conv]) -/

/-- Whether every value of the integral type `src` is representable in the
integral type `dst`. -/
def canRepresentAll (dst src : Fundamental) : Bool :=
  match A.range src, A.range dst with
  | some (lo, hi), some (lo', hi') => lo' ≤ lo && hi ≤ hi'
  | _, _ => false

/-- [conv.prom]/7: `int` if it can represent all values of `t`, otherwise
`unsigned int`. -/
def promoteSmall (t : Fundamental) : Fundamental :=
  if A.canRepresentAll .int t then .int else .unsignedInt

/-- [conv.prom]/1–7: integral promotion. Enumeration types are promoted via
the parameter `enumPromoted`. -/
def promote (t : Fundamental) : Fundamental :=
  if isPromotable t then A.promoteSmall t else t

theorem toUnsigned_integral (t : Fundamental) (h : t.isIntegral) : t.toUnsigned.isIntegral := by
  cases t <;> simp only [Fundamental.toUnsigned] <;>
    first
    | exact h
    | decide
    | simp only [Fundamental.isIntegral, Fundamental.isCharacter, Fundamental.isSignedInteger,
        Fundamental.isUnsignedInteger]
      simp_all

theorem promoteSmall_integral (t : Fundamental) : (A.promoteSmall t).isIntegral := by
  unfold promoteSmall
  split
  · exact by decide
  · exact by decide

theorem promote_integral (t : Fundamental) (h : t.isIntegral) : (A.promote t).isIntegral := by
  unfold promote
  split
  · exact A.promoteSmall_integral t
  · exact h


/-- [expr.arith.conv]/... usual arithmetic conversions for two integral
types (after promotion). -/
def uac (a b : Fundamental) : Fundamental :=
  if A.promote a = A.promote b then A.promote a
  else if (A.isSigned (A.promote a) == A.isSigned (A.promote b)) then
    (if A.rank (A.promote a) ≥ A.rank (A.promote b) then A.promote a else A.promote b)
  else
    if A.isSigned (A.promote a) then
      if A.rank (A.promote b) ≥ A.rank (A.promote a) then A.promote b
      else if A.canRepresentAll (A.promote a) (A.promote b) then A.promote a
      else Fundamental.toUnsigned (A.promote a)
    else
      if A.rank (A.promote a) ≥ A.rank (A.promote b) then A.promote a
      else if A.canRepresentAll (A.promote b) (A.promote a) then A.promote b
      else Fundamental.toUnsigned (A.promote b)

theorem uac_integral (a b : Fundamental) (ha : a.isIntegral) (hb : b.isIntegral) :
    (A.uac a b).isIntegral := by
  unfold uac
  split
  · exact A.promote_integral a ha
  · split
    · split
      · exact A.promote_integral a ha
      · exact A.promote_integral b hb
    · split
      · split
        · exact A.promote_integral b hb
        · split
          · exact A.promote_integral a ha
          · exact toUnsigned_integral (A.promote a) (A.promote_integral a ha)
      · split
        · exact A.promote_integral a ha
        · split
          · exact A.promote_integral b hb
          · exact toUnsigned_integral (A.promote b) (A.promote_integral b hb)

/-! ### Unary operators on integral values -/

/-- [expr.unary.op]/7: the negative of `v` in the type `t` (`2^n − v` for an
unsigned type, the two's complement otherwise). -/
def neg (t : Fundamental) (v : Int) : Int := A.wrap t (-v)

/-- [expr.unary.op]/8: ones' complement of `v` in the type `t`. -/
def compl (t : Fundamental) (v : Int) : Int := A.wrap t ((2 ^ A.width t - 1) - (v % 2 ^ A.width t))

/-- [expr.mul]/3–4: product, quotient and remainder in the type `t`. -/
def mul (t : Fundamental) (a b : Int) : Int := A.wrap t (a * b)
def div (t : Fundamental) (a b : Int) : Option Int :=
  if b = 0 then none else some (A.wrap t (tdiv a b))

def mod (t : Fundamental) (a b : Int) : Option Int :=
  if b = 0 then none else some (A.wrap t (tmod a b))

/-- [expr.shift]/2: `a << b` is the value congruent to `a * 2^b` modulo `2^N`. -/
def shiftL (t : Fundamental) (a : Int) (b : Nat) : Int := A.wrap t (a * 2 ^ b)

/-- [expr.shift]/3: `a >> b` is `a / 2^b` rounded toward negative infinity. -/
def shiftR (a : Int) (b : Nat) : Int := Int.fdiv a (2 ^ b)

theorem shiftR_nonneg (a : Int) (b : Nat) (_h : 0 ≤ a) : shiftR a b = a / 2 ^ b := by
  unfold shiftR
  rw [Int.fdiv_eq_ediv]
  have hp := Nat.two_pow_pos b
  omega

end ArithImpl

/-- [expr.arith.conv]/...: the converted operands (as a pair) of two
integral values, if the conversion is defined for them. -/
def Value.uacPair (A : ArithImpl) : Value → Value → Option (Value × Value)
  | Value.integral ta va, Value.integral tb vb =>
    let t := A.uac ta tb
    some (Value.integral t (A.wrap t va), Value.integral t (A.wrap t vb))
  | _, _ => none

end CppStd.Expressions.Part04
