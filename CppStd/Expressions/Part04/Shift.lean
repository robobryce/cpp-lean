import CppStd.Expressions.Part04.Unary

/-!
# Shift operators ([expr.shift])
-/

namespace CppStd.Expressions.Part04

open ArithImpl

variable (A : ArithImpl)

/-- [expr.shift]/1: the shift operators `<<` and `>>` group left-to-right;
the operands shall be prvalues of integral or unscoped enumeration type and
integral promotions are performed. The type of the result is that of the
promoted left operand. -/
inductive ShiftOp where
  /-- `<<`. -/
  | left
  /-- `>>`. -/
  | right
  deriving DecidableEq, Repr

/-- [expr.shift]/1: the operands shall be prvalues of integral or unscoped
enumeration type. -/
def ShiftOperands.valid (P : ExprParams) (a b : TypedExpr) : Bool :=
  a.isPrvalue && b.isPrvalue && P.isIntegralOrUnscopedEnum a.ty && P.isIntegralOrUnscopedEnum b.ty

/-- [expr.shift]/1: the type of the result is that of the promoted left
operand. -/
def ShiftOp.resultType (a : QualType) : QualType := promoted A a

/-- [expr.shift]/1: the behavior is undefined if the right operand is negative,
or greater than or equal to the width of the promoted left operand. -/
def ShiftOp.defined (left : QualType) (right : Int) : Prop :=
  0 ≤ right ∧ right < A.width (A.promote (match left.ty with
    | .fundamental f => f
    | .enum e => A.enumPromoted e
    | _ => .int))

/-- [expr.shift]/2: the value of `E1 << E2` is the unique value congruent to
`E1 * 2^E2` modulo `2^N`, where `N` is the width of the type of the result. -/
def ShiftOp.shiftLeft (t : Fundamental) (a : Int) (b : Nat) : Int := A.shiftL t a b

theorem shiftLeft_congruent (t : Fundamental) (a : Int) (b : Nat) :
    (A.shiftL t a b : Int) % 2 ^ A.width t = (a * 2 ^ b) % 2 ^ A.width t := A.wrap_emod t _

/-- [expr.shift]/2: the value is the unique value congruent to `a * 2^b`
modulo `2^N` in the range of the result type. -/
theorem shiftL_in_range (t : Fundamental) (a : Int) (b : Nat) (ht : isIntegerType t) :
    A.representable t (A.shiftL t a b) := A.wrap_representable t _ ht

/-- [expr.shift]/3: the value of `E1 >> E2` is `E1 / 2^E2`, rounded towards
negative infinity. -/
def ShiftOp.shiftRight (a : Int) (b : Nat) : Int := shiftR a b

theorem shiftRight_eq (a : Int) (b : Nat) : ShiftOp.shiftRight a b = Int.fdiv a (2 ^ b) := rfl

/-- [expr.shift]/3: for a non-negative left operand this is the ordinary
quotient. -/
theorem shiftRight_nonneg (a : Int) (b : Nat) (h : 0 ≤ a) :
    ShiftOp.shiftRight a b = a / 2 ^ b := shiftR_nonneg a b h

/-- [expr.shift]/3: for a negative left operand the result rounds towards
negative infinity: `-1 >> k = -1`. -/
theorem shiftRight_neg_one (b : Nat) : ShiftOp.shiftRight (-1) b = -1 := by
  unfold ShiftOp.shiftRight shiftR
  rw [Int.fdiv_eq_ediv]
  have hp : (0 : Int) < 2 ^ b := by exact_mod_cast Nat.two_pow_pos b
  rw [if_pos (Or.inl (by omega))]
  rw [show (-1 : Int) = -(1) by rfl, Int.neg_ediv]
  by_cases hb : b = 0
  · subst hb
    simp
  · obtain ⟨k, hk⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    subst hk
    have hpow : (1 : Int) < 2 ^ (k + 1) := by
      have hk : (0 : Int) < 2 ^ k := by exact_mod_cast Nat.two_pow_pos k
      rw [Int.pow_succ']
      omega
    have h0 : (1 : Int) / 2 ^ (k + 1) = 0 := Int.ediv_eq_zero_of_lt (by omega) hpow
    have hd : ¬ (2 ^ (k + 1) : Int) ∣ 1 := by
      intro h
      have := Int.le_of_dvd (by omega) h
      omega
    rw [h0, if_neg hd, Int.sign_eq_one_of_pos hp]
    omega

/-- [expr.shift]/4: the expression `E1` is sequenced before the expression
`E2`. -/
def ShiftOp.sequencing (e1 e2 : Nat) : Prop := e1 < e2

end CppStd.Expressions.Part04
