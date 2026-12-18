import CppStd.Expressions.Part04.Integral

/-!
# Multiplicative operators ([expr.mul])
-/

namespace CppStd.Expressions.Part04

open ArithImpl

variable (A : ArithImpl)

/-- [expr.mul]/1: the multiplicative operators `*`, `/` and `%` group
left-to-right. -/
inductive MulOp where
  /-- `*`. -/
  | mul
  /-- `/`. -/
  | div
  /-- `%`. -/
  | mod
  deriving DecidableEq, Repr

/-- [expr.mul]/1: in `a * b * c` the left operand of the second `*` is
`a * b`. -/
def MulExpr.groupLeft (op : MulOp → Value → Value → Option Value) (a b c : Value) :
    Option Value := do
  let ab ← op .mul a b
  op .mul ab c

/-- [expr.mul]/2: the operands of `*` and `/` shall have arithmetic or unscoped
enumeration type; the operands of `%` shall have integral or unscoped
enumeration type. -/
def MulOp.operandTypeValid (P : ExprParams) (a b : QualType) : Bool :=
  P.isArithmeticOrUnscopedEnum a && P.isArithmeticOrUnscopedEnum b ||
    (P.isIntegralOrUnscopedEnum a && P.isIntegralOrUnscopedEnum b)

/-- [expr.mul]/2: the usual arithmetic conversions are performed on the
operands and determine the type of the result. -/
def MulOp.resultType (_op : MulOp) (A : ArithImpl) (a b : QualType) : Option QualType :=
  match a.ty, b.ty with
  | .fundamental fa, .fundamental fb =>
      if A.isArithmeticOrUnscopedEnum a && A.isArithmeticOrUnscopedEnum b then
        some (.mk {} (.fundamental (A.uac fa fb)))
      else none
  | .enum ea, .fundamental fb =>
      if !A.isScopedEnum ea && A.isArithmeticOrUnscopedEnum b then
        some (.mk {} (.fundamental (A.uac (A.enumPromoted ea) fb)))
      else none
  | .fundamental fa, .enum eb =>
      if A.isArithmeticOrUnscopedEnum a && !A.isScopedEnum eb then
        some (.mk {} (.fundamental (A.uac fa (A.enumPromoted eb))))
      else none
  | .enum ea, .enum eb =>
      if !A.isScopedEnum ea && !A.isScopedEnum eb then
        some (.mk {} (.fundamental (A.uac (A.enumPromoted ea) (A.enumPromoted eb))))
      else none
  | _, _ => none

/-- [expr.mul]/3: the binary `*` operator indicates multiplication. -/
def MulOp.mulValue (A : ArithImpl) (t : Fundamental) (a b : Int) : Int := A.mul t a b

/-- [expr.mul]/4: the binary `/` operator yields the quotient and the binary
`%` operator yields the remainder from the division of the first expression by
the second. -/
def MulOp.divRem (A : ArithImpl) (t : Fundamental) (a b : Int) : Option (Int × Int) :=
  if b = 0 then none else some (A.wrap t (tdiv a b), A.wrap t (tmod a b))

/-- [expr.mul]/4: if the second operand of `/` or `%` is zero, the behavior is
undefined. -/
def MulOp.divByZero (b : Int) : Prop := b = 0

/-- [expr.mul]/4: for integral operands, the `/` operator yields the algebraic
quotient with any fractional part discarded. -/
def MulOp.algebraicQuotient (a b : Int) : Int := tdiv a b

theorem algebraicQuotient_discards_fraction (a b : Int) (hb : b ≠ 0) :
    (MulOp.algebraicQuotient a b) * b = a - tmod a b := by
  have h := tdiv_mul_add_tmod b hb a
  unfold MulOp.algebraicQuotient
  omega

/-- [expr.mul]/4: if the quotient `a/b` is representable in the type of the
result, `(a/b)*b + a%b` is equal to `a`; otherwise the behavior of both `a/b`
and `a%b` is undefined. -/
def MulOp.quotientRepresentable (A : ArithImpl) (t : Fundamental) (a b : Int) : Prop :=
  A.representable t (tdiv a b)

/-- [expr.mul]/4: if the quotient is representable in the type of the
result and the operands are values of the (integer) type, so is the
remainder. -/
theorem tmod_representable (A : ArithImpl) (t : Fundamental) (ht : isIntegerType t)
    {a b : Int} (hb : b ≠ 0) (har : A.representable t a) (hbr : A.representable t b)
    (_h : A.representable t (tdiv a b)) : A.representable t (tmod a b) := by
  have habs := tmod_abs_lt b hb a
  cases hs : A.isSigned t with
  | true =>
      have hr := A.range_signed t ht hs
      rw [range_mem A hr] at har hbr ⊢
      have hX := A.half_pow_pos t
      have hbX : ((b.natAbs : Nat) : Int) ≤ 2 ^ (A.width t - 1) := by
        rw [natAbs_le_iff]
        omega
      have hmX : (((tmod a b).natAbs : Nat) : Int) ≤ 2 ^ (A.width t - 1) - 1 := by
        have : (((tmod a b).natAbs : Nat) : Int) < ((b.natAbs : Nat) : Int) := by omega
        omega
      rw [natAbs_le_iff] at hmX
      omega
  | false =>
      have hr := A.range_unsigned t ht hs
      rw [range_mem A hr] at har hbr ⊢
      have hX := A.pow_pos t
      have hbX : ((b.natAbs : Nat) : Int) ≤ 2 ^ A.width t - 1 := by
        rw [natAbs_le_iff]
        omega
      have hmX : (((tmod a b).natAbs : Nat) : Int) ≤ 2 ^ A.width t - 1 := by
        have : (((tmod a b).natAbs : Nat) : Int) < ((b.natAbs : Nat) : Int) := by omega
        omega
      rw [natAbs_le_iff] at hmX
      have hnonneg : 0 ≤ tmod a b := tmod_nonneg_of_nonneg a b hb har.1
      omega

theorem div_mul_add_mod (A : ArithImpl) (t : Fundamental) (ht : isIntegerType t)
    {a b : Int} (hb : b ≠ 0) (har : A.representable t a) (hbr : A.representable t b)
    (h : A.representable t (tdiv a b)) :
    A.wrap t (tdiv a b) * b + A.wrap t (tmod a b) = a := by
  rw [A.wrap_eq_self t _ ht h, A.wrap_eq_self t _ ht (tmod_representable A t ht hb har hbr h)]
  exact tdiv_mul_add_tmod b hb a

end CppStd.Expressions.Part04
