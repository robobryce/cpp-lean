import CppStd.Expressions.Part04.Unary

/-!
# Additive operators ([expr.add])
-/

namespace CppStd.Expressions.Part04

open ArithImpl

variable (A : ArithImpl)

/-- [expr.add]/1: the additive operators `+` and `-` group left-to-right;
each operand shall be a prvalue. -/
inductive AddOp where
  /-- `+`. -/
  | add
  /-- `-`. -/
  | sub
  deriving DecidableEq, Repr

/-- [expr.add]/1: the converted pair of operand types, if both operands have
arithmetic or unscoped enumeration type (usual arithmetic conversions), or the
promoted operand otherwise. Enumeration operands are converted to their
promoted type. -/
def AddOperands.arithmeticConversion (a b : QualType) : Option (QualType × QualType) :=
  let a' := promoted A a
  let b' := promoted A b
  if A.isArithmeticOrUnscopedEnum a && A.isArithmeticOrUnscopedEnum b then
    match a'.ty, b'.ty with
    | .fundamental fa, .fundamental fb =>
        let t := QualType.mk {} (.fundamental (A.uac fa fb))
        some (t, t)
    | _, _ => none
  else if A.isArithmeticOrUnscopedEnum a then some (a', b)
  else if A.isArithmeticOrUnscopedEnum b then some (a, b')
  else some (a, b)

/-- [expr.add]/1: for addition, either both operands shall have arithmetic
type, or one operand shall be a pointer to a completely-defined object type
and the other shall have integral type. -/
def AddOperands.valid (a b : QualType) : Bool :=
  (a.ty.isArithmetic && b.ty.isArithmetic) ||
  (match a.ty with
    | .pointer p => A.isCompletelyDefinedObject p && b.ty.isIntegral
    | _ => false) ||
  (match b.ty with
    | .pointer p => A.isCompletelyDefinedObject p && a.ty.isIntegral
    | _ => false)

/-- [expr.add]/2: for subtraction, one of the following shall hold: both
operands have arithmetic type; both operands are pointers to similar complete
object types; or the left operand is a pointer to a completely-defined object
type and the right operand has integral type. -/
def SubOperands.valid (a b : QualType) : Bool :=
  (a.ty.isArithmetic && b.ty.isArithmetic) ||
  (match a.ty, b.ty with
    | .pointer p, .pointer q => A.isCompleteObject p && A.isCompleteObject q && A.similar p q
    | _, _ => false) ||
  (match a.ty with
    | .pointer p => A.isCompletelyDefinedObject p && b.ty.isIntegral
    | _ => false)

/-- [expr.add]/3: the result of the binary `+` operator is the sum of the
operands; the result of the binary `-` operator is the difference resulting
from the subtraction of the second operand from the first. -/
def AddOp.arithValue (A : ArithImpl) (op : AddOp) (t : Fundamental) (a b : Int) : Int :=
  match op with
  | .add => A.wrap t (a + b)
  | .sub => A.wrap t (a - b)

/-- [expr.add]/4: when an expression `J` that has integral type is added to
or subtracted from an expression `P` of pointer type, the result has the type
of `P`. -/
def AddOp.pointerResultType (_op : AddOp) (P _J : QualType) : QualType := P

/-- [expr.add]/4: pointer arithmetic. If `P` evaluates to a null pointer value
and `J` evaluates to `0`, the result is a null pointer value. -/
def Ptr.addIntegral (as : Arrays) (p : Ptr) (j : Int) : Option Ptr :=
  if p.isNull && j = 0 then some p
  else
    match p with
    | .elem q arr i =>
        if 0 ≤ (i : Int) + j && (i : Int) + j ≤ (as arr : Int) then
          some (.elem q arr (Int.toNat ((i : Int) + j)))
        else none
    | _ => none

/-- [expr.add]/4: `P + J` and `J + P` point to element `i + j` of the array
`x` with `n` elements if `0 ≤ i + j ≤ n`; `P - J` points to element `i - j` if
`0 ≤ i - j ≤ n`; otherwise the behavior is undefined. -/
def Ptr.subIntegral (as : Arrays) (p : Ptr) (j : Int) : Option Ptr :=
  if p.isNull && j = 0 then some p
  else
    match p with
    | .elem q arr i =>
        if 0 ≤ (i : Int) - j && (i : Int) - j ≤ (as arr : Int) then
          some (.elem q arr (Int.toNat ((i : Int) - j)))
        else none
    | _ => none

theorem Ptr.addIntegral_null_zero (as : Arrays) (q : QualType) :
    Ptr.addIntegral as (.null q) 0 = some (.null q) := by
  simp [Ptr.addIntegral, Ptr.isNull]

theorem Ptr.subIntegral_null_zero (as : Arrays) (q : QualType) :
    Ptr.subIntegral as (.null q) 0 = some (.null q) := by
  simp [Ptr.subIntegral, Ptr.isNull]

/-- [expr.add]/4: adding `j` to a pointer to element `i` of an array with
`n` elements yields element `i + j` when in bounds. -/
theorem Ptr.addIntegral_elem (as : Arrays) (q : QualType) (arr i : Nat) (j : Int)
    (h : 0 ≤ (i : Int) + j) (h' : (i : Int) + j ≤ (as arr : Int)) :
    Ptr.addIntegral as (.elem q arr i) j
      = some (.elem q arr (Int.toNat ((i : Int) + j))) := by
  simp [Ptr.addIntegral, Ptr.isNull, h, h']

/-- [expr.add]/4: out-of-bounds pointer arithmetic is undefined. -/
def Ptr.addIntegral_defined (as : Arrays) (p : Ptr) (j : Int) : Prop :=
  (Ptr.addIntegral as p j).isSome = true

/-- [expr.add]/5: the result of subtracting two pointer expressions `P` and
`Q` is a prvalue of type `std::ptrdiff_t`. -/
def Ptr.diffResultType (P : ExprParams) : QualType := .unqual (.fundamental P.ptrdiffT)



/-- [expr.add]/5: if `P` and `Q` both evaluate to null pointer values, the
value is `0`; otherwise, if `P` and `Q` point to array elements `i` and `j` of
the same array object `x`, `P - Q` has the value `i - j` (undefined if that
value is not representable in `std::ptrdiff_t`); otherwise the behavior is
undefined. -/
def Ptr.diff (p q : Ptr) : Option Int :=
  match p, q with
  | .null _, .null _ => some 0
  | .elem _ a i, .elem _ b j => if decide (a = b) then some ((i : Int) - (j : Int)) else none
  | _, _ => none

theorem Ptr.diff_null : Ptr.diff (.null p) (.null q) = some 0 := rfl

theorem Ptr.diff_same (pa qa : QualType) (arr i j : Nat) :
    Ptr.diff (.elem pa arr i) (.elem qa arr j) = some ((i : Int) - (j : Int)) := by
  simp [Ptr.diff]

theorem Ptr.diff_different (pa qa : QualType) (a b : Nat) (i j : Nat) (h : a ≠ b) :
    Ptr.diff (.elem pa a i) (.elem qa b j) = none := by
  simp [Ptr.diff, h]

/-- [expr.add]/5: `P - Q` is undefined if `i - j` is not in the range of
representable values of `std::ptrdiff_t`. -/
def Ptr.diff_representable (I : Implementation) (P : ExprParams) (i j : Int) : Prop :=
  I.representable P.ptrdiffT (i - j)

/-- [expr.add]/6: for addition or subtraction, if the expressions `P` or `Q`
have type "pointer to `cv T`", where `T` and the array element type are not
similar, the behavior is undefined. -/
def AddOp.notSimilar (elementType pointerTarget : QualType) : Prop :=
  A.similar elementType pointerTarget = true

end CppStd.Expressions.Part04
