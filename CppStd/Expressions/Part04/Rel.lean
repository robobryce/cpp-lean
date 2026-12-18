import CppStd.Expressions.Part04.Add

/-!
# Relational operators ([expr.rel])
-/

namespace CppStd.Expressions.Part04

open ArithImpl

variable (A : ArithImpl)

/-- [expr.rel]/1: the relational operators `<`, `>`, `<=`, `>=` group
left-to-right. -/
inductive RelOp where
  /-- `<`. -/
  | lt
  /-- `>`. -/
  | gt
  /-- `<=`. -/
  | le
  /-- `>=`. -/
  | ge
  deriving DecidableEq, Repr

/-- [expr.rel]/1: the lvalue-to-rvalue and function-to-pointer standard
conversions are performed on the operands; if one of the operands is a
pointer, the array-to-pointer conversion is performed on the other operand. -/
def RelOperands.converted (_P : ExprParams) (a b : TypedExpr) (otherIsPointer : Bool) : QualType × QualType :=
  let conv (e : TypedExpr) : QualType :=
    match e.ty.ty with
    | .array elem _ => if otherIsPointer then .mk {} (.pointer elem) else e.ty
    | .function r ps v cv rf ne => .mk {} (.pointer (.mk {} (.function r ps v cv rf ne)))
    | _ => e.ty
  (conv a, conv b)

/-- [expr.rel]/2: the converted operands shall have arithmetic, enumeration or
pointer type; the operators all yield `false` or `true`. The type of the result
is `bool`. -/
def RelOperands.valid (_P : ExprParams) (a b : QualType) : Bool :=
  (a.ty.isArithmetic || a.ty.isEnum || a.ty.isPointer) &&
    (b.ty.isArithmetic || b.ty.isEnum || b.ty.isPointer)

/-- [expr.rel]/2: the result type. -/
def RelOp.resultType : QualType := .unqual (.fundamental .bool)

theorem RelOp.resultType_bool : RelOp.resultType = .unqual (.fundamental .bool) := rfl

/-- [expr.rel]/3: the usual arithmetic conversions are performed on operands
of arithmetic or enumeration type. If both converted operands are pointers,
pointer conversions, function pointer conversions and qualification conversions
are performed to bring them to their composite pointer type. After
conversions, the operands shall have the same type. -/
def RelOperands.commonType (A : ArithImpl) (a b : QualType) : Option QualType :=
  if a.ty.isPointer && b.ty.isPointer then
    A.compositePtrType a b
  else if A.isArithmeticOrUnscopedEnum a && A.isArithmeticOrUnscopedEnum b then
    match (promoted A a).ty, (promoted A b).ty with
    | .fundamental fa, .fundamental fb => some (.mk {} (.fundamental (A.uac fa fb)))
    | _, _ => none
  else if a.ty.isEnum && b.ty.isEnum then
    some a
  else none

theorem RelOperands.commonType_same_pointer (A : ArithImpl) (a : QualType)
    (h : a.ty.isPointer = true) :
    RelOperands.commonType A a a = some a := by
  have h' : (a.ty.isPointer || a.ty.isMemberPointer) = true := by simp [h]
  simp [RelOperands.commonType, A.compositePtrType_same a h', h]

/-- [expr.rel]/4: the result of comparing unequal pointers to objects is
defined in terms of an ordering relation consistent with the following rules: if
two pointers point to different elements of the same array, or to subobjects
thereof, the pointer to the element with the higher subscript is required to
compare greater; if two pointers point to different non-static data members of
the same object, or to subobjects of such members, recursively, the pointer to
the later declared member is required to compare greater provided neither
member is a subobject of zero size and their class is not a union; otherwise,
neither pointer is required to compare greater than the other. -/
inductive PointerComparison where
  /-- Pointers to different elements of the same array: the one with the
  higher subscript compares greater. -/
  | sameArray (arr : Nat) (i j : Nat)
  /-- Pointers to different non-static data members of the same object: the one
  to the later declared member compares greater, provided neither member is a
  subobject of zero size and their class is not a union. -/
  | sameObjectMembers (obj : Nat) (m n : Nat)
  /-- Otherwise: neither pointer is required to compare greater than the
  other. -/
  | incomparable
  deriving DecidableEq, Repr

/-- [expr.rel]/4: the ordering relation on pointers. -/
def PointerCompare.gt : PointerComparison → Option Bool
  | .sameArray _ i j => some (i > j)
  | .sameObjectMembers _ m n => some (m > n)
  | .incomparable => none

/-- [expr.rel]/4: consistency of the ordering with equality: pointers to
the same element compare equal. -/
theorem PointerCompare.gt_irrefl (arr i : Nat) : PointerCompare.gt (.sameArray arr i i) = some false := by
  simp [PointerCompare.gt]

/-- [expr.rel]/4: for pointers to elements of the same array, the pointer with
the higher subscript compares greater. -/
def Ptr.compareGreater (p q : Ptr) : Option Bool :=
  match p, q with
  | .elem _ a i, .elem _ b j =>
      if decide (a = b) then some (i > j) else none
  | _, _ => none

theorem Ptr.compareGreater_same (pq : QualType) (a i j : Nat) (h : i > j) :
    Ptr.compareGreater (.elem pq a i) (.elem pq a j) = some true := by
  simp [Ptr.compareGreater, h]

theorem Ptr.compareGreater_diff (pa qa : QualType) (a b i j : Nat) (h : a ≠ b) :
    Ptr.compareGreater (.elem pa a i) (.elem qa b j) = none := by
  simp [Ptr.compareGreater, h]

/-- [expr.rel]/5: if two operands `p` and `q` compare equal, `p<=q` and
`p>=q` both yield `true` and `p<q` and `p>q` both yield `false`. -/
def RelOp.ofCompareEqual : RelOp → Bool
  | .lt => false
  | .gt => false
  | .le => true
  | .ge => true

/-- [expr.rel]/5: otherwise, if a pointer to object `p` compares greater than
a pointer `q`, `p>=q`, `p>q`, `q<=p`, and `q<p` all yield `true` and `p<=q`,
`p<q`, `q>=p`, and `q>p` all yield `false`. -/
def RelOp.greaterLeft : RelOp → Bool
  | .lt => false
  | .gt => true
  | .le => false
  | .ge => true

/-- Swapping the operands of a relational operator. -/
def RelOp.swap : RelOp → RelOp
  | .lt => .gt
  | .gt => .lt
  | .le => .ge
  | .ge => .le

/-- [expr.rel]/5: `q <= p`, `q < p` when `p` compares greater than `q`. -/
def RelOp.greaterRight (pGreaterThanQ : RelOp → Bool) : RelOp → Bool := fun op =>
  pGreaterThanQ (RelOp.swap op)

/-- [expr.rel]/5: otherwise, the result of each of the operators is
unspecified. -/
inductive RelResult where
  /-- The specified value. -/
  | value (b : Bool)
  /-- Unspecified. -/
  | unspecified
  deriving DecidableEq, Repr

/-- [expr.rel]/5: the result of a relational operator on pointers. -/
def RelOp.pointerResult (eq greater : Option Bool) (op : RelOp) : RelResult :=
  match eq, greater with
  | some true, _ => .value (RelOp.ofCompareEqual op)
  | some false, some true => .value (RelOp.greaterLeft op)
  | some false, some false => .value (RelOp.greaterRight RelOp.greaterLeft op)
  | _, _ => .unspecified

theorem pointerResult_equal (op : RelOp) :
    RelOp.pointerResult (some true) none op = .value (RelOp.ofCompareEqual op) := by
  cases op <;> simp [RelOp.pointerResult]

/-- Whether a relational result is specified. -/
def RelResult.isSpecified : RelResult → Bool
  | .value _ => true
  | .unspecified => false

/-- [expr.rel]/5: for equal pointers the result is specified: `<` and `>`
yield `false`, `<=` and `>=` yield `true`. -/
theorem pointerResult_equal_specified (op : RelOp) :
    (RelOp.pointerResult (some true) none op).isSpecified = true := by
  cases op <;> simp [RelOp.pointerResult, RelResult.isSpecified]

/-- [expr.rel]/6: if both operands (after conversions) are of arithmetic or
enumeration type, each of the operators yields `true` if the specified
relationship is true and `false` if it is false. -/
def RelOp.integralValue (op : RelOp) (a b : Int) : Bool :=
  match op with
  | .lt => a < b
  | .gt => b < a
  | .le => a ≤ b
  | .ge => b ≤ a

theorem integralValue_lt (a b : Int) : RelOp.integralValue .lt a b = decide (a < b) := by
  simp [RelOp.integralValue]

/-- [expr.rel]/6: floating-point comparison: `<` is `FP.lt`, `>` is `FP.gt`,
`<=` is `<` or equivalent, `>=` is `>` or equivalent. -/
def RelOp.floatingValue (op : RelOp) (a b : FP) : Bool :=
  match op with
  | .lt => FP.lt a b
  | .gt => FP.gt a b
  | .le => FP.lt a b || FP.equivalent a b
  | .ge => FP.gt a b || FP.equivalent a b

theorem floatingValue_nan_false (op : RelOp) (a b : FP) (h : a.isNaN || b.isNaN) :
    RelOp.floatingValue op a b = false := by
  have h' : (b.isNaN || a.isNaN) = true := by rw [Bool.or_comm]; exact h
  cases op <;> simp [RelOp.floatingValue, FP.lt_nan a b h, FP.lt_nan b a h', FP.gt,
    FP.equivalent_nan a b h]

end CppStd.Expressions.Part04
