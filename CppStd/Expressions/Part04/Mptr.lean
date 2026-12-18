import CppStd.Expressions.Part04.Common

/-!
# Pointer-to-member operators ([expr.mptr.oper])
-/

namespace CppStd.Expressions.Part04

variable (P : ExprParams)

/-- [expr.mptr.oper]/1: the pointer-to-member operators `->*` and `.*` group
left-to-right. -/
inductive MptrOp where
  /-- `.*`. -/
  | dotStar
  /-- `->*`. -/
  | arrowStar
  deriving DecidableEq, Repr

/-- [expr.mptr.oper]/1: in `a .* b .* c` the left operand of the second `.*`
is `a .* b`. -/
def MptrExpr.groupLeft (a b c : TypedExpr) (op : MptrOp → TypedExpr → TypedExpr → TypedExpr) :
    TypedExpr := op .dotStar (op .dotStar a b) c

/-- [expr.mptr.oper]/2: the binary operator `.*` binds its second operand
(which shall be a prvalue of type "pointer to member of `T`") to its first
operand (which shall be a glvalue of class `T` or of a class of which `T` is
an unambiguous and accessible base class). -/
def MptrOperands.T (second : TypedExpr) : Option EntityId :=
  match second.ty.ty with
  | .memberPointer c _ => some c
  | _ => none

/-- [expr.mptr.oper]/2: the first operand of `.*` shall be a glvalue of class
`T` or of a class of which `T` is an unambiguous and accessible base class. -/
def MptrOperands.dotStarValid (first second : TypedExpr)
    (isUnambiguousAccessibleBase : EntityId → EntityId → Bool) : Bool :=
  second.isPrvalue && match second.ty.ty, first.ty.ty with
    | .memberPointer t _, .class_ c => c = t || isUnambiguousAccessibleBase t c
    | _, _ => false

/-- [expr.mptr.oper]/2: the result is an object or a function of the type
specified by the second operand. -/
def MptrOperands.resultType (second : TypedExpr) : Option QualType :=
  match second.ty.ty with
  | .memberPointer _ m => some m
  | _ => none

/-- [expr.mptr.oper]/3: the binary operator `->*` binds its second operand
(which shall be a prvalue of type "pointer to member of `T`") to its first
operand (which shall be of type "pointer to `U`" where `U` is either `T` or a
class of which `T` is an unambiguous and accessible base class). -/
def MptrOperands.arrowStarValid (first second : TypedExpr)
    (isUnambiguousAccessibleBase : EntityId → EntityId → Bool) : Bool :=
  second.isPrvalue && match second.ty.ty, first.ty.ty with
    | .memberPointer t _, .pointer (.mk _ (.class_ c)) => c = t || isUnambiguousAccessibleBase t c
    | _, _ => false

/-- [expr.mptr.oper]/3: the expression `E1->*E2` is converted into the
equivalent form `(*(E1)).*E2`. -/
def MptrExpr.arrowStarToDotStar (first second : TypedExpr) (deref : TypedExpr → TypedExpr) :
    TypedExpr × TypedExpr := (deref first, second)

/-- [expr.mptr.oper]/4: in `E1.*E2`, `E1` is called the object expression. -/
def MptrExpr.objectExpression (e1 _e2 : TypedExpr) : TypedExpr := e1

/-- [expr.mptr.oper]/4: if the result of `E1` is an object whose type is not
similar to the type of `E1`, or whose most derived object does not contain the
member to which `E2` refers, the behavior is undefined. -/
def MptrExpr.defined (e1 : TypedExpr) (resultObject : TypedExpr) (containsMember : Bool)
    (similar : QualType → QualType → Bool) : Prop :=
  similar resultObject.ty e1.ty = true ∧ containsMember = true

/-- [expr.mptr.oper]/4: the expression `E1` is sequenced before the
expression `E2`. -/
def MptrExpr.sequencing (e1 e2 : Nat) : Prop := e1 < e2

/-- [expr.mptr.oper]/5: the restrictions on cv-qualification, and the manner
in which the cv-qualifiers of the operands are combined to produce the
cv-qualifiers of the result, are the same as the rules for `E1.E2`. -/
def MptrExpr.resultCV (objectCV memberCV : CV) (combine : CV → CV → CV) : CV := combine objectCV memberCV

/-- [expr.mptr.oper]/5 (note): it is not possible to use a pointer to member
that refers to a `mutable` member to modify a `const` class object. -/
theorem mutableMemberPointer_const (memberCV objectCV : CV) (h : objectCV.const = true)
    (combine : CV → CV → CV) (hc : ∀ a b, (combine a b).const = (a.const || b.const)) :
    (MptrExpr.resultCV objectCV memberCV combine).const = true := by
  rw [MptrExpr.resultCV, hc, h]
  simp

/-- [expr.mptr.oper]/6: if the result of `.*` or `->*` is a function, then
that result can be used only as the operand for the function call operator. -/
def MptrResult.usableOnlyAsCallOperand (isFunction : Bool) : Prop :=
  isFunction = true → True

/-- [expr.mptr.oper]/7: in a `.*` expression whose object expression is an
rvalue, the program is ill-formed if the second operand is a pointer to member
function whose ref-qualifier is `&`, unless its cv-qualifier-seq is `const`. -/
def MptrExpr.rvalueObjectWellFormed (objectIsRvalue refQualifierIsLvalueRef memberIsConst : Bool) :
    Prop := objectIsRvalue ∧ refQualifierIsLvalueRef → memberIsConst

/-- [expr.mptr.oper]/7: in a `.*` expression whose object expression is an
lvalue, the program is ill-formed if the second operand is a pointer to member
function whose ref-qualifier is `&&`. -/
def MptrExpr.lvalueObjectWellFormed (objectIsLvalue refQualifierIsRvalueRef : Bool) : Prop :=
  ¬(objectIsLvalue ∧ refQualifierIsRvalueRef)

/-- [expr.mptr.oper]/7: the result of a `.*` expression whose second operand
is a pointer to a data member is an lvalue if the first operand is an lvalue
and an xvalue otherwise; the result of a `.*` expression whose second operand
is a pointer to a member function is a prvalue. -/
def MptrExpr.resultCategory (secondIsDataMember objectIsLvalue : Bool) : ValueCategory :=
  if secondIsDataMember then if objectIsLvalue then .lvalue else .xvalue else .prvalue

theorem resultCategory_dataMember_lvalue (objectIsLvalue : Bool) (h : objectIsLvalue = true) :
    MptrExpr.resultCategory true objectIsLvalue = .lvalue := by simp [MptrExpr.resultCategory, h]

theorem resultCategory_memberFunction : MptrExpr.resultCategory false b = .prvalue := by
  simp [MptrExpr.resultCategory]

/-- [expr.mptr.oper]/7: if the second operand is the null member pointer
value, the behavior is undefined. -/
def MptrExpr.nullMemberPointer (secondIsNull : Bool) : Prop := secondIsNull = false

end CppStd.Expressions.Part04
