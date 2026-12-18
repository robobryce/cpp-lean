import CppStd.Expressions.Part01.Params
import CppStd.Expressions.Part01.Qual

/-!
# [expr], [expr.pre], [expr.prop], [basic.lval]: expressions and value categories

The general notions of expressions ([expr]/1–6), the preamble ([expr.pre]),
the properties of expressions ([expr.prop]) and the value-category taxonomy
([basic.lval]/1–12).
-/

namespace CppStd.Expressions.Part01

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Expressions ([expr]) -/

/-- The operators of [expr.compound] that the unit needs to classify
expressions; `other` covers the remaining operators. -/
inductive Operator where
  /-- Unary `+` ([expr.unary.op]). -/
  | unaryPlus
  /-- Unary `-` ([expr.unary.op]). -/
  | unaryMinus
  /-- Binary `+` ([expr.add]). -/
  | add
  /-- Binary `-` ([expr.add]). -/
  | sub
  /-- `*`, `/`, `%` ([expr.mul]). -/
  | mul | div | rem
  /-- Any other operator. -/
  | other (name : String)
  deriving Repr, DecidableEq

/-- An expression: an operator applied to operands ([expr]/1: "a sequence of
operators and operands that specifies a computation"). Leaves (`none`) are
literals, names and other primary expressions ([expr.prim]). -/
inductive Expr where
  /-- A primary expression with the given type and value category. -/
  | atom (name : String) (ty : QualType) (cat : ValueCategory)
  /-- An operator applied to its operands. -/
  | op (op : Operator) (args : List Expr)

namespace Expr

/-- [expr]/1: an expression can result in a value (its type, `some` for a
non-`void` expression) and can cause side effects (modelled as a flag that the
evaluation of the expression sets). -/
structure Value where
  /-- The type of the expression; `none` for expressions of type `void`. -/
  ty : Option QualType
  /-- Whether evaluating the expression may have side effects. -/
  hasSideEffect : Bool := false

/-- The type of an expression as an `Option`: `none` for `cv void`. -/
def typeOf : Expr → Option QualType
  | atom _ ty c => if ty.ty.isVoid then none else some ty
  | op _ _ => none

/-- The value category of an atom. -/
def catOf : Expr → ValueCategory
  | atom _ _ c => c
  | op _ _ => .prvalue

end Expr

/-- [expr]/2 (note): operators can be overloaded for class and enumeration
types; a use of an overloaded operator is a function call whose rules of
operand type and value category are those of function calls. -/
structure Overloadable where
  /-- Whether the operator can be overloaded at all (`true` for every
  operator except `::`, `.` and `.*`, [over.oper]/1). -/
  overloadable : Operator → Bool
  /-- The operands of class or enumeration type make the operator a
  candidate for a user-defined operator function. -/
  hasClassOrEnumOperand : List Expr → Bool
  /-- A use of an overloaded operator is a function call: it has the
  operand type and value category requirements of a function call, not of
  the built-in operator. -/
  asFunctionCall : ∀ op args, overloadable op = true → hasClassOrEnumOperand args = true →
    Expr.catOf (.op op args) = .prvalue

/-- [expr]/3: operator overloading shall not modify the rules for the
built-in operators; a built-in operator is selected only when no user-defined
conversion of the operands is needed, otherwise the conversions are applied
first. -/
def Overloadable.builtInSelected (o : Overloadable) (op : Operator) (args : List Expr) : Bool :=
  o.overloadable op = false || o.hasClassOrEnumOperand args = false

/-- [expr]/4: an arithmetic expression is a unary plus or minus, an addition
or subtraction, or a multiplication, division or remainder expression in
which every (possibly converted) operand is of arithmetic type. -/
def isArithmeticOperator : Operator → Bool
  | .unaryPlus | .unaryMinus | .add | .sub | .mul | .div | .rem => true
  | .other _ => false

/-- [expr]/4: `true` for arithmetic expressions. -/
def isArithmeticExpression (e : Expr) : Bool :=
  match e with
  | .op op args => isArithmeticOperator op && args.all (fun a => match a.typeOf with | some t => t.ty.isArithmetic | none => false)
  | .atom _ _ _ => false

/-- [expr]/4 note: compound assignment is defined in terms of arithmetic
expressions but is not itself an arithmetic expression (it is not in the list
of [expr]/4). -/
theorem compoundAssign_notArithmetic (s : String) (a b : Expr) :
    isArithmeticExpression (.op (.other s) [a, b]) = false := by simp [isArithmeticExpression, isArithmeticOperator]

/-- [expr]/4: the behavior of evaluating an arithmetic expression is
undefined if the mathematical result is neither representable in the range of
its type nor an infinity or NaN among the values of the type. -/
def ArithmeticUB (I : Implementation) (resultTy : Fundamental) (mathResult : Int) : BehaviorClass :=
  if I.representable resultTy mathResult then .defined else .undefined

/-- [expr]/5 note: the implementation can regroup floating-point... only
where the operators really are associative or commutative; for integers with
wrap-around (reversible) overflow on `lp64`, the regroupings of the note give
the same result modulo 2^32. -/
theorem note_regrouping_wraparound (a b : Int) :
    (((a + 32760) + b + 5) % (2 ^ (32 : Nat)) : Int) = (((a + b) + 32765) % (2 ^ (32 : Nat)) : Int) ∧
    (((a + 32760) + b + 5) % (2 ^ (32 : Nat)) : Int) = (((a + 32765) + b) % (2 ^ (32 : Nat)) : Int) ∧
    (((a + 32760) + b + 5) % (2 ^ (32 : Nat)) : Int) = ((a + (b + 32765)) % (2 ^ (32 : Nat)) : Int) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Int.add_assoc, Int.add_comm, Int.add_left_comm]

/-- [expr]/6: the values of floating-point operands and the results of
floating-point expressions may be represented with greater precision and range
than that required by the type. This is a licence, not a requirement, so it
is a parameter of the implementation: the extra precision (in bits) and
extra range (in exponent bits) used for each floating-point type, `0` for
the minimal representation. -/
structure ExtendedFPRange where
  /-- Extra precision bits used to hold values of each type. -/
  extraPrecision : Fundamental → Nat
  /-- Extra exponent bits used to hold values of each type. -/
  extraRange : Fundamental → Nat
  /-- Only floating-point types get extra precision or range. -/
  only_fp : ∀ t, t.isFloatingPoint = false → extraPrecision t = 0 ∧ extraRange t = 0

/-- [expr]/6: the types are not changed by the extended representation; a
floating-point operand of type `t` still has type `t`. -/
theorem fp_operand_type_unchanged (t : Fundamental) (ht : t.isFloatingPoint = true) (R : ExtendedFPRange) :
    (Expr.atom "x" (.mk CV.none (.fundamental t)) .prvalue).typeOf = some (.mk CV.none (.fundamental t)) := by
  cases t <;> simp_all [Expr.typeOf, CppType.isVoid, Fundamental.isFloatingPoint, QualType.ty]

/-! ## Preamble ([expr.pre]) -/

/-- [expr.pre]: the grammar of expressions is summarized as a precedence
ordering of the operator groups, lowest to highest, derived from the
grammar of [expr.compound] and [expr.prim]. -/
def precedenceLevels : List (List String) :=
  [["conditional"], ["logical-or"], ["logical-and"], ["inclusive-or"], ["exclusive-or"],
   ["and"], ["equality"], ["relational"], ["shift"], ["additive"], ["multiplicative"],
   ["pm"], ["unary", "sizeof", "new", "delete"], ["cast"], ["postfix"], ["primary"]]

/-- [expr.pre] footnote: the precedence of operators is derived from the
grammar; here, an operator binds tighter than the operators to its left in
`precedenceLevels`. -/
def bindsTighter (op1 op2 : String) : Bool :=
  match (precedenceLevels.findIdx? (·.contains op1)), (precedenceLevels.findIdx? (·.contains op2)) with
  | some i, some j => i > j
  | _, _ => false

#guard bindsTighter "additive" "logical-or"
#guard bindsTighter "multiplicative" "additive"
#guard !bindsTighter "logical-or" "additive"

/-! ## Value categories ([basic.lval]) -/

namespace Expr

/-- The value category of an expression ([basic.lval]/2). -/
def category (e : Expr) : ValueCategory :=
  match e with
  | atom _ _ c => c
  | op _ _ => .prvalue

/-- [basic.lval]/1: a *glvalue* is an expression whose evaluation determines
the identity of an object, function, non-static data member or direct base
class relationship; an *lvalue* is a glvalue that is not an xvalue, an
*xvalue* a glvalue denoting an object whose resources can be reused. -/
def isGlvalue (e : Expr) : Bool := (category e).isGlvalue

/-- [basic.lval]/1: a *prvalue* is an expression whose evaluation initializes
an object or computes a value, or an expression of type `cv void`. -/
def isPrvalue (e : Expr) : Bool := category e = .prvalue

/-- [basic.lval]/1: an *rvalue* is a prvalue or an xvalue. -/
def isRvalue (e : Expr) : Bool := (category e).isRvalue

/-- [basic.lval]/2: every expression belongs to exactly one of the three
fundamental categories; its value category is that category. -/
theorem category_total (e : Expr) : e.category = .lvalue ∨ e.category = .xvalue ∨ e.category = .prvalue := by
  cases e.category <;> simp

/-- [basic.lval]/1: an lvalue is a glvalue that is not an xvalue. -/
theorem lvalue_iff (e : Expr) : e.category = .lvalue ↔ e.isGlvalue = true ∧ e.category ≠ .xvalue := by
  cases e with
  | atom n t c => cases c <;> simp [isGlvalue, ValueCategory.isGlvalue, category]
  | op o a => simp [isGlvalue, ValueCategory.isGlvalue, category]

/-- [basic.lval]/1: an rvalue is a prvalue or an xvalue. -/
theorem rvalue_iff (e : Expr) : e.isRvalue = true ↔ e.category = .prvalue ∨ e.category = .xvalue := by
  cases e with
  | atom n t c => cases c <;> simp [isRvalue, ValueCategory.isRvalue, category]
  | op o a => simp [isRvalue, ValueCategory.isRvalue, category]

end Expr

/-- [basic.lval]/4 (note): the ways an expression is an xvalue. -/
inductive IsXValue : Expr → Prop where
  /-- A move-eligible id-expression or splice-expression
  ([expr.prim.id.unqual], [expr.prim.splice]). -/
  | moveEligible (e : Expr) : IsXValue e
  /-- The result of calling a function whose return type is an rvalue reference
  to object type ([expr.call]). -/
  | callRvalueRef (f : String) (ret : QualType) (h : ret.ty.isReference = true) :
      IsXValue (.atom f ret .xvalue)
  /-- A cast to an rvalue reference to object type ([expr.type.conv] etc.). -/
  | castRvalueRef (e : Expr) (T : QualType) (h : T.ty.isReference = true) :
      IsXValue (.atom "cast" T .xvalue)
  /-- A subscripting operation with an xvalue array operand ([expr.sub]). -/
  | subscript (arr : Expr) (h : IsXValue arr) : IsXValue (.op (.other "[]") [arr])
  /-- A class member access designating a non-static data member of
  non-reference type in which the object expression is an xvalue ([expr.ref]). -/
  | memberAccess (obj : Expr) (m : QualType) (h : IsXValue obj) : IsXValue (.op (.other ".") [obj])
  /-- A `.*` expression whose first operand is an xvalue and whose second is a
  pointer to data member ([expr.mptr.oper]). -/
  | ptrToMember (obj : Expr) (h : IsXValue obj) : IsXValue (.op (.other ".*") [obj])

/- [basic.lval]/4 example: `f()`, `f().m`, `static_cast<A&&>(a)` and `a + a`
are xvalues; the named rvalue reference `ar` is an lvalue. -/
#guard (Expr.atom "f()" (.mk CV.none (.fundamental .int)) .xvalue).category == .xvalue
#guard (Expr.atom "ar" (.mk CV.none (.fundamental .int)) .lvalue).category == .lvalue

/-- [basic.lval]/5: the *result* of a glvalue is the entity denoted by the
expression; the result of a prvalue is the value it stores into its context
(`none` for a prvalue of type `cv void`, which has no result); the *result
object* of a prvalue is the object initialized by the prvalue. -/
def Expr.result (e : Expr) : Option QualType :=
  if e.isGlvalue then e.typeOf else e.typeOf

/-- [basic.lval]/5: a prvalue of type `cv void` has no result and no result
object. -/
theorem result_void (n : String) : (Expr.atom n (.mk CV.c (.fundamental .void)) .prvalue).result = none := by
  simp [Expr.result, Expr.isGlvalue, Expr.typeOf, CppType.isVoid, ValueCategory.isGlvalue, Expr.category,
    QualType.ty]

/-- [basic.lval]/7: unless otherwise specified ([expr.reinterpret.cast],
[expr.const.cast]), a prvalue that is not the result of the lvalue-to-rvalue
conversion and appears as an operand of an operator has the temporary
materialization conversion applied, yielding an xvalue. -/
def materializedOperand (e : Expr) : Expr :=
  match e with
  | Expr.atom n ty .prvalue => Expr.atom n ty .xvalue
  | e => e

theorem materializedOperand_xvalue (n : String) (ty : QualType) :
    (materializedOperand (Expr.atom n ty .prvalue)).category = .xvalue := rfl

theorem materializedOperand_id (e : Expr) (h : e.isPrvalue = false) : materializedOperand e = e := by
  cases e with
  | atom n ty c => cases c <;> simp_all [materializedOperand, Expr.isPrvalue, Expr.category]
  | op op args => rfl

/-- [basic.lval]/9: unless otherwise indicated, a prvalue shall have
complete type or `void`; if it has class type or array of class type the
class shall not be abstract. A glvalue shall not have type `cv void`. -/
def PrvalueWellFormed (complete : Complete) (abstract : Abstract) (e : Expr) : Requirement where
  holds := ∀ t, e.typeOf = some t → complete t.ty = true ∨ t.ty.isVoid = true ∧
    ∀ c, t.ty = .class_ c → abstract c = false
  onViolation := .illFormed

/-- [basic.lval]/9: a glvalue shall not have type `cv void`. -/
def glvalueNotVoid (e : Expr) : Requirement where
  holds := e.isGlvalue = true → ∀ t, e.typeOf = some t → t.ty.isVoid = false
  onViolation := .illFormed

/-- [basic.lval]/10: an lvalue is *modifiable* unless its type is
const-qualified or is a function type. -/
def isModifiableLvalue (e : Expr) : Bool :=
  e.category = .lvalue && !(e.typeOf.map (fun t => t.cv.const || t.ty.isFunction)).getD true

/- [basic.lval]/10 checks: an `int` lvalue is modifiable, a `const int` lvalue
and a function lvalue are not. -/
#guard isModifiableLvalue (Expr.atom "a" (.mk CV.none (.fundamental .int)) .lvalue)
#guard !isModifiableLvalue (Expr.atom "c" (.mk CV.c (.fundamental .int)) .lvalue)
#guard !isModifiableLvalue (Expr.atom "f" (.mk CV.none (.function (.mk CV.none (.fundamental .int)) [] false CV.none none false)) .lvalue)

/-- [basic.lval]/11: an object of dynamic type `T_obj` is *type-accessible*
through a glvalue of type `T_ref` if `T_ref` is similar to `T_obj`, to the
signed or unsigned type corresponding to `T_obj`, or to a `char`,
`unsigned char` or `std::byte` type. -/
def typeAccessible (byte : EntityId) (T_obj T_ref : QualType) : Prop :=
  QualType.similar T_ref T_obj ∨
    (∃ t : Fundamental, T_obj.ty = .fundamental t ∧
      (QualType.similar T_ref (.mk CV.none (.fundamental t.toUnsigned)) ∨
        QualType.similar T_ref (.mk CV.none (.fundamental t.toSigned)))) ∨
    T_ref.ty = .fundamental .char ∨ T_ref.ty = .fundamental .unsignedChar ∨
    T_ref.ty = .enum byte

/-- [basic.lval]/11: accessing the stored value of an object through a glvalue
through which it is not type-accessible is undefined behavior
([expr.basic.lvalue.strict.aliasing.violation]). -/
def strictAliasing (byte : EntityId) (T_obj T_ref : QualType) (h : ¬ typeAccessible byte T_obj T_ref) :
    BehaviorClass := .undefined

/-- [basic.lval]/11: access through a glvalue through which the object is
type-accessible is defined. -/
def strictAliasingOk (byte : EntityId) (T_obj T_ref : QualType) (h : typeAccessible byte T_obj T_ref) :
    BehaviorClass := .defined

/-- [basic.lval]/11: invoking a defaulted copy/move constructor or assignment
operator of a union `U` with a glvalue argument that does not denote an object
of type `cv U` within its lifetime is undefined. -/
def unionDefaultedMemberArg (denotesU : Bool) : BehaviorClass :=
  if denotesU then .defined else .undefined

/-- The type `T` that an expression of type "reference to `T`" is adjusted
to ([basic.lval]/12). -/
def referent (ty : CppStd.QualType) : CppStd.QualType :=
  match ty.ty with
  | CppStd.CppType.reference _ r => r
  | _ => ty

/-- [basic.lval]/12: an expression initially of type "reference to `T`" is
adjusted to `T` prior to any further analysis; the value category is not
altered. -/
def adjustReference (e : Expr) : Expr :=
  match e with
  | Expr.atom n ty c => if ty.ty.isReference then Expr.atom n (referent ty) c else Expr.atom n ty c
  | e => e

theorem adjustReference_category (e : Expr) : (adjustReference e).category = e.category := by
  cases e with
  | op op args => simp [adjustReference]
  | atom n ty c =>
      by_cases h : ty.ty.isReference = true
      · simp [adjustReference, h, Expr.category]
      · simp [adjustReference, h, Expr.category]

end CppStd.Expressions.Part01
