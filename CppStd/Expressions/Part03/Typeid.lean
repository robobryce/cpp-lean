import CppStd.Expressions.Part03.DynamicCast

/-!
# [expr.typeid] Type identification
-/

namespace CppStd.Expressions.Part03

open CppStd.Grammar

#guard rules.find? "typeid-expression" == some ⟨"typeid-expression", "expr.typeid",
  [[.t "typeid", .t "(", .nt "expression", .t ")"], [.t "typeid", .t "(", .nt "type-id", .t ")"]]⟩

/-- The operand of a `typeid` expression. -/
inductive TypeIdOperand where
  /-- `typeid(expression)`. -/
  | expr (e : Expr)
  /-- `typeid(type-id)`. -/
  | type (T : QualType)
  deriving Inhabited

/-- Why a `typeid` expression is ill-formed. -/
inductive TypeIdError where
  /-- No declaration of `std::type_info` precedes the `typeid` expression
  ([expr.typeid]/9). -/
  | noTypeInfoDeclared
  /-- The operand is a (possibly cv-qualified) class type or reference to one
  whose class is not completely defined ([expr.typeid]/2). -/
  | incompleteClass (c : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- The static type represented by the result ([expr.typeid]/5, /6, /7):
the cv-unqualified static type of the expression (ignoring lvalue-to-rvalue,
array-to-pointer and function-to-pointer conversions; for `typeid(T)`, the
cv-unqualified type, with a reference stripped). -/
def representedType : TypeIdOperand → QualType
  | .expr e => QualType.unqualified ((QualType.referent? e.ty).getD e.ty)
  | .type T => QualType.unqualified ((QualType.referent? T).getD T)

/-- The id of the class `std::type_info` in the environment. -/
def typeInfoClass : EntityId := cls 100

/-- [expr.typeid]/1: the result is an lvalue of static type
`const std::type_info`. -/
def typeInfoType : QualType := .mk CV.c (.class_ typeInfoClass)

/-- Whether the dynamic type of a `typeid` operand is used ([expr.typeid]/4):
only for a glvalue of polymorphic class type. -/
def usesDynamicType (E : Env) : TypeIdOperand → Bool
  | .expr e => e.isGlvalue && (match CppType.classId? e.ty.ty with
    | some c => E.graph.isPolymorphic c
    | none => false)
  | .type _ => false

/-- Whether the operand throws `std::bad_typeid` ([expr.typeid]/3): the
expression is a possibly-parenthesized `*p` where `p` evaluates to a null
pointer value. -/
def throwsBadTypeId (isNullDeref : Bool) : TypeIdOperand → Bool
  | .expr _ => isNullDeref
  | .type _ => false

/-- [expr.typeid]/2 and /9: well-formedness. `typeInfoDeclared` tells whether
a declaration of `std::type_info` precedes the expression. -/
def checkTypeId (E : Env) (typeInfoDeclared : Bool) (o : TypeIdOperand) : Except TypeIdError Unit :=
  if typeInfoDeclared then
    match o with
    | .expr e =>
      match CppType.classId? ((QualType.referent? e.ty).getD e.ty).ty with
      | some c => if E.graph.isComplete c then return () else throw (.incompleteClass c)
      | none => return ()
    | .type T =>
      match CppType.classId? ((QualType.referent? T).getD T).ty with
      | some c => if E.graph.isComplete c then return () else throw (.incompleteClass c)
      | none => return ()
  else throw .noTypeInfoDeclared

/-- A non-dereference never throws `std::bad_typeid`. -/
theorem throwsBadTypeId_false (o : TypeIdOperand) : throwsBadTypeId false o = false := by
  cases o <;> simp [throwsBadTypeId]

/-- The outcome of evaluating a `typeid` expression. -/
inductive TypeIdOutcome where
  /-- Refers to the `type_info` object for the given (cv-unqualified) type:
  the dynamic type for a polymorphic glvalue, the static type otherwise. -/
  | info (T : QualType)
  /-- Throws `std::bad_typeid`. -/
  | throwsBadTypeId
  deriving Inhabited

/-- The dynamic type of the most derived object of a glvalue operand, if
polymorphic. -/
def TypeIdOperand.dynamicType? : TypeIdOperand → Option QualType
  | .expr e => QualType.referent? e.ty
  | .type _ => none

/-- [expr.typeid]/3–7: the result of `typeid`. -/
def typeidResult (E : Env) (o : TypeIdOperand) (isNullDeref : Bool) (mostDerived : EntityId) : TypeIdOutcome :=
  if throwsBadTypeId isNullDeref o then .throwsBadTypeId
  else if usesDynamicType E o then .info (.mk {} (.class_ mostDerived))
  else .info (representedType o)

/-- A static operand always yields its static type. -/
theorem typeidResult_static (E : Env) (o : TypeIdOperand) (h : usesDynamicType E o = false)
    (hn : throwsBadTypeId false o = false) (md : EntityId) :
    typeidResult E o false md = .info (representedType o) := by simp [typeidResult, h, hn]

/-- A polymorphic glvalue operand yields the dynamic type. -/
theorem typeidResult_dynamic (E : Env) (e : Expr) (c : EntityId) (hg : e.isGlvalue = true)
    (ht : e.ty = .mk {} (.class_ c)) (hp : E.graph.isPolymorphic c = true) (md : EntityId) :
    typeidResult E (.expr e) false md = .info (.mk {} (.class_ md)) := by
  simp only [typeidResult, throwsBadTypeId, usesDynamicType, hg, ht, hp, CppType.classId?, QualType.ty]
  simp

/-- `typeid(*p)` where `p` is a null pointer throws `std::bad_typeid`. -/
theorem typeidResult_null_deref (E : Env) (e : Expr) (md : EntityId) :
    typeidResult E (.expr e) true md = .throwsBadTypeId := by simp [typeidResult, throwsBadTypeId]

/-! ### The example of [expr.typeid]/7 -/

/-- `typeid(d1) == typeid(d2)`, `typeid(D) == typeid(const D)`,
`typeid(D) == typeid(d2)` and `typeid(D) == typeid(const D&)` all yield
`true`: cv-qualification and references are ignored. -/
def D' : QualType := .mk {} (.class_ 4)

example : representedType (.type D') = representedType (.type (.mk CV.c (.class_ 4))) := rfl
example : representedType (.type D') =
    representedType (.type (.mk {} (.reference .lvalue (.mk CV.c (.class_ 4))))) := rfl
example : representedType (.type D') = representedType (.expr (Expr.ofType (.mk CV.c (.class_ 4)) .lvalue)) := rfl

/-- Equality of the represented types implies equal `type_info` results. -/
theorem typeid_eq_of_represented_eq (E : Env) (o₁ o₂ : TypeIdOperand) (md : EntityId)
    (h : usesDynamicType E o₁ = false) (h' : usesDynamicType E o₂ = false)
    (he : representedType o₁ = representedType o₂) :
    typeidResult E o₁ false md = typeidResult E o₂ false md := by
  simp only [typeidResult, throwsBadTypeId_false, Bool.false_eq_true, ite_false, h, h', he]

/-- `typeid(D) == typeid(const D)` yields `true`. -/
example (E : Env) (md : EntityId) :
    typeidResult E (.type D') false md = typeidResult E (.type (.mk CV.c (.class_ 4))) false md := by
  exact typeid_eq_of_represented_eq E (.type D') (.type (.mk CV.c (.class_ 4))) md
    (by simp [usesDynamicType]) (by simp [usesDynamicType]) rfl

end CppStd.Expressions.Part03
