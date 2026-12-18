import CppStd.Meta.Part02.Logical
open CppStd Meta.Part02

/-!
# Member relationships ([meta.member]) and constant evaluation context ([meta.const.eval])
-/

namespace CppStd.Meta.Part02

/-! ## [meta.member]: `is_pointer_interconvertible_with_class`, `is_corresponding_member` -/

/-- A pointer to member `M S::*`: the class `S`, the member type `M` and
whether the pointer is null. -/
structure MemberPtr where
  /-- The class of which `m` is a member. -/
  cls : EntityId
  /-- The member type `M`. -/
  member : QualType
  /-- Whether `m` is a null pointer to member. -/
  isNull : Bool := false
  deriving Repr, DecidableEq

/-- [meta.member]/1 `is_pointer_interconvertible_with_class<S, M>(m)`:
Mandates: `S` is a complete type. -/
def isPointerInterconvertibleWithClassPre (E : TypeEnv) (m : MemberPtr) : Prop :=
  (E.cls m.cls).complete = true

/-- [meta.member]/2: `true` if and only if `S` is a standard-layout type, `M`
is an object type, `m` is not null, and each object `s` of type `S` is
pointer-interconvertible with its subobject `s.*m` (an oracle fact). -/
def isPointerInterconvertibleWithClass (L : Lang) (m : MemberPtr) : Bool :=
  (L.E.cls m.cls).isStandardLayout && m.member.ty.isObjectType && !m.isNull &&
    L.ptrInterconvertibleMember m.cls m.member

/-- [meta.member]/3 `is_corresponding_member<S1, S2, M1, M2>(m1, m2)`:
Mandates: `S1` and `S2` are complete types. -/
def isCorrespondingMemberPre (E : TypeEnv) (m1 m2 : MemberPtr) : Prop :=
  (E.cls m1.cls).complete = true ∧ (E.cls m2.cls).complete = true

/-- [meta.member]/4: `true` if and only if `S1` and `S2` are standard-layout
struct types, `M1` and `M2` are object types, `m1` and `m2` are not null, and
`m1`, `m2` point to corresponding members of the common initial sequence of
`S1` and `S2` (an oracle fact). -/
def isCorrespondingMember (L : Lang) (m1 m2 : MemberPtr) : Bool :=
  (L.E.cls m1.cls).isStandardLayoutStruct && (L.E.cls m2.cls).isStandardLayoutStruct &&
    m1.member.ty.isObjectType && m2.member.ty.isObjectType && !m1.isNull && !m2.isNull &&
    L.correspondingMembers m1.cls m1.member m2.cls m2.member

/-- Null member pointers are never pointer-interconvertible with a class. -/
theorem isPointerInterconvertibleWithClass_null (L : Lang) (m : MemberPtr) (h : m.isNull = true) :
    isPointerInterconvertibleWithClass L m = false := by simp [isPointerInterconvertibleWithClass, h]

/-- Null member pointers never correspond. -/
theorem isCorrespondingMember_null (L : Lang) (m1 m2 : MemberPtr) (h : m1.isNull = true) :
    isCorrespondingMember L m1 m2 = false := by simp [isCorrespondingMember, h]

/-! ## [meta.const.eval]: constant evaluation context -/

/-- [meta.const.eval]/1 `is_constant_evaluated()` is equivalent to
`if consteval { return true; } else { return false; }`. -/
def isConstantEvaluated (ctx : EvalContext) : Bool :=
  match ctx with
  | .constantEvaluation => true
  | .runtime => false

/-- [meta.const.eval]/2 example: inside a `constexpr` function the result
differs between constant evaluation and runtime; the function should not be
used in a `constexpr` if statement. -/
def memsetPath (ctx : EvalContext) : String :=
  if isConstantEvaluated ctx then "loop" else "memset"

#guard isConstantEvaluated .constantEvaluation = true
#guard isConstantEvaluated .runtime = false
#guard memsetPath .runtime = "memset"

/-- [meta.const.eval]/3 `is_within_lifetime<U, T>(p)`: Mandates:
`static_cast<const volatile U*>(p)` is well-formed. -/
def isWithinLifetimePre (L : Lang) (U T : QualType) : Prop :=
  L.wfExpr (.staticCast (.mk CV.cv (.pointer U)) (.val T)) = true

/-- [meta.const.eval]/4: `true` if `p` points to an object within its lifetime
and `static_cast<const volatile U*>(p)` is a constant subexpression;
otherwise `false`. -/
def isWithinLifetime (L : Lang) (p : Expr) : Bool :=
  L.withinLifetime p && L.constantSubexpression p

/-- [meta.const.eval]/5 Remarks: during the evaluation of an expression `E`
as a core constant expression, a call is ill-formed unless `p` points to an
object usable in constant expressions or whose complete object's lifetime
began within `E`. -/
def isWithinLifetimeWellFormed (L : Lang) (E : Expr) (p : Expr) : Prop :=
  L.usableInConstantExpressions p ∨ L.lifetimeBeganWithin E p

/- [meta.const.eval]/6 example: `OptBool` reads `b` during constant evaluation
(via `is_within_lifetime(&b)`) and `c` at runtime. -/
inductive OptBool where
  /-- `OptBool() : c(2)` -/
  | disengaged
  /-- `OptBool(bool b) : b(b)` -/
  | engaged (b : Bool)
  deriving Repr, DecidableEq

/-- Whether `b` is the active union member. -/
def OptBool.activeB : OptBool → Bool
  | .engaged _ => true
  | .disengaged => false

/-- The stored `c`; `c != 2` at runtime iff `b` is active. -/
def OptBool.readC : OptBool → Nat
  | .engaged _ => 0
  | .disengaged => 2

/-- `has_value()`: `std::is_within_lifetime(&b)` during constant evaluation,
otherwise `c != 2`. -/
def OptBool.hasValue (L : Lang) (ctx : EvalContext) (x : OptBool) : Bool :=
  if isConstantEvaluated ctx then
    isWithinLifetime L (.val (.mk {} (.pointer (.mk CV.c (fund .bool).ty)))) && x.activeB
  else x.readC != 2

#guard (OptBool.disengaged.hasValue exampleLang .constantEvaluation) = false
#guard ((OptBool.engaged true).hasValue exampleLang .constantEvaluation) = false  -- exampleLang: no object within lifetime
#guard (OptBool.disengaged.hasValue exampleLang .runtime) = false
#guard ((OptBool.engaged true).hasValue exampleLang .runtime) = true

/-- `*engaged` is `true`. -/
def OptBool.deref : OptBool → Bool
  | .engaged b => b
  | .disengaged => false

#guard (OptBool.engaged true).deref = true

/-- The runtime path agrees with the active member on the example. -/
theorem OptBool.hasValue_runtime (L : Lang) (x : OptBool) :
    x.hasValue L .runtime = x.activeB := by
  cases x with
  | disengaged => rfl
  | engaged b => simp [hasValue, readC, activeB, isConstantEvaluated]

/-! ## [meta.reflection] (heading) -/

/-- [meta.reflection] introduces the reflection subclause ([meta.syn]); the
templates of `<meta>` are specified in the following subclauses of the
working draft. `std::meta::info` is a fundamental type ([basic.fundamental])
and is classified by `is_reflection` ([meta.unary.cat]). -/
def reflectionHeading : String := "meta.reflection"

theorem isReflection_info (E : TypeEnv) :
    (isReflection E).value (fund .metaInfo) = true := by simp [isReflection, fundCategory, fund, QualType.unqual, QualType.ty_mk]

end CppStd.Meta.Part02
