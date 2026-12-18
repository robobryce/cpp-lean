import CppStd.Core

/-!
# Shared vocabulary for [expr.prim]

Minimal local definitions of notions that [expr.prim] uses but that are owned
by other subclauses (scopes, value categories of expressions, `decltype`,
contract-assertion predicates). Each docstring names the owning subclause.
-/

namespace CppStd.Expressions.Part02

/-! ## Type helpers ([basic.type.qualifier], [dcl.ref]) -/

/-- "pointer to `T`" ([dcl.ptr]). -/
def ptrTo (t : QualType) : QualType := .unqual (.pointer t)

/-- "lvalue reference to `T`" ([dcl.ref]). -/
def lrefTo (t : QualType) : QualType := .unqual (.reference .lvalue t)

/-- "rvalue reference to `T`" ([dcl.ref]). -/
def rrefTo (t : QualType) : QualType := .unqual (.reference .rvalue t)

/-- `const T` ([basic.type.qualifier]/1: for an array type, the qualifiers
apply to the element type, giving "array of `const T`"). -/
def qualifyConst (q : QualType) : QualType :=
  match q.ty with
  | .array e b => .mk q.cv (.array (e.addCV CV.c) b)
  | _ => q.addCV CV.c

/-- The referent of a reference type, if any; `none` for non-reference types. -/
def referentOf : CppType → Option QualType
  | .reference _ r => some r
  | _ => none

/-! ## Expression information ([expr.type], [basic.lval]) -/

/-- Static information about an expression: its type and value category. -/
structure ExprInfo where
  type : QualType
  category : ValueCategory
  /-- Whether the expression designates a bit-field. -/
  isBitField : Bool := false
  deriving Inhabited

/-- [expr.type]/4–5: an expression whose initial type is "reference to `T`"
has type `T`; a prvalue of non-class type has its top-level cv-qualifiers
ignored ([basic.type.qualifier]). -/
def adjustExprType : ExprInfo → ExprInfo
  | ⟨⟨_cv, .reference _ r⟩, c, b⟩ => adjustExprType ⟨r, c, b⟩
  | ⟨⟨cv, t⟩, .prvalue, b⟩ =>
      if t.isClass then ⟨⟨cv, t⟩, .prvalue, b⟩ else ⟨⟨{}, t⟩, .prvalue, b⟩
  | ⟨⟨cv, t⟩, c, b⟩ => ⟨⟨cv, t⟩, c, b⟩

/-- Adjusting an expression's type is idempotent. -/
theorem adjustExprType_idem (e : ExprInfo) :
    adjustExprType (adjustExprType e) = adjustExprType e := by
  fun_induction adjustExprType e <;> simp_all [adjustExprType, CppType.isClass]

/-- [expr.call]/9 (`decltype`): for an id-expression or class member access
naming a non-static data member, the declared type; otherwise `T`, `T&`,
`T&&` for a prvalue, lvalue, xvalue of type `T`, respectively. -/
def decltypeOf (e : ExprInfo) (namesNonStaticMemberUnparenthesized : Bool) : QualType :=
  if namesNonStaticMemberUnparenthesized then e.type
  else match e.category with
    | .prvalue => e.type
    | .xvalue => rrefTo e.type
    | .lvalue => lrefTo e.type

/-! ## Scopes ([basic.scope]) -/

/-- Kinds of scope, as far as [expr.prim] discriminates them. -/
inductive ScopeKind where
  /-- Plain block scope ([basic.scope.block]). -/
  | block
  /-- Block scope of the body of a try-block ([stmt.try]). -/
  | tryBlock
  /-- Block scope of the function-try-block body ([dcl.fct.def.general]). -/
  | functionTryBlock
  /-- Block scope of a handler ([except.pre]). -/
  | handler
  /-- Function prototype scope ([basic.scope.param]). -/
  | functionPrototype
  /-- Function parameter scope ([basic.scope.param]). -/
  | functionParameter
  /-- Class scope ([basic.scope.class]). -/
  | classScope
  /-- Namespace scope ([basic.scope.namespace]). -/
  | namespaceScope
  /-- Lambda scope ([basic.scope.lambda]); it is not a class scope. -/
  | lambdaScope
  /-- Contract-assertion scope ([basic.scope.contract]). -/
  | contractAssertionScope
  deriving Repr, DecidableEq, Inhabited

/-- Whether a scope of this kind is a block scope. -/
def ScopeKind.isBlock : ScopeKind → Bool
  | .block | .tryBlock | .functionTryBlock | .handler => true
  | _ => false

/-- Whether a scope of this kind can be the innermost enclosing scope of a
`this`-bearing member function declaration. -/
def ScopeKind.isFunctionScope : ScopeKind → Bool
  | .functionParameter | .functionPrototype => true
  | _ => false

/-- One lexical scope on the stack of enclosing scopes. -/
structure Scope where
  kind : ScopeKind
  /-- The class of a class scope, the closure type of a lambda scope. -/
  entity : Option EntityId := none
  deriving Repr, DecidableEq

/-- [expr.prim.this]/2: the current class at a program point is the class
associated with the innermost class scope containing that point. A
lambda-expression does not introduce a class scope, so lambda scopes are
transparent for this lookup. -/
def currentClass : List Scope → Option EntityId
  | [] => none
  | ⟨.classScope, c⟩ :: _ => c
  | _ :: rest => currentClass rest

theorem currentClass_lambda_transparent (rest : List Scope) (c : Option EntityId) :
    currentClass (⟨.lambdaScope, c⟩ :: rest) = currentClass rest := rfl

theorem currentClass_none_of_no_class_scope {rest : List Scope}
    (h : ∀ r ∈ rest, r.kind ≠ .classScope) : currentClass rest = none := by
  induction rest with
  | nil => rfl
  | cons s rest ih =>
    cases s with | mk k c =>
    cases k <;> simp_all [currentClass]

/-! ## Entities denoted by id-expressions -/

/-- What an id-expression or splice-expression designates, as far as the
value-category and type rules of [expr.prim] discriminate. -/
inductive EntityKind where
  /-- A function (including static member functions). -/
  | function
  /-- A variable or a parameter. -/
  | variable
  /-- A non-static data member. -/
  | nonStaticDataMember
  /-- An implicit object (non-static) member function. -/
  | implicitObjectMemberFunction
  /-- An enumerator. -/
  | enumerator
  /-- A template parameter object ([temp.param]). -/
  | templateParameterObject
  /-- A structured binding ([dcl.struct.bind]). -/
  | structuredBinding
  /-- A result binding ([dcl.contract.res]). -/
  | resultBinding
  /-- A pack ([temp.variadic]). -/
  | pack
  /-- Anything else (namespace, type, template, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A variable with static or thread storage duration or ... as needed by
[expr.prim.splice]/2. -/
def hasStaticOrThreadStorage (d : StorageDuration) : Bool :=
  d == .static || d == .thread

/-! ## Lambda captures ([expr.prim.lambda.capture]/10) -/

/-- The description of an entity needed to compute the type of the unnamed
non-static data member declared for it when captured by copy. -/
inductive CaptureEntityDesc where
  /-- An entity of object (or function, or non-reference) type `T`. -/
  | ofType (ty : QualType)
  /-- A reference to an object of type `T`. -/
  | referenceToObject (referent : QualType)
  /-- A reference to a function of type `F`. -/
  | referenceToFunction (fn : QualType)
  /-- A member of an anonymous union: it shall not be captured by copy. -/
  | anonymousUnionMember
  deriving Inhabited

/-- [expr.prim.lambda.capture]/10: the type of the data member declared for an
entity captured by copy: the referenced type if the entity is a reference to an
object, an lvalue reference to the referenced function type if the entity is a
reference to a function, or the type of the captured entity otherwise. `none`
for a member of an anonymous union, which shall not be captured by copy. -/
def copyCaptureMemberType : CaptureEntityDesc → Option QualType
  | .ofType t => some t
  | .referenceToObject t => some t
  | .referenceToFunction f => some (lrefTo f)
  | .anonymousUnionMember => none

/-! ## Contract-assertion predicates -/

/-- The description of an entity needed by the rule that names of certain
entities declared outside a contract assertion have type `const T` within its
predicate ([expr.prim.id.unqual]/7, [expr.prim.id.qual]/7,
[expr.prim.splice]/2). -/
inductive OuterEntity where
  /-- A variable of object type `T`. -/
  | variableObject (ty : QualType)
  /-- A variable or template parameter of type "reference to `T`". -/
  | referenceTo (referent : QualType)
  /-- A structured binding of type `T`. -/
  | structuredBinding (ty : QualType)
  /-- Any other entity. -/
  | other
  deriving Inhabited

/-- The type made `const` by that rule, if the rule applies. -/
def OuterEntity.qualifiedType : OuterEntity → Option QualType
  | .variableObject t => some (qualifyConst t)
  | .referenceTo t => some (qualifyConst t)
  | .structuredBinding t => some (qualifyConst t)
  | .other => none

/-- The rule itself: `inPredicate` says the id-expression appears in the
predicate of contract assertion `C`; `declaredOutside` that the entity (or its
corresponding variable) is declared outside of `C`. -/
def contractPredicateType (inPredicate : Bool) (declaredOutside : Bool)
    (e : OuterEntity) : Option QualType :=
  if inPredicate && declaredOutside then e.qualifiedType else none

/-! ## Members and member functions -/

/-- Kinds of member function ([class.mfct.non-static], [class.static.mfct],
[dcl.fct] explicit object parameter). -/
inductive MemberFunctionKind where
  | implicitObject
  | explicitObject
  | static
  deriving Repr, DecidableEq, Inhabited

end CppStd.Expressions.Part02
