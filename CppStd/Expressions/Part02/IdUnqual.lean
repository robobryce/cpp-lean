import CppStd.Expressions.Part02.Id

/-!
# [expr.prim.id.unqual] Unqualified names
-/

namespace CppStd.Expressions.Part02

/-! ## Grammar -/

/-- A `type-name` ([dcl.type.general]): an identifier or a
simple-template-id. -/
abbrev TypeName := String

/-- The alternatives of `unqualified-id` ([expr.prim.id.unqual]). -/
inductive UnqualifiedId where
  /-- `identifier` -/
  | identifier (s : String)
  /-- `operator-function-id` ([over.oper]) -/
  | operatorFunctionId (op : String)
  /-- `conversion-function-id` ([class.conv.fct]); the string is the
  conversion-type-id. -/
  | conversionFunctionId (ty : String)
  /-- `literal-operator-id` ([over.literal]) -/
  | literalOperatorId (suffix : String)
  /-- `~ type-name` -/
  | dtorTypeName (tn : TypeName)
  /-- `~ computed-type-specifier` -/
  | dtorComputedType (ct : String)
  /-- `template-id` ([temp.names]) -/
  | templateId (name : String) (args : List String)
  deriving Repr, DecidableEq, Inhabited

def UnqualifiedId.grammar : UnqualifiedId → List CppStd.Grammar.Sym
  | .identifier _ => [CppStd.Grammar.Sym.nt "identifier"]
  | .operatorFunctionId _ => [CppStd.Grammar.Sym.nt "operator-function-id"]
  | .conversionFunctionId _ => [CppStd.Grammar.Sym.nt "conversion-function-id"]
  | .literalOperatorId _ => [CppStd.Grammar.Sym.nt "literal-operator-id"]
  | .dtorTypeName _ => [CppStd.Grammar.Sym.t "~", CppStd.Grammar.Sym.nt "type-name"]
  | .dtorComputedType _ => [CppStd.Grammar.Sym.t "~", CppStd.Grammar.Sym.nt "computed-type-specifier"]
  | .templateId _ _ => [CppStd.Grammar.Sym.nt "template-id"]

def UnqualifiedId.witnesses : List UnqualifiedId :=
  [.identifier "", .operatorFunctionId "+", .conversionFunctionId "int", .literalOperatorId "_km",
    .dtorTypeName "T", .dtorComputedType "decltype(x)", .templateId "f" []]

theorem UnqualifiedId.witnesses_grammar :
    UnqualifiedId.witnesses.map UnqualifiedId.grammar = CppStd.Grammar.rule_expressions_2.alts := rfl

/-- The `unqualified-id` rule consists of exactly the seven forms of `UnqualifiedId`. -/
theorem unqualifiedId_covers_rule : CoversRule UnqualifiedId.grammar CppStd.Grammar.rule_expressions_2 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [← UnqualifiedId.witnesses_grammar] at ha
    obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
    exact ⟨x, hx⟩
  · intro x
    cases x <;> simp only [UnqualifiedId.grammar] <;> decide

/-! ## [expr.prim.id.unqual]/1 -/

/-- [expr.prim.id.unqual]/1: an identifier is an id-expression only if it has
been suitably declared ([dcl]) or appears as part of a declarator-id
([dcl.decl]). -/
def identifierIsIdExpr (suitablyDeclared : Bool) (partOfDeclaratorId : Bool) : Bool :=
  suitablyDeclared || partOfDeclaratorId

theorem identifierIsIdExpr_iff (d p : Bool) :
    identifierIsIdExpr d p = true ↔ d = true ∨ p = true := by
  cases d <;> cases p <;> simp [identifierIsIdExpr]

/-! ## [expr.prim.id.unqual]/2: component names -/

/-- [expr.prim.id.unqual]/2: a component name of an unqualified-id `U` is `U`
if it is a name, or the component name of the template-id or type-name of `U`,
if any. Other constructs with names to look up (qualified-ids,
type-specifiers, member pointers, using-declarations, template parameters)
have their own component names. -/
def UnqualifiedId.componentName? : UnqualifiedId → Option String
  | .identifier s => some s
  | .operatorFunctionId op => some ("operator" ++ op)
  | .conversionFunctionId ty => some ty
  | .literalOperatorId sfx => some ("operator" ++ sfx)
  | .dtorTypeName tn => some tn
  | .dtorComputedType _ => none
  | .templateId n _ => some n

/-- Component names of an unqualified-id, in lexical order. -/
def UnqualifiedId.componentNames (u : UnqualifiedId) : List String :=
  u.componentName?.toList

/-- The component names of an unqualified-id are its single component name, if any. -/
theorem componentNames_eq (u : UnqualifiedId) :
    u.componentNames = u.componentName?.toList := rfl

/-- [expr.prim.id.unqual]/2: the terminal name of a construct is the component
name that appears lexically last; for an unqualified-id there is at most one. -/
def UnqualifiedId.terminalName? (u : UnqualifiedId) : Option String := u.componentName?.toList.getLast?

theorem terminalName_eq_componentName (u : UnqualifiedId) : u.terminalName? = u.componentName? := by
  cases h : u.componentName? <;> simp [UnqualifiedId.terminalName?, h]

example : (UnqualifiedId.identifier "x").componentName? = some "x" := rfl
example : (UnqualifiedId.templateId "f" ["int"]).componentName? = some "f" := rfl
example : (UnqualifiedId.dtorTypeName "T").componentName? = some "T" := rfl
example : (UnqualifiedId.dtorComputedType "decltype(x)").componentName? = none := rfl

/-! ## [expr.prim.id.unqual]/3–/10: the result and type of an unqualified-id -/

/-- An entity denoted by an id-expression, with the information its type and
value category depend on. -/
structure DenotedEntity where
  kind : EntityKind
  /-- The declared type of the entity (possibly a reference type). -/
  declaredType : QualType
  /-- Whether the entity is a bit-field. -/
  isBitField : Bool
  deriving Inhabited

/-- An entity that is not a bit-field. -/
def DenotedEntity.of (k : EntityKind) (t : QualType) : DenotedEntity := ⟨k, t, false⟩

/-- [expr.prim.id.unqual]/3: the result is the entity denoted by the
unqualified-id, found by unqualified name lookup ([basic.lookup.unqual]). -/
def lookupResult (lookup : String → Option DenotedEntity) (u : UnqualifiedId) : Option DenotedEntity :=
  u.componentName? >>= lookup

/-- [expr.prim.id.unqual]/4: the facts about an occurrence of an unqualified-id
in a lambda-expression at program point `P`. -/
structure LambdaParamContext where
  /-- The unqualified-id appears in a lambda-expression. -/
  appearsInLambda : Bool
  /-- The entity is a local entity ([basic.pre]) or a variable declared by an
  init-capture ([expr.prim.lambda.capture]). -/
  entityIsLocalOrInitCapture : Bool
  /-- Naming the entity within the compound-statement of the innermost
  enclosing lambda-expression, but not in an unevaluated operand, would refer
  to an entity captured by copy in some intervening lambda-expression. -/
  namesCopyCaptureInBody : Bool
  /-- `P` is in the function parameter scope, but not the
  parameter-declaration-clause, of the innermost such lambda-expression `E`. -/
  inFunctionParameterScopeNotPDC : Bool
  /-- `E` is declared `mutable`. -/
  EIsMutable : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Whether the rule of [expr.prim.id.unqual]/4 applies. -/
def LambdaParamContext.applies (c : LambdaParamContext) : Bool :=
  c.appearsInLambda && c.entityIsLocalOrInitCapture && c.namesCopyCaptureInBody &&
    c.inFunctionParameterScopeNotPDC

/-- [expr.prim.id.unqual]/4: when the rule applies, the type is that of a
class-member-access-expression naming the non-static data member declared for
such a capture in the object parameter of the function call operator of `E`:
the member's type, `const`-qualified unless `E` is `mutable`. -/
def lambdaParameterType (c : LambdaParamContext) (desc : CaptureEntityDesc) : QualType :=
  if c.EIsMutable then copyCaptureMemberType desc |>.get! else qualifyConst (copyCaptureMemberType desc |>.get!)

/-- [expr.prim.id.unqual]/6: the type of an id-expression naming a result
binding of a function with return type `U`: `const T` if `U` is "reference to
`T`", `const U` otherwise. -/
def resultBindingType (U : QualType) : QualType :=
  match referentOf U.ty with
  | some T => qualifyConst T
  | none => qualifyConst U

/-- [expr.prim.id.unqual]/7: the entity descriptions to which the contract
predicate rule applies, as `OuterEntity`, `none` otherwise. -/
def DenotedEntity.asOuterEntity (e : DenotedEntity) : OuterEntity :=
  match e.kind with
  | .variable =>
      match referentOf e.declaredType.ty with
      | some T => .referenceTo T
      | none => .variableObject e.declaredType
  | .structuredBinding => .structuredBinding e.declaredType
  | _ => .other

/-- [expr.prim.id.unqual]/7, [expr.prim.id.qual]/7: the `const T` type of a
name of an entity declared outside contract assertion `C`, within the predicate
of `C`. -/
def DenotedEntity.contractType (inPredicate : Bool) (declaredOutside : Bool) (e : DenotedEntity) :
    Option QualType :=
  contractPredicateType inPredicate declaredOutside e.asOuterEntity

/-- Everything the type rule of [expr.prim.id.unqual]/4–/10 needs to know
about the occurrence. -/
structure UnqualifiedIdContext where
  /-- Facts for [expr.prim.id.unqual]/4. -/
  lambda : LambdaParamContext
  /-- The entity is a coroutine parameter ([dcl.fct.def.coroutine]). -/
  isCoroutineParameter : Bool
  /-- The entity is a result binding of a function with this return type. -/
  resultBindingReturn : Option QualType
  /-- The occurrence is in the predicate of contract assertion `C`. -/
  inContractPredicate : Bool
  /-- The entity (or its corresponding variable) is declared outside of `C`. -/
  declaredOutsideContract : Bool
  /-- The entity is a template parameter object ([temp.param]). -/
  isTemplateParameterObject : Bool
  /-- The description used for a capture by copy ([expr.prim.lambda.capture]/10). -/
  captureDesc : CaptureEntityDesc
  deriving Inhabited

/-- [expr.prim.id.unqual]/4–/10: the type of an unqualified-id denoting `e`
in context `c`. -/
def unqualifiedIdType (c : UnqualifiedIdContext) (e : DenotedEntity) : QualType :=
  if c.lambda.applies then
    lambdaParameterType c.lambda c.captureDesc
  else if c.isCoroutineParameter then
    e.declaredType
  else match c.resultBindingReturn with
    | some U => resultBindingType U
    | none =>
      match e.contractType c.inContractPredicate c.declaredOutsideContract with
      | some T => T
      | none => if c.isTemplateParameterObject then qualifyConst e.declaredType else e.declaredType

/-- [expr.prim.id.unqual]/5: the result of an unqualified-id naming a coroutine
parameter is the copy of the parameter, not the parameter itself. -/
inductive IdResult where
  /-- The entity the id-expression denotes. -/
  | entity (e : DenotedEntity)
  /-- The copy of a coroutine parameter ([dcl.fct.def.coroutine]). -/
  | coroutineParameterCopy (e : DenotedEntity)
  deriving Inhabited

/-- [expr.prim.id.unqual]/3, /5. -/
def unqualifiedIdResult (c : UnqualifiedIdContext) (e : DenotedEntity) : IdResult :=
  if c.isCoroutineParameter then .coroutineParameterCopy e else .entity e

/-- The type `float`. -/
def floatT : QualType := .unqual (.fundamental .float)
/-- The type `int`. -/
def intT : QualType := .unqual (.fundamental .int)

/-! ### Examples of [expr.prim.id.unqual]/4 and /8 -/

/- `float x, &r = x;` inside `void f()`. -/
namespace UnqualifiedExample

/-- Inside the compound statement of `[=]() { ... }`, with `x` captured by copy. -/
def inBody : LambdaParamContext :=
  { appearsInLambda := true, entityIsLocalOrInitCapture := true, namesCopyCaptureInBody := true,
    inFunctionParameterScopeNotPDC := true, EIsMutable := false }

/-- Inside the parameter-declaration-clause `[=](decltype((x)) y)`: `P` is in
the parameter-declaration-clause, so the rule does not apply. -/
def inPDC : LambdaParamContext := { inBody with inFunctionParameterScopeNotPDC := false }

def ctx (l : LambdaParamContext) : UnqualifiedIdContext :=
  { lambda := l, isCoroutineParameter := false, resultBindingReturn := none,
    inContractPredicate := false, declaredOutsideContract := false, isTemplateParameterObject := false,
    captureDesc := .ofType floatT }

/-- The variable `x` of type `float`. -/
def xEnt : DenotedEntity := DenotedEntity.of .variable floatT
/-- The reference `r` to `x`. -/
def rEnt : DenotedEntity := DenotedEntity.of .variable (lrefTo floatT)

/-- `decltype(x)`: an id-expression that is not an odr-use refers to the
original entity ([expr.prim.lambda.capture]/11), so the type is `float`. -/
example : decltypeOf ⟨xEnt.declaredType, .lvalue, false⟩ true = floatT := rfl

/-- `decltype((x))`: `(x)` is an lvalue of type `float const` (lambda not `mutable`), so `float const&`. -/
example : decltypeOf ⟨unqualifiedIdType (ctx inBody) xEnt, .lvalue, false⟩ false =
    lrefTo (qualifyConst floatT) := by
  simp [decltypeOf, unqualifiedIdType, ctx, inBody, LambdaParamContext.applies, lambdaParameterType, copyCaptureMemberType]

/-- `decltype(r)`: `float&` — the declared type of the entity. -/
example : decltypeOf ⟨rEnt.declaredType, .lvalue, false⟩ true = lrefTo floatT := rfl

/-- `decltype((r))`: `r` names the member for the by-copy capture of a
reference; its type is the referenced type `float`, `const`-qualified. -/
example : decltypeOf ⟨unqualifiedIdType ({ (ctx inBody) with captureDesc := .referenceToObject floatT }) rEnt, .lvalue, false⟩ false =
    lrefTo (qualifyConst floatT) := by
  simp [decltypeOf, unqualifiedIdType, ctx, inBody, LambdaParamContext.applies, lambdaParameterType, copyCaptureMemberType]

/-- `[=](decltype((x)) y)`: in the parameter-declaration-clause the rule does
not apply; `(x)` is an lvalue of type `float`, so `y` has type `float&`. -/
example : decltypeOf ⟨unqualifiedIdType (ctx inPDC) xEnt, .lvalue, false⟩ false = lrefTo floatT := by
  simp [decltypeOf, unqualifiedIdType, DenotedEntity.contractType, contractPredicateType, ctx, inBody, inPDC, LambdaParamContext.applies, xEnt, DenotedEntity.of]

/-- `[x=1](decltype((x)) y)`: `y` has type `int&`; in the body `decltype((x))`
is `int const&`. -/
example : decltypeOf ⟨unqualifiedIdType (ctx inPDC) (DenotedEntity.of .variable intT), .lvalue, false⟩ false = lrefTo intT := by
  simp [decltypeOf, unqualifiedIdType, DenotedEntity.contractType, contractPredicateType, ctx, inBody, inPDC, LambdaParamContext.applies, DenotedEntity.of]

example : decltypeOf ⟨unqualifiedIdType {(ctx inBody) with captureDesc := .ofType intT} (DenotedEntity.of .variable intT), .lvalue, false⟩ false =
    lrefTo (qualifyConst intT) := by
  simp [decltypeOf, unqualifiedIdType, ctx, inBody, LambdaParamContext.applies, lambdaParameterType, copyCaptureMemberType]

end UnqualifiedExample

/-! ## [expr.prim.id.unqual]/8: contract predicate example -/

namespace ContractExample

def intEnt : DenotedEntity := DenotedEntity.of .variable intT

/-- `int n = 0;` and `pre(++n)`: `n` denotes a variable declared outside `C`
of object type `int`, so within the predicate its type is `const int` and
`++n` (modifying a const lvalue) is ill-formed. -/
example : intEnt.contractType true true = some (qualifyConst intT) := rfl

/-- `int& r`: `T` is `int`, the referenced type. -/
example : (DenotedEntity.of .variable (lrefTo intT)).contractType true true = some (qualifyConst intT) := rfl

/-- `int* p`: `T` is `int*`; `*p` has type `int&` and `++(*p)` is fine. -/
example : (DenotedEntity.of .variable (ptrTo intT)).contractType true true =
    some (qualifyConst (ptrTo intT)) := rfl

/-- `X x` (declared outside `C`): `x` has type `const X`, so `x.m()` with a
non-const `m` is ill-formed. -/
example : (DenotedEntity.of .variable (.unqual (.class_ ⟨9⟩))).contractType true true =
    some (qualifyConst (.unqual (.class_ ⟨9⟩))) := rfl

/-- A parameter `int i` of the function is declared outside the predicate. -/
theorem parameter_is_declaredOutside : (DenotedEntity.of .variable intT).contractType true true =
    some (qualifyConst intT) := rfl

/-- Outside a contract predicate the rule does not apply. -/
example : intEnt.contractType false true = none := rfl

/-- `int& k() post(r : ++r)`: `r` names a result binding of a function
returning `int&`, so its type is `const int` and `++r` is ill-formed. -/
example : resultBindingType (lrefTo intT) = qualifyConst intT := rfl

/-- `int h() post(r : ...)`: `r` has type `const int`. -/
example : resultBindingType intT = qualifyConst intT := rfl

end ContractExample

/-! ## [expr.prim.id.unqual]/9, /11: template parameter objects, adjustment -/

/-- [expr.prim.id.unqual]/9: the type of an expression naming a template
parameter object of type `T` is `const T`. -/
def templateParameterObjectType (T : QualType) : QualType := qualifyConst T

/-- [expr.prim.id.unqual]/11: the type is adjusted as described in [expr.type]
if it is cv-qualified or a reference type. -/
def adjustedIdExprType (ty : QualType) (category : ValueCategory) : QualType :=
  (adjustExprType ⟨ty, category, false⟩).type

/-- Type adjustment preserves the value category. -/
theorem adjustExprType_category (e : ExprInfo) : (adjustExprType e).category = e.category := by
  fun_induction adjustExprType e <;> simp_all

/-- Type adjustment preserves bit-fieldness. -/
theorem adjustExprType_isBitField (e : ExprInfo) : (adjustExprType e).isBitField = e.isBitField := by
  fun_induction adjustExprType e <;> simp_all

theorem adjustExprType_idem' (e : ExprInfo) (c : ValueCategory) (h : e.category = c) :
    adjustExprType ⟨(adjustExprType e).type, c, e.isBitField⟩ = adjustExprType e := by
  rw [← h, ← adjustExprType_category e, ← adjustExprType_isBitField e]
  exact adjustExprType_idem e

theorem adjustedIdExprType_idem (ty : QualType) (c : ValueCategory) :
    adjustedIdExprType (adjustedIdExprType ty c) c = adjustedIdExprType ty c := by
  simp only [adjustedIdExprType]
  exact congrArg ExprInfo.type
    (adjustExprType_idem' (⟨ty, c, false⟩ : ExprInfo) c rfl)

/-- A reference type is adjusted to its referent. -/
example : adjustedIdExprType (lrefTo intT) .lvalue = intT := by
  simp [adjustedIdExprType, adjustExprType, lrefTo, intT, QualType.unqual]

/-! ## [expr.prim.id.unqual]/12: value category -/

/-- [expr.prim.id.unqual]/12: the expression is an xvalue if it is
move-eligible; an lvalue if the entity is a function, variable, structured
binding, result binding, data member, or template parameter object; and a
prvalue otherwise. -/
def unqualifiedIdCategory (moveEligible : Bool) (e : DenotedEntity) : ValueCategory :=
  if moveEligible then .xvalue
  else match e.kind with
    | .function | .variable | .structuredBinding | .resultBinding | .nonStaticDataMember
      | .templateParameterObject => .lvalue
    | _ => .prvalue

/-- The expression is a bit-field if the identifier designates a bit-field. -/
def unqualifiedIdBitField (e : DenotedEntity) : Bool := e.isBitField

theorem unqualifiedIdCategory_lvalue_iff {e : DenotedEntity} :
    unqualifiedIdCategory false e = .lvalue ↔ e.kind ∈
      [.function, .variable, .structuredBinding, .resultBinding, .nonStaticDataMember, .templateParameterObject] := by
  cases e with | mk k t b => cases k <;> simp [unqualifiedIdCategory]

/-- `S::m` designating an enumerator is a prvalue; a variable is an lvalue; a
move-eligible variable is an xvalue. -/
example : unqualifiedIdCategory false (DenotedEntity.of .enumerator intT) = .prvalue := by decide
example : unqualifiedIdCategory false (DenotedEntity.of .variable intT) = .lvalue := by decide
example : unqualifiedIdCategory true (DenotedEntity.of .variable intT) = .xvalue := by decide

/-! ## [expr.prim.id.unqual]/13, /14: parameters and result bindings in contract predicates -/

/-- What an id-expression denoting a function parameter or a result binding
refers to when the implementation introduces temporary objects. -/
inductive Referent where
  /-- The parameter object or the result object itself. -/
  | object
  /-- The `k`-th temporary object introduced to hold the value. -/
  | temporary (k : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.id.unqual]/13: for a precondition assertion whose evaluation is
sequenced before the initialization of the parameter object, `E` refers to the
most recently initialized temporary object. -/
def preconditionReferent (temporaries : Nat) (sequencedBeforeInit : Bool) : Option Referent :=
  if temporaries > 0 && sequencedBeforeInit then some (.temporary (temporaries - 1)) else none

theorem preconditionReferent_mostRecent (n : Nat) (h : n > 0) :
    preconditionReferent n true = some (.temporary (n - 1)) := by
  simp [preconditionReferent, h]

/-- [expr.prim.id.unqual]/13: for a postcondition assertion it is unspecified
whether `E` refers to one of the temporaries or the parameter object; the choice
is consistent within a single evaluation of the postcondition assertion. -/
def postconditionChoices (temporaries : Nat) : List Referent :=
  .object :: (List.range temporaries).map .temporary

/-- Consistency within one evaluation: all occurrences refer to the same object. -/
def ConsistentWithin (refs : List Referent) : Prop :=
  ∃ r, ∀ x ∈ refs, x = r

theorem postcondition_choice_mem (temporaries : Nat) (r : Referent)
    (h : r ∈ postconditionChoices temporaries) : ∃ k, r = .object ∨ r = .temporary k := by
  simp only [postconditionChoices, List.mem_cons, List.mem_map] at h
  obtain h | ⟨k, _, hk⟩ := h
  · exact ⟨0, Or.inl h⟩
  · exact ⟨k, Or.inr hk.symm⟩

/-- [expr.prim.id.unqual]/14: a result binding named in a postcondition
assertion whose evaluation is sequenced before the initialization of the
result object refers to the most recently initialized temporary. -/
def resultBindingReferent := preconditionReferent

/-! ## [expr.prim.id.unqual]/15: implicitly movable entities, move-eligible expressions -/

/-- Whether a variable is an object, an lvalue reference or an rvalue reference. -/
inductive VariableForm where
  | object
  | lvalueReference
  | rvalueReference
  deriving Repr, DecidableEq, Inhabited

/-- The facts about a variable that move-eligibility depends on. -/
structure VariableDesc where
  storage : StorageDuration
  /-- The object (or referenced object type) is volatile. -/
  isVolatile : Bool
  form : VariableForm
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.id.unqual]/15: an implicitly movable entity is a variable with
automatic storage duration that is either a non-volatile object or an rvalue
reference to a non-volatile object type. -/
def implicitlyMovable (v : VariableDesc) : Bool :=
  v.storage == .automatic && !v.isVolatile && (v.form == .object || v.form == .rvalueReference)

theorem implicitlyMovable_iff (v : VariableDesc) :
    implicitlyMovable v = true ↔ v.storage = .automatic ∧ v.isVolatile = false ∧
      (v.form = .object ∨ v.form = .rvalueReference) := by
  cases v with | mk s vol f => cases s <;> cases vol <;> cases f <;> simp [implicitlyMovable]

/-- A statement that can make its operand move-eligible. -/
inductive StatementKind where
  /-- `return` ([stmt.return]) -/
  | returnS
  /-- `co_return` ([stmt.return.coroutine]) -/
  | coReturn
  /-- `throw-expression` ([expr.throw]) -/
  | throwE
  /-- Anything else. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A scope intervening between the declaration of the entity and the
innermost enclosing scope of the expression. -/
inductive InterveningScope where
  /-- A block scope that is not that of a try-block or function-try-block. -/
  | block
  /-- The block scope of a try-block. -/
  | tryBlock
  /-- The block scope of a function-try-block. -/
  | functionTryBlock
  /-- Any other scope (function, class, namespace, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- Whether an intervening scope is permitted for a statement kind: every
intervening scope must be a block scope and, for a `throw`, must not be the
block scope of a try-block or a function-try-block. -/
def InterveningScope.permits (s : InterveningScope) (stmt : StatementKind) : Bool :=
  match s with
  | .block => true
  | .tryBlock | .functionTryBlock => stmt != .throwE
  | .other => false

/-- [expr.prim.id.unqual]/15: an id-expression is move-eligible if it
designates an implicitly movable entity, it is the (possibly parenthesized)
operand of a `return`, `co_return` or `throw`, and each intervening scope is a
block scope and, for a `throw`, not the block scope of a try-block or a
function-try-block. -/
def moveEligible (v : VariableDesc) (stmt : StatementKind) (isOperand : Bool)
    (intervening : List InterveningScope) : Bool :=
  implicitlyMovable v && isOperand && stmt != .other && intervening.all (·.permits stmt)

theorem moveEligible_iff (v : VariableDesc) (stmt : StatementKind) (isOperand : Bool)
    (intervening : List InterveningScope) :
    moveEligible v stmt isOperand intervening = true ↔
      implicitlyMovable v = true ∧ isOperand = true ∧ stmt ≠ .other ∧
        ∀ s ∈ intervening, s.permits stmt = true := by
  simp only [moveEligible, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, ?_, h4⟩
    intro hc; subst hc; simp at h3
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1, h2⟩, ?_⟩, h4⟩
    rw [bne_iff_ne]
    exact h3

/-- For a `return` or `co_return` every intervening scope must be a block scope
(of a plain block, a try-block or a function-try-block). -/
theorem moveEligible_return_iff (v : VariableDesc) (stmt : StatementKind) (isOperand : Bool)
    (intervening : List InterveningScope) (h : stmt = .returnS ∨ stmt = .coReturn) :
    moveEligible v stmt isOperand intervening = true ↔
      implicitlyMovable v = true ∧ isOperand = true ∧
        ∀ s ∈ intervening, s = .block ∨ s = .tryBlock ∨ s = .functionTryBlock := by
  rw [moveEligible_iff]
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    refine ⟨h1, h2, ?_⟩
    intro s hs
    have hs4 := h4 s hs
    cases s with
    | block => exact Or.inl rfl
    | tryBlock => exact Or.inr (Or.inl rfl)
    | functionTryBlock => exact Or.inr (Or.inr rfl)
    | other => rw [InterveningScope.permits] at hs4; simp at hs4
  · rintro ⟨h1, h2, h4⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · rcases h with h | h <;> subst h <;> simp
    · intro s hs
      rcases h with h | h <;> subst h <;>
        rcases h4 s hs with h | h | h <;> subst h <;> simp [InterveningScope.permits]

namespace MoveEligibleExample

/-- `int i;` — an automatic non-volatile object. -/
def iVar : VariableDesc := ⟨.automatic, false, .object⟩
/-- `int&& r;` — an rvalue reference to non-volatile object type. -/
def rVar : VariableDesc := ⟨.automatic, false, .rvalueReference⟩
/-- `int& l;` — an lvalue reference is not implicitly movable. -/
def lVar : VariableDesc := ⟨.automatic, false, .lvalueReference⟩
/-- `volatile int v;` -/
def vVar : VariableDesc := ⟨.automatic, true, .object⟩
/-- `static int s;` -/
def sVar : VariableDesc := ⟨.static, false, .object⟩

example : implicitlyMovable iVar = true := by decide
example : implicitlyMovable rVar = true := by decide
example : implicitlyMovable lVar = false := by decide
example : implicitlyMovable vVar = false := by decide
example : implicitlyMovable sVar = false := by decide

/-- `return i;` inside any number of plain blocks: move-eligible. -/
example : moveEligible iVar .returnS true [.block, .block] = true := by decide
/-- `return i;` with an intervening function scope: not move-eligible. -/
example : moveEligible iVar .returnS true [.block, .other] = false := by decide
/-- `throw i;` inside the block of a try-block: not move-eligible. -/
example : moveEligible iVar .throwE true [.tryBlock] = false := by decide
/-- `throw i;` inside plain blocks: move-eligible. -/
example : moveEligible iVar .throwE true [.block] = true := by decide
/-- `return i;` in a try-block is fine: the restriction is for `throw` only. -/
example : moveEligible iVar .returnS true [.tryBlock] = true := by decide
/-- `i` as a mere subexpression is not the operand of the `return`. -/
example : moveEligible iVar .returnS false [] = false := by decide
/-- `i` in an ordinary expression. -/
example : moveEligible iVar .other true [] = false := by decide

end MoveEligibleExample

end CppStd.Expressions.Part02
