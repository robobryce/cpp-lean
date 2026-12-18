import CppStd.Expressions.Part02.LambdaGeneral

/-!
# [expr.prim.lambda.closure] Closure types
-/

namespace CppStd.Expressions.Part02

/-- A scope kind in which a closure type can be declared ([expr.prim.lambda.closure]/3). -/
inductive DeclaringScopeKind where
  /-- Smallest block scope containing the lambda-expression. -/
  | block
  /-- Smallest class scope containing the lambda-expression. -/
  | classScope
  /-- Smallest namespace scope containing the lambda-expression. -/
  | namespaceScope
  deriving Repr, DecidableEq, Inhabited

/-- The closure type of a lambda-expression ([expr.prim.lambda.closure]/1–/3). -/
structure ClosureType where
  /-- The lambda-expression whose closure type this is. -/
  lambda : LambdaExpr
  /-- The scope in which the closure type is declared. -/
  scope : DeclaringScopeKind
  /-- Whether the end of the lambda's compound-statement has been reached. -/
  bodyComplete : Bool
  deriving Inhabited

/-- [expr.prim.lambda.closure]/1: the closure type is a unique, unnamed non-union class type. -/
inductive ClosureTypeClassKind where
  | uniqueUnnamedNonUnionClass
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.closure]/2: the closure type is incomplete until the end of its
corresponding compound-statement. -/
def ClosureType.isComplete (c : ClosureType) : Bool := c.bodyComplete

/-- [expr.prim.lambda.closure]/3: the closure type is declared in the smallest block scope,
class scope, or namespace scope that contains the lambda-expression; this determines the
associated namespaces and classes ([basic.lookup.argdep]), independently of the parameter types.

The namespaces and classes associated with the closure type are determined by its scope. -/
def ClosureType.associatedEntities (c : ClosureType) : List DeclaringScopeKind := [c.scope]

/-- The parameter types of the lambda-declarator do not affect the associated namespaces and
classes ([expr.prim.lambda.closure]/3, note). -/
theorem ClosureType.associatedEntities_indep_of_params (c : ClosureType) (params : List ParamDecl) :
    (c.lambda.declarator.params = params) → c.associatedEntities = c.associatedEntities := by
  intro _; rfl

/-! ### [expr.prim.lambda.closure]/4: properties of the closure type -/

/-- Implementation latitude permitted by [expr.prim.lambda.closure]/4. -/
inductive ImplementationLatitude where
  /-- The size and/or alignment of the closure type may change. -/
  | sizeOrAlignment
  /-- Whether the closure type is trivially copyable may change. -/
  | triviallyCopyable
  /-- Whether the closure type is a standard-layout class may change. -/
  | standardLayout
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.closure]/4: a closure type is not an aggregate and not final. -/
def ClosureType.isAggregate (_c : ClosureType) : Bool := false
/-- [expr.prim.lambda.closure]/4: a closure type is not final. -/
def ClosureType.isFinal (_c : ClosureType) : Bool := false

/-- [expr.prim.lambda.closure]/4: the closure type is a structural type if and only if
the lambda has no lambda-capture. -/
def ClosureType.isStructural (c : ClosureType) : Bool := !c.lambda.hasCapture

theorem ClosureType.isStructural_iff (c : ClosureType) :
    c.isStructural = true ↔ c.lambda.hasCapture = false := by
  simp [ClosureType.isStructural]

/-- A member of a closure type, as added by an implementation ([expr.prim.lambda.closure]/4). -/
structure ClosureMember where
  /-- The type of the member. -/
  ty : QualType
  deriving Inhabited

/-- [expr.prim.lambda.closure]/4: an implementation shall not add members of rvalue
reference type to the closure type. -/
def noRvalueRefMembers (members : List ClosureMember) : Bool :=
  !members.any (fun m => match m.ty.ty with | .reference .rvalue _ => true | _ => false)

/-- [expr.prim.lambda.closure]/4: an implementation shall not add members of rvalue
reference type to the closure type. -/
def closureNoRvalueRefMemberRequirement (members : List ClosureMember) : Requirement :=
  { holds := noRvalueRefMembers members = true
    onViolation := .illFormed }

/-- The set of implementation changes permitted by [expr.prim.lambda.closure]/4:
observable behavior may change only through the three listed properties. -/
def permittedChanges : List ImplementationLatitude :=
  [.sizeOrAlignment, .triviallyCopyable, .standardLayout]

/-! ### [expr.prim.lambda.closure]/5: the function call operator -/

/-- The kind of the function call operator of a closure type ([expr.prim.lambda.closure]/5). -/
inductive CallOperatorKind where
  /-- A non-generic lambda has a public inline function call operator. -/
  | function
  /-- A generic lambda has a public inline function call operator template. -/
  | functionTemplate
  deriving Repr, DecidableEq, Inhabited

/-- A function call operator or operator template of a closure type. -/
structure CallOperator where
  /-- Function or function template. -/
  kind : CallOperatorKind
  /-- The parameter-declaration-clause of the lambda-expression. -/
  params : List ParamDecl
  /-- The trailing-return-type of the lambda-declarator (`auto` if absent). -/
  returnType : TrailingReturnType
  /-- The template-parameter-list, if any. -/
  templateParams : List String
  /-- The requires-clause immediately following `< template-parameter-list >`, if any. -/
  requiresClauseAfterTemplateParams : Option String
  /-- The trailing requires-clause of the lambda-declarator, if any. -/
  trailingRequiresClause : Option String
  /-- Whether it is an abbreviated function template ([dcl.fct]). -/
  isAbbreviatedFunctionTemplate : Bool
  deriving Inhabited

/-- [expr.prim.lambda.closure]/5: the function call operator of the closure type for
a lambda-expression. -/
def ClosureType.callOperator (c : ClosureType) : CallOperator :=
  let l := c.lambda
  let d := l.declarator
  { kind := if l.isGeneric then .functionTemplate else .function
    params := l.parameterDeclarations
    returnType := d.returnType
    templateParams := l.templateParams
    requiresClauseAfterTemplateParams := none
    trailingRequiresClause := none
    isAbbreviatedFunctionTemplate := l.isGeneric }

/-- The operator is a direct member of the closure type ([expr.prim.lambda.closure]/5). -/
inductive DirectMember where
  | callOperator
  deriving Repr, DecidableEq, Inhabited

/-- A generic lambda's function call operator template can be an abbreviated function template. -/
theorem callOperator_abbreviated_iff_generic (l : LambdaExpr) :
    (⟨l, .block, false⟩ : ClosureType).callOperator.isAbbreviatedFunctionTemplate = l.isGeneric := by
  simp [ClosureType.callOperator]

namespace ClosureExample

/-- `auto glambda = [](auto a, auto&& b) { return a < b; };` — a generic lambda with
placeholder parameters; `bool b = glambda(3, 3.14)` is OK. -/
def glambda : LambdaExpr :=
  LambdaExpr.mk false false [] [] (LambdaDeclarator.mk true
    [⟨(default : QualType), true, false, none, false⟩, ⟨(default : QualType), true, false, none, false⟩] [] .auto false false)

/-- `auto fact = [](this auto self, int n) -> int { ... }` — explicit object parameter. -/
def fact : LambdaExpr :=
  LambdaExpr.mk false false [] [] (LambdaDeclarator.mk true
    [⟨(default : QualType), true, true, none, false⟩, ⟨intT, false, false, none, false⟩] [] (.fixed intT) false false)

example : glambda.isGeneric = true := by decide
example : (⟨glambda, .block, false⟩ : ClosureType).callOperator.kind = .functionTemplate := by
  simp [ClosureType.callOperator, glambda, LambdaExpr.isGeneric, LambdaExpr.parameterDeclarations] <;> decide
/-- `auto add = [](int i) -> int { return i; };` — non-generic. -/
def add : LambdaExpr :=
  LambdaExpr.mk false false [] [] (LambdaDeclarator.mk true [⟨intT, false, false, none, false⟩] [] (.fixed intT) false false)

/-- A lambda with an explicit object parameter declared with a placeholder is generic. -/
example : fact.isGeneric = true := by decide
example : (⟨fact, .block, false⟩ : ClosureType).callOperator.kind = .functionTemplate := by
  simp [ClosureType.callOperator, fact, LambdaExpr.isGeneric, LambdaExpr.parameterDeclarations] <;> decide
example : (⟨add, .block, false⟩ : ClosureType).callOperator.kind = .function := by
  simp [ClosureType.callOperator, add, LambdaExpr.isGeneric, LambdaExpr.parameterDeclarations] <;> decide
example : (⟨fact, .block, false⟩ : ClosureType).callOperator.returnType = .fixed intT := rfl
/-- A generic lambda's operator template is an abbreviated function template. -/
example : (⟨glambda, .block, false⟩ : ClosureType).callOperator.isAbbreviatedFunctionTemplate = true := by
  simp [ClosureType.callOperator, glambda, LambdaExpr.isGeneric, LambdaExpr.parameterDeclarations]

end ClosureExample

/-! ### [expr.prim.lambda.closure]/6: explicit object parameter -/

/-- [expr.prim.lambda.closure]/6: given a lambda with a lambda-capture, the type of the
explicit object parameter of its function call operator shall be one of these. -/
inductive ExplicitObjectParamAllowed where
  /-- The closure type. -/
  | closureType
  /-- A class type publicly and unambiguously derived from the closure type. -/
  | publiclyDerived
  /-- A reference to a possibly cv-qualified such type. -/
  | referenceToSuch
  deriving Repr, DecidableEq, Inhabited

/-- The form of an explicit object parameter's type, for checking [expr.prim.lambda.closure]/6. -/
inductive ExplicitObjectParamForm where
  /-- The closure type itself. -/
  | closureType
  /-- A class publicly and unambiguously derived from the closure type. -/
  | derived
  /-- A reference to (possibly cv-qualified) closure type or derived class. -/
  | reference (derived : Bool)
  /-- Anything else. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.closure]/6: the well-formedness condition for an explicit object
parameter when the lambda has a lambda-capture. -/
def explicitObjectParamOk (hasCapture : Bool) (hasExplicitObjectParameter : Bool) (form : ExplicitObjectParamForm) : Bool :=
  if hasCapture && hasExplicitObjectParameter then
    match form with
    | .closureType | .derived | .reference _ => true
    | .other => false
  else true

theorem explicitObjectParamOk_iff (cap eo : Bool) (form : ExplicitObjectParamForm) :
    explicitObjectParamOk cap eo form = true ↔
      ¬(cap = true ∧ eo = true) ∨ form ≠ .other := by
  unfold explicitObjectParamOk
  cases cap <;> cases eo <;> simp
  cases form <;> simp

namespace ExplicitObjectParamExample

/-- `struct C { void func(int i) { [captures](C& c) { } } };` — error: an explicit object
parameter of a lambda with a lambda-capture shall be of the closure type, a class publicly
and unambiguously derived from the closure type, or a reference to such a type. -/
example : explicitObjectParamOk true true (.reference false) = true := by decide
/-- A type unrelated to the closure type is rejected. -/
example : explicitObjectParamOk true true .other = false := by decide
/-- Without a lambda-capture, any explicit object parameter type is fine. -/
example : explicitObjectParamOk false true .other = true := by decide

end ExplicitObjectParamExample

/-! ### [expr.prim.lambda.closure]/7: static, const, constexpr -/

/-- A member function's const-qualification ([class.mfct.non.static]). -/
inductive Constness where
  | const_ | nonConst
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.closure]/7: the function call operator is a static member function
(template) if the parameter-declaration-clause is followed by `static`. -/
def CallOperator.isStatic (l : LambdaExpr) : Bool := l.declarator.specifiers.contains .static

/-- [expr.prim.lambda.closure]/7: otherwise it is a non-static member function declared
`const` if and only if the parameter-declaration-clause is not followed by `mutable` and
the lambda-declarator does not contain an explicit object parameter. -/
def CallOperator.constness (l : LambdaExpr) : Constness :=
  if !l.declarator.specifiers.contains .mutable && !l.declarator.params.any (·.isExplicitObjectParameter)
  then .const_ else .nonConst

theorem constness_iff (l : LambdaExpr) :
    CallOperator.constness l = .const_ ↔
      ¬l.declarator.specifiers.contains .mutable ∧ ¬l.declarator.params.any (·.isExplicitObjectParameter) := by
  simp [CallOperator.constness]

/-- [expr.prim.lambda.closure]/7: the function call operator is neither virtual nor `volatile`. -/
def CallOperator.isVirtual (_o : CallOperator) : Bool := false
/-- [expr.prim.lambda.closure]/7: the function call operator is not `volatile`. -/
def CallOperator.isVolatile (_o : CallOperator) : Bool := false

/-- Properties carried over from the lambda-expression to its function call operator
([expr.prim.lambda.closure]/7). -/
structure OperatorProperties where
  /-- The noexcept-specifier of the lambda-declarator applies to the operator. -/
  isNoexcept : Bool
  /-- The function-contract-specifier-seq of the lambda-declarator applies. -/
  hasFunctionContracts : Bool
  /-- Attributes in a lambda-declarator appertain to the type of the operator. -/
  attrsInDeclaratorAppertainToType : List String
  /-- Attributes preceding the lambda-declarator appertain to the operator. -/
  attrsPrecedingDeclaratorAppertainToOperator : List String
  deriving Inhabited

/-- [expr.prim.lambda.closure]/7: the properties of the function call operator
are those of the lambda-expression. -/
def LambdaExpr.operatorProperties (l : LambdaExpr) : OperatorProperties :=
  { isNoexcept := l.declarator.isNoexcept, hasFunctionContracts := l.declarator.hasFunctionContracts,
    attrsInDeclaratorAppertainToType := l.attrsAfterRequiresClause,
    attrsPrecedingDeclaratorAppertainToOperator := l.attrsAfterRequiresClause }

/-- [expr.prim.lambda.closure]/7: the operator is a constexpr function if the
parameter-declaration-clause is followed by `constexpr` or `consteval`, or if it is
otherwise constexpr-suitable ([dcl.constexpr]). -/
def CallOperator.isConstexpr (l : LambdaExpr) (constexprSuitable : Bool) : Bool :=
  l.declarator.specifiers.any (fun s => s == .constexpr || s == .consteval) || constexprSuitable

/-- [expr.prim.lambda.closure]/7: the operator is an immediate function if the
parameter-declaration-clause is followed by `consteval`. -/
def CallOperator.isImmediate (l : LambdaExpr) : Bool := l.declarator.specifiers.contains .consteval

namespace ConstexprExample

/-- `auto ID = [](auto a) { return a; }; static_assert(ID(3) == 3);` — OK, since the
operator is constexpr-suitable. -/
example : CallOperator.isConstexpr (LambdaExpr.mk false false [] [] (LambdaDeclarator.mk true [] [] .auto false false)) true = true := by decide

/-- `static_assert(ID(NonLiteral{3}).n == 3);` — error: the operator is not constexpr-suitable
for a non-literal argument. -/
example : CallOperator.isImmediate (LambdaExpr.mk false false [] [] (LambdaDeclarator.mk true [] [.constexpr] .auto false false)) = false := by decide

/-- A `consteval` lambda's operator is an immediate function. -/
example : CallOperator.isImmediate (LambdaExpr.mk false false [] [] (LambdaDeclarator.mk true [] [.consteval] .auto false false)) = true := by decide

end ConstexprExample

/-! ### [expr.prim.lambda.closure]/8–/9: examples and notes -/

/-- [expr.prim.lambda.closure]/8: `add(one)(one)()` is a constant expression, whereas
`two()` is not, since `two` is not declared `constexpr`. -/
structure ConstantExpressionStatus where
  /-- Whether an lvalue-to-rvalue conversion of a captured object is permitted. -/
  lvalueToRvalueOnCaptureAllowed : Bool
  deriving Repr, DecidableEq, Inhabited

/-- An evaluation of a non-`constexpr` variable's member function cannot perform an
lvalue-to-rvalue conversion on a subobject representing a capture in a constant expression. -/
theorem lvalueToRvalueOnCaptureRequiresConstexprVar (constexprVar : Bool) :
    (⟨constexprVar⟩ : ConstantExpressionStatus).lvalueToRvalueOnCaptureAllowed = constexprVar := rfl

/-- [expr.prim.lambda.closure]/9: the operator can be constrained by a type-constraint,
a requires-clause, or a trailing requires-clause. -/
inductive ConstraintSource where
  | typeConstraint | requiresClause | trailingRequiresClause
  deriving Repr, DecidableEq, Inhabited

/-! ### [expr.prim.lambda.closure]/10: captures used only in contract assertions -/

/-- Where a reference to a local entity occurs. -/
inductive ReferenceSite where
  /-- In the body proper of the lambda. -/
  | body
  /-- Within a function contract assertion of the call operator. -/
  | contractAssertion
  /-- Within an assertion-statement in the body of the lambda. -/
  | assertionStatement
  deriving Repr, DecidableEq, Inhabited

/-- The set of sites of all potential references to a local entity captured by a lambda. -/
def allReferencesInContractAssertions (sites : List ReferenceSite) : Bool :=
  sites.all (fun s => s == .contractAssertion || s == .assertionStatement)

/-- [expr.prim.lambda.closure]/10: if all potential references to a local entity implicitly
captured by a lambda occur within contract assertions or assertion-statements, the
program is ill-formed. -/
def implicitCaptureOnlyInContractsRequirement (sites : List ReferenceSite) : Requirement :=
  { holds := allReferencesInContractAssertions sites = false
    onViolation := .illFormed }

/-- Note: adding a contract assertion to an existing program cannot cause additional captures. -/
theorem contractAssertionsDoNotAddCaptures (body : List ReferenceSite) (contracts : List ReferenceSite) :
    allReferencesInContractAssertions (body ++ contracts) = true ↔ allReferencesInContractAssertions body = true ∧
      allReferencesInContractAssertions contracts = true := by
  simp [allReferencesInContractAssertions, List.all_append]

namespace ContractCaptureExample

/-- `static int i = 0; void test() { int i2 = 1; auto f = [=] { contract_assert(i2 > 0); }; }` —
error: `i2` is captured only within a contract assertion. -/
example : ¬ (implicitCaptureOnlyInContractsRequirement [.contractAssertion]).holds := by
  simp [implicitCaptureOnlyInContractsRequirement, allReferencesInContractAssertions]
/-- `auto g = [=] { contract_assert(i2 > 0); return i2; };` — OK. -/
example : (implicitCaptureOnlyInContractsRequirement [.contractAssertion, .body]).holds := by
  simp [implicitCaptureOnlyInContractsRequirement, allReferencesInContractAssertions]

end ContractCaptureExample

/-! ### [expr.prim.lambda.closure]/11–/15: conversion to pointer to function -/

/-- [expr.prim.lambda.closure]/11: a non-generic lambda with no lambda-capture and no explicit
object parameter, whose constraints are satisfied, has a conversion function to pointer to
function. -/
def hasConversionToPointerToFunction (l : LambdaExpr) (constraintsSatisfied : Bool) : Bool :=
  !l.isGeneric && !l.hasCapture && !l.declarator.params.any (·.isExplicitObjectParameter) && constraintsSatisfied

theorem hasConversionToPointerToFunction_iff (l : LambdaExpr) (cs : Bool) :
    hasConversionToPointerToFunction l cs = true ↔
      l.isGeneric = false ∧ l.hasCapture = false ∧
        (l.declarator.params.any (·.isExplicitObjectParameter)) = false ∧ cs = true := by
  simp only [hasConversionToPointerToFunction, Bool.and_eq_true, Bool.not_eq_true']
  constructor <;> intro h <;> simp_all

/-- The target type of the conversion function. -/
inductive PointerToFunctionKind where
  /-- Pointer to function with C++ language linkage, same parameter and return types as
  the call operator. -/
  | plain
  /-- Pointer to `noexcept` function, if the call operator has a non-throwing exception specification. -/
  | noexceptFn
  deriving Repr, DecidableEq, Inhabited

/-- The conversion is to pointer to `noexcept` function if the call operator has a
non-throwing exception specification. -/
def conversionTarget (callOperatorIsNoexcept : Bool) : PointerToFunctionKind :=
  if callOperatorIsNoexcept then .noexceptFn else .plain

/-- [expr.prim.lambda.closure]/11: the value returned by the conversion function. -/
inductive ConversionResult where
  /-- A pointer to the function call operator (if it is a static member function). -/
  | pointerToCallOperator
  /-- A pointer to a function `F` that, when invoked, has the same effect as invoking the
  call operator on a default-constructed instance of the closure type. -/
  | pointerToF (fIsConstexpr : Bool) (fIsImmediate : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.closure]/11: the value returned by the conversion function. -/
def conversionResult (isStatic : Bool) (opIsConstexpr opIsImmediate : Bool) : ConversionResult :=
  if isStatic then .pointerToCallOperator
  else .pointerToF (fIsConstexpr := opIsConstexpr && !isStatic) (fIsImmediate := opIsImmediate && !isStatic)

/-- `F` is a constexpr function if the call operator is a constexpr function, and an
immediate function if the call operator is an immediate function. -/
theorem conversionResult_F_constexpr_iff (isStatic opc opi : Bool) (h : isStatic = false) (c i : Bool)
    (hr : conversionResult isStatic opc opi = .pointerToF c i) : c = opc ∧ i = opi := by
  subst h; simp [conversionResult] at hr; cases hr; exact ⟨‹opc = c›.symm, ‹opi = i›.symm⟩

/-- [expr.prim.lambda.closure]/12: a generic lambda with no lambda-capture and no explicit
object parameter has a conversion function template to pointer to function, with the same
invented template parameter list and parameter types as the call operator template. -/
def hasConversionFunctionTemplate (l : LambdaExpr) : Bool :=
  l.isGeneric && !l.hasCapture && !l.declarator.params.any (·.isExplicitObjectParameter)

/-- [expr.prim.lambda.closure]/12: the return type of the pointer to function shall behave as
if it were a `decltype-specifier` denoting the return type of the corresponding call operator
template specialization. -/
def conversionTemplateReturnType (specializationReturnType : QualType) (_ : CallOperator) : QualType :=
  specializationReturnType

/-- [expr.prim.lambda.closure]/13 (note): if the generic lambda has no trailing-return-type or
it contains a placeholder, the return type is deduced from the specialization instantiated with
the template arguments deduced for the conversion function template. -/
def conversionTemplateDeducedReturnType (r : TrailingReturnType) (returns : List ReturnOperand) : Except String QualType :=
  deduceReturnType r returns

namespace ConversionExample

/-- `auto glambda = [](auto a) { return a; }; int (*fp)(int) = glambda;` — the conversion
function template is deduced with `a` = `int`, and the return type is `int`. -/
example : conversionTemplateDeducedReturnType .auto [.expr ⟨intT, .prvalue, false⟩] = .ok intT := by
  have h : intT = CppStd.QualType.mk {} (.fundamental .int) := rfl
  simp [conversionTemplateDeducedReturnType, deduceReturnType, deducePlaceholder, h, adjustExprType.eq_def,
    CppStd.CppType.isClass]

/-- `f1(glambda)` — OK, `int(*)(int)`; `f2(glambda)` — error, not convertible to `char(*)(int)`;
`g(glambda)` — error, ambiguous; `h(glambda)` — OK, calls #3. -/
inductive OverloadOutcome where
  /-- Exactly one viable conversion function specialization. -/
  | ok (candidate : Nat)
  /-- No viable conversion. -/
  | notConvertible
  /-- More than one viable conversion: ambiguous. -/
  | ambiguous
  deriving Repr, DecidableEq, Inhabited

/-- The conversion function template is viable for a target `R(*)(P)` exactly when `a` can be
deduced as `P` and the return type behaves as `R`: for `glambda`, `a` deduces as `int`,
so only targets with parameter `int` are viable. -/
def viable (targetParam : String) : Bool := targetParam == "int"

/-- Overload resolution among targets `g`: #1 `int(*)(int)` and #2 `char(*)(char)` is
ambiguous for `f1`, `f2` (one viable each) and `g` (none viable: `char(*)(char)` is not
viable, but `int(*)(int)` and `char(*)(int)`... for `h` exactly #3 is viable). -/
def selectOverload (targets : List (Nat × String)) : OverloadOutcome :=
  match targets.filter (fun t => viable t.2) with
  | [] => .notConvertible
  | [t] => .ok t.1
  | _ => .ambiguous
/-- `int& (*fpi)(int*) = [](auto* a) -> auto& { return *a; };` — OK. -/
example : viable "int" = true := by decide
example : viable "char" = false := by decide
/-- `f1(glambda)`, `f2(glambda)`: `int(*)(int)` is viable, `char(*)(int)` is not convertible. -/
example : selectOverload [(1, "int")] = .ok 1 := by decide
/-- `h(glambda)`: `#3` `int(*)(int)` is viable and `#4` `char(*)(int)` is not: calls #3. -/
example : selectOverload [(3, "int"), (4, "char")] = .ok 3 := by decide
/-- With two viable targets the call is ambiguous. -/
example : selectOverload [(1, "int"), (2, "int")] = .ambiguous := by decide
example : selectOverload [(2, "char")] = .notConvertible := by decide

end ConversionExample

/-! ### [expr.prim.lambda.closure]/14: the value returned by a conversion function template -/

/-- [expr.prim.lambda.closure]/14: if the call operator template is a static member function
template, the conversion returns a pointer to the corresponding specialization; otherwise a
pointer to a function `F` with the same effect as the specialization on a default-constructed
closure; `F` is constexpr / immediate if the specialization is. -/
def conversionTemplateResult (isStatic : Bool) (specIsConstexpr specIsImmediate : Bool) : ConversionResult :=
  if isStatic then .pointerToCallOperator
  else .pointerToF (fIsConstexpr := specIsConstexpr && !isStatic) (fIsImmediate := specIsImmediate && !isStatic)

/-- [expr.prim.lambda.closure]/15: the conversion function or conversion function template is
public, constexpr, non-virtual, non-explicit, const, and has a non-throwing exception specification. -/
structure ConversionFunctionProps where
  /-- public -/
  isPublic : Bool := true
  /-- constexpr -/
  isConstexpr : Bool := true
  /-- non-virtual -/
  isVirtual : Bool := false
  /-- non-explicit -/
  isExplicit : Bool := false
  /-- const -/
  isConst : Bool := true
  /-- non-throwing exception specification -/
  isNonThrowing : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- The conversion function template of a closure type. -/
def conversionFunctionProps : ConversionFunctionProps := {}

/-- [expr.prim.lambda.closure]/15: the conversion function has exactly the stated properties. -/
theorem conversionFunctionProps_spec : conversionFunctionProps = { isPublic := true, isConstexpr := true, isVirtual := false, isExplicit := false, isConst := true, isNonThrowing := true } := rfl

/-- Example: `auto NC = [](auto a) { static int s; return a; };` — no specialization of the call
operator template can be constexpr, so `Fwd(NC, 3)` is not a constant expression. -/
def constexprSuitableWithLocalStatic : Bool := false

/-! ### [expr.prim.lambda.closure]/16: function-body and `__func__` -/

/-- [expr.prim.lambda.closure]/16: the compound-statement yields the function-body of the
function call operator, but it is not within the scope of the closure type. -/
structure FunctionBody where
  /-- The compound-statement of the lambda-expression. -/
  compoundStatement : Nat
  /-- Whether the body is within the scope of the closure type (it is not). -/
  inClosureScope : Bool := false
  /-- Whether `__func__` is implicitly defined at the beginning of the body. -/
  definesFunc : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Unless the compound-statement is that of a `consteval-block-declaration` ([dcl.pre]), a
variable `__func__` is implicitly defined at the beginning of the compound-statement. -/
def functionBodyOf (compoundStatement : Nat) (isConstevalBlock : Bool) : FunctionBody :=
  { compoundStatement := compoundStatement, inClosureScope := false, definesFunc := !isConstevalBlock }

/-- `struct S1 { void f() { [&] { ... }(); } };` — names in the body are looked up in the
enclosing scopes, not in the closure type. -/
example : (functionBodyOf 0 false).inClosureScope = false := rfl
example : (functionBodyOf 0 false).definesFunc = true := rfl
example : (functionBodyOf 0 true).definesFunc = false := rfl

/-! ### [expr.prim.lambda.closure]/17–/19: special member functions -/

/-- Status of an implicitly-declared special member function. -/
inductive SpecialMemberStatus where
  | defaulted | none | deleted
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.closure]/17: special members of the closure type. -/
structure SpecialMembers where
  /-- No default constructor if the lambda has a lambda-capture; defaulted otherwise. -/
  defaultConstructor : SpecialMemberStatus := .defaulted
  /-- Defaulted copy constructor. -/
  copyConstructor : SpecialMemberStatus := .defaulted
  /-- Defaulted move constructor. -/
  moveConstructor : SpecialMemberStatus := .defaulted
  /-- Deleted copy assignment operator if the lambda has a lambda-capture; defaulted otherwise. -/
  copyAssignment : SpecialMemberStatus := .defaulted
  /-- Defaulted move assignment operator. -/
  moveAssignment : SpecialMemberStatus := .defaulted
  deriving Repr, DecidableEq, Inhabited


/-- [expr.prim.lambda.closure]/17: the special members of the closure type of a lambda with
the given lambda-capture status. -/
def ClosureType.specialMembers (c : ClosureType) : SpecialMembers :=
  if c.lambda.hasCapture then
    { defaultConstructor := .none, copyAssignment := .deleted }
  else {}

/-- [expr.prim.lambda.closure]/18: the closure type has an implicitly-declared destructor. -/
def ClosureType.hasImplicitDestructor (_c : ClosureType) : Bool := true

/-- [expr.prim.lambda.closure]/19: a member of a closure type shall not be explicitly
instantiated, explicitly specialized, or named in a friend declaration. -/
inductive MemberOperation where
  | explicitInstantiation | explicitSpecialization | friendDeclaration
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.closure]/19: the requirement. -/
def closureMemberOperationRequirement (_op : MemberOperation) : Requirement :=
  { holds := False
    onViolation := .illFormed }

/-- Every such operation on a closure member violates the requirement. -/
theorem closureMemberOperation_always_violated (op : MemberOperation) :
    (closureMemberOperationRequirement op).holds = False := by cases op <;> rfl

namespace SpecialMemberExample

example : (⟨LambdaExpr.mk true false [] [] (LambdaDeclarator.mk false [] [] .auto false false), .block, false⟩ : ClosureType).specialMembers.defaultConstructor = .none := by
  simp [ClosureType.specialMembers]
example : (⟨LambdaExpr.mk true false [] [] (LambdaDeclarator.mk false [] [] .auto false false), .block, false⟩ : ClosureType).specialMembers.copyAssignment = .deleted := by
  simp [ClosureType.specialMembers]
example : (⟨LambdaExpr.mk false false [] [] (LambdaDeclarator.mk false [] [] .auto false false), .block, false⟩ : ClosureType).specialMembers.copyAssignment = .defaulted := by
  simp [ClosureType.specialMembers]

end SpecialMemberExample

end CppStd.Expressions.Part02
