import CppStd.Declarations.Part02.Fct

/-!
# [dcl.fct.default]: Default arguments

Default arguments as initializer-clauses (/1), the `point` example (/2), where
they may appear (/3), adding them in later declarations (/4), the no-diagnostic
rule for inline functions (/5), friends (/6), semantic constraints and name
lookup (/7), complete-class context (/8), member functions (/9), local
variables (/10), `this` (/11), evaluation (/12) and non-static members (/13).
-/

namespace CppStd.Declarations.Part02

/-! ## [dcl.fct.default]/1: default arguments -/

/-- [dcl.fct.default]/1: an initializer-clause specified in a parameter-declaration
that is not a template-parameter is used as a default argument; default
arguments are used in calls where trailing arguments are missing. -/
def defaultArgumentOf (p : Parameter) (isTemplateParameter : Bool) : Option InitializerClause :=
  if isTemplateParameter then none else p.default

/-- A parameter with a default argument. -/
def hasDefault (p : Parameter) : Bool := p.default.isSome

/-- [expr.call]: trailing arguments missing in a call are supplied from the
default arguments; a call with `argc` arguments is allowed if every parameter
beyond `argc` has a default argument (or is a pack, with the clause variadic). -/
def callWithDefaultArguments_wf (c : ParameterClause) (argc : Nat) : Bool :=
  let ps := effectiveParameters c
  argc ≤ ps.length &&
    (ps.drop argc).all (fun p => hasDefault p || p.pack) ||
  (c.variadic && argc ≥ (ps.takeWhile (fun p => !hasDefault p && !p.pack)).length)

/-- Pair each element of a list with its index. -/
def withIndex {α : Type _} (l : List α) : List (α × Nat) := l.zip (List.range l.length)

/-! ## [dcl.fct.default]/2: the `point` example -/

namespace Ex

/-- `void point(int = 3, int = 4);` -/
def point : ParameterClause :=
  .params [{ type := .unqual (.fundamental .int), default := some .empty },
    { type := .unqual (.fundamental .int), default := some .empty }]

/-- The function can be called with zero, one or two arguments. -/
example : callWithDefaultArguments_wf point 0 = true ∧ callWithDefaultArguments_wf point 1 = true ∧
    callWithDefaultArguments_wf point 2 = true ∧ callWithDefaultArguments_wf point 3 = false := by decide

/-- The arguments of a call, with the defaults `[3, 4]` filled in: `point(1)`
is equivalent to `point(1, 4)` and `point()` to `point(3, 4)`. -/
def fillDefaults (defaults : List Nat) (supplied : List Nat) : List Nat :=
  (withIndex defaults).map fun x => supplied[x.2]?.getD x.1

/-- `point(1)` is `point(1, 4)` and `point()` is `point(3, 4)`. -/
example : fillDefaults [3, 4] [1] == [1, 4] ∧ fillDefaults [3, 4] [] == [3, 4] := by decide

/-- `point(1, 2)` : as written. -/
example : fillDefaults [3, 4] [1, 2] == [1, 2] := by decide

end Ex

/-! ## [dcl.fct.default]/3: where default arguments may appear -/

/-- [dcl.fct.default]/3: a default argument shall be specified only in the
parameter-declaration-clause of a function declaration or lambda-declarator. -/
inductive DefaultArgumentContext where
  /-- Parameter-declaration-clause of a function declaration. -/
  | functionDeclaration
  /-- Lambda-declarator. -/
  | lambdaDeclarator
  /-- A parameter of a template-parameter-list ([temp.param]). -/
  | templateParameter
  /-- Within a declarator or abstract-declarator of a parameter-declaration. -/
  | nestedDeclarator
  /-- A declaration of a pointer to function, reference to function or a
  typedef declaration (footnote). -/
  | pointerReferenceOrTypedef
  deriving Repr, DecidableEq, Inhabited

/-- A default argument shall not be specified for a function parameter pack. -/
def defaultArgumentContext_wf (ctx : DefaultArgumentContext) (isPack : Bool) : Bool :=
  (ctx == .functionDeclaration || ctx == .lambdaDeclarator) && !isPack

/-- Examples. -/
example : defaultArgumentContext_wf .functionDeclaration false = true ∧
    defaultArgumentContext_wf .lambdaDeclarator false = true ∧
    defaultArgumentContext_wf .functionDeclaration true = false ∧
    defaultArgumentContext_wf .nestedDeclarator false = false ∧
    defaultArgumentContext_wf .pointerReferenceOrTypedef false = false ∧
    defaultArgumentContext_wf .templateParameter false = false := by decide

/-! ## [dcl.fct.default]/4: adding default arguments in later declarations -/

/-- A declaration of a function with its host scope and its parameter clause. -/
structure FunctionDeclaration where
  /-- Host scope ([basic.scope.scope]). -/
  hostScope : Nat
  /-- Parameter-declaration-clause of this declaration. -/
  clause : ParameterClause
  /-- Whether this declaration is a definition. -/
  isDefinition : Bool := false
  deriving Repr, Inhabited

/-- [dcl.fct.default]/4: in a given function declaration, each parameter
subsequent to a parameter with a default argument shall have a default argument
supplied in this or a previous declaration, unless the parameter was expanded
from a parameter pack or is a function parameter pack. -/
def trailingParametersHaveDefaults (ps : List Parameter) : Bool :=
  match ps with
  | [] => true
  | p :: rest => if hasDefault p then rest.all (fun q => hasDefault q || q.pack) else trailingParametersHaveDefaults rest

/-- A default argument cannot be redefined by a later declaration (not even to
the same value). -/
def noRedefinition (earlier : List Parameter) (later : List Parameter) : Bool :=
  (withIndex earlier).all fun x => !(hasDefault x.1 && (later[x.2]?.map hasDefault |>.getD false))

/-- For non-template functions, default arguments can be added in later
declarations of a function that have the same host scope; declarations with
different host scopes have completely distinct sets of default arguments. -/
def sameHostScope (d1 d2 : FunctionDeclaration) : Bool := d1.hostScope == d2.hostScope

/-- The accumulated set of default arguments of a declaration, given the
reachable earlier declarations in the same host scope (in order). -/
def accumulatedDefaults (ds : List FunctionDeclaration) : List Parameter :=
  match ds with
  | [] => []
  | [d] => d.clause.parameters
  | d :: rest =>
      let acc := accumulatedDefaults rest
      (withIndex d.clause.parameters).map fun x =>
        if hasDefault x.1 then x.1 else acc[x.2]?.getD x.1

/-- Well-formedness of a sequence of declarations of one function in one host
scope: defaults may be added but not redefined, and in each declaration every
parameter after one with a default has a default (or is a pack). -/
def declarationSequence_wf (ds : List FunctionDeclaration) : Bool :=
  match ds with
  | [] => true
  | [d] => trailingParametersHaveDefaults (effectiveParameters d.clause)
  | d :: rest =>
      noRedefinition (accumulatedDefaults rest) (effectiveParameters d.clause) &&
      trailingParametersHaveDefaults (effectiveParameters d.clause) &&
      declarationSequence_wf rest

namespace Ex

/-- `void g(int = 0, ...);` : OK, the ellipsis is not a parameter so it can
follow a parameter with a default argument. -/
example : trailingParametersHaveDefaults [{ type := .unqual (.fundamental .int), default := some .empty }] = true ∧
    defaultArgumentContext_wf .functionDeclaration false = true := by decide

/-- `void f(int, int); void f(int, int = 7);` : the default is added in a later
declaration in the same (global) scope. -/
def f1 : FunctionDeclaration := ⟨0, .params [{ type := .unqual (.fundamental .int) }, { type := .unqual (.fundamental .int) }], false⟩
def f2 : FunctionDeclaration := ⟨0, .params [{ type := .unqual (.fundamental .int) }, { type := .unqual (.fundamental .int), default := some .empty }], false⟩

example : declarationSequence_wf [f2, f1] = true := by decide

/-- `void h() { f(3); void f(int = 1, int); }` : the call `f(3)` is OK since
the outer declarations supply the default; the inner declaration is ill-formed
because a parameter with a default argument is followed by one without. -/
def fInner : FunctionDeclaration := ⟨1, .params [{ type := .unqual (.fundamental .int), default := some .empty }, { type := .unqual (.fundamental .int) }], false⟩

example : trailingParametersHaveDefaults (effectiveParameters fInner.clause) = false ∧
    sameHostScope fInner f2 = false := by decide

/-- `void m() { void f(int, int); f(4); void f(int, int = 5); f(4);
void f(int, int = 5); }` : the first `f(4)` is an error (no defaults in the
inner scope), the second is OK, and the third declaration redefines the default. -/
def fInnerNoDefault : FunctionDeclaration := ⟨1, .params [{ type := .unqual (.fundamental .int) }, { type := .unqual (.fundamental .int) }], false⟩
def fInnerDefault5 : FunctionDeclaration := ⟨1, .params [{ type := .unqual (.fundamental .int) }, { type := .unqual (.fundamental .int), default := some .empty }], false⟩

example : callWithDefaultArguments_wf fInnerNoDefault.clause 1 = false ∧
    declarationSequence_wf [fInnerDefault5, fInnerNoDefault] = true ∧
    declarationSequence_wf [fInnerDefault5, fInnerDefault5, fInnerNoDefault] = false := by decide

/-- `void n() { f(6); }` : OK, calls `f(6, 7)` with the default from the
global scope. -/
example : callWithDefaultArguments_wf f2.clause 1 = true := by decide

/-- `template<class ... T> struct C { void f(int n = 0, T...); }; C<int> c;` :
OK, the parameter expanded from the pack need not have a default. -/
example : trailingParametersHaveDefaults [{ type := .unqual (.fundamental .int), default := some .empty },
    { type := .unqual (.fundamental .int), pack := true }] = true := by decide

end Ex

/-! ## [dcl.fct.default]/5: inline functions -/

/-- Two translation units define the same inline function (abstractly: both
end with a definition of the function declared by the same declarations). -/
def inlineFunctionDefinedIn (tu1 tu2 : List FunctionDeclaration) : Prop :=
  ∃ d1 ∈ tu1, ∃ d2 ∈ tu2, d1.isDefinition ∧ d2.isDefinition ∧ d1.hostScope = d2.hostScope

/-- [dcl.fct.default]/5 (no diagnostic required): for a given inline function
defined in different translation units, the accumulated sets of default
arguments at the end of the translation units shall be the same. -/
def inlineSameDefaults : Requirement :=
  { holds := ∀ (tu1 tu2 : List FunctionDeclaration),
      inlineFunctionDefinedIn tu1 tu2 → accumulatedDefaults tu1 = accumulatedDefaults tu2
    onViolation := .illFormedNDR }

/-- The rule is a no-diagnostic-required rule. -/
example : inlineSameDefaults.onViolation = Conformance.illFormedNDR := by decide

/-! ## [dcl.fct.default]/6: friends -/

/-- [dcl.fct.default]/6: if a friend declaration `D` specifies a default
argument expression, that declaration shall be a definition and there shall be
no other declaration of the function or function template reachable from `D`
or from which `D` is reachable. -/
def friendDefaultArgument_wf (isDefinition : Bool) (otherReachableDeclarations : Nat) : Bool :=
  isDefinition && otherReachableDeclarations == 0

/-- A friend declaration with a default argument that is not a definition is
ill-formed. -/
example : friendDefaultArgument_wf false 0 = false ∧ friendDefaultArgument_wf true 0 = true ∧
    friendDefaultArgument_wf true 1 = false := by decide

/-! ## [dcl.fct.default]/7: semantic constraints and name lookup -/

/-- [dcl.fct.default]/7: the default argument has the same semantic constraints
as the initializer in a declaration of a variable of the parameter type, using
copy-initialization semantics: the argument type must be convertible to the
parameter's type (identity or qualification conversion here). -/
def defaultArgumentInitializer_wf (paramType : QualType) (initType : QualType) : Bool :=
  initType.removeCV == paramType.removeCV ||
    (paramType.ty.isPointer && qualConverts initType paramType)

/-- The names in the default argument are looked up, and the semantic
constraints are checked, at the point where the default argument appears. -/
def lookupAt (declarationPoint : Nat) (names : List (String × Nat)) (name : String) : Option Nat :=
  (names.filter (fun (n, pt) => n == name && pt ≤ declarationPoint)).map (·.2) |>.getLast?

/-- The example: `int a = 1; int g(int x = f(a));` looks up `a` to the global
`a`; `g()` later calls `f` with the value of `::a` (2 after `a = 2`), not the
local `a` (3). -/
def exNames : List (String × Nat) := [("a", 0), ("a", 1)]

/-- At the point of the default argument (0) only the global `a` is visible. -/
example : lookupAt 0 exNames "a" = some 0 := by decide

/-- The default argument denotes the global `a`, whose value at the call is 2. -/
def gCalledWith (globalA : Int) (_localA : Int) : Int := globalA

example : gCalledWith 2 3 = 2 := by decide

/-- An immediate invocation that is a potentially-evaluated subexpression of
the initializer-clause is neither evaluated nor checked for whether it is a
constant expression at that point. -/
def immediateInvocationCheckedAt (atDeclarationPoint : Bool) : Bool := !atDeclarationPoint

example : immediateInvocationCheckedAt true = false := by decide

/-! ## [dcl.fct.default]/8: complete-class context -/

/-- [dcl.fct.default]/8: a default argument is a complete-class context
([class.mem]); access checking applies to names in default arguments as
described in [class.access]. -/
def isCompleteClassContext (inDefaultArgument : Bool) : Bool := inDefaultArgument

/-- Names in default arguments are subject to access checking. -/
def accessChecked (_name : String) : Bool := true

/-! ## [dcl.fct.default]/9: member functions -/

/-- [dcl.fct.default]/9: except for member functions of templated classes, the
default arguments in a member function definition that appears outside of the
class definition are added to the set of default arguments provided by the
member function declaration in the class definition; the program is ill-formed
if a default constructor, copy or move constructor, or copy or move assignment
operator is so declared. -/
inductive SpecialMember where
  | defaultConstructor | copyConstructor | moveConstructor | copyAssignment | moveAssignment
  | ordinary
  deriving Repr, DecidableEq, Inhabited

/-- Well-formedness of default arguments on an out-of-class member definition. -/
def outOfClassDefaults_wf (_isTemplateClass : Bool) (kind : SpecialMember) : Bool :=
  match kind with
  | .ordinary => true
  | _ => false

/-- Default arguments for a member function of a templated class shall be
specified on the initial declaration within the templated class. -/
def templateClassDefaults_wf (declaredInClass : Bool) : Bool := declaredInClass

namespace Ex

/-- `class C { void f(int i = 3); void g(int i, int j = 99); };` -/
def Cf : FunctionDeclaration := ⟨0, .params [{ type := .unqual (.fundamental .int), default := some .empty }], false⟩
def Cg : FunctionDeclaration := ⟨0, .params [{ type := .unqual (.fundamental .int) }, { type := .unqual (.fundamental .int), default := some .empty }], false⟩

/-- `void C::f(int i = 3) {}` : error, default argument already specified in
class scope. -/
def CfDef : FunctionDeclaration := ⟨1, .params [{ type := .unqual (.fundamental .int), default := some .empty }], true⟩

example : noRedefinition Cf.clause.parameters CfDef.clause.parameters = false := by decide

/-- `void C::g(int i = 88, int j) {}` : OK, in this translation unit `C::g` can
be called with no arguments: the defaults accumulate to `(88, 99)`. -/
def CgDef : FunctionDeclaration := ⟨1, .params [{ type := .unqual (.fundamental .int), default := some .empty }, { type := .unqual (.fundamental .int) }], true⟩

example : noRedefinition Cg.clause.parameters CgDef.clause.parameters = true ∧
    (accumulatedDefaults [CgDef, Cg]).all hasDefault = true ∧
    callWithDefaultArguments_wf (.params (accumulatedDefaults [CgDef, Cg])) 0 = true := by
  decide

/-- Out-of-class definitions of special member functions with default arguments
are ill-formed; an ordinary member is fine. -/
example : outOfClassDefaults_wf false .copyConstructor = false ∧
    outOfClassDefaults_wf false .defaultConstructor = false ∧
    outOfClassDefaults_wf false .ordinary = true ∧ templateClassDefaults_wf true = true := by
  decide

end Ex

/-! ## [dcl.fct.default]/10: local variables -/

/-- [dcl.fct.default]/10: a local variable cannot be odr-used in a default
argument. -/
def odrUseOfLocal_wf (isLocal : Bool) (odrUsed : Bool) : Bool := !isLocal || !odrUsed

/-- `extern void g(int x = i);` : error, `i` is odr-used. -/
example : odrUseOfLocal_wf true true = false := by decide

/-- `extern void h(int x = sizeof(i));` : OK, `i` is not odr-used in an
unevaluated operand. -/
example : odrUseOfLocal_wf true false = true := by decide

/-! ## [dcl.fct.default]/11: `this` -/

/-- [dcl.fct.default]/11: the keyword `this` cannot appear in a default argument
of a member function ([expr.prim.this]). -/
def thisInDefaultArgument_wf (appears : Bool) : Bool := !appears

/-- `class A { void f(A* p = this) { } };` : error. -/
example : thisInDefaultArgument_wf true = false := by decide

/-! ## [dcl.fct.default]/12: evaluation -/

/-- [dcl.fct.default]/12: a default argument is evaluated each time the
function is called with no argument for the corresponding parameter. -/
def evaluationsOf (calls : Nat) : Nat := calls

/-- A parameter shall not appear as a potentially evaluated expression in a
default argument. -/
def parameterInDefaultArgument_wf (appearsPotentiallyEvaluated : Bool) : Bool :=
  !appearsPotentiallyEvaluated

/-- Parameters of a function declared before a default argument are in scope
and can hide namespace and class member names. -/
def parameterHides (paramNames : List String) (name : String) : Bool := name ∈ paramNames

namespace Ex

/-- `int a; int f(int a, int b = a);` : error, parameter `a` used as default
argument. -/
example : parameterHides ["a", "b"] "a" = true ∧ parameterInDefaultArgument_wf true = false := by decide

/-- `typedef int I; int g(float I, int b = I(2));` : error, parameter `I` is
found (it hides the typedef name). -/
example : parameterHides ["I", "b"] "I" = true ∧ parameterInDefaultArgument_wf true = false := by decide

/-- `int h(int a, int b = sizeof(a));` : OK, unevaluated operand. -/
example : parameterInDefaultArgument_wf false = true := by decide

/-- A default argument is evaluated at each call. -/
example : evaluationsOf 3 = 3 := by decide

end Ex

/-! ## [dcl.fct.default]/13: non-static members -/

/-- [dcl.fct.default]/13: a non-static member shall not be designated in a
default argument unless it is designated by the id-expression or
splice-expression of a class-member-access-expression, by an expression used
to form a pointer to member, or it appears as the operand of a
reflect-expression. -/
inductive MemberDesignation where
  /-- Designated by the id-expression of a class-member-access-expression. -/
  | classMemberAccess
  /-- Designated by an expression used to form a pointer to member. -/
  | pointerToMemberFormation
  /-- Operand of a reflect-expression. -/
  | reflectOperand
  /-- Designated in any other way (no object supplied). -/
  | unqualified
  deriving Repr, DecidableEq, Inhabited

/-- Whether the designation is allowed. -/
def memberDesignation_wf : MemberDesignation → Bool
  | .unqualified => false
  | _ => true

/-- `X::mem1()` with `int X::a` used as initializer without an object is
ill-formed; `X::mem2()` with `X()` supplied is well-formed. -/
example : memberDesignation_wf .unqualified = false ∧ memberDesignation_wf .classMemberAccess = true ∧
    memberDesignation_wf .pointerToMemberFormation = true ∧ memberDesignation_wf .reflectOperand = true := by
  decide

end CppStd.Declarations.Part02
