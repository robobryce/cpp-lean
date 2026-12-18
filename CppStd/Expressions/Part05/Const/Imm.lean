import CppStd.Expressions.Part05.Const.Core

/-!
# [expr.const.imm] Immediate functions
-/

namespace CppStd.Expressions.Part05

/-- The scope an expression is in, for [expr.const.imm]/1. -/
inductive EnclosingScope where
  /-- The innermost enclosing non-block scope is a function parameter scope. -/
  | functionParameter (ofImmediateFunction : Bool)
  /-- Some other non-block scope. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.imm]/1: an expression or conversion is in an immediate
function context if it is potentially evaluated and either its innermost
enclosing non-block scope is a function parameter scope of an immediate
function, it is a subexpression of a manifestly constant-evaluated expression
or conversion ([expr.const.defns]), or its enclosing statement is enclosed by
the compound-statement of a consteval if statement ([stmt.if]). -/
def inImmediateFunctionContext (potentiallyEvaluated : Bool) (scope : EnclosingScope)
    (subexprOfManifestlyConstantEvaluated : Bool) (enclosedByConstevalIf : Bool) : Bool :=
  potentiallyEvaluated &&
    (scope == .functionParameter true || subexprOfManifestlyConstantEvaluated || enclosedByConstevalIf)

/-- Inside a consteval function body, expressions are in an immediate
function context. -/
example : inImmediateFunctionContext true (.functionParameter true) false false = true := by decide
/-- In a constexpr function body they are not, unless manifestly constant-evaluated. -/
example : inImmediateFunctionContext true (.functionParameter false) false false = false := by decide
example : inImmediateFunctionContext true (.functionParameter false) true false = true := by decide
/-- Inside a consteval if statement. -/
example : inImmediateFunctionContext true .other false true = true := by decide
/-- Not potentially evaluated: not in an immediate function context. -/
example : inImmediateFunctionContext false (.functionParameter true) false false = false := by decide

/-- [expr.const.imm]/1: an invocation is an immediate invocation if it is a
potentially evaluated explicit or implicit invocation of an immediate
function and is not in an immediate function context. An aggregate
initialization is an immediate invocation if it evaluates a default member
initializer that has a subexpression that is an immediate-escalating
expression. -/
def isImmediateInvocation (potentiallyEvaluated : Bool) (invokesImmediateFunction : Bool)
    (inContext : Bool) : Bool :=
  potentiallyEvaluated && invokesImmediateFunction && !inContext

/-- [expr.const.imm]/1: an aggregate initialization whose default member
initializer contains an immediate-escalating subexpression. -/
def aggregateInitIsImmediateInvocation (hasEscalatingSubexprInDefaultMemberInitializer : Bool) : Bool :=
  hasEscalatingSubexprInDefaultMemberInitializer

example : isImmediateInvocation true true false = true := by decide
/-- An invocation in an immediate function context is not immediate. -/
example : isImmediateInvocation true true true = false := by decide
example : aggregateInitIsImmediateInvocation true = true := by decide

/-- [expr.const.imm]/2: a potentially evaluated expression or conversion is
immediate-escalating if it is neither initially in an immediate function
context nor a subexpression of an immediate invocation, and it is an
immediate constant expression or an immediate invocation that is not a
constant expression. -/
def isImmediateEscalating (potentiallyEvaluated : Bool) (initiallyInContext : Bool)
    (subexprOfImmediateInvocation : Bool) (isImmediateConstantExpr : Bool)
    (isImmediateInvocationNotConstant : Bool) : Bool :=
  potentiallyEvaluated && !initiallyInContext && !subexprOfImmediateInvocation &&
    (isImmediateConstantExpr || isImmediateInvocationNotConstant)

/-- [expr.const.imm]/2 example: `auto p = &ex<refl>;` — `F()` is an
immediate constant expression, hence immediate-escalating; `ex` is an
immediate function. -/
example : isImmediateEscalating true false false true false = true := by decide
/-- `auto p = &apply_to<id>;` — `F(i)` is an immediate invocation that is not
a constant expression. -/
example : isImmediateEscalating true false false false true = true := by decide
/-- In an immediate function context nothing escalates. -/
example : isImmediateEscalating true true false true true = false := by decide
/-- A subexpression of an immediate invocation does not escalate. -/
example : isImmediateEscalating true false true true true = false := by decide

/-- [expr.const.imm]/3: an immediate-escalating function is the call
operator of a lambda that is not declared `consteval`, a non-user-provided
defaulted function that is not declared `consteval`, or a function that is
not a prospective destructor and results from the instantiation of a
templated entity defined with the `constexpr` specifier. -/
inductive ImmediateEscalatingFunction where
  /-- Call operator of a lambda not declared `consteval`. -/
  | lambdaCallOperator (declaredConsteval : Bool)
  /-- A non-user-provided defaulted function not declared `consteval`. -/
  | defaulted (userProvided : Bool) (declaredConsteval : Bool)
  /-- A function resulting from the instantiation of a templated entity
  defined with `constexpr`, that is not a prospective destructor. -/
  | instantiatedFromConstexprTemplate (isProspectiveDestructor : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.imm]/3: whether the conditions hold. -/
def ImmediateEscalatingFunction.holds : ImmediateEscalatingFunction → Bool
  | .lambdaCallOperator c => !c
  | .defaulted u c => !u && !c
  | .instantiatedFromConstexprTemplate d => !d

/-- [expr.const.imm]/3: an immediate-escalating expression shall appear only
in an immediate-escalating function. -/
def escalatingExpressionRequirement (inImmediateEscalatingFunction : Bool) : Requirement :=
  ⟨inImmediateEscalatingFunction = true, .illFormed⟩

example : (escalatingExpressionRequirement true).holds := by
  unfold escalatingExpressionRequirement
  decide
example : ¬(escalatingExpressionRequirement false).holds := by
  unfold escalatingExpressionRequirement
  decide

/-- [expr.const.imm]/4: an immediate function is a function that is either
declared with the `consteval` specifier, or an immediate-escalating function
`F` whose function body contains an immediate-escalating expression whose
innermost enclosing non-block scope is `F`'s function parameter scope.
Default member initializers used to initialize a base or member subobject are
considered part of the function body. -/
def isImmediateFunction (declaredConsteval : Bool) (isEscalating : ImmediateEscalatingFunction)
    (bodyHasEscalatingExprInOwnScope : Bool) : Bool :=
  declaredConsteval || (isEscalating.holds && bodyHasEscalatingExprInOwnScope)

/-- A `consteval` function is immediate. -/
example : isImmediateFunction true (.defaulted true true) false = true := by decide
/-- A lambda's call operator with an escalating expression in its own scope is
immediate. -/
example : isImmediateFunction false (.lambdaCallOperator false) true = true := by decide
/-- Without such an expression it is not. -/
example : isImmediateFunction false (.lambdaCallOperator false) false = false := by decide
/-- A user-provided defaulted function is not immediate-escalating, so not immediate. -/
example : isImmediateFunction false (.defaulted true false) true = false := by decide
/-- A prospective destructor instantiated from a `constexpr` template is not
immediate-escalating, so not immediate. -/
example : isImmediateFunction false (.instantiatedFromConstexprTemplate true) true = false := by
  decide

/-- [expr.const.imm]/4: an expression or conversion is in an immediate
function context if its innermost enclosing non-block scope is a function
parameter scope of an immediate function ([expr.const.imm]/1); the
escalating expression in the body of an immediate-escalating function is
therefore in an immediate function context once the function is immediate. -/
theorem immediateFunction_makesContext (d : Bool) (e : ImmediateEscalatingFunction)
    (h : e.holds = true) (b : Bool) (hb : b = true) :
    inImmediateFunctionContext true (.functionParameter (isImmediateFunction d e b)) false false = true := by
  simp [inImmediateFunctionContext, isImmediateFunction, h, hb]

/-! ## The examples of [expr.const.imm]/5 -/

/-- Facts about an instantiation of a function template, used for the
examples. -/
structure FunctionFacts where
  /-- Declared `consteval`. -/
  declaredConsteval : Bool
  /-- The body calls `id(t)` with `T = int` (consteval `id`) or `char`
  (constexpr `id`). -/
  bodyCallsConstevalId : Bool
  /-- The body's call is already a constant expression (e.g. `id(42)`). -/
  callIsConstantExpr : Bool
  /-- The function is an immediate-escalating function. -/
  escalating : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.imm]/5: `f<char>` is not an immediate function, `f<int>` is;
`g<int>` is not, since `id(42)` is already a constant. -/
def fTemplate (T : Bool) : FunctionFacts where
  declaredConsteval := false
  bodyCallsConstevalId := T
  callIsConstantExpr := false
  escalating := true

/-- `f<char>`: `id(t)` calls the constexpr `id(char)`, which is not an
immediate invocation, hence not escalating. -/
example : ¬isImmediateFunction (fTemplate false).declaredConsteval (.instantiatedFromConstexprTemplate false)
    (fTemplate false).bodyCallsConstevalId && !(fTemplate false).callIsConstantExpr := by decide

/-- `f<int>`: `id(t)` is an immediate invocation that is not a constant
expression, so `f<int>` is an immediate function. -/
example : isImmediateFunction (fTemplate true).declaredConsteval (.instantiatedFromConstexprTemplate false)
    (fTemplate true).bodyCallsConstevalId && !(fTemplate true).callIsConstantExpr := by decide

/-- `g<int>`: `id(42)` is a constant expression, so it is not
immediate-escalating and `g<int>` is not immediate. -/
def gTemplate : FunctionFacts where
  declaredConsteval := false
  bodyCallsConstevalId := true
  callIsConstantExpr := true
  escalating := true

example : ¬isImmediateFunction gTemplate.declaredConsteval (.instantiatedFromConstexprTemplate false)
    (gTemplate.bodyCallsConstevalId && !gTemplate.callIsConstantExpr) := by decide

/-- `h<int>` is not an immediate function because `id(x)` in the default
argument is not evaluated when parsing the default argument; `hh<int>` is an
immediate function because of the invocation of `id` in the default argument
of `h<int>`. -/
def hTemplate : FunctionFacts := { gTemplate with bodyCallsConstevalId := false }

/-- [expr.const.imm]/5: `int i = hh<int>();` — `hh<int>()` is an
immediate-escalating expression outside of an immediate-escalating function,
so the program is ill-formed. -/
example : ¬(escalatingExpressionRequirement false).holds := by
  unfold escalatingExpressionRequirement
  decide
/-- `A(42).y` in `k<int>` is a constant expression, so `k<int>` is not an
immediate function. -/
example : isImmediateEscalating true false false false false = false := by decide

/-- [expr.const.imm]/5: the outcome of `const int i = l(c);`. -/
inductive LOutcome where
  /-- Dynamic initialization with a contract violation or undefined behavior. -/
  | dynamicViolationOrUB
  /-- Static initialization with the given value. -/
  | staticInit (value : Nat)
  /-- Dynamic initialization with undefined behavior. -/
  | dynamicUB
  deriving Repr, DecidableEq, Inhabited

/-- The outcome of `const int i = l(c);` for `c = 0..3`. -/
def lOutcome : Nat → LOutcome
  | 0 => .dynamicViolationOrUB
  | 1 => .staticInit 1
  | 2 => .dynamicUB
  | _ => .staticInit 3

example : lOutcome 0 = .dynamicViolationOrUB := by decide
example : lOutcome 1 = .staticInit 1 := by decide
example : lOutcome 2 = .dynamicUB := by decide
example : lOutcome 3 = .staticInit 3 := by decide

end CppStd.Expressions.Part05
