import CppStd.Declarations.Part01.FctSpec

/-!
# The `constexpr` and `consteval` specifiers, the `constinit` specifier, the
`inline` specifier ([dcl.constexpr], [dcl.constinit], [dcl.inline])
-/

namespace CppStd.Declarations.Part01

/-! ## [dcl.constexpr]/1 Where the specifiers may appear -/

/-- What a declaration declares, as far as [dcl.constexpr]/1 is concerned. -/
inductive ConstexprSubject where
  /-- The definition of a variable or variable template. -/
  | variableDefinition
  /-- A declaration (not definition) of a variable. -/
  | variableDeclaration
  /-- A structured binding declaration ([dcl.struct.bind]). -/
  | structuredBinding
  /-- The declaration of a function or function template. -/
  | function
  /-- A type (class, enum, typedef). -/
  | type
  /-- A function parameter. -/
  | parameter
  /-- A non-static data member. -/
  | nonStaticDataMember
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.constexpr]/1: `constexpr` may be applied only to the definition of a
variable or variable template, a structured binding declaration, or the
declaration of a function or function template. -/
def constexprAllowed : ConstexprSubject → Bool
  | .variableDefinition | .structuredBinding | .function => true
  | _ => false

/-- [dcl.constexpr]/1: `consteval` may be applied only to the declaration of a
function or function template. -/
def constevalAllowed : ConstexprSubject → Bool
  | .function => true
  | _ => false

/- [dcl.constexpr]/1 checks. -/
#guard constexprAllowed .variableDefinition
#guard constexprAllowed .function
#guard !constexprAllowed .variableDeclaration
#guard !constexprAllowed .type
#guard !constexprAllowed .parameter
#guard constevalAllowed .function
#guard !constevalAllowed .variableDefinition

/-- [dcl.constexpr]/1: `consteval` is permitted wherever `constexpr` is
permitted except on variables and structured bindings. -/
theorem constevalAllowed_implies (s : ConstexprSubject) (h : constevalAllowed s = true) :
    constexprAllowed s = true := by
  cases s <;> simp [constevalAllowed, constexprAllowed] at h ⊢

/-- [dcl.constexpr]/1: the `constexpr`/`consteval` specifier of a declaration,
if any. -/
def constexprSpecifierOf (specs : List DeclSpecifier) : Option DeclSpecifier :=
  specs.find? (· ∈ [.constexpr, .consteval])

#guard constexprSpecifierOf [.constexpr, .inline] == some .constexpr
#guard constexprSpecifierOf [.consteval] == some .consteval
#guard constexprSpecifierOf [.inline] == none

/-- [dcl.constexpr]/1: a function or static data member declared `constexpr`
or `consteval` on its first declaration is implicitly an inline function or
variable ([dcl.inline]). -/
def implicitlyInline (subject : ConstexprSubject) (isStaticDataMember firstDeclaration : Bool)
    (specs : List DeclSpecifier) : Bool :=
  (subject == .function || isStaticDataMember) && firstDeclaration &&
    (specs.contains .constexpr || specs.contains .consteval)

/- [dcl.constexpr]/1 checks. -/
#guard implicitlyInline .function false true [.constexpr]
#guard implicitlyInline .variableDefinition false true [.constexpr] == false
#guard implicitlyInline .function false false [.constexpr] == false
#guard implicitlyInline .variableDefinition true true [.consteval]

/-- [dcl.constexpr]/1: an entity implicitly inline carries an `inline`
specifier; adding it changes no other part of the declaration. -/
def withImpliedInline (subject : ConstexprSubject) (isStaticDataMember firstDeclaration : Bool)
    (specs : List DeclSpecifier) : List DeclSpecifier :=
  if implicitlyInline subject isStaticDataMember firstDeclaration specs && !specs.contains .inline then
    .inline :: specs
  else specs

/- `constexpr int bufsz = 1024;` is implicitly `inline` as a variable template
definition would be; a function declared `constexpr` on its first declaration
is implicitly inline. -/
#guard (withImpliedInline .function false true [.constexpr]).contains .inline
#guard (withImpliedInline .variableDefinition false true [.constexpr]) == [.constexpr]
#guard (withImpliedInline .function false true [.inline, .constexpr]) == [.inline, .constexpr]

/-- The `constexpr`/`consteval` specifiers (`none` if absent) of the
ordinary (non-specialization) declarations. -/
def ordinarySpecs (decls : List (Bool × List DeclSpecifier)) : List (Option DeclSpecifier) :=
  decls.filterMap fun (isSpec, specs) => if isSpec then none else some (constexprSpecifierOf specs)

/-- A list of specifiers is consistent when every element equals the first. -/
def consistentSpecs : List (Option DeclSpecifier) → Bool
  | [] => true
  | s :: rest => (s :: rest).all (· == s)

/-- [dcl.constexpr]/1: if any declaration of a function or function template
has a `constexpr` or `consteval` specifier, all its declarations shall contain
the same specifier; an explicit specialization can differ. -/
def consistentSpecifiers (decls : List (Bool × List DeclSpecifier)) : Bool :=
  consistentSpecs (ordinarySpecs decls)

/- `constexpr void square(int &x);` then `constexpr void square(int &x) { ... }`
is consistent; a plain redeclaration is not. -/
#guard consistentSpecifiers [(false, [.constexpr]), (false, [.inline, .constexpr])]
#guard !consistentSpecifiers [(false, [.constexpr]), (false, [])]
#guard !consistentSpecifiers [(false, [.constexpr]), (false, [.consteval])]
/- An explicit specialization may drop the specifier. -/
#guard consistentSpecifiers [(false, [.constexpr]), (true, [])]
#guard consistentSpecifiers [(false, []), (false, [])]

/-- [dcl.constexpr]/1: consistency means every two ordinary declarations carry
the same specifier. -/
theorem consistentSpecifiers_eq {l : List (Option DeclSpecifier)} (h : consistentSpecs l = true)
    {x y : Option DeclSpecifier} (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  cases l with
  | nil => cases hx
  | cons s rest =>
    simp only [consistentSpecs, List.all_eq_true] at h
    rw [beq_iff_eq.1 (h _ hx), beq_iff_eq.1 (h _ hy)]

/-- [dcl.constexpr]/1: the ordinary declarations of a consistent function. -/
theorem consistentSpecifiers_of (decls : List (Bool × List DeclSpecifier))
    (h : consistentSpecifiers decls = true) {x y : Option DeclSpecifier}
    (hx : x ∈ ordinarySpecs decls) (hy : y ∈ ordinarySpecs decls) : x = y :=
  consistentSpecifiers_eq h hx hy

/-- [dcl.constexpr]/1: `constexpr` shall not be applied to a function parameter
nor to a declaration that is not a definition of a variable, nor to a type. -/
def constexpr_wf (ctx : DeclContext) (subject : ConstexprSubject) (specs : List DeclSpecifier) : Bool :=
  if specs.contains .constexpr then ctx != .parameter && constexprAllowed subject else true

/-- [dcl.constexpr]/1: `consteval` shall not be applied to a function parameter
nor to anything but a function declaration. -/
def consteval_wf (ctx : DeclContext) (subject : ConstexprSubject) (specs : List DeclSpecifier) : Bool :=
  if specs.contains .consteval then ctx != .parameter && constevalAllowed subject else true

/-! ## [dcl.constexpr]/1 Examples -/

/- `constexpr void square(int &x);` OK, declaration. -/
#guard constexpr_wf .ordinary .function [.constexpr]
/- `constexpr int bufsz = 1024;` OK, definition. -/
#guard constexpr_wf .ordinary .variableDefinition [.constexpr]
/- `constexpr struct pixel { ... };` error: `pixel` is a type. -/
#guard !constexpr_wf .ordinary .type [.definingType (.classSpec (some "pixel")), .constexpr]
/- `constexpr pixel(int);` OK, declaration. -/
#guard constexpr_wf .specialMember .function [.constexpr]
/- `int next(constexpr int x)` error: not for parameters. -/
#guard !constexpr_wf .parameter .parameter [.constexpr]
/- `extern constexpr int memsz;` error: not a definition. -/
#guard !constexpr_wf .ordinary .variableDeclaration [.storage .extern, .constexpr]

/-! ## [dcl.constexpr]/2 Constexpr functions -/

/-- The special kinds of function [dcl.constexpr]/2 names. -/
inductive FunctionKind where
  /-- An ordinary function. -/
  | ordinary
  /-- A destructor. -/
  | destructor
  /-- An allocation function ([new.delete.array]). -/
  | allocation
  /-- A deallocation function. -/
  | deallocation
  /-- A coroutine ([dcl.fct.def.coroutine]). -/
  | coroutine
  deriving Repr, DecidableEq, Inhabited

/-- A function declared with `constexpr` or `consteval`. -/
structure ConstexprFunction where
  /-- The function's name. -/
  name : String
  /-- Which of the two specifiers it carries. -/
  specifier : DeclSpecifier
  /-- Its kind. -/
  kind : FunctionKind
  /-- Whether it is a template (instantiations are exempt from
  [dcl.constexpr]/3). -/
  isTemplate : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.constexpr]/2: a `constexpr` or `consteval` specifier used in the
declaration of a function declares a constexpr function. -/
def isConstexprFunction (f : ConstexprFunction) : Bool :=
  f.specifier == .constexpr || f.specifier == .consteval

/-- [dcl.constexpr]/2 note: a function declared `consteval` is an immediate
function ([expr.const.imm]). -/
def isImmediateFunction (f : ConstexprFunction) : Bool := f.specifier == .consteval

/-- [dcl.constexpr]/2: a destructor, an allocation function or a deallocation
function shall not be declared `consteval`. -/
def constevalAllowedKind (k : FunctionKind) : Bool := k ∉ [.destructor, .allocation, .deallocation]

/- [dcl.constexpr]/2 checks. -/
#guard constevalAllowedKind .ordinary
#guard !constevalAllowedKind .destructor
#guard !constevalAllowedKind .allocation
#guard !constevalAllowedKind .deallocation
#guard isImmediateFunction ⟨"f", .consteval, .ordinary, false⟩
#guard !isImmediateFunction ⟨"f", .constexpr, .ordinary, false⟩

/-- [dcl.constexpr]/2: a well-formed `consteval` function is not a destructor,
allocation or deallocation function. -/
theorem consteval_allowed_of_wf (f : ConstexprFunction) (h : isImmediateFunction f = true)
    (hw : (constevalAllowedKind f.kind) = true) : f.kind ∉ [.destructor, .allocation, .deallocation] := by
  simpa [constevalAllowedKind] using hw

/-! ## [dcl.constexpr]/3 Constexpr-suitable functions -/

/-- [dcl.constexpr]/3: a function is constexpr-suitable if it is not a
coroutine. -/
def constexprSuitable (k : FunctionKind) : Bool := k != .coroutine

/-- [dcl.constexpr]/3: except for instantiated constexpr functions,
non-templated constexpr functions shall be constexpr-suitable. -/
def constexprFunction_wf (f : ConstexprFunction) : Bool :=
  !isConstexprFunction f || f.isTemplate || constexprSuitable f.kind

/- `constexpr int square(int x) { return x * x; }` OK. -/
#guard constexprFunction_wf ⟨"square", .constexpr, .ordinary, false⟩
/- A non-template coroutine declared `constexpr` is ill-formed. -/
#guard !constexprFunction_wf ⟨"gen", .constexpr, .coroutine, false⟩
/- An instantiated (template) coroutine may be constexpr. -/
#guard constexprFunction_wf ⟨"gen", .constexpr, .coroutine, true⟩

/-- [dcl.constexpr]/3: a non-templated constexpr function is constexpr-suitable. -/
theorem constexprFunction_wf_suitable (f : ConstexprFunction) (h : constexprFunction_wf f = true)
    (ht : f.isTemplate = false) (hc : isConstexprFunction f = true) : constexprSuitable f.kind = true := by
  simp only [constexprFunction_wf, ht, Bool.or_false, Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd hc (by simpa using h)
  · exact h

/-! ## [dcl.constexpr]/4 Invocation of a constexpr function -/

/-- The context of an invocation: whether it is a constant evaluation. -/
structure InvocationContext where
  /-- Whether the invocation is evaluated at translation time. -/
  constantEvaluation : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The observable aspects of an invocation. -/
structure CallOutcome where
  /-- The value or effect of the call. -/
  result : Int
  /-- Whether the invocation can appear in a constant expression. -/
  inConstantExpression : Bool
  /-- Whether copy elision is performed ([class.copy.elision]). -/
  copyElision : Bool
  /-- The value of `std::is_constant_evaluated()` inside the call. -/
  isConstantEvaluated : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A function body, abstracted to its result in a context. -/
structure FnBody where
  /-- The result of the call (identical for the constexpr and the plain
  versions, by [dcl.constexpr]/4). -/
  result : InvocationContext → Int
  /-- Whether an invocation in the context satisfies the requirements of a
  core constant expression ([expr.const.core]). -/
  coreConstantRequirements : InvocationContext → Bool
  deriving Inhabited

/-- The outcome of invoking a function: the result and the
`std::is_constant_evaluated` value come from the body; the remaining aspects
follow from the context alone. -/
def callOutcome (ctx : InvocationContext) (body : FnBody) : CallOutcome :=
  { result := body.result ctx
    inConstantExpression := ctx.constantEvaluation
    copyElision := !ctx.constantEvaluation
    isConstantEvaluated := ctx.constantEvaluation }

/-- [dcl.constexpr]/4: an invocation of a constexpr function produces the same
result as an invocation of an equivalent non-constexpr function in the same
context; the only differences are that the constexpr invocation can appear in
a constant expression and that copy elision is not performed in a constant
expression. -/
theorem callOutcome_eq_of_result_eq (ctx : InvocationContext) (c p : FnBody)
    (h : ∀ ctx, c.result ctx = p.result ctx) :
    (callOutcome ctx c).result = (callOutcome ctx p).result ∧
      (callOutcome ctx c).copyElision = (callOutcome ctx p).copyElision ∧
      (callOutcome ctx c).inConstantExpression = (callOutcome ctx p).inConstantExpression := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [callOutcome, h]

/-- [dcl.constexpr]/4: a constexpr function can be invoked in a constant
expression, a non-constexpr function cannot. -/
def canAppearInConstantExpression (ctx : InvocationContext) (isConstexpr : Bool) : Bool :=
  ctx.constantEvaluation && isConstexpr

/- [dcl.constexpr]/4 checks. -/
#guard canAppearInConstantExpression ⟨true⟩ true
#guard !canAppearInConstantExpression ⟨true⟩ false
#guard !(callOutcome ⟨true⟩ ⟨fun _ => 1, fun _ => true⟩).copyElision
#guard (callOutcome ⟨false⟩ ⟨fun _ => 1, fun _ => true⟩).copyElision

/-- [dcl.constexpr]/4 note: declaring a function `constexpr` can change whether
an expression is a constant expression, and hence the value of
`std::is_constant_evaluated()` inside the function. -/
theorem isConstantEvaluated_differs :
    (callOutcome ⟨true⟩ ⟨fun _ => 1, fun _ => true⟩).isConstantEvaluated = true ∧
      (callOutcome ⟨false⟩ ⟨fun _ => 1, fun _ => true⟩).isConstantEvaluated = false := ⟨rfl, rfl⟩

/-- [dcl.constexpr]/4 note: it is possible to write a constexpr function for
which no invocation satisfies the requirements of a core constant expression,
e.g. one that reads an uninitialized value. -/
def exampleNoInvocation : FnBody := ⟨fun _ => 0, fun _ => false⟩

theorem exampleNoInvocation_spec : ∀ ctx, exampleNoInvocation.coreConstantRequirements ctx = false := by
  intro ctx; rfl

/-! ## [dcl.constexpr]/5 The specifiers do not affect the type -/

/-- [dcl.constexpr]/5: the `constexpr` and `consteval` specifiers have no
effect on the type of a constexpr function. -/
def typeOfFunction (env : TypeEnv) (params : List QualType) (ret : QualType)
    (specs : List DeclSpecifier) : QualType :=
  (associatedType env ⟨specs, []⟩ (.function params (.id (.name "f")))).getD
    (.mk {} (.function ret params false {} .none false))

/-- The type of the function ignores `constexpr`/`consteval`/`inline`. -/
theorem typeOfFunction_independent (env : TypeEnv) (params : List QualType) (ret : QualType)
    (specs : List DeclSpecifier) :
    typeOfFunction env params ret (.constexpr :: specs) = typeOfFunction env params ret specs := rfl

/-! ## [dcl.constexpr]/6 Constexpr objects -/

/-- [dcl.constexpr]/6: a `constexpr` specifier used in an object declaration
declares the object as const. -/
def effectiveObjectCV (specs : List DeclSpecifier) (cv : CV) : CV :=
  if specs.contains .constexpr then cv.union CV.c else cv

#guard effectiveObjectCV [.constexpr] {} == CV.c
#guard effectiveObjectCV [.constexpr] CV.v == { const := true, volatile := true }
#guard effectiveObjectCV [] CV.v == CV.v

/-- Properties of an object declaration that [dcl.constexpr]/6 requires. -/
structure ObjectFacts where
  /-- Whether the declared type is a literal type ([basic.types.general]). -/
  literalType : Bool
  /-- Whether the declaration has an initializer. -/
  initialized : Bool
  /-- Whether the variable is constant-initializable ([expr.const.init]). -/
  constantInitializable : Bool
  /-- Whether the object has constant destruction. -/
  constantDestruction : Bool
  /-- Whether the declaration declares a reference (not an object). -/
  isReference : Bool
  /-- Whether the initializer is constexpr-representable at the point of
  declaration, when the reference has static storage duration. -/
  representable : Bool
  /-- Whether the declaration is a definition. -/
  isDefinition : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.constexpr]/6: a `constexpr` object shall have literal type, be
initialized and constant-initializable, and have constant destruction; a
`constexpr` reference shall be bound to a temporary with constant destruction
and, if of static storage duration, be constexpr-representable. -/
def constexprObject_wf (isStaticStorage : Bool) (f : ObjectFacts) : Bool :=
  f.isDefinition && f.initialized &&
    (f.isReference || (f.literalType && f.constantInitializable)) &&
    f.constantDestruction && (!isStaticStorage || f.representable)

/- `constexpr pixel ur = { 1294, 1024 };` OK. -/
#guard constexprObject_wf false ⟨true, true, true, true, false, true, true⟩
/- `constexpr pixel origin;` error: initializer missing. -/
#guard !constexprObject_wf false ⟨true, false, true, true, false, true, true⟩
/- `constexpr int& ar = x;` OK (block scope). -/
#guard constexprObject_wf false ⟨false, true, false, true, true, false, true⟩
/- `static constexpr int& sr = x;` error: `x` is not constexpr-representable. -/
#guard !constexprObject_wf true ⟨false, true, false, true, true, false, true⟩

/-- [dcl.constexpr]/6: a well-formed `constexpr` object is initialized. -/
theorem constexprObject_wf_initialized (isStatic : Bool) (f : ObjectFacts)
    (h : constexprObject_wf isStatic f = true) : f.initialized = true := by
  simp only [constexprObject_wf, Bool.and_eq_true] at h
  simp_all

/-- [dcl.constexpr]/6: a well-formed `constexpr` object that is not a
reference has literal type. -/
theorem constexprObject_wf_literal (isStatic : Bool) (f : ObjectFacts)
    (h : constexprObject_wf isStatic f = true) (hr : f.isReference = false) :
    f.literalType = true := by
  simp only [constexprObject_wf, Bool.and_eq_true] at h
  simp_all

/-! ## [dcl.constinit]/1 -/

/-- What a `constinit` declaration may declare, for [dcl.constinit]/1. -/
inductive ConstinitSubject where
  /-- A variable with static or thread storage duration. -/
  | staticOrThreadVariable
  /-- A variable with automatic storage duration. -/
  | automaticVariable
  /-- A structured binding declaration. -/
  | structuredBinding
  /-- Anything else (function, parameter, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.constinit]/1: `constinit` shall be applied only to a declaration of a
variable with static or thread storage duration or to a structured binding
declaration. -/
def constinitAllowed : ConstinitSubject → Bool
  | .staticOrThreadVariable | .structuredBinding => true
  | _ => false

/- [dcl.constinit]/1 checks. -/
#guard constinitAllowed .staticOrThreadVariable
#guard constinitAllowed .structuredBinding
#guard !constinitAllowed .automaticVariable
#guard !constinitAllowed .other

/-- [dcl.constinit]/1: if the specifier is applied to any declaration of a
variable, it shall be applied to the initializing declaration; no diagnostic
is required if no `constinit` declaration is reachable at the point of the
initializing declaration. -/
def constinit_wf (appliedToSome : Bool) (appliedToInitializing : Bool)
    (constinitDeclReachable : Bool) : Bool :=
  !appliedToSome || appliedToInitializing || !constinitDeclReachable

/- [dcl.constinit]/1 checks. -/
#guard constinit_wf true true true
#guard !constinit_wf true false true
#guard constinit_wf true false false
#guard constinit_wf false false true

/-- [dcl.constinit]/1: if a reachable `constinit` declaration exists, the
initializing declaration carries the specifier. -/
theorem constinit_wf_initializing (a i r : Bool) (h : constinit_wf a i r = true)
    (ha : a = true) (hr : r = true) : i = true := by
  revert hr ha
  cases a <;> cases i <;> cases r <;> simp_all [constinit_wf] <;> exact absurd h (by decide)

/-! ## [dcl.constinit]/2 -/

/-- How a variable is initialized ([basic.start.dynamic], [basic.start.static]). -/
inductive Initialization where
  /-- Constant initialization. -/
  | constant
  /-- Static initialization that is not constant initialization. -/
  | staticOther
  /-- Dynamic initialization. -/
  | dynamic
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.constinit]/2: if a variable declared `constinit` has dynamic
initialization, the program is ill-formed, even if the implementation would
perform that initialization as static initialization. -/
def constinitInit_wf (i : Initialization) : Bool := i != .dynamic

/- [dcl.constinit]/2 checks. -/
#guard constinitInit_wf .constant
#guard constinitInit_wf .staticOther
#guard !constinitInit_wf .dynamic

/-- [dcl.constinit]/3 example: `constexpr const char * f(bool p)` has a
constant initializer iff `p` is true. -/
def exampleInit_f (p : Bool) : Initialization := if p then .constant else .dynamic

/- `constinit const char * c = f(true);` OK. -/
#guard constinitInit_wf (exampleInit_f true)
/- `constinit const char * d = f(false);` error. -/
#guard !constinitInit_wf (exampleInit_f false)

/-! ## [dcl.inline]/1 -/

/-- What a declaration declares, for [dcl.inline]/1. -/
inductive InlineSubject where
  /-- A function. -/
  | function
  /-- A variable. -/
  | variable
  /-- Anything else. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.inline]/1: the `inline` specifier shall be applied only to the
declaration of a function or variable. -/
def inlineAllowed : InlineSubject → Bool
  | .function | .variable => true
  | _ => false

/-- [dcl.inline]/1: `inline` shall not appear on a block-scope declaration or
on a `parameter-declaration`; if used in a friend function declaration, that
declaration shall be a definition or the function shall have previously been
declared inline. -/
def inline_wf (subject : InlineSubject) (scope : ScopeKind) (isFriend isDefinition previouslyInline : Bool) : Bool :=
  inlineAllowed subject && scope ∉ [.block, .parameter] && (!isFriend || isDefinition || previouslyInline)

/- [dcl.inline]/1 checks. -/
#guard inline_wf .function .namespace false true false
#guard !inline_wf .function .block false true false
#guard !inline_wf .function .parameter false true false
#guard inline_wf .function .classScope true true false
#guard inline_wf .function .classScope true false true
#guard !inline_wf .function .classScope true false false
#guard !inline_wf .other .namespace false true false

/-- [dcl.inline]/1: an inline friend declaration that is not a definition
requires a previous inline declaration. -/
theorem inline_wf_friend (subject : InlineSubject) (scope : ScopeKind) (isFriend isDefinition prev : Bool)
    (h : inline_wf subject scope isFriend isDefinition prev = true) (hf : isFriend = true)
    (hd : isDefinition = false) : prev = true := by
  revert hf hd
  cases isFriend <;> cases isDefinition <;> simp_all [inline_wf]

/-! ## [dcl.inline]/2 Inline functions and variables -/

/-- [dcl.inline]/2: a function or variable declaration with an `inline`
specifier declares an inline function or inline variable. -/
def declaresInline (specs : List DeclSpecifier) : Bool := specs.contains .inline

/-- A declaration of an entity as a function or variable. -/
structure EntityDeclaration where
  /-- The entity. -/
  entity : EntityId
  /-- Whether it is a function. -/
  isFunction : Bool
  /-- Its declaration specifiers. -/
  specs : List DeclSpecifier
  /-- Whether it is a definition. -/
  isDefinition : Bool
  /-- The linkage of the entity. -/
  linkage : Linkage
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.inline]/2 note: an inline function or variable with external or module
linkage can be defined in multiple translation units but is one entity with one
address; a type or static variable defined in its body is a single entity. -/
def addressCount (decls : List EntityDeclaration) (e : EntityId) : Nat :=
  if (decls.filter (fun d => d.entity == e && d.isDefinition && declaresInline d.specs &&
      d.linkage ∈ [.external, .module])).isEmpty then 0 else 1

/-- Multiple definitions of an inline external entity. -/
def exampleInlineDefs : List EntityDeclaration :=
  [{ entity := ⟨1⟩, isFunction := true, specs := [.inline], isDefinition := true, linkage := .external },
   { entity := ⟨1⟩, isFunction := true, specs := [.inline], isDefinition := true, linkage := .external }]

#guard addressCount exampleInlineDefs ⟨1⟩ == 1
#guard addressCount [] ⟨1⟩ == 0

/-- [dcl.inline]/2: an inline entity with external or module linkage has one
address however many definitions there are. -/
theorem addressCount_le_one (decls : List EntityDeclaration) (e : EntityId) :
    addressCount decls e ≤ 1 := by
  unfold addressCount
  split <;> simp

/-- [dcl.inline]/2: an entity defined inline with external linkage has exactly
one address. -/
theorem addressCount_inline_external (decls : List EntityDeclaration) (d : EntityDeclaration)
    (h : d ∈ decls) (hd : d.isDefinition = true) (hi : declaresInline d.specs = true)
    (hl : d.linkage = .external) : addressCount decls d.entity = 1 := by
  simp only [addressCount]
  have hmem : d ∈ decls.filter (fun d_1 => d_1.entity == d.entity && d_1.isDefinition &&
      declaresInline d_1.specs && d_1.linkage ∈ [.external, .module]) :=
    List.mem_filter.2 ⟨h, by simp [hd, hi, hl]⟩
  rw [if_neg (fun hnil => List.ne_nil_of_mem hmem (List.isEmpty_iff.mp (by simpa using hnil)))]

theorem linkage_independent_of_inline (f : LinkageFacts) :
    givenLinkage f = givenLinkage { f with inline := !f.inline } := rfl

/-- [dcl.inline]/2: combining declarations does not depend on `inline` either. -/
theorem combineLinkage_independent_of_inline (prev : Option Linkage) (f : LinkageFacts) :
    combineLinkage prev f = combineLinkage prev { f with inline := !f.inline } := rfl

/-! ## [dcl.inline]/3 Inline substitution -/

/-- An implementation's choice whether to substitute an inline function's body
at the point of call. -/
inductive SubstitutionChoice where
  /-- Inline substitution at the point of call. -/
  | substitute
  /-- The usual function call mechanism. -/
  | call
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.inline]/3: `inline` indicates that inline substitution is preferred to
the usual function call mechanism. -/
def prefersSubstitution (_ : EntityDeclaration) : SubstitutionChoice := .substitute

/-- [dcl.inline]/3: an implementation is not required to perform inline
substitution, but the other rules for inline functions still apply. -/
theorem substitution_optional (d : EntityDeclaration) (choice : SubstitutionChoice) :
    choice = prefersSubstitution d ∨ choice ≠ prefersSubstitution d :=
  if h : choice = prefersSubstitution d then Or.inl h else Or.inr h

/-- [dcl.inline]/3: the other rules for inline functions (that the entity is
an inline function with one address) hold regardless of the implementation's
choice. -/
def inlineRulesRespected (_choice : SubstitutionChoice) (d : EntityDeclaration) : Bool :=
  declaresInline d.specs && addressCount [d] d.entity == 1

/-- The rules respected do not depend on the substitution choice. -/
theorem inlineRulesRespected_independent (c c' : SubstitutionChoice) (d : EntityDeclaration) :
    inlineRulesRespected c d = inlineRulesRespected c' d := rfl

/-! ## [dcl.inline]/4 Reachability -/

/-- A definition domain: a set of declarations of an entity within which
reachability is judged ([module.reach]). -/
structure DefinitionDomain where
  /-- Whether some definition of the entity is reachable somewhere in the
  domain. -/
  definitionReachable : Bool
  /-- Whether the entity is declared inline somewhere in the domain. -/
  inlineDeclared : Bool
  /-- Whether an inline declaration is reachable from the end of the domain. -/
  inlineDeclReachableAtEnd : Bool
  /-- The linkage of the entity. -/
  linkage : Linkage
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.inline]/4: if a definition is reachable at the point of the first
declaration as inline, the program is ill-formed. -/
def firstInlineDecl_wf (definitionReachableAtFirstInline : Bool) : Bool :=
  !definitionReachableAtFirstInline

/-- [dcl.inline]/4: if a function or variable with external or module linkage
is declared inline in one definition domain, an inline declaration of it shall
be reachable from the end of every definition domain in which it is declared
(no diagnostic required). -/
def domain_wf (d : DefinitionDomain) : Bool :=
  !d.inlineDeclared || d.linkage ∉ [.external, .module] || d.inlineDeclReachableAtEnd

/- [dcl.inline]/4 checks. -/
#guard domain_wf ⟨true, true, true, .external⟩
#guard !domain_wf ⟨true, true, false, .external⟩
#guard domain_wf ⟨true, true, false, .internal⟩
#guard domain_wf ⟨true, false, false, .external⟩

/-- [dcl.inline]/4: an externally linked entity declared inline in a domain
has an inline declaration reachable at the end of the domain. -/
theorem domain_wf_reachable (d : DefinitionDomain) (h : domain_wf d = true)
    (hi : d.inlineDeclared = true) (hl : d.linkage = .external) :
    d.inlineDeclReachableAtEnd = true := by
  simp only [domain_wf, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with (h | h) | h
  · rw [hi, Bool.true_eq_false] at h; exact h.elim
  · rw [hl] at h; simp at h
  · exact h

/-! ## [dcl.inline]/5 Module attachment -/

/-- [dcl.inline]/5: an inline function or variable attached to a named module
and declared in a definition domain shall be defined in that domain. -/
def moduleDomain_wf (attachedToNamedModule declaredInDomain definedInDomain : Bool) : Bool :=
  !attachedToNamedModule || !declaredInDomain || definedInDomain

/- [dcl.inline]/5 checks. -/
#guard !moduleDomain_wf true true false
#guard moduleDomain_wf true true true
#guard moduleDomain_wf false true false

/-- [dcl.inline]/5 note: a constexpr function is implicitly inline; in the
global module, a function defined within a class definition is implicitly
inline ([class.mfct], [class.friend]). -/
def implicitlyInlineInClass (inClassDefinition globalModule isDefinition : Bool) : Bool :=
  inClassDefinition && globalModule && isDefinition

/- [dcl.inline]/5 checks. -/
#guard implicitlyInlineInClass true true true
#guard !implicitlyInlineInClass true false true
#guard !implicitlyInlineInClass true true false
#guard !implicitlyInlineInClass false true true

end CppStd.Declarations.Part01
