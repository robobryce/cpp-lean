import CppStd.Expressions.Part02.IdUnqual

/-!
# [expr.prim.id.unqual]/10 and the example of [expr.prim.id.unqual]/4

The type rule for unqualified-ids is a dispatch over paragraphs /4–/10; this
file names the cases, proves that the dispatch computes the type of the case
that applies, and states paragraph /10 ("in all other cases, the type of the
expression is the type of the entity") as a theorem about that dispatch.

It then transcribes the example of paragraph /4 (`float x, &r = x;` and the
four lambdas) as data: the entities of `f`, the lambdas with their captures,
the program points within them, and a function giving the type of `decltype(e)`
and `decltype((e))` at each point. Every type stated in the example's comments is
a named theorem.
-/

namespace CppStd.Expressions.Part02

/-! ## [expr.prim.id.unqual]/4–/10: the cases of the type rule -/

/-- The case of [expr.prim.id.unqual]/4–/10 that determines the type of an
unqualified-id. -/
inductive IdTypeCase where
  /-- /4: appears in a lambda-expression and the four conditions hold. -/
  | lambdaParameter
  /-- /5: names a coroutine parameter (the type of the copy is that of the parameter). -/
  | coroutineParameter
  /-- /6: names a result binding. -/
  | resultBinding
  /-- /7: names an entity declared outside a contract assertion, within its predicate. -/
  | contractPredicate
  /-- /9: names a template parameter object. -/
  | templateParameterObject
  /-- /8 and /10: in all other cases, the type of the entity. -/
  | entityType
  deriving Repr, DecidableEq, Inhabited

/-- The case that applies to an occurrence of an unqualified-id denoting `e` in
context `c`: the first case, in paragraph order, whose conditions hold. -/
def UnqualifiedIdContext.idTypeCase (c : UnqualifiedIdContext) (e : DenotedEntity) : IdTypeCase :=
  if c.lambda.applies then .lambdaParameter
  else if c.isCoroutineParameter then .coroutineParameter
  else match c.resultBindingReturn with
    | some _ => .resultBinding
    | none =>
      match e.contractType c.inContractPredicate c.declaredOutsideContract with
      | some _ => .contractPredicate
      | none => if c.isTemplateParameterObject then .templateParameterObject else .entityType

/-- The type of an unqualified-id is the type dictated by the case that
applies. -/
theorem unqualifiedIdType_case (c : UnqualifiedIdContext) (e : DenotedEntity) :
    unqualifiedIdType c e =
      (match c.idTypeCase e with
        | .lambdaParameter => lambdaParameterType c.lambda c.captureDesc
        | .coroutineParameter => e.declaredType
        | .resultBinding => resultBindingType c.resultBindingReturn.get!
        | .contractPredicate => (e.contractType c.inContractPredicate c.declaredOutsideContract).get!
        | .templateParameterObject => qualifyConst e.declaredType
        | .entityType => e.declaredType) := by
  simp only [unqualifiedIdType, UnqualifiedIdContext.idTypeCase]
  cases h1 : c.lambda.applies <;> cases h2 : c.isCoroutineParameter <;>
    cases h3 : c.resultBindingReturn <;>
    cases h4 : e.contractType c.inContractPredicate c.declaredOutsideContract <;>
    cases h5 : c.isTemplateParameterObject <;> simp [*]

/-- [expr.prim.id.unqual]/10: in all other cases — the occurrence is not subject
to the rule of /4, does not name a coroutine parameter, a result binding, an
entity declared outside a contract assertion whose predicate contains the
occurrence, or a template parameter object — the type of the expression is the
type of the entity. -/
theorem unqualifiedIdType_of_entity (c : UnqualifiedIdContext) (e : DenotedEntity)
    (hlam : ¬ c.lambda.applies) (hc : ¬ c.isCoroutineParameter) (hr : c.resultBindingReturn = none)
    (hct : e.contractType c.inContractPredicate c.declaredOutsideContract = none)
    (htp : ¬ c.isTemplateParameterObject) : unqualifiedIdType c e = e.declaredType := by
  simp [unqualifiedIdType, hlam, hc, hr, hct, htp]

/-- The "all other cases" case applies exactly under the conditions of
`unqualifiedIdType_of_entity`. -/
theorem idTypeCase_entityType_iff (c : UnqualifiedIdContext) (e : DenotedEntity) :
    c.idTypeCase e = .entityType ↔
      c.lambda.applies = false ∧ c.isCoroutineParameter = false ∧ c.resultBindingReturn = none ∧
        e.contractType c.inContractPredicate c.declaredOutsideContract = none ∧
        c.isTemplateParameterObject = false := by
  simp only [UnqualifiedIdContext.idTypeCase]
  cases h1 : c.lambda.applies <;> cases h2 : c.isCoroutineParameter <;>
    cases h3 : c.resultBindingReturn <;>
    cases h4 : e.contractType c.inContractPredicate c.declaredOutsideContract <;>
    cases h5 : c.isTemplateParameterObject <;> simp [*]

/-- The type is that of the entity only if the "all other cases" case applies,
or if the case that applies yields the entity's type anyway (e.g. a coroutine
parameter, whose copy has the parameter's type). -/
theorem unqualifiedIdType_eq_entityType_cases (c : UnqualifiedIdContext) (e : DenotedEntity)
    (h : unqualifiedIdType c e = e.declaredType) :
    c.idTypeCase e ∈ [.coroutineParameter, .entityType] ∨
      c.idTypeCase e = .lambdaParameter ∧ lambdaParameterType c.lambda c.captureDesc = e.declaredType ∨
      c.idTypeCase e = .resultBinding ∧ resultBindingType c.resultBindingReturn.get! = e.declaredType ∨
      c.idTypeCase e = .contractPredicate ∧
        (e.contractType c.inContractPredicate c.declaredOutsideContract).get! = e.declaredType ∨
      c.idTypeCase e = .templateParameterObject ∧ qualifyConst e.declaredType = e.declaredType := by
  rw [unqualifiedIdType_case] at h
  split at h <;> simp_all

/-! ## [expr.prim.id.unqual]/4 (example): the program `void f() { float x, &r = x; ... }` -/

/-- The entities named by id-expressions in the example: the local variable
`x` of type `float`, the local reference `r` to `x`, and the variable `x`
declared by the init-capture `x=1` ([expr.prim.lambda.capture]/9) of type `int`. -/
inductive ExampleEntity where
  /-- `float x` -/
  | x
  /-- `&r = x` -/
  | r
  /-- `[x=1]` -/
  | xInit
  deriving Repr, DecidableEq, Inhabited

/-- The declared type of each entity. -/
def ExampleEntity.declaredType : ExampleEntity → QualType
  | .x => floatT
  | .r => lrefTo floatT
  | .xInit => intT

/-- Each entity is a variable; none is a bit-field. -/
def ExampleEntity.entity (e : ExampleEntity) : DenotedEntity :=
  DenotedEntity.of .variable e.declaredType

/-- The description used for a copy capture of the entity ([expr.prim.lambda.capture]/10). -/
def ExampleEntity.captureDesc : ExampleEntity → CaptureEntityDesc
  | .x => .ofType floatT
  | .r => .referenceToObject floatT
  | .xInit => .ofType intT

/-- How a lambda-expression of the example captures. -/
inductive CaptureSpec where
  /-- `[=]`: captures `x` and `r` by copy. -/
  | byCopy
  /-- `[x=1]`: declares `x` by an init-capture. -/
  | initCapture
  /-- `[]`: captures nothing. -/
  | none
  deriving Repr, DecidableEq, Inhabited

/-- A lambda-expression of the example. -/
structure ExampleLambda where
  /-- The capture. -/
  capture : CaptureSpec
  /-- Whether the lambda is declared `mutable` (none in the example is). -/
  mutable : Bool
  deriving Repr, DecidableEq

/-- The entities captured (by copy or init-capture) by a lambda. -/
def ExampleLambda.captures (l : ExampleLambda) (e : ExampleEntity) : Bool :=
  match l.capture with
  | .byCopy => e == .x || e == .r
  | .initCapture => e == .xInit
  | .none => false

/-- Where the program point `P` of an occurrence lies within the innermost
enclosing lambda-expression. -/
inductive Position where
  /-- In the trailing return type, after the parameter-declaration-clause. -/
  | trailingReturnType
  /-- In the parameter-declaration-clause. -/
  | pdc
  /-- In the compound-statement. -/
  | body
  /-- In the parameter-declaration-clause of an inner lambda, within the
  compound-statement of an enclosing lambda. -/
  | innerLambdaPdc
  deriving Repr, DecidableEq, Inhabited

/-- Whether `P` is in the function parameter scope, but not the
parameter-declaration-clause, of the innermost enclosing lambda-expression
([basic.scope.param]: the function parameter scope extends to the end of the
function body). -/
def Position.inFunctionParameterScopeNotPdc : Position → Bool
  | .trailingReturnType | .body => true
  | .pdc | .innerLambdaPdc => false

/-- The facts of [expr.prim.id.unqual]/4 for an occurrence at position `p` in
the lambda-expression `l` naming a local entity that is captured by copy in
`l` or in an enclosing lambda: the entity is a local entity, naming it in the
compound-statement would refer to an entity captured by copy in some
intervening lambda-expression, and `P` is in the function parameter scope of
`l` but (possibly) in its parameter-declaration-clause. -/
def ExampleLambda.paramContext (l : ExampleLambda) (p : Position) : LambdaParamContext :=
  { appearsInLambda := true, entityIsLocalOrInitCapture := true, namesCopyCaptureInBody := true,
    inFunctionParameterScopeNotPDC := p.inFunctionParameterScopeNotPdc, EIsMutable := l.mutable }

/-- The rule of /4 applies at every position of `l` except its
parameter-declaration-clause. -/
theorem ExampleLambda.paramContext_applies (l : ExampleLambda) (p : Position) :
    (l.paramContext p).applies = p.inFunctionParameterScopeNotPdc := by
  simp [ExampleLambda.paramContext, LambdaParamContext.applies]

/-- A program point of the example. -/
structure Site where
  /-- The innermost enclosing lambda-expression. -/
  innermost : ExampleLambda
  /-- The position within it. -/
  position : Position
  /-- The lambda whose compound-statement encloses the point, when the
  innermost lambda is nested in another lambda. -/
  enclosing : Option ExampleLambda
  deriving Repr, DecidableEq

/-- A site in the lambda `l` itself, not nested in another lambda. -/
def Site.inLambda (l : ExampleLambda) (p : Position) : Site := ⟨l, p, none⟩

/-- A site in the parameter-declaration-clause of `inner`, nested in `outer`. -/
def Site.inNestedLambda (inner outer : ExampleLambda) : Site := ⟨inner, .innerLambdaPdc, some outer⟩

/-- The context of an occurrence of `e` at site `s`. -/
def Site.context (s : Site) (e : ExampleEntity) : UnqualifiedIdContext where
  lambda := s.innermost.paramContext s.position
  isCoroutineParameter := false
  resultBindingReturn := none
  inContractPredicate := false
  declaredOutsideContract := false
  isTemplateParameterObject := false
  captureDesc := e.captureDesc

/-- The non-static data member declared in the closure type of `l` for a copy
capture of `e` ([expr.prim.lambda.capture]/10). Within the compound-statement
of a nested lambda the name refers to this member through the closure object of
`l`, which is `const` unless `l` is `mutable`. -/
def closureMember (l : ExampleLambda) (e : ExampleEntity) : DenotedEntity :=
  ⟨.nonStaticDataMember, lambdaParameterType (l.paramContext .body) e.captureDesc, false⟩

/-- The entity an id-expression `e` denotes at site `s`: the original entity,
except in the parameter-declaration-clause of a nested lambda, where `e` is
odr-used and refers to the enclosing lambda's closure member. -/
def Site.denoted (s : Site) (e : ExampleEntity) : DenotedEntity :=
  match s.position with
  | .innerLambdaPdc => closureMember (s.enclosing.getD (ExampleLambda.mk .none false)) e
  | _ => e.entity

/-- The type of the expression `(e)` at site `s`; it is an lvalue. -/
def Site.exprType (s : Site) (e : ExampleEntity) : QualType :=
  unqualifiedIdType (s.context e) (s.denoted e)

/-- The type of a `decltype` applied to `e` at site `s`. `decltype(e)` is not an
odr-use, so `e` denotes the original entity and has its declared type
([expr.prim.lambda.capture]/11, [expr.call]/9); `decltype((e))` is the type of
the lvalue `(e)` at the site. -/
def Site.decltype (s : Site) (e : ExampleEntity) (parenthesized : Bool) : QualType :=
  if parenthesized then decltypeOf ⟨s.exprType e, .lvalue, false⟩ false
  else decltypeOf ⟨e.entity.declaredType, .lvalue, false⟩ true

/-- `decltype(e)` is the declared type of the entity, at every site. -/
theorem Site.decltype_unparenthesized (s : Site) (e : ExampleEntity) :
    s.decltype e false = e.declaredType := by
  simp [Site.decltype, decltypeOf, ExampleEntity.entity, DenotedEntity.of]

/-! ### The rule of /4 at the positions of the example -/

/-- In the function parameter scope but not the parameter-declaration-clause,
the rule of /4 applies: the type is that of the class-member-access-expression
naming the member declared for the capture. -/
theorem Site.exprType_inFunctionParameterScope (l : ExampleLambda) (p : Position)
    (hp : p.inFunctionParameterScopeNotPdc = true) (e : ExampleEntity) :
    (Site.inLambda l p).exprType e = lambdaParameterType (l.paramContext p) e.captureDesc := by
  simp [Site.exprType, Site.context, Site.inLambda, unqualifiedIdType, ExampleLambda.paramContext,
    LambdaParamContext.applies, hp]

/-- Note of [expr.prim.id.unqual]/4: if `E` is not declared `mutable`, the
type of such an identifier is the member's type, `const`-qualified. -/
theorem Site.exprType_inFunctionParameterScope_notMutable (l : ExampleLambda) (p : Position)
    (hp : p.inFunctionParameterScopeNotPdc = true) (hm : l.mutable = false) (e : ExampleEntity) :
    (Site.inLambda l p).exprType e = qualifyConst (copyCaptureMemberType e.captureDesc).get! := by
  rw [Site.exprType_inFunctionParameterScope l p hp e]
  simp [lambdaParameterType, ExampleLambda.paramContext, hm]

/-- If `E` is declared `mutable`, the type is the member's type. -/
theorem Site.exprType_inFunctionParameterScope_mutable (l : ExampleLambda) (p : Position)
    (hp : p.inFunctionParameterScopeNotPdc = true) (hm : l.mutable = true) (e : ExampleEntity) :
    (Site.inLambda l p).exprType e = (copyCaptureMemberType e.captureDesc).get! := by
  rw [Site.exprType_inFunctionParameterScope l p hp e]
  simp [lambdaParameterType, ExampleLambda.paramContext, hm]

/-- In the parameter-declaration-clause of a lambda the rule of /4 does not
apply, so `(e)` has the type of the original entity. -/
theorem Site.exprType_inPdc (l : ExampleLambda) (e : ExampleEntity) :
    (Site.inLambda l .pdc).exprType e = e.declaredType := by
  simp [Site.exprType, Site.context, Site.inLambda, Site.denoted, unqualifiedIdType,
    ExampleLambda.paramContext, Position.inFunctionParameterScopeNotPdc, LambdaParamContext.applies,
    DenotedEntity.contractType, contractPredicateType, ExampleEntity.entity, DenotedEntity.of]

/-- In the parameter-declaration-clause of a nested lambda `inner`, the rule of
/4 does not apply for `inner` (its parameter-declaration-clause); `e` is
odr-used and refers to the closure member of the enclosing lambda `outer`. -/
theorem Site.exprType_inInnerLambdaPdc (inner outer : ExampleLambda) (e : ExampleEntity) :
    (Site.inNestedLambda inner outer).exprType e = lambdaParameterType (outer.paramContext .body) e.captureDesc := by
  simp [Site.exprType, Site.denoted, Site.context, Site.inNestedLambda, unqualifiedIdType,
    ExampleLambda.paramContext, Position.inFunctionParameterScopeNotPdc, LambdaParamContext.applies,
    closureMember, DenotedEntity.contractType, contractPredicateType]

/-! ### The four lambdas of the example -/

/-- `[=]() -> decltype((x)) { ... }`: not `mutable`. -/
def lambda1 : ExampleLambda := ⟨.byCopy, false⟩

/-- `[=](decltype((x)) y) { ... }`: not `mutable`. -/
def lambda2 : ExampleLambda := ⟨.byCopy, false⟩

/-- `[=] { [](decltype((x)) y) {}; [x=1](decltype((x)) y) { ... }; }`: not `mutable`. -/
def lambda3Outer : ExampleLambda := ⟨.byCopy, false⟩

/-- `[](decltype((x)) y) {}`: nested in `lambda3Outer`, captures nothing. -/
def lambda3 : ExampleLambda := ⟨.none, false⟩

/-- `[x=1](decltype((x)) y) { ... }`: not `mutable`. -/
def lambda4 : ExampleLambda := ⟨.initCapture, false⟩

/-- The lambdas of the example capture as described. -/
theorem captures_of_example :
    lambda1.captures .x && lambda1.captures .r && lambda2.captures .x && lambda3Outer.captures .x &&
      lambda3.captures .x = false && lambda3.captures .r = false && lambda4.captures .xInit = true := by
  decide

/-- The trailing return type `decltype((x))` of `[=]() -> decltype((x)) {...}`:
the lambda returns `float const&` because this lambda is not `mutable` and
`x` is an lvalue. -/
theorem lambda1_returnType : (Site.inLambda lambda1 .trailingReturnType).decltype .x true =
    lrefTo (qualifyConst floatT) := by
  rw [Site.decltype, Site.exprType_inFunctionParameterScope_notMutable lambda1 _ rfl rfl _]
  simp [decltypeOf, ExampleEntity.captureDesc, copyCaptureMemberType]

/-- `decltype(x) y1;` — `y1` has type `float`. -/
theorem lambda1_y1 : (Site.inLambda lambda1 .body).decltype .x false = floatT :=
  Site.decltype_unparenthesized _ _

/-- `decltype((x)) y2 = y1;` — `y2` has type `float const&`. -/
theorem lambda1_y2 : (Site.inLambda lambda1 .body).decltype .x true = lrefTo (qualifyConst floatT) := by
  rw [Site.decltype, Site.exprType_inFunctionParameterScope_notMutable lambda1 _ rfl rfl _]
  simp [decltypeOf, ExampleEntity.captureDesc, copyCaptureMemberType]

/-- `decltype(r) r1 = y1;` — `r1` has type `float&`: `r` is not odr-used and
has its declared type `float&`. -/
theorem lambda1_r1 : (Site.inLambda lambda1 .body).decltype .r false = lrefTo floatT :=
  Site.decltype_unparenthesized _ _

/-- `decltype((r)) r2 = y2;` — `r2` has type `float const&`: `r` is a reference
captured by copy, whose member has type `float`. -/
theorem lambda1_r2 : (Site.inLambda lambda1 .body).decltype .r true = lrefTo (qualifyConst floatT) := by
  rw [Site.decltype, Site.exprType_inFunctionParameterScope_notMutable lambda1 _ rfl rfl _]
  simp [decltypeOf, ExampleEntity.captureDesc, copyCaptureMemberType]

/-- `return y2;` — the type of the returned expression is the lambda's return type. -/
theorem lambda1_returns_y2 :
    (Site.inLambda lambda1 .body).decltype .x true = (Site.inLambda lambda1 .trailingReturnType).decltype .x true := by
  rw [lambda1_y2, lambda1_returnType]

/-- `[=](decltype((x)) y) { ... }`: in the parameter-declaration-clause `(x)`
refers to the original `x`, so `y` has type `float&`. -/
theorem lambda2_y : (Site.inLambda lambda2 .pdc).decltype .x true = lrefTo floatT := by
  rw [Site.decltype, Site.exprType_inPdc]
  simp [decltypeOf, ExampleEntity.declaredType]

/-- `decltype((x)) z = x;` in the body of `[=](decltype((x)) y) { ... }`:
`z` has type `float const&`. -/
theorem lambda2_z : (Site.inLambda lambda2 .body).decltype .x true = lrefTo (qualifyConst floatT) := by
  rw [Site.decltype, Site.exprType_inFunctionParameterScope_notMutable lambda2 _ rfl rfl _]
  simp [decltypeOf, ExampleEntity.captureDesc, copyCaptureMemberType]

/-- `[](decltype((x)) y) {};` nested in `[=] { ... }`: the lambda takes a
parameter of type `float const&`, the type of the enclosing lambda's closure
member for its copy capture of `x`. -/
theorem lambda3_y : (Site.inNestedLambda lambda3 lambda3Outer).decltype .x true =
    lrefTo (qualifyConst floatT) := by
  rw [Site.decltype, Site.exprType_inInnerLambdaPdc]
  simp [decltypeOf, ExampleEntity.captureDesc, copyCaptureMemberType, lambdaParameterType,
    ExampleLambda.paramContext, lambda3Outer]

/-- `[x=1](decltype((x)) y) { ... }`: in the parameter-declaration-clause `x`
is the init-capture variable, so `y` has type `int&`. -/
theorem lambda4_y : (Site.inLambda lambda4 .pdc).decltype .xInit true = lrefTo intT := by
  rw [Site.decltype, Site.exprType_inPdc]
  simp [decltypeOf, ExampleEntity.declaredType]

/-- `decltype((x)) z = x;` in the body of `[x=1](decltype((x)) y) { ... }`:
`z` has type `int const&`. -/
theorem lambda4_z : (Site.inLambda lambda4 .body).decltype .xInit true = lrefTo (qualifyConst intT) := by
  rw [Site.decltype, Site.exprType_inFunctionParameterScope_notMutable lambda4 _ rfl rfl _]
  simp [decltypeOf, ExampleEntity.captureDesc, copyCaptureMemberType]

/-! ### Reference binding in the example ([dcl.init.ref]) -/

/-- [dcl.init.ref]: an lvalue reference to cv `T` binds to an lvalue of type
cv' `U` if `U` is the same type as `T` and cv' is no more cv-qualified than cv.
So `float const&` binds to a `float` lvalue, while `float&` does not bind to a
`float const` lvalue. -/
def BindsLref (ref : QualType) (lvalue : QualType) : Prop :=
  ∃ T, ref.ty = .reference .lvalue T ∧ lvalue.ty = T.ty ∧ lvalue.cv ≤ T.cv

/-- The type of the variable initialized is an lvalue of its declared type. -/
theorem BindsLref_refl (T : QualType) : BindsLref (lrefTo T) T :=
  ⟨T, rfl, rfl, CV.le_refl _⟩

/-- A `const T&` binds to a `T` lvalue. -/
theorem BindsLref_const_of_unqualified (T : QualType) (h : ∀ e b, T.ty ≠ .array e b) :
    BindsLref (lrefTo (qualifyConst T)) T := by
  refine ⟨qualifyConst T, rfl, ?_, ?_⟩
  · cases T with | mk cv t =>
      cases cv with | mk c v => cases c <;> cases v <;> cases t <;> first | rfl | (exact absurd rfl (h _ _))
  · cases T with | mk cv t =>
      cases cv with | mk c v => cases c <;> cases v <;>
        simp [qualifyConst, CV.c, QualType.addCV, CV.union, QualType.cv] <;> decide

/-- `y2 = y1`: `float const&` is initialized from the `float` lvalue `y1`. -/
theorem floatT_not_array (e : QualType) (b : Option Nat) : floatT.ty ≠ .array e b := by
  cases e
  exact fun h => CppType.noConfusion h

/-- `y2 = y1`: `float const&` is initialized from the `float` lvalue `y1`. -/
theorem lambda1_y2_init : BindsLref (lrefTo (qualifyConst floatT)) floatT :=
  BindsLref_const_of_unqualified _ floatT_not_array

/-- `r1 = y1`: `float&` is initialized from the `float` lvalue `y1`. -/
theorem lambda1_r1_init : BindsLref (lrefTo floatT) floatT := BindsLref_refl _

/-- `r2 = y2`: `float const&` is initialized from the `float const&` lvalue `y2`,
whose type is `float const`. -/
theorem lambda1_r2_init : BindsLref (lrefTo (qualifyConst floatT)) (qualifyConst floatT) :=
  BindsLref_refl _

/-- `z = x` in `[=](decltype((x)) y) { decltype((x)) z = x; }`: `float const&`
is initialized from the `float const` lvalue `x`. -/
theorem lambda2_z_init : BindsLref (lrefTo (qualifyConst floatT)) (qualifyConst floatT) :=
  BindsLref_refl _

/-- `z = x` in `[x=1](decltype((x)) y) { decltype((x)) z = x; }`: `int const&`
is initialized from the `int const` lvalue `x`. -/
theorem lambda4_z_init : BindsLref (lrefTo (qualifyConst intT)) (qualifyConst intT) :=
  BindsLref_refl _

/-! ### The declarations of the example as a table -/

/-- A declaration of the example: the variable, the site of its `decltype`, the
entity named, whether it is parenthesized, and the type stated in the example. -/
structure ExampleDecl where
  /-- The variable declared, or `<return type>` for the lambda's return type. -/
  name : String
  /-- The site of the `decltype`. -/
  site : Site
  /-- The entity named in the `decltype`. -/
  entity : ExampleEntity
  /-- Whether the `decltype` is parenthesized. -/
  parenthesized : Bool
  /-- The type stated in the example. -/
  statedType : QualType

/-- Every declaration of the example, in lexical order. -/
def exampleDeclarations : List ExampleDecl :=
  [⟨"<return type>", Site.inLambda lambda1 .trailingReturnType, .x, true, lrefTo (qualifyConst floatT)⟩,
   ⟨"y1", Site.inLambda lambda1 .body, .x, false, floatT⟩,
   ⟨"y2", Site.inLambda lambda1 .body, .x, true, lrefTo (qualifyConst floatT)⟩,
   ⟨"r1", Site.inLambda lambda1 .body, .r, false, lrefTo floatT⟩,
   ⟨"r2", Site.inLambda lambda1 .body, .r, true, lrefTo (qualifyConst floatT)⟩,
   ⟨"y", Site.inLambda lambda2 .pdc, .x, true, lrefTo floatT⟩,
   ⟨"z", Site.inLambda lambda2 .body, .x, true, lrefTo (qualifyConst floatT)⟩,
   ⟨"y", Site.inNestedLambda lambda3 lambda3Outer, .x, true, lrefTo (qualifyConst floatT)⟩,
   ⟨"y", Site.inLambda lambda4 .pdc, .xInit, true, lrefTo intT⟩,
   ⟨"z", Site.inLambda lambda4 .body, .xInit, true, lrefTo (qualifyConst intT)⟩]

/-- Every type stated in the example is the type computed by the model. -/
theorem exampleDeclarations_correct : ∀ d ∈ exampleDeclarations,
    d.site.decltype d.entity d.parenthesized = d.statedType := by
  intro d hd
  simp only [exampleDeclarations, List.mem_cons, List.not_mem_nil] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  all_goals first
    | exact False.elim h
          | exact lambda1_returnType
          | exact lambda1_y1
          | exact lambda1_y2
          | exact lambda1_r1
          | exact lambda1_r2
          | exact lambda2_y
          | exact lambda2_z
          | exact lambda3_y
          | exact lambda4_y
          | exact lambda4_z

/-- The example declares ten entities whose types are those of the table. -/
theorem exampleDeclarations_length : exampleDeclarations.length = 10 := by decide

end CppStd.Expressions.Part02
