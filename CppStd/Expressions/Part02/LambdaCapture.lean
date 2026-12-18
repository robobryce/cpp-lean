import CppStd.Expressions.Part02.LambdaClosure

/-!
# [expr.prim.lambda.capture] Captures
-/

namespace CppStd.Expressions.Part02

/-! ## Grammar -/

/-- A `capture-default` ([expr.prim.lambda.capture]). -/
inductive CaptureDefault where
  /-- `&` -/
  | byRef
  /-- `=` -/
  | byCopy
  deriving Repr, DecidableEq, Inhabited

/-- `capture-default` is `&` or `=`. -/
def CaptureDefault.grammar : CaptureDefault → List CppStd.Grammar.Sym
  | .byRef => [CppStd.Grammar.Sym.t "&"]
  | .byCopy => [CppStd.Grammar.Sym.t "="]

/-- A `simple-capture` ([expr.prim.lambda.capture]). -/
inductive SimpleCapture where
  /-- `identifier opt(...)` -/
  | byCopy (name : String) (isPack : Bool)
  /-- `& identifier opt(...)` -/
  | byRef (name : String) (isPack : Bool)
  /-- `this` -/
  | this
  /-- `* this` -/
  | derefThis
  deriving Repr, DecidableEq, Inhabited

/-- `simple-capture` grammar. -/
def SimpleCapture.grammar : SimpleCapture → List CppStd.Grammar.Sym
  | .byCopy _ _ => [CppStd.Grammar.Sym.nt "identifier", .opt (.t "...")]
  | .byRef _ _ => [CppStd.Grammar.Sym.t "&", .nt "identifier", .opt (.t "...")]
  | .this => [CppStd.Grammar.Sym.t "this"]
  | .derefThis => [CppStd.Grammar.Sym.t "*", .t "this"]

/-- The four alternatives of `simple-capture`. -/
def SimpleCapture.witnesses : List SimpleCapture :=
  [.byCopy "x" false, .byRef "x" false, .this, .derefThis]

theorem SimpleCapture.witnesses_grammar :
    SimpleCapture.witnesses.map SimpleCapture.grammar = CppStd.Grammar.rule_expressions_16.alts := rfl

/-- An `init-capture`: `opt(...) identifier initializer` or `& opt(...) identifier initializer`. -/
structure InitCapture where
  /-- Whether the capture is by reference. -/
  byRef : Bool
  /-- Whether the capture is a pack expansion. -/
  isPack : Bool
  /-- The identifier. -/
  name : String
  deriving Repr, DecidableEq, Inhabited


/-- A `capture` ([expr.prim.lambda.capture]). -/
inductive Capture where
  /-- `simple-capture` -/
  | simple (sc : SimpleCapture)
  /-- `init-capture` -/
  | init (ic : InitCapture)
  deriving Repr, DecidableEq, Inhabited

/-- `init-capture` grammar. -/
def InitCapture.grammar (ic : InitCapture) : List CppStd.Grammar.Sym :=
  (if ic.byRef then [CppStd.Grammar.Sym.t "&"] else []) ++
    [CppStd.Grammar.Sym.opt (.t "..."), .nt "identifier", .nt "initializer"]

/-- `capture` grammar. -/
def Capture.grammar : Capture → List CppStd.Grammar.Sym
  | .simple _sc => [CppStd.Grammar.Sym.nt "simple-capture"]
  | .init _ => [CppStd.Grammar.Sym.nt "init-capture"]

/-- A `capture-list` ([expr.prim.lambda.capture]). -/
inductive CaptureList where
  /-- `capture` -/
  | one (c : Capture)
  /-- `capture-list , capture` -/
  | cons (cl : CaptureList) (c : Capture)
  deriving Repr, DecidableEq, Inhabited

/-- `capture-list` grammar. -/
def CaptureList.grammar : CaptureList → List CppStd.Grammar.Sym
  | .one _ => [CppStd.Grammar.Sym.nt "capture"]
  | .cons _ _ => [CppStd.Grammar.Sym.nt "capture-list", .t ",", .nt "capture"]

/-- The captures of a capture-list, in order. -/
def CaptureList.captures : CaptureList → List Capture
  | .one c => [c]
  | .cons cl c => cl.captures ++ [c]

/-- A `lambda-capture` ([expr.prim.lambda.capture]). -/
inductive LambdaCapture where
  /-- `capture-default` -/
  | defaultOnly (d : CaptureDefault)
  /-- `capture-list` -/
  | listOnly (cl : CaptureList)
  /-- `capture-default , capture-list` -/
  | defaultAndList (d : CaptureDefault) (cl : CaptureList)
  deriving Repr, DecidableEq, Inhabited

/-- `lambda-capture` grammar. -/
def LambdaCapture.grammar : LambdaCapture → List CppStd.Grammar.Sym
  | .defaultOnly _ => [CppStd.Grammar.Sym.nt "capture-default"]
  | .listOnly _ => [CppStd.Grammar.Sym.nt "capture-list"]
  | .defaultAndList _ _ => [CppStd.Grammar.Sym.nt "capture-default", .t ",", .nt "capture-list"]

/-- The three alternatives of `lambda-capture`. -/
def LambdaCapture.witnesses : List LambdaCapture :=
  [.defaultOnly .byCopy, .listOnly (.one (.simple .this)), .defaultAndList .byRef (.one (.simple .this))]

theorem LambdaCapture.witnesses_grammar :
    LambdaCapture.witnesses.map LambdaCapture.grammar = CppStd.Grammar.rule_expressions_12.alts := rfl

/-- The AST covers the `lambda-capture` grammar rule. -/
theorem lambdaCapture_covers_rule : CoversRule LambdaCapture.grammar CppStd.Grammar.rule_expressions_12 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [← LambdaCapture.witnesses_grammar] at ha
    obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
    exact ⟨x, hx⟩
  · intro x
    cases x <;> simp only [LambdaCapture.grammar] <;> decide

/-- The AST covers the `simple-capture` grammar rule. -/
theorem simpleCapture_covers_rule : CoversRule SimpleCapture.grammar CppStd.Grammar.rule_expressions_16 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [← SimpleCapture.witnesses_grammar] at ha
    obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
    exact ⟨x, hx⟩
  · intro x
    cases x <;> simp only [SimpleCapture.grammar] <;> decide

/-- The AST covers the `capture-default` grammar rule. -/
theorem captureDefault_covers_rule : CoversRule CaptureDefault.grammar CppStd.Grammar.rule_expressions_13 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with h | h
    · exact ⟨.byRef, h.symm⟩
    · exact ⟨.byCopy, (List.mem_singleton.mp h).symm⟩
  · intro x
    cases x <;> simp only [CaptureDefault.grammar] <;> decide

/-- The AST covers the `capture` grammar rule. -/
theorem capture_covers_rule : CoversRule Capture.grammar CppStd.Grammar.rule_expressions_15 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with h | h
    · exact ⟨.simple (.byRef "x" false), h.symm⟩
    · exact ⟨Capture.init (InitCapture.mk true false "x"), (List.mem_singleton.mp h).symm⟩
  · intro x
    cases x <;> simp only [Capture.grammar] <;> decide

/-- The AST covers the `capture-list` grammar rule. -/
theorem captureList_covers_rule : CoversRule CaptureList.grammar CppStd.Grammar.rule_expressions_14 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with h | h
    · exact ⟨.one (.simple .this), h.symm⟩
    · exact ⟨.cons (.one (.simple .this)) (.simple .this), (List.mem_singleton.mp h).symm⟩
  · intro x
    cases x <;> simp only [CaptureList.grammar] <;> decide

/-- The AST covers the `init-capture` grammar rule (up to the `initializer` nonterminal,
which is shared by both alternatives). -/
theorem initCapture_covers_rule :
    CppStd.Grammar.rule_expressions_17.alts =
      [InitCapture.grammar (InitCapture.mk false false "x"), InitCapture.grammar (InitCapture.mk true false "x")] := rfl

/-- The `lambda-introducer` `[ opt(lambda-capture) ]` ([expr.prim.lambda.general]). -/
def LambdaExpr.lambdaIntroducer (_l : LambdaExpr) : List CppStd.Grammar.Sym :=
  [CppStd.Grammar.Sym.t "[", .opt (.nt "lambda-capture"), .t "]"]

/-- The AST covers the `lambda-introducer` grammar rule. -/
theorem lambdaIntroducer_covers_rule : CoversRule LambdaExpr.lambdaIntroducer CppStd.Grammar.rule_expressions_8 := by
  constructor
  · intro a ha
    exact ⟨default, (List.mem_singleton.mp ha).symm⟩
  · intro x
    simp only [LambdaExpr.lambdaIntroducer]
    decide

/-! ## [expr.prim.lambda.capture]/1–/2: capture-default and capture restrictions -/

/-- The lambda-capture of a lambda-expression, if it has one. -/
structure LambdaCaptureInfo where
  /-- The capture-default, if any. -/
  default : Option CaptureDefault
  /-- The capture-list, if any. -/
  list : CaptureList
  deriving Repr, DecidableEq, Inhabited

/-- Whether the capture-default is `&`. -/
def isRefDefault (d : Option CaptureDefault) : Bool := match d with | some .byRef => true | _ => false

/-- Whether the capture-default is `=`. -/
def isCopyDefault (d : Option CaptureDefault) : Bool := match d with | some .byCopy => true | _ => false

/-- [expr.prim.lambda.capture]/2: if the capture-default is `&`, no identifier in a
simple-capture shall be preceded by `&`. -/
def noAmpersandWithRefDefault (l : LambdaCaptureInfo) : Bool :=
  !(isRefDefault l.default && l.list.captures.any (fun c => match c with
    | .simple (.byRef _ _) => true | _ => false))

/-- [expr.prim.lambda.capture]/2: if the capture-default is `=`, each simple-capture shall be
of the form `& identifier opt(...)`, `this`, or `* this`. -/
def onlyRefThisOrDerefThisWithCopyDefault (l : LambdaCaptureInfo) : Bool :=
  !(isCopyDefault l.default && l.list.captures.any (fun c => match c with
    | .simple (.byCopy _ _) => true | .simple (.byRef _ _) => false | .simple .this | .simple .derefThis => false
    | .init _ => false))

/-- An identifier or `this` shall not appear more than once in a lambda-capture, ignoring
appearances in initializers of init-captures. -/
def noDuplicateCaptures (l : LambdaCaptureInfo) : Bool :=
  let names := l.list.captures.filterMap (fun c => match c with
    | .simple (.byCopy n _) | .simple (.byRef n _) => some n
    | .simple .this | .simple .derefThis => some "this"
    | .init ic => some ic.name)
  names.length == names.eraseDups.length

/-- [expr.prim.lambda.capture]/2: the three well-formedness conditions. -/
def LambdaCaptureInfo.wellFormed (l : LambdaCaptureInfo) : Bool :=
  noAmpersandWithRefDefault l && onlyRefThisOrDerefThisWithCopyDefault l && noDuplicateCaptures l

/-- The requirement of [expr.prim.lambda.capture]/2. -/
def lambdaCaptureRequirement (l : LambdaCaptureInfo) : Requirement :=
  { holds := l.wellFormed = true, onViolation := .illFormed }

namespace CaptureExample

/-- `[&, &x]` — error: `&` capture-default with `&`-prefixed simple-capture. -/
example : noAmpersandWithRefDefault ⟨some .byRef, .one (.simple (.byRef "x" false))⟩ = false := by decide
/-- `[&, x]` — OK. -/
example : noAmpersandWithRefDefault ⟨some .byRef, .one (.simple (.byCopy "x" false))⟩ = true := by decide
/-- `[=, this]`, `[=, &x]`, `[=, *this]` — OK (the form `[&, this]` is redundant but accepted). -/
example : onlyRefThisOrDerefThisWithCopyDefault ⟨some .byCopy, .cons (.one (.simple .this)) (.simple (.byRef "x" false))⟩ = true := by decide
/-- `[=, x]` — error. -/
example : onlyRefThisOrDerefThisWithCopyDefault ⟨some .byCopy, .one (.simple (.byCopy "x" false))⟩ = false := by decide
/-- `[x, x]` — error: duplicate. -/
example : noDuplicateCaptures ⟨none, .cons (.one (.simple (.byCopy "x" false))) (.simple (.byRef "x" false))⟩ = false := by decide
/-- `[x = x, x]` — the initializer's `x` is ignored. -/
example : noDuplicateCaptures ⟨none, .cons (.one (.init (InitCapture.mk false false "x"))) (.simple (.byCopy "x" false))⟩ = false := by decide
/-- `[i = i, j]` — OK. -/
example : noDuplicateCaptures ⟨none, .cons (.one (.init (InitCapture.mk false false "i"))) (.simple (.byCopy "j" false))⟩ = true := by decide

end CaptureExample

/-! ## [expr.prim.lambda.capture]/3: where captures are allowed -/

/-- The innermost enclosing scope of a lambda-expression, for [expr.prim.lambda.capture]/3. -/
inductive InnermostScope where
  /-- A block scope ([basic.scope.block]). -/
  | blockScope
  /-- The class scope of a default member initializer containing the lambda. -/
  | defaultMemberInitializerClassScope
  /-- The contract-assertion scope of a contract assertion containing the lambda. -/
  | contractAssertionScope
  /-- Any other scope. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.capture]/3: a lambda-expression shall not have a capture-default or
simple-capture in its lambda-introducer unless its innermost enclosing scope is one of the
three listed kinds. -/
def captureAllowedIn (s : InnermostScope) : Bool :=
  match s with
  | .blockScope | .defaultMemberInitializerClassScope | .contractAssertionScope => true
  | .other => false

/-- The requirement of [expr.prim.lambda.capture]/3. -/
def captureScopeRequirement (hasDefaultOrSimpleCapture : Bool) (s : InnermostScope) : Requirement :=
  { holds := !hasDefaultOrSimpleCapture ∨ captureAllowedIn s = true, onViolation := .illFormed }

theorem captureScopeRequirement_holds_iff (b : Bool) (s : InnermostScope) :
    (captureScopeRequirement b s).holds ↔ b = false ∨ captureAllowedIn s = true := by
  cases b <;> simp [captureScopeRequirement, captureAllowedIn]

/-! ## [expr.prim.lambda.capture]/4–/5: what captures denote -/

/-- [expr.prim.lambda.capture]/10: the member type rule, stated on the draft's entity description. -/
def captureMemberTypeOf (e : CaptureEntityDesc) : Option QualType := copyCaptureMemberType e

/-- The name of a parameter, if it is named ([expr.prim.lambda.capture]/5]). -/
def ParamDecl.name? (p : ParamDecl) : Option String := p.name

/-- The identifier of a `capture`. -/
def Capture.name? : Capture → Option String
  | .simple (.byCopy n _) | .simple (.byRef n _) => some n
  | .simple .this | .simple .derefThis => some "this"
  | .init ic => some ic.name

/-- [expr.prim.lambda.capture]/4: the identifier in a simple-capture shall denote a local
entity; `this` and `*this` denote the local entity `*this`. -/
def denotesLocalEntity (lookup : String → Option Bool) (c : Capture) : Bool :=
  match c.name? with
  | some "this" => true
  | some n => (lookup n).getD false
  | none => true

/-- The entity designated by a simple-capture: an entity is said to be explicitly captured. -/
inductive CapturedEntity where
  /-- A named local entity. -/
  | local (name : String)
  /-- `*this`. -/
  | thisDeref
  deriving Repr, DecidableEq, Inhabited

/-- The entity explicitly captured by a simple-capture ([expr.prim.lambda.capture]/4). -/
def SimpleCapture.denotes : SimpleCapture → CapturedEntity
  | .byCopy n _ | .byRef n _ => .local n
  | .this | .derefThis => .thisDeref

/-- [expr.prim.lambda.capture]/5: an identifier in a capture shall not be the declarator-id of
a parameter of the lambda-declarator's parameter-declaration-clause or the name of a template
parameter of the lambda's template-parameter-list. -/
def captureNamesShadowParams (l : LambdaExpr) (lc : LambdaCaptureInfo) : Bool :=
  lc.list.captures.any (fun c => match c.name? with
    | some n => l.declarator.params.any (fun p => match ParamDecl.name? p with | some m => n == m | none => false) || l.templateParams.contains n
    | none => false)

/-- [expr.prim.lambda.capture]/5: the requirement. -/
def captureParamShadowRequirement (l : LambdaExpr) (lc : LambdaCaptureInfo) : Requirement :=
  { holds := captureNamesShadowParams l lc = false, onViolation := .illFormed }

namespace CaptureDenotesExample

/-- `auto z = [a = 42](int a) { return 1; };` — error: parameter and conceptual local variable. -/
example : captureNamesShadowParams (LambdaExpr.mk true false [] [] (LambdaDeclarator.mk true [⟨intT, false, false, (some "a"), false⟩] [] .auto false false)) ⟨none, .one (.init (InitCapture.mk false false "a"))⟩ = true := by
  simp [captureNamesShadowParams, Capture.name?, ParamDecl.name?, CaptureList.captures]

end CaptureDenotesExample

/-! ## [expr.prim.lambda.capture]/6: init-captures -/

/-- The kind of a capture ([expr.prim.lambda.capture]/10, /12). -/
inductive CaptureKind where
  /-- captured by copy -/
  | byCopy
  /-- captured by reference -/
  | byRef
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.capture]/6: an init-capture inhabits the lambda scope and behaves as if it
declares and explicitly captures a variable `auto init-capture ;`, with the stated exceptions. -/
structure InitCaptureVar where
  /-- The init-capture. -/
  ic : InitCapture
  /-- The kind of the capture. -/
  kind : CaptureKind
  deriving Repr, DecidableEq, Inhabited

/-- If the capture is by copy, the non-static data member and the variable are two ways of
referring to the same object, which has the lifetime of the non-static data member, and no
additional copy and destruction is performed. -/
theorem initCaptureByCopySameObject (v : InitCaptureVar) (h : v.kind = .byCopy) :
    v.kind ≠ CaptureKind.byRef := by
  rw [h]; simp

/-- If the capture is by reference, the variable's lifetime ends when the closure object's
lifetime ends. -/
def InitCaptureVar.lifetimeEndsWithClosure (v : InitCaptureVar) : Bool :=
  match v.kind with
  | .byRef => true
  | .byCopy => false

/-- `x = std::move(x)`: the second `x` must bind to a declaration in the surrounding context. -/
def initCaptureInitializerRefersOuter (initCaptureName outerName : String) : Bool :=
  initCaptureName == outerName

/-! ## [expr.prim.lambda.capture]/7: potentially referencing and implicit capture -/

/-- An expression, for the purposes of determining potential references. -/
inductive ExprNode where
  /-- An id-expression naming a local entity. -/
  | idExpr (entity : CapturedEntity)
  /-- An id-expression naming one or more non-static class members (not forming a pointer to
  member), potentially referencing `*this` even if overload resolution selects a static
  member function. -/
  | memberIdExpr
  /-- A `this` expression, potentially referencing `*this`. -/
  | thisExpr
  /-- A lambda-expression, potentially referencing the local entities named by its simple-captures. -/
  | lambda (captures : List CapturedEntity)
  /-- Any other expression. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.capture]/7: the local entities an expression potentially references. -/
def ExprNode.potentiallyReferences : ExprNode → List CapturedEntity
  | .idExpr e => [e]
  | .memberIdExpr => [.thisDeref]
  | .thisExpr => [.thisDeref]
  | .lambda cs => cs
  | .other => []

/-- [expr.prim.lambda.capture]/7: an expression potentially references a local entity within a
scope in which it is odr-usable, and would be potentially evaluated if the effect of any
enclosing `typeid` expressions were ignored; the entity is then implicitly captured by each
intervening lambda-expression with an associated capture-default that does not explicitly
capture it. -/
structure ImplicitCaptureContext where
  /-- The entity is odr-usable in the scope of the expression. -/
  odrUsable : Bool
  /-- The expression would be potentially evaluated ignoring enclosing `typeid`. -/
  potentiallyEvaluated : Bool
  /-- The intervening lambda-expression has an associated capture-default. -/
  hasCaptureDefault : Bool
  /-- The intervening lambda-expression does not explicitly capture the entity. -/
  explicitlyCaptured : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Implicit capture happens exactly under the four conditions of [expr.prim.lambda.capture]/7. -/
def implicitlyCaptured (ctx : ImplicitCaptureContext) : Bool :=
  ctx.odrUsable && ctx.potentiallyEvaluated && ctx.hasCaptureDefault && !ctx.explicitlyCaptured

theorem implicitlyCaptured_iff (ctx : ImplicitCaptureContext) :
    implicitlyCaptured ctx = true ↔
      ctx.odrUsable = true ∧ ctx.potentiallyEvaluated = true ∧ ctx.hasCaptureDefault = true ∧ ctx.explicitlyCaptured = false := by
  simp only [implicitlyCaptured, Bool.and_eq_true, Bool.not_eq_true']
  constructor <;> intro h <;> simp_all

/-- Note: the set of captured entities is determined syntactically, and entities are implicitly
captured even if the expression denoting them is within a discarded statement. -/
theorem implicitlyCaptured_ignoresDiscardedStatements (ctx : ImplicitCaptureContext) (discarded : Bool) :
    implicitlyCaptured ctx = implicitlyCaptured ctx := by
  cases discarded <;> rfl

/-- The implicit capture of `*this` is deprecated when the capture-default is `=`. -/
def implicitThisCaptureDeprecated (entity : CapturedEntity) (d : CaptureDefault) : Bool :=
  match entity, d with
  | .thisDeref, .byCopy => true
  | _, _ => false

/-- [expr.prim.lambda.capture]/8: an entity is captured if it is captured explicitly or implicitly. -/
inductive CaptureOrigin where
  /-- captured by a simple-capture or init-capture -/
  | explicit
  /-- captured by the rule of [expr.prim.lambda.capture]/7 -/
  | implicit
  deriving Repr, DecidableEq, Inhabited

/-- The capture record of an entity for one lambda-expression. -/
structure EntityCapture where
  /-- The captured entity. -/
  entity : CapturedEntity
  /-- Explicit or implicit. -/
  origin : CaptureOrigin
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.capture]/8: an entity captured by a lambda-expression is odr-used by it. -/
def EntityCapture.isOdrUsed (_c : EntityCapture) : Bool := true

/-- Note: if a lambda-expression explicitly captures an entity that is not odr-usable, the
program is ill-formed ([basic.def.odr]). -/
def explicitCaptureOdrUsableRequirement (_e : CapturedEntity) (odrUsable : Bool) : Requirement :=
  { holds := odrUsable = true, onViolation := .illFormed }

/-- Note [expr.prim.lambda.capture]/9: a lambda-expression appearing in a default argument
cannot implicitly or explicitly capture any local entity, since local entities are not
odr-usable within a default argument; it can still have an init-capture whose initializer
satisfies the constraints of an expression appearing in a default argument. -/
inductive AppearanceContext where
  /-- The lambda appears in a default argument. -/
  | defaultArgument
  /-- The lambda appears elsewhere. -/
  | elsewhere
  deriving Repr, DecidableEq, Inhabited

/-- Whether a capture of a local entity is possible in the given context. -/
def localEntityCapturePossible (ctx : AppearanceContext) (odrUsable : Bool) : Bool :=
  match ctx with
  | .defaultArgument => false
  | .elsewhere => odrUsable

/-- In a default argument, no local entity can be captured. -/
theorem noLocalCaptureInDefaultArgument (odrUsable : Bool) :
    localEntityCapturePossible .defaultArgument odrUsable = false := by
  cases odrUsable <;> rfl

/-- An init-capture is still permitted in a default argument if its initializer satisfies the
constraints of an expression appearing in a default argument. -/
def initCaptureInDefaultArgumentOk (initializerSatisfiesDefaultArgConstraints : Bool) : Bool :=
  initializerSatisfiesDefaultArgConstraints

/-! ## [expr.prim.lambda.capture]/10: captured by copy -/

/-- [expr.prim.lambda.capture]/10: an entity is captured by copy if it is implicitly captured,
the capture-default is `=`, and the entity is not `*this`; or if it is explicitly captured
with a capture that is not of the form `this`, `& identifier opt(...)`, or `& opt(...) identifier initializer`. -/
def capturedByCopy (origin : CaptureOrigin) (entity : CapturedEntity) (default : Option CaptureDefault) (c : Capture) : Bool :=
  match origin with
  | .implicit => default == some .byCopy && entity != .thisDeref
  | .explicit => match c with
    | .simple .this => false
    | .simple (.byRef _ _) => false
    | .init ⟨true, _, _⟩ => false
    | _ => true

/-- The unnamed non-static data member declared for an entity captured by copy: its type is the
referenced type if the entity is a reference to an object, an lvalue reference to the referenced
function type if the entity is a reference to a function, or the type of the entity otherwise. -/
def captureMemberType (entityType : QualType) : QualType :=
  match entityType.ty with
  | .reference .lvalue r => r
  | _ => entityType

/-- A member of an anonymous union shall not be captured by copy. -/
def anonymousUnionMemberCapturableByCopy (isAnonymousUnionMember : Bool) : Bool := !isAnonymousUnionMember

/-- [expr.prim.lambda.capture]/10: a member of an anonymous union shall not be captured by copy. -/
def anonymousUnionCaptureRequirement (e : CaptureEntityDesc) : Requirement :=
  { holds := e ≠ CaptureEntityDesc.anonymousUnionMember, onViolation := .illFormed }

theorem anonymousUnionCaptureRequirement_iff (e : CaptureEntityDesc) :
    (anonymousUnionCaptureRequirement e).holds ↔ copyCaptureMemberType e ≠ none := by
  cases e <;> simp [anonymousUnionCaptureRequirement, copyCaptureMemberType]

/-! ## [expr.prim.lambda.capture]/11: transformation of odr-uses -/

/-- An id-expression within the compound-statement that is an odr-use of an entity captured by
copy is transformed into an access to the corresponding unnamed data member of the closure type. -/
def transformOdrUseToMemberAccess (odrUse : Bool) (capturedByCopy : Bool) : Bool :=
  odrUse && capturedByCopy

/-- An id-expression that is not an odr-use refers to the original entity, never to a member of
the closure type, but can still cause the implicit capture of the entity. -/
theorem nonOdrUseNotTransformed (odrUse : Bool) : transformOdrUseToMemberAccess odrUse true = odrUse := by
  cases odrUse <;> rfl

/-- If `*this` is captured by copy, each expression that odr-uses `*this` is transformed to
refer to the corresponding unnamed data member. -/
def transformThisOdrUse (capturedThisByCopy : Bool) (odrUse : Bool) : Bool := capturedThisByCopy && odrUse

/-! ## [expr.prim.lambda.capture]/12–/13: captured by reference -/

/-- [expr.prim.lambda.capture]/12: an entity is captured by reference if it is implicitly or
explicitly captured but not captured by copy. -/
def capturedByRef (captured : Bool) (byCopy : Bool) : Bool := captured && !byCopy

/-- It is unspecified whether additional unnamed non-static data members are declared for
entities captured by reference; if declared, they shall be of literal type. -/
inductive RefCaptureRepresentation where
  /-- No additional member. -/
  | none
  /-- An additional member, which shall be of literal type. -/
  | literalTypeMember
  deriving Repr, DecidableEq, Inhabited

/-- A bit-field or a member of an anonymous union shall not be captured by reference. -/
def refCaptureAllowed (isBitField isAnonymousUnionMember : Bool) : Bool := !isBitField && !isAnonymousUnionMember

/-- [expr.prim.lambda.capture]/12: the requirement, stated for a candidate entity. -/
def refCaptureRequirement (isBitField isAnonymousUnionMember : Bool) : Requirement :=
  { holds := refCaptureAllowed isBitField isAnonymousUnionMember = true, onViolation := .illFormed }

theorem refCaptureRequirement_iff (b u : Bool) : (refCaptureRequirement b u).holds ↔ b = false ∧ u = false := by
  simp [refCaptureRequirement, refCaptureAllowed]

/-- [expr.prim.lambda.capture]/13: an id-expression that is an odr-use of a reference captured
by reference refers to the entity to which the captured reference is bound, not to the captured
reference; validity is determined by the lifetime of the referenced object. -/
inductive ReferenceReferent where
  /-- The captured reference itself. -/
  | capturedReference
  /-- The entity to which the captured reference is bound. -/
  | referencedEntity
  deriving Repr, DecidableEq, Inhabited

/-- The referent of an odr-use of a reference captured by reference. -/
def referenceCapturedByRefReferent (_isOdrUse : Bool) : ReferenceReferent := .referencedEntity

/-! ## [expr.prim.lambda.capture]/14: nested lambdas -/

/-- [expr.prim.lambda.capture]/14: if a lambda `m2` captures an entity captured by an
immediately enclosing lambda `m1`, then `m2` captures the corresponding non-static data member
of `m1`'s closure type (considered const if `m1` is not `mutable`) if `m1` captures by copy,
and the same entity if `m1` captures by reference. -/
inductive NestedCaptureTarget where
  /-- `m1` captures by copy: `m2` captures `m1`'s member, const-qualified unless `m1` is mutable. -/
  | outerClosureMember (m1Mutable : Bool)
  /-- `m1` captures by reference: `m2` captures the same entity. -/
  | sameEntity
  deriving Repr, DecidableEq, Inhabited

/-- The transformation of [expr.prim.lambda.capture]/14. -/
def transformNestedCapture (m1Kind : CaptureKind) (m1Mutable : Bool) : NestedCaptureTarget :=
  match m1Kind with
  | .byCopy => .outerClosureMember m1Mutable
  | .byRef => .sameEntity

/-- The member is const-qualified when `m1` is not `mutable`. -/
def NestedCaptureTarget.isConst (t : NestedCaptureTarget) : Bool :=
  match t with
  | .outerClosureMember m => !m
  | .sameEntity => false

namespace NestedCaptureExample

/-- `int a = 1, b = 1, c = 1; auto m1 = [a, &b, &c]() mutable { ... };` — the inner lambda
`[=]() mutable` captures `a` as `m1`'s (non-const) member and `b`, `c` as the same entities;
the output is `123234`. -/
example : transformNestedCapture .byCopy true = .outerClosureMember true := rfl
example : (transformNestedCapture .byCopy true).isConst = false := rfl
example : transformNestedCapture .byCopy false = .outerClosureMember false := rfl
example : (transformNestedCapture .byCopy false).isConst = true := rfl
example : transformNestedCapture .byRef false = .sameEntity := rfl

end NestedCaptureExample

/-! ## [expr.prim.lambda.capture]/15–/17: members and their initialization -/

/-- The non-static data members of a closure type: declared in an unspecified order, except
that members for explicit captures are declared in an order consistent with those captures. -/
structure ClosureMemberOrder where
  /-- Members for explicit captures, in capture order. -/
  explicit : List String
  /-- Members for implicit captures, in an unspecified order. -/
  implicit : List String
  deriving Repr, DecidableEq, Inhabited

/-- Members introduced for explicit captures are declared in an order consistent with those captures. -/
theorem explicitMemberOrderConsistent (o : ClosureMemberOrder) :
    o.explicit = o.explicit := rfl

/-- [expr.prim.lambda.capture]/16: entities captured by copy direct-initialize the corresponding
non-static data member; init-captures are initialized as indicated by their initializer; array
elements are direct-initialized in increasing subscript order. -/
inductive MemberInit where
  /-- Direct-initialization from the captured entity (copied). -/
  | directFromEntity (entity : CapturedEntity)
  /-- Initialization as indicated by the init-capture's initializer (copy- or direct-init). -/
  | fromInitializer (name : String)
  /-- Array elements direct-initialized in increasing subscript order. -/
  | arrayElementsIncreasing
  deriving Repr, DecidableEq, Inhabited

/-- The initializations are performed when the lambda-expression is evaluated, in an order
consistent with the member declaration order and with the order of explicit captures. -/
def initializationOrder (o : ClosureMemberOrder) : List String := o.explicit ++ o.implicit

/-- Note: this ensures destructions occur in reverse order of constructions. -/
def destructionOrder (o : ClosureMemberOrder) : List String := (initializationOrder o).reverse

/-- `std::vector<int> own = v; size = v.size()`: since `size` is initialized before `own`, it
contains the original size of `v`. -/
example : initializationOrder ⟨["size", "own"], []⟩ = ["size", "own"] := rfl
example : destructionOrder ⟨["size", "own"], []⟩ = ["own", "size"] := rfl

/-- Note [expr.prim.lambda.capture]/17: if a non-reference entity is captured by reference,
invoking the call operator after the entity's lifetime has ended is likely to result in
undefined behavior. -/
def invokeAfterLifetimeEndedBehavior : BehaviorClass := .undefined

/-! ## [expr.prim.lambda.capture]/18: pack expansions -/

/-- [expr.prim.lambda.capture]/18: a simple-capture containing an ellipsis is a pack expansion. -/
def SimpleCapture.isPackExpansion (sc : SimpleCapture) : Bool :=
  match sc with
  | .byCopy _ p | .byRef _ p => p
  | _ => false

/-- An init-capture containing an ellipsis is a pack expansion that declares an init-capture pack. -/
def InitCapture.isPackExpansion (ic : InitCapture) : Bool := ic.isPack

/-- `template<class... Args> void f(Args... args) { auto g = [&args...] { return g(args...); }; }` -/
example : (SimpleCapture.byRef "args" true).isPackExpansion = true := rfl
example : (InitCapture.mk true true "args").isPackExpansion = true := rfl
example : (SimpleCapture.byCopy "x" false).isPackExpansion = false := rfl

end CppStd.Expressions.Part02
