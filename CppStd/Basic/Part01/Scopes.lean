import CppStd.Basic.Part01.Pdecl

/-!
# [basic.scope.block]–[basic.scope.contract]: The kinds of scope

What introduces each kind of scope and how far it extends: block scope,
function parameter scope, lambda scope, namespace scope, class scope,
enumeration scope, template parameter scope and contract-assertion scope.
-/

namespace CppStd.Basic.Part01

/-! ## [basic.scope.block]/1: Block scope -/

/-- What introduces a block scope ([basic.scope.block]/1). -/
inductive BlockScopeIntroducer where
  /-- A selection, iteration, or expansion statement
  [stmt.select], [stmt.iter], [stmt.expand]. -/
  | statement
  /-- A substatement of such a statement. -/
  | substatement
  /-- A `handler` [except.pre]. -/
  | handler
  /-- A compound statement [stmt.block] that is not the `compound-statement`
  of a `handler`. -/
  | compoundStatement
  /-- Something else: no block scope. -/
  | none
  deriving Repr, DecidableEq, Inhabited

/-- [basic.scope.block]/1: each of the listed constructs introduces a *block
scope* that includes that statement or `handler`. -/
def introducesBlockScope : BlockScopeIntroducer → Bool
  | .none => false
  | _ => true

/-- [basic.scope.block]/1 note: a substatement that is also a block has only
one scope: the introducer of a substatement that is a compound statement is
recorded once, as a substatement. -/
def substatementIntroducer (isCompound : Bool) : BlockScopeIntroducer :=
  if isCompound then .substatement else .substatement

/-- [basic.scope.block]/1: a variable that belongs to a block scope is a
*block variable*. -/
def BlockVariable (ds : List Declaration) (x : CppStd.EntityId) : Prop :=
  ∃ s : ScopeId, belongsTo ds x s ∧ ∃ d ∈ ds, d.locusScope = s

/-- [basic.scope.block]/1 example: `for (int i = 0; i < 10; i++) a[i] = i; int j = i;`
— the `i` of the loop belongs to the block scope of the `for` statement,
so `j` is initialized from the outer `i`, 42. -/
def exampleLoop : List LookupEntry :=
  [{ name := "i", locus := 0, denotes := "42" },
    { name := "i", locus := 3, visibleUntil := some 10, denotes := "loop i" }]

#guard (lookupAt exampleLoop "i" 4).map (·.denotes) == some "loop i"
#guard (lookupAt exampleLoop "i" 20).map (·.denotes) == some "42"

/-! ## [basic.scope.block]/2: Conflicts with the parent scope -/

/-- The block scopes to which the rule of [basic.scope.block]/2 applies. -/
inductive ControlledBlockScope where
  /-- The `compound-statement` of a `lambda-expression`, `function-body`, or
  `function-try-block`. -/
  | compoundStatement
  /-- A substatement of a selection, iteration, or expansion statement that
  is not itself such a statement. -/
  | plainSubstatement
  /-- The `handler` of a `function-try-block`. -/
  | handlerOfFunctionTryBlock
  deriving Repr, DecidableEq, Inhabited

/-- [basic.scope.block]/2: if a declaration that is not name-independent and
that binds a name in the block scope `S` of a listed kind potentially
conflicts with a declaration whose target scope is the parent scope of `S`,
the program is ill-formed. -/
def BlockParentConflictFree (g : ScopeGraph) (ds : List Declaration) (te : TypeEquiv)
    (paramEquiv : Nat → Nat → Prop) (facts : Declaration → CorrespondenceFacts)
    (denotes : CorrespondenceFacts → CppStd.EntityId) (kindOf : ScopeId → Option ControlledBlockScope) :
    Prop :=
  ∀ s : ScopeId, ∀ c, kindOf s = some c →
    ∀ a ∈ ds, ∀ b ∈ ds, a.bindsIn s → b.target = (parentScope g s).getD s →
      PotentiallyConflict te paramEquiv (facts a) (facts b) denotes →
        ∃ k, NameIndependent a k

/-- [basic.scope.block]/2: the requirement form; a violation is ill-formed. -/
def blockParentConflictRequirement (g : ScopeGraph) (ds : List Declaration) (te : TypeEquiv)
    (paramEquiv : Nat → Nat → Prop) (facts : Declaration → CorrespondenceFacts)
    (denotes : CorrespondenceFacts → CppStd.EntityId) (kindOf : ScopeId → Option ControlledBlockScope) :
    Requirement := { holds := BlockParentConflictFree g ds te paramEquiv facts denotes kindOf, onViolation := .illFormed }

/-! ## [basic.scope.param]/1: Function parameter scope -/

/-- A `parameter-declaration-clause` `P` introduces a *function parameter
scope* that includes `P` [basic.scope.param]/1. -/
def FunctionParameterScope (g : ScopeGraph) (s : ScopeId) : Prop :=
  (g.find s).map (·.kind) = some (.functionParameter .declarator false) ∨
    ∃ owner, (g.find s).map (·.kind) = some (.functionParameter owner false) ∨
      (g.find s).map (·.kind) = some (.functionParameter owner true)

/-- [basic.scope.param]/1: how far the scope of `P` extends, depending on
what `P` is associated with. -/
inductive ParamScopeExtent where
  /-- Associated with a `declarator` preceded by a (possibly-parenthesized)
  `noptr-declarator` of the form `declarator-id opt attribute-specifier-seq`:
  to the end of the nearest enclosing `init-declarator`, `member-declarator`,
  `declarator` of a `parameter-declaration` or `nodeclspec-function-declaration`,
  or `function-definition`, but not including the locus of the associated
  `declarator`. -/
  | toEndOfEnclosingDeclarator
  /-- Associated with a `lambda-declarator`: to the end of the
  `compound-statement` of the `lambda-expression`. -/
  | toEndOfLambdaCompoundStatement
  /-- Associated with a `requirement-parameter-list`: to the end of the
  `requirement-body` of the `requires-expression`. -/
  | toEndOfRequirementBody
  /-- Associated with a `deduction-guide`: to the end of the
  `deduction-guide`. -/
  | toEndOfDeductionGuide
  deriving Repr, DecidableEq, Inhabited

/-- [basic.scope.param]/1: the extent of a function parameter scope, given
its owner. -/
def ParamScopeOwner.extent : ParamScopeOwner → ParamScopeExtent
  | .declarator => .toEndOfEnclosingDeclarator
  | .lambdaDeclarator => .toEndOfLambdaCompoundStatement
  | .requirementParameterList => .toEndOfRequirementBody
  | .deductionGuide => .toEndOfDeductionGuide

/-- [basic.scope.param]/1 note: a function parameter cannot be used for its
value within the `parameter-declaration-clause` [dcl.fct.default]; a use is
ill-formed. -/
def parameterNotUsableInItsOwnClause (usesValueInOwnClause : Declaration → CppStd.EntityId → Prop) :
    Requirement :=
  { holds := ∀ (d : Declaration) (p : CppStd.EntityId), d.form = .parameterDeclaration →
      p ∈ d.entities → ¬usesValueInOwnClause d p, onViolation := .illFormed }

/-- [basic.scope.param]/1 note: a member function's parameter scope is nested
within its class's scope. -/
theorem memberFunctionParamScopeNested (g : ScopeGraph) (s c : ScopeId)
    (_h : (g.find s).map (·.kind) = some (.functionParameter .declarator true))
    (hc : g.container s = some c) : Encloses g c s := Encloses.container hc

/-! ## [basic.scope.lambda]: Lambda scope -/

/-- [basic.scope.lambda]: a `lambda-expression` `E` introduces a *lambda
scope* that starts immediately after the `lambda-introducer` of `E` and
extends to the end of the `compound-statement` of `E`. -/
structure LambdaScope where
  /-- The scope itself. -/
  scope : ScopeId
  /-- Position immediately after the `lambda-introducer`. -/
  start : Nat
  /-- Position of the end of the `compound-statement`. -/
  finish : Nat
  /-- The lambda's captures. -/
  captures : List Capture
  deriving Repr, DecidableEq, Inhabited

/-- The lambda scope is enclosed by the scope in which the
`lambda-expression` appears. -/
theorem lambdaScope_enclosed (g : ScopeGraph) (l : LambdaScope) {p : ScopeId}
    (h : g.container l.scope = some p) : Encloses g p l.scope := Encloses.container h

/-- The lambda scope extends from just after the `lambda-introducer` to the
end of the `compound-statement`. -/
def LambdaScope.includes (l : LambdaScope) (pos : Nat) : Bool := l.start ≤ pos && pos ≤ l.finish

/-! ## [basic.scope.namespace]/1: Namespace scope -/

/-- [basic.scope.namespace]/1: any `namespace-definition` for a namespace `N`
introduces a *namespace scope* that includes the `namespace-body` for every
`namespace-definition` for `N`. For each non-friend redeclaration or
specialization whose target scope is or is contained by the scope, the
portion after the `declarator-id`, `class-head-name`, or `enum-head-name`
is also included in the scope. -/
structure NamespaceScope where
  /-- The namespace. -/
  ns : CppStd.EntityId
  /-- The `namespace-definition`s for `N`: positions of their bodies. -/
  bodies : List (Nat × Nat)
  /-- Non-friend redeclarations or specializations targeting the scope or a
  scope it contains, with the position after the name. -/
  redeclarations : List (Nat × Declaration)
  deriving Inhabited

/-- The portions of the program included in a namespace scope. -/
def NamespaceScope.includes (n : NamespaceScope) (pos : Nat) : Bool :=
  n.bodies.any (fun b => b.1 ≤ pos && pos ≤ b.2) ||
    n.redeclarations.any (fun r => r.2.bindsNames && r.1 ≤ pos)

/-- [basic.scope.namespace]/1: the global scope is the namespace scope of
the global namespace [basic.namespace]. -/
def GlobalScope (n : NamespaceScope) : Prop := n.ns = ⟨0⟩

/-- [basic.scope.namespace]/1 example: `namespace Q { namespace V { void f(); }
void V::f() { void h(); } }` — the body of `V::f` is in the scope of `V`, so
`h` is declared as `Q::V::h`. -/
def exampleQ_V : List LookupEntry :=
  [{ name := "Q::V::f", locus := 10, denotes := "function" }, { name := "Q::V::h", locus := 20, denotes := "function" }]

#guard (lookupAt exampleQ_V "Q::V::h" 21).map (·.denotes) == some "function"

/-! ## [basic.scope.class]/1: Class scope -/

/-- [basic.scope.class]/1: any declaration of a class or class template `C`
introduces a *class scope* that includes the `member-specification` of the
`class-specifier` for `C` (if any). For each non-friend redeclaration or
specialization whose target scope is or is contained by the scope, the
portion after the `declarator-id`, `class-head-name`, or `enum-head-name`
is also included in the scope. -/
structure ClassScope where
  /-- The class or class template. -/
  cls : CppStd.EntityId
  /-- Position range of the `member-specification`, if any. -/
  memberSpecification : Option (Nat × Nat)
  /-- Non-friend redeclarations or specializations targeting the scope or a
  scope it contains. -/
  redeclarations : List (Nat × Declaration)
  deriving Inhabited

/-- The portions of the program included in a class scope. -/
def ClassScope.includes (c : ClassScope) (pos : Nat) : Bool :=
  c.memberSpecification.any (fun r => r.1 ≤ pos && pos ≤ r.2) ||
    c.redeclarations.any (fun r => r.2.bindsNames && r.1 ≤ pos)

/-- [basic.scope.class]/1 note: lookup from a program point before the
`class-specifier` of a class will find no bindings in the class scope. -/
theorem classScope_noBindingsBefore (c : ClassScope) (pos : Nat) (r : Nat × Nat)
    (hm : c.memberSpecification = some r) (hbefore : pos < r.1)
    (hnr : c.redeclarations = []) : ClassScope.includes c pos = false := by
  simp [ClassScope.includes, hm, hnr]
  intro h
  omega

/-- [basic.scope.class]/1 example: `template<class D> struct B { D::type x; };`
with `struct A { using type = int; }; struct C : A, B<C> {};` — the lookup of
`C::type` at `D::type` is a point before the `class-specifier` of `C`, so it
finds no binding: an error. -/
def exampleC : ClassScope :=
  { cls := ⟨3⟩, memberSpecification := some (30, 40), redeclarations := [] }

#guard !ClassScope.includes exampleC 20

/-! ## [basic.scope.enum]/1: Enumeration scope -/

/-- [basic.scope.enum]/1: any declaration of an enumeration `E` introduces an
*enumeration scope* that includes the `enumerator-list` of the
`enum-specifier` for `E` (if any). -/
structure EnumerationScope where
  /-- The enumeration. -/
  enumeration : CppStd.EntityId
  /-- Position range of the `enumerator-list`, if any. -/
  enumeratorList : Option (Nat × Nat)
  deriving Inhabited

/-- The portions of the program included in an enumeration scope. -/
def EnumerationScope.includes (e : EnumerationScope) (pos : Nat) : Bool :=
  e.enumeratorList.any (fun r => r.1 ≤ pos && pos ≤ r.2)

/-! ## [basic.scope.temp]/1–2: Template parameter scope -/

/-- The template parameters that introduce a template parameter scope
([basic.scope.temp]/1). -/
inductive TemplateParameterKind where
  /-- A `type-tt-parameter`. -/
  | typeTtParameter
  /-- A `variable-tt-parameter`. -/
  | variableTtParameter
  /-- A `concept-tt-parameter`. -/
  | conceptTtParameter
  deriving Repr, DecidableEq, Inhabited

/-- [basic.scope.temp]/1: each of these introduces a *template parameter
scope* that includes the `template-head` of the template parameter. -/
def TemplateParameterKind.introducesTemplateParameterScope : TemplateParameterKind → Bool
  | _ => true

/-- The declaration form corresponding to a template parameter kind. -/
def TemplateParameterKind.form : TemplateParameterKind → DeclarationForm
  | .typeTtParameter => .typeTtParameter
  | .variableTtParameter => .variableTtParameter
  | .conceptTtParameter => .conceptTtParameter

/-- [basic.scope.temp]/2: each `template-declaration` `D` introduces a
template parameter scope that extends from the beginning of its
`template-parameter-list` to the end of the `template-declaration`. -/
structure TemplateDeclarationScope where
  /-- The `template-declaration`. -/
  decl : Declaration
  /-- Position of the beginning of the `template-parameter-list`. -/
  listStart : Nat
  /-- Position of the end of the `template-declaration`. -/
  declEnd : Nat
  /-- Whether a position lies outside the `template-parameter-list`. -/
  inList : Nat → Bool
  deriving Inhabited

/-- [basic.scope.temp]/2: any declaration outside the
`template-parameter-list` that would inhabit that scope instead inhabits the
same scope as `D`. -/
def TemplateDeclarationScope.inhabits (t : TemplateDeclarationScope) (d : Declaration) : ScopeId :=
  if t.inList d.position then d.locusScope else t.decl.locusScope

/-- [basic.scope.temp]/2: the parent scope of any scope `S` that is not a
template parameter scope is the smallest scope that contains `S` and is not
a template parameter scope. -/
def parentSkippingTemplateParameterScopes (g : ScopeGraph) : Nat → ScopeId → Option ScopeId
  | 0, _ => none
  | f + 1, s =>
    match g.find s with
    | none => none
    | some t =>
      match t.containing with
      | none => none
      | some p =>
        match g.find p with
        | none => none
        | some u => if u.kind == .templateParameter then parentSkippingTemplateParameterScopes g f p else some p

/-- [basic.scope.temp]/2: the parent of a non-template-parameter scope is
not a template parameter scope. -/
def nonTemplateParameterScopeParent (g : ScopeGraph) (s : ScopeId) : Prop :=
  ∀ p, g.container s = some p → (g.find s).map (·.kind) ≠ some .templateParameter →
    (g.find p).map (·.kind) ≠ some .templateParameter

/-- Note to [basic.scope.temp]/2: only template parameters belong to a
template parameter scope, and only template parameter scopes have a template
parameter scope as a parent scope, provided the graph has the parent rule
above for every non-template-parameter scope. -/
theorem templateParameterScope_onlyParent (g : ScopeGraph) (h : ∀ s : ScopeId,
    (g.find s).map (·.kind) ≠ some .templateParameter → nonTemplateParameterScopeParent g s)
    {s p : ScopeId} (hc : g.container s = some p)
    (hp : (g.find p).map (·.kind) = some .templateParameter) :
    (g.find s).map (·.kind) = some .templateParameter := by
  by_cases hs : (g.find s).map (·.kind) = some .templateParameter
  · exact hs
  · exact (h s hs p hc hs hp).elim

/-! ## [basic.scope.contract]/1–2: Contract-assertion scope -/

/-- [basic.scope.contract]/1: each contract assertion [basic.contract] `C`
introduces a *contract-assertion scope* that includes `C`. -/
structure ContractAssertionScope where
  /-- The contract assertion. -/
  assertion : Nat
  /-- Position range of the assertion. -/
  range : Nat × Nat
  deriving Repr, DecidableEq, Inhabited

/-- The positions included in a contract-assertion scope. -/
def ContractAssertionScope.includes (c : ContractAssertionScope) (pos : Nat) : Bool :=
  c.range.1 ≤ pos && pos ≤ c.range.2

/-- [basic.scope.contract]/2: the targets whose conflicting declarations make
a non-name-independent `result-name-introducer` ill-formed. -/
inductive ConflictTarget where
  /-- The function parameter scope of `F`. -/
  | functionParameterScopeOfF
  /-- If associated with a `lambda-declarator`, the nearest enclosing lambda
  scope of the postcondition assertion [expr.prim.lambda]. -/
  | nearestEnclosingLambdaScope
  deriving Repr, DecidableEq, Inhabited

/-- [basic.scope.contract]/2: if a `result-name-introducer` [dcl.contract.res]
that is not name-independent and whose enclosing postcondition assertion is
associated with a function `F` potentially conflicts with a declaration whose
target scope is one of the listed scopes, the program is ill-formed. -/
def ResultNameConflictFree (_g : ScopeGraph) (ds : List Declaration) (te : TypeEquiv)
    (paramEquiv : Nat → Nat → Prop) (facts : Declaration → CorrespondenceFacts)
    (denotes : CorrespondenceFacts → CppStd.EntityId)
    (associatedFunction : Declaration → Option ScopeId) (lambdaScopeOf : Declaration → Option ScopeId) : Prop :=
  ∀ r ∈ ds, r.form = .resultNameIntroducer → (∀ k, ¬NameIndependent r k) →
    ∀ d ∈ ds, d.target = (associatedFunction r).getD 0 ∨ d.target = (lambdaScopeOf r).getD 0 →
      PotentiallyConflict te paramEquiv (facts r) (facts d) denotes → False

/-- [basic.scope.contract]/2: the requirement form; a violation is ill-formed. -/
def resultNameConflictRequirement (g : ScopeGraph) (ds : List Declaration) (te : TypeEquiv)
    (paramEquiv : Nat → Nat → Prop) (facts : Declaration → CorrespondenceFacts)
    (denotes : CorrespondenceFacts → CppStd.EntityId)
    (associatedFunction : Declaration → Option ScopeId) (lambdaScopeOf : Declaration → Option ScopeId) :
    Requirement :=
      { holds := ResultNameConflictFree g ds te paramEquiv facts denotes associatedFunction lambdaScopeOf,
        onViolation := .illFormed }

end CppStd.Basic.Part01
