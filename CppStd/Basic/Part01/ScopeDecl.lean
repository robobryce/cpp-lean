import CppStd.Basic.Part01.Scope

/-!
# [basic.scope.scope]/3–8: Corresponding declarations, name-independent
# declarations, potential conflicts, nominable declarations
-/

namespace CppStd.Basic.Part01

/-! ## [basic.scope.scope]/3: Corresponding object parameters and signatures -/

/-- The type with any reference removed ([basic.scope.scope]/3). -/
def removeReference (q : QualType) : QualType :=
  match q with
  | .mk _ (.reference _ referent) => referent
  | q => q

theorem removeReference_idem (q : QualType) (h : ¬(CppType.isReference ((removeReference q).ty)) = true) :
    removeReference (removeReference q) = removeReference q := by
  cases q with
  | mk cv t =>
    cases t with
    | reference _ r =>
      cases r with
      | mk cv' t' =>
        cases t' with
        | reference _ _ => exact absurd rfl h
        | _ => rfl
    | _ => rfl

/-- Facts about a non-static member function needed for correspondence of
object parameters. -/
structure ObjectParameterFacts where
  /-- The function is an implicit object member function. -/
  implicitObject : Bool
  /-- The function has a `ref-qualifier`. -/
  hasRefQualifier : Bool
  /-- The type of the object parameter [dcl.fct]. -/
  objectType : QualType
  deriving Inhabited

/-- [basic.scope.scope]/3: two non-static member functions have
*corresponding object parameters* if exactly one is an implicit object member
function with no `ref-qualifier` and the types of their object parameters,
after removing references, are the same, or their object parameters have the
same type. -/
def correspondingObjectParameters (f₁ f₂ : ObjectParameterFacts) : Bool :=
  ((f₁.implicitObject != f₂.implicitObject) &&
      (!(if f₁.implicitObject then f₁.hasRefQualifier else f₂.hasRefQualifier)) &&
      @decide _ (decEqQualType (removeReference f₁.objectType) (removeReference f₂.objectType))) ||
    @decide _ (decEqQualType f₁.objectType f₂.objectType)

/-- [basic.scope.scope]/3: two non-static member function templates have
corresponding object parameters under the same conditions, with type
equivalence ([temp.over.link]) in place of type identity. -/
def correspondingObjectParametersTemplate (te : TypeEquiv) (f₁ f₂ : ObjectParameterFacts) : Prop :=
  (((f₁.implicitObject != f₂.implicitObject) &&
      !(if f₁.implicitObject then f₁.hasRefQualifier else f₂.hasRefQualifier)) ∧
      te.equiv (removeReference f₁.objectType) (removeReference f₂.objectType)) ∨
    te.equiv f₁.objectType f₂.objectType

/-- Pointwise relation on two lists of the same length. -/
def IndexedRel {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => r a b ∧ IndexedRel r as bs
  | _, _ => False

/-- The template-parameter-list and signature of a function template. -/
structure FunctionTemplateFacts where
  /-- The template parameters. -/
  templateParameters : List Nat
  /-- Non-object parameter types. -/
  parameterTypes : List QualType
  /-- The return type, if any. -/
  returnType : Option QualType
  /-- Object parameter facts, if a non-static member. -/
  objectParameter : Option ObjectParameterFacts
  deriving Inhabited

/-- [basic.scope.scope]/3: two function templates have *corresponding
signatures* if their `template-parameter-list`s have the same length, their
corresponding `template-parameter`s are equivalent, they have equivalent
non-object-parameter-type-lists and return types (if any), and, if both are
non-static members, they have corresponding object parameters. -/
def correspondingSignatures (te : TypeEquiv) (paramEquiv : Nat → Nat → Prop)
    (s₁ s₂ : FunctionTemplateFacts) : Prop :=
  s₁.templateParameters.length = s₂.templateParameters.length ∧
    IndexedRel paramEquiv s₁.templateParameters s₂.templateParameters ∧
    IndexedRel te.equiv s₁.parameterTypes s₂.parameterTypes ∧
    (∀ t t', s₁.returnType = some t → s₂.returnType = some t' → te.equiv t t') ∧
    (s₁.objectParameter.isSome → s₂.objectParameter.isSome →
      ∀ f₁ f₂, s₁.objectParameter = some f₁ → s₂.objectParameter = some f₂ →
        correspondingObjectParametersTemplate te f₁ f₂)

/-! ## [basic.scope.scope]/4: Corresponding declarations and overloads -/

/-- What a declaration declares, for correspondence ([basic.scope.scope]/4). -/
inductive DeclaresKind where
  /-- A `using-declarator`. -/
  | usingDeclarator
  /-- A constructor. -/
  | constructor
  /-- A destructor. -/
  | destructor
  /-- A type (not a type alias). -/
  | type
  /-- A type alias. -/
  | typeAlias
  /-- A variable, a non-static data member other than of an anonymous union,
  an enumerator, a function or a function template. -/
  | variableLike
  /-- A function or function template. -/
  | functionLike
  deriving Repr, DecidableEq, Inhabited

/-- Facts about a declaration relevant to correspondence. -/
structure CorrespondenceFacts where
  /-- Names (re)introduced by the declaration. -/
  names : List Name
  /-- What the declaration declares. -/
  kind : DeclaresKind
  /-- Whether the declaration declares a constructor. -/
  declaresConstructor : Bool
  /-- Whether the declaration declares a destructor. -/
  declaresDestructor : Bool
  /-- The non-object-parameter-type-list, for a function or function
  template. -/
  parameterTypes : List QualType
  /-- Whether the trailing requires-clause (if any) is equivalent to the
  other declaration's. -/
  requiresClausesEquivalent : Bool
  /-- Object parameter facts, if a non-static member function. -/
  objectParameter : Option ObjectParameterFacts
  /-- Template facts, for a function template. -/
  template : Option FunctionTemplateFacts
  /-- Whether the template-heads are equivalent, for function templates. -/
  templateHeadsEquivalent : Bool
  /-- Position, for precedence. -/
  position : Nat
  deriving Inhabited

/-- [basic.scope.scope]/4: two function or function template declarations
declare *corresponding overloads* if both declare functions with the same
non-object-parameter-type-list, equivalent trailing requires-clauses (if any,
except as specified in [temp.friend]), and, if both are non-static members,
they have corresponding object parameters; or both declare function templates
with corresponding signatures and equivalent template-heads and trailing
requires-clauses (if any). -/
def declaresCorrespondingOverloads (te : TypeEquiv) (paramEquiv : Nat → Nat → Prop)
    (a b : CorrespondenceFacts) : Prop :=
  (a.template = none ∧ b.template = none ∧
      IndexedRel (fun t t' => t = t') a.parameterTypes b.parameterTypes ∧
      a.requiresClausesEquivalent ∧
      (a.objectParameter.isSome → b.objectParameter.isSome →
        ∀ f₁ f₂, a.objectParameter = some f₁ → b.objectParameter = some f₂ →
          correspondingObjectParameters f₁ f₂ = true)) ∨
    (∃ ta, a.template = some ta ∧ ∃ tb, b.template = some tb ∧
      correspondingSignatures te paramEquiv ta tb ∧ a.templateHeadsEquivalent ∧
      a.requiresClausesEquivalent)

/-- Whether two lists of names share a name. -/
def sameNameIn (te : TypeEquiv) (ns ms : List Name) : Prop :=
  ∃ n ∈ ns, ∃ m ∈ ms, SameName te n m

/-- [basic.scope.scope]/4: two declarations *correspond* if they (re)introduce
the same name, both declare constructors, or both declare destructors, unless
one of the listed exceptions applies. -/
def declarationsCorrespond (te : TypeEquiv) (paramEquiv : Nat → Nat → Prop)
    (a b : CorrespondenceFacts) : Prop :=
  (sameNameIn te a.names b.names ∨ (a.declaresConstructor ∧ b.declaresConstructor) ∨
    (a.declaresDestructor ∧ b.declaresDestructor)) ∧
    ¬(a.kind = .usingDeclarator ∨ b.kind = .usingDeclarator) ∧
    ¬((a.kind = .type ∧ b.kind = .variableLike) ∨ (b.kind = .type ∧ a.kind = .variableLike)) ∧
    ¬((a.kind = .functionLike ∧ b.kind = .functionLike) ∧
      ¬declaresCorrespondingOverloads te paramEquiv a b)

/-! ## [basic.scope.scope]/5: Name-independent declarations -/

/-- What a name-independent declaration declares ([basic.scope.scope]/5). -/
inductive NameIndependentKind where
  /-- A variable, other than a function parameter, with automatic storage
  duration. -/
  | automaticVariable
  /-- A structured binding with no `storage-class-specifier` and not
  inhabiting a namespace scope. -/
  | structuredBinding
  /-- A result binding [dcl.contract.res]. -/
  | resultBinding
  /-- The variable introduced by an `init-capture`. -/
  | initCaptureVariable
  /-- A non-static data member of other than an anonymous union. -/
  | nonStaticDataMember
  deriving Repr, DecidableEq, Inhabited

/-- The declaration forms that make a declaration name-independent. -/
def NameIndependentKind.forms : NameIndependentKind → List DeclarationForm
  | .automaticVariable => [.nameDeclaration, .blockDeclaration, .initDeclarator, .conditionWithDeclarator]
  | .structuredBinding => [.structuredBindingIdentifier]
  | .resultBinding => [.resultNameIntroducer]
  | .initCaptureVariable => [.initCapture]
  | .nonStaticDataMember => [.memberDeclaration, .memberDeclarator]

/-- [basic.scope.scope]/5: a declaration is *name-independent* if its name is
`_` and it declares one of the listed entities. -/
def NameIndependent (d : Declaration) (kind : NameIndependentKind) : Prop :=
  d.introduces = [.identifier "_"] ∧ d.form ∈ NameIndependentKind.forms kind

/-- [basic.scope.scope]/5 recommended: implementations should not emit a
warning that a name-independent declaration is used or unused. -/
def noNameIndependentWarning (warns : Declaration → Bool) (ds : List Declaration) : Prop :=
  ∀ d ∈ ds, (∃ k, NameIndependent d k) → warns d = false

/-! ## [basic.scope.scope]/6: Potentially conflicting declarations -/

/-- [basic.scope.scope]/6: two declarations *potentially conflict* if they
correspond and cause their shared name to denote different entities. -/
def PotentiallyConflict (te : TypeEquiv) (paramEquiv : Nat → Nat → Prop)
    (a b : CorrespondenceFacts) (denotes : CorrespondenceFacts → CppStd.EntityId) : Prop :=
  declarationsCorrespond te paramEquiv a b ∧ denotes a ≠ denotes b

/-- [basic.scope.scope]/6: the program is ill-formed if, in any scope, a name
is bound to two declarations `A` and `B` that potentially conflict and `A`
precedes `B`, unless `B` is name-independent. -/
def ScopeConflictFree (_g : ScopeGraph) (ds : List Declaration) (te : TypeEquiv)
    (paramEquiv : Nat → Nat → Prop) (facts : Declaration → CorrespondenceFacts)
    (denotes : CorrespondenceFacts → CppStd.EntityId) : Prop :=
  ∀ s : ScopeId, ∀ a ∈ ds, ∀ b ∈ ds,
    a.bindsIn s → b.bindsIn s → a.position < b.position →
    PotentiallyConflict te paramEquiv (facts a) (facts b) denotes →
      ∃ k, NameIndependent b k

/-- [basic.scope.scope]/6: the requirement form; a violation is ill-formed. -/
def scopeConflictRequirement (g : ScopeGraph) (ds : List Declaration) (te : TypeEquiv)
    (paramEquiv : Nat → Nat → Prop) (facts : Declaration → CorrespondenceFacts)
    (denotes : CorrespondenceFacts → CppStd.EntityId) : Requirement :=
  { holds := ScopeConflictFree g ds te paramEquiv facts denotes, onViolation := .illFormed }

/-- [basic.scope.scope]/6 note: an `id-expression` that names a unique
name-independent declaration is usable until an additional declaration of the
same name is introduced in the same scope. -/
def UniqueNameIndependentUse (ds : List Declaration) (n : Name) (atPosition : Nat) : Prop :=
  ∃ d ∈ ds, d.introducesName n ∧ (∃ k, NameIndependent d k) ∧
    ∀ d' ∈ ds, d'.introducesName n → d'.declId = d.declId ∨ d'.position ≥ atPosition

/-- [basic.scope.scope]/6 example: `static int _;` conflicts with `int _;`
because static variables are not name-independent. -/
def exampleUnderscore : Declaration :=
  { declId := 0, form := .nameDeclaration, introduces := [.identifier "_"], entities := [⟨0⟩],
    locusScope := 1, position := 0 }

def exampleStaticUnderscore : Declaration :=
  { declId := 1, form := .nameDeclaration, introduces := [.identifier "_"], entities := [⟨1⟩],
    locusScope := 1, position := 1 }

-- A function parameter is not name-independent, even if named `_`.
#guard !(DeclarationForm.parameterDeclaration ∈ NameIndependentKind.forms .automaticVariable)
-- The declarations of the example both introduce the name `_`.
#guard exampleUnderscore.introduces == [.identifier "_"] && exampleStaticUnderscore.introduces == [.identifier "_"]

/-! ## [basic.scope.scope]/7: Nominable declarations -/

/-- [basic.scope.scope]/7: a declaration is *nominable* in a class, class
template, or namespace `E` at a point `P` if it precedes `P`, it does not
inhabit a block scope, and its target scope is the scope associated with `E`
or, if `E` is a namespace, any element of the inline namespace set of `E`
[namespace.def]. -/
def Nominable (g : ScopeGraph) (d : Declaration) (E : ScopeId) (inlineNamespaceSet : ScopeId → List ScopeId)
    (P : Nat) : Prop :=
  d.position < P ∧ (g.find d.locusScope).map (·.kind) ≠ some .block ∧
    (d.target = E ∨ ∃ s ∈ inlineNamespaceSet E, d.target = s)

/-- [basic.scope.scope]/7: a declaration that inhabits a block scope is not
nominable. -/
theorem not_nominable_of_block (g : ScopeGraph) (d : Declaration) (E : ScopeId)
    (inlineNamespaceSet : ScopeId → List ScopeId) (P : Nat)
    (hb : (g.find d.locusScope).map (·.kind) = some .block) : ¬Nominable g d E inlineNamespaceSet P :=
  fun h => by unfold Nominable at h; rw [hb] at h; simp at h

/-- The ancestors of a scope (its containing scopes, transitively), with
fuel. -/
def ScopeGraph.ancestors (g : ScopeGraph) : Nat → ScopeId → List ScopeId
  | 0, _ => []
  | f + 1, s =>
    match g.find s with
    | none => []
    | some t => match t.containing with
      | none => []
      | some p => p :: g.ancestors f p

/-! ## [basic.scope.scope]/8: Scopes of instantiated templates -/

/-- [basic.scope.scope]/8: when instantiating a templated entity [temp.pre],
any scope `S` introduced by any part of the template definition is considered
to be introduced by the instantiated entity and to contain the instantiations
of any declarations that inhabit `S`. -/
def InstantiationScopes (template : ScopeId) (inst : ScopeId) (g : ScopeGraph) (g' : ScopeGraph)
    (inhabiting : ScopeId → Declaration → Prop) : Prop :=
  ∀ s ∈ g, s.containing.isSome → template ∈ g.ancestors (g.depthOf s.id + 1) s.id →
    ∃ s' ∈ g', s'.kind = s.kind ∧ s'.introducer = s.introducer ∧ s'.containing = some inst ∧
      ∀ d, inhabiting s.id d → ∃ d', inhabiting s'.id d'

end CppStd.Basic.Part01
