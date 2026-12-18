import CppStd.Templates.Part01.Pre

/-!
# [temp.pre] Linkage, reachability and templated entities

The parts of [temp.pre] that `Pre.lean` leaves to a declared `linkage` field:
the linkage of a template name *derived* from its storage-class, scope and
context as [basic.link] prescribes, the reachability rule of [temp.pre]/10,
and the notion of a templated entity ([temp.pre]/9).
-/

namespace CppStd.Templates.Part01

/-! ## Linkage of a template name ([temp.pre]/6, [basic.link]/3–7) -/

/-- Storage-class-specifier of a declaration ([dcl.stc]). -/
inductive StorageClass where
  /-- No storage-class-specifier. -/
  | none
  /-- `static`. -/
  | static
  /-- `extern`. -/
  | extern
  /-- `thread_local` (with or without `static`/`extern`). -/
  | threadLocal (sc : StorageClass)
  deriving Repr, DecidableEq, Inhabited

/-- Whether a storage-class-specifier makes a namespace-scope name internal
([basic.link]/3). -/
def StorageClass.isStatic : StorageClass → Bool
  | .static | .threadLocal .static => true
  | _ => false

/-- What [basic.link]/4–6 needs to know about the context of a declaration. -/
structure LinkageContext where
  /-- The enclosing namespace is unnamed or lies within one ([basic.link]/4). -/
  enclosingNamespaceInternal : Bool := false
  /-- The declaration is attached to a named module ([module.unit]). -/
  attachedToNamedModule : Bool := false
  /-- The declaration is exported ([module.interface]). -/
  exported : Bool := false
  /-- Linkage of the name of the enclosing class, if any ([basic.link]/6). -/
  enclosingClassLinkage : Option CppStd.Linkage := none
  /-- [basic.link]/4: a function template first declared in a friend
  declaration that is a definition, where the enclosing class is defined
  within an `export-declaration`, takes the linkage of the class. -/
  friendDefinitionInExportedClass : Option CppStd.Linkage := none
  /-- [basic.link]/4: a function template declared in a friend declaration
  for which a corresponding non-friend declaration is reachable takes the
  linkage of that declaration. -/
  priorFriendDeclarationLinkage : Option CppStd.Linkage := none
  deriving Repr, DecidableEq, Inhabited

/-- Whether a template declaration is subject to the friend rules of
[basic.link]/4: only function templates can be friends. -/
def TemplateDeclaration.isFunctionTemplate (d : TemplateDeclaration) : Bool :=
  d.kind == .functionTemplate

/--
[temp.pre]/6, [basic.link]/3–7: the linkage of a template's name is derived
from its storage-class-specifier, scope and context, not declared:
- a name at block scope has no linkage ([basic.link]/7);
- a member template has the linkage of its class, if any ([basic.link]/6);
- a namespace-scope template explicitly declared `static` has internal
  linkage ([basic.link]/3);
- otherwise the friend rules of [basic.link]/4 apply, then an internal
  namespace, a non-exported named module and finally external linkage.

Variable templates are not subject to the `const` rule of [basic.link]/3
(note: an instantiated variable template of const-qualified type can have
external or module linkage even if not declared `extern`); this function has
no cv parameter for that reason.
-/
def deriveLinkage (sc : StorageClass) (ctx : LinkageContext) (d : TemplateDeclaration) :
    CppStd.Linkage :=
  if d.scope == .block then .none
  else if d.scope == .class_ then ctx.enclosingClassLinkage.getD .none
  else if sc.isStatic then .internal
  else
    match d.isFriend, ctx.friendDefinitionInExportedClass, ctx.priorFriendDeclarationLinkage with
    | true, some l, _ => l
    | true, none, some l => l
    | _, _, _ =>
        if ctx.enclosingNamespaceInternal then .internal
        else if ctx.attachedToNamedModule && !ctx.exported then .module
        else .external

/-- [temp.pre]/6 with [basic.link]: the linkage recorded for a template
declaration is the linkage derived by the rules above. -/
def derivedLinkageRequirement (sc : StorageClass) (ctx : LinkageContext) (d : TemplateDeclaration) :
    CppStd.Requirement :=
  { holds := d.linkage = deriveLinkage sc ctx d, onViolation := .illFormed }

-- `template<class T> void f();` at namespace scope: external linkage.
#guard deriveLinkage .none {} { kind := .functionTemplate, name := "f", params := [tT] } = .external
-- `static template<class T> void f();`: internal linkage.
#guard deriveLinkage .static {} { kind := .functionTemplate, name := "f", params := [tT] } = .internal
-- a template in an unnamed namespace has internal linkage even if not `static`.
#guard deriveLinkage .none { enclosingNamespaceInternal := true } { kind := .classTemplate, name := "X", params := [tT] } = .internal
-- attached to a named module but not exported: module linkage.
#guard deriveLinkage .none { attachedToNamedModule := true } { kind := .classTemplate, name := "X", params := [tT] } = .module
-- exported from a module interface: external linkage.
#guard deriveLinkage .none { attachedToNamedModule := true, exported := true } { kind := .classTemplate, name := "X", params := [tT] } = .external
-- a member template has the linkage of its class.
#guard deriveLinkage .none { enclosingClassLinkage := some .internal } { kind := .functionTemplate, name := "f", params := [tT], scope := .class_ } = .internal
#guard deriveLinkage .none {} { kind := .functionTemplate, name := "f", params := [tT], scope := .class_ } = .none
-- a friend function template defined in an exported class takes the class's linkage.
#guard deriveLinkage .none { friendDefinitionInExportedClass := some .module } { kind := .functionTemplate, name := "f", params := [tT], isFriend := true } = .module
-- `static` wins over the friend and module rules.
#guard deriveLinkage .static { friendDefinitionInExportedClass := some .module } { kind := .functionTemplate, name := "f", params := [tT], isFriend := true } = .internal

/-- A static namespace-scope template has internal linkage whatever the
module context. -/
theorem deriveLinkage_static (ctx : LinkageContext) (d : TemplateDeclaration) (h : d.scope = .namespace) :
    deriveLinkage .static ctx d = .internal := by
  simp only [deriveLinkage, StorageClass.isStatic]
  rw [h]
  simp

/-- A namespace-scope template in an external namespace that is neither
attached to a named module nor a friend has external linkage. -/
theorem deriveLinkage_external (ctx : LinkageContext) (d : TemplateDeclaration) (h : d.scope = .namespace)
    (hns : ctx.enclosingNamespaceInternal = false) (hm : ctx.attachedToNamedModule = false)
    (hf : d.isFriend = false) : deriveLinkage .none ctx d = .external := by
  simp only [deriveLinkage, StorageClass.isStatic]
  rw [h]
  simp [hf, hns, hm]

/-! ## Reachability of definitions ([temp.pre]/10) -/

/-- A definition domain ([basic.def.odr]): a translation unit together with
the point at which the domain ends. -/
structure DefinitionDomain where
  /-- The translation unit ([lex.phases]). -/
  tu : Nat
  /-- End of the definition domain. -/
  endPos : Nat
  /-- Whether the domain is part of an exported module unit ([module.interface]). -/
  exported : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A specialization of a template: template name and template arguments. -/
structure Specialization where
  template : String
  args : List TArg
  deriving Repr, DecidableEq, Inhabited

/-- An implicit instantiation ([temp.inst]) of a specialization within a
definition domain. -/
structure InstantiationSite where
  spec : Specialization
  domain : DefinitionDomain
  deriving Repr, DecidableEq, Inhabited

/--
Reachability of declarations ([basic.reach]/2–3) as seen by the rule of
[temp.pre]/10: `reachableFrom d tu pos` tells whether a definition `d` is
reachable from the point `pos` of translation unit `tu`, and `imports`
records which translation units import the module of which unit.
-/
structure Reachability where
  reachableFrom : DefinitionDomain → Nat → Nat → Bool
  imports : Nat → Nat → Bool
  /-- [basic.reach]/2: a declaration of the same translation unit appearing
  before the point is reachable from it. -/
  sameUnitBefore (d : DefinitionDomain) (pos : Nat) (h : d.endPos ≤ pos) :
      reachableFrom d d.tu pos = true
  /-- [basic.reach]/3: a declaration of an exported module unit is reachable
  from every point of a translation unit that imports that module. -/
  exportedImported (d : DefinitionDomain) (tu : Nat) (pos : Nat) (he : d.exported = true)
      (hi : imports tu d.tu = true) : reachableFrom d tu pos = true

/-- Translation units in which the specialization is explicitly instantiated
([temp.explicit]). -/
abbrev ExplicitInstantiations := List (Specialization × Nat)

/--
[temp.pre]/10: a definition of a function template, member function of a
class template, variable template or static data member of a class template
shall be reachable from the end of every definition domain in which it is
implicitly instantiated, unless the corresponding specialization is explicitly
instantiated in some translation unit; no diagnostic is required.
-/
def definitionReachableRequirement (R : Reachability) (defn : DefinitionDomain)
    (explicitInst : ExplicitInstantiations) (sites : List InstantiationSite) (spec : Specialization) :
    CppStd.Requirement :=
  { holds :=
      (explicitInst.any fun s => s.1 = spec) ∨
      (sites.filter (·.spec = spec)).all fun s =>
        R.reachableFrom defn s.domain.tu s.domain.endPos,
    onViolation := .illFormedNDR }

/-- Explicit instantiation in some translation unit waives the rule. -/
theorem definitionReachableRequirement_of_explicit (R : Reachability) (defn : DefinitionDomain)
    (sites : List InstantiationSite) (spec : Specialization) (tu : Nat) :
    (definitionReachableRequirement R defn [(spec, tu)] sites spec).holds := by
  unfold definitionReachableRequirement
  refine Or.inl (List.any_eq_true.mpr ⟨(spec, tu), by simp, by simp⟩)

/-- A template that is never implicitly instantiated satisfies the rule. -/
theorem definitionReachableRequirement_of_no_sites (R : Reachability) (defn : DefinitionDomain)
    (explicitInst : ExplicitInstantiations) (spec : Specialization) :
    (definitionReachableRequirement R defn explicitInst [] spec).holds := by
  unfold definitionReachableRequirement
  exact Or.inr rfl

/-- A definition in the same translation unit, ending before every domain in
which the specialization is instantiated, is reachable from each of them. -/
theorem definitionReachableRequirement_of_sameUnit (R : Reachability) (defn : DefinitionDomain)
    (explicitInst : ExplicitInstantiations) (sites : List InstantiationSite) (spec : Specialization)
    (h : ∀ s ∈ sites.filter (·.spec = spec), s.domain.tu = defn.tu ∧ defn.endPos ≤ s.domain.endPos) :
    (definitionReachableRequirement R defn explicitInst sites spec).holds := by
  unfold definitionReachableRequirement
  refine Or.inr (List.all_eq_true.mpr fun s hs => ?_)
  rw [(h s hs).1]
  exact R.sameUnitBefore defn s.domain.endPos (h s hs).2

/-- The rule is never ill-formed with a diagnostic: a violation is
ill-formed, no diagnostic required. -/
theorem definitionReachable_onViolation (R : Reachability) (defn : DefinitionDomain)
    (explicitInst : ExplicitInstantiations) (sites : List InstantiationSite) (spec : Specialization) :
    (definitionReachableRequirement R defn explicitInst sites spec).onViolation = .illFormedNDR := rfl

-- `template<class T> void f();` defined in TU 1 after its declaration; `f<int>`
-- is used in TU 1 at the end of a block and in TU 2. The definition is
-- reachable from the first site only.
/-- The example sites: `f<int>` instantiated in TU 1 and in TU 2. -/
def exampleDefinition : DefinitionDomain := { tu := 1, endPos := 10 }
def exampleSpec : Specialization := ⟨"f", [.base 1]⟩

def exampleReach : Reachability where
  reachableFrom := fun d tu pos => d.tu == tu && d.endPos ≤ pos
  imports := fun _ _ => false
  sameUnitBefore := by intro d pos h; simp; exact h
  exportedImported := by intro d tu pos he hi; simp at hi

example : (definitionReachableRequirement exampleReach exampleDefinition [] [{ spec := exampleSpec, domain := { tu := 1, endPos := 20 } }] exampleSpec).holds := by simp [definitionReachableRequirement, exampleReach, exampleDefinition]
example : ¬ (definitionReachableRequirement exampleReach exampleDefinition [] [{ spec := exampleSpec, domain := { tu := 1, endPos := 5 } }] exampleSpec).holds := by simp [definitionReachableRequirement, exampleReach, exampleDefinition]
example : ¬ (definitionReachableRequirement exampleReach exampleDefinition [] [{ spec := exampleSpec, domain := { tu := 2, endPos := 20 } }] exampleSpec).holds := by simp [definitionReachableRequirement, exampleReach, exampleDefinition]
example : (definitionReachableRequirement exampleReach exampleDefinition [(exampleSpec, 2)] [{ spec := exampleSpec, domain := { tu := 2, endPos := 20 } }] exampleSpec).holds := by simp [definitionReachableRequirement, exampleReach, exampleDefinition]

/-! ## Distinctness of specializations ([temp.pre]/6) -/

/-- [temp.pre]/6: a specialization (explicit or implicit) of one template is
distinct from all specializations of any other template. -/
theorem specializations_of_distinct_templates (s₁ s₂ : Specialization) (h : s₁.template ≠ s₂.template) :
    s₁ ≠ s₂ := fun hc => h (congrArg Specialization.template hc)

/-- The identity of a specialization: its template and its arguments. -/
def Specialization.identity (s : Specialization) : String × List TArg := (s.template, s.args)

theorem Specialization.eq_of_identity {s₁ s₂ : Specialization} (h : s₁.identity = s₂.identity) : s₁ = s₂ := by
  cases s₁; cases s₂; simp only [Specialization.identity, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2⟩; subst h1; subst h2; rfl

/-! ## Form of the declaration ([temp.pre]/2–5) -/

/-- The forms a declaration following a template-head may take ([temp.pre]/2). -/
inductive DeclarationForm where
  /-- Declares or defines a function, a class or a variable. -/
  | function | class_ | variable
  /-- Defines a member function, member class, member enumeration or static
  data member of a class template or of a class nested within one. -/
  | memberDefinition
  /-- Defines a member template of a class or class template. -/
  | memberTemplate
  /-- A friend-type-declaration `friend friend-type-specifier ;`. -/
  | friendTypeDeclaration
  /-- A deduction-guide. -/
  | deductionGuide
  /-- An alias-declaration. -/
  | aliasDeclaration
  /-- A linkage-specification: not permitted. -/
  | linkageSpecification
  deriving Repr, DecidableEq, Inhabited

/-- [temp.pre]/2: the declaration in a template-declaration shall have one of
the permitted forms; a linkage-specification is not permitted. -/
def declarationFormPermitted : DeclarationForm → Bool
  | .linkageSpecification => false
  | _ => true

def declarationFormRequirement (f : DeclarationForm) : CppStd.Requirement :=
  { holds := declarationFormPermitted f = true, onViolation := .illFormed }

/-- Facts about the declaration that [temp.pre]/4–5 constrain. -/
structure DeclarationFacts where
  /-- Number of declarators in the init-declarator-list ([temp.pre]/5). -/
  declarators : Nat := 1
  /-- The declaration is an export-declaration ([temp.pre]/4). -/
  isExportDeclaration : Bool := false
  /-- The unqualified-id of the declarator-id is a name ([temp.pre]/4). -/
  declaratorIdIsName : Bool := true
  /-- A friend-type-declaration has the form `friend friend-type-specifier ;`
  rather than a pack expansion ([temp.pre]/5]). -/
  friendTypeSpecifierOnly : Bool := true
  /-- The declaration is of a simple-template-id (partial specialization,
  [temp.pre]/4 note). -/
  ofSimpleTemplateId : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [temp.pre]/4–5: the declaration of a template-declaration shall not be an
export-declaration; the unqualified-id of a function template's declarator-id
shall be a name; at most one declarator is permitted, none for a class
template; a friend-type-declaration shall be of the form
`friend friend-type-specifier ;`. -/
def declarationFactsOk (k : TemplateKind) (f : DeclarationFacts) : Bool :=
  !f.isExportDeclaration &&
  (k != .functionTemplate → f.declaratorIdIsName) &&
  f.declarators ≤ 1 && (k == .classTemplate → f.declarators = 0) &&
  f.friendTypeSpecifierOnly

def declarationFactsRequirement (k : TemplateKind) (f : DeclarationFacts) : CppStd.Requirement :=
  { holds := declarationFactsOk k f = true, onViolation := .illFormed }

#guard declarationFactsOk .classTemplate { declarators := 0 } = true
-- `template<class T> struct X { } x, y;`: two declarators, and a declarator for a class template.
#guard declarationFactsOk .classTemplate { declarators := 1 } = false
-- `export template<class T> void f();` is ill-formed.
#guard declarationFactsOk .functionTemplate { isExportDeclaration := true } = false
-- `template<class T> friend class C<Ts>::Nested...;`: a pack expansion is not a friend-type-specifier.
#guard declarationFactsOk .classTemplate { friendTypeSpecifierOnly := false } = false

/-- [temp.pre]/3: a declaration of a variable introduced by a template
declaration is a variable template; a variable template at class scope is a
static data member template. -/
def TemplateDeclaration.isVariableTemplate (d : TemplateDeclaration) : Bool :=
  d.kind == .variableTemplate

def TemplateDeclaration.isStaticDataMemberTemplate (d : TemplateDeclaration) : Bool :=
  d.isVariableTemplate && d.scope == .class_

-- `template<class T> constexpr T pi = T(3.14...);` is a variable template at
-- namespace scope; `matrix_constants::sigma1` is a static data member template.
#guard ({ kind := .variableTemplate, name := "pi", params := [tT] } : TemplateDeclaration).isVariableTemplate = true
#guard ({ kind := .variableTemplate, name := "sigma1", params := [tT], scope := .class_ } : TemplateDeclaration).isStaticDataMemberTemplate = true
#guard ({ kind := .variableTemplate, name := "pi", params := [tT] } : TemplateDeclaration).isStaticDataMemberTemplate = false

/-- [temp.pre]/4 note: a class or variable template declaration whose
declarator-id is a simple-template-id declares a partial specialization
([temp.spec.partial]). -/
def TemplateDeclaration.declaresPartialSpecialization (d : TemplateDeclaration) (id : TemplateId) : Bool :=
  (d.kind == .classTemplate || d.kind == .variableTemplate) && id.name == d.name && !id.args.isEmpty

#guard ({ kind := .classTemplate, name := "X", params := [tT] } : TemplateDeclaration).declaresPartialSpecialization
    { name := "X", args := [.ptr (.base 1)] } = true
#guard ({ kind := .classTemplate, name := "X", params := [tT] } : TemplateDeclaration).declaresPartialSpecialization
    { name := "X", args := [] } = false

/-! ## Scope of a template declaration ([temp.pre]/4 note) -/

/-- [temp.pre]/4 note: a template-declaration can appear only as a namespace
scope or class scope declaration. -/
def templateDeclarationScopes : DeclScope → Bool
  | .namespace | .class_ => true
  | .block => false

/-- The current rule as a requirement (stricter than `scopeRequirement`, which
follows the earlier allowance of block-scope function templates). -/
def templateDeclarationScopeRequirement (d : TemplateDeclaration) : CppStd.Requirement :=
  { holds := templateDeclarationScopes d.scope = true, onViolation := .illFormed }

theorem templateDeclarationScopeRequirement_stricter (d : TemplateDeclaration)
    (h : templateDeclarationScopes d.scope = true) : scopeOk d = true := by
  cases hs : d.scope <;> simp [templateDeclarationScopes, scopeOk, hs] at h ⊢

/-! ## Sharing a name ([temp.pre]/7 note) -/

/-- What else is bound to a name in the same scope. -/
inductive NameBinding where
  /-- A using-declarator. -/
  | usingDeclarator
  /-- A type. -/
  | type
  /-- A non-template function. -/
  | nonTemplateFunction
  /-- A function template. -/
  | functionTemplate
  /-- Anything else (a variable, a namespace, a class template ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [temp.pre]/7 note: a template cannot have the same name as any other name
bound in the same scope, except that a function template can share a name with
using-declarators, a type, non-template functions and/or function templates. -/
def templateSharesNameWith (k : TemplateKind) (b : NameBinding) : Bool :=
  k == .functionTemplate && b != .other

-- the note's example: `void f() {}`, `class f {}`, `using N::f;` and
-- `template<typename> void f(long) {}` all coexist.
#guard templateSharesNameWith .functionTemplate .type = true
#guard templateSharesNameWith .functionTemplate .usingDeclarator = true
#guard templateSharesNameWith .functionTemplate .nonTemplateFunction = true
#guard templateSharesNameWith .functionTemplate .functionTemplate = true
#guard templateSharesNameWith .functionTemplate .other = false
#guard templateSharesNameWith .classTemplate .type = false

/-- [temp.pre]/7 note: specializations do not reintroduce or bind names; their
target scope is that of the primary template. -/
def Specialization.targetScope (primaryScope : DeclScope) (_ : Specialization) : DeclScope := primaryScope

theorem Specialization.targetScope_eq (s : DeclScope) (spec : Specialization) :
    spec.targetScope s = s := rfl

/-! ## Templated entities ([temp.pre]/9) -/

/-- What kind of entity it is. -/
inductive EntityKind where
  /-- A template. -/
  | template
  /-- A function (not a template). -/
  | function
  /-- A class (not a template). -/
  | class_
  /-- A variable (not a template). -/
  | variable
  /-- An enumerator. -/
  | enumerator
  /-- The closure type of a lambda-expression. -/
  | closureType
  /-- Anything else (a namespace, a typedef-name, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- How an entity is related to templates ([temp.pre]/9). -/
inductive Entity where
  /-- A template. -/
  | template (k : EntityKind)
  /-- Defined or created within the for-range-declaration or
  compound-statement of an expansion-statement ([stmt.expand]) of `host`. -/
  | inExpansionStatement (k : EntityKind) (host : Entity)
  /-- Defined or created in the templated entity `host`. -/
  | definedIn (k : EntityKind) (host : Entity)
  /-- A member of the templated entity `host`. -/
  | member (k : EntityKind) (host : Entity)
  /-- An enumerator for an enumeration `host` that is a templated entity. -/
  | enumeratorOf (k : EntityKind) (host : Entity)
  /-- Closure type of a lambda-expression appearing in the declaration of `host`. -/
  | closureIn (k : EntityKind) (host : Entity)
  /-- Unrelated to any template. -/
  | plain (k : EntityKind)
  deriving Repr, DecidableEq, Inhabited

/-- The kind of an entity. -/
def Entity.kind : Entity → EntityKind
  | .template k | .inExpansionStatement k _ | .definedIn k _ | .member k _ | .enumeratorOf k _
  | .closureIn k _ | .plain k => k

/--
[temp.pre]/9: an entity is *templated* if it is a template, or is
defined/created in an expansion statement of one, or in a templated entity,
or is a member of one, or an enumerator of an enumeration that is one, or
the closure type of a lambda appearing in the declaration of one.
-/
inductive Templated : Entity → Prop where
  | template (k : EntityKind) : Templated (.template k)
  | expansion (k : EntityKind) (e : Entity) (h : Templated e) : Templated (.inExpansionStatement k e)
  | defined (k : EntityKind) (e : Entity) (h : Templated e) : Templated (.definedIn k e)
  | member (k : EntityKind) (e : Entity) (h : Templated e) : Templated (.member k e)
  | enumerator (k : EntityKind) (e : Entity) (h : Templated e) : Templated (.enumeratorOf k e)
  | closure (k : EntityKind) (e : Entity) (h : Templated e) : Templated (.closureIn k e)

/-- Decision procedure for `Templated`. -/
def templated : Entity → Bool
  | .template _ => true
  | .inExpansionStatement _ e | .definedIn _ e | .member _ e | .enumeratorOf _ e | .closureIn _ e =>
      templated e
  | .plain _ => false

theorem Templated.inExpansionStatement_iff (k : EntityKind) (e : Entity) :
    Templated (.inExpansionStatement k e) ↔ Templated e :=
  ⟨fun h => match h with | .expansion _ _ h => h, Templated.expansion k e⟩

theorem Templated.definedIn_iff (k : EntityKind) (e : Entity) :
    Templated (.definedIn k e) ↔ Templated e :=
  ⟨fun h => match h with | .defined _ _ h => h, Templated.defined k e⟩

theorem Templated.member_iff (k : EntityKind) (e : Entity) :
    Templated (.member k e) ↔ Templated e :=
  ⟨fun h => match h with | .member _ _ h => h, Templated.member k e⟩

theorem Templated.enumeratorOf_iff (k : EntityKind) (e : Entity) :
    Templated (.enumeratorOf k e) ↔ Templated e :=
  ⟨fun h => match h with | .enumerator _ _ h => h, Templated.enumerator k e⟩

theorem Templated.closureIn_iff (k : EntityKind) (e : Entity) :
    Templated (.closureIn k e) ↔ Templated e :=
  ⟨fun h => match h with | .closure _ _ h => h, Templated.closure k e⟩

/-- A plain entity is not templated. -/
theorem plain_not_templated (k : EntityKind) : ¬ Templated (.plain k) := fun h => nomatch h

theorem templated_iff (e : Entity) : templated e = true ↔ Templated e := by
  induction e with
  | template k => simp [templated, Templated.template]
  | inExpansionStatement k e ih => simp [templated, Templated.inExpansionStatement_iff, ih]
  | definedIn k e ih => simp [templated, Templated.definedIn_iff, ih]
  | member k e ih => simp [templated, Templated.member_iff, ih]
  | enumeratorOf k e ih => simp [templated, Templated.enumeratorOf_iff, ih]
  | closureIn k e ih => simp [templated, Templated.closureIn_iff, ih]
  | plain k => simp [templated, plain_not_templated]

/-- [temp.pre]/9: a *templated function* is a function template or a function
that is templated. -/
def TemplatedFunction (e : Entity) : Prop :=
  (e = .template .function) ∨ (e.kind = .function ∧ Templated e)

/-- [temp.pre]/9: a *templated class* is a class template or a class that is templated. -/
def TemplatedClass (e : Entity) : Prop :=
  (e = .template .class_) ∨ (e.kind = .class_ ∧ Templated e)

/-- [temp.pre]/9: a *templated variable* is a variable template or a variable
that is templated. -/
def TemplatedVariable (e : Entity) : Prop :=
  (e = .template .variable) ∨ (e.kind = .variable ∧ Templated e)

-- `template<class T> void f(T) { struct L {}; L l; friend void g(int); }`:
-- the local class `L`, the local variable `l` and the friend function `g` are
-- templated entities.
/-- A function template `f` as a templated entity. -/
def functionTemplateEntity : Entity := .template .function

theorem localClassOfTemplatedIsTemplated (host : Entity) (h : Templated host) :
    Templated (.definedIn .class_ host) := Templated.defined _ host h

theorem localVariableOfTemplatedIsTemplated (host : Entity) (h : Templated host) :
    Templated (.definedIn .variable host) := Templated.defined _ host h

theorem friendFunctionOfTemplatedIsTemplated (host : Entity) (h : Templated host) :
    Templated (.definedIn .function host) := Templated.defined _ host h

theorem templatedFunctionTemplate : TemplatedFunction functionTemplateEntity :=
  Or.inl rfl

theorem memberOfTemplatedFunctionIsTemplated :
    Templated (.member .function functionTemplateEntity) :=
  Templated.member _ _ (Templated.template .function)

/-- A member of a templated class is a templated function. -/
theorem memberFunctionOfTemplatedClassIsTemplatedFunction (c : Entity) (hc : c.kind = .class_)
    (h : Templated c) : TemplatedFunction (.member .function c) :=
  Or.inr ⟨rfl, Templated.member _ c h⟩

end CppStd.Templates.Part01
