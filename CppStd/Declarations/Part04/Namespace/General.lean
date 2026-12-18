import CppStd.Declarations.Part04.Enum.Udecl

/-!
# [basic.namespace.general], [namespace.def.general], [namespace.unnamed],
# [namespace.alias]

[declarations.tex] lines 8423–8694.
-/

namespace CppStd.Declarations.Part04

/-! ### [basic.namespace.general] -/

/-- [basic.namespace.general]/1: a namespace is an optionally-named entity
whose scope can contain declarations of any kind of entity; its definition
can be split over several parts of one or more translation units and
modules. -/
structure NamespaceEntity where
  /-- `none` for an unnamed namespace. -/
  name : Option String
  /-- The parts (namespace-definitions) that make up the namespace, one per
  definition; extensions add parts. -/
  parts : List Namespace
  deriving Inhabited

/-- The members of a namespace: the entities declared in any of its parts. -/
def NamespaceEntity.members (ne : NamespaceEntity) : List Decl :=
  ne.parts.flatMap (·.decls)

/-- A namespace-definition is exported if it contains any export-declaration
([basic.namespace.general]/2 note). -/
def NamespaceDefinition.isExported (hasExport : Bool) : Bool := hasExport

/-- [basic.namespace.general]/2: a namespace is never attached to a named
module and never has a name with module linkage. -/
def namespaceNeverHasModuleLinkage (link : Linkage) : Bool :=
  match link with
  | .module => false
  | _ => true

theorem namespaceNeverHasModuleLinkage_external : namespaceNeverHasModuleLinkage .external = true := rfl
theorem namespaceNeverHasModuleLinkage_module : namespaceNeverHasModuleLinkage .module = false := rfl

/-- [basic.namespace.general]/3: there is a global namespace with no
declaration; it belongs to the global scope and is not an unnamed namespace;
lacking a declaration, it cannot be found by name lookup. -/
def globalNamespace : NamespaceEntity := NamespaceEntity.mk none []

theorem globalNamespace_hasNoMembers : globalNamespace.members = [] := by
  simp [globalNamespace, NamespaceEntity.members]

theorem globalNamespace_notUnnamed : globalNamespace.name.isNone && true := by
  simp [globalNamespace]

/-- The global namespace is not an unnamed namespace: it has no
declaration at all, whereas an unnamed namespace has one. -/
def isGlobalNamespace (ne : NamespaceEntity) : Bool := ne.parts.isEmpty && ne.name.isNone

/-- [basic.namespace.general]/3 note: the global namespace cannot be found
by name lookup since it has no declaration. -/
theorem globalNamespace_notFoundByLookup (n : String) :
    (globalNamespace.members.filter (fun d => d.name == n)) = [] := by
  simp [globalNamespace_hasNoMembers]

/-! ### [namespace.def.general] -/

/-- [namespace.def.general] grammar: the three forms of namespace-definition. -/
inductive NamespaceDefinition where
  /-- `inline? namespace attribute-specifier-seq? identifier { namespace-body }`. -/
  | named (isInline : Bool) (attrs : List String) (name : String) (body : List Decl)
  /-- `inline? namespace attribute-specifier-seq? { namespace-body }`. -/
  | unnamed (isInline : Bool) (attrs : List String) (body : List Decl)
  /-- `namespace enclosing-namespace-specifier :: inline? identifier { namespace-body }`. -/
  | nested (enclosing : List (String × Bool)) (isInline : Bool) (name : String) (body : List Decl)
  deriving Inhabited

/-- A textual skeleton of a namespace-definition, for equality tests. -/
def NamespaceDefinition.shape : NamespaceDefinition → String
  | .named i _ n body => s!"named {i} {n} ({body.map (·.name)})"
  | .unnamed i _ body => s!"unnamed {i} ({body.map (·.name)})"
  | .nested enc i n body => s!"nested {enc.map (·.1)} {i} {n} ({body.map (·.name)})"

instance : BEq NamespaceDefinition := ⟨fun a b => a.shape == b.shape⟩

/-- [namespace.def.general]/1: every namespace-definition shall inhabit a
namespace scope ([ScopeKind.namespace] from [dcl.fct.def.general]). -/
def namespaceDefinitionConformance (_d : NamespaceDefinition) (scope : ScopeKind) : Conformance :=
  if scope == .namespace then .wellFormed else .illFormed

theorem namespaceDefinition_inNamespaceScope (d : NamespaceDefinition) :
    namespaceDefinitionConformance d .namespace = .wellFormed := by
  simp [namespaceDefinitionConformance]

theorem namespaceDefinition_inClassScope (d : NamespaceDefinition) :
    namespaceDefinitionConformance d .class_ = .illFormed := by
  simp [namespaceDefinitionConformance]

/-- [namespace.def.general]/2: in a named-namespace-definition `D`, the
identifier is looked up in the scopes of the namespace `A` in which `D`
appears and of every element of the inline namespace set of `A`. If the
lookup finds a namespace-definition for a namespace `N`, `D` extends `N`;
otherwise the identifier is introduced as a namespace-name into `A`. -/
inductive NameLookupOutcome where
  /-- Lookup found a namespace-definition: `D` extends it. -/
  | extends (existing : Nat)
  /-- Lookup found nothing: the name is introduced into `A`. -/
  | introduced
  /-- Lookup found a non-namespace: ill-formed. -/
  | conflicts
  deriving Repr, DecidableEq, Inhabited

/-- Lookup of a namespace name in a namespace `a` of program `p` with inline
namespace set `inlineSet`. Only namespace names are considered. -/
def lookupNamespaceName (p : Program) (a : Nat) (inlineSet : List Nat) (n : String) :
    NameLookupOutcome :=
  let found := (p.namedIn a n ++ inlineSet.flatMap (fun i => p.namedIn i n)).filter
    (fun d => d.kind == .namespace_)
  match found with
  | [] => .introduced
  | [d] => .extends d.entity
  | _ => .conflicts

/-- The target scope of `D`: the scope to which the found namespace belongs
when it extends, otherwise `A`. -/
def targetScope (outcome : NameLookupOutcome) (a : Nat) (scopeOfExisting : Nat) : Nat :=
  match outcome with
  | .extends _ => scopeOfExisting
  | _ => a

/-- [namespace.def.general]/3: namespace-definitions can be nested. -/
def NamespaceDefinition.nestedNamespaces (d : NamespaceDefinition) : List String :=
  match d with
  | .named _ _ _ body => body.filter (fun x => x.kind == .namespace_) |>.map (·.name)
  | .unnamed _ _ body => body.filter (fun x => x.kind == .namespace_) |>.map (·.name)
  | .nested _ _ _ body => body.filter (fun x => x.kind == .namespace_) |>.map (·.name)

/-- [namespace.def.general]/4: an `inline` namespace-definition declares an
inline namespace; `inline` may be used on a definition that extends a
namespace only if it was previously used on the definition that initially
declared the namespace-name. -/
def inlineUseOk (previouslyInline : Bool) (extending : Bool) (usesInline : Bool) : Bool :=
  !usesInline || !extending || previouslyInline

theorem inlineUse_initial (usesInline : Bool) : inlineUseOk false false usesInline := by
  cases usesInline <;> rfl

theorem inlineUse_extendMatching : inlineUseOk true true true := by decide

theorem inlineUse_extendMismatching : inlineUseOk false true true = false := by decide

/-- [namespace.def.general]/5: the attribute-specifier-seq appertains to the
namespace being defined or extended. -/
def NamespaceDefinition.attributesAppertainTo (d : NamespaceDefinition) : String :=
  match d with
  | .named _ _ n _ => n
  | .nested _ _ n _ => n
  | .unnamed _ _ _ => "unique"

/-- [namespace.def.general]/6: members of an inline namespace can be used in
most respects as members of the innermost enclosing namespace. -/
inductive InlineProperty where
  /-- Both namespaces are in the associated namespaces used in
  argument-dependent lookup whenever one of them is. -/
  | associatedNamespaces
  /-- A using-directive naming the inline namespace is implicitly inserted
  into the enclosing namespace. -/
  | implicitUsingDirective
  /-- Each member can subsequently be specialized (as a template specialization), explicitly
  instantiated or explicitly specialized as though it were a member of the
  enclosing namespace. -/
  | specializationAsMember
  /-- Looking up a name in the enclosing namespace via explicit qualification
  includes members of the inline namespace even if there are declarations of
  that name in the enclosing namespace. -/
  | qualifiedLookupIncludes
  deriving Repr, DecidableEq, Inhabited

/-- The implicit using-directive of an inline namespace `m` inside its
enclosing namespace `n`: `n` nominates `m`. -/
def addInlineDirective (n : Namespace) (m : Nat) : Namespace :=
  { n with udirs := n.udirs ++ [m] }

theorem addInlineDirective_nominates (n : Namespace) (m : Nat) :
    (addInlineDirective n m).udirs.contains m := by
  simp [addInlineDirective]

/-- Qualified lookup in the enclosing namespace includes the members of the
inline namespace even if there are declarations of the same name in the
enclosing namespace. -/
def qualifiedLookupWithInline (p : Program) (enclosing inlineNs : Nat) (n : String) : List Decl :=
  p.namedIn enclosing n ++ p.namedIn inlineNs n

theorem qualifiedLookupWithInline_includes (p : Program) (enclosing inlineNs : Nat) (n : String) :
    ∀ d ∈ p.namedIn inlineNs n, d ∈ qualifiedLookupWithInline p enclosing inlineNs n := by
  intro d hd
  simp [qualifiedLookupWithInline, hd]

/-- [namespace.def.general]/7: the properties are transitive; the inline
namespace set of `N` is the transitive closure of all inline namespaces in
`N`. -/
def inlineSetAux (p : Program) : Nat → List Nat → List Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | _ + 1, [], _, acc => acc
  | fuel + 1, x :: front, seen, acc =>
    let inlineChildren : List Nat :=
      ((p.ns x).decls.filter (fun d : Decl =>
        d.kind == DeclKind.namespace_ && (p.ns d.entity).isInline)).map (fun d => d.entity)
    let children : List Nat := inlineChildren.filter (fun c => !seen.contains c)
    inlineSetAux p fuel (front ++ children) (seen ++ [x]) (acc ++ children)

/-- The inline namespace set of namespace `n`. -/
def inlineSet (p : Program) (n : Nat) : List Nat :=
  inlineSetAux p (p.length + 1) [n] [] []

/-- A namespace-definition as a declaration inside a body. -/
def NamespaceDefinition.toDecl (d : NamespaceDefinition) : Decl :=
  match d with
  | .named _ _ n _ => { name := n, kind := .namespace_, entity := n.length }
  | .unnamed _ _ _ => { name := "unique", kind := .namespace_, entity := 0 }
  | .nested _ _ n _ => { name := n, kind := .namespace_, entity := n.length }

/-- [namespace.def.general]/8: a nested-namespace-definition with
enclosing-namespace-specifier `E`, identifier `I` and body `B` is equivalent
to `namespace E { inline? namespace I { B } }`. -/
def desugarNested (d : NamespaceDefinition) : NamespaceDefinition :=
  match d with
  | .nested enc i n body =>
    enc.foldr (fun (x, inl) (acc : NamespaceDefinition) =>
      NamespaceDefinition.named inl [] x [acc.toDecl])
      (NamespaceDefinition.named i [] n body)
  | d => d

/-- The example of [namespace.def.general]/8: `namespace A::inline B::C { int i; }`
has the same effect as the nested form. -/
def nestedExample : NamespaceDefinition :=
  .nested [("A", false), ("B", true)] false "C" []

#guard (desugarNested nestedExample).shape ==
  (NamespaceDefinition.named false [] "A"
    [NamespaceDefinition.toDecl (NamespaceDefinition.named true [] "B"
      [NamespaceDefinition.toDecl (NamespaceDefinition.named false [] "C" [])])]).shape

/-! ### [namespace.unnamed] -/

/-- [namespace.unnamed]/1: an unnamed-namespace-definition behaves as if it
were replaced by `inline? namespace unique { }`, `using namespace unique ;`
and `namespace unique { namespace-body }`, where all occurrences of `unique`
in a translation unit are the same identifier, differing from all other
identifiers in the program. -/
structure UnnamedExpansion where
  isInline : Bool
  unique : String
  body : List Decl
  deriving Inhabited

/-- The three declarations an unnamed-namespace-definition expands to. -/
def expandUnnamed (inline : Bool) (unique : String) (body : List Decl) : UnnamedExpansion :=
  UnnamedExpansion.mk inline unique body

/-- The first part: `inline? namespace unique { }`. -/
def UnnamedExpansion.emptyDefinition (u : UnnamedExpansion) : NamespaceDefinition :=
  .named u.isInline [] u.unique []

/-- The second part: `using namespace unique ;`. -/
def UnnamedExpansion.usingDirective (u : UnnamedExpansion) : String :=
  "using namespace " ++ u.unique ++ ";"

/-- The third part: `namespace unique { body }`. -/
def UnnamedExpansion.bodyDefinition (u : UnnamedExpansion) : NamespaceDefinition :=
  .named false [] u.unique u.body

/-- The identifier `unique` is the same for all occurrences in a translation
unit and differs from all other identifiers in the program. -/
def uniqueIdentifierOk (unique : String) (others : List String) : Bool :=
  !others.contains unique

theorem uniqueIdentifierOk_fresh (unique : String) (h : ∀ o ∈ others, o ≠ unique) :
    uniqueIdentifierOk unique others = true := by
  simp only [uniqueIdentifierOk, Bool.not_eq_true', Bool.eq_false_iff]
  intro hc
  exact h unique (List.contains_iff.mp hc) rfl

/-- The attribute-specifier-seq appertains to `unique`. -/
def unnamedAttributesAppertainTo : String := "unique"

/-! ### [namespace.alias] -/

/-- [namespace.alias] grammar: `namespace-alias-definition : namespace identifier =
qualified-namespace-specifier ;` or `namespace identifier = splice-specifier ;`. -/
inductive NamespaceAliasDefinition where
  /-- `namespace alias = nested-name-specifier? namespace-name ;` -/
  | qualified (alias : String) (nested : Option String) (target : String)
  /-- `namespace alias = splice-specifier ;` -/
  | splice (alias : String) (splice : String)
  deriving Repr, DecidableEq, Inhabited

/-- [namespace.alias]/2: the splice-specifier shall designate a namespace that
is not the global namespace. -/
def spliceAliasOk (designatesGlobal : Bool) : Bool := !designatesGlobal

theorem spliceAlias_ok : spliceAliasOk false = true := rfl
theorem spliceAlias_global_illFormed : spliceAliasOk true = false := rfl

/-- [namespace.alias]/3: the identifier becomes a namespace-alias. -/
def NamespaceAliasDefinition.aliasName : NamespaceAliasDefinition → String
  | .qualified a _ _ => a
  | .splice a _ => a

/-- [namespace.alias]/4: the underlying entity of the alias is the namespace
denoted by the qualified-namespace-specifier or designated by the
splice-specifier; only namespace names are considered in the lookup. -/
def NamespaceAliasDefinition.underlying : NamespaceAliasDefinition → Option String
  | .qualified _ _ t => some t
  | .splice _ _ => none -- designated by the splice, resolved separately

/-- The example of [namespace.alias]: `namespace Q = Outer::Inner;`. -/
def aliasExample : NamespaceAliasDefinition := .qualified "Q" (some "Outer::") "Inner"

#guard aliasExample.aliasName == "Q"
#guard aliasExample.underlying == some "Inner"
#guard spliceAliasOk false

end CppStd.Declarations.Part04
