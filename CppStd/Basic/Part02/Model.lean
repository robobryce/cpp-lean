import CppStd.Core

/-!
# The model of programs that [basic.lookup] and [basic.link] are stated over

Names, declarations, scopes, namespaces, translation units and class
hierarchies, as clause 6 sees them. Every definition here is vocabulary: the
rules of the unit are stated in the files that import this one.
-/

namespace CppStd.Basic.Part02

/-! ## Names -/

/-- A name as looked up ([basic.pre]/5, [basic.lookup.general]/1). -/
inductive Name where
  /-- An identifier, operator-function-id, literal-operator-id, template-name
  or destructor name: anything whose identity is its spelling. -/
  | ordinary (spelling : String)
  /-- A conversion-function-id `operator U` whose conversion-type-id is not
  dependent ([expr.prim.id.conv]). -/
  | conversion (spelling : String)
  /-- The dependent conversion-function-id of the conversion function template
  with identity `template` ([class.member.lookup]/7). -/
  | dependentConversion (template : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace Name

/-- `ordinary`. -/
def ofString (s : String) : Name := .ordinary s

/-- Whether the name is a conversion-function-id. -/
def isConversionFunctionId : Name → Bool
  | .conversion _ | .dependentConversion _ => true
  | _ => false

/-- Whether the name is a non-dependent conversion-function-id ([class.member.lookup]/7). -/
def isNonDependentConversionFunctionId : Name → Bool
  | .conversion _ => true
  | _ => false

end Name

/-! ## Kinds of declarations -/

/-- What a declaration declares, as far as lookup and linkage care. -/
inductive DeclKind where
  /-- A variable that is not a template. -/
  | variable_
  /-- A function that is not a template. -/
  | function
  /-- A function template. -/
  | functionTemplate
  /-- A class or union, including an injected-class-name ([class.pre]). -/
  | class_
  /-- An enumeration. -/
  | enum
  /-- A typedef-name ([dcl.typedef]). -/
  | typeAlias
  /-- A class template: its specializations are types. -/
  | classTemplate
  /-- A variable template. -/
  | variableTemplate
  /-- An alias template: its specializations are types. -/
  | aliasTemplate
  /-- A concept. -/
  | concept
  /-- A namespace. -/
  | namespace_
  /-- A namespace alias. -/
  | namespaceAlias
  /-- An enumerator. -/
  | enumerator
  /-- A non-static data member. -/
  | member
  /-- A `using-declarator` ([namespace.udecl]). -/
  | usingDeclarator
  /-- Anything else (e.g. a structured binding, a deduction guide). -/
  | other
  deriving Repr, DecidableEq, Inhabited

namespace DeclKind

/-- The declaration denotes a function or function template ([basic.lookup.general]/1). -/
def isFunction : DeclKind → Bool
  | function | functionTemplate => true
  | _ => false

/-- The declaration declares a class or an enumeration ([basic.lookup.general]/4). -/
def isClassOrEnum : DeclKind → Bool
  | class_ | enum => true
  | _ => false

/-- The declaration declares a type: a class, an enumeration or a type alias. -/
def isType : DeclKind → Bool
  | class_ | enum | typeAlias => true
  | _ => false

/-- The declaration declares a type or a template whose specializations are
types ([basic.lookup.general]/1, /4). -/
def isTypeOrTypeTemplate : DeclKind → Bool
  | class_ | enum | typeAlias | classTemplate | aliasTemplate => true
  | _ => false

/-- The declaration declares a type alias (a typedef-name). -/
def isTypeAlias : DeclKind → Bool
  | typeAlias => true
  | _ => false

/-- The declaration declares a template ([basic.link]/4, /11). -/
def isTemplate : DeclKind → Bool
  | functionTemplate | classTemplate | variableTemplate | aliasTemplate | concept => true
  | _ => false

/-- The declaration declares a namespace or a namespace alias. -/
def isNamespace : DeclKind → Bool
  | namespace_ | namespaceAlias => true
  | _ => false

/-- The declaration declares a variable or a variable template ([basic.link]/3). -/
def isVariable : DeclKind → Bool
  | variable_ | variableTemplate => true
  | _ => false

end DeclKind

/-! ## Scopes and namespaces -/

/-- A `using-directive` ([namespace.udir]) as seen by lookup: the namespace it
nominates (by scope id) and the locus of the directive. -/
structure UsingDirective where
  /-- Scope of the nominated namespace. -/
  nominated : Nat
  /-- Program point of the directive's locus. -/
  locus : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Facts about a namespace scope that lookup needs ([namespace.def], [namespace.udir]). -/
structure NamespaceInfo where
  /-- Whether the namespace is an `inline namespace`. -/
  isInline : Bool := false
  /-- Whether the namespace is unnamed. -/
  unnamed : Bool := false
  /-- The `using-directive`s inhabiting this namespace scope. -/
  usingDirectives : List UsingDirective := []
  deriving Repr, DecidableEq, Inhabited

/-- Kinds of scope ([basic.scope.block], [basic.scope.function], [basic.scope.prototype],
[basic.scope.namespace], [basic.scope.class], [basic.scope.temp]). -/
inductive ScopeKind where
  | block
  | function
  | prototype
  | namespace
  | class_
  | templateParam
  deriving Repr, DecidableEq, Inhabited

/-- A scope. Scopes form a tree through `parent`; lookup never needs more. -/
structure Scope where
  id : Nat
  kind : ScopeKind
  /-- The enclosing scope, if any. -/
  parent : Option Nat := none
  /-- The class whose scope this is, for a class scope. -/
  cls : Option Nat := none
  /-- Namespace facts, for a namespace scope. -/
  ns : NamespaceInfo := {}
  deriving Repr, DecidableEq, Inhabited

instance : Inhabited Scope := ⟨{ id := 0, kind := .block }⟩

namespace Scope

/-- Whether the scope is a namespace scope. -/
def isNamespace (s : Scope) : Bool := s.kind == .namespace

/-- Whether the scope is the scope of a class or class template ([class.member.lookup]/1). -/
def isClass (s : Scope) : Bool := s.kind == .class_

/-- Whether the scope is a block scope. -/
def isBlock (s : Scope) : Bool := s.kind == .block

/-- Whether the scope is a function or prototype scope. -/
def isFunction (s : Scope) : Bool := s.kind == .function || s.kind == .prototype

end Scope

/-! ## Declarations -/

/-- Attributes of a declaration that the linkage rules ([basic.link]/3, /4) and
the precedence rule ([basic.lookup.general]/2) depend on. -/
structure LinkAttrs where
  /-- Explicitly declared `static`. -/
  isStatic : Bool := false
  /-- Explicitly declared `extern`. -/
  isExtern : Bool := false
  /-- Declared `inline` or implicitly inline. -/
  isInline : Bool := false
  /-- The declared type is `const` but not `volatile`. -/
  isConstNonVolatile : Bool := false
  /-- The declaration is `export`ed. -/
  isExported : Bool := false
  /-- The declaration appears in a `global-module-fragment`. -/
  inGlobalModuleFragment : Bool := false
  /-- The declaration appears in a `private-module-fragment`. -/
  inPrivateModuleFragment : Bool := false
  /-- A reachable prior declaration of the same entity ([basic.link]/3, /4). -/
  prior : Option Nat := none
  /-- The class of which the declared entity is declared a friend ([class.friend]). -/
  friendOf : Option Nat := none
  /-- The declaration is a definition. -/
  isDefinition : Bool := false
  /-- The declared entity is a data member of an anonymous union ([basic.link]/3). -/
  memberOfAnonymousUnion : Bool := false
  /-- Whether the declaration is a constexpr variable definition ([basic.link]/14). -/
  isConstexprVariableDef : Bool := false
  /-- Whether the declaration is an injected declaration ([expr.const.reflect]). -/
  isInjected : Bool := false
  /-- Whether the declared entity is a type alias or a namespace alias. -/
  isAlias : Bool := false
  /-- Whether the declaration is a name-independent declaration ([basic.scope.scope]). -/
  isNameIndependent : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- What a declaration contains, for the "names an entity" rule ([basic.link]/13). -/
structure NamingInfo where
  /-- Closure types of the `lambda-expression`s the declaration contains. -/
  lambdas : List Nat := []
  /-- Entities represented or designated by the `reflect-expression`s and
  `splice-specifier`s the declaration contains. -/
  reflected : List Nat := []
  /-- Types of the data member descriptions in the characteristic sequence of
  an injected declaration ([expr.const.reflect]). -/
  injectedMemberTypes : List Nat := []
  /-- Non-function entities denoted by `id-expression`s, `type-specifier`s,
  `nested-name-specifier`s, `template-name`s or `concept-name`s the declaration contains. -/
  denoted : List Nat := []
  /-- Functions and function templates named by expressions the declaration
  contains ([basic.def.odr]). -/
  namedFunctions : List Nat := []
  /-- Sets of overloads (their members) referred to by `id-expression`s the
  declaration contains. -/
  overloadSets : List (List Nat) := []
  /-- Entities named in the `function-body` of a non-inline function or
  function template, which the exposure rule ignores ([basic.link]/14). -/
  bodyNames : List Nat := []
  /-- Entities named in the `initializer` of a variable or variable template
  (but not the variable's type), which the exposure rule ignores. -/
  initializerNames : List Nat := []
  /-- Entities named by friend declarations in a class definition, which the
  exposure rule ignores. -/
  friendNames : List Nat := []
  /-- Entities named by references to non-volatile `const` objects or
  references with internal or no linkage initialized with a constant
  expression that is not an odr-use, which the exposure rule ignores. -/
  constRefNames : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- A declaration. -/
structure Decl where
  /-- Identity of the declaration. -/
  id : Nat
  /-- Translation unit containing the declaration. -/
  tu : Nat
  /-- Scope in which the declaration binds its name (its target scope, [basic.scope.scope]). -/
  scope : Nat
  /-- The name the declaration introduces. -/
  name : Name
  /-- The entity declared ([basic.def]/1). -/
  entity : CppStd.EntityId
  /-- What is declared. -/
  kind : DeclKind
  /-- Program point (token index in its translation unit) of the declaration's locus ([basic.scope.pdecl]). -/
  locus : Nat
  /-- For a `using-declarator`: the declarations it names, when its terminal
  name is not dependent ([basic.lookup.general]/3). Empty for every other
  declaration and for a dependent `using-declarator`. -/
  names : List Nat := []
  /-- Linkage attributes. -/
  attrs : LinkAttrs := {}
  /-- What the declaration contains ([basic.link]/13). -/
  naming : NamingInfo := {}
  /-- The declared type of a variable or function, after adjustments
  ([basic.link]/11). -/
  ty : Option CppType := none
  /-- Equivalence class of the `template-head` ([temp.over.link], owned by [temp.over.link]). -/
  templateHead : Option Nat := none
  /-- For a type alias: the entity it denotes ([dcl.typedef]). -/
  aliasOf : Option CppStd.EntityId := none
  deriving Inhabited

instance : Inhabited Decl :=
  ⟨{ id := 0, tu := 0, scope := 0, name := .ordinary "", entity := default, kind := .other, locus := 0 }⟩

namespace Decl

/-- A declaration in translation unit 0 of a fresh entity whose id equals the
declaration's id; the common shape of the declarations in examples. -/
def mkSimple (id scope : Nat) (n : Name) (k : DeclKind) (locus : Nat) : Decl :=
  { id := id, tu := 0, scope := scope, name := n, entity := ⟨id⟩, kind := k, locus := locus }

/-- Whether the declaration is a non-dependent `using-declarator`
([basic.lookup.general]/3): it names declarations. -/
def isUsingDeclarator (d : Decl) : Bool := d.kind == .usingDeclarator

/-- Whether the declaration denotes a function or function template. -/
def isFunction (d : Decl) : Bool := d.kind.isFunction

/-- Whether the declaration declares a class or an enumeration. -/
def isClassOrEnum (d : Decl) : Bool := d.kind.isClassOrEnum

/-- Whether the declaration declares a type or a template whose specializations
are types. -/
def isTypeOrTypeTemplate (d : Decl) : Bool := d.kind.isTypeOrTypeTemplate

/-- Whether the declaration declares a type alias. -/
def isTypeAlias (d : Decl) : Bool := d.kind.isTypeAlias

/-- Whether the declaration declares a template. -/
def isTemplate (d : Decl) : Bool := d.kind.isTemplate

end Decl

/-! ## Translation units, modules and programs -/

/-- A translation unit ([basic.link]/1) as seen by lookup and linkage. -/
structure TranslationUnit where
  id : Nat := 0
  /-- The module the translation unit is attached to; `0` is the global module ([module.unit]). -/
  module : Nat := 0
  /-- Whether the unit is a module interface unit or a module partition ([module.unit]). -/
  isInterface : Bool := false
  /-- Whether the unit is a header unit ([module.import]). -/
  isHeaderUnit : Bool := false
  /-- Translation units imported directly by a `module-import-declaration`. -/
  imports : List Nat := []
  /-- The imported units whose import is `export`ed ([module.reach]). -/
  exportImports : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- An edge of a class hierarchy: a direct base class, virtual or not ([class.derived.general]). -/
structure Edge where
  /-- Whether the base is `virtual`. -/
  virtual : Bool
  /-- The base class. -/
  cls : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The class hierarchy of a program: the direct base classes of each class. -/
structure ClassGraph where
  /-- `(C, bases of C)`. -/
  bases : List (Nat × List Edge) := []
  deriving Repr, DecidableEq, Inhabited

namespace ClassGraph

/-- The direct base classes of `c`. -/
def basesOf (g : ClassGraph) (c : Nat) : List Edge := (g.bases.lookup c).getD []

/-- The classes with a known set of base classes. -/
def classes (g : ClassGraph) : List Nat := g.bases.map (·.1)

end ClassGraph

/-- A program: its scopes, declarations, translation units and class hierarchy. -/
structure Program where
  scopes : List Scope := []
  decls : List Decl := []
  units : List TranslationUnit := []
  graph : ClassGraph := {}
  /-- [module.reach] (owned by [module.reach]): whether a declaration is
  reachable from a program point of the translation unit of the lookup. -/
  reachable : Nat → Decl → Bool := fun _ _ => false
  deriving Inhabited

namespace Program

/-- The scope with the given id. -/
def scope? (p : Program) (s : Nat) : Option Scope := p.scopes.find? (·.id == s)

/-- The scope with the given id, or a block scope if there is none. -/
def scope (p : Program) (s : Nat) : Scope := (p.scope? s).getD { id := s, kind := .block }

/-- The kind of the scope with the given id. -/
def scopeKind (p : Program) (s : Nat) : ScopeKind := (p.scope s).kind

/-- The declaration with the given id. -/
def decl? (p : Program) (d : Nat) : Option Decl := p.decls.find? (·.id == d)

/-- The declaration with the given id, or a dummy. -/
def decl (p : Program) (d : Nat) : Decl := (p.decl? d).getD default

/-- The translation unit with the given id. -/
def unit? (p : Program) (t : Nat) : Option TranslationUnit := p.units.find? (·.id == t)

/-- The translation unit with the given id, or a unit of the global module. -/
def unit (p : Program) (t : Nat) : TranslationUnit := (p.unit? t).getD { id := t }

/-- The declarations whose target scope is `s` and whose name is `n`, in
program order: the candidates a single search in `s` for `n` considers
([basic.lookup.general]/3). -/
def bindingsIn (p : Program) (s : Nat) (n : Name) : List Decl :=
  p.decls.filter fun d => d.scope == s && d.name == n

/-- The declarations whose target scope is `s`, in program order. -/
def declarationsIn (p : Program) (s : Nat) : List Decl :=
  p.decls.filter fun d => d.scope == s

/-- The scopes whose parent is `s`. -/
def childScopes (p : Program) (s : Nat) : List Scope := p.scopes.filter (·.parent == some s)

/-- The namespace scopes directly nested in the namespace scope `s`. -/
def nestedNamespaces (p : Program) (s : Nat) : List Nat :=
  (p.childScopes s).filter (·.isNamespace) |>.map (·.id)

/-- The chain of enclosing scopes of `s`, starting with `s` itself, computed
with `fuel` steps; a chain is never longer than the number of scopes. -/
def scopeChainAux (p : Program) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, s =>
    match (p.scope s).parent with
    | none => [s]
    | some t => s :: p.scopeChainAux fuel t

/-- The chain of enclosing scopes of `s`, starting with `s` itself. -/
def scopeChain (p : Program) (s : Nat) : List Nat :=
  p.scopeChainAux (p.scopes.length + 1) s

/-- Whether scope `u` contains scope `s`: `s` is `u` or nested in it. -/
def scopeContains (p : Program) (u s : Nat) : Bool := (p.scopeChain s).contains u

/-- The module a declaration is attached to ([basic.link]/10). -/
def moduleOf (p : Program) (d : Decl) : Nat := (p.unit d.tu).module

/-- Whether a declaration is attached to a named module ([module.unit]). -/
def attachedToNamedModule (p : Program) (d : Decl) : Bool := p.moduleOf d ≠ 0

/-- Whether the declaration `d` inhabits a class scope. -/
def inhabitsClassScope (p : Program) (d : Decl) : Bool := (p.scope d.scope).isClass

/-- Whether the declaration inhabits a namespace scope. -/
def inhabitsNamespaceScope (p : Program) (d : Decl) : Bool := (p.scope d.scope).isNamespace

/-- Whether the declaration inhabits a block scope. -/
def inhabitsBlockScope (p : Program) (d : Decl) : Bool := (p.scope d.scope).isBlock

/-- Whether the declaration inhabits a function (or prototype) scope. -/
def inhabitsFunctionScope (p : Program) (d : Decl) : Bool := (p.scope d.scope).isFunction

end Program

end CppStd.Basic.Part02
