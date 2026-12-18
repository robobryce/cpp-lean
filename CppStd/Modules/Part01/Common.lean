import CppStd.Core
import CppStd.Grammar
import CppStd.Lex.Token

/-!
# Shared model for [module]

Identifiers, module names, module declarations, the declarations a translation
unit consists of, translation units, programs and the points within them.
Everything else in `CppStd.Modules.Part01` is phrased in these terms.
-/

namespace CppStd.Modules.Part01

/-! ## Identifiers and module names -/

/-- A plain identifier as used in module names ([lex.name]): nonempty, starts
with a non-digit, continues with digits or non-digits and is not a keyword.
(Identifiers with universal-character-names are not modelled; the keywords
`module`, `import` and `export` are not in [lex.key] and pass this test.) -/
def isPlainIdentifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => CppStd.Lex.isNondigit c &&
      cs.all (fun c => CppStd.Lex.isNondigit c || CppStd.Lex.isDigit c) &&
      !CppStd.Lex.keywords.contains s

theorem isPlainIdentifier_spec (s : String) : isPlainIdentifier s = true ↔
    (∃ c cs, s.toList = c :: cs ∧ CppStd.Lex.isNondigit c ∧
      cs.all (fun c => CppStd.Lex.isNondigit c || CppStd.Lex.isDigit c) = true) ∧
      CppStd.Lex.keywords.contains s = false := by
  unfold isPlainIdentifier
  cases s.toList with
  | nil => simp
  | cons c cs =>
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨c, cs, rfl, h1, h2⟩, h3⟩
    · rintro ⟨⟨c', cs', hcc, h1, h2⟩, h3⟩
      injection hcc with e1 e2; subst e1; subst e2; exact ⟨⟨h1, h2⟩, h3⟩

#guard isPlainIdentifier "A"
#guard isPlainIdentifier "std"
#guard isPlainIdentifier "std2"
#guard !isPlainIdentifier ""
#guard !isPlainIdentifier "1a"
#guard !isPlainIdentifier "int"
#guard isPlainIdentifier "module"
#guard isPlainIdentifier "import"

/-- `module-name` and `module-partition` ([module.unit]):
`opt(module-name-qualifier) identifier`, i.e. a dotted sequence ending in an
identifier. -/
structure ModuleName where
  /-- The `module-name-qualifier`: identifiers followed by `.`, in order. -/
  qualifier : List String := []
  /-- The final `identifier`. -/
  ident : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- `export-keyword`. -/
structure ExportKeyword where
  deriving Repr, DecidableEq, Inhabited

/-- `module-keyword`. -/
structure ModuleKeyword where
  deriving Repr, DecidableEq, Inhabited

/-- One attribute of an `attribute-specifier-seq` ([dcl.attr]), by name. -/
structure Attribute where
  name : String := ""
  /-- The declaration the attribute appertains to ([dcl.attr.grammar]/1). -/
  appertainsTo : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace ModuleName

/-- The identifiers of the name, outermost first. -/
def parts (m : ModuleName) : List String := m.qualifier ++ [m.ident]

/-- Dotted spelling. -/
def toString (m : ModuleName) : String := ".".intercalate m.parts

/-- Every part is an identifier. -/
def isWellFormed (m : ModuleName) : Bool :=
  m.qualifier.all isPlainIdentifier && isPlainIdentifier m.ident

/-- [module.unit]/1: the identifiers `module` and `import` shall not appear as
`identifier`s in a module-name or module-partition. -/
def usesModuleKeywords (m : ModuleName) : Bool :=
  m.parts.any (fun s => s == "module" || s == "import")

/-- True iff the string is `std` followed by zero or more digits. -/
def isStdFollowedByDigits (s : String) : Bool :=
  s.startsWith "std" && (s.toList.drop 3).all CppStd.Lex.isDigit

/-- True iff `s` is a reserved identifier ([lex.name]/3). -/
def isReservedIdentifier (s : String) : Bool :=
  CppStd.Lex.isReservedAnyUse s || CppStd.Lex.isReservedGlobal s

/-- [module.unit]/1: a module-name is reserved if it begins with an identifier
consisting of `std` followed by zero or more digits, or contains a reserved
identifier ([lex.name]/3). -/
def isReserved (m : ModuleName) : Bool :=
  m.parts.head?.any isStdFollowedByDigits || m.parts.any isReservedIdentifier

/-- True iff some identifier of the name is a reserved identifier. -/
def hasReservedIdentifier (m : ModuleName) : Bool := m.parts.any isReservedIdentifier

/-- [module.unit]/1: for whom a reserved module name is reserved. -/
inductive Reservation where
  /-- Some identifier of the name is a reserved identifier: reserved for use
  by C++ implementations. -/
  | implementation
  /-- Reserved for future standardization. -/
  | futureStandardization
  deriving Repr, DecidableEq, Inhabited

/-- The kind of reservation of a module name; `none` if the name is not
reserved. -/
def reservation (m : ModuleName) : Option Reservation :=
  if !m.isReserved then none
  else if m.hasReservedIdentifier then some .implementation else some .futureStandardization

theorem reservation_future (m : ModuleName) :
    m.reservation = some .futureStandardization ↔
      m.isReserved = true ∧ m.hasReservedIdentifier = false := by
  unfold reservation hasReservedIdentifier
  split <;> simp_all

theorem reservation_impl (m : ModuleName) :
    m.reservation = some .implementation ↔
      m.isReserved = true ∧ m.hasReservedIdentifier = true := by
  unfold reservation hasReservedIdentifier
  split <;> simp_all

/-- A name reserved for future standardization begins with `std` followed by
digits and contains no reserved identifier. -/
theorem futureStandardization_std (m : ModuleName)
    (h : m.reservation = some .futureStandardization) :
    m.parts.head?.any isStdFollowedByDigits = true := by
  have h1 := (reservation_future m).1 h
  unfold isReserved at h1
  rw [Bool.or_eq_true] at h1
  have h1b := h1.2
  rcases h1 with h2 | h2
  · exact h2
  · rw [show m.hasReservedIdentifier = m.parts.any isReservedIdentifier from rfl, h2] at h1b
    simp at h1b

/-- Nothing reserved for implementations is reserved for standardization only. -/
theorem implementation_not_future (m : ModuleName)
    (h : m.reservation = some .implementation) :
    m.reservation ≠ some .futureStandardization := by
  have := (reservation_impl m).1 h
  intro h'; have h2 := (reservation_future m).1 h'
  rw [h2.2] at this; simp at this

#guard ({} : ModuleName).toString = ""
#guard ({ qualifier := ["A"], ident := "B" } : ModuleName).toString = "A.B"
#guard ({ qualifier := ["A"], ident := "B" } : ModuleName).isWellFormed
#guard !({ ident := "1" } : ModuleName).isWellFormed
#guard ({ ident := "std" } : ModuleName).isReserved
#guard ({ qualifier := ["std", "x"], ident := "y" } : ModuleName).isReserved
#guard ({ ident := "__x" } : ModuleName).isReserved
#guard ({ ident := "mine" } : ModuleName).reservation = none
#guard ({ ident := "std20" } : ModuleName).reservation = some .futureStandardization
#guard ({ ident := "_Impl" } : ModuleName).reservation = some .implementation
#guard ({ qualifier := ["std"], ident := "_x" } : ModuleName).reservation = some .implementation

end ModuleName

/-- `module-declaration` ([module.unit]):
`opt(export-keyword) module-keyword module-name opt(module-partition)
opt(attribute-specifier-seq) ;`. -/
structure ModuleDeclaration where
  /-- Whether the declaration starts with `export-keyword`. -/
  hasExport : Bool := false
  name : ModuleName := {}
  /-- The `module-partition`, if any: `: opt(module-name-qualifier) identifier`. -/
  partition : Option ModuleName := none
  /-- The optional `attribute-specifier-seq`, which appertains to the
  module-declaration ([module.unit]/1). -/
  attrs : List Attribute := []
  deriving Repr, DecidableEq, Inhabited

/-- The `module-name-qualifier` of `module-partition` is absent here since
partitions of a module share the module's name; the partition's name is
stored as is. -/
def ModuleDeclaration.partitionName (d : ModuleDeclaration) : Option ModuleName := d.partition

/-- [module.unit]/1: the attribute-specifier-seq appertains to the
module-declaration (whose identity is given). -/
def ModuleDeclaration.attrAppertains (d : ModuleDeclaration) (declId : Nat) : Bool :=
  d.attrs.all fun a => a.appertainsTo == declId

/-! ## Declarations -/

/-- How the `declarator-id` of a friend declaration is formed ([dcl.decl]). -/
inductive DeclIdKind where
  /-- An unqualified `id-expression`. -/
  | plain
  /-- A `qualified-id`. -/
  | qualifiedId
  /-- A `template-id`. -/
  | templateId
  deriving Repr, DecidableEq, Inhabited

/-- How a friend declaration nominates its friend ([module.unit]/6). -/
inductive FriendNomination where
  /-- Nominates a function with a declarator-id of the given kind. -/
  | function (declaratorId : DeclIdKind)
  /-- Nominates a class with an elaborated-type-specifier having neither a
  nested-name-specifier nor a simple-template-id. -/
  | classBareElaborated
  /-- Nominates a class in any other way. -/
  | classOther
  deriving Repr, DecidableEq, Inhabited

/-- True iff the nomination makes a non-dependent friend declaration attached
to the friend's module ([module.unit]/6, first bullet). -/
def FriendNomination.attachesToFriend (n : FriendNomination) : Bool :=
  match n with
  | .function .plain => false
  | .function _ => true
  | .classBareElaborated => false
  | .classOther => true

/-- Entities named by a `using-declaration` ([namespace.udecl]), as far as
[module.interface]/5 is concerned. -/
inductive UsingTarget where
  /-- A type alias. -/
  | typeAlias
  /-- An entity introduced with a name of the given linkage. -/
  | entity (introducedLinkage : Linkage)
  deriving Repr, DecidableEq, Inhabited

/-- The category of a declaration that [module.unit] and [module.interface]
distinguish. -/
inductive DeclCategory where
  /-- Any declaration not named below (function, variable, class, ...). -/
  | other
  /-- A friend declaration, dependent or not, nominating as described. -/
  | friend (dependent : Bool) (nomination : FriendNomination)
  /-- A namespace-definition; `none` is an unnamed namespace. -/
  | namespace (name : Option String) (nameLinkage : Linkage)
  /-- A type alias (`alias-declaration` or `typedef`). -/
  | typeAlias
  /-- A `namespace-alias-definition`. -/
  | namespaceAlias
  /-- A `using-declaration` naming the given entities. -/
  | usingDeclaration (targets : List UsingTarget)
  deriving Repr, DecidableEq, Inhabited

/-- A declaration contained in a namespace-definition, as far as the rules
of [module.interface]/2 need to know. -/
structure NestedDecl where
  /-- Declared directly within an `export-declaration`. -/
  withinExport : Bool := false
  /-- Inhabits a namespace scope. -/
  inNamespaceScope : Bool := true
  /-- Introduces at least one name. -/
  introducesName : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- A declaration with the properties the rules of [module] refer to. -/
structure Declaration where
  /-- Identity within a program. -/
  id : Nat := 0
  category : DeclCategory := .other
  /-- Linkage of the introduced name, if the declaration introduces a name
  ([basic.link]). -/
  nameLinkage : Option Linkage := none
  /-- The declaration is a definition ([basic.def]). -/
  isDefinition : Bool := false
  /-- Declares an inline function or variable ([dcl.inline]). -/
  isInline : Bool := false
  /-- Declares a partial specialization ([temp.decls.general]). -/
  isPartialSpecialization : Bool := false
  /-- Appears within a linkage-specification ([dcl.link]). -/
  inLinkageSpecification : Bool := false
  /-- Declares a function or function template. -/
  isFunctionOrTemplate : Bool := false
  /-- Declares a function or variable ([module.global.frag]/2: a declaration
  can appear within a lambda-expression in the initializer of a variable). -/
  isFunctionOrVariable : Bool := false
  /-- Identity of the `id` of the function or variable declaration within
  which this declaration appears, if any. -/
  declaredWithin : Option Nat := none
  /-- Name of the namespace of which the declared entity is a member, if any. -/
  memberOfNamespace : Option String := none
  /-- Class or class template the declaration declares. -/
  declaresClass : Option EntityId := none
  /-- Class or class template of which the declared entity is a member or
  friend. -/
  memberOrFriendOf : Option EntityId := none
  /-- Enumeration the declaration declares. -/
  declaresEnum : Option EntityId := none
  /-- Enumeration of which the declaration declares an enumerator. -/
  enumeratorOf : Option EntityId := none
  /-- Template the declaration declares. -/
  declaresTemplate : Option EntityId := none
  /-- Template of which the declaration is a partial or explicit
  specialization or an implicit or explicit instantiation. -/
  specializesOrInstantiates : Option EntityId := none
  /-- Class template for which the declaration is a deduction guide. -/
  guideFor : Option EntityId := none
  /-- Class or enumeration type for which the declaration introduces a
  typedef name for linkage purposes ([basic.link]). -/
  typedefFor : Option EntityId := none
  /-- Declarations contained in the namespace-definition ([namespace.def]),
  transitively, with the properties [module.interface]/2 needs. -/
  members : List NestedDecl := []
  /-- Declared directly within an `export-declaration` ([module.interface]/2):
  the `name-declaration` of the export-declaration, or a declaration of its
  `declaration-seq`. Members of a namespace-definition within the block are
  not "declared within" it for this purpose ([module.interface]/8). -/
  withinExport : Bool := false
  /-- Inhabits a namespace scope ([basic.scope.namespace]). -/
  inNamespaceScope : Bool := true
  /-- Is a `module-import-declaration` ([module.import]); such a declaration
  is not a `Declaration` otherwise, this flag serves the rules that inspect
  declaration-seqs, e.g. [module.interface]/1. -/
  isModuleImport : Bool := false
  /-- Appears directly or indirectly within an unnamed namespace
  ([namespace.def]). -/
  inUnnamedNamespace : Bool := false
  /-- The entity this declaration declares, if any ([module.global.frag]/2:
  two declarations "declare the same entity" when these are equal). -/
  declaresEntity : Option EntityId := none
  /-- [module.global.frag]/2: entities other than functions and function
  templates named by an `id-expression`, `namespace-name`, `type-name`,
  `template-name` or `concept-name` of this declaration. -/
  names : List EntityId := []
  /-- Functions and function templates named by an expression
  ([basic.def.odr]) of this declaration. -/
  namesFunction : List EntityId := []
  /-- Declarations found by name lookup for an expression synthesized from a
  dependent call of this declaration ([module.global.frag]/2). -/
  dependentCallTargets : List EntityId := []
  /-- Functions in an overload set whose address is taken by this declaration
  with a dependent target type ([module.global.frag]/2]). -/
  addressOfOverloadSet : List EntityId := []
  /-- Entities that name declarations only once the unspecified replacements
  of [module.global.frag]/2 (aliases, alias templates, `decltype`,
  constant evaluation, splices) are performed. -/
  namesAfterReplacement : List EntityId := []
  /-- Functions and function templates named by an expression only once the
  unspecified replacements of [module.global.frag]/2 are performed. -/
  namesFunctionAfterReplacement : List EntityId := []
  /-- Inhabits a block scope ([basic.scope.block]). -/
  inBlockScope : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace Declaration

/-- The entity a declaration declares. -/
def entity (d : Declaration) : Option EntityId := d.declaresEntity

/-- The declaration introduces a name. -/
def introducesName (d : Declaration) : Bool := d.nameLinkage.isSome

/-- A `namespace-definition`. -/
def isNamespaceDefinition (d : Declaration) : Bool :=
  match d.category with | .namespace _ _ => true | _ => false

/-- Whether the declaration declares a namespace named `N`. -/
def declaresNamespace (d : Declaration) (n : String) : Bool :=
  match d.category with | .namespace (some m) _ => m == n | _ => false

/-- The name of the declared namespace, if named. -/
def namespaceName (d : Declaration) : Option String :=
  match d.category with | .namespace n _ => n | _ => none

/-- Declares a class or class template `C`. -/
def declaresClassC (d : Declaration) (c : EntityId) : Bool := d.declaresClass == some c

/-- Declares an enumeration `E`. -/
def declaresEnumE (d : Declaration) (e : EntityId) : Bool := d.declaresEnum == some e

/-- Targets of a `using-declaration` ([namespace.udecl]). -/
def usingTargets (d : Declaration) : List UsingTarget :=
  match d.category with | .usingDeclaration ts => ts | _ => []

/-- A type alias, namespace or namespace alias ([module.interface]/6). -/
def isAliasOrNamespace (d : Declaration) : Bool :=
  match d.category with | .typeAlias | .namespaceAlias | .namespace _ _ => true | _ => false

end Declaration

/-! ## Import declarations -/

/-- What a `module-import-declaration` names ([module.import]). -/
inductive ImportTarget where
  /-- A `module-name`. -/
  | module_ (m : ModuleName)
  /-- A `module-partition` (`: opt(module-name-qualifier) identifier`). -/
  | partition (p : ModuleName)
  /-- A `header-name`. -/
  | header (h : String)
  deriving Repr, DecidableEq, Inhabited

/-- `module-import-declaration` ([module.import]):
`import-keyword module-name | module-partition | header-name
opt(attribute-specifier-seq) ;`. The optional attribute-specifier-seq
appertains to the module-import-declaration ([module.import]/1). -/
structure ModuleImport where
  target : ImportTarget := .module_ {}
  /-- The attribute-specifier-seq, which appertains to this declaration. -/
  attrs : List Attribute := []
  /-- Whether the import is exported, i.e. it is the
  `export-keyword module-import-declaration` form of an `export-declaration`
  ([module.interface]). -/
  hasExport : Bool := false
  /-- Inhabits the global namespace scope ([module.import]/1). -/
  inGlobalNamespaceScope : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- [module.import]/1: the attribute-specifier-seq appertains to the
module-import-declaration with the given identity. -/
def ModuleImport.attrAppertains (i : ModuleImport) (declId : Nat) : Bool :=
  i.attrs.all fun a => a.appertainsTo == declId

/-! ## Translation units -/

/-- Region of a translation unit a declaration can appear in. -/
inductive Region where
  /-- `global-module-fragment` ([module.global.frag]). -/
  | globalModuleFragment
  /-- Module unit purview ([module.unit]/5). -/
  | purview
  /-- `private-module-fragment` ([module.private.frag]). -/
  | privateModuleFragment
  deriving Repr, DecidableEq, Inhabited

/-- An item of a translation unit in source order. -/
inductive Item where
  /-- The `module-declaration`. -/
  | moduleDeclaration (d : ModuleDeclaration)
  /-- A declaration in the given region. -/
  | declaration (d : Declaration) (region : Region)
  deriving Repr, DecidableEq, Inhabited

/-- A translation unit ([lex.phases]): a sequence of declarations, possibly
with a module-declaration, a global module fragment and a private module
fragment. -/
structure TranslationUnit where
  /-- Identity within a program. -/
  id : Nat := 0
  /-- `global-module-fragment`, if present. -/
  gmf : Option (List Declaration) := none
  /-- `module-declaration`, if this is a module unit. -/
  moduleDecl : Option ModuleDeclaration := none
  /-- `declaration-seq` following the module-declaration, after the import
  declarations (the whole declaration-seq of a non-module translation unit,
  imports included; see [module.import]/1). -/
  decls : List Declaration := []
  /-- `private-module-fragment`, if present. -/
  priv : Option (List Declaration) := none
  /-- `header-name` of the header this unit was synthesized from, if it is
  a header unit ([module.import]/5). -/
  header : Option String := none
  /-- `module-import-declaration`s ([module.import]) and `export-declaration`s
  exporting one, in source order at the start of the declaration-seq
  following the module-declaration. -/
  imports : List ModuleImport := []
  /-- Import declarations of the private module fragment, in order. -/
  privateImports : List ModuleImport := []
  deriving Repr, DecidableEq, Inhabited

namespace TranslationUnit

/-- A module unit: a translation unit containing a module-declaration
([module.unit]/1). -/
def isModuleUnit (u : TranslationUnit) : Bool := u.moduleDecl.isSome

/-- A module interface unit: a module unit whose module-declaration starts
with `export-keyword` ([module.unit]/2). -/
def isModuleInterfaceUnit (u : TranslationUnit) : Bool :=
  u.moduleDecl.any (·.hasExport)

/-- A module implementation unit: any module unit that is not a module
interface unit ([module.unit]/2). -/
def isModuleImplementationUnit (u : TranslationUnit) : Bool :=
  u.isModuleUnit && !u.isModuleInterfaceUnit

/-- A module partition: a module unit whose module-declaration contains a
module-partition ([module.unit]/3). -/
def isModulePartition (u : TranslationUnit) : Bool :=
  u.moduleDecl.any (·.partition.isSome)

/-- The primary module interface unit of a module: the module interface unit
with no module-partition ([module.unit]/2). -/
def isPrimaryModuleInterfaceUnit (u : TranslationUnit) : Bool :=
  u.isModuleInterfaceUnit && !u.isModulePartition

/-- The `module-name` of a module unit. -/
def moduleName (u : TranslationUnit) : Option ModuleName := u.moduleDecl.map (·.name)

/-- The module-partition of a module unit. -/
def partition (u : TranslationUnit) : Option ModuleName := u.moduleDecl.bind (·.partition)

/-- A header unit ([module.import]/5): synthesized from a header, so it has no
module-declaration, no fragments. -/
def isHeaderUnit (u : TranslationUnit) : Bool := u.header.isSome

/-- Shape of a well-formed translation unit: a global module fragment or a
private module fragment occur only in a module unit ([module.global.frag]/1,
[module.private.frag]/1); a header unit has neither. -/
def wellFormed (u : TranslationUnit) : Bool :=
  (u.gmf.isNone || u.isModuleUnit) && (u.priv.isNone || u.isModuleUnit) &&
  (u.header.isNone || (!u.isModuleUnit && u.gmf.isNone && u.priv.isNone))

/-- The `header-name` a header unit was synthesized from. -/
def headerName (u : TranslationUnit) : Option String := u.header

/-- Items in source order: global module fragment, module-declaration,
purview (imports first, then declarations), private module fragment. -/
def items (u : TranslationUnit) : List Item :=
  (u.gmf.getD []).map (Item.declaration · .globalModuleFragment) ++
  (u.moduleDecl.toList.map Item.moduleDeclaration) ++
  u.decls.map (Item.declaration · .purview) ++
  (u.priv.getD []).map (Item.declaration · .privateModuleFragment)

/-- The module unit purview ([module.unit]/5): the sequence of tokens from
the module-declaration to the end of the translation unit, as items. -/
def purview (u : TranslationUnit) : List Item :=
  (u.moduleDecl.toList.map Item.moduleDeclaration) ++
  u.decls.map (Item.declaration · .purview) ++
  (u.priv.getD []).map (Item.declaration · .privateModuleFragment)

/-- All declarations of the unit in source order. -/
def allDeclarations (u : TranslationUnit) : List Declaration :=
  (u.gmf.getD []) ++ u.decls ++ (u.priv.getD [])

/-- Declarations in the given region. -/
def declarationsIn (u : TranslationUnit) (r : Region) : List Declaration :=
  (u.items.filter (fun i => match i with | .declaration _ r' => r' == r | _ => false)).map
    (fun i => match i with | .declaration d _ => d | _ => default)

/-- Declarations of the global module fragment. -/
def gmfDecls (u : TranslationUnit) : List Declaration := u.gmf.getD []

/-- Declarations of the private module fragment. -/
def privateDecls (u : TranslationUnit) : List Declaration := u.priv.getD []

/-- Whether the declaration `d` appears in the unit. -/
def containsDecl (u : TranslationUnit) (d : Declaration) : Bool := u.allDeclarations.contains d

theorem items_eq (u : TranslationUnit) :
    u.items = u.gmfDecls.map (Item.declaration · .globalModuleFragment) ++ u.purview := by
  simp only [items, purview, gmfDecls, Option.getD]
  cases u.gmf <;> simp

/-- [module.unit]/5: in a module unit, the purview is the tail of the unit's
items after the global module fragment. -/
theorem items_purview_moduleUnit (u : TranslationUnit) (_h : u.isModuleUnit = true) :
    u.items.drop (u.gmfDecls.length) = u.purview := by
  cases hg : u.gmf with
  | none => simp [items_eq, gmfDecls]
  | some l =>
    rw [items_eq]
    simp only [gmfDecls, hg, Option.getD_some, List.drop_append]
    simp only [List.length_map, Nat.sub_self, List.drop_zero]
    have : (List.map (fun x => Item.declaration x Region.globalModuleFragment) l).drop l.length = [] := by
      simp
    rw [this, List.nil_append]

end TranslationUnit

/-- A program: its translation units. -/
abbrev Program := List TranslationUnit

namespace Program

/-- The translation unit with the given id, if any. -/
def find? (p : Program) (i : Nat) : Option TranslationUnit :=
  List.find? (fun u : TranslationUnit => u.id == i) p

/-- Module units whose module-name is `m`: the named module `m`
([module.unit]/1). -/
def namedModule (p : Program) (m : ModuleName) : List TranslationUnit :=
  p.filter fun u => u.isModuleUnit && u.moduleName == some m

/-- All module units of the program. -/
def moduleUnits (p : Program) : List TranslationUnit := p.filter (·.isModuleUnit)

end Program

/-! ## Points -/

/-- A point within the program ([module.reach], [module.context]): a position
in a translation unit, or a synthesized point associated with an injected
declaration ([module.reach]/3). -/
structure Point where
  /-- Translation unit containing the point. -/
  tu : Nat := 0
  /-- Index into the unit's items ([TranslationUnit.items]): the point is
  before the item at this index; the index `items.length` is the end of the
  purview, before a private module fragment, if any; indices beyond that are
  in the private module fragment or the end of the unit. -/
  pos : Nat := 0
  /-- A synthesized point is associated with the injected declaration with
  this `id` ([basic.splice], [module.reach]/3). -/
  injected : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- A non-synthesized point. -/
def Point.isOrdinary (P : Point) : Bool := P.injected.isNone

end CppStd.Modules.Part01
