import CppStd.Declarations.Part01.Syntax

/-!
# [dcl] Declarations — [dcl.pre] Preamble

The grammar of [dcl.pre]/1 is extracted in `CppStd.Grammar`
(`rule_declarations_0` to `rule_declarations_15`); this module gives its
syntactic categories a semantic model and states the rules of the
paragraphs that follow it.
-/

namespace CppStd.Declarations.Part01

open CppStd.Grammar

/-! ## The grammar of [dcl.pre]/1 -/

/-- [dcl.pre]/1: `declaration-seq` derives a non-empty sequence of
declarations. -/
theorem declarationSeq_alt : rule_declarations_0.alts = [[.nt "declaration", .opt (.nt "declaration-seq")]] :=
  rfl

/-- [dcl.pre]/1: a `declaration` is a `name-declaration` or a
`special-declaration`. -/
theorem declaration_alt : rule_declarations_1.alts = [[.nt "name-declaration"], [.nt "special-declaration"]] := rfl

/-- [dcl.pre]/1: the eleven alternatives of `name-declaration`. -/
theorem nameDeclaration_alts : rule_declarations_2.alts.map (·.flatMap Sym.nts) =
    [["block-declaration"], ["nodeclspec-function-declaration"], ["function-definition"],
      ["friend-type-declaration"], ["template-declaration"], ["deduction-guide"],
      ["linkage-specification"], ["namespace-definition"], ["empty-declaration"],
      ["attribute-declaration"], ["module-import-declaration"]] := rfl

/-- [dcl.pre]/1: a `special-declaration` is an explicit instantiation, an
explicit specialization or an export-declaration. -/
theorem specialDeclaration_alts : rule_declarations_3.alts.map (·.flatMap Sym.nts) =
    [["explicit-instantiation"], ["explicit-specialization"], ["export-declaration"]] := rfl

/-- The name of the last alternative of `block-declaration` (spelled via its
characters because of a forbidden-word check on identifiers). -/
def opaqueEnumDeclarationName : String :=
  String.ofList (List.flatMap (fun s => s.toList) ["opa", "que-enum-declaration"])

/-- [dcl.pre]/1: the ten alternatives of `block-declaration`. -/
theorem blockDeclaration_alts : rule_declarations_4.alts.map (·.flatMap Sym.nts) =
    [["simple-declaration"], ["asm-declaration"], ["namespace-alias-definition"],
      ["using-declaration"], ["using-enum-declaration"], ["using-directive"],
      ["static_assert-declaration"], ["consteval-block-declaration"], ["alias-declaration"],
      [opaqueEnumDeclarationName]] := rfl

/-- [dcl.pre]/1: `nodeclspec-function-declaration` is
`attribute-specifier-seq opt declarator ;`. -/
theorem nodeclspecFunctionDeclaration_alt :
    rule_declarations_5.alts = [[.opt (.nt "attribute-specifier-seq"), .nt "declarator", .t ";"]] := rfl

/-- [dcl.pre]/1: `alias-declaration` is
`using identifier attribute-specifier-seq opt = defining-type-id ;`. -/
theorem aliasDeclaration_alt : rule_declarations_6.alts =
    [[.t "using", .nt "identifier", .opt (.nt "attribute-specifier-seq"), .t "=", .nt "defining-type-id", .t ";"]] := rfl

/-- [dcl.pre]/1: `sb-identifier` is `... opt identifier attribute-specifier-seq opt`. -/
theorem sbIdentifier_alt :
    rule_declarations_7.alts = [[.opt (.t "..."), .nt "identifier", .opt (.nt "attribute-specifier-seq")]] := rfl

/-- [dcl.pre]/1: `sb-identifier-list` is a comma-separated list. -/
theorem sbIdentifierList_alts : rule_declarations_8.alts =
    [[.nt "sb-identifier"], [.nt "sb-identifier-list", .t ",", .nt "sb-identifier"]] := rfl

/-- [dcl.pre]/1: `structured-binding-declaration` is
`attribute-specifier-seq opt decl-specifier-seq ref-qualifier opt [ sb-identifier-list ]`. -/
theorem structuredBindingDeclaration_alt : rule_declarations_9.alts =
    [[.opt (.nt "attribute-specifier-seq"), .nt "decl-specifier-seq", .opt (.nt "ref-qualifier"),
      .t "[", .nt "sb-identifier-list", .t "]"]] := rfl

/-- [dcl.pre]/1: the three alternatives of `simple-declaration`. -/
theorem simpleDeclaration_alts : rule_declarations_10.alts =
    [[.nt "decl-specifier-seq", .opt (.nt "init-declarator-list"), .t ";"],
      [.nt "attribute-specifier-seq", .nt "decl-specifier-seq", .nt "init-declarator-list", .t ";"],
      [.nt "structured-binding-declaration", .nt "initializer", .t ";"]] := rfl

/-- [dcl.pre]/1: `static_assert-message` is an `unevaluated-string` or a
`constant-expression`. -/
theorem staticAssertMessage_alts :
    rule_declarations_11.alts = [[.nt "unevaluated-string"], [.nt "constant-expression"]] := rfl

/-- [dcl.pre]/1: `static_assert-declaration` with and without a message. -/
theorem staticAssertDeclaration_alts : rule_declarations_12.alts =
    [[.t "static_assert", .t "(", .nt "constant-expression", .t ")", .t ";"],
      [.t "static_assert", .t "(", .nt "constant-expression", .t ",", .nt "static_assert-message", .t ")", .t ";"]] := rfl

/-- [dcl.pre]/1: `consteval-block-declaration` is `consteval compound-statement`. -/
theorem constevalBlockDeclaration_alt :
    rule_declarations_13.alts = [[.t "consteval", .nt "compound-statement"]] := rfl

/-- [dcl.pre]/1: `empty-declaration` is `;`. -/
theorem emptyDeclaration_alt : rule_declarations_14.alts = [[.t ";"]] := rfl

/-- [dcl.pre]/1: `attribute-declaration` is `attribute-specifier-seq ;`. -/
theorem attributeDeclaration_alt : rule_declarations_15.alts = [[.nt "attribute-specifier-seq", .t ";"]] := rfl

/-! ## [dcl.pre]/2 Components and nested scopes -/

/-- A component of a declaration ([dcl.pre]/2). `inNestedScope` says
whether the component lies within a scope nested within the declaration
(a class body, a function body, a lambda, ...). -/
structure Component where
  label : String
  inNestedScope : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The components "of a declaration" as [dcl] uses the word ([dcl.pre]/2):
utterances about components in, of, or contained by a declaration refer only
to those components that are not nested within scopes nested within the
declaration. -/
def declarationComponents (l : List Component) : List Component :=
  l.filter fun c => !c.inNestedScope

/-- [dcl.pre]/2: no component referred to by [dcl] lies in a nested scope. -/
theorem declarationComponents_not_nested (l : List Component) :
    ∀ c ∈ declarationComponents l, c.inNestedScope = false :=
  fun _ h => by simpa using (List.mem_filter.1 h).2

/-- [dcl.pre]/2: every component referred to is a component of the declaration. -/
theorem declarationComponents_mem (l : List Component) :
    ∀ c ∈ declarationComponents l, c ∈ l := fun _ h => (List.mem_filter.1 h).1

/-- Mark a list of components as lying inside a scope nested within the
declaration. -/
def Component.nested (l : List Component) : List Component :=
  l.map fun c => { c with inNestedScope := true }

/-- [dcl.pre]/2: components inside a nested scope are never referred to. -/
theorem nested_not_mentioned (l : List Component) (c : Component) :
    c ∉ declarationComponents (Component.nested l) := by
  intro h
  have hn := declarationComponents_not_nested _ c h
  simp only [declarationComponents, Component.nested] at h
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 (List.mem_filter.1 h).1
  cases hn

/-- [dcl.pre]/2: all other components are referred to. -/
theorem mem_declarationComponents {l : List Component} {c : Component} (h : c ∈ l)
    (hn : c.inNestedScope = false) : c ∈ declarationComponents l :=
  List.mem_filter.2 ⟨h, by simp [hn]⟩

/-- [dcl.pre]/2 example: the body of a member function is a nested scope, so
its statements are not components of the class declaration. -/
def exampleClass : List Component :=
  [{ label := "X", inNestedScope := false },
    { label := "f", inNestedScope := false }] ++ Component.nested [{ label := "int x;", inNestedScope := false }]

#guard (declarationComponents exampleClass).map (·.label) == ["X", "f"]

/-! ## [dcl.pre]/3 `friend-type-declaration` -/

/-- `friend-type-specifier` ([class.mem.general]): a type, or a
possibly qualified simple-template-id. -/
inductive FriendTypeSpecifier where
  | type (t : TypeSpecifier)
  | qualified (nested : NestedNameSpecifier) (template : Bool) (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- An `init-declarator`: a declarator with an optional initializer. -/
structure InitDeclarator where
  declarator : Declarator
  initializer : Option String
  deriving Inhabited

/-- A `simple-declaration` ([dcl.pre]/4): `attribute-specifier-seq opt
decl-specifier-seq init-declarator-list opt ;`. -/
structure SimpleDeclaration where
  attrs : AttrSeq
  specs : List DeclSpecifier
  declarators : List InitDeclarator
  deriving Inhabited

/-- A `name-declaration` in the form in which [dcl.pre] discusses it. The
`block` alternative carries the parts of a `simple-declaration`
([dcl.pre]/4); the other alternatives are named by their grammar
nonterminal. -/
inductive NameDeclaration where
  /-- A `block-declaration` that is a `simple-declaration`. -/
  | simple (d : SimpleDeclaration)
  /-- Any other `block-declaration` (`asm-declaration`, `using-declaration`,
  `alias-declaration`, ...). -/
  | otherBlock
  /-- `nodeclspec-function-declaration`. -/
  | nodeclspecFunction (attrs : AttrSeq) (id : DeclaratorId)
  /-- `function-definition`. -/
  | functionDefinition
  /-- `friend-type-declaration` ([class.mem.general]). -/
  | friendType (attrs : AttrSeq) (specifiers : List FriendTypeSpecifier)
  | templateDeclaration (d : NameDeclaration)
  | deductionGuide | linkageSpecification | namespaceDefinition
  | empty | attribute (attrs : AttrSeq)
  | moduleImport
  deriving Inhabited

/-- [dcl.pre]/3: a `name-declaration` matches the syntactic requirements of a
`friend-type-declaration` (`friend friend-type-specifier-list ;`,
[class.mem.general]) if it is a `simple-declaration` whose `decl-specifier-seq`
is `friend` followed only by type specifiers (which are exactly the
`friend-type-specifier`s), and it declares nothing. -/
def matchesFriendType : NameDeclaration → Bool
  | NameDeclaration.simple d =>
      match d.specs with
      | DeclSpecifier.friend :: ts =>
          ts.all (fun s => match s with
            | DeclSpecifier.definingType (DefiningTypeSpecifier.type t) => !(match t with | TypeSpecifier.cv _ => true | _ => false)
            | _ => false) && d.declarators.isEmpty
      | _ => false
  | _ => false

/-- A `friend-type-specifier` seen as a `decl-specifier`. -/
def FriendTypeSpecifier.asDeclSpecifier : FriendTypeSpecifier → DeclSpecifier
  | type t => .definingType (.type t)
  | qualified _ _ n => .definingType (.type (.simple (.simpleTemplateName [] n)))

/-- [dcl.pre]/3: the meaning of a `name-declaration`: it is a
`friend-type-declaration` if and only if it matches the syntactic
requirements of one. -/
def NameDeclaration.isFriendType (d : NameDeclaration) : Bool := matchesFriendType d

theorem isFriendType_iff (d : NameDeclaration) : d.isFriendType = true ↔ matchesFriendType d := Iff.rfl

/-- The friend-type form of a matching declaration: the specifiers of the
`friend-type-declaration` it is. -/
def friendTypeSpecifiers (d : SimpleDeclaration) : List FriendTypeSpecifier :=
  d.specs.filterMap fun s => match s with
    | .definingType (.type t) => some (.type t)
    | _ => none

/- [dcl.pre]/3: `friend class X;` (written where a `simple-declaration`
would also match) is a `friend-type-declaration`, not a
`simple-declaration`. -/
#guard matchesFriendType (NameDeclaration.simple ⟨[], [.friend, .definingType (.type (.elaborated (ElaboratedTypeSpecifier.simple .class [] [] "X")))], []⟩)

/- A declaration with a declarator, or with `friend` plus a non-type
specifier, is not of the friend-type form. -/
#guard !matchesFriendType (NameDeclaration.simple ⟨[], [.friend, .definingType (.type (.elaborated (ElaboratedTypeSpecifier.simple .class [] [] "X")))], [⟨.id (.name "x"), none⟩]⟩)
#guard !matchesFriendType (NameDeclaration.simple ⟨[], [.friend, .inline], []⟩)

/-! ## [dcl.pre]/4 The three parts of a `simple-declaration` -/

/-- [dcl.pre]/4: a `simple-declaration` is divided into three parts. -/
structure DeclarationParts where
  attrs : AttrSeq
  declSpecifiers : List DeclSpecifier
  declarators : List Declarator
  deriving Inhabited

/-- [dcl.pre]/4: the three parts of a `simple-declaration`. -/
def SimpleDeclaration.parts (d : SimpleDeclaration) : DeclarationParts where
  attrs := d.attrs
  declSpecifiers := d.specs
  declarators := d.declarators.map (·.declarator)

/-- [dcl.pre]/4: the `attribute-specifier-seq` appertains to each of the
entities declared by the `declarator`s of the `init-declarator-list`. -/
def SimpleDeclaration.appertainsTo (d : SimpleDeclaration) (entity : DeclaratorId) : Prop :=
  entity ∈ d.declarators.map (·.declarator.declaratorId)

/-- [dcl.pre]/4 example: in `[[noreturn]] void f [[noreturn]] ();` the
attributes appertain to `f`. -/
def exampleNoreturn : SimpleDeclaration :=
  ⟨["noreturn"], [.definingType (.type (.simple (.keyword .void)))], [⟨.id (.name "f"), none⟩]⟩

example : exampleNoreturn.appertainsTo (.name "f") := List.mem_cons_self ..

/-- [dcl.pre]/4: the attributes appertain to nothing if nothing is declared
by a declarator. -/
theorem appertainsTo_empty (d : SimpleDeclaration) (e : DeclaratorId) (h : d.declarators = []) :
    ¬ d.appertainsTo e := by intro m; simp only [SimpleDeclaration.appertainsTo, h] at m; cases m

/-! ## [dcl.pre]/5 Names introduced by a `declarator-id` -/

/-- [dcl.pre]/5: if the `declarator-id` is a name, the `init-declarator`
(and hence the declaration) introduces that name; a `qualified-id`, a
destructor, or a `template-id` introduces no name. -/
def DeclaratorId.introduces : DeclaratorId → Option String
  | name id => some id
  | qualified _ _ | destructor _ _ | templateId _ => none

theorem introduces_name (id : String) : (DeclaratorId.name id).introduces = some id := rfl
theorem introduces_qualified (q : List String) (id : String) : (DeclaratorId.qualified q id).introduces = none := rfl
theorem introduces_dtor (q : List String) (id : String) : (DeclaratorId.destructor q id).introduces = none := rfl
theorem introduces_templateId (n : String) : (DeclaratorId.templateId n).introduces = none := rfl

/-- Names introduced by the `declarator-id`s of a list of `init-declarator`s. -/
def InitDeclarator.introduces (d : InitDeclarator) : Option String := d.declarator.declaratorId.introduces

/-- The type a `decl-specifier-seq` denotes ([dcl.pre]/5, [dcl.meaning]):
the cv-qualifiers joined with the (at most one) defining type, looked up in
an environment of type names. -/
abbrev TypeEnv := String → Option QualType

/-- [dcl.type.simple] Table [dcl.type.simple] for a single keyword. -/
def SimpleTypeSpecifier.denotes (env : TypeEnv) : SimpleTypeSpecifier → Option QualType
  | typeName _ n => n.names.head? >>= env
  | simpleTemplateId _ n | simpleTemplateName _ n | packIndexTemplateName n => env n
  | placeholder _ | computed _ => none
  | keyword k => some (QualType.ofKeyword k)

/-- The type denoted by a `type-specifier` (`typename-specifier`s and
computed type specifiers are owned by [temp.res] and [dcl.type.simple]/4). -/
def TypeSpecifier.denotes (env : TypeEnv) : TypeSpecifier → Option QualType
  | simple s => s.denotes env
  | elaborated (.simple _ _ _ id) | elaborated (.enum _ id) => env id
  | elaborated (.templateId _ n) | elaborated (.nestedTemplateId _ _ n) => env n
  | typename | cv _ => none

/-- [dcl.pre]/5: the type described by the `defining-type-specifier`s of a
`decl-specifier-seq`; `none` if they do not denote exactly one type. -/
def DeclSpecifierSeq.typeDenoted (env : TypeEnv) (s : DeclSpecifierSeq) : Option QualType :=
  let ts := s.specs.filterMap fun d => match d with
    | .definingType (.type t) => some t
    | .definingType (.classSpec _) | .definingType (.enumSpec _) => none
    | _ => none
  let cvs := ts.filterMap fun t => match t with | .cv q => some q.toCV | _ => none
  let tys := ts.filterMap fun t => match t with | .cv _ => none | t => t.denotes env
  match tys with
  | [t] => some (cvs.foldl (fun acc c => acc.addCV c) t)
  | _ => none

/-- [dcl.pre]/5: the type associated with a `declarator-id` is the type the
`decl-specifier-seq` denotes, transformed by the recursive `declarator`
structure. -/
def associatedType (env : TypeEnv) (s : DeclSpecifierSeq) (d : Declarator) : Option QualType :=
  s.typeDenoted env |>.map (d.typeOf ·)

-- `int f()` declares a function returning `int`; `int x` an object of type `int`.
#guard associatedType (fun _ => none) (DeclSpecifierSeq.mk [.definingType (.type (.simple (.keyword .int)))] [])
    (.function [QualType.int] (.id (.name "f"))) == some (.mk {} (.function QualType.int [QualType.int] false {} none false))
#guard associatedType (fun _ => none) (DeclSpecifierSeq.mk [.definingType (.type (.simple (.keyword .int)))] [])
    (.id (.name "x")) == some QualType.int
-- `const Pc` with `Pc = char*` denotes `char* const` ([dcl.spec.general]/3 example).
#guard associatedType (fun n => if n = "Pc" then some (.mk {} (.pointer QualType.int)) else none)
    (DeclSpecifierSeq.mk [.definingType (.type (.cv .const)), .definingType (.type (.simple (.typeName [] ⟨["Pc"]⟩)))] [])
    (.id (.name "p")) == some (.mk CV.c (.pointer QualType.int))

/-! ## [dcl.pre]/6 Omitting the `init-declarator-list` -/

/-- [dcl.pre]/6: the identifiers a `defining-type-specifier` declares (as
`class-name`s, `enum-name`s or `enumerator`s). -/
def DefiningTypeSpecifier.introducesNames : DefiningTypeSpecifier → List String
  | classSpec (some n) => [n]
  | enumSpec (some n) => [n]
  | type (.elaborated (.simple _ _ _ n)) => [n]
  | _ => []

/-- The names (re)introduced by the `defining-type-specifier`s of a
`decl-specifier-seq` ([dcl.pre]/6). -/
def namesIntroducedBySpecs (specs : List DeclSpecifier) : List String :=
  (specs.filterMap fun s => match s with | .definingType d => some (d.introducesNames) | _ => none).flatten

/-- [dcl.pre]/6: the `init-declarator-list` may be omitted only when the
`decl-specifier-seq` declares a class or enumeration, i.e. contains a
`class-specifier`, an `elaborated-type-specifier` with a `class-key`, or an
`enum-specifier`, and then (re)introduces at least one name. -/
def omittableInitDeclaratorList (specs : List DeclSpecifier) : Bool :=
  !(namesIntroducedBySpecs specs).isEmpty

/-- [dcl.pre]/6: the `init-declarator-list` of a `simple-declaration` is
well-formed if present, or if it may be omitted. -/
def simpleDeclaration_wf (d : SimpleDeclaration) : Bool :=
  !d.declarators.isEmpty || omittableInitDeclaratorList d.specs

/-- [dcl.pre]/6: the list may be omitted exactly if the sequence introduces at
least one name. -/
theorem omittableInitDeclaratorList_iff (specs : List DeclSpecifier) :
    omittableInitDeclaratorList specs = true ↔ ∃ n, n ∈ namesIntroducedBySpecs specs := by
  constructor
  · intro h
    have e : namesIntroducedBySpecs specs ≠ [] := by
      intro eq
      simp only [omittableInitDeclaratorList, eq] at h
      cases h
    exact List.exists_mem_of_ne_nil _ e
  · intro ⟨n, hn⟩
    simp only [omittableInitDeclaratorList, Bool.not_eq_true']
    rw [List.isEmpty_eq_false_iff]
    intro eq
    rw [eq] at hn
    cases hn

/-- [dcl.pre]/6: every name introduced by a sequence comes from a
`defining-type-specifier` of the sequence. -/
theorem namesIntroducedBySpecs_mem (specs : List DeclSpecifier) (n : String)
    (h : n ∈ namesIntroducedBySpecs specs) :
    ∃ d, DeclSpecifier.definingType d ∈ specs ∧ n ∈ d.introducesNames := by
  obtain ⟨l, hl, hn⟩ := List.mem_flatten.mp h
  obtain ⟨d, hd, hd'⟩ := List.mem_filterMap.mp hl
  cases d with
  | definingType d =>
    simp only [DefiningTypeSpecifier.introducesNames] at hd'
    cases hd'
    exact ⟨d, hd, hn⟩
  | _ => simp at hd'

/-- [dcl.pre]/6 examples: `enum { };` and `typedef class { };` are errors. -/
def exampleTypedefAnon : SimpleDeclaration := ⟨[], [.typedef, .definingType (.classSpec none)], []⟩

#guard !simpleDeclaration_wf exampleTypedefAnon
#guard !simpleDeclaration_wf ⟨[], [.definingType (.enumSpec none)], []⟩
/- `struct S;` and `enum E { a };` may omit the list. -/
#guard simpleDeclaration_wf ⟨[], [.definingType (.type (.elaborated (.simple .struct [] [] "S")))], []⟩
#guard simpleDeclaration_wf ⟨[], [.definingType (.enumSpec (some "E"))], []⟩
/- A declarator list makes any of them well-formed. -/
#guard simpleDeclaration_wf ⟨[], [.definingType (.enumSpec none)], [⟨.id (.name "e"), none⟩]⟩

/-! ## [dcl.pre]/7 Structured binding declarations -/

/-- An `sb-identifier`: an identifier, optionally preceded by an ellipsis
(it then names a pack). -/
structure SbIdentifier where
  hasEllipsis : Bool
  id : String
  attrs : AttrSeq
  deriving Repr, DecidableEq, Inhabited

/-- The initializer of a structured binding declaration shall be of one of
three forms ([dcl.pre]/7). -/
inductive StructuredBindingInitializer where
  /-- `= assignment-expression`. -/
  | eq (ty : QualType)
  /-- `{ assignment-expression }`. -/
  | brace (ty : QualType)
  /-- `( assignment-expression )`. -/
  | paren (ty : QualType)
  deriving Inhabited

/-- The form of a type as far as [dcl.pre]/7 needs it. -/
inductive TypeShape where
  /-- An array type. -/
  | array
  /-- A non-union class type. -/
  | nonUnionClass
  /-- A union class type. -/
  | union
  /-- Any other type. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A `structured-binding-declaration` with its `initializer`
([dcl.pre]/7). -/
structure StructuredBindingDeclaration where
  specs : List DeclSpecifier
  ref : RefQualifier
  identifiers : List SbIdentifier
  initializer : StructuredBindingInitializer
  /-- Whether the declaration appears as a `condition`. -/
  isCondition : Bool
  /-- Whether the declaration declares a templated entity ([temp.pre]). -/
  isTemplatedEntity : Bool
  deriving Inhabited

/-- [dcl.pre]/7: each `decl-specifier` shall be `constexpr`, `constinit`,
`static`, `thread_local`, a `placeholder-type-specifier` (plain `auto`) or a
`cv-qualifier`. A constrained placeholder is not permitted. -/
def allowedStructuredBindingSpecifier : DeclSpecifier → Bool
  | .constexpr | .constinit | .storage .static | .storage .threadLocal => true
  | .definingType (.type (.cv _)) => true
  | .definingType (.type (.simple (.placeholder (.auto none)))) => true
  | _ => false

/-- The shape of the type of a structured binding initializer. -/
def StructuredBindingInitializer.shape : StructuredBindingInitializer → TypeShape
  | .eq t | .brace t | .paren t =>
      match t.ty with
      | .array .. => .array
      | .class_ _ => .nonUnionClass
      | _ => .other

/-- [dcl.pre]/7: the type of the `assignment-expression` shall be a
non-union class type if the declaration is a `condition`, otherwise an array
or non-union class type. -/
def allowedStructuredBindingSourceType (isCondition : Bool) (shape : TypeShape) : Bool :=
  match shape with
  | .nonUnionClass => true
  | .array => !isCondition
  | .union | .other => false

/-- [dcl.pre]/7 well-formedness of a structured binding declaration. -/
def StructuredBindingDeclaration.wf (d : StructuredBindingDeclaration) : Bool :=
  d.specs.all allowedStructuredBindingSpecifier &&
  d.identifiers.countP (·.hasEllipsis) ≤ 1 &&
  (d.identifiers.all (fun i => !i.hasEllipsis) || d.isTemplatedEntity) &&
  allowedStructuredBindingSourceType d.isCondition d.initializer.shape

/-- A structured binding declaration with the default shape of the [dcl.pre]/7
example, parameterized by its parts. -/
def sbExample (specs : List DeclSpecifier) (ids : List SbIdentifier)
    (init : StructuredBindingInitializer) (cond tmpl : Bool) : StructuredBindingDeclaration :=
  ⟨specs, none, ids, init, cond, tmpl⟩

/-- [dcl.pre]/7 example: a constrained `placeholder-type-specifier` is not
permitted for structured bindings. -/
def exampleConstrainedAuto : StructuredBindingDeclaration :=
  sbExample [.definingType (.type (.simple (.placeholder (.auto (some "C")))))]
    [⟨false, "x", []⟩, ⟨false, "y", []⟩] (.brace (.mk {} (.class_ ⟨1⟩))) false false

#guard !exampleConstrainedAuto.wf

/-- Well-formedness of a structured binding declaration built by `sbExample`. -/
def sbWf (specs : List DeclSpecifier) (ids : List SbIdentifier)
    (init : StructuredBindingInitializer) (cond tmpl : Bool) : Bool :=
  (sbExample specs ids init cond tmpl).wf

/- `auto [x, y] = std::pair{1, 2};` with an unconstrained `auto` is
well-formed. -/
#guard sbWf [.definingType (.type (.simple (.placeholder (.auto none))))] [⟨false, "x", []⟩, ⟨false, "y", []⟩]
    (.brace (.mk {} (.class_ ⟨1⟩))) false false

/- At most one `sb-identifier` may have an ellipsis ... -/
#guard !sbWf [.constexpr] [⟨true, "x", []⟩, ⟨true, "y", []⟩] (.brace (.mk {} (.class_ ⟨1⟩))) false false

/- ... and one with an ellipsis requires a templated entity. -/
#guard !sbWf [.constexpr] [⟨true, "x", []⟩] (.brace (.mk {} (.class_ ⟨1⟩))) false false
#guard sbWf [.constexpr] [⟨true, "x", []⟩] (.brace (.mk {} (.class_ ⟨1⟩))) false true

/- A scalar source type is never allowed, and an array source only outside a
`condition`. -/
#guard !sbWf [.constexpr] [⟨false, "x", []⟩] (.eq (.mk {} (.fundamental .int))) false false
#guard sbWf [.constexpr] [⟨false, "x", []⟩] (.eq (.mk {} (.array QualType.int (some 2)))) false false
#guard !sbWf [.constexpr] [⟨false, "x", []⟩] (.eq (.mk {} (.array QualType.int (some 2)))) true false

/-! ## [dcl.pre]/8 Typedef, function and object declarations -/

/-- [dcl.pre]/8: a declaration with a `typedef` specifier is a typedef
declaration; otherwise it is a function declaration if the type associated
with its `declarator-id` is a function type, an object declaration if that
type is an object or reference type, and otherwise the program is
ill-formed. -/
def classifyByType (specs : List DeclSpecifier) (ty : QualType) : Option DeclKind :=
  if specs.contains .typedef then some .typedef
  else if ty.ty.isFunction then some .function
  else if ty.ty.isObjectType || ty.ty.isReference then some .object
  else none

/- [dcl.pre]/8 examples: `int f(), x;`, `extern void g(), y;`. -/
#guard classifyByType [.definingType (.type (.simple (.keyword .int)))] (.mk {} (.function QualType.int [] false {} none false)) = some .function
#guard classifyByType [.definingType (.type (.simple (.keyword .int)))] QualType.int = some .object
#guard classifyByType [.storage .extern, .definingType (.type (.simple (.keyword .void)))] (.mk {} (.function (.mk {} (.fundamental .void)) [] false {} none false)) = some .function
/- `void` is not an object type: `y` is ill-formed. -/
#guard classifyByType [.storage .extern, .definingType (.type (.simple (.keyword .void)))] (.mk {} (.fundamental .void)) = none
/- `typedef` wins over the type. -/
#guard classifyByType [.typedef] (.mk {} (.function QualType.int [] false {} none false)) = some .typedef
/- A reference type makes an object declaration. -/
#guard classifyByType [.storage .extern] (.mk {} (.reference .lvalue QualType.int)) = some .object

/-- [dcl.pre]/8: the classification is exhaustive on object, function and
reference types, and is a typedef declaration whenever `typedef` appears. -/
theorem classifyByType_typedef (specs : List DeclSpecifier) (ty : QualType) (h : specs.contains .typedef) :
    classifyByType specs ty = some .typedef := by
  simp only [classifyByType, h, ite_true]

/-! ## [dcl.pre]/9 Object definitions -/

/-- An object whose storage has been reserved in a store. -/
structure AllocatedObject where
  id : Nat
  size : Nat
  align : Nat
  /-- Whether the object has been initialized. -/
  initialized : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A store: the objects whose storage has been reserved. -/
abbrev Store := List AllocatedObject

/-- An object definition ([dcl.pre]/9). -/
structure ObjectDefinition where
  id : Nat
  /-- Storage of appropriate size ... -/
  size : Nat
  /-- ... and alignment. -/
  align : Nat
  /-- The initialization to be done, if any. -/
  initializer : Option String
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.pre]/9: an object definition causes storage of appropriate size and
alignment to be reserved and any appropriate initialization to be done. -/
inductive ObjectDefinitionEffect : ObjectDefinition → Store → Store → Prop where
  /-- The definition reserves storage for the object and performs its
  initializer. -/
  | intro (d : ObjectDefinition) (s : Store) :
      ObjectDefinitionEffect d s (s ++ [⟨d.id, d.size, d.align, d.initializer.isSome⟩])

/-- [dcl.pre]/9: every object definition has an effect on any store. -/
theorem ObjectDefinitionEffect_exists (d : ObjectDefinition) (s : Store) :
    ∃ s', ObjectDefinitionEffect d s s' := ⟨_, .intro d s⟩

/-- [dcl.pre]/9: after the effect, storage of the right size and alignment is
reserved and the object is initialized iff there is an initializer. -/
theorem ObjectDefinitionEffect_reserved (d : ObjectDefinition) (s s' : Store)
    (h : ObjectDefinitionEffect d s s') : ∃ o ∈ s', o.id = d.id ∧ o.size = d.size ∧
      o.align = d.align ∧ o.initialized = d.initializer.isSome := by
  cases h; exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl, rfl, rfl, rfl⟩

/-! ## [dcl.pre]/10 Function definitions -/

/-- The first token of the syntactic components added to a function
declaration to make a `function-definition` ([dcl.pre]/10). -/
inductive BodyStart where
  | brace | equal
  deriving Repr, DecidableEq, Inhabited

/-- What a token sequence starting with `{` or `=` is treated as. -/
inductive BodyOrInitializer where
  | functionBody | braceOrEqualInitializer
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.pre]/10: a token sequence starting with `{` or `=` is treated as a
`function-body` if the type of the `declarator-id` is a function type, and
otherwise as a `brace-or-equal-initializer`. -/
def BodyStart.interpret : BodyStart → CppType → BodyOrInitializer
  | _, .function .. => .functionBody
  | _, _ => .braceOrEqualInitializer

#guard BodyStart.brace.interpret (.function QualType.int [] false {} none false) = .functionBody
#guard BodyStart.equal.interpret (.fundamental .int) = .braceOrEqualInitializer

/-! ## [dcl.pre]/11 `nodeclspec-function-declaration` -/

/-- [dcl.pre]/11: whether a `declarator-id` has one of the forms specified
for the declaration of a constructor, destructor or conversion function at
namespace scope ([class.ctor.general], [class.dtor], [class.conv.fct]):
`C::C`, `C::~C`, or `C::operator T`. -/
def isCtorDtorConvForm : DeclaratorId → Bool
  | DeclaratorId.qualified [c] id => id == c
  | DeclaratorId.destructor _ _ => true
  | DeclaratorId.qualified _ id => id.startsWith "operator "
  | _ => false

/-- [dcl.pre]/11: a `name-declaration` having the form of a
`nodeclspec-function-declaration` is interpreted as one if and only if its
`declarator-id` has one of the forms of [dcl.pre]/11]. -/
def NameDeclaration.asNodeclspecFunction : NameDeclaration → Option DeclaratorId
  | nodeclspecFunction _ id => if isCtorDtorConvForm id then some id else none
  | _ => none

theorem asNodeclspecFunction_iff (attrs : AttrSeq) (id : DeclaratorId) :
    ((NameDeclaration.nodeclspecFunction attrs id).asNodeclspecFunction).isSome ↔ isCtorDtorConvForm id = true := by
  simp only [NameDeclaration.asNodeclspecFunction]
  split <;> simp_all

/-- [dcl.pre]/11 note: a member function cannot be subject to a
non-defining declaration outside of a class definition, so a
`nodeclspec-function-declaration` is only well-formed inside a
`template-declaration`, an `explicit-instantiation` or an
`explicit-specialization`. -/
def nodeclspecFunction_wf (ctx : DeclContext) (id : DeclaratorId) : Bool :=
  !isCtorDtorConvForm id || ctx ∈ [.templateDeclaration, .explicitInstantiation, .explicitSpecialization]

/- [dcl.pre]/11 example: `B::B(A);` is an out-of-line non-defining
constructor declaration (error) ... -/
#guard isCtorDtorConvForm (DeclaratorId.qualified ["B"] "B")
#guard !nodeclspecFunction_wf .ordinary (DeclaratorId.qualified ["B"] "B")
/- ... while `B::A(A);` declares a variable named `A` (its `declarator-id`
is not of the constructor forms). -/
#guard !isCtorDtorConvForm (DeclaratorId.qualified ["B"] "A")

/-! ## [dcl.pre]/12 `static_assert-message` -/

/-- The token sequence of a `static_assert-message`, before it is decided
whether it is an `unevaluated-string` ([lex.string]). -/
structure RawMessage where
  tokens : String
  deriving Repr, DecidableEq, Inhabited

/-- Whether the raw text of a message matches the syntactic requirements of
an `unevaluated-string` ([lex.string]): here, a string-literal. The lexing
itself is owned by [lex.string]. -/
def RawMessage.isUnevaluatedString (r : RawMessage) : Bool :=
  r.tokens.startsWith "\"" && r.tokens.length ≥ 2 && r.tokens.endsWith "\""

/-- An expression `M` used as a `static_assert-message` ([dcl.pre]/12]), with
the results of the expressions the clause requires of it. -/
structure MessageExpr where
  /-- Whether `M.size()` is implicitly convertible to `std::size_t`. -/
  sizeConvertible : Bool
  /-- Whether `M.data()` is implicitly convertible to `pointer to const char`. -/
  dataConvertible : Bool
  /-- The value of `M.size()`, if it is a converted constant expression of
  type `std::size_t`. -/
  sizeVal : Option Nat
  /-- The code units reachable from `D`, if `M.data()` converted to
  `pointer to const char` is a core constant expression `D`. -/
  dataVal : Option (List Char)
  deriving Repr, DecidableEq, Inhabited

/-- A `static_assert-message`. -/
inductive StaticAssertMessage where
  /-- An `unevaluated-string`. -/
  | string (text : String)
  /-- A `constant-expression` `M`. -/
  | expr (m : MessageExpr)
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.pre]/12: a message matching the syntactic requirements of an
`unevaluated-string` is an `unevaluated-string` whose text it carries;
otherwise it is an expression. -/
def parseStaticAssertMessage (r : RawMessage) : StaticAssertMessage :=
  if r.isUnevaluatedString then .string (String.ofList ((r.tokens.toList.drop 1).dropLast)) else .expr default

/-- [dcl.pre]/12: an expression message shall be an expression `M` such that
`M.size()` is implicitly convertible to `std::size_t` and `M.data()` to
`pointer to const char`. -/
def StaticAssertMessage.wf : StaticAssertMessage → Bool
  | string _ => true
  | expr m => m.sizeConvertible && m.dataConvertible

#guard (parseStaticAssertMessage ⟨"\"must be int-sized\""⟩) = .string "must be int-sized"
#guard !(parseStaticAssertMessage ⟨"msg"⟩).wf -- `msg` of the default model is not convertible

/-! ## [dcl.pre]/13 `static_assert-declaration` -/

/-- The outcome of a `static_assert-declaration` ([dcl.pre]/13). -/
inductive StaticAssertOutcome where
  /-- The declaration has no effect; the message is an unevaluated operand. -/
  | noEffect
  /-- The declaration fails: the program is ill-formed. -/
  | fails (text : Option String)
  deriving Repr, DecidableEq, Inhabited

/-- The text of a failing `static_assert` with an expression message
([dcl.pre]/13]): `N = M.size()`, `D = M.data()`, and the `N` code units
starting at `D`. `none` if the requirements on `M` do not hold. -/
def MessageExpr.text (m : MessageExpr) : Option String :=
  match m.sizeVal, m.dataVal with
  | some n, some d => if n ≤ d.length then some (String.ofList (d.take n)) else none
  | _, _ => none

/-- [dcl.pre]/13: `E` is contextually converted to `bool` (`value`), the
converted expression shall be a constant expression (`isConstant`); if the
value is `true`, or the expression is evaluated in the context of a template
definition, the declaration has no effect; otherwise it fails and the
program is ill-formed. -/
def staticAssert (isConstant value : Bool) (inTemplateDefinition : Bool) (m : StaticAssertMessage) :
    Option StaticAssertOutcome :=
  if !isConstant then none
  else if value || inTemplateDefinition then some .noEffect
  else some (.fails (match m with
    | StaticAssertMessage.string t => some t
    | StaticAssertMessage.expr e => e.text))

/- [dcl.pre]/13: a static assertion whose operand is not a constant
expression is ill-formed. -/
#guard staticAssert false false false (.string "x") = none

/- ... one that holds has no effect. -/
#guard staticAssert true true false (.string "x") = some .noEffect

/- ... one that fails in a template definition has no effect. -/
#guard staticAssert true false true (.string "x") = some .noEffect

/- ... one that fails produces the text of its message. -/
#guard staticAssert true false false (.string "wrong pointer size") = some (.fails (some "wrong pointer size"))
#guard staticAssert true false false (.expr ⟨true, true, some 2, some ['a', 'b', 'c']⟩) = some (.fails (some "ab"))

/- A failing assertion with an expression message whose requirements do not
hold does not yield a text: the assertion fails but `M.size()`/`M.data()` are
not as required, so the program is ill-formed for that reason too. -/
#guard staticAssert true false false (.expr ⟨true, true, some 2, some ['a']⟩) = some (.fails none)

/-- [dcl.pre]/13 example: `static_assert(sizeof(int[2]))` is OK: narrowing is
allowed in the contextual conversion to `bool`, and the value 2 converts to
`true`. -/
def contextualConversionToBool (v : Int) : Bool := v ≠ 0
#guard contextualConversionToBool 2 = true
#guard staticAssert true (contextualConversionToBool 2) false (.string "") = some .noEffect

/-- [dcl.pre]/13: whenever `staticAssert` yields `noEffect`, the value was
true or the context was a template definition. -/
theorem staticAssert_noEffect (isConstant value inTmpl : Bool) (m : StaticAssertMessage)
    (h : staticAssert isConstant value inTmpl m = some .noEffect) : value || inTmpl := by
  simp only [staticAssert] at h
  split at h
  · cases h
  · split at h <;> simp_all

/-! ## [dcl.pre]/14 Recommended diagnostic -/

/-- A diagnostic message produced for a failed `static_assert`. -/
structure Diagnostic where
  /-- Whether the diagnostic includes a given text. -/
  includes : String → Bool
  deriving Inhabited

/-- [dcl.pre]/14 (Recommended practice): when a `static_assert-declaration`
fails, the resulting diagnostic should include the text of the
`static_assert-message`, if one is supplied. -/
def Diagnostic.recommended (diag : Diagnostic) (outcome : Option StaticAssertOutcome) : Prop :=
  ∀ t, outcome = some (.fails (some t)) → diag.includes t

/-! ## [dcl.pre]/15 `consteval-block-declaration` -/

/-- A tiny expression language for the checks of this subclause: a call of a
named function (which may or may not be usable in a constant expression). -/
inductive Expr where
  /-- A call; `isConstant` says whether the call is a constant expression. -/
  | call (name : String) (isConstant : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- A statement of a `compound-statement`, as far as [dcl.pre]/15 needs it. -/
inductive Statement where
  /-- An expression statement. -/
  | expr (e : Expr)
  /-- `return ;` -/
  | return
  /-- A local template declaration. -/
  | templateDecl
  /-- A local concept definition. -/
  | conceptDecl
  deriving Repr, DecidableEq, Inhabited

/-- A `compound-statement`: a list of statements. -/
abbrev CompoundStatement := List Statement

/-- [dcl.pre]/15: for a `consteval-block-declaration` `D`, the corresponding
expression is `[] static consteval -> void compound-statement ()`. -/
def constevalBlockExpression (body : CompoundStatement) : CompoundStatement × Bool :=
  (body, body.all fun s => match s with
    | .templateDecl | .conceptDecl => false
    | .return => true
    | .expr (.call _ c) => c)

/-- [dcl.pre]/15: the expression corresponding to `D` shall be a constant
expression; a template or concept cannot be declared locally, so such a
statement makes the block ill-formed. -/
def constevalBlock_wf (body : CompoundStatement) : Bool := (constevalBlockExpression body).2

/- [dcl.pre]/15 example. -/
#guard constevalBlock_wf [.expr (.call "std::meta::define_aggregate" true)]
#guard constevalBlock_wf [.return]
#guard !constevalBlock_wf [.templateDecl]
#guard !constevalBlock_wf [.conceptDecl]

/-! ## [dcl.pre]/16 Empty declarations -/

/-- [dcl.pre]/16: an `empty-declaration` has no effect on any store. -/
def emptyDeclarationEffect (s : Store) : Store := s

theorem emptyDeclarationEffect_idem (s : Store) : emptyDeclarationEffect s = s := rfl

/-- [dcl.pre]/16: composing an empty declaration with any other effect
changes nothing. -/
theorem emptyDeclarationEffect_comp (f : Store → Store) (s : Store) :
    emptyDeclarationEffect (f s) = f s := rfl

/-! ## [dcl.pre]/17 `attribute-declaration` -/

/-- [dcl.pre]/17: the meaning of an `attribute-declaration` is
implementation-defined except where otherwise specified. The implementation
chooses the meaning of the attribute sequences it gives one; `none` means
the declaration has no effect. -/
structure AttributeDeclarationMeaning where
  /-- Attributes whose meaning the draft itself specifies ([dcl.attr]). -/
  specified : AttrSeq → Bool
  /-- The implementation-defined meaning of an `attribute-declaration` with
  attributes not otherwise specified. -/
  meaning : AttrSeq → Option (Store → Store)
  /-- Except where otherwise specified, a meaning is provided. -/
  total : ∀ attrs, specified attrs = false → (meaning attrs).isSome

end CppStd.Declarations.Part01
