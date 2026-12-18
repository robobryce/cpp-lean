import CppStd.Declarations.Part01.SpecGeneral

/-!
# Function specifiers, the `typedef` specifier, the `friend` specifier
([dcl.fct.spec], [dcl.typedef], [dcl.friend])
-/

namespace CppStd.Declarations.Part01

open CppStd.Grammar

/-! ## [dcl.fct.spec]/1 -/

/-- [dcl.fct.spec]/1: `function-specifier` is `virtual` or an
`explicit-specifier`. -/
theorem functionSpecifier_alts : rule_declarations_19.alts = [[.t "virtual"], [.nt "explicit-specifier"]] := rfl

/-- [dcl.fct.spec]/1: `explicit-specifier` is `explicit ( constant-expression )`
or `explicit`. -/
theorem explicitSpecifier_alts :
    rule_declarations_20.alts = [[.t "explicit", .t "(", .nt "constant-expression", .t ")"], [.t "explicit"]] := rfl

/-- [dcl.fct.spec]/1: a `function-specifier` can be used only in a function
declaration. -/
def functionSpecifierAllowed (subject : DeclSubject) : Bool :=
  match subject with
  | .function _ => true
  | _ => false

/-- Whether a `decl-specifier` is the `virtual` specifier. -/
def isVirtualSpec : DeclSpecifier → Bool
  | .function .virtual => true
  | _ => false

/-- Whether a `decl-specifier` is an `explicit-specifier`. -/
def isExplicitSpec : DeclSpecifier → Bool
  | .function (.explicit _) => true
  | _ => false

/-- [dcl.fct.spec]/1: at most one `explicit-specifier` and at most one
`virtual` keyword shall appear in a `decl-specifier-seq`. -/
def functionSpecifierCount_wf (specs : List DeclSpecifier) : Bool :=
  specs.countP isVirtualSpec ≤ 1 && specs.countP isExplicitSpec ≤ 1

/- [dcl.fct.spec]/1 checks. -/
#guard functionSpecifierAllowed (.function .namespace)
#guard !functionSpecifierAllowed (.variable .namespace)
#guard functionSpecifierCount_wf [.function .virtual, .function (.explicit .bare)]
#guard !functionSpecifierCount_wf [.function .virtual, .function .virtual]
#guard !functionSpecifierCount_wf [.function (.explicit .bare), .function (.explicit (.cond true))]

/-- [dcl.fct.spec]/1: a well-formed sequence has at most one `virtual` and at
most one `explicit-specifier`. -/
theorem functionSpecifierCount_wf_iff (specs : List DeclSpecifier) :
    functionSpecifierCount_wf specs = true ↔
      specs.countP isVirtualSpec ≤ 1 ∧ specs.countP isExplicitSpec ≤ 1 := by
  simp only [functionSpecifierCount_wf, Bool.and_eq_true, decide_eq_true_eq]

/-! ## [dcl.fct.spec]/2 `virtual` -/

/-- The facts about a member declaration that [dcl.fct.spec]/2 uses. -/
structure MemberDeclarationFacts where
  /-- Whether this is the initial declaration of the member. -/
  initial : Bool
  /-- Whether the member is static. -/
  static : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.spec]/2: `virtual` shall be used only in the initial declaration
of a non-static member function (see [class.virtual]). -/
def virtualAllowed (isMemberFunction : Bool) (m : MemberDeclarationFacts) : Bool :=
  isMemberFunction && m.initial && !m.static

/- [dcl.fct.spec]/2 checks. -/
#guard virtualAllowed true ⟨true, false⟩
#guard !virtualAllowed true ⟨false, false⟩
#guard !virtualAllowed true ⟨true, true⟩
#guard !virtualAllowed false ⟨true, false⟩

/-- [dcl.fct.spec]/2: a `virtual` specifier never appears on a redeclaration,
nor on a static member. -/
theorem virtualAllowed_initial (isMember : Bool) (m : MemberDeclarationFacts) :
    virtualAllowed isMember m = true → m.initial = true ∧ m.static = false := by
  intro h
  simp only [virtualAllowed, Bool.and_eq_true] at h
  exact ⟨h.1.2, by simpa using h.2⟩

/-! ## [dcl.fct.spec]/3 `explicit` -/

/-- The kind of a member declaration, for [dcl.fct.spec]/3. -/
inductive MemberKind where
  /-- A constructor ([class.conv.ctor]). -/
  | constructor
  /-- A conversion function ([class.conv.fct]). -/
  | conversionFunction
  /-- Any other member. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.spec]/3: an `explicit-specifier` shall be used only in the
declaration of a constructor or conversion function within its class
definition. -/
def explicitAllowed (k : MemberKind) (inClassDefinition : Bool) : Bool :=
  inClassDefinition && (k == .constructor || k == .conversionFunction)

/- [dcl.fct.spec]/3 checks. -/
#guard explicitAllowed .constructor true
#guard explicitAllowed .conversionFunction true
#guard !explicitAllowed .other true
#guard !explicitAllowed .constructor false

/-! ## [dcl.fct.spec]/4 The `explicit-specifier` -/

/-- Contextual conversion to `bool` of a constant ([conv.bool]): any nonzero
value gives `true`. -/
def contextualToBool (v : Int) : Bool := v ≠ 0

/-- Whether converting a value to `bool` is narrowing ([dcl.init.list]):
only 0 and 1 convert without narrowing. -/
def narrowingToBool (v : Int) : Bool := v ≠ 0 && v ≠ 1

/-- [dcl.fct.spec]/4: whether the function is explicit: `explicit` is
equivalent to `explicit(true)`; if the constant expression evaluates to
`true` the function is explicit, otherwise it is not. -/
def ExplicitSpecifier.isExplicit : ExplicitSpecifier → Bool
  | bare => true
  | cond c => c

/-- [dcl.fct.spec]/4: `explicit` without a `constant-expression` is equivalent
to `explicit(true)`. -/
theorem explicit_bare_eq_true : ExplicitSpecifier.bare.isExplicit = (ExplicitSpecifier.cond true).isExplicit := rfl

/-- [dcl.fct.spec]/4: an `explicit-specifier` whose `constant-expression` has
value `v` (absent for bare `explicit`); a `(` token following `explicit` is
parsed as part of the specifier. The constant expression shall be a
contextually converted constant expression of type `bool`, which fails when
the conversion narrows. -/
def parseExplicit (value : Option Int) : Option ExplicitSpecifier :=
  match value with
  | none => some .bare
  | some v => if narrowingToBool v then none else some (.cond (contextualToBool v))

/- [dcl.fct.spec]/4 example: `explicit(sizeof(char[2]))` narrows the value 2 to
`bool` (error) ... -/
#guard parseExplicit (some 2) == none
/- ... while `explicit(sizeof(char))` converts 1 non-narrowing (OK), and the
function is explicit. -/
#guard parseExplicit (some 1) == some (.cond true)
#guard parseExplicit none == some ExplicitSpecifier.bare
#guard (parseExplicit (some 0)).map (·.isExplicit) == some false

/-- [dcl.fct.spec]/4: a successfully parsed `explicit-specifier` has a
non-narrowing value. -/
theorem parseExplicit_not_narrowing (v : Int) (e : ExplicitSpecifier) (h : parseExplicit (some v) = some e) :
    ¬ narrowingToBool v = true := by
  by_cases n : narrowingToBool v = true
  · rw [parseExplicit, if_pos n] at h; cases h
  · exact n

/-- [dcl.fct.spec]/4: the function is explicit iff the value converts to `true`. -/
theorem parseExplicit_isExplicit (v : Int) (h : ¬ narrowingToBool v = true) :
    (parseExplicit (some v)).map (·.isExplicit) = some (contextualToBool v) := by
  simp only [parseExplicit, if_neg h, Option.map_some]
  rfl

/-! ## [dcl.typedef]/1 The `typedef` specifier -/

/-- [dcl.typedef]/1: `typedef-name` is an `identifier` or a `simple-template-id`. -/
theorem typedefName_alts : rule_declarations_21.alts = [[.nt "identifier"], [.nt "simple-template-id"]] := rfl

/-- [dcl.typedef]/1: the `typedef` specifier shall not be combined in a
`decl-specifier-seq` with any other kind of specifier except a
`defining-type-specifier`, and it shall not be used in the
`decl-specifier-seq` of a `parameter-declaration` nor of a `function-definition`;
a `typedef` declaration without a `declarator` is ill-formed. -/
def typedef_wf (ctx : DeclContext) (d : SimpleDeclaration) : Bool :=
  d.specs.all (fun s => s == .typedef ||
    match s with
    | .definingType _ => true
    | _ => false) &&
  ctx ∉ [.parameter, .functionDefinition] && !d.declarators.isEmpty

/- [dcl.typedef]/1 checks. -/
#guard typedef_wf .ordinary ⟨[], [.typedef, .definingType (.type (.simple (.keyword .int)))], [⟨.id (.name "MILES"), none⟩]⟩
#guard !typedef_wf .ordinary ⟨[], [.typedef, .storage .static, .definingType (.type (.simple (.keyword .int)))], [⟨.id (.name "M"), none⟩]⟩
#guard !typedef_wf .parameter ⟨[], [.typedef, .definingType (.type (.simple (.keyword .int)))], [⟨.id (.name "M"), none⟩]⟩
#guard !typedef_wf .ordinary ⟨[], [.typedef, .definingType (.type (.simple (.keyword .int)))], []⟩

/-- [dcl.typedef]/1: a name declared with `typedef` becomes a `typedef-name`
whose underlying entity is the type associated with its `identifier`
(`declarator`): the type each declared name of a typedef declaration denotes. -/
def typedefDeclares (env : TypeEnv) (d : SimpleDeclaration) : List (String × QualType) :=
  d.declarators.filterMap fun ide =>
    match (ide.declarator.declaratorId).introduces, associatedType env d.specs ide.declarator with
    | some n, some t => some (n, t)
    | _, _ => none

/-- Lookup of a name in a list of declared names and their types. -/
def lookupType : List (String × QualType) → String → Option QualType
  | [], _ => none
  | (m, t) :: rest, n => if n = m then some t else lookupType rest n

/-- A list of declared names has no duplicates if a name occurs in it with only
one type. -/
def NoDupNames (l : List (String × QualType)) : Prop :=
  ∀ p ∈ l, ∀ q ∈ l, p.1 = q.1 → p = q

theorem lookupType_of_mem (l : List (String × QualType)) (n : String) (t : QualType)
    (h : (n, t) ∈ l) (hd : NoDupNames l) : lookupType l n = some t := by
  induction l with
  | nil => cases h
  | cons p rest ih =>
    cases p with
    | mk m u =>
      rcases List.mem_cons.mp h with e | h'
      · obtain ⟨rfl, rfl⟩ := e
        simp [lookupType]
      · by_cases ee : n = m
        · have hdup := hd (m, u) (List.mem_cons_self ..) (n, t) (List.mem_cons_of_mem _ h') ee.symm
          cases hdup
          simp [lookupType]
        · simp only [lookupType, if_neg ee,
            ih h' (fun p hp q hq => hd p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))]

theorem lookupType_not_mem (l : List (String × QualType)) (n : String)
    (h : ∀ t, (n, t) ∉ l) : lookupType l n = none := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk m u =>
      simp only [lookupType]
      by_cases e : n = m
      · rw [if_pos e]; exact absurd (e ▸ List.mem_cons_self ..) (h u)
      · rw [if_neg e, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

/-- [dcl.typedef]/1: declaring type aliases: each declared name denotes the
type of its declarator, other names keep their type. -/
def declareAliases (env : TypeEnv) (d : SimpleDeclaration) : TypeEnv :=
  fun n => match lookupType (typedefDeclares env d) n with
    | some t => some t
    | none => env n

/-- [dcl.typedef]/1 example: `typedef int MILES, *KLICKSP;`. -/
def exampleMiles : SimpleDeclaration :=
  ⟨[], [.typedef, .definingType (.type (.simple (.keyword .int)))],
    [⟨.id (.name "MILES"), none⟩, ⟨.ptr (.id (.name "KLICKSP")), none⟩]⟩

/-- The type environment after the example. -/
def exampleMilesEnv : TypeEnv := declareAliases (fun _ => none) exampleMiles

/- The type of `distance` (`MILES distance;`) is `int` ... -/
#guard associatedType exampleMilesEnv ⟨[.definingType (.type (.simple (.typeName [] ⟨["MILES"]⟩)))], []⟩
    (.id (.name "distance")) == some QualType.int
/- ... and that of `metricp` (`extern KLICKSP metricp;`) is "pointer to `int`". -/
#guard associatedType exampleMilesEnv ⟨[.storage .extern, .definingType (.type (.simple (.typeName [] ⟨["KLICKSP"]⟩)))], []⟩
    (.id (.name "metricp")) == some (.mk {} (.pointer QualType.int))

/-- [dcl.typedef]/1: names not declared by the typedef keep their type: a
`typedef-name` does not introduce a new type the way a class or enum
declaration does. -/
theorem declareAliases_other (env : TypeEnv) (d : SimpleDeclaration) (n : String)
    (h : ∀ t, (n, t) ∉ typedefDeclares env d) : declareAliases env d n = env n := by
  simp only [declareAliases, lookupType_not_mem _ _ h]

/-- [dcl.typedef]/1: a declared alias denotes exactly the type of its declarator. -/
theorem declareAliases_declared (env : TypeEnv) (d : SimpleDeclaration) (n : String)
    (t : QualType) (h : (n, t) ∈ typedefDeclares env d) (hd : NoDupNames (typedefDeclares env d)) :
    declareAliases env d n = some t := by
  simp only [declareAliases, lookupType_of_mem _ _ _ h hd]

/-! ## [dcl.typedef]/2 `alias-declaration` -/

/-- An `alias-declaration` ([dcl.pre]/1 grammar). -/
structure AliasDeclaration where
  /-- The `identifier` following `using`. -/
  name : String
  /-- The `attribute-specifier-seq` following the `identifier`; it appertains
  to the type alias. -/
  attrs : AttrSeq
  /-- The `decl-specifier-seq` part of the `defining-type-id`. -/
  typeSpecs : List DeclSpecifier
  /-- The `declarator` part of the `defining-type-id`; its `declarator-id`
  names the alias. -/
  declarator : Declarator
  /-- Whether the alias-declaration is the `declaration` of a
  `template-declaration` (an alias template). -/
  inTemplateDeclaration : Bool
  deriving Inhabited

/-- [dcl.typedef]/2: the underlying type of the alias is the type associated
with the `defining-type-id`; the attributes following the `identifier`
appertain to the alias, not to this type. -/
def AliasDeclaration.underlyingType (env : TypeEnv) (a : AliasDeclaration) : Option QualType :=
  associatedType env ⟨a.typeSpecs, []⟩ a.declarator

/-- [dcl.typedef]/2: the alias's `declarator-id` is the alias name. -/
def AliasDeclaration.namesItself (a : AliasDeclaration) : Bool :=
  a.declarator.declaratorId.introduces == some a.name

/-- [dcl.typedef]/2: the alias's `declarator-id` names the alias. -/
theorem AliasDeclaration.namesItself_of_introduces (a : AliasDeclaration)
    (h : a.declarator.declaratorId.introduces = some a.name) : a.namesItself = true := by
  simp [AliasDeclaration.namesItself, h]

/-- [dcl.typedef]/2: the `typedef` declaration that has the same semantics as
the `alias-declaration`. -/
def AliasDeclaration.asTypedefDeclaration (a : AliasDeclaration) : SimpleDeclaration :=
  ⟨[], .typedef :: a.typeSpecs, [⟨a.declarator, none⟩]⟩

/-- [dcl.typedef]/2: the type denoted by the `decl-specifier-seq` of the
equivalent `typedef` declaration is that of the alias's `defining-type-id`. -/
theorem typeDenoted_cons_typedef (env : TypeEnv) (specs : List DeclSpecifier) :
    (DeclSpecifierSeq.mk (.typedef :: specs) []).typeDenoted env = (DeclSpecifierSeq.mk specs []).typeDenoted env := rfl

/-- [dcl.typedef]/2: the type associated with a declarator ignores the
`typedef` specifier of the sequence. -/
theorem associatedType_typedef_cons (env : TypeEnv) (specs : List DeclSpecifier) (d : Declarator) :
    associatedType env ⟨.typedef :: specs, []⟩ d = associatedType env ⟨specs, []⟩ d := rfl

/-- [dcl.typedef]/2: the equivalent `typedef` declaration declares the alias
name with the alias's underlying type, if any. -/
theorem typedefDeclares_asTypedef (env : TypeEnv) (a : AliasDeclaration)
    (h : a.declarator.declaratorId.introduces = some a.name) :
    typedefDeclares env a.asTypedefDeclaration =
      ((a.underlyingType env).map (fun t => [(a.name, t)])).getD [] := by
  simp only [typedefDeclares, AliasDeclaration.asTypedefDeclaration, List.filterMap_cons,
    List.filterMap_nil, h, AliasDeclaration.underlyingType, associatedType_typedef_cons]
  cases hu : associatedType env ⟨a.typeSpecs, []⟩ a.declarator <;> rfl

/-- [dcl.typedef]/2: a type alias has the same semantics as if introduced by
the `typedef` specifier: the name denotes the type the equivalent `typedef`
declaration gives it. -/
theorem alias_same_semantics (env : TypeEnv) (a : AliasDeclaration)
    (h : a.declarator.declaratorId.introduces = some a.name) (t : QualType) :
    AliasDeclaration.underlyingType env a = some t ↔
      typedefDeclares env a.asTypedefDeclaration = [(a.name, t)] := by
  rw [typedefDeclares_asTypedef env a h]
  cases hu : AliasDeclaration.underlyingType env a <;> simp

/-- [dcl.typedef]/2 example: `using handler_t = void (*)(int);` ... -/
def exampleHandler : AliasDeclaration :=
  ⟨"handler_t", [], [.definingType (.type (.simple (.keyword .void)))],
    .function [QualType.int] (.ptr (.id (.name "handler_t"))), false⟩

/- ... denotes `void (*)(int)`. -/
#guard exampleHandler.underlyingType (fun _ => none) ==
  some (.mk {} (.pointer (.mk {} (.function (.mk {} (.fundamental .void)) [QualType.int] false {} none false))))
#guard exampleHandler.namesItself

/-- [dcl.typedef]/2: the `defining-type-specifier-seq` of the `defining-type-id`
shall not define a class or enumeration if the `alias-declaration` is the
`declaration` of a `template-declaration`. -/
def AliasDeclaration.wf (a : AliasDeclaration) : Bool :=
  !a.inTemplateDeclaration || !a.typeSpecs.any (fun s => match s with
    | .definingType (.classSpec _) | .definingType (.enumSpec _) => true
    | _ => false)

/-- An alias template whose `defining-type-id` defines a class. -/
def exampleAliasTemplateDefiningClass : AliasDeclaration :=
  { exampleHandler with inTemplateDeclaration := true, typeSpecs := [.definingType (.classSpec (some "P"))] }

/- [dcl.typedef]/2: `template<class T> struct P { }; using cell = P<cell*>;` is
ill-formed in a template declaration that defines a class. -/
#guard !exampleAliasTemplateDefiningClass.wf
/- An alias template whose `defining-type-id` defines no class is fine. -/
#guard ({ exampleHandler with inTemplateDeclaration := true } : AliasDeclaration).wf
/- So is a plain alias to a class type. -/
#guard ({ exampleHandler with typeSpecs := [.definingType (.classSpec (some "P"))] } : AliasDeclaration).wf

/-- [dcl.typedef]/2: the alias's attributes appertain to the alias, not to the
underlying type: the type does not depend on them. -/
theorem underlyingType_attrs_independent (env : TypeEnv) (a : AliasDeclaration) :
    a.underlyingType env = ({ a with attrs := [] } : AliasDeclaration).underlyingType env := rfl

/-! ## [dcl.typedef]/3 `simple-template-id`s as `typedef-name`s -/

/-- What a `template-name` names ([temp.names]). -/
inductive TemplateKind where
  /-- A class template. -/
  | classTemplate
  /-- An alias template. -/
  | aliasTemplate
  /-- A type template template parameter. -/
  | typeTemplateTemplateParameter
  /-- A function template or anything else. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.typedef]/3: a `simple-template-id` is a `typedef-name` if its
`template-name` names an alias template or a type template template parameter
(a `simple-template-id` naming a class template specialization is a
`class-name`). -/
def isTypedefName (k : TemplateKind) : Bool :=
  k == .aliasTemplate || k == .typeTemplateTemplateParameter

/- [dcl.typedef]/3 checks. -/
#guard isTypedefName .aliasTemplate
#guard isTypedefName .typeTemplateTemplateParameter
#guard !isTypedefName .classTemplate

/-- The subject of a construct that must not be designated by a
`typedef-name` ([dcl.typedef]/3 note). -/
inductive TypedefForbiddenUse where
  /-- Subject of an `elaborated-type-specifier` ([dcl.type.elab]). -/
  | elaboratedTypeSpecifier
  /-- A class definition ([class]). -/
  | classDefinition
  /-- A constructor declaration ([class.ctor]). -/
  | constructorDeclaration
  /-- A destructor declaration ([class.dtor]). -/
  | destructorDeclaration
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.typedef]/3 note: a `typedef-name` used to identify the subject of an
`elaborated-type-specifier`, a class definition, a constructor declaration or
a destructor declaration makes the program ill-formed. -/
def typedefNameAllowedAs (k : TemplateKind) : TypedefForbiddenUse → Bool := fun _ => !isTypedefName k

/- [dcl.typedef]/3 example: `struct T * p;` is an error when `T` is a
`typedef-name` for `struct S`. -/
#guard !(typedefNameAllowedAs .aliasTemplate .elaboratedTypeSpecifier)

/-- [dcl.typedef]/3: a name that is not a `typedef-name` may be the subject of
all four constructs. -/
theorem typedefNameAllowedAs_all (k : TemplateKind) (h : ¬ isTypedefName k = true) (u : TypedefForbiddenUse) :
    typedefNameAllowedAs k u = true := by
  simp only [typedefNameAllowedAs]; simpa using h

/-! ## [dcl.typedef]/4 Typedef names for linkage purposes -/

/-- Whether a declared name has the unnamed type `C`, defined by the
declaration at hand. -/
def isOfDefinedUnnamed (definedByDeclaration : EntityId → Bool) (C : EntityId) (p : String × QualType) : Bool :=
  match p.2.ty with
  | .class_ c => c == C && definedByDeclaration C
  | .enum e => e == C && definedByDeclaration C
  | _ => false

/-- [dcl.typedef]/4: an unnamed class or enumeration `C` defined in a typedef
declaration has the first `typedef-name` declared by the declaration to be of
type `C` as its typedef name for linkage purposes ([basic.link]). -/
def typedefNameForLinkage (declared : List (String × QualType)) (definedByDeclaration : EntityId → Bool)
    (C : EntityId) : Option String :=
  ((declared.filter (isOfDefinedUnnamed definedByDeclaration C)).head?).map (·.1)

/-- The unnamed class of the [dcl.typedef]/4 example. -/
def exampleC : EntityId := ⟨7⟩

/-- The types declared by `typedef struct { } *ps, S;`. -/
def examplePsDeclared : List (String × QualType) :=
  [("ps", .mk {} (.pointer (.mk {} (.class_ exampleC)))), ("S", .mk {} (.class_ exampleC))]

/- `S` is the typedef name for linkage purposes: the first typedef-name
of type `C`. -/
#guard typedefNameForLinkage examplePsDeclared (fun _ => true) exampleC == some "S"

/- [dcl.typedef]/4 note: a typedef declaration involving a `lambda-expression`
does not itself define the associated closure type, so the closure type gets
no typedef name for linkage purposes. -/
#guard typedefNameForLinkage [("C", .mk {} (.class_ ⟨9⟩))] (fun _ => false) ⟨9⟩ == none

/-- [dcl.typedef]/4: the typedef name for linkage purposes, if any, is a
declared name whose type is the class the declaration defines. -/
theorem typedefNameForLinkage_mem (declared : List (String × QualType)) (defd : EntityId → Bool)
    (C : EntityId) (n : String) (h : typedefNameForLinkage declared defd C = some n) :
    ∃ t, (n, t) ∈ declared ∧ isOfDefinedUnnamed defd C (n, t) = true := by
  simp only [typedefNameForLinkage] at h
  cases hl : (declared.filter (isOfDefinedUnnamed defd C)) with
  | nil => rw [hl] at h; simp only [List.head?_nil, Option.map_none] at h; cases h
  | cons p ps =>
    rw [hl] at h
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h
    cases h
    have hm := List.mem_filter.1 (hl ▸ (List.mem_cons_self ..))
    exact ⟨p.2, hm.1, hm.2⟩

/-- [dcl.typedef]/4: the typedef name for linkage purposes is the *first* such
declared name. -/
theorem typedefNameForLinkage_first (declared : List (String × QualType)) (defd : EntityId → Bool)
    (C : EntityId) (n : String) (t : QualType)
    (h : (n, t) ∈ declared) (hc : isOfDefinedUnnamed defd C (n, t) = true)
    (hnone : ∀ m ∈ declared, m.1 ≠ n → ¬ (isOfDefinedUnnamed defd C m = true)) :
    typedefNameForLinkage declared defd C = some n := by
  induction declared with
  | nil => cases h
  | cons m rest ih =>
    by_cases hm : isOfDefinedUnnamed defd C m = true
    · have e : m.1 = n :=
        Classical.byContradiction fun ne => hnone m (List.mem_cons_self ..) ne hm
      simp only [typedefNameForLinkage, List.filter_cons_of_pos hm, List.head?_cons, Option.map_some, e]
    · have h' : (n, t) ∈ rest := by
        rcases List.mem_cons.mp h with e | h'
        · exact absurd (e ▸ hc) (by simpa using hm)
        · exact h'
      simp only [typedefNameForLinkage, List.filter_cons_of_neg hm]
      exact ih h' (fun k hk kn => hnone k (List.mem_cons_of_mem _ hk) kn)

/-! ## [dcl.typedef]/5 Unnamed classes with a typedef name for linkage purposes -/

mutual
  /-- A sequence of class members, right-nested so that [dcl.typedef]/5 can be
  applied recursively to member classes. -/
  inductive MemberSeq where
    /-- No more members. -/
    | nil
    /-- A member followed by the rest. -/
    | cons (m : Member) (rest : MemberSeq)
    deriving Inhabited

  /-- A member of a class ([class.mem]), for [dcl.typedef]/5. -/
  inductive Member where
    /-- A non-static data member. -/
    | nonStaticDataMember
    /-- A member enumeration. -/
    | memberEnumeration
    /-- A member class ([class.mem.local] nested class): the requirements of
    [dcl.typedef]/5 apply to it as well, so it carries its own members and flags. -/
    | memberClass (members : MemberSeq) (hasBaseClasses hasDefaultMemberInitializers containsLambda : Bool)
    /-- Any other member (member function, static member, ...). -/
    | other
    deriving Inhabited
end

mutual
  /-- All members of a sequence are eligible. -/
  def MemberSeq.eligible : MemberSeq → Bool
    | .nil => true
    | .cons m rest => m.eligible && rest.eligible

  /-- [dcl.typedef]/5: an unnamed class with a typedef name for linkage
  purposes shall not declare any members other than non-static data members,
  member enumerations or member classes, have no base classes or default
  member initializers, contain no `lambda-expression`; all member classes shall
  also satisfy these requirements (recursively). -/
  def Member.eligible : Member → Bool
    | .nonStaticDataMember | .memberEnumeration => true
    | .memberClass members bases dmi lambda => !bases && !dmi && !lambda && members.eligible
    | .other => false
end

/-- [dcl.typedef]/5: the requirements on the class itself, for a member class. -/
theorem Member.eligible_memberClass (members : MemberSeq) (bases dmi lambda : Bool)
    (h : (Member.memberClass members bases dmi lambda).eligible = true) :
    bases = false ∧ dmi = false ∧ lambda = false ∧ members.eligible = true := by
  simp only [Member.eligible, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp_all

/-- A class definition ([class]) with the properties [dcl.typedef]/5 names. -/
structure ClassDef where
  /-- The members. -/
  members : MemberSeq
  /-- Whether the class has base classes. -/
  hasBaseClasses : Bool
  /-- Whether the class has default member initializers. -/
  hasDefaultMemberInitializers : Bool
  /-- Whether the class contains a `lambda-expression`. -/
  containsLambda : Bool
  deriving Inhabited

/-- [dcl.typedef]/5: whether an unnamed class satisfies the requirements. -/
def ClassDef.eligible (c : ClassDef) : Bool :=
  !c.hasBaseClasses && !c.hasDefaultMemberInitializers && !c.containsLambda && c.members.eligible

/-- Builds a member sequence from a list. -/
def MemberSeq.ofList : List Member → MemberSeq
  | [] => .nil
  | m :: ms => .cons m (ofList ms)

/-- A class definition built from its members and flags. -/
def mkClass (members : List Member) (bases dmi lambda : Bool) : ClassDef :=
  { members := MemberSeq.ofList members, hasBaseClasses := bases, hasDefaultMemberInitializers := dmi, containsLambda := lambda }

/- [dcl.typedef]/5 checks. -/
#guard (mkClass [Member.nonStaticDataMember, Member.memberEnumeration] false false false).eligible
/- `typedef struct { int f() {} } X;`: member functions are not allowed. -/
#guard !(mkClass [Member.other] false false false).eligible
/- The requirements apply recursively to member classes. -/
#guard !(mkClass [Member.memberClass (MemberSeq.ofList [Member.other]) false false false] false false false).eligible
#guard (mkClass [Member.memberClass (MemberSeq.ofList [Member.nonStaticDataMember]) false false false] false false false).eligible
#guard !(mkClass [] true false false).eligible
#guard !(mkClass [] false true false).eligible
#guard !(mkClass [] false false true).eligible

/-- [dcl.typedef]/5: an eligible class has no base classes, no default member
initializers and no lambda. -/
theorem ClassDef.eligible_props (c : ClassDef) (h : c.eligible = true) :
    c.hasBaseClasses = false ∧ c.hasDefaultMemberInitializers = false ∧ c.containsLambda = false := by
  simp only [ClassDef.eligible, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp_all

/-- Membership of a member in a member sequence. -/
inductive MemberSeq.Mem (m : Member) : MemberSeq → Prop
  | head (rest : MemberSeq) : Mem m (.cons m rest)
  | tail (p : Member) (rest : MemberSeq) : Mem m rest → Mem m (.cons p rest)

/-- [dcl.typedef]/5: every member of an eligible class is eligible. -/
theorem MemberSeq.eligible_of_mem (seq : MemberSeq) (he : seq.eligible = true) {m : Member}
    (hm : seq.Mem m) : Member.eligible m = true := by
  induction hm with
  | head rest =>
    simp only [MemberSeq.eligible, Bool.and_eq_true] at he
    exact he.1
  | tail p rest hmem ih =>
    simp only [MemberSeq.eligible, Bool.and_eq_true] at he
    exact ih he.2

/-- [dcl.typedef]/5: every member of an eligible class is eligible. -/
theorem ClassDef.eligible_members (c : ClassDef) (h : c.eligible = true) {m : Member}
    (hm : c.members.Mem m) : Member.eligible m = true := by
  have h4 : c.members.eligible = true := by
    simp only [ClassDef.eligible, Bool.and_eq_true] at h
    simp_all
  exact MemberSeq.eligible_of_mem _ h4 hm

/-- [dcl.typedef]/5: a class whose members are all eligible and which has no
base classes, default member initializers or lambdas is eligible. -/
theorem ClassDef.eligible_of (c : ClassDef) (hb : c.hasBaseClasses = false)
    (hd : c.hasDefaultMemberInitializers = false) (hl : c.containsLambda = false)
    (hm : c.members.eligible = true) : c.eligible = true := by
  simp only [ClassDef.eligible, hb, hd, hl, hm, Bool.not_false, Bool.and_true]

/-! ## [dcl.friend]/1 -/

/-- [dcl.friend]/1: a friend declaration is one whose `decl-specifier-seq`
contains `friend`; the specifier is used to specify access to class members,
see [class.friend] for its effect. -/
def isFriendDeclaration (d : SimpleDeclaration) : Bool := d.specs.contains .friend

/-- [dcl.friend]/1: `friend` is one of the `decl-specifier`s of
[dcl.spec.general]/1, so it is subject to [dcl.spec.general]/2. -/
theorem friend_is_declSpecifier : [CppStd.Grammar.Sym.t "friend"] ∈ rule_declarations_16.alts := by
  simp [declSpecifier_alts]

/- [dcl.friend]/1: a friend declaration is recognized by its specifier
whatever else the sequence contains. -/
#guard isFriendDeclaration ⟨[], [.friend, .definingType (.type (.simple (.keyword .int)))], []⟩
#guard !isFriendDeclaration ⟨[], [.inline], []⟩

/-- A list containing a specifier counts it at least once. -/
theorem countP_friend_pos (l : List DeclSpecifier) (h : DeclSpecifier.friend ∈ l) :
    0 < l.countP (· == .friend) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e | h
    · rw [← e, List.countP_cons_of_pos (by simp)]
      exact Nat.succ_le_succ (Nat.zero_le _)
    · by_cases h' : (a == DeclSpecifier.friend) = true
      · simp only [List.countP_cons, h']
        exact Nat.succ_le_succ (Nat.zero_le _)
      · simp only [List.countP_cons, h']
        exact ih h

/-- [dcl.friend]/1: a friend declaration whose `decl-specifier-seq` is
well-formed per [dcl.spec.general]/2 contains `friend` exactly once. -/
theorem isFriendDeclaration_count (d : SimpleDeclaration) (h : atMostOneEach d.specs = true)
    (hf : isFriendDeclaration d = true) : d.specs.countP (· == .friend) = 1 := by
  have hf' : DeclSpecifier.friend ∈ d.specs := by
    simpa only [isFriendDeclaration, List.contains_iff_mem] using hf
  simp only [atMostOneEach, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.le_antisymm h.1.1 (Nat.succ_le_of_lt (countP_friend_pos _ hf'))

end CppStd.Declarations.Part01
