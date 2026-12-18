import CppStd.Expressions.Part02.IdUnqual

/-!
# [expr.prim.id.qual] Qualified names, [expr.prim.pack.index], [expr.prim.id.dtor]
-/

namespace CppStd.Expressions.Part02

/-! ## Grammar -/

/-- `splice-specifier` or `splice-specialization-specifier` ([expr.reflect]). -/
inductive SpliceScopeSpecifier where
  /-- `splice-specifier` -/
  | spliceSpec (sp : String)
  /-- `opt{template} splice-specialization-specifier` -/
  | spliceSpecSpec (tmpl : Bool) (sp : String) (args : List String)
  deriving Repr, DecidableEq, Inhabited

/-- The alternatives of `nested-name-specifier` ([expr.prim.id.qual]). -/
inductive NestedNameSpecifier where
  /-- `::` -/
  | global
  /-- `type-name ::` -/
  | typeName (tn : TypeName)
  /-- `namespace-name ::` -/
  | namespaceName (n : String)
  /-- `computed-type-specifier ::` -/
  | computedType (ct : String)
  /-- `splice-scope-specifier ::` -/
  | spliceScope (sp : SpliceScopeSpecifier)
  /-- `nested-name-specifier identifier ::` -/
  | identifier (nns : NestedNameSpecifier) (id : String)
  /-- `nested-name-specifier opt{template} simple-template-id ::` -/
  | templateId (nns : NestedNameSpecifier) (tmpl : Bool) (name : String) (args : List String)
  deriving Repr, DecidableEq, Inhabited

/-- `qualified-id`: `nested-name-specifier opt{template} unqualified-id`. -/
structure QualifiedName where
  nns : NestedNameSpecifier
  template : Bool
  unq : UnqualifiedId
  deriving Repr, DecidableEq, Inhabited

def NestedNameSpecifier.grammar : NestedNameSpecifier → List CppStd.Grammar.Sym
  | .global => [CppStd.Grammar.Sym.t "::"]
  | .typeName _ => [CppStd.Grammar.Sym.nt "type-name", CppStd.Grammar.Sym.t "::"]
  | .namespaceName _ => [CppStd.Grammar.Sym.nt "namespace-name", CppStd.Grammar.Sym.t "::"]
  | .computedType _ => [CppStd.Grammar.Sym.nt "computed-type-specifier", CppStd.Grammar.Sym.t "::"]
  | .spliceScope _ => [CppStd.Grammar.Sym.nt "splice-scope-specifier", CppStd.Grammar.Sym.t "::"]
  | .identifier _ _ => [CppStd.Grammar.Sym.nt "nested-name-specifier", CppStd.Grammar.Sym.nt "identifier", CppStd.Grammar.Sym.t "::"]
  | .templateId _ _ _ _ =>
      [CppStd.Grammar.Sym.nt "nested-name-specifier", .opt (CppStd.Grammar.Sym.t "template"),
        CppStd.Grammar.Sym.nt "simple-template-id", CppStd.Grammar.Sym.t "::"]

def SpliceScopeSpecifier.grammar : SpliceScopeSpecifier → List CppStd.Grammar.Sym
  | .spliceSpec _ => [CppStd.Grammar.Sym.nt "splice-specifier"]
  | .spliceSpecSpec _ _ _ =>
      [.opt (CppStd.Grammar.Sym.t "template"), CppStd.Grammar.Sym.nt "splice-specialization-specifier"]

def QualifiedName.grammar (_q : QualifiedName) : List CppStd.Grammar.Sym :=
  [.nt "nested-name-specifier", .opt (.t "template"), .nt "unqualified-id"]

def NestedNameSpecifier.witnesses : List NestedNameSpecifier :=
  [.global, .typeName "T", .namespaceName "N", .computedType "decltype(x)", .spliceScope (.spliceSpec "^^S"),
    .identifier .global "n", .templateId .global false "F" []]

theorem NestedNameSpecifier.witnesses_grammar :
    NestedNameSpecifier.witnesses.map NestedNameSpecifier.grammar = CppStd.Grammar.rule_expressions_4.alts := rfl

theorem nns_covers_rule : CoversRule NestedNameSpecifier.grammar CppStd.Grammar.rule_expressions_4 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [← NestedNameSpecifier.witnesses_grammar] at ha
    obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
    exact ⟨x, hx⟩
  · intro x
    cases x <;> simp only [NestedNameSpecifier.grammar] <;> decide

def SpliceScopeSpecifier.witnesses : List SpliceScopeSpecifier :=
  [.spliceSpec "^^S", .spliceSpecSpec true "^^T" []]

theorem SpliceScopeSpecifier.witnesses_grammar :
    SpliceScopeSpecifier.witnesses.map SpliceScopeSpecifier.grammar = CppStd.Grammar.rule_expressions_5.alts := rfl

theorem spliceScopeSpecifier_covers_rule :
    CoversRule SpliceScopeSpecifier.grammar CppStd.Grammar.rule_expressions_5 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [← SpliceScopeSpecifier.witnesses_grammar] at ha
    obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
    exact ⟨x, hx⟩
  · intro x
    cases x <;> simp only [SpliceScopeSpecifier.grammar] <;> decide

/-- The single alternative of `qualified-id`. -/
theorem qualifiedName_grammar :
    QualifiedName.grammar default = CppStd.Grammar.rule_expressions_3.alts.head! := rfl

/-! ## [expr.prim.id.qual]/1: component names -/

/-- [expr.prim.id.qual]/1: the component names of a nested-name-specifier are
its identifier (if any) and those of its type-name, namespace-name,
simple-template-id, and/or nested-name-specifier. -/
def NestedNameSpecifier.componentNames : NestedNameSpecifier → List String
  | .global => []
  | .typeName tn => [tn]
  | .namespaceName n => [n]
  | .computedType _ => []
  | .spliceScope _ => []
  | .identifier nns id => nns.componentNames ++ [id]
  | .templateId nns _ name _ => nns.componentNames ++ [name]

/-- [expr.prim.id.qual]/1: the component names of a qualified-id are those of
its nested-name-specifier and unqualified-id. -/
def QualifiedName.componentNames (q : QualifiedName) : List String :=
  q.nns.componentNames ++ q.unq.componentNames

/-- The terminal name of a qualified-id is its component name that appears
lexically last: that of the unqualified-id if it has one, otherwise the last
component name of the nested-name-specifier. -/
def QualifiedName.terminalName? (q : QualifiedName) : Option String :=
  q.componentNames.getLast?

theorem qualifiedName_terminalName (q : QualifiedName) :
    q.terminalName? = q.unq.componentName?.orElse (fun _ => q.nns.componentNames.getLast?) := by
  simp only [QualifiedName.terminalName?, QualifiedName.componentNames, componentNames_eq]
  cases q.unq.componentName? <;> simp

example : (QualifiedName.mk (NestedNameSpecifier.identifier (.typeName "A") "B") false
    (UnqualifiedId.identifier "m")).componentNames = ["A", "B", "m"] := rfl
example : (QualifiedName.mk .global false (UnqualifiedId.identifier "m")).componentNames = ["m"] := rfl

/-! ## [expr.prim.id.qual]/2: splice-scope-specifiers -/

/-- [expr.prim.id.qual]/2: the keyword `template` may only be omitted from the
form `opt{template} splice-specialization-specifier ::` when the
splice-specialization-specifier is preceded by `typename`. -/
def spliceScopeSpecifierWellFormed (sp : SpliceScopeSpecifier) (hasTemplate : Bool)
    (precededByTypename : Bool) : Bool :=
  match sp with
  | .spliceSpec _ => true
  | .spliceSpecSpec .. => hasTemplate || precededByTypename

/-- A splice-specifier or splice-specialization-specifier that is immediately
followed by `::` or preceded by `typename` is never interpreted as part of a
splice-expression ([expr.prim.splice]/1); it is a splice-scope-specifier only
when it is part of a `nested-name-specifier`. -/
def isSpliceScopeSpecifier (followedByScope : Bool) : Bool := followedByScope

namespace SpliceScopeExample

/-- `template [:^^TCls:]<2>::s`: `template` present. -/
example : spliceScopeSpecifierWellFormed (.spliceSpecSpec false "^^TCls" ["2"]) true false = true := by decide
/-- `typename [:^^TCls:]<3>::type v3 = 3;`: `template` omitted, preceded by `typename`. -/
example : spliceScopeSpecifierWellFormed (.spliceSpecSpec false "^^TCls" ["3"]) false true = true := by decide
/-- `typename template [:^^TCls:]<3>::type v5 = 5;`: both. -/
example : spliceScopeSpecifierWellFormed (.spliceSpecSpec true "^^TCls" ["3"]) true true = true := by decide
/-- `[:^^TCls:]<3>::type v6 = 6;`: error, unexpected `<`. -/
example : spliceScopeSpecifierWellFormed (.spliceSpecSpec false "^^TCls" ["3"]) false false = false := by decide
/-- `[:^^TCls:]::s`: a plain splice-specifier needs no `template`. -/
example : spliceScopeSpecifierWellFormed (.spliceSpec "^^S") false false = true := by decide

end SpliceScopeExample

theorem spliceScopeSpecifierWellFormed_iff (sp : SpliceScopeSpecifier) (t n : Bool) :
    spliceScopeSpecifierWellFormed sp t n = true ↔
      (∃ s, sp = .spliceSpec s) ∨ (∃ b s a, sp = .spliceSpecSpec b s a ∧ (t = true ∨ n = true)) := by
  cases sp with
  | spliceSpec s => simp [spliceScopeSpecifierWellFormed]
  | spliceSpecSpec b s a =>
      simp only [spliceScopeSpecifierWellFormed, Bool.or_eq_true]
      constructor
      · intro h; exact Or.inr ⟨b, s, a, rfl, h⟩
      · intro h
        rcases h with ⟨_, hs⟩ | ⟨_, _, _, he, h'⟩
        · exact absurd hs (by intro hc; cases hc)
        · cases he; exact h'

/-! ## [expr.prim.id.qual]/3: declarative nested-name-specifiers -/

/-- The syntactic positions that make a nested-name-specifier declarative. -/
inductive DeclarativePosition where
  /-- Part of a class-head-name ([class.pre]). -/
  | classHeadName
  /-- Part of an enum-head-name ([dcl.enum]). -/
  | enumHeadName
  /-- Part of a qualified-id that is the id-expression of a declarator-id
  ([dcl.decl.general]). -/
  | declaratorId
  /-- Part of an elaborated-type-specifier of an explicit instantiation
  ([temp.explicit]). -/
  | explicitInstantiation
  /-- Part of a declarative nested-name-specifier. -/
  | ofNested : DeclarativePosition → DeclarativePosition
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.id.qual]/3: a nested-name-specifier is declarative if it is part
of one of the listed constructs. -/
def isDeclarative : Option DeclarativePosition → Bool
  | some _ => true
  | none => false

/-- A declarative nested-name-specifier shall not have a computed-type-specifier
or a splice-scope-specifier. -/
def NestedNameSpecifier.hasComputedOrSpliceScope : NestedNameSpecifier → Bool
  | .global => false
  | .typeName _ => false
  | .namespaceName _ => false
  | .computedType _ => true
  | .spliceScope _ => true
  | .identifier nns _ => nns.hasComputedOrSpliceScope
  | .templateId nns _ _ _ => nns.hasComputedOrSpliceScope

/-- [expr.prim.id.qual]/3: well-formedness of the nested-name-specifier `n`
used at position `pos`. -/
def declarativeNnsWellFormed (pos : Option DeclarativePosition) (n : NestedNameSpecifier) : Bool :=
  !isDeclarative pos || !n.hasComputedOrSpliceScope

/-- [expr.prim.id.qual]/3: a declaration that uses a declarative
nested-name-specifier shall be a friend declaration or inhabit a scope that
contains the entity being redeclared or specialized. -/
def declarationWithDeclarativeNnsWellFormed (pos : Option DeclarativePosition) (isFriend : Bool)
    (scopeContainsEntity : Bool) : Bool :=
  !isDeclarative pos || isFriend || scopeContainsEntity

theorem declarativeNns_transparent (n : NestedNameSpecifier) (pos : Option DeclarativePosition) :
    declarativeNnsWellFormed pos (.identifier n "x") = declarativeNnsWellFormed pos n := by
  simp [declarativeNnsWellFormed, NestedNameSpecifier.hasComputedOrSpliceScope]

/-- A declarative nested-name-specifier cannot start with `decltype(...)::`. -/
example : declarativeNnsWellFormed (some .classHeadName) (.computedType "decltype(0)") = false := by decide
example : declarativeNnsWellFormed (some .classHeadName) (.typeName "A") = true := by decide
example : declarativeNnsWellFormed none (.computedType "decltype(0)") = true := by decide
/-- Redeclaring `N::f` outside of `N` requires a friend declaration. -/
example : declarationWithDeclarativeNnsWellFormed (some (.ofNested .declaratorId)) false false = false := by decide
example : declarationWithDeclarativeNnsWellFormed (some (.ofNested .declaratorId)) true false = true := by decide
example : declarationWithDeclarativeNnsWellFormed (some (.ofNested .declaratorId)) false true = true := by decide

/-! ## [expr.prim.id.qual]/4: the entity designated by a nested-name-specifier -/

/-- The kinds of template a nested-name-specifier can nominate. -/
inductive TemplateKind where
  | classTemplate
  | functionTemplate
  | aliasTemplate
  | variableTemplate
  deriving Repr, DecidableEq, Inhabited

/-- An entity that name lookup can find ([basic.lookup.qual]). -/
inductive Entity where
  /-- A namespace; `global` for the global namespace. -/
  | namespace_ (global : Bool)
  /-- A type; `isClassOrEnum` is `true` for class and enumeration types. -/
  | type_ (id : EntityId) (isClassOrEnum : Bool)
  /-- A template. -/
  | template_ (id : EntityId) (kind : TemplateKind)
  /-- Any other entity (function, variable, ...). -/
  | other (id : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- What name lookup needs to know about templates ([temp.tempnames], [temp.spec.partial], [temp.over.link]). -/
structure NameEnv where
  /-- Qualified name lookup of an identifier or type-name. -/
  lookup : String → Option Entity
  /-- Whether a computed-type-specifier designates a class or enumeration type. -/
  computedTypeIsClassOrEnum : String → Bool
  /-- Whether a template argument list involves a template parameter. -/
  involvesTemplateParameter : List String → Bool
  /-- Whether `A` is the template argument list of the template-head `H` and `H` is equivalent to the template-head of `T`. -/
  isPrimaryTemplateHead : EntityId → List String → Bool
  /-- A more-specialized class template specialization ([temp.spec.partial]) for a template argument list, if any. -/
  specializedSpecialization : EntityId → List String → Option EntityId
  /-- The class or enumeration type denoted by an alias template specialization. -/
  aliasSpecializationDenotes : EntityId → List String → Option EntityId
  /-- The underlying entity of a class template specialization. -/
  classTemplateSpecialization : EntityId → List String → EntityId

/-- What a nested-name-specifier designates, or why it is ill-formed. -/
inductive Designated where
  /-- A namespace. -/
  | namespace_ (global : Bool)
  /-- A class or enumeration type. -/
  | classOrEnum (id : EntityId) (isClass : Bool)
  /-- The primary template of a class template. -/
  | primaryTemplate (id : EntityId)
  /-- A more-specialized class template specialization ([temp.spec.partial]). -/
  | specializedSpecialization (id : EntityId) (args : List String)
  /-- A class template specialization. -/
  | classTemplateSpecialization (id : EntityId) (args : List String)
  /-- Any other designated entity. -/
  | entity (e : Entity)
  /-- The nested-name-specifier is ill-formed. -/
  | illFormed (reason : String)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.id.qual]/4: the entity designated by a nested-name-specifier,
determined by its form. `declarative` tells whether the nested-name-specifier is
declarative. -/
def nnsDesignates (env : NameEnv) (declarative : Bool) : NestedNameSpecifier → Designated
  | .global => .namespace_ true
  | .typeName tn =>
      match env.lookup tn with
      | some (.type_ id c) => .classOrEnum id c
      | some e => .entity e
      | none => .illFormed ("undeclared type-name " ++ tn)
  | .namespaceName n =>
      match env.lookup n with
      | some e => .entity e
      | none => .illFormed ("undeclared namespace-name " ++ n)
  | .computedType ct =>
      if env.computedTypeIsClassOrEnum ct then
        match env.lookup ct with
        | some (.type_ id c) => .classOrEnum id c
        | some e => .entity e
        | none => .illFormed ("undeclared computed-type-specifier " ++ ct)
      else .illFormed ("computed-type-specifier " ++ ct ++ " is not a class or enumeration type")
  | .spliceScope (.spliceSpec sp) =>
      match env.lookup sp with
      | some (.type_ id c) => if c then .classOrEnum id c else .illFormed ("splice-specifier " ++ sp ++ " is not a class, enumeration or namespace")
      | some (.namespace_ g) => .entity (.namespace_ g)
      | some _ => .illFormed ("splice-specifier " ++ sp ++ " is not a class, enumeration or namespace")
      | none => .illFormed ("undeclared splice-specifier " ++ sp)
  | .spliceScope (.spliceSpecSpec _ sp args) =>
      match env.lookup sp with
      | some (.template_ id .classTemplate) =>
          .classTemplateSpecialization (env.classTemplateSpecialization id args) args
      | some (.template_ id .aliasTemplate) =>
          match env.aliasSpecializationDenotes id args with
          | some t => .classOrEnum t true
          | none => .illFormed ("alias template specialization " ++ sp ++ " does not denote a class or enumeration type")
      | some _ => .illFormed ("splice-specifier " ++ sp ++ " does not designate a class template or alias template")
      | none => .illFormed ("undeclared splice-specifier " ++ sp)
  | .identifier nns id =>
      match nnsDesignates env declarative nns with
      | .namespace_ _ =>
          match env.lookup id with
          | some e => .entity e
          | none => .illFormed ("undeclared identifier " ++ id ++ " in namespace")
      | _ => .illFormed "nested-name-specifier does not designate a namespace"
  | .templateId nns _ name args =>
      match nnsDesignates env declarative nns with
      | .namespace_ _ =>
          if declarative && env.involvesTemplateParameter args then
            match env.lookup name with
            | some (.template_ id .classTemplate) =>
                if env.isPrimaryTemplateHead id args then .primaryTemplate id
                else match env.specializedSpecialization id args with
                  | some p => .specializedSpecialization p args
                  | none => .illFormed "no specialization with an equivalent template argument list"
            | some _ => .illFormed ("template " ++ name ++ " nominated by a declarative nested-name-specifier is not a class template")
            | none => .illFormed ("undeclared template " ++ name)
          else
            match env.lookup name with
            | some e@(.template_ _ _) =>
                if declarative then .entity e
                else .illFormed ("nested-name-specifier " ++ name ++ " designates a template but is not declarative")
            | some e => .entity e
            | none => .illFormed ("undeclared template " ++ name)
      | _ => .illFormed "nested-name-specifier does not designate a namespace"

/-- `::` designates the global namespace. -/
theorem nnsDesignates_global (env : NameEnv) (d : Bool) :
    nnsDesignates env d .global = .namespace_ true := rfl

namespace NnsExample

/-- `template<int V> struct TCls { static constexpr int s = V; using type = int; };` -/
def tc : EntityId := ⟨41⟩
def TCls : Entity := .template_ tc .classTemplate
def intTy : Entity := .type_ ⟨42⟩ false

def env : NameEnv where
  lookup := fun n => match n with
    | "TCls" => some TCls
    | "int" => some intTy
    | _ => none
  computedTypeIsClassOrEnum := fun _ => false
  involvesTemplateParameter := fun a => a.any (fun s => s == "?")
  isPrimaryTemplateHead := fun _ a => a == ["?"]
  specializedSpecialization := fun _ a => if a == ["2", "?"] then some ⟨43⟩ else none
  aliasSpecializationDenotes := fun _ _ => none
  classTemplateSpecialization := fun _ a => ⟨100 + a.length⟩

example : env.involvesTemplateParameter ["?"] = true := by decide
example : env.involvesTemplateParameter ["1"] = false := by decide
example : (env.lookup "TCls") = some TCls := by decide
example : env.specializedSpecialization tc ["2", "?"] = some ⟨43⟩ := by decide

/-- A declarative nested-name-specifier `TCls<2, ?>::` with a template parameter
nominates a more specialized specialization of `TCls` (if there is one). -/
example : nnsDesignates env true (.templateId .global true "TCls" ["2", "?"]) =
    .specializedSpecialization ⟨43⟩ ["2", "?"] := by decide
/-- With the template argument list of the template-head, it nominates the primary template. -/
example : nnsDesignates env true (.templateId .global true "TCls" ["?"]) = .primaryTemplate tc := by decide
/-- Without a matching more-specialized specialization the program is ill-formed. -/
example : nnsDesignates env true (.templateId .global true "TCls" ["3", "?"]) =
    .illFormed "no specialization with an equivalent template argument list" := by decide
/-- Not declarative: a template shall not be designated. -/
example : nnsDesignates env false (.templateId .global true "TCls" ["1"]) =
    .illFormed "nested-name-specifier TCls designates a template but is not declarative" := rfl
/-- A non-template name is fine. -/
example : nnsDesignates env false (.identifier .global "int") = .entity intTy := rfl

end NnsExample

/-! ## [expr.prim.id.qual]/5: prohibited forms -/

/-- Whether an unqualified-id is `~ computed-type-specifier`. -/
def UnqualifiedId.isDtorComputed : UnqualifiedId → Bool
  | .dtorComputedType _ => true
  | _ => false

/-- Whether an unqualified-id is `~ type-name`. -/
def UnqualifiedId.isDtorTypeName : UnqualifiedId → Bool
  | .dtorTypeName _ => true
  | _ => false

/-- Whether a nested-name-specifier is `computed-type-specifier ::`. -/
def NestedNameSpecifier.isComputed : NestedNameSpecifier → Bool
  | .computedType _ => true
  | _ => false

/-- [expr.prim.id.qual]/5: a qualified-id shall not be of the form
`nested-name-specifier opt{template} ~ computed-type-specifier` nor of the form
`computed-type-specifier :: ~ type-name`. -/
def qualifiedIdWellFormed (q : QualifiedName) : Bool :=
  !q.unq.isDtorComputed && !(q.nns.isComputed && q.unq.isDtorTypeName)

/-- Equivalent, spelled out. -/
theorem qualifiedIdWellFormed_iff (q : QualifiedName) :
    qualifiedIdWellFormed q = true ↔
      (∀ c, q.unq ≠ .dtorComputedType c) ∧
        ∀ c t, q.nns ≠ .computedType c ∨ q.unq ≠ .dtorTypeName t := by
  obtain ⟨n, _, u⟩ := q
  simp only [qualifiedIdWellFormed, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [hc] at h1
      simp [UnqualifiedId.isDtorComputed] at h1
    · intro c t
      rcases Classical.em (n = .computedType c) with hc | hc
      · subst hc
        right
        intro ht
        subst ht
        simp only [NestedNameSpecifier.isComputed, UnqualifiedId.isDtorTypeName] at h2
        exact Bool.noConfusion h2
      · exact Or.inl hc
  · rintro ⟨h1, h2⟩
    constructor
    · cases u with
      | dtorComputedType c =>
          simp only [UnqualifiedId.isDtorComputed]
          exact absurd rfl (h1 c)
      | _ => simp [UnqualifiedId.isDtorComputed]
    · cases n with
      | computedType c =>
          cases u with
          | dtorTypeName t =>
              simp only [NestedNameSpecifier.isComputed, UnqualifiedId.isDtorTypeName]
              rcases h2 c t with h | h <;> exact absurd rfl h
          | _ => simp [UnqualifiedId.isDtorTypeName]
      | _ => simp [NestedNameSpecifier.isComputed]

/-! ## [expr.prim.id.qual]/6–/9: result, type, value category -/

/-- [expr.prim.id.qual]/6: the result of a qualified-id is the entity it
denotes, found by qualified name lookup ([basic.lookup.qual]). -/
def QualifiedName.result (env : NameEnv) (declarative : Bool) (q : QualifiedName) : Designated :=
  match nnsDesignates env declarative q.nns with
  | .namespace_ _ => match env.lookup (q.unq.componentName?.getD "") with
    | some e => .entity e
    | none => .illFormed ("undeclared " ++ (q.unq.componentName?.getD ""))
  | d => d

/-- What the qualified-id denotes, for the type and value category rules. -/
inductive QualifiedTarget where
  /-- A function; `nonStatic` for a non-static member function, which is only
  designated when `operandOfAmpersand`. -/
  | function (nonStatic : Bool) (operandOfAmpersand : Bool)
  /-- A variable. -/
  | variable
  /-- A structured binding ([dcl.struct.bind]). -/
  | structuredBinding
  /-- A data member. -/
  | dataMember
  /-- Any other entity (enumerator, template parameter object, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- The entity description for the contract predicate rule. -/
def QualifiedTarget.asDenotedEntity (declaredType : QualType) : QualifiedTarget → DenotedEntity
  | .variable => DenotedEntity.of .variable declaredType
  | .structuredBinding => DenotedEntity.of .structuredBinding declaredType
  | _ => DenotedEntity.of .other declaredType

/-- [expr.prim.id.qual]/7–/8: within the predicate of a contract assertion
`C`, a qualified-id naming a variable declared outside of `C` of object type
`T`, a variable declared outside of `C` of type "reference to `T`", or a
structured binding of type `T` whose corresponding variable is declared
outside of `C`, has type `const T`; otherwise the type is that of the result. -/
def qualifiedIdType (inContractPredicate : Bool) (declaredOutside : Bool) (target : QualifiedTarget)
    (declaredType : QualType) : QualType :=
  match DenotedEntity.contractType inContractPredicate declaredOutside (target.asDenotedEntity declaredType) with
  | some T => T
  | none => declaredType

/-- [expr.prim.id.qual]/9: the result is an lvalue if the designated member is a
function other than a non-static member function, a non-static member function
that is the operand of a unary `&`, a variable, a structured binding, or a data
member; and a prvalue otherwise. -/
def qualifiedIdCategory : QualifiedTarget → ValueCategory
  | .function nonStatic amp => if !nonStatic || amp then .lvalue else .prvalue
  | .variable | .structuredBinding | .dataMember => .lvalue
  | .other => .prvalue

/-- `S::m` for a non-static member function `m` that is not the operand of `&`
is a prvalue (and ill-formed, see [expr.prim.id.general]/4). -/
example : qualifiedIdCategory (.function true false) = .prvalue := by decide
/-- `&S::f` designates `f` as an lvalue. -/
example : qualifiedIdCategory (.function true true) = .lvalue := by decide
/-- `S::s` for a static member function is an lvalue. -/
example : qualifiedIdCategory (.function false false) = .lvalue := by decide
/-- `S::x` for a data member is an lvalue. -/
example : qualifiedIdCategory .dataMember = .lvalue := by decide
/-- An enumerator or template parameter object is a prvalue. -/
example : qualifiedIdCategory .other = .prvalue := by decide

theorem qualifiedIdCategory_iff (t : QualifiedTarget) :
    qualifiedIdCategory t = .lvalue ↔
      (∃ ns, t = .function ns true) ∨ t = .function false false ∨ t = .variable ∨
        t = .structuredBinding ∨ t = .dataMember := by
  cases t with
  | function ns amp =>
      cases ns <;> cases amp <;> simp [qualifiedIdCategory]
  | _ => simp [qualifiedIdCategory]

/-- Within a contract predicate, a variable declared outside the assertion
has type `const T` ([expr.prim.id.qual]/7). -/
example : qualifiedIdType true true .variable intT = qualifyConst intT := rfl
/-- Outside of a contract predicate the type of the result is used. -/
example : qualifiedIdType false true .variable intT = intT := rfl
example : qualifiedIdType true false .variable intT = intT := rfl

/-! ## [expr.prim.pack.index] Pack indexing expressions -/

def PackIndexExpr.grammar : List CppStd.Grammar.Sym :=
  [.nt "id-expression", .t "...", .t "[", .nt "constant-expression", .t "]"]

/-- The single alternative of `pack-index-expression`. -/
theorem packIndexExpr_grammar :
    PackIndexExpr.grammar = CppStd.Grammar.rule_expressions_6.alts.head! := rfl

/-- A pack-index-expression `P...[V]`. -/
structure PackIndexExpr where
  /-- The id-expression `P`. -/
  pack : String
  /-- `P` is an identifier. -/
  PIsIdentifier : Bool
  /-- `P` denotes a pack. -/
  PDenotesPack : Bool
  /-- The constant-expression is a converted constant expression of type
  `std::size_t` ([expr.const.const]) whose value is `index`. -/
  isConvertedConstExprOfSizeT : Bool
  /-- The value `V` of the constant-expression, termed the index. -/
  index : Nat
  /-- `sizeof...(P)`. -/
  packSize : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.pack.index]/1–/2: `P` shall be an identifier that denotes a
pack, and the constant-expression shall be a converted constant expression of
type `std::size_t` whose value `V` satisfies `0 ≤ V < sizeof...(P)`. -/
def PackIndexExpr.wellFormed (p : PackIndexExpr) : Bool :=
  p.PIsIdentifier && p.PDenotesPack && p.isConvertedConstExprOfSizeT && p.index < p.packSize

theorem PackIndexExpr.wellFormed_bounds (p : PackIndexExpr) (h : p.wellFormed = true) :
    0 ≤ p.index ∧ p.index < p.packSize := by
  simp only [PackIndexExpr.wellFormed, Bool.and_eq_true] at h
  exact ⟨Nat.zero_le _, of_decide_eq_true h.2⟩

/-- [expr.prim.pack.index]/4: a pack-index-expression denotes the `V`th
element of the pack. -/
def PackIndexExpr.element (p : PackIndexExpr) (pack : List α) (h : p.index < pack.length) : α :=
  pack.get ⟨p.index, h⟩

/-- The designated element is the element at position `V`. -/
theorem PackIndexExpr.element_eq_get (p : PackIndexExpr) (pack : List α) (h : p.index < pack.length) :
    p.element pack h = pack.get ⟨p.index, h⟩ := rfl

/-- Example: `T...[1]` for `T = {int, char, double}` denotes `char`. -/
example : (⟨"T", true, true, true, 1, 3⟩ : PackIndexExpr).element
    [intT, .unqual (.fundamental .char), .unqual (.fundamental .double)] (by decide) =
    .unqual (.fundamental .char) := rfl

/-- An index out of range makes the expression ill-formed. -/
example : (⟨"T", true, true, true, 3, 3⟩ : PackIndexExpr).wellFormed = false := by decide
/-- An index that is not of type `std::size_t` or not a constant expression. -/
example : (⟨"T", true, true, false, 0, 3⟩ : PackIndexExpr).wellFormed = false := by decide

/-- [expr.prim.pack.index]/3, [expr.prim.fold]/3: expressions that are pack
expansions ([temp.variadic]). -/
inductive PackExpansion where
  /-- A pack-index-expression. -/
  | packIndex (p : PackIndexExpr)
  /-- A fold expression. -/
  | fold
  /-- Any other expression. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- Whether an expression is a pack expansion. -/
def isPackExpansion : PackExpansion → Bool
  | .packIndex _ | .fold => true
  | .other => false

theorem isPackExpansion_iff (e : PackExpansion) :
    isPackExpansion e = true ↔ (∃ p, e = .packIndex p) ∨ e = .fold := by
  cases e <;> simp [isPackExpansion]

/-! ## [expr.prim.id.dtor] Destruction -/

/-- Whether an id-expression of the form `~T` names a destructor or a pseudo-destructor. -/
inductive DtorKind where
  /-- `T` is a class type: the id-expression names the destructor of `T` ([class.dtor]). -/
  | destructor
  /-- Otherwise: the id-expression names a pseudo-destructor. -/
  | pseudoDestructor
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.id.dtor]/1. -/
def dtorKind (T : QualType) : DtorKind :=
  if T.ty.isClass then .destructor else .pseudoDestructor

theorem dtorKind_iff (T : QualType) : dtorKind T = .destructor ↔ T.ty.isClass = true := by
  simp [dtorKind]

example : dtorKind (.unqual (.class_ ⟨1⟩)) = .destructor := by decide
example : dtorKind intT = .pseudoDestructor := by decide

/-- The use of a pseudo-destructor `E.T::~T()`. -/
structure PseudoDtorUse where
  /-- The type `T`. -/
  T : QualType
  /-- The id-expression appears as the right operand of a (possibly parenthesized) class-member-access-expression. -/
  isRightOperandOfMemberAccess : Bool
  /-- That class-member-access-expression forms the postfix-expression of a function-call-expression. -/
  isFunctionCallPostfix : Bool
  deriving Inhabited

/-- [expr.prim.id.dtor]/2: for a pseudo-destructor, `T` shall be a scalar type
and the id-expression shall appear as the right operand of a (possibly
parenthesized) class-member-access-expression that forms the
postfix-expression of a function-call-expression. -/
def PseudoDtorUse.wellFormed (u : PseudoDtorUse) : Bool :=
  u.T.ty.isScalar && u.isRightOperandOfMemberAccess && u.isFunctionCallPostfix

theorem PseudoDtorUse_wellFormed_iff (u : PseudoDtorUse) :
    u.wellFormed = true ↔ u.T.ty.isScalar = true ∧ u.isRightOperandOfMemberAccess = true ∧
      u.isFunctionCallPostfix = true := by
  simp only [PseudoDtorUse.wellFormed, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- Lifetime of an object, for the example of [expr.prim.id.dtor]/3. -/
inductive ObjectState where
  | alive
  /-- The object's lifetime has ended ([basic.life]). -/
  | destroyed
  deriving Repr, DecidableEq, Inhabited

/-- Effect of an explicit destructor call on an object ([expr.call], [basic.life]):
a live object is destroyed (defined behavior); destroying an object whose
lifetime has already ended has undefined behavior. -/
def callDestructorOn (s : ObjectState) : BehaviorClass × ObjectState :=
  match s with
  | .alive => ⟨.defined, .destroyed⟩
  | .destroyed => ⟨.undefined, .destroyed⟩

/-- The pseudo-destructor call `0.T::~T()` has no effect. -/
def callPseudoDtorOn (s : ObjectState) : BehaviorClass × ObjectState := ⟨.defined, s⟩

namespace DtorExample

/-- `pc->C::~C2();` — OK, destroys `*pc`. -/
example : (callDestructorOn .alive).2 = .destroyed := rfl
/-- `C().C::~C();` — the temporary is destroyed by the call and destroyed again
at the end of the full-expression: undefined behavior. -/
example : (callDestructorOn (callDestructorOn .alive).2).1 = .undefined := rfl
/-- `0.T::~T();` — OK, no effect. -/
example : callPseudoDtorOn .alive = ⟨.defined, .alive⟩ := rfl
/-- `using T = int;` a scalar type: the pseudo-destructor use is well-formed. -/
example : (⟨intT, true, true⟩ : PseudoDtorUse).wellFormed = true := by decide
/-- A class type cannot be the type of a pseudo-destructor use. -/
example : (⟨.unqual (.class_ ⟨1⟩), true, true⟩ : PseudoDtorUse).wellFormed = false := by decide
/-- Not the postfix-expression of a call: ill-formed. -/
example : (⟨intT, true, false⟩ : PseudoDtorUse).wellFormed = false := by decide

end DtorExample

end CppStd.Expressions.Part02
