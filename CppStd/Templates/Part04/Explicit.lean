import CppStd.Templates.Part04.Inst

/-!
# [temp.explicit] Explicit instantiation
-/

namespace CppStd.Templates.Part04

open CppStd.Grammar

/-! ## /1: what can be explicitly instantiated -/

/-- [temp.explicit]/1: a class, function, variable, or member template
specialization can be explicitly instantiated from its template; a member
function, member class or static data member of a class template can be
explicitly instantiated from the member definition associated with its class
template. (A member enumeration is not listed.) -/
def explicitlyInstantiable : Templated → Bool
  | .template _ => true
  | .memberTemplate _ => true
  | .memberOfClassTemplate .function => true
  | .memberOfClassTemplate .class_ => true
  | .memberOfClassTemplate .staticDataMember => true
  | .memberOfClassTemplate .enumeration => false

/-- [temp.explicit]/1: the only kind of templated entity for which the
paragraph grants no explicit instantiation is a member enumeration of a
class template. -/
theorem explicitlyInstantiable_iff (t : Templated) :
    explicitlyInstantiable t = false ↔ t = .memberOfClassTemplate .enumeration := by
  rcases t with (k | k | k) <;> cases k <;> simp [explicitlyInstantiable]

/-! ## /2: syntax and the two forms -/

/-- [temp.explicit]/2: the grammar rule
`explicit-instantiation: externₒₚₜ template declaration`, as extracted from
the draft. -/
def explicitInstantiationRule : Rule := rule_templates_27

/-- [temp.explicit]/2: the rule has the shape the paragraph displays. -/
theorem explicitInstantiationRule_eq :
    explicitInstantiationRule =
      ⟨"explicit-instantiation", "temp.explicit",
        [[.opt (.t "extern"), .t "template", .nt "declaration"]]⟩ := rfl

/-- [temp.explicit]/2: there are two forms of explicit instantiation; an
explicit instantiation declaration begins with the `extern` keyword. Splits
the token sequence of an *explicit-instantiation* into its form and the
tokens of its *declaration*. -/
def explicitInstForm : List String → Option (ExplicitInstForm × List String)
  | "extern" :: "template" :: d => some (.declaration, d)
  | "template" :: d => some (.definition, d)
  | _ => none

/-- [temp.explicit]/2: `template class Array<char>;` is an explicit
instantiation definition, `extern template class Array<char>;` an explicit
instantiation declaration. -/
example : (explicitInstForm ["template", "class", "Array", "<", "char", ">", ";"]).map (·.1)
      = some .definition ∧
    (explicitInstForm ["extern", "template", "class", "Array", "<", "char", ">", ";"]).map (·.1)
      = some .declaration ∧
    explicitInstForm ["class", "Array", ";"] = none := by decide

/-- [temp.explicit]/2: in any grammar containing the rule, a *declaration*
preceded by `template` is an *explicit-instantiation* (definition form). -/
theorem derives_definition (g : Grammar) (interp : String → List String → Prop)
    (hg : explicitInstantiationRule ∈ g) (w : List String)
    (hd : Derives g interp (.nt "declaration") w) :
    Language g interp "explicit-instantiation" ("template" :: w) := by
  have h := Derives.nt (g := g) (interp := interp) (n := "explicit-instantiation") hg rfl (List.mem_singleton.mpr rfl)
    (DerivesSeq.cons (Derives.optNone (.t "extern"))
      (DerivesSeq.cons (Derives.t "template") (DerivesSeq.cons hd DerivesSeq.nil)))
  simpa [Language] using h

/-- [temp.explicit]/2: … and preceded by `extern template` it is an
*explicit-instantiation* (declaration form). -/
theorem derives_declaration (g : Grammar) (interp : String → List String → Prop)
    (hg : explicitInstantiationRule ∈ g) (w : List String)
    (hd : Derives g interp (.nt "declaration") w) :
    Language g interp "explicit-instantiation" ("extern" :: "template" :: w) := by
  have h := Derives.nt (g := g) (interp := interp) (n := "explicit-instantiation") hg rfl (List.mem_singleton.mpr rfl)
    (DerivesSeq.cons (Derives.optSome (Derives.t "extern"))
      (DerivesSeq.cons (Derives.t "template") (DerivesSeq.cons hd DerivesSeq.nil)))
  simpa [Language] using h

/-- [temp.explicit]/2: the form is determined by the leading `extern`:
`explicitInstForm` recovers the form and the declaration from both shapes
(for a declaration that does not itself begin with `template`, which no
*declaration* of an explicit instantiation does). -/
theorem explicitInstForm_spec (d : List String) :
    explicitInstForm ("extern" :: "template" :: d) = some (.declaration, d) ∧
    explicitInstForm ("template" :: d) = some (.definition, d) := ⟨rfl, rfl⟩

/-! ## /3: specifiers -/

/-- [dcl.stc]: the *storage-class-specifier*s. -/
inductive StorageClass where
  | static | threadLocal | extern | mutable
  deriving Repr, DecidableEq, Inhabited

/-- The specifiers and attributes of the *declaration* of an explicit
instantiation or explicit specialization that [temp.explicit]/3 and
[temp.expl.spec]/2 constrain. The `extern` that makes an explicit
instantiation a declaration is not part of `storage`. -/
structure DeclSpecifiers where
  storage : List StorageClass := []
  inline : Bool := false
  constexpr : Bool := false
  consteval : Bool := false
  /-- Number of *attribute-specifier-seq*s appertaining to the declaration. -/
  attributes : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- [temp.explicit]/3, [temp.expl.spec]/2: no *storage-class-specifier*
other than `thread_local` is used. -/
def DeclSpecifiers.storageOK (d : DeclSpecifiers) : Bool :=
  d.storage.all (· == .threadLocal)

/-- [temp.explicit]/3: the targets for which `inline`, `constexpr` and
`consteval` are forbidden: a function template, a member function of a class
template, or a variable template. -/
def forbidsInlineConstexpr : Templated → Bool
  | .template .function | .memberOfClassTemplate .function | .template .variable => true
  | _ => false

/-- [temp.explicit]/3: an explicit instantiation shall not use a
*storage-class-specifier* other than `thread_local`; an explicit
instantiation of a function template, member function of a class template,
or variable template shall not use the `inline`, `constexpr`, or `consteval`
specifiers; no *attribute-specifier-seq* shall appertain to an explicit
instantiation. -/
def explicitInstSpecifiersOK (target : Templated) (d : DeclSpecifiers) : Bool :=
  d.storageOK &&
  (!forbidsInlineConstexpr target || !(d.inline || d.constexpr || d.consteval)) &&
  d.attributes == 0

/-- [temp.explicit]/3: `template thread_local int v<int>;` is allowed;
`template static int v<int>;`, `template inline void f<int>();` and
`template [[nodiscard]] int f<int>();` are not. -/
example : explicitInstSpecifiersOK (.template .variable) { storage := [.threadLocal] } = true ∧
    explicitInstSpecifiersOK (.template .variable) { storage := [.static] } = false ∧
    explicitInstSpecifiersOK (.template .function) { inline := true } = false ∧
    explicitInstSpecifiersOK (.template .function) { attributes := 1 } = false := by decide

/-! ## /4: shape of the declaration -/

/-- [temp.explicit]/4: the shape of the *declaration* of an explicit
instantiation. -/
inductive InstDeclShape where
  /-- An *elaborated-type-specifier* (`class Array<char>`), with whether it
  includes a *simple-template-id*. -/
  | elaboratedTypeSpecifier (hasSimpleTemplateId : Bool)
  /-- A *simple-declaration* with the given number of *init-declarator*s in
  its *init-declarator-list*, whether one has an *initializer*, and the form
  of the *unqualified-id* in the declarator. -/
  | simpleDeclaration (initDeclarators : Nat) (hasInitializer : Bool) (unqualifiedId : NameForm)
  /-- Any other *declaration*. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [temp.explicit]/4: the explicit instantiation is "for a class or member
class". -/
def isClassTarget : Templated → Bool
  | .template .class_ | .memberOfClassTemplate .class_ | .memberTemplate .class_ => true
  | _ => false

/-- [temp.explicit]/4: the explicit instantiation is for a variable template
specialization. -/
def isVariableTemplateTarget : Templated → Bool
  | .template .variable | .memberTemplate .staticDataMember => true
  | _ => false

/-- [temp.explicit]/4: if the explicit instantiation is for a class or member
class, the *elaborated-type-specifier* shall include a *simple-template-id*;
otherwise the declaration shall be a *simple-declaration* whose
*init-declarator-list* comprises a single *init-declarator* without an
*initializer*; for a variable template specialization the *unqualified-id*
in the declarator shall be a *simple-template-id*. -/
def instDeclShapeOK (target : Templated) : InstDeclShape → Bool
  | .elaboratedTypeSpecifier hasId => isClassTarget target && hasId
  | .simpleDeclaration n init id =>
    !isClassTarget target && n == 1 && !init &&
      (!isVariableTemplateTarget target || id.isSimpleTemplateId)
  | .other => false

/-- [temp.explicit]/4 example: `template class Array<char>;`,
`template void Array<int>::mf();`, `template void sort(Array<char>&);`
(argument deduced) and `template void N::f<int>(int&);`. -/
example : instDeclShapeOK (.template .class_) (.elaboratedTypeSpecifier true) = true ∧
    instDeclShapeOK (.memberOfClassTemplate .function) (.simpleDeclaration 1 false .identifier)
      = true ∧
    instDeclShapeOK (.template .function) (.simpleDeclaration 1 false .identifier) = true ∧
    instDeclShapeOK (.template .function) (.simpleDeclaration 1 false (.simpleTemplateId 1))
      = true := by decide

/-- [temp.explicit]/4: `template int v;` for a variable template (no
*simple-template-id*), `template int v<int> = 0;` (initializer) and
`template void f<int>(), g<int>();` (two declarators) are ill-formed. -/
example : instDeclShapeOK (.template .variable) (.simpleDeclaration 1 false .identifier) = false ∧
    instDeclShapeOK (.template .variable) (.simpleDeclaration 1 true (.simpleTemplateId 1))
      = false ∧
    instDeclShapeOK (.template .function) (.simpleDeclaration 2 false (.simpleTemplateId 1))
      = false := by decide

/-! ## /5: names and reachability -/

/-- The three template-related forms of declaration compared by
[temp.explicit]/5 and [temp.expl.spec]/4. -/
inductive TemplateDeclForm where
  /-- A *template-declaration* ([temp.pre]). -/
  | templateDeclaration
  | explicitInstantiation
  | explicitSpecialization
  deriving Repr, DecidableEq, Inhabited

/-- [temp.explicit]/5, [temp.expl.spec]/4: an explicit instantiation and an
explicit specialization do not introduce a name ([basic.scope.scope]); a
template declaration does. -/
def introducesName : TemplateDeclForm → Bool
  | .templateDeclaration => true
  | .explicitInstantiation => false
  | .explicitSpecialization => false

/-- [temp.explicit]/5: what shall be reachable from an explicit
instantiation of an entity. -/
inductive ReachNeed where
  /-- A declaration of the entity. -/
  | declaration
  /-- A definition, unless an explicit specialization of the entity with the
  same template arguments is reachable. -/
  | definitionUnlessSpecialized
  deriving Repr, DecidableEq, Inhabited

/-- [temp.explicit]/5: a declaration of a function template, a variable
template, a member function or static data member of a class template, or a
member function template shall be reachable from any explicit instantiation
of that entity; a definition of a class template, a member class of a class
template, or a member class template shall be reachable unless an explicit
specialization with the same template arguments is. The paragraph lists no
requirement for the remaining kinds. -/
def explicitInstReachNeed : Templated → Option ReachNeed
  | .template .function | .template .variable
  | .memberOfClassTemplate .function | .memberOfClassTemplate .staticDataMember
  | .memberTemplate .function => some .declaration
  | .template .class_ | .memberOfClassTemplate .class_ | .memberTemplate .class_ =>
    some .definitionUnlessSpecialized
  | .memberOfClassTemplate .enumeration | .memberTemplate .staticDataMember => none

/-- Where the declarations relevant to an explicit instantiation at `at_`
appear. -/
structure InstSurroundings where
  /-- Declarations (including definitions) of the templated entity. -/
  declarations : List Loc
  /-- Definitions of the templated entity. -/
  definitions : List Loc
  /-- Explicit specializations of the entity with the same template
  arguments. -/
  explicitSpecializations : List Loc
  /-- The explicit instantiation. -/
  at_ : Loc
  deriving Repr, DecidableEq

/-- [temp.explicit]/5: the reachability requirement holds. -/
def explicitInstReachOK (R : Reachability) (target : Templated) (s : InstSurroundings) : Bool :=
  match explicitInstReachNeed target with
  | some .declaration => s.declarations.any (R.reach · s.at_)
  | some .definitionUnlessSpecialized =>
    s.definitions.any (R.reach · s.at_) || s.explicitSpecializations.any (R.reach · s.at_)
  | none => true

/-- [temp.explicit]/5: "If the declaration of the explicit instantiation
names an implicitly-declared special member function ([special]), the program
is ill-formed"; together with the reachability requirements. -/
def explicitInstReachConformance (R : Reachability) (target : Templated) (s : InstSurroundings)
    (namesImplicitlyDeclaredSpecialMember : Bool) : Conformance :=
  diagnosable (explicitInstReachOK R target s && !namesImplicitlyDeclaredSpecialMember)

/-- [temp.explicit]/5: `template<class T> class Array;` followed by
`template class Array<char>;` lacks the reachable definition; with the
definition, or with a reachable explicit specialization `Array<char>`, it is
fine. A function template needs only a declaration. -/
example :
    explicitInstReachConformance .textual (.template .class_) ⟨[⟨0, 1⟩], [], [], ⟨0, 5⟩⟩ false
      = .illFormed ∧
    explicitInstReachConformance .textual (.template .class_) ⟨[⟨0, 1⟩], [⟨0, 2⟩], [], ⟨0, 5⟩⟩ false
      = .wellFormed ∧
    explicitInstReachConformance .textual (.template .class_) ⟨[⟨0, 1⟩], [], [⟨0, 3⟩], ⟨0, 5⟩⟩ false
      = .wellFormed ∧
    explicitInstReachConformance .textual (.template .function) ⟨[⟨0, 1⟩], [], [], ⟨0, 5⟩⟩ false
      = .wellFormed ∧
    explicitInstReachConformance .textual (.template .function) ⟨[⟨0, 1⟩], [], [], ⟨0, 5⟩⟩ true
      = .illFormed := by decide

/-! ## /6: the declaration and the instantiated declaration -/

/-- A declared type in an explicit instantiation or in a template: either
written out or a placeholder (`auto`) to be deduced ([dcl.spec.auto]). -/
inductive DeclaredType where
  | written (t : Ty)
  | placeholder
  deriving Repr, DecidableEq, Inhabited

/-- [basic.link]/11 as cited by the note of [temp.explicit]/6: the types of
two declarations of a variable match if they are identical or are array
types differing only in the presence or absence of a major array bound. -/
def variableTypesMatch : Ty → Ty → Bool
  | .array a none, .array b _ => a == b
  | .array a _, .array b none => a == b
  | a, b => a == b

/-- [temp.explicit]/6: the *declaration* in an *explicit-instantiation* and
the declaration produced by the corresponding substitution into the templated
function, variable or class are two declarations of the same entity: for a
variable, the written type must match the instantiated type (given as
`instantiated`, with `template` telling how the template declared it). A
variable declared with a placeholder type can be redeclared with its deduced
type. -/
def variableInstDeclMatches (template : DeclaredType) (instantiated : Ty)
    (written : DeclaredType) : Bool :=
  match written with
  | .written t => variableTypesMatch instantiated t
  | .placeholder => template == .placeholder

/-- [temp.explicit]/6 note, [dcl.spec.auto.general]/13: a function declared
with a return type that uses a placeholder type shall be redeclared with the
placeholder, not with the deduced type; otherwise the function types shall be
the same. -/
def functionInstDeclMatches (template : DeclaredType) (instantiated : Ty)
    (written : DeclaredType) : Bool :=
  match template, written with
  | .placeholder, .placeholder => true
  | .placeholder, .written _ => false
  | .written _, .placeholder => false
  | .written _, .written t => t == instantiated

/-- [temp.explicit]/6 example: with `template<typename T> T var = {};` —
`template float var<float>;` OK; `template int var<int[16]>[];` OK, absence
of the major array bound is permitted; `template int *var<int>;` error, the
instantiated variable has type `int`. -/
example :
    let inst (a : Ty) := (Ty.param 0).subst [.type a]
    variableInstDeclMatches (.written (.param 0)) (inst .float) (.written .float) = true ∧
    variableInstDeclMatches (.written (.param 0)) (inst (.array .int (some 16)))
      (.written (.array .int none)) = true ∧
    variableInstDeclMatches (.written (.param 0)) (inst .int) (.written (.pointer .int))
      = false := by decide

/-- [temp.explicit]/6 example: `template<typename T> auto av = T();
template int av<int>;` OK; `template<typename T> auto f() {}
template void f<int>();` error: function with deduced return type redeclared
with non-deduced return type. -/
example : variableInstDeclMatches .placeholder .int (.written .int) = true ∧
    functionInstDeclMatches .placeholder (.function .void .void)
      (.written (.function .void .void)) = false := by decide

/-- [temp.explicit]/6: "Despite its syntactic form, the declaration in an
explicit-instantiation for a variable is not itself a definition and does not
conflict with the definition instantiated by an explicit instantiation
definition for that variable": the number of definitions of the variable that
an explicit instantiation of the given form contributes — one (the
instantiated definition) for a definition, none for a declaration; the
*declaration* itself contributes none in either case. -/
def variableDefinitionsContributed : ExplicitInstForm → Nat
  | .definition => 1
  | .declaration => 0

/-- [temp.explicit]/6: an explicit instantiation definition of a variable
therefore satisfies the one-definition rule on its own. -/
theorem variableDefinitionsContributed_le_one (f : ExplicitInstForm) :
    variableDefinitionsContributed f ≤ 1 := by cases f <;> decide

/-! ## /7: effect, and presence of the template definition -/

/-- [temp.explicit]/7: whether the explicit instantiation at `at_` of `s` has
an effect: it has none if it appears after a declaration of an explicit
specialization for the same template arguments. -/
def explicitInstHasEffect (occs : Occurrences) (s : SpecId) (at_ : Loc) : Bool :=
  !(occsOf occs s OccKind.isExplicitSpec).any fun o =>
    o.loc.tu == at_.tu && decide (o.loc.pos < at_.pos)

/-- [temp.explicit]/7: the kinds whose definition shall be present in every
translation unit in which they are explicitly instantiated (by an explicit
instantiation definition): a function template, a variable template, a
member function template, or a member function or static data member of a
class template. -/
def needsDefinitionInTU : Templated → Bool
  | .template .function | .template .variable | .memberTemplate .function
  | .memberOfClassTemplate .function | .memberOfClassTemplate .staticDataMember => true
  | _ => false

/-- [temp.explicit]/7: the rule, for one explicit instantiation;
`definitionPresent` tells whether the definition of the templated entity is
present in the translation unit. -/
def explicitInstDefinitionPresenceOK (target : Templated) (form : ExplicitInstForm)
    (hasEffect definitionPresent : Bool) : Bool :=
  !hasEffect || form != .definition || !needsDefinitionInTU target || definitionPresent

/-- [temp.explicit]/7: an explicit instantiation after an explicit
specialization has no effect, and so imposes no requirement; before it (or
without one) an explicit instantiation definition of a function template
needs the template's definition in the translation unit; an explicit
instantiation declaration does not. -/
example :
    let s : SpecId := ⟨⟨0⟩, [.type .int]⟩
    let occs : Occurrences := [⟨s, .explicitSpec false, ⟨0, 3⟩⟩]
    explicitInstHasEffect occs s ⟨0, 5⟩ = false ∧
    explicitInstHasEffect occs s ⟨0, 2⟩ = true ∧
    explicitInstDefinitionPresenceOK (.template .function) .definition
      (explicitInstHasEffect occs s ⟨0, 5⟩) false = true ∧
    explicitInstDefinitionPresenceOK (.template .function) .definition true false = false ∧
    explicitInstDefinitionPresenceOK (.template .function) .declaration true false = true := by
  decide

/-! ## /8 (note), [temp.expl.spec]/10 (note): constraints -/

/-- When the satisfaction of the associated constraints of an explicitly
instantiated or explicitly specialized constrained template is determined. -/
inductive ConstraintCheckPoint where
  /-- When forming the template name in which all template arguments are
  specified ([temp.names]). -/
  | formingTemplateName
  /-- During template argument deduction ([temp.deduct.decl]). -/
  | templateArgumentDeduction
  deriving Repr, DecidableEq, Inhabited

/-- [temp.explicit]/8 note, [temp.expl.spec]/10 note: satisfaction is
determined when forming the template name if all template arguments are
specified, or, for function templates, during template argument deduction
when one or more trailing template arguments are left unspecified. Only
function templates can leave arguments unspecified (`none` otherwise). -/
def constraintCheckPoint (isFunctionTemplate allArgsSpecified : Bool) :
    Option ConstraintCheckPoint :=
  if allArgsSpecified then some .formingTemplateName
  else if isFunctionTemplate then some .templateArgumentDeduction
  else none

/-- [temp.explicit]/8 note, [temp.expl.spec]/10 note: an explicit
instantiation or explicit specialization of a constrained template needs to
satisfy that template's associated constraints ([temp.constr.decl]). -/
def constrainedTemplateConformance (constraintsSatisfied : Bool) : Conformance :=
  diagnosable constraintsSatisfied

/-! ## /9, /10: explicit instantiation of a class template specialization -/

/-- A direct member of a class template specialization, as far as
[temp.explicit]/9–/10 are concerned. -/
structure DirectMember where
  name : String
  /-- The member is a template. -/
  isTemplate : Bool := false
  /-- It has been previously explicitly specialized in the translation unit
  containing the explicit instantiation. -/
  explicitlySpecialized : Bool := false
  /-- Its associated constraints, if any, are satisfied by the template
  arguments of the explicit instantiation ([temp.constr.decl],
  [temp.constr.constr]). -/
  constraintsSatisfied : Bool := true
  /-- It has been defined at the point of instantiation. -/
  defined : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- [temp.explicit]/9, /10: an explicit instantiation that names a class
template specialization is also an explicit instantiation of the same kind
(declaration or definition) of each of its direct non-template members that
has not been previously explicitly specialized in the translation unit,
provided its associated constraints are satisfied — except that an explicit
instantiation definition is an explicit instantiation definition of only
those members that have been defined at the point of instantiation. Returns
the names of the members explicitly instantiated (each in form `form`). -/
def membersExplicitlyInstantiated (form : ExplicitInstForm) (ms : List DirectMember) :
    List String :=
  (ms.filter fun m =>
    !m.isTemplate && !m.explicitlySpecialized && m.constraintsSatisfied &&
      (form == .declaration || m.defined)).map (·.name)

/-- [temp.explicit]/10: an explicit instantiation definition that names a
class template specialization explicitly instantiates the class template
specialization itself. -/
def classExplicitInstOrigin : ExplicitInstForm → Option Origin
  | .definition => some .explicitInstantiation
  | .declaration => none

/-- [temp.explicit]/9, /10: the members instantiated by an explicit
instantiation definition are among those covered by an explicit
instantiation declaration of the same class. -/
theorem membersExplicitlyInstantiated_definition_subset (ms : List DirectMember) (n : String) :
    n ∈ membersExplicitlyInstantiated .definition ms →
    n ∈ membersExplicitlyInstantiated .declaration ms := by
  simp only [membersExplicitlyInstantiated, List.mem_map, List.mem_filter]
  rintro ⟨m, ⟨hm, h⟩, rfl⟩
  refine ⟨m, ⟨hm, ?_⟩, rfl⟩
  simp_all

/-- [temp.explicit]/9: member templates and previously explicitly
specialized members are never covered. -/
theorem membersExplicitlyInstantiated_excludes (form : ExplicitInstForm) (m : DirectMember)
    (h : m.isTemplate = true ∨ m.explicitlySpecialized = true) :
    membersExplicitlyInstantiated form [m] = [] := by
  rcases h with h | h <;> simp [membersExplicitlyInstantiated, h]

/-- [temp.explicit]/9, /10: for `template<class T> struct A { void f() {}
void g(); template<class U> void h(); void k() requires false; void s(); };`
with `A<int>::s` previously explicitly specialized and `g` not defined:
`extern template struct A<int>;` covers `f` and `g`;
`template struct A<int>;` covers only `f`. -/
example :
    let ms : List DirectMember :=
      [{ name := "f" }, { name := "g", defined := false },
       { name := "h", isTemplate := true }, { name := "k", constraintsSatisfied := false },
       { name := "s", explicitlySpecialized := true }]
    membersExplicitlyInstantiated .declaration ms = ["f", "g"] ∧
    membersExplicitlyInstantiated .definition ms = ["f"] := by decide

/-! ## /11: destructors -/

/-- [temp.explicit]/11: an explicit instantiation of a prospective
destructor ([class.dtor]) shall correspond to the selected destructor of the
class. `selected` is the index, among the class's prospective destructors, of
the one selected by [class.dtor]/4; `instantiated` is the one named. -/
def destructorInstConformance (selected instantiated : Nat) : Conformance :=
  diagnosable (instantiated == selected)

/-- [temp.explicit]/11: with `~S() requires C<T>;` (0) and `~S();` (1), where
the constrained one is selected for `S<int>`, explicitly instantiating the
other is ill-formed. -/
example : destructorInstConformance 0 0 = .wellFormed ∧
    destructorInstConformance 0 1 = .illFormed := by decide

/-! ## /12: declarations, definitions and uses -/

/-- [temp.explicit]/12: if an entity is the subject of both an explicit
instantiation declaration and an explicit instantiation definition in the
same translation unit, the definition shall follow the declaration. -/
def definitionFollowsDeclaration (occs : Occurrences) (s : SpecId) : Bool :=
  (occsOf occs s (· == .explicitInst .declaration)).all fun d =>
    (occsOf occs s (· == .explicitInst .definition)).all fun f =>
      d.loc.tu != f.loc.tu || decide (d.loc.pos < f.loc.pos)

/-- [temp.explicit]/12: the entity is the subject of an explicit
instantiation declaration and is also used, in that translation unit, in a
way that would otherwise cause an implicit instantiation. -/
def declaredAndUsed (occs : Occurrences) (s : SpecId) : Bool :=
  (occsOf occs s (· == .explicitInst .declaration)).any fun d =>
    (occsOf occs s (· == .implicitUse)).any fun u => u.loc.tu == d.loc.tu

/-- [temp.explicit]/12: such an entity shall be the subject of an explicit
instantiation definition somewhere in the program. -/
def definedSomewhere (occs : Occurrences) (s : SpecId) : Bool :=
  !(occsOf occs s (· == .explicitInst .definition)).isEmpty

/-- [temp.explicit]/12: an explicit instantiation declaration shall not name
a specialization of a template with internal linkage. -/
def explicitInstDeclLinkageOK (form : ExplicitInstForm) (templateLinkage : Linkage) : Bool :=
  !(form == .declaration && templateLinkage == .internal)

/-- [temp.explicit]/12: the status of a program with respect to the explicit
instantiations of `s`, a specialization of a template with linkage
`templateLinkage`: ill-formed if a definition precedes a declaration in one
translation unit or a declaration names a specialization of a template with
internal linkage; ill-formed, no diagnostic required, if the entity is
declared and used but nowhere explicitly instantiated by a definition. -/
def explicitInstProgramConformance (occs : Occurrences) (s : SpecId)
    (templateLinkage : Linkage) : Conformance :=
  worse
    (diagnosable (definitionFollowsDeclaration occs s &&
      ((occsOf occs s (· == .explicitInst .declaration)).isEmpty ||
        explicitInstDeclLinkageOK .declaration templateLinkage)))
    (if declaredAndUsed occs s && !definedSomewhere occs s then .illFormedNDR else .wellFormed)

section Examples12
/-- A specialization for the examples of [temp.explicit]/12. -/
private def fInt : SpecId := ⟨⟨1⟩, [.type .int]⟩

/-- [temp.explicit]/12: `extern template void f<int>(); template void
f<int>();` is fine; in the opposite order it is ill-formed. -/
example :
    explicitInstProgramConformance
      [⟨fInt, .explicitInst .declaration, ⟨0, 1⟩⟩, ⟨fInt, .explicitInst .definition, ⟨0, 2⟩⟩]
      fInt .external = .wellFormed ∧
    explicitInstProgramConformance
      [⟨fInt, .explicitInst .definition, ⟨0, 1⟩⟩, ⟨fInt, .explicitInst .declaration, ⟨0, 2⟩⟩]
      fInt .external = .illFormed := by decide

/-- [temp.explicit]/12: declared with `extern template` and used in
translation unit 0: ill-formed, no diagnostic required, unless some
translation unit has the explicit instantiation definition. -/
example :
    explicitInstProgramConformance
      [⟨fInt, .explicitInst .declaration, ⟨0, 1⟩⟩, ⟨fInt, .implicitUse, ⟨0, 2⟩⟩]
      fInt .external = .illFormedNDR ∧
    explicitInstProgramConformance
      [⟨fInt, .explicitInst .declaration, ⟨0, 1⟩⟩, ⟨fInt, .implicitUse, ⟨0, 2⟩⟩,
       ⟨fInt, .explicitInst .definition, ⟨1, 1⟩⟩]
      fInt .external = .wellFormed := by decide

/-- [temp.explicit]/12: `extern template` naming a specialization of a
template with internal linkage is ill-formed. -/
example :
    explicitInstProgramConformance [⟨fInt, .explicitInst .declaration, ⟨0, 1⟩⟩] fInt .internal
      = .illFormed := by decide
end Examples12

/-- [temp.explicit]/12 note: the rule applies to inline functions even
though an explicit instantiation declaration of one has no other normative
effect ([temp.inst]/1: it is not a declared specialization): the check does
not depend on the traits of the entity. -/
theorem inline_still_needs_definition (occs : Occurrences) (s : SpecId)
    (h₁ : declaredAndUsed occs s = true) (h₂ : definedSomewhere occs s = false) (l : Linkage) :
    explicitInstProgramConformance occs s l ≠ .wellFormed := by
  intro h
  have := ((worse_wellFormed _ _).mp h).2
  simp [h₁, h₂] at this

/-! ## /13: default arguments -/

/-- [temp.explicit]/13: an explicit instantiation does not constitute a use
of a default argument, so default argument instantiation is not done. -/
theorem explicitInst_no_defaultArgInstantiation (params : List (Option DefaultArg)) :
    defaultArgsInstantiated params .explicitInstantiation = [] := rfl

/-- [temp.explicit]/13: hence an explicit instantiation is never ill-formed
on account of a default argument. -/
theorem explicitInst_defaultArg_wellFormed (params : List (Option DefaultArg))
    (args : List TArg) :
    defaultArgUseConformance params args .explicitInstantiation = .wellFormed := rfl

/-- [temp.explicit]/13 example: `char* p = 0; template<class T> T g(T x = &p)
{ return x; } template int g<int>(int);` is OK even though `&p` isn't an
`int`; a call `g<int>()` would be ill-formed. -/
example :
    let params : List (Option DefaultArg) := [some ⟨fun σ => σ == [.type (.pointer (.pointer .char))]⟩]
    defaultArgUseConformance params [.type .int] .explicitInstantiation = .wellFormed ∧
    defaultArgUseConformance params [.type .int] (.call 0) = .illFormed := by decide

end CppStd.Templates.Part04
