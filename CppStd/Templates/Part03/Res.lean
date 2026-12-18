import CppStd.Core
import CppStd.Templates.Part03.Syntax
import CppStd.Templates.Part03.Lookup

/-!
# [temp.res.general] Name resolution — general
-/

namespace CppStd.Templates.Part03

/-! ## [temp.res.general]/1: where a name in a template is looked up from -/

/-- Reachability between declarations of a template ([module.reach],
[basic.link]): `reachable d e` says that declaration `e` is reachable from
declaration `d`. -/
structure Reachability where
  reachable : Nat → Nat → Bool

/-- The declarations of one template `T`, numbered, with the names each one
uses. -/
structure TemplateDecls where
  /-- Identifiers of the declarations of `T`. -/
  decls : List Nat
  /-- `uses d n`: the name `n` appears in declaration `d` of `T`. -/
  uses : Nat → Name → Bool
  /-- Reachability between declarations. -/
  reach : Reachability

/-- [temp.res.general]/1: a declaration `e` of `T` is a *lookup source* for
a name `n` used in declaration `d` of `T` if `e` is `d` itself or is reachable
from `d`, and no other declaration of `T` containing the usage of `n` is
reachable from `e`. -/
def IsLookupSource (T : TemplateDecls) (d : Nat) (n : Name) (e : Nat) : Prop :=
  e ∈ T.decls ∧ T.uses e n = true ∧ (e = d ∨ T.reach.reachable d e = true) ∧
    ∀ e' ∈ T.decls, e' ≠ e → T.uses e' n = true → ¬ T.reach.reachable e e'

instance (T : TemplateDecls) (d : Nat) (n : Name) (e : Nat) :
    Decidable (IsLookupSource T d n e) := by
  unfold IsLookupSource; infer_instance

/-- The lookup sources of a usage, as a list. -/
def lookupSources (T : TemplateDecls) (d : Nat) (n : Name) : List Nat :=
  T.decls.filter fun e => decide (IsLookupSource T d n e)

/-- Every lookup source contains the usage. -/
theorem lookupSources_use (T : TemplateDecls) (d : Nat) (n : Name) (e : Nat) (h : e ∈ lookupSources T d n) :
    T.uses e n = true := by
  have : IsLookupSource T d n e := of_decide_eq_true (List.mem_filter.mp h).2
  exact this.2.1

/-- What name lookup returns, per declaration, for non-dependent names, and
per specialization (after substitution) for dependent names. -/
structure LookupModel where
  /-- Result of looking `n` up from declaration `d`. -/
  lookupAt : Nat → Name → Option Entity
  /-- Whether a name is dependent ([temp.dep]). -/
  isDependent : Name → Bool
  /-- Result of looking a dependent name up for a specialization, identified
  by its template arguments, after substitution. -/
  lookupForSpecialization : Nat → Name → Option Entity

/-- [temp.res.general]/1: for a non-dependent name the result is what some
lookup source yields; that source is unspecified. -/
def lookupResults (m : LookupModel) (T : TemplateDecls) (d : Nat) (n : Name) :
    List Entity :=
  (lookupSources T d n).flatMap (fun e => (m.lookupAt e n).toList)

/-- [temp.res.general]/1: a dependent name is looked up for each
specialization (after substitution). -/
def dependentLookup (m : LookupModel) (spec : Nat) (n : Name) : Option Entity :=
  m.lookupForSpecialization spec n

/-- The behavior class of choosing among several lookup sources. -/
def lookupBehavior (m : LookupModel) (T : TemplateDecls) (d : Nat) (n : Name) :
    BehaviorClass :=
  if (lookupResults m T d n).length ≤ 1 then .defined else .unspecified

/- Example [temp.res.general]/1 (third example): the members `A::B`,
`A::a` and `A::Y` of the template argument `A` do not affect the binding of
names in `Y<A>`, because lookup inside the template searches the scope of
`Y<T>` and then the enclosing (global) scope, never the scope of a
template argument. -/
namespace ExampleBinding

/-- Scope of the template argument `A`. -/
def scopeA : Scope :=
  { name := "A", entities :=
      [ { owner := "A", name := "B", kind := .classType },
        { owner := "A", name := "a", kind := .variable },
        { owner := "A", name := "Y", kind := .classType } ] }

/-- Global scope. -/
def scopeGlobal : Scope :=
  { name := "", entities :=
      [ { owner := "", name := "a", kind := .variable },
        { owner := "", name := "Y", kind := .classTemplate } ] }

/-- Members of the class template `Y`. -/
def scopeY : Scope :=
  { name := "Y", entities :=
      [ { owner := "Y", name := "B", kind := .classType },
        { owner := "Y", name := "b", kind := .variable },
        { owner := "Y", name := "f", kind := .function },
        { owner := "Y", name := "p", kind := .variable } ] }

/-- Search order for names used in a member of `Y<T>`: the class scope of
`Y`, then the global scope. -/
def order : List Scope := [scopeY, scopeGlobal]

/-- Search order of a hypothetical implementation that also searched the
template argument. -/
def orderWithA : List Scope := [scopeY, scopeGlobal, scopeA]

#guard unqualifiedLookup order "B" == some { owner := "Y", name := "B", kind := .classType }
#guard unqualifiedLookup order "a" == some { owner := "", name := "a", kind := .variable }
#guard unqualifiedLookup order "Y" == some { owner := "", name := "Y", kind := .classTemplate }
#guard unqualifiedLookup order "p" == some { owner := "Y", name := "p", kind := .variable }
-- The template argument's members are not consulted, so adding or removing
-- them changes nothing:
#guard unqualifiedLookup orderWithA "B" == unqualifiedLookup order "B"
#guard unqualifiedLookup orderWithA "a" == unqualifiedLookup order "a"
#guard unqualifiedLookup orderWithA "Y" == unqualifiedLookup order "Y"

end ExampleBinding

/-! ## [temp.res.general]/2: default arguments not found by lookup -/

/-- Facts about a default argument or default template argument introduced
by a declaration reachable from the point of instantiation of a
specialization. -/
structure DefaultArgSite where
  /-- The introducing declaration is reachable from the point of
  instantiation ([temp.point]). -/
  reachableFromPOI : Bool
  /-- The default argument is found by lookup for the specialization. -/
  foundByLookup : Bool
  /-- Considering the default argument would change the validity or the
  meaning of the program. -/
  changesValidityOrMeaning : Bool

/-- [temp.res.general]/2: the rule as a requirement: it is violated when the
default argument is reachable from the point of instantiation, not found by
lookup, and would change the program. -/
def defaultArgRequirement (s : DefaultArgSite) : Requirement :=
  { holds := (s.reachableFromPOI && !s.foundByLookup && s.changesValidityOrMeaning) = false
    onViolation := .illFormedNDR }

/-- [temp.res.general]/2: the program is ill-formed, no diagnostic required,
in exactly the violating case. -/
def defaultArgConformance (s : DefaultArgSite) : Conformance :=
  if (s.reachableFromPOI && !s.foundByLookup && s.changesValidityOrMeaning) = false then .wellFormed else .illFormedNDR

#guard defaultArgConformance ⟨true, false, true⟩ == .illFormedNDR
#guard defaultArgConformance ⟨true, true, true⟩ == .wellFormed
#guard defaultArgConformance ⟨false, false, true⟩ == .wellFormed
#guard defaultArgConformance ⟨true, false, false⟩ == .wellFormed

/-! ## [temp.res.general]/3: `typename-specifier` -/

/-- A `typename-specifier`:
`typename nested-name-specifier identifier` or
`typename nested-name-specifier template_opt simple-template-id`. -/
structure TypenameSpecifier where
  nested : List Name
  ident : Option Name
  /-- The `simple-template-id`, if any: template name and template arguments. -/
  templateId : Option (Name × List TemplateArg)
  deriving Repr, Inhabited

/-- [temp.res.general]/3: the component names of a `typename-specifier` are
its identifier (if any) and those of its nested-name-specifier and
simple-template-id (if any). -/
def TypenameSpecifier.componentNames (t : TypenameSpecifier) : List Name :=
  t.nested ++ (t.ident.toList) ++ (t.templateId.toList.map (·.1))

/-- The `simple-type-specifier` ([dcl.type.simple]) formed by omitting the
keyword `typename`. -/
def TypenameSpecifier.toSimpleTypeSpecifier (t : TypenameSpecifier) : TypeSpecifier :=
  .simple <| .named <|
    match t.templateId with
    | some (n, args) => .qualified t.nested n true false args
    | none => .qualified t.nested (t.ident.getD "") false false []

/-- What a type specifier denotes; supplied by the model of [dcl.type.simple]. -/
structure Denotation where
  denotes : TypeSpecifier → Option Entity

/-- [temp.res.general]/3: a `typename-specifier` denotes the type or class
template denoted by the `simple-type-specifier` formed by omitting the
keyword `typename`. -/
def TypenameSpecifier.denotes (d : Denotation) (t : TypenameSpecifier) :
    Option Entity := d.denotes t.toSimpleTypeSpecifier

/- Example: `typename T::X` has component names `T`, `X` and denotes what
`T::X` denotes. -/
#guard ({ nested := ["T"], ident := some "X", templateId := none } : TypenameSpecifier).componentNames == ["T", "X"]
def denT : Denotation := ⟨fun s => match s with
  | .simple (.named (.qualified ["T"] "X" _ _ _)) => some ⟨"B", "X", .classType⟩
  | _ => none⟩

#guard (⟨["T"], some "X", none⟩ : TypenameSpecifier).denotes denT == some ⟨"B", "X", .classType⟩

/-! ## [temp.res.general]/4: type-only contexts -/

/-- Grammatical positions whose terminal name is in a type-only context. -/
inductive TerminalNamePosition where
  /-- A `typename-specifier`. -/
  | typenameSpecifier
  /-- A `type-requirement`. -/
  | typeRequirement
  /-- A `nested-name-specifier`. -/
  | nestedNameSpecifier
  /-- An `elaborated-type-specifier`. -/
  | elaboratedTypeSpecifier
  /-- A `class-or-decltype`. -/
  | classOrDecltype
  /-- A `using-enum-declarator`. -/
  | usingEnumDeclarator
  deriving Repr, DecidableEq, Inhabited

/-- Positions of a `type-specifier`. -/
inductive TypeSpecifierPosition where
  /-- Of a `new-type-id`. -/
  | newTypeId
  /-- Of a `defining-type-id`. -/
  | definingTypeId
  /-- Of a `conversion-type-id`. -/
  | conversionTypeId
  /-- Of a `trailing-return-type`. -/
  | trailingReturnType
  /-- Default argument of a `type-parameter`. -/
  | defaultArgumentOfTypeParameter
  /-- `type-id` of a cast. -/
  | typeIdOfCast
  deriving Repr, DecidableEq, Inhabited

/-- Positions of a `decl-specifier` of a `decl-specifier-seq`. -/
inductive DeclSpecifierPosition where
  /-- Of a `simple-declaration` or `function-definition` in namespace scope. -/
  | namespaceScopeDeclaration
  /-- Of a `member-declaration`. -/
  | memberDeclaration
  /-- Of a `parameter-declaration` in a `member-declaration`; `true` if it
  appears in a default argument (then the name is *not* in a type-only
  context; this includes friend function declarations). -/
  | parameterOfMemberDeclaration (inDefaultArgument : Bool)
  /-- Of a `parameter-declaration` in a `declarator` of a function or
  function template declaration whose `declarator-id` is qualified;
  `true` if it appears in a default argument. -/
  | parameterOfQualifiedDeclaratorId (inDefaultArgument : Bool)
  /-- Of a `parameter-declaration` in a `lambda-declarator` or
  `requirement-parameter-list`; `true` if it appears in a default argument. -/
  | parameterOfLambdaDeclarator (inDefaultArgument : Bool)
  /-- Of a `parameter-declaration` of a `template-parameter` (necessarily
  a constant template parameter). -/
  | parameterOfTemplateParameter
  deriving Repr, DecidableEq, Inhabited

/-- [temp.res.general]/4: the positions in which a qualified or unqualified
name is in a *type-only context* (it is the terminal name of ...). -/
inductive TypeOnlyContext where
  /-- Terminal name of a `typename-specifier`, `type-requirement`,
  `nested-name-specifier`, `elaborated-type-specifier`, `class-or-decltype`
  or `using-enum-declarator`. -/
  | terminalNameOf (p : TerminalNamePosition)
  /-- A `simple-type-specifier` of a `friend-type-specifier`. -/
  | simpleTypeSpecifierOfFriendTypeSpecifier
  /-- A `type-specifier` of the listed forms. -/
  | typeSpecifierOf (p : TypeSpecifierPosition)
  /-- A `decl-specifier` of the `decl-specifier-seq` of the listed forms. -/
  | declSpecifierOf (p : DeclSpecifierPosition)
  deriving Repr, DecidableEq, Inhabited

/-- The position of a `splice-specifier` or `splice-specialization-specifier`:
that of the hypothetical qualified name it stands for. -/
structure SplicePosition where
  hypothetical : Option TypeOnlyContext
  deriving Repr, DecidableEq, Inhabited

/-- [temp.res.general]/4: whether a name is in a type-only context.
`none` is a position not listed in the paragraph. Parameter positions inside
default arguments are not type-only contexts. -/
def inTypeOnlyContext : Option TypeOnlyContext → Bool
  | none => false
  | some (.terminalNameOf _) => true
  | some .simpleTypeSpecifierOfFriendTypeSpecifier => true
  | some (.typeSpecifierOf _) => true
  | some (.declSpecifierOf p) =>
      match p with
      | .parameterOfMemberDeclaration inDefault => !inDefault
      | .parameterOfQualifiedDeclaratorId inDefault => !inDefault
      | .parameterOfLambdaDeclarator inDefault => !inDefault
      | _ => true

/-- [temp.res.general]/4: a `splice-specifier` or
`splice-specialization-specifier` is in a type-only context if a
hypothetical qualified name appearing in the same position would be. -/
def spliceInTypeOnly (p : SplicePosition) : Bool := inTypeOnlyContext p.hypothetical

/- Example [temp.res.general]/4: `template<class T> T::R f();` is OK (return
type of a function declaration at global scope) but
`template<class T> void f(T::R);` declares a variable template with a
`void` type: the name is in a type-only context, so `T::R` denotes a type. -/
#guard inTypeOnlyContext (some (.declSpecifierOf .namespaceScopeDeclaration))
-- `T::R f(T::P p)` inside class scope: a member declaration.
#guard inTypeOnlyContext (some (.declSpecifierOf .memberDeclaration))
-- `static_cast<T::R>(p)`: the type-id of a cast.
#guard inTypeOnlyContext (some (.typeSpecifierOf .typeIdOfCast))
-- `auto h() -> S<T*>::Ptr`: a trailing-return-type.
#guard inTypeOnlyContext (some (.typeSpecifierOf .trailingReturnType))
-- `using enum [:^^Enum:]`: the position of a using-enum-declarator.
#guard spliceInTypeOnly { hypothetical := some (.terminalNameOf .usingEnumDeclarator) }
-- `using Ptr = PtrTraits<T>::Ptr;` and `using Alias = [:^^int:];`: a
-- defining-type-id.
#guard spliceInTypeOnly { hypothetical := some (.typeSpecifierOf .definingTypeId) }
-- `void (*pf)(T::X);`: a parameter-declaration in a declarator whose
-- declarator-id `pf` is unqualified, at block scope: not a listed position.
#guard !inTypeOnlyContext (none)
-- `void g(T::X);` at block scope: error, `T::X` does not denote a type.
#guard !inTypeOnlyContext none
-- A parameter-declaration of a qualified declarator-id, in a default
-- argument, is not in a type-only context; outside one, it is.
#guard !inTypeOnlyContext (some (.declSpecifierOf (.parameterOfQualifiedDeclaratorId true)))
#guard inTypeOnlyContext (some (.declSpecifierOf (.parameterOfQualifiedDeclaratorId false)))
-- A parameter-declaration of a template-parameter (a constant template
-- parameter) is in a type-only context.
#guard inTypeOnlyContext (some (.declSpecifierOf .parameterOfTemplateParameter))

/-! ## [temp.res.general]/5: dependent qualified-ids in type-only contexts -/

/-- Facts about a qualified-id. -/
structure QualifiedIdFacts where
  /-- Its terminal name is dependent ([temp.dep]). -/
  terminalDependent : Bool
  /-- It is in a type-only context. -/
  inTypeOnly : Bool
  /-- It refers to a `using-declarator` whose terminal name is dependent. -/
  refersToDependentUsingDeclarator : Bool
  /-- The `using-declarator` uses the keyword `typename`. -/
  usingDeclaratorUsesTypename : Bool

/-- [temp.res.general]/5: a `qualified-id` whose terminal name is dependent
and that is in a type-only context is considered to denote a type. -/
def QualifiedIdFacts.denotesType (q : QualifiedIdFacts) : Bool :=
  q.terminalDependent && q.inTypeOnly

/-- [temp.res.general]/5: a name that refers to a `using-declarator` whose
terminal name is dependent is interpreted as a `typedef-name` if the
`using-declarator` uses the keyword `typename`. -/
def QualifiedIdFacts.interpretedAsTypedefName (q : QualifiedIdFacts) : Bool :=
  q.refersToDependentUsingDeclarator && q.usingDeclaratorUsesTypename

/- Example [temp.res.general]/5: in `T::x * i;` the name `T::x` is not in a
type-only context, so it is an expression; for `f<Foo>(1)`, `Foo::x` is a
type, so the instantiation is ill-formed; for `f<Bar>(1)`, `Bar::x` is the
constant `5`. -/
namespace ExampleFooBar

/-- The scopes of `struct Foo { typedef int x; }` and
`struct Bar { static int const x = 5; }`. -/
def scopes : List Scope :=
  [ { name := "Foo", entities := [{ owner := "Foo", name := "x", kind := .typedef }] },
    { name := "Bar", entities := [{ owner := "Bar", name := "x", kind := .variable }] } ]

/-- Whether the instantiation of `f<T>` with `T = t` is well-formed: the
expression `T::x * i` needs `T::x` to be an expression. -/
def instantiationWellFormed (t : Name) : Conformance :=
  if (qualifiedLookup scopes [t] "x").map (·.kind) == some .typedef then .illFormed
  else .wellFormed

#guard instantiationWellFormed "Foo" == .illFormed
#guard instantiationWellFormed "Bar" == .wellFormed
-- The name is not in a type-only context, so it is not considered to denote
-- a type by the rule of this paragraph:
#guard QualifiedIdFacts.denotesType ⟨true, false, false, false⟩ == false
#guard QualifiedIdFacts.denotesType ⟨true, true, false, false⟩ == true
#guard QualifiedIdFacts.interpretedAsTypedefName ⟨false, false, true, true⟩ == true
#guard QualifiedIdFacts.interpretedAsTypedefName ⟨false, false, true, false⟩ == false

end ExampleFooBar

/-! ## [temp.res.general]/6: no valid specialization — ill-formed, no diagnostic required -/

/-- Facts about a templated entity, an expansion statement, a default
template argument, an alias template, a constraint, a pack, or a hypothetical
instantiation, as needed by the bullets of [temp.res.general]/6. -/
structure NdrFacts where
  /-- Some templated entity or substatement of a constexpr if statement within
  one has no valid specialization (ignoring failing `static_assert`) and is
  not instantiated. -/
  noValidSpecializationUninstantiated : Bool
  /-- The `compound-statement` of an expansion statement has no valid
  specialization and is not instantiated. -/
  noValidExpansionUninstantiated : Bool
  /-- A default template argument has no valid specialization and is not
  used in any instantiation. -/
  noValidDefaultArgUnused : Bool
  /-- No specialization of an alias template is valid and none is named. -/
  noValidAliasUnnamed : Bool
  /-- Some atomic constraint has no possible well-formed satisfaction check
  and no check is performed. -/
  noValidConstraintCheckUnperformed : Bool
  /-- A template parameter pack `P` of a variadic template `TT`: no valid
  specialization with `P` non-empty. -/
  noValidNonEmptyPack : Bool
  /-- A hypothetical instantiation immediately following the definition would
  be ill-formed due to a non-dependent construct (other than a failing
  `static_assert`). -/
  hypotheticalIllFormed : Bool
  /-- The interpretation of such a construct differs in some actual
  instantiation. -/
  hypotheticalDifferentMeaning : Bool
  /-- Errors diagnosed when a template *is* instantiated follow the other
  rules of this document (not this paragraph). -/
  instantiated : Bool

/-- The eight cases of [temp.res.general]/6. -/
inductive NdrCase where
  | noValidSpecialization
  | noValidExpansion
  | noValidDefaultArg
  | noValidAlias
  | noValidConstraintCheck
  | variadicEmptyPack
  | hypotheticalIllFormed
  | hypotheticalDifferentMeaning
  deriving Repr, DecidableEq, Inhabited

/-- Which of the eight cases hold for the given facts. -/
def ndrCases (f : NdrFacts) : List NdrCase :=
  [NdrCase.noValidSpecialization, .noValidExpansion, .noValidDefaultArg, .noValidAlias,
    .noValidConstraintCheck, .variadicEmptyPack, .hypotheticalIllFormed, .hypotheticalDifferentMeaning].filter
      (fun c => match c with
        | .noValidSpecialization => f.noValidSpecializationUninstantiated
        | .noValidExpansion => f.noValidExpansionUninstantiated
        | .noValidDefaultArg => f.noValidDefaultArgUnused
        | .noValidAlias => f.noValidAliasUnnamed
        | .noValidConstraintCheck => f.noValidConstraintCheckUnperformed
        | .variadicEmptyPack => f.noValidNonEmptyPack
        | .hypotheticalIllFormed => f.hypotheticalIllFormed
        | .hypotheticalDifferentMeaning => f.hypotheticalDifferentMeaning)

/-- [temp.res.general]/6: the program is ill-formed, no diagnostic
required, if any of the cases holds; validity may otherwise be checked prior
to any instantiation without affecting conformance. -/
def ndrConformance (f : NdrFacts) : Conformance :=
  if (ndrCases f).isEmpty then .wellFormed else .illFormedNDR

theorem ndrConformance_iff (f : NdrFacts) :
    ndrConformance f = .illFormedNDR ↔ ndrCases f ≠ [] := by
  simp [ndrConformance]

/- Example [temp.res.general]/6: the assignments `p = i` and `p = j` and the
bodies of `g` may be diagnosed even if `X::f` and `X::g` are never
instantiated: a hypothetical instantiation is ill-formed due to
non-dependent constructs. -/
#guard ndrConformance ⟨false, false, false, false, false, false, true, false, false⟩ == .illFormedNDR
#guard ndrCases ⟨false, false, false, false, false, true, false, false, false⟩ == [.variadicEmptyPack]
-- A template all of whose specializations are valid and which is instantiated
-- is not covered by this paragraph.
#guard ndrConformance ⟨false, false, false, false, false, false, false, false, true⟩ == .wellFormed

/-! ## [temp.res.general]/7 (note): default arguments are definitions for lookup -/

/-- Kinds of (part of a) declaration that name lookup treats as a definition
([temp.decls]). -/
inductive LookupDefinition where
  /-- A default argument of a function template. -/
  | defaultArgumentOfFunctionTemplate
  /-- A `noexcept-specifier` of a function template. -/
  | noexceptOfFunctionTemplate
  /-- A default argument of a member function of a class template. -/
  | defaultArgumentOfMemberFunction
  /-- A `noexcept-specifier` of a member function of a class template. -/
  | noexceptOfMemberFunction
  deriving Repr, DecidableEq, Inhabited

/-- [temp.res.general]/7: for purposes of name lookup, default arguments and
`noexcept-specifier`s of function templates and of member functions of class
templates are considered definitions. -/
def isDefinitionForLookup : LookupDefinition → Bool := fun _ => true

end CppStd.Templates.Part03
