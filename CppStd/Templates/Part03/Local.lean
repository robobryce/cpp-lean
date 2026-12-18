import CppStd.Core
import CppStd.Templates.Part03.Syntax
import CppStd.Templates.Part03.Lookup

/-!
# [temp.local] Locally declared names — the injected-class-name of a class
template, hiding of template parameters and the order of unqualified lookup.
-/

namespace CppStd.Templates.Part03

/-! ## [temp.local]/1–3: the injected-class-name as template-name or type-name -/

/-- How an injected-class-name ([class.pre]) of a class template is used. -/
inductive InjectedUse where
  /-- Used with a `template-argument-list`. -/
  | withTemplateArgumentList
  /-- Used as a `template-argument` for a type template template parameter. -/
  | templateArgumentForTemplateTemplateParameter
  /-- Used as the final identifier in the `elaborated-type-specifier` of a
  friend class template declaration. -/
  | finalIdentifierOfFriendElaboratedTypeSpecifier
  /-- Used in any other way. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- What a use of the injected-class-name refers to. -/
inductive InjectedReferent where
  /-- The class template itself (the name is a `template-name`). -/
  | classTemplate (name : Name)
  /-- The template-name followed by the template argument list of the class
  template, enclosed in `<>` (the name is a `type-name`). -/
  | specialization (name : Name) (args : List TemplateArg)
  deriving Repr, Inhabited

/-- [temp.local]/1: with a `template-argument-list`, as a `template-argument`
for a type template template parameter, or as the final identifier in the
`elaborated-type-specifier` of a friend class template declaration, the
injected-class-name is a `template-name` referring to the class template
itself; otherwise it is a `type-name` equivalent to the `template-name`
followed by the template argument list of the class template. -/
def injectedDenotes (use : InjectedUse) (template : Name) (args : List TemplateArg) :
    InjectedReferent :=
  match use with
  | .withTemplateArgumentList | .templateArgumentForTemplateTemplateParameter
  | .finalIdentifierOfFriendElaboratedTypeSpecifier => .classTemplate template
  | .other => .specialization template args

/-- [temp.local]/2: for a specialization or partial specialization, the
template argument list is that of the specialization or partial
specialization. -/
structure Specialization where
  template : Name
  args : List TemplateArg
  /-- Whether this is a partial specialization. -/
  isPartial : Bool
  deriving Repr, Inhabited

/-- The `simple-template-id` denoting a specialization. -/
def Specialization.templateId (s : Specialization) : TypeExpr :=
  .templateId (.named [] s.template) s.args

/-- [temp.local]/2: the injected-class-name of a class template specialization
or partial specialization used as a `type-name` is equivalent to the
`template-name` followed by the template arguments of the specialization. -/
def injectedAsTypeName (s : Specialization) : InjectedReferent :=
  injectedDenotes .other s.template s.args

theorem injectedAsTypeName_eq (s : Specialization) :
    injectedAsTypeName s = .specialization s.template s.args := rfl

/-- [temp.local]/3: the injected-class-name of a class template or class
template specialization can be used as either a `template-name` or a
`type-name` wherever it is named. -/
def canUseInjectedAs : InjectedUse → Bool := fun _ => true

/- Example [temp.local]/2. -/
#guard injectedAsTypeName { template := "Y", args := [.type (.param 0)], isPartial := true } matches .specialization "Y" [.type (.param 0)]
-- `A<Y>* a;` means `A<::Y>`: the injected-class-name as a template argument
-- for a template template parameter refers to the template.
#guard injectedDenotes .templateArgumentForTemplateTemplateParameter "Y" [.type (.param 0)] matches .classTemplate "Y"
-- `template<class> friend class Y;` means `::Y`.
#guard injectedDenotes .finalIdentifierOfFriendElaboratedTypeSpecifier "Y" [] matches .classTemplate "Y"

/-! ## [temp.local]/4: ambiguity of an injected-class-name found in several bases -/

/-- An injected-class-name found by lookup, in the base class named by `base`,
referring to a specialization of the class template `template`. -/
structure FoundInjectedName where
  base : Name
  template : Name
  args : List TemplateArg
  deriving Repr, Inhabited

/-- Resolution of a name found as an injected-class-name in zero, one or
several base classes. -/
inductive Resolution where
  /-- Nothing found. -/
  | notFound
  /-- An unambiguous referent. -/
  | resolved (r : InjectedReferent)
  /-- Ambiguous. -/
  | ambiguous
  deriving Repr, Inhabited

/-- [temp.local]/4: a lookup that finds an injected-class-name can result in
an ambiguity (e.g., if it is found in more than one base class). If all the
injected-class-names found refer to specializations of the same class template
and the name is used as a `template-name`, the reference refers to the class
template itself and is not ambiguous. -/
def resolveInjected (found : List FoundInjectedName) (use : InjectedUse) : Resolution :=
  match found with
  | [] => .notFound
  | [f] =>
      if use = InjectedUse.other then .resolved (.specialization f.template f.args)
      else .resolved (.classTemplate f.template)
  | f :: fs =>
      -- Several base classes: distinct specializations are ambiguous as a
      -- type-name; as a template-name, the same class template is not.
      let templates := (f :: fs).map (·.template)
      if use ≠ InjectedUse.other && templates.all (· == f.template) then
        .resolved (.classTemplate f.template)
      else .ambiguous

/- Example [temp.local]/4. -/
#guard resolveInjected [⟨"Base<int>", "Base", [.type (.param 0)]⟩,
    ⟨"Base<char>", "Base", [.type (.param 1)]⟩] .other matches .ambiguous
#guard resolveInjected [⟨"Base<int>", "Base", [.type (.param 0)]⟩,
    ⟨"Base<char>", "Base", [.type (.param 1)]⟩] .withTemplateArgumentList matches .resolved (.classTemplate "Base")
#guard resolveInjected [⟨"Base<int>", "Base", [.type (.param 0)]⟩] .other matches .resolved (.specialization "Base" [.type (.param 0)])

/-! ## [temp.local]/5: the normal name of the template -/

/-- Whether a use of the name of a class template denotes the injected-class-name. -/
def isInjectedUse (qualifiedWithEnclosingScope : Bool) : Bool := !qualifiedWithEnclosingScope

/-- [temp.local]/5: when the normal name of the template (the name from the
enclosing scope, not the injected-class-name) is used, it always refers to the
class template itself and not a specialization of the template; hence a use
as a `type-name` without a template argument list is ill-formed. -/
def normalNameUsedAs (asTypeNameWithoutArgs : Bool) : Conformance :=
  if asTypeNameWithoutArgs then .illFormed else .wellFormed

/- Example [temp.local]/5: `::X* p4;` is an error (missing template argument
list); `X* p`, `X<T>* p2`, `X<int>* p3` use the injected-class-name or a
template-id. -/
#guard isInjectedUse true == false
#guard normalNameUsedAs true == .illFormed
#guard normalNameUsedAs false == .wellFormed

/-! ## [temp.local]/6: a template parameter name shall not be hidden -/

/-- A declaration that binds a name in some scope. -/
structure NameDecl where
  /-- The name bound. -/
  name : Name
  /-- Scope containing the locus of the declaration. -/
  locus : Name
  /-- Whether the declaration binds the name (a friend declaration does not). -/
  binds : Bool
  /-- Position in the translation unit, later declarations have larger
  positions. -/
  position : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Facts about a template parameter and the scopes. -/
structure ParamScope where
  /-- The template parameter's name. -/
  param : Name
  /-- Position of the template parameter's declaration. -/
  position : Nat
  /-- The scope to which the template parameter belongs. -/
  scope : Name
  /-- `containedBy s t`: scope `s` is contained by scope `t`. -/
  containedBy : Name → Name → Bool

/-- [temp.local]/6: the declarations that violate the rule — later
declarations binding the template parameter's name whose locus is contained
by the scope to which the template parameter belongs. -/
def hidingDeclarations (p : ParamScope) (decls : List NameDecl) : List NameDecl :=
  decls.filter fun d =>
    d.name == p.param && d.binds && p.position < d.position && p.containedBy d.locus p.scope

/-- [temp.local]/6: such a declaration makes the program ill-formed. -/
def hidingConformance (p : ParamScope) (decls : List NameDecl) : Conformance :=
  if (hidingDeclarations p decls).isEmpty then .wellFormed else .illFormed

namespace ExampleHiding

/-- Every scope in the example is contained in the scope of the template
parameter of `Y` (`"Y"`), except the global scope. -/
def containedBy : Name → Name → Bool := fun s t => t == "Y" && s != ""

/-- `template<class T, int i> class Y { int T; void f() { char T; } friend void T(); };` -/
def decls : List NameDecl :=
  [ ⟨"T", "Y", true, 1⟩, ⟨"T", "Y::f", true, 2⟩, ⟨"T", "Y", false, 3⟩ ]

end ExampleHiding

#guard hidingDeclarations ⟨"T", 0, "Y", ExampleHiding.containedBy⟩ ExampleHiding.decls ==
  [⟨"T", "Y", true, 1⟩, ⟨"T", "Y::f", true, 2⟩]
#guard hidingConformance ⟨"T", 0, "Y", ExampleHiding.containedBy⟩ ExampleHiding.decls == .illFormed
-- `friend void T();` binds no name, so alone it is OK.
#guard hidingConformance ⟨"T", 0, "Y", ExampleHiding.containedBy⟩ [⟨"T", "Y", false, 3⟩] == .wellFormed
-- `template<class X> class X;`: the class name `X` is hidden by the template
-- parameter (the declaration is inside the template parameter's scope).
#guard hidingConformance ⟨"X", 0, "X", fun _ t => t == "X"⟩ [⟨"X", "X", true, 1⟩] == .illFormed

/-! ## [temp.local]/7: order of unqualified lookup -/

/-- The scopes of a templated member definition as in the example: the scope
associated with the template declared (the outermost one), its template
parameter scope, and for each enclosing templated class its scope (including
non-dependent base classes) and then its template parameter scope. -/
structure ScopedTemplate where
  /-- Outermost scope associated with the template declared. -/
  associated : Scope
  /-- Its template parameter scope. -/
  params : Scope
  /-- Enclosing scopes with, optionally, their template parameter scopes
  (searched after the scope itself). -/
  enclosing : List (Scope × Option Scope)
  deriving Repr, Inhabited

/-- [temp.local]/7: unqualified name lookup considers the template parameter
scope of a `template-declaration` immediately after the outermost scope
associated with the template declared, even if its parent scope does not
contain the `template-parameter-list`. -/
def lookupOrder (t : ScopedTemplate) : List Scope :=
  [t.associated, t.params] ++ t.enclosing.flatMap (fun (s, p) => s :: p.toList)

/-- [temp.local]/7 (note): the scope of a class template, including its
non-dependent base classes, is searched before its template parameter scope. -/
theorem scope_before_params (t : ScopedTemplate) (s p : Scope)
    (h : (s, some p) ∈ t.enclosing) :
    ∃ l₁ l₂, lookupOrder t = l₁ ++ [s, p] ++ l₂ := by
  have aux : ∀ (es : List (Scope × Option Scope)) (l : List Scope), (s, some p) ∈ es →
      ∃ l₁ l₂, l ++ es.flatMap (fun (s, p) => s :: p.toList) = l₁ ++ [s, p] ++ l₂ := by
    intro es
    induction es with
    | nil => intro l h; cases h
    | cons e es ih =>
        intro l h
        rcases e with ⟨a, b⟩
        rcases List.mem_cons.mp h with h | h
        · injection h with h₁ h₂
          subst h₁; subst h₂
          refine ⟨l, es.flatMap (fun (s, p) => s :: p.toList), ?_⟩
          rw [List.flatMap_cons]
          simp
        · obtain ⟨l₁, l₂, hl⟩ := ih (l ++ [a] ++ b.toList) h
          refine ⟨l₁, l₂, ?_⟩
          show l ++ (a :: (b.toList ++ es.flatMap (fun (s, p) => s :: p.toList))) = _
          rw [List.append_cons, List.append_assoc]
          rw [List.append_assoc, List.append_assoc] at hl
          exact hl
  obtain ⟨l₁, l₂, hl⟩ := aux t.enclosing [t.associated, t.params] h
  exact ⟨l₁, l₂, by simpa [lookupOrder] using hl⟩

namespace ExampleOrder

/-- `struct B { };` — its name is visible in the scope of `A` as a base
class name ([class.member.lookup]). -/
def baseB : Entity := ⟨"N::A", "B", .classType⟩
/-- `namespace N { typedef void V; ... }` -/
def scopeN : Scope := Scope.one "N" "V" .typedef
/-- Members of `A`: the base class `B`, `typedef void C; void f();
template<class U> void g(U);` -/
def scopeA : Scope := { name := "N::A", entities :=
  [ baseB, ⟨"N::A", "C", .typedef⟩, ⟨"N::A", "f", .function⟩, ⟨"N::A", "g", .function⟩ ] }
/-- The body scope of `N::A<V>::f` (empty here). -/
def bodyF : Scope := { name := "N::A<V>::f", entities := [] }
/-- Template parameter scope of `f`: `class V`. -/
def paramsF : Scope := Scope.one "" "V" .templateParam
/-- Template parameter scope of `A`: `class T`. -/
def paramsA : Scope := Scope.one "" "T" .templateParam
/-- Global scope. -/
def global : Scope := { name := "", entities := [] }

/-- `template<class V> void N::A<V>::f() { V v; }`. -/
def f : ScopedTemplate :=
  { associated := bodyF, params := paramsF,
    enclosing := [(scopeA, some paramsA), (scopeN, none), (global, none)] }

/-- `template<class B> template<class C> void N::A<B>::g(C) { B b; C c; }`:
the template parameter scope of `g` names `C`, that of the redeclaration of
`A` names `B`. -/
def g : ScopedTemplate :=
  { associated := { name := "N::A<B>::g", entities := [] },
    params := Scope.one "" "C" .templateParam,
    enclosing := [(scopeA, some (Scope.one "" "B" .templateParam)),
      (scopeN, none), (global, none)] }

end ExampleOrder

/- Example [temp.local]/7. -/
-- `V v;`: `V` is the template parameter, not `N::V`.
#guard (unqualifiedLookup (lookupOrder ExampleOrder.f) "V").map (·.kind) == some .templateParam
-- `B b;`: `B` is the base class, not the template parameter.
#guard unqualifiedLookup (lookupOrder ExampleOrder.g) "B" == some ExampleOrder.baseB
-- `C c;`: `C` is the template parameter, not `A`'s typedef.
#guard (unqualifiedLookup (lookupOrder ExampleOrder.g) "C").map (·.kind) == some .templateParam

end CppStd.Templates.Part03
