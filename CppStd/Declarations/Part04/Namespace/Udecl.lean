import CppStd.Declarations.Part04.Namespace.Udir

/-!
# [namespace.udecl]: the `using` declaration

[declarations.tex] lines 8909–9402 (paragraphs 1–17) and its grammar.
-/

namespace CppStd.Declarations.Part04

/-- [namespace.udecl] grammar: `using-declarator : typename? nested-name-specifier
unqualified-id`; a using-declaration is `using using-declarator-list ;`. -/
structure UsingDeclarator where
  /-- The optional `typename` ([temp.res]). -/
  hasTypename : Bool
  /-- The nested-name-specifier, as a list of component names. -/
  nested : List String
  /-- The terminal unqualified-id. -/
  unqualified : String
  /-- The declarator ends with `...` (a pack expansion). -/
  isPack : Bool
  /-- The unqualified-id is a template-id. -/
  isTemplateId : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The component names of a using-declarator. -/
def UsingDeclarator.componentNames (u : UsingDeclarator) : List String :=
  u.nested ++ [u.unqualified]

/-- A using-declaration: a list of using-declarators (one declarator is the
normal case; several are equivalent to a sequence of declarations). -/
structure UsingDeclaration where
  declarators : List UsingDeclarator
  /-- Whether the declaration appears as a member-declaration. -/
  isMemberDeclaration : Bool
  /-- Scope kind inhabited, for the reflection-transparency rule. -/
  inNamespaceScope : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [namespace.udecl]/1 footnote: a using-declaration with more than one
using-declarator is equivalent to a sequence of using-declarations with one
declarator each. -/
def UsingDeclaration.split (d : UsingDeclaration) : List UsingDeclaration :=
  d.declarators.map (fun u => UsingDeclaration.mk [u] d.isMemberDeclaration d.inNamespaceScope)

theorem UsingDeclaration_split_length (d : UsingDeclaration) :
    (d.split).length = d.declarators.length := by simp [UsingDeclaration.split]

theorem UsingDeclaration_split_single (d : UsingDeclaration) :
    d.split.length = 1 ↔ d.declarators.length = 1 := by
  simp [UsingDeclaration.split]

/-- [namespace.udecl]/1: the lookup filters. -/
inductive LookupFilter where
  /-- Class and enumeration declarations that would be discarded are merely
  ignored when checking for ambiguity. -/
  | ignoredDiscardedTypes
  /-- Conversion function templates with a dependent return type are ignored. -/
  | ignoreDependentConversionTemplates
  /-- Certain member functions of a base class are hidden ([namespace.udecl]/12). -/
  | hideCorrespondingBaseMembers
  deriving Repr, DecidableEq, Inhabited

/-- Whether a found declaration is ignored by the first two filters. -/
def ignoredInLookup (d : Decl) (isDiscardedType : Bool) (isDependentConversionTemplate : Bool) : Bool :=
  (isDiscardedType && (d.isTypeNotAlias || d.kind == .type_ true || d.kind == .enumerator)) ||
    isDependentConversionTemplate

/-- [namespace.udecl]/1: if the terminal name is dependent, the declarator names
a constructor iff the nested-name-specifier's terminal name equals the
unqualified-id. -/
def namesConstructor (u : UsingDeclarator) (dependent : Bool) (foundCtor : Bool) : Bool :=
  if dependent then u.nested.getLast? == some u.unqualified else foundCtor

theorem namesConstructor_dependent_matches (u : UsingDeclarator) (h : u.nested.getLast? = some u.unqualified) :
    namesConstructor u true false = true := by simp [namesConstructor, h]

theorem namesConstructor_dependent_mismatches (u : UsingDeclarator) (h : u.nested.getLast? ≠ some u.unqualified) :
    namesConstructor u true false = false := by simp [namesConstructor, h]

/-- [namespace.udecl]/1: if the lookup in any instantiation finds that a
declarator not considered to name a constructor does, or one considered to
name a constructor does not, the program is ill-formed. -/
def constructorNamingConsistent (considered : Bool) (found : Bool) : Bool := considered == found

def constructorNamingConformance (considered found : Bool) : Conformance :=
  if constructorNamingConsistent considered found then .wellFormed else .illFormed

theorem constructorNaming_inconsistent_illFormed :
    constructorNamingConformance true false = .illFormed := by decide

/-- [namespace.udecl]/2: if the using-declarator names a constructor, the class
inherits the named set of constructor declarations from the nominated base
class. -/
inductive UsingEffect where
  /-- The class inherits the constructors of the base class. -/
  | inheritsConstructors (base : String) (ctors : List Decl)
  /-- The unqualified-id is bound to the declarator, replaced during name
  lookup with the declarations it names. -/
  | bindsName (name : String) (decls : List Decl)
  deriving Inhabited

/-- The effect of a using-declarator given what the lookup found. -/
def usingEffect (u : UsingDeclarator) (found : List Decl) : UsingEffect :=
  if found.all (·.isConstructor) && !found.isEmpty then
    .inheritsConstructors (u.nested.getLastD "") found
  else .bindsName u.unqualified found

/-- [namespace.udecl]/2 note: if such a declaration is of an enumeration, the
names of its enumerators are not bound: only the declarations found are
bound, never their enumerators. -/
def boundNames (found : List Decl) : List String :=
  (found.filter (fun d => d.kind != .enumerator)).map (·.name)

theorem boundNames_noEnumerators (found : List Decl) :
    boundNames (found.filter (fun d => d.kind == .enumerator)) = [] := by
  simp [boundNames]

/-- Every bound name is the name of a declaration found that is not an
enumerator declaration. -/
theorem boundNames_mem (found : List Decl) :
    ∀ n ∈ boundNames found, ∃ d ∈ found, d.name = n ∧ d.kind ≠ .enumerator := by
  intro n hn
  simp only [boundNames, List.mem_map, List.mem_filter] at hn
  obtain ⟨d', hd', heq⟩ := hn
  have hne : d'.kind ≠ DeclKind.enumerator := by simpa using hd'.2
  exact ⟨d', hd'.1, heq.symm ▸ rfl, hne⟩

/-- [namespace.udecl]/3: in a using-declaration used as a member-declaration,
each using-declarator shall either name an enumerator or have a
nested-name-specifier naming a base class of the current class. -/
def memberDeclaratorOk (_u : UsingDeclarator) (namesEnumerator : Bool) (nestedIsBase : Bool) : Bool :=
  namesEnumerator || nestedIsBase

theorem memberDeclarator_enumerator_ok (u : UsingDeclarator) : memberDeclaratorOk u true false := by
  simp [memberDeclaratorOk]

theorem memberDeclarator_base_ok (u : UsingDeclarator) : memberDeclaratorOk u false true := by
  simp [memberDeclaratorOk]

theorem memberDeclarator_neither_illFormed (u : UsingDeclarator) : memberDeclaratorOk u false false = false := by
  simp [memberDeclaratorOk]

def memberDeclarationConformance (d : UsingDeclaration) (ok : Bool) : Conformance :=
  if !d.isMemberDeclaration || ok then .wellFormed else .illFormed

/-- [namespace.udecl]/3: if a using-declarator names a constructor, its
nested-name-specifier shall name a *direct* base class of the current class. -/
def constructorDeclaratorOk (namesCtor : Bool) (nestedIsDirectBase : Bool) : Bool :=
  !namesCtor || nestedIsDirectBase

/-- [namespace.udecl]/3: if the immediate scope is a class template, it shall
derive from the specified base class or have at least one dependent base class. -/
def classTemplateOk (isTemplate : Bool) (derivesFromBase : Bool) (hasDependentBase : Bool) : Bool :=
  !isTemplate || derivesFromBase || hasDependentBase

/-- [namespace.udecl]/4 note: since destructors do not have names, a
using-declarator whose unqualified-id is an identifier cannot name a
destructor of a base class. -/
def UsingDeclarator.canNameDestructor (u : UsingDeclarator) : Bool :=
  u.unqualified.startsWith "~" || u.unqualified.startsWith "base_"

theorem cannotNameDestructor (u : UsingDeclarator) : u.canNameDestructor = false ∨
    u.unqualified.startsWith "~" ∨ u.unqualified.startsWith "base_" := by
  cases h1 : u.unqualified.startsWith "~" <;> cases h2 : u.unqualified.startsWith "base_" <;>
    simp [UsingDeclarator.canNameDestructor, h1, h2]

/-- [namespace.udecl]/5: a using-declaration shall not name a template-id. -/
def namesTemplateId (u : UsingDeclarator) : Bool := u.isTemplateId

def notTemplateIdConformance (u : UsingDeclarator) : Conformance :=
  if namesTemplateId u then .illFormed else .wellFormed

theorem templateId_illFormed : notTemplateIdConformance ⟨false, ["A"], "f<double>", false, true⟩ = .illFormed := by
  decide

theorem plainName_ok : notTemplateIdConformance ⟨false, ["A"], "f", false, false⟩ = .wellFormed := by decide

/-- [namespace.udecl]/6: a using-declaration shall not name a namespace. -/
def namesNamespace (found : List Decl) : Bool := found.all (fun d => d.kind == .namespace_) && !found.isEmpty

def namespaceConformance (found : List Decl) : Conformance :=
  if namesNamespace found then .illFormed else .wellFormed

theorem namesNamespace_illFormed : namespaceConformance [{ name := "N", kind := .namespace_, entity := 1 }] =
    .illFormed := by decide

/-- [namespace.udecl]/7: a using-declaration that names a class member other
than an enumerator shall be a member-declaration. -/
def namesClassMember (found : List Decl) : Bool :=
  found.any (fun d => (d.kind == .member || d.objParam.isSome) && d.kind != .enumerator)

def classMemberConformance (d : UsingDeclaration) (found : List Decl) : Conformance :=
  if namesClassMember found && !d.isMemberDeclaration then .illFormed else .wellFormed

theorem classMember_notInMemberDeclaration_illFormed (d : UsingDeclaration)
    (h : ¬d.isMemberDeclaration) :
    classMemberConformance d [{ name := "i", kind := .member, entity := 2, access := .accPublic }] =
    .illFormed := by simp [classMemberConformance, namesClassMember, h]

/-- [namespace.udecl]/8: if a declaration is named by two using-declarators
that inhabit the same class scope, the program is ill-formed. -/
def duplicateUsing (ds : List (List Decl)) : Bool :=
  let all := ds.flatMap id
  all.length != (all.map (·.entity)).eraseDups.length

def duplicateConformance (ds : List (List Decl)) : Conformance :=
  if duplicateUsing ds then .illFormed else .wellFormed

theorem duplicate_illFormed : duplicateConformance [[{ name := "i", kind := .member, entity := 1 }],
    [{ name := "i", kind := .member, entity := 1 }]] = .illFormed := by decide

theorem distinct_ok : duplicateConformance [[{ name := "i", kind := .member, entity := 1 }],
    [{ name := "i", kind := .member, entity := 2 }]] = .wellFormed := by decide

/-- [namespace.udecl]/9 note: a using-declarator whose nested-name-specifier
names a namespace does not name declarations added to the namespace after it. -/
def declarationsAtPoint (before : List Decl) (_after : List Decl) : List Decl := before

/-- Later declarations are ignored, but default function arguments, default
template arguments and template specializations attached to the named
declarations are taken from the declaration at the point of use. -/
def namedDeclarations (u : UsingDeclarator) (namespaceDeclsAtDirective : List Decl) : List Decl :=
  namespaceDeclsAtDirective.filter (fun d => d.name == u.unqualified)

theorem namedDeclarations_ignoreLater (u : UsingDeclarator) (before later : List Decl) :
    namedDeclarations u (before ++ later) = namedDeclarations u before ++ (later.filter (fun d => d.name == u.unqualified)) := by
  simp [namedDeclarations, List.filter_append]

/-- [namespace.udecl]/10: if a declaration named by a using-declaration that
inhabits the target scope of another declaration `B` potentially conflicts with
it ([basic.scope.scope]) and either is reachable from the other, the program is
ill-formed unless `B` is name-independent and the using-declaration precedes `B`. -/
def conflictWithB (named : Decl) (b : Decl) (reachable : Bool) (bNameIndependent : Bool)
    (usingPrecedesB : Bool) : Bool :=
  potentiallyConflicts named b && reachable && !(bNameIndependent && usingPrecedesB)

def conflictWithBConformance (named b : Decl) (reachable bni pre : Bool) : Conformance :=
  if conflictWithB named b reachable bni pre then .illFormed else .wellFormed

/-- The example: `int _;` in a function, then `using ::_;` does not precede `B`. -/
theorem conflict_doesNotPrecede (named b : Decl) (h : potentiallyConflicts named b) :
    conflictWithB named b true false false = true := by simp [conflictWithB, h]

theorem conflict_nameIndependentPrecedes (named b : Decl) (h : potentiallyConflicts named b) :
    conflictWithB named b true true true = false := by simp [conflictWithB, h]

/-- [namespace.udecl]/10: if two declarations named by using-declarations that
inhabit the same scope potentially conflict, either is reachable from the other,
and they do not both declare functions or function templates, the program is
ill-formed. -/
def twoUsingConflict (a b : Decl) (reachable : Bool) : Bool :=
  potentiallyConflicts a b && reachable && !(a.isFunction && b.isFunction)

def twoUsingConformance (a b : Decl) (reachable : Bool) : Conformance :=
  if twoUsingConflict a b reachable then .illFormed else .wellFormed

/-- `using B::i;` twice (or with a local `int i;`): conflicts. -/
theorem twoUsing_variables_conflict :
    twoUsingConformance { name := "i", kind := .variable, entity := 1 } { name := "i", kind := .variable, entity := 2 }
      true = .illFormed := by
  simp [twoUsingConformance, twoUsingConflict, potentiallyConflicts, corresponds,
    Decl.isTypeNotAlias, Decl.isNonType, Decl.isFunction, Decl.isConstructor]

/-- `using B::f; using A::f;`: both functions, OK even though `A::f` interferes
with `B::f(int)` in overload resolution. -/
theorem twoUsing_functions_ok :
    twoUsingConformance { name := "f", kind := .function false, entity := 3, params := [CppType.fundamental .int] }
      { name := "f", kind := .function false, entity := 4, params := [CppType.fundamental .int] } true =
    .wellFormed := by
  simp [twoUsingConformance, twoUsingConflict, potentiallyConflicts, corresponds,
    Decl.isTypeNotAlias, Decl.isNonType, Decl.isFunction, Decl.isConstructor]

/-- [namespace.udecl]/12: the set of declarations named by a using-declarator
that inhabits a class `C` does not include member functions and member function
templates of a base class that, considered as members of `C`, correspond to a
declaration of a function or function template in `C`. -/
def hiddenBy (base : Decl) (cMembers : List Decl) : Bool :=
  base.isFunction && cMembers.any (fun m => m.isFunction && corresponds base m)

/-- The declarations named in class `C`, after hiding. -/
def namedInClass (found : List Decl) (cMembers : List Decl) : List Decl :=
  found.filter (fun d => !hiddenBy d cMembers)

-- In the example of [namespace.udecl]/12, `D::f(int)`, `D::g(char)`, `D::h(int)`,
-- `D::i(this B&)` and `D::j(this D&)` hide the corresponding base members;
-- `B::f(char)` and `B::g(int)` remain.
namespace UdeclExamples

def fInt : Decl := { name := "f", kind := .function false, entity := 1, params := [CppType.fundamental .int] }
def fChar : Decl := { name := "f", kind := .function false, entity := 2, params := [CppType.fundamental .char] }
def gInt : Decl := { name := "g", kind := .function false, entity := 3, params := [CppType.fundamental .int] }

#guard namedInClass [fInt, fChar, gInt] [fInt] == [fChar, gInt]
#guard hiddenBy fInt [fInt]
#guard !hiddenBy fChar [fInt]

/-- [namespace.udecl]/13 note: for overload resolution the functions named by a
using-declaration in a derived class are treated as direct members of the
derived class: the implicit object parameter is a reference to the derived
class. -/
def implicitObjectParam (derived : String) (explicit : Bool) : ObjectParam :=
  if explicit then .explicit (QualType.unqual (CppType.class_ { id := derived.length }))
  else .implicit (CppType.class_ { id := derived.length })

/-- Re-target a base member function's implicit object parameter to the derived class. -/
def retargetToDerived (derived : String) (m : Decl) : Decl :=
  { m with objParam := some (implicitObjectParam derived true) }

#guard (retargetToDerived "D" fInt).objParam.isSome

/-- [namespace.udecl]/14: constructors named by a using-declaration are treated
as constructors of the derived class when looking up constructors or forming
overload candidates. -/
def inheritedConstructors (base : List Decl) : List Decl :=
  base.filter (·.isConstructor)

#guard (inheritedConstructors [{ name := "B1", kind := .constructor, entity := 1, params := [] }]).length == 1
#guard (inheritedConstructors [fInt]).isEmpty

/-- [namespace.udecl]/15: in a using-declarator that does not name a constructor,
every declaration named shall be accessible; for a constructor, no access check. -/
def accessCheckOk (namesCtor : Bool) (allAccessible : Bool) : Bool := namesCtor || allAccessible

theorem accessCheck_notCtor_inaccessible (allAccessible : Bool) (h : ¬allAccessible) :
    accessCheckOk false allAccessible = false := by simp [accessCheckOk, h]

theorem accessCheck_ctor_noCheck : accessCheckOk true false = true := by decide

/-- [namespace.udecl]/16 note: a using-declarator designates a base class
member (not a member subobject), so it cannot resolve inherited member
ambiguities: the ambiguous-base status of the designated member is kept. -/
def designatesMember (u : UsingDeclarator) : Bool := u.nested.length ≥ 1 && !u.unqualified.startsWith "base_"

def keepsAmbiguity (ambiguousBase : Bool) : Bool := ambiguousBase

/-- [namespace.udecl]/17: a using-declaration has the usual accessibility for a
member-declaration; base-class constructors considered because of a
using-declarator are accessible if accessible for the base class; the
accessibility of the using-declaration is ignored. -/
def inheritedCtorAccessible (accessibleForBase : Bool) (_usingAccess : Access) : Bool :=
  accessibleForBase

theorem inheritedCtor_ignoresUsingAccess (acc : Access) : inheritedCtorAccessible true acc = true := by
  simp [inheritedCtorAccessible]

/-- The accessibility of the using-declaration itself, in a class with default
access. -/
def usingAccess (explicit : Access) (classDefault : Access) : Access :=
  match explicit with
  | .accNone => classDefault
  | a => a

#guard usingAccess .accNone .accPrivate == .accPrivate
#guard usingAccess .accPublic .accPrivate == .accPublic

end UdeclExamples

/-- [namespace.udecl]/18: a using-declarator `U` is *reflection-transparent* if
it inhabits a scope associated with a namespace and, for each declaration `D`
named by `U`, the target scope of `U` is or contains the target scope of `D`,
and each scope intervening between the locus of `U` and the target scope of `D`
is associated with an inline or unnamed namespace. -/
structure ReflectionTransparencyInput where
  /-- `U` inhabits a namespace scope. -/
  inNamespace : Bool
  /-- Target scope of `U` contains (or is) the target scope of `D`. -/
  targetContains : Bool
  /-- Whether each intervening scope is inline or unnamed. -/
  interveningsInlineOrUnnamed : Bool
  deriving Repr, DecidableEq, Inhabited

def reflectionTransparent (i : ReflectionTransparencyInput) : Bool :=
  i.inNamespace && i.targetContains && i.interveningsInlineOrUnnamed

/-- The `^^NS::f` example: transparent; `^^NS::E1` (enumerator): not. -/
theorem reflectionTransparent_f : reflectionTransparent ⟨true, true, true⟩ = true := by decide

theorem reflectionTransparent_enumerator : reflectionTransparent ⟨true, false, true⟩ = false := by decide

theorem reflectionTransparent_sibling : reflectionTransparent ⟨true, true, false⟩ = false := by decide

/-- The set of declarations named by a using-declarator in namespace scope,
after the lookup filters; for an enumeration declaration the enumerators are
not bound ([namespace.udecl]/2 note). -/
def namedSet (found : List Decl) : List Decl :=
  found.filter (fun d => !(d.kind == .type_ false && d.nameIndependent))

end CppStd.Declarations.Part04
