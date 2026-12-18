import CppStd.Declarations.Part04.Enum.Decl

/-!
# [enum.udecl]: the `using enum` declaration

[declarations.tex] lines 8342–8422 (paragraphs 1–4) and its grammar.
-/

namespace CppStd.Declarations.Part04

/-- [enum.udecl] grammar: `using-enum-declarator` is a
nested-name-specifier followed by an identifier or a simple-template-id,
or a splice-type-specifier. -/
inductive UsingEnumDeclarator where
  /-- `nested-name-specifier? identifier` or `nested-name-specifier? simple-template-id`. -/
  | named (nested : Option String) (name : String)
  /-- A `splice-type-specifier`, designating the type the splice designates. -/
  | splice (splice : String)
  deriving Repr, DecidableEq, Inhabited

/-- [enum.udecl] grammar: `using enum using-enum-declarator ;`. -/
structure UsingEnumDeclaration where
  declarator : UsingEnumDeclarator
  /-- Scope in which the declaration appears. -/
  inClassScope : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [enum.udecl]/1: a declarator of the form splice-type-specifier
designates the same type as the splice; any other declarator names the set
of declarations found by type-only lookup. -/
def typeOnlyLookup (d : UsingEnumDeclarator) : List String :=
  match d with
  | .named _ name => [name]
  | .splice s => [s]

/-- [enum.udecl]/1: the declarator shall designate a non-dependent type
with a reachable enum-specifier. -/
structure EnumTarget where
  /-- The enumeration type designated. -/
  enumName : String
  /-- Whether the type is non-dependent. -/
  nonDependent : Bool
  /-- Whether a reachable enum-specifier exists. -/
  reachableSpecifier : Bool
  /-- The enumerators of the enum-specifier. -/
  enumerators : List String
  deriving Repr, DecidableEq, Inhabited

/-- [enum.udecl]/1: the conformance of a using-enum-declarator. -/
def UsingEnumDeclaration.conformance (_d : UsingEnumDeclaration) (t : EnumTarget) : Conformance :=
  if t.nonDependent && t.reachableSpecifier then .wellFormed else .illFormed

theorem conformance_ok (_d : UsingEnumDeclaration) (t : EnumTarget)
    (h₁ : t.nonDependent) (h₂ : t.reachableSpecifier) : _d.conformance t = .wellFormed := by
  simp [UsingEnumDeclaration.conformance, h₁, h₂]

theorem conformance_dependent_illFormed (d : UsingEnumDeclaration) (t : EnumTarget)
    (h : ¬t.nonDependent) : d.conformance t = .illFormed := by
  simp [UsingEnumDeclaration.conformance, h]

theorem conformance_unreachable_illFormed (d : UsingEnumDeclaration) (t : EnumTarget)
    (h : ¬t.reachableSpecifier) : d.conformance t = .illFormed := by
  simp [UsingEnumDeclaration.conformance, h]

/-- [enum.udecl]/2: a using-enum-declaration is equivalent to a
using-declaration for each enumerator. -/
def toUsingDeclarations (d : UsingEnumDeclaration) (t : EnumTarget) : List Decl :=
  t.enumerators.map (fun e =>
    { name := e, kind := .enumerator, entity := e.length, isUsing := true,
      access := if d.inClassScope then .accPublic else .accNone })

theorem toUsingDeclarations_length (d : UsingEnumDeclaration) (t : EnumTarget) :
    (toUsingDeclarations d t).length = t.enumerators.length := by
  simp [toUsingDeclarations]

theorem toUsingDeclarations_allUsing (d : UsingEnumDeclaration) (t : EnumTarget) :
    ∀ x ∈ toUsingDeclarations d t, x.isUsing = true := by
  intro x hx
  simp only [toUsingDeclarations, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  rfl

/-- [enum.udecl]/3: in class scope the enumerators are made available via
member lookup. -/
def memberLookupAvailable (d : UsingEnumDeclaration) : Bool := d.inClassScope

/-- [enum.udecl]/4: two using-enum-declarations that introduce two
enumerators of the same name conflict. -/
def conflict (t₁ t₂ : EnumTarget) : Bool :=
  t₁.enumerators.any (fun e => t₂.enumerators.any (fun f => decide (f = e)))

theorem conflict_symm {t₁ t₂ : EnumTarget} (h : conflict t₁ t₂) : conflict t₂ t₁ := by
  simp only [conflict, List.any_eq_true, decide_eq_true_iff] at h ⊢
  obtain ⟨e, he, f, hf, hfe⟩ := h
  exact ⟨f, hf, e, he, hfe.symm⟩

theorem conflict_self (t : EnumTarget) (h : ∃ e ∈ t.enumerators, True) : conflict t t := by
  obtain ⟨e, he, _⟩ := h
  simp only [conflict, List.any_eq_true, decide_eq_true_iff]
  exact ⟨e, he, e, he, rfl⟩

def conflictConformance (t₁ t₂ : EnumTarget) : Conformance :=
  if conflict t₁ t₂ then .illFormed else .wellFormed

namespace UsingEnumExamples

def plainE : UsingEnumDeclaration := UsingEnumDeclaration.mk (.named none "E") false


/-- `enum E { x };` with `int E;` in the way: `using enum E;` is OK
(type-only lookup). -/
def eTarget : EnumTarget := EnumTarget.mk "E" true true ["x"]

#guard typeOnlyLookup (UsingEnumDeclarator.named none "E") == ["E"]
#guard plainE.conformance eTarget == .wellFormed

-- `using F = E; using enum F;` is OK: the alias designates the enumeration.
def fTarget : EnumTarget := EnumTarget.mk "F" true true ["x"]

#guard plainE.conformance fTarget == .wellFormed

/-- `using enum EE<T>;` for a dependent `T` is ill-formed. -/
def dependentTarget : EnumTarget := EnumTarget.mk "EE<T>" false true []

#guard plainE.conformance dependentTarget == .illFormed

/-- `enum class fruit { orange, apple };` in `struct S { using enum fruit; }`. -/
def fruitTarget : EnumTarget := EnumTarget.mk "fruit" true true ["orange", "apple"]

#guard (toUsingDeclarations { declarator := .named none "fruit", inClassScope := true } fruitTarget).map
    (fun d => d.name) == ["orange", "apple"]
#guard memberLookupAvailable { declarator := .named none "fruit", inClassScope := true }

/-- `enum class color { red, orange };`: `color::orange` conflicts with
`fruit::orange`. -/
def colorTarget : EnumTarget := EnumTarget.mk "color" true true ["red", "orange"]

#guard conflict fruitTarget colorTarget
#guard conflictConformance fruitTarget colorTarget == .illFormed

end UsingEnumExamples

end CppStd.Declarations.Part04
