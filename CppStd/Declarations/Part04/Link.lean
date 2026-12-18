import CppStd.Declarations.Part04.Asm

/-!
# [dcl.link]: linkage specifications

[declarations.tex] lines 9425–9646 (paragraphs 1–10) and its grammar.
-/

namespace CppStd.Declarations.Part04

/-- [dcl.link]/1: language linkage of a function type, function or variable
whose name has external linkage. -/
inductive LanguageLinkage where
  /-- `"C"` language linkage. -/
  | c
  /-- `"C++"` language linkage, the default. -/
  | cpp
  /-- Any other unevaluated-string: conditionally-supported, with
  implementation-defined semantics. -/
  | other (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- The unevaluated-string indicating a language linkage. -/
def LanguageLinkage.spelling : LanguageLinkage → String
  | .c => "C"
  | .cpp => "C++"
  | .other n => n

/-- [dcl.link]/1: the default language linkage of all function types,
functions and variables is C++ language linkage. -/
def defaultLanguageLinkage : LanguageLinkage := .cpp

/-- Whether an entity has language linkage: a function or variable whose name
has external linkage, or a function type. -/
def hasLanguageLinkage (isFunctionOrVariable : Bool) (nameLinkage : Linkage) : Bool :=
  isFunctionOrVariable && nameLinkage == .external

/-- [dcl.link]/1: two function types with different language linkages are
distinct types even if otherwise identical. -/
def functionTypesDistinct (l₁ l₂ : LanguageLinkage) (otherwiseIdentical : Bool) : Bool :=
  l₁ != l₂ && otherwiseIdentical

theorem functionTypesDistinct_c_cpp : functionTypesDistinct .c .cpp true = true := by decide
theorem functionTypesDistinct_same : functionTypesDistinct .cpp .cpp true = false := by decide

/-- [dcl.link]/2 grammar: `linkage-specification : extern unevaluated-string
{ declaration-seq? }` or `extern unevaluated-string name-declaration`. -/
inductive LinkageSpecification where
  /-- `extern string { declaration-seq? }`. -/
  | block (linkage : LanguageLinkage) (decls : List Decl)
  /-- `extern string name-declaration`. -/
  | single (linkage : LanguageLinkage) (decl : Decl)
  deriving Inhabited

/-- [dcl.link]/2: this document specifies the semantics for the
unevaluated-strings `"C"` and `"C++"`; any other is conditionally-supported
with implementation-defined semantics, and requires a diagnostic when unknown
to the implementation. -/
def LinkageSpecification.support (l : LanguageLinkage) : BehaviorClass :=
  match l with
  | .c | .cpp => .defined
  | .other _ => .conditionallySupported

def LinkageSpecification.otherSemantics (l : LanguageLinkage) : BehaviorClass :=
  match l with
  | .other _ => .implementationDefined
  | _ => .defined

/-- An unknown language linkage requires a diagnostic. -/
def LinkageSpecification.conformance (s : LinkageSpecification) (known : LanguageLinkage → Bool) : Conformance :=
  match s with
  | .block l _ | .single l _ =>
    if known l then .wellFormed else .illFormed

theorem linkageSpecification_c_wellFormed (s : LinkageSpecification) (h : ∀ l, known l = true) :
    s.conformance known = .wellFormed := by
  cases s <;> simp [LinkageSpecification.conformance, h]

/-- [dcl.link]/2 recommendation: the spelling should be taken from the document
defining the language (`Ada`, not `ADA`). -/
def recommendedSpelling : LanguageLinkage → String
  | .other "ADA" => "Ada"
  | .other "FORTRAN" => "Fortran"
  | l => l.spelling

#guard recommendedSpelling (.other "ADA") == "Ada"

/-- [dcl.link]/3: every implementation shall provide for linkage to C, `"C"`,
and C++, `"C++"`. -/
def providedLinkages : List LanguageLinkage := [.c, .cpp]

theorem providedLinkages_includes_c_cpp :
    .c ∈ providedLinkages ∧ .cpp ∈ providedLinkages := by decide

/-- [dcl.link]/4: a module-import-declaration in a linkage specification with
other than C++ language linkage is conditionally-supported with
implementation-defined semantics. -/
def moduleImportBehavior (l : LanguageLinkage) : BehaviorClass :=
  match l with
  | .cpp => .defined
  | _ => .conditionallySupported

/-- [dcl.link]/5: linkage specifications nest; the innermost determines the
language linkage. A linkage specification does not establish a scope. -/
def innermostLinkage (outer : LanguageLinkage) (inner : Option LanguageLinkage) : LanguageLinkage :=
  inner.getD outer

theorem innermostLinkage_none (l : LanguageLinkage) : innermostLinkage l none = l := rfl
theorem innermostLinkage_inner (l : LanguageLinkage) (i : LanguageLinkage) :
    innermostLinkage l (some i) = i := rfl

/-- A linkage specification does not establish a scope: the declarations it
contains belong to the enclosing scope. -/
def declarationsBelongToEnclosing (s : LinkageSpecification) : List Decl :=
  match s with
  | .block _ ds => ds
  | .single _ d => [d]

/-- [dcl.link]/5: a linkage-specification shall inhabit a namespace scope. -/
def linkageSpecificationScopeOk (s : ScopeKind) : Bool := s == .namespace

def linkageScopeConformance (s : ScopeKind) : Conformance :=
  if linkageSpecificationScopeOk s then .wellFormed else .illFormed

/-- [dcl.link]/5: the specified language linkage applies to the function types
of all function declarators and to all functions and variables whose names
have external linkage. -/
def appliesToEntity (nameLinkage : Linkage) : Bool := nameLinkage == .external

/-- The language linkage of a function declared inside a specification with
linkage `l`: its type has linkage `l`; the function itself has `l` only if its
name has external linkage. -/
def entityLinkage (l : LanguageLinkage) (nameLinkage : Linkage) : Option LanguageLinkage :=
  if appliesToEntity nameLinkage then some l else none

/-- `extern "C" { static void f4(); }`: the name has internal linkage, so `f4`
has no language linkage; its type has C language linkage. -/
def f4TypeLinkage : LanguageLinkage := .c
def f4EntityLinkage : Option LanguageLinkage := entityLinkage .c .internal

#guard f4EntityLinkage.isNone
#guard (entityLinkage .c .external).isSome

/-- `extern "C" typedef void FUNC(); FUNC f2;`: `f2` has C++ language linkage
and its type has C language linkage. -/
def typeLinkageOfTypedef : LanguageLinkage := .c

def f2Linkage : LanguageLinkage := entityLinkage .cpp .external |>.getD .cpp

#guard f2Linkage == .cpp

/-- [dcl.link]/5: a C language linkage is ignored in determining the language
linkage of class members, friend functions with a trailing requires-clause, and
the function type of non-static class member functions. -/
def ignoresCLinkage (kind : DeclKind) (isFriendWithRequires : Bool) (isNonStaticMember : Bool) : Bool :=
  kind == .member || isFriendWithRequires || isNonStaticMember

def memberLanguageLinkage (specified : LanguageLinkage) (kind : DeclKind) (isNonStaticMember : Bool) :
    LanguageLinkage :=
  if ignoresCLinkage kind false isNonStaticMember then .cpp else specified

#guard memberLanguageLinkage .c (.function false) true == .cpp
#guard memberLanguageLinkage .c (.function false) false == .c

/-- [dcl.link]/6: if two declarations of an entity give it different language
linkages, the program is ill-formed; no diagnostic is required if neither
declaration is reachable from the other. -/
def linkageMismatchConformance (l₁ l₂ : Option LanguageLinkage) (eitherReachable : Bool) : Conformance :=
  if l₁ != l₂ then
    if eitherReachable then .illFormed else .illFormedNDR
  else .wellFormed

theorem mismatch_reachable_illFormed : linkageMismatchConformance (some .c) (some .cpp) true = .illFormed := by
  decide

theorem mismatch_unreachable_NDR : linkageMismatchConformance (some .c) (some .cpp) false = .illFormedNDR := by
  decide

theorem match_wellFormed : linkageMismatchConformance (some .c) (some .c) true = .wellFormed := by decide

/-- [dcl.link]/6: a redeclaration of an entity without a linkage specification
inherits the language linkage of the entity and (if applicable) its type. -/
def inheritsLinkage (specified : Option LanguageLinkage) (previous : Option LanguageLinkage) :
    Option LanguageLinkage :=
  match specified with
  | some l => some l
  | none => previous

theorem inheritsLinkage_unspecified (previous : Option LanguageLinkage) :
    inheritsLinkage none previous = previous := rfl

/-- [dcl.link]/7: two declarations declare the same entity if they
(re)introduce the same name, one declares a function or variable with C
language linkage, and the other declares such an entity or a variable that
belongs to the global scope. -/
def sameEntity (a : Decl) (aLink : LanguageLinkage) (b : Decl) (bLink : Option LanguageLinkage)
    (bGlobalVariable : Bool) : Bool :=
  a.name == b.name && (aLink == .c || bLink == some .c) &&
    (bLink.isSome || bGlobalVariable)

-- The example: `A::f` and `B::f` refer to the same function; `A::x` clashes
-- with the global `x`; `g` with C linkage has two definitions (ill-formed).
namespace LinkExamples

def aF : Decl := { name := "f", kind := .function false, entity := 1 }
def bF : Decl := { name := "f", kind := .function false, entity := 2 }
def globalX : Decl := { name := "x", kind := .variable, entity := 3 }
def aX : Decl := { name := "x", kind := .function false, entity := 4 }

#guard sameEntity aF .c bF (some .c) false
#guard sameEntity aX .c globalX none true
#guard !sameEntity aF .cpp bF (some .cpp) false

/-- Two definitions of a C-linkage function: ill-formed ([basic.def.odr]). -/
def twoDefinitions_illFormed (defs : Nat) : Conformance :=
  if defs > 1 then .illFormed else .wellFormed

#guard twoDefinitions_illFormed 2 == .illFormed

end LinkExamples

/-- [dcl.link]/8: a declaration directly contained in a linkage-specification
is treated as if it contains `extern` for the purpose of determining the
linkage of the name and whether it is a definition; it shall not have a
storage-class-specifier. -/
inductive StorageClassSpecifier where
  | static | threadLocal | extern | mutable
  deriving Repr, DecidableEq, Inhabited

def containedDeclarationOk (hasStorageClassSpec : Bool) : Bool := !hasStorageClassSpec

def containedDeclarationConformance (hasStorageClassSpec : Bool) : Conformance :=
  if containedDeclarationOk hasStorageClassSpec then .wellFormed else .illFormed

/-- `extern "C" static void g();` is ill-formed. -/
theorem static_in_linkage_illFormed : containedDeclarationConformance true = .illFormed := by decide

/-- `extern "C" { int i; }` is a definition; `extern "C" int i;` is not. -/
def isDefinition (inBlock : Bool) (hasInitializer : Bool) : Bool :=
  inBlock || hasInitializer

#guard !isDefinition false false
#guard isDefinition true false

/-- [dcl.link]/9 note: since the language linkage is part of a function type,
when indirection through a pointer to C function yields an lvalue, the
function it refers to is considered a C function. -/
def indirectionKeepsLinkage (pointerTo : LanguageLinkage) : LanguageLinkage := pointerTo

#guard indirectionKeepsLinkage .c == .c

/-- [dcl.link]/10: linkage from C++ to entities defined in other languages and
from other languages to C++ is implementation-defined and language-dependent. -/
def crossLanguageLinkage : BehaviorClass := .implementationDefined

end CppStd.Declarations.Part04
