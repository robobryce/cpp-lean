import CppStd.Declarations.Part04.FunctionDef.Coroutine

/-!
# [dcl.fct.def.replace]: replaceable function definitions

[declarations.tex] lines 7771–7813. One paragraph, defining *replaceable
function*, *replacement function*, and the requirements on a declaration of a
replacement function; no diagnostic is required if they are violated.
-/

namespace CppStd.Declarations.Part04

/-- The functions from [replacement.functions] whose definitions are supplied
by the implementation and may be replaced. -/
inductive ReplaceableFunction where
  /-- `std::allocator<T>::allocate`, `allocate_at_least`, `deallocate`. -/
  | allocate
  | allocateAtLeast
  | deallocate
  /-- The replaceable standard library functions of [replacement.functions]/1:
  `std::pmr::memory_resource` members, `_Allocator` members ... -/
  | memoryResourceMember (name : String)
  /-- Class member operators `operator new`, `operator delete` of
  [replacement.functions]/3 (not replaceable: listed for completeness). -/
  | classMemberOperator (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- The standard C++ library functions that are replaceable
([replacement.functions]/2). -/
def replaceableLibraryFunctions : List String :=
  ["std::pmr::memory_resource::do_allocate", "std::pmr::memory_resource::do_deallocate",
    "std::pmr::memory_resource::do_is_equal", "std::pmr::memory_resource::allocate",
    "std::pmr::memory_resource::deallocate", "std::pmr::memory_resource::is_equal",
    "std::pmr::polymorphic_allocator::allocate", "std::pmr::polymorphic_allocator::deallocate",
    "std::pmr::polymorphic_allocator::construct", "std::pmr::polymorphic_allocator::destroy",
    "std::pmr::polymorphic_allocator::select_on_container_copy_construction",
    "std::pmr::polymorphic_allocator::resource"]

/-- Whether the replaceable function is declared in a standard library
header, i.e. is one of the library functions above (as opposed to an
implementation-supplied function not declared in a header). -/
def ReplaceableFunction.inLibraryHeader (f : ReplaceableFunction) : Bool :=
  match f with
  | .memoryResourceMember n => replaceableLibraryFunctions.contains ("std::pmr::" ++ n)
  | _ => false

/-- [dcl.fct.def.replace]/1: a definition provided by a program with the
signature of a replaceable function. -/
structure ReplacementFunction where
  /-- The replaceable function replaced. -/
  target : ReplaceableFunction
  /-- The name of the replacement function; must equal the target's name. -/
  name : String
  /-- Return type; shall be the same as that of the replaceable function. -/
  returnType : CppType
  /-- Parameter types; they must make the declaration a valid redeclaration
  of the declaration in the header, when the target is declared there. -/
  params : List CppType
  /-- Whether the declaration is `inline`. -/
  isInline : Bool
  /-- Whether the declaration is attached to the global module
  ([module.interface]). -/
  onGlobalModule : Bool
  /-- The language linkage of the declaration ([dcl.link]). -/
  languageLinkage : String
  deriving Inhabited

/-- The signature of the replaceable function, as declared by the
implementation. -/
structure ReplaceableSignature where
  name : String
  returnType : CppType
  params : List CppType
  deriving Inhabited

/-- Signature of each replaceable function. -/
def ReplaceableFunction.signature : ReplaceableFunction → ReplaceableSignature
  | .allocate => ⟨"allocate", CppType.pointer (QualType.unqual (CppType.fundamental .void)), [.fundamental .void]⟩
  | .allocateAtLeast => ⟨"allocate_at_least", CppType.pointer (QualType.unqual (CppType.fundamental .void)), [.fundamental .void]⟩
  | .deallocate => ⟨"deallocate", .fundamental .void, [CppType.pointer (QualType.unqual (CppType.fundamental .void))]⟩
  | .memoryResourceMember n => ⟨n, .fundamental .void, []⟩
  | .classMemberOperator n => ⟨n, .fundamental .void, [CppType.pointer (QualType.unqual (CppType.fundamental .void))]⟩

/-- Whether `a` would be valid as a redeclaration of `b`: same name, same
return type and same parameter types ([basic.link], [dcl.fct]/11). -/
def validRedeclaration (a : ReplaceableSignature) (b : ReplaceableSignature) : Bool :=
  a.name == b.name && cppTypeCode a.returnType == cppTypeCode b.returnType &&
    (a.params.map cppTypeCode) == (b.params.map cppTypeCode)

theorem validRedeclaration_refl (a : ReplaceableSignature) : validRedeclaration a a := by
  simp [validRedeclaration]

theorem validRedeclaration_symm {a b : ReplaceableSignature} (h : validRedeclaration a b) :
    validRedeclaration b a := by
  simp only [validRedeclaration, beq_iff_eq, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.symm, h.1.2.symm⟩, h.2.symm⟩

theorem validRedeclaration_trans {a b c : ReplaceableSignature}
    (h₁ : validRedeclaration a b) (h₂ : validRedeclaration b c) :
    validRedeclaration a c := by
  simp only [validRedeclaration, beq_iff_eq, Bool.and_eq_true] at h₁ h₂ ⊢
  exact ⟨⟨h₁.1.1.trans h₂.1.1, h₁.1.2.trans h₂.1.2⟩, h₁.2.trans h₂.2⟩

/-- The requirements of [dcl.fct.def.replace]/1 on a declaration of a
replacement function, as a record of which are satisfied. -/
structure ReplacementConformance where
  notInline : Bool
  attachedToGlobalModule : Bool
  cppLanguageLinkage : Bool
  sameReturnType : Bool
  /-- Only required if the target is declared in a standard library header. -/
  validAsRedeclaration : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Check a replacement function against the requirements. -/
def replacementConformance (r : ReplacementFunction) : ReplacementConformance :=
  let sig := r.target.signature
  { notInline := !r.isInline
    attachedToGlobalModule := r.onGlobalModule
    cppLanguageLinkage := r.languageLinkage == "C++"
    sameReturnType := cppTypeCode r.returnType == cppTypeCode sig.returnType
    validAsRedeclaration :=
      !r.target.inLibraryHeader ||
        validRedeclaration ⟨r.name, r.returnType, r.params⟩ sig }

/-- A replacement function satisfies the requirements iff every check holds;
the redeclaration requirement applies only to functions declared in a
standard library header. -/
def ReplacementConformance.satisfied (c : ReplacementConformance) : Bool :=
  c.notInline && c.attachedToGlobalModule && c.cppLanguageLinkage && c.sameReturnType &&
    c.validAsRedeclaration

/-- A replacement satisfies the requirements iff it is not `inline`, is
attached to the global module, has C++ language linkage, has the same return
type as the replaceable function and, when the target is declared in a
standard library header, is a valid redeclaration of that declaration. -/
theorem replacementConformance_satisfied_eq (r : ReplacementFunction) :
    (replacementConformance r).satisfied =
      (!r.isInline && r.onGlobalModule && r.languageLinkage == "C++" &&
        cppTypeCode r.returnType == cppTypeCode r.target.signature.returnType &&
        (!r.target.inLibraryHeader ||
          validRedeclaration ⟨r.name, r.returnType, r.params⟩ r.target.signature)) := rfl

/-- In particular, a library-header replacement must be a valid
redeclaration. -/
theorem replacementConformance_libraryHeader (r : ReplacementFunction)
    (h : r.target.inLibraryHeader = true)
    (hs : (replacementConformance r).satisfied = true) :
    validRedeclaration ⟨r.name, r.returnType, r.params⟩ r.target.signature = true := by
  simp only [replacementConformance_satisfied_eq, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, h, Bool.not_true] at hs
  rcases hs.2 with h | h
  · contradiction
  · exact h

theorem replacementConformance_notInline (r : ReplacementFunction)
    (hs : (replacementConformance r).satisfied = true) : r.isInline = false := by
  simp only [replacementConformance_satisfied_eq, Bool.and_eq_true, beq_iff_eq] at hs
  simpa using hs.1.1.1.1

/-- [dcl.fct.def.replace]/1: a program may provide a replacement; if the
declaration violates any requirement the program is ill-formed, no diagnostic
required. Replacement occurs prior to program startup. -/
def replacementDeclarationConformance (r : ReplacementFunction) : Conformance :=
  if (replacementConformance r).satisfied then .wellFormed else .illFormedNDR

theorem replacementDeclaration_wellFormed (r : ReplacementFunction)
    (h : (replacementConformance r).satisfied = true) :
    replacementDeclarationConformance r = .wellFormed := by
  simp [replacementDeclarationConformance, h]

theorem replacementDeclaration_illFormedNDR (r : ReplacementFunction)
    (h : ¬(replacementConformance r).satisfied) :
    replacementDeclarationConformance r = .illFormedNDR := by
  simp [replacementDeclarationConformance, h]

/-- Replacement occurs prior to program startup ([basic.start]). -/
inductive ProgramPhase where
  /-- Before `main` is called. -/
  | beforeStartup
  /-- While the program runs. -/
  | running
  | atExit
  deriving Repr, DecidableEq, Inhabited

/-- The version of a replaceable function that is called in a given phase:
`true` = the program's replacement function, `false` = the
implementation-supplied version. Because replacement occurs prior to program
startup, the choice does not depend on the phase. -/
def activeVersion (_phase : ProgramPhase) (hasReplacement : Bool) : Bool :=
  hasReplacement

/-- Replacement occurs prior to program startup ([basic.start]): the
version active after startup is the same as the one active before it. -/
theorem activeVersion_stable (hasReplacement : Bool) :
    activeVersion .beforeStartup hasReplacement = activeVersion .running hasReplacement := rfl

theorem activeVersion_withReplacement : ∀ phase, activeVersion phase true = true := by
  intro phase; cases phase <;> rfl
theorem activeVersion_withoutReplacement : ∀ phase, activeVersion phase false = false := by
  intro phase; cases phase <;> rfl

/-- The implementation-supplied definition is an otherwise-unnamed function
with no linkage. -/
def implementationVersionLinkage : Linkage := .none

/-- The one-definition rule ([basic.def.odr]) applies to replacement
definitions supplied by the program: at most one defining declaration. -/
def odrOk (definitions : List ReplacementFunction) : Bool :=
  match definitions with
  | [] | [_] => true
  | _ => false

theorem odrOk_le_one : ∀ ds : List ReplacementFunction, odrOk ds → ds.length ≤ 1 := by
  intro ds h
  cases ds with
  | nil => simp
  | cons a as =>
    cases as with
    | nil => simp
    | cons b bs => simp [odrOk] at h

namespace ReplacementExamples

/-- `operator new` style replacement: `void* allocate(std::size_t)`. -/
def myAllocate : ReplacementFunction :=
  { target := .allocate
    name := "allocate"
    returnType := CppType.pointer (QualType.unqual (CppType.fundamental .void))
    params := [.fundamental .void]
    isInline := false
    onGlobalModule := true
    languageLinkage := "C++" }

#guard (replacementConformance myAllocate).satisfied
#guard replacementDeclarationConformance myAllocate == .wellFormed

/-- An `inline` replacement: ill-formed, no diagnostic required. -/
def inlineAllocate : ReplacementFunction := { myAllocate with isInline := true }

#guard replacementDeclarationConformance inlineAllocate == .illFormedNDR

/-- A replacement with a different return type. -/
def badReturn : ReplacementFunction :=
  { myAllocate with returnType := CppType.fundamental .int }

#guard replacementDeclarationConformance badReturn == .illFormedNDR

/-- A replacement declared in a standard library header with a parameter
list that is not a valid redeclaration. -/
def badParams : ReplacementFunction :=
  { target := .memoryResourceMember "memory_resource::do_allocate"
    name := "do_allocate"
    returnType := CppType.pointer (QualType.unqual (CppType.fundamental .void))
    params := []
    isInline := false
    onGlobalModule := true
    languageLinkage := "C++" }

#guard (replacementConformance badParams).validAsRedeclaration == false
#guard replacementDeclarationConformance badParams == .illFormedNDR

end ReplacementExamples

end CppStd.Declarations.Part04
