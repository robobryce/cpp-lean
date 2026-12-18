import CppStd.Core
import CppStd.LibIntro.Part02.Common

/-!
# [constraints] Constraints on programs: namespaces
-/

namespace CppStd.LibIntro.Part02

/-- A qualified namespace name, outermost component first. -/
abbrev NamespacePath := List String

/-- Namespace `std` or a namespace within namespace `std`. -/
def isStdNamespace : NamespacePath → Bool
  | "std" :: _ => true
  | _ => false

/-- Namespace `posix` or a namespace within namespace `posix`. -/
def isPosixNamespace : NamespacePath → Bool
  | "posix" :: _ => true
  | _ => false

/-- A top-level namespace whose name is `std` followed by one or more digits
([namespace.future]). -/
def isFutureStdNamespace : NamespacePath → Bool
  | [n] => "std".isPrefixOf n && (n.drop 3).length > 0 && (n.drop 3).all Char.isDigit
  | _ => false

/-- [constraints.overview]/1: the restrictions [constraints] places on a program's
use of the library, each with the subclause that specifies it. -/
inductive ConstraintTopic where
  /-- Use of namespaces ([namespace.std]). -/
  | namespaces
  /-- Use of reserved names ([reserved.names]). -/
  | reservedNames
  /-- Use of headers ([alt.headers]). -/
  | headers
  /-- Use of standard library classes as base classes ([derived.classes]). -/
  | baseClasses
  /-- Definitions of replacement functions ([replacement.functions]). -/
  | replacementFunctions
  /-- Installation of handler functions during execution ([handler.functions]). -/
  | handlerFunctions
  deriving Repr, DecidableEq

/-- The things a program may do that [namespace.std] restricts. -/
inductive StdNamespaceAction where
  /-- Adds a declaration or definition to the given namespace ([namespace.std]/1). -/
  | addsDeclaration (ns : NamespacePath)
  /-- Adds a template specialization for a standard library class template to
  `std`, which depends on a program-defined type or not, and meets the
  requirements for the original template or not ([namespace.std]/2). -/
  | classTemplateSpecialization (dependsOnProgramDefined : Bool) (meetsRequirements : Bool)
  /-- Declares an explicit or partial specialization of a standard library
  variable template, permitted by its specification or not ([namespace.std]/3). -/
  | variableTemplateSpecialization (permitted : Bool)
  /-- Declares an explicit specialization of a member function of a standard
  library class template ([namespace.std]/4). -/
  | memberFunctionSpecialization
  /-- Declares an explicit specialization of a member function template of a
  standard library class or class template ([namespace.std]/4). -/
  | memberFunctionTemplateSpecialization
  /-- Declares an explicit or partial specialization of a member class template
  of a standard library class or class template ([namespace.std]/4). -/
  | memberClassTemplateSpecialization
  /-- Declares a deduction guide for a standard library class template
  ([namespace.std]/4). -/
  | deductionGuide
  /-- Explicitly instantiates a class template defined in the standard library,
  which depends on the name of a program-defined type or not, and meets the
  requirements for the original template or not ([namespace.std]/5). -/
  | explicitInstantiation (dependsOnProgramDefined : Bool) (meetsRequirements : Bool)
  /-- Forms a pointer or reference to a standard library function `F`, or a
  pointer-to-member designating a non-static member function or a member
  function template specialization; `F` is designated addressable or not
  ([namespace.std]/6). -/
  | formsPointerTo (addressable : Bool)
  /-- Forms a reflection value designating a standard library function or
  function template, or a reflection of one of its parameters ([namespace.std]/7). -/
  | reflectsFunction
  /-- Forms a reflection value designating a private member of a standard
  library class ([namespace.std]/8). -/
  | reflectsPrivateMember
  /-- Declares namespace `std` to be an inline namespace ([namespace.std]/9). -/
  | declaresStdInline
  deriving Repr, DecidableEq

/-- [namespace.std]/1–9: what the draft says about each action. -/
def stdNamespaceOutcome : StdNamespaceAction → Outcome
  | .addsDeclaration ns => if isStdNamespace ns then .behavior .undefined else .allowed
  | .classTemplateSpecialization d r => if d && r then .allowed else .behavior .undefined
  | .variableTemplateSpecialization p => if p then .allowed else .behavior .undefined
  | .memberFunctionSpecialization => .behavior .undefined
  | .memberFunctionTemplateSpecialization => .behavior .undefined
  | .memberClassTemplateSpecialization => .behavior .undefined
  | .deductionGuide => .behavior .undefined
  | .explicitInstantiation d r => if d && r then .allowed else .behavior .undefined
  | .formsPointerTo a => if a then .allowed else .unspecifiedPossiblyIllFormed
  | .reflectsFunction => .behavior .unspecified
  | .reflectsPrivateMember => .behavior .unspecified
  | .declaresStdInline => .conformance .illFormed

/-- [namespace.std]/1: adding a declaration to `std` or a namespace within it is
undefined behavior, unless otherwise specified. -/
theorem addsDeclaration_to_std_undefined (ns : NamespacePath) (h : isStdNamespace ns = true) :
    stdNamespaceOutcome (.addsDeclaration ns) = .behavior .undefined := by
  simp [stdNamespaceOutcome, h]

/-- [namespace.std]/2 is an "unless otherwise specified" for /1: a template
specialization for a standard library class template that depends on a
program-defined type and meets the requirements is permitted. -/
theorem allowedClassTemplateSpecialization :
    stdNamespaceOutcome (.classTemplateSpecialization true true) = .allowed := by
  simp [stdNamespaceOutcome]

/-- A specialization that does not depend on a program-defined type or does not
meet the requirements is undefined behavior. -/
theorem disallowedClassTemplateSpecialization (d r : Bool) (h : ¬(d = true ∧ r = true)) :
    stdNamespaceOutcome (.classTemplateSpecialization d r) = .behavior .undefined := by
  simp [stdNamespaceOutcome]
  cases d <;> cases r <;> simp_all

/-- [namespace.std]/5: explicit instantiation is permitted only under both conditions. -/
theorem explicitInstantiation_outcome (d r : Bool) :
    stdNamespaceOutcome (.explicitInstantiation d r) = .allowed ↔ d = true ∧ r = true := by
  simp [stdNamespaceOutcome]

/-- [namespace.std]/6: forming a pointer to a non-addressable standard library
function is unspecified (possibly ill-formed); to an addressable one it is
permitted. -/
theorem formsPointerTo_addressable (a : Bool) :
    stdNamespaceOutcome (.formsPointerTo a) =
      if a then .allowed else .unspecifiedPossiblyIllFormed := by
  cases a <;> simp [stdNamespaceOutcome]

/-- [namespace.std]/9: declaring `std` an inline namespace violates a "shall". -/
theorem declaresStdInline_illFormed :
    stdNamespaceOutcome .declaresStdInline = .conformance .illFormed := rfl

/-- [namespace.std]/7 and /8: reflections of library functions and of private
members are unspecified. -/
theorem reflection_unspecified :
    stdNamespaceOutcome .reflectsFunction = .behavior .unspecified ∧
      stdNamespaceOutcome .reflectsPrivateMember = .behavior .unspecified := ⟨rfl, rfl⟩

/-- [namespace.posix]/1: the behavior of a program is undefined if it adds
declarations or definitions to `posix` or a namespace within it, unless
otherwise specified. -/
def posixNamespaceOutcome (ns : NamespacePath) : Outcome :=
  if isPosixNamespace ns then .behavior .undefined else .allowed

/-- [namespace.posix]/1: adding a declaration to a POSIX namespace has undefined behavior. -/
theorem addsDeclaration_to_posix_undefined (ns : NamespacePath) (h : isPosixNamespace ns = true) :
    posixNamespaceOutcome ns = .behavior .undefined := by simp [posixNamespaceOutcome, h]

-- [namespace.future]/1: `std` followed by digits is reserved; `std` itself and
-- nested namespaces are not covered by this rule.
#guard isFutureStdNamespace ["std2"]
#guard isFutureStdNamespace ["std17"]
#guard !isFutureStdNamespace ["std"]
#guard !isFutureStdNamespace ["stdx"]
#guard !isFutureStdNamespace ["a", "std2"]
#guard !isFutureStdNamespace ["std2", "inner"]

/-- [namespace.future]/1: the behavior of a program is undefined if it adds
declarations or definitions to a reserved future namespace. -/
def futureNamespaceOutcome (ns : NamespacePath) : Outcome :=
  if isFutureStdNamespace ns then .behavior .undefined else .allowed

-- The example: the top-level namespace `std2` is reserved for future
-- standardization, so adding declarations to it is undefined.
#guard futureNamespaceOutcome ["std2"] == Outcome.behavior BehaviorClass.undefined

/-- [namespace.future]/1: only top-level names `std` followed by digits are reserved. -/
theorem futureNamespaceOutcome_not_top_level (ns : NamespacePath) (h : ns.length ≠ 1) :
    futureNamespaceOutcome ns = .allowed := by
  simp only [futureNamespaceOutcome, isFutureStdNamespace]
  cases ns with
  | nil => rfl
  | cons a t => cases t with
    | nil => exact absurd rfl h
    | cons _ _ => simp

end CppStd.LibIntro.Part02
