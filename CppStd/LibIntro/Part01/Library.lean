import CppStd.Core
import CppStd.Lex.Charset

/-!
# [library.general], [library.c]: the library introduction

Draft: `source/lib-intro.tex`, subclauses [library.general] and [library.c].
-/

namespace CppStd.LibIntro.Part01

/-! ## [library.general]/1: what this Clause describes -/

/-- The three things [library] describes ([library.general]/1). -/
inductive ClausePurpose where
  /-- The contents of the C++ standard library. -/
  | contents : ClausePurpose
  /-- How a well-formed C++ program makes use of the library. -/
  | programUse : ClausePurpose
  /-- How a conforming implementation may provide the entities in the library. -/
  | implementationProvision : ClausePurpose
  deriving Repr, DecidableEq, Inhabited

/-- [library.general]/1: the three purposes, each of which has a subclause of
this unit treating it. -/
def clausePurposes : List ClausePurpose := [.contents, .programUse, .implementationProvision]

theorem clausePurposes_complete (p : ClausePurpose) : p ∈ clausePurposes := by
  cases p <;> decide

/-! ## External standards referenced -/

/-- A standard that this document defers to ([intro.refs]). -/
structure ExternalStandard where
  /-- Designation of the document, e.g. `ISO/IEC 9899:2024`. -/
  designation : String
  deriving Repr, DecidableEq, Inhabited

/-- The C programming language standard, `\IsoC` ([intro.refs]/1). -/
def isoC : ExternalStandard := { designation := "ISO/IEC 9899:2024" }

/-- The operating system interface of `\IsoPosix` ([intro.refs]/1). -/
def isoPosix : ExternalStandard := { designation := "ISO/IEC/IEEE 9945:2009" }

/-- [library.general]/4: "The operating system interface described in
ISO/IEC/IEEE 9945:2009 is hereinafter called POSIX". -/
abbrev POSIX : ExternalStandard := isoPosix

/-! ## [library.general]/3: Table [library.categories] -/

/-- One clause of the library and its category (Table [library.categories]). -/
structure LibraryCategory where
  /-- Stable label of the clause. -/
  clause : String
  /-- Name of the category. -/
  category : String
  deriving Repr, DecidableEq, Inhabited

/-- Table [library.categories]: the library categories, in draft order. -/
def libraryCategories : List LibraryCategory :=
  [ { clause := "support", category := "Language support library" },
    { clause := "concepts", category := "Concepts library" },
    { clause := "diagnostics", category := "Diagnostics library" },
    { clause := "mem", category := "Memory management library" },
    { clause := "meta", category := "Metaprogramming library" },
    { clause := "utilities", category := "General utilities library" },
    { clause := "containers", category := "Containers library" },
    { clause := "iterators", category := "Iterators library" },
    { clause := "ranges", category := "Ranges library" },
    { clause := "algorithms", category := "Algorithms library" },
    { clause := "strings", category := "Strings library" },
    { clause := "text", category := "Text processing library" },
    { clause := "numerics", category := "Numerics library" },
    { clause := "time", category := "Time library" },
    { clause := "input.output", category := "Input/output library" },
    { clause := "thread", category := "Concurrency support library" },
    { clause := "exec", category := "Execution control library" } ]

/-- Every clause appears at most once in Table [library.categories]. -/
theorem libraryCategories_clause_nodup : (libraryCategories.map (·.clause)).Nodup := by
  decide

/-- The table has seventeen rows. -/
theorem libraryCategories_length : libraryCategories.length = 17 := rfl

/-! ## [library.general]/5–18: what each category provides -/

/-- The kinds of things a library category is said to provide in
[library.general]/5–18. -/
inductive Provision where
  /-- Components required by parts of the C++ language. -/
  | languageRequired : Provision
  /-- Compile-time validation of template arguments and dispatch on type
  properties. -/
  | compileTimeValidation : Provision
  /-- A framework for reporting errors. -/
  | errorReporting : Provision
  /-- Memory management components. -/
  | memoryManagement : Provision
  /-- Facilities for use in templates and constant evaluation. -/
  | templateFacilities : Provision
  /-- Components used by other library elements. -/
  | infrastructure : Provision
  /-- Algorithms and data structures. -/
  | algorithmsAndDataStructures : Provision
  /-- Character sequence manipulation. -/
  | characterSequences : Provision
  /-- Formatting, internationalization, regular expressions. -/
  | textProcessing : Provision
  /-- Numeric algorithms, `valarray`, random numbers. -/
  | numerics : Provision
  /-- Time utilities. -/
  | timeUtilities : Provision
  /-- The `iostream` components. -/
  | ioComponents : Provision
  /-- Threads, atomic operations, mutual exclusion, interthread communication. -/
  | concurrency : Provision
  /-- Execution of function objects. -/
  | functionExecution : Provision
  deriving Repr, DecidableEq, Inhabited

/-- A requirement of the language that the language support library provides
components for, with the subclauses of the draft that impose it
([library.general]/5). -/
inductive LanguageRequirement where
  /-- Memory allocation ([expr.new], [expr.delete]). -/
  | memoryAllocation : LanguageRequirement
  /-- Exception processing ([except]). -/
  | exceptionProcessing : LanguageRequirement
  deriving Repr, DecidableEq, Inhabited

/-- What a category provides, as stated in [library.general]/5–18. Either a
list of provisions or, for the language support library, the language
requirements it serves. -/
inductive CategoryProvides where
  /-- The listed kinds of components. -/
  | components (ps : List Provision) : CategoryProvides
  /-- Components required by the listed language requirements. -/
  | languageSupport (rs : List LanguageRequirement) : CategoryProvides
  deriving Repr, DecidableEq, Inhabited

/-- [library.general]/5–18: the provisions of the row of Table
[library.categories] whose clause has the given label. -/
def providesOfClause : String → CategoryProvides
  | "support" => .languageSupport [.memoryAllocation, .exceptionProcessing]
  | "concepts" => .components [.compileTimeValidation]
  | "diagnostics" => .components [.errorReporting]
  | "mem" => .components [.memoryManagement]
  | "meta" => .components [.templateFacilities]
  | "utilities" => .components [.infrastructure]
  | "containers" => .components [.algorithmsAndDataStructures]
  | "iterators" => .components [.algorithmsAndDataStructures]
  | "ranges" => .components [.algorithmsAndDataStructures]
  | "algorithms" => .components [.algorithmsAndDataStructures]
  | "strings" => .components [.characterSequences]
  | "text" => .components [.textProcessing]
  | "numerics" => .components [.numerics]
  | "time" => .components [.timeUtilities]
  | "input.output" => .components [.ioComponents]
  | "thread" => .components [.concurrency]
  | "exec" => .components [.functionExecution]
  | _ => .components []

/-- [library.general]/5–18: the provisions of each row of Table
[library.categories]. -/
def LibraryCategory.provides (c : LibraryCategory) : CategoryProvides :=
  providesOfClause c.clause

/-- The container-related categories ([library.general]/12) all provide access
to algorithms and data structures. -/
theorem provides_algorithmsAndDataStructures (c : LibraryCategory)
    (h : c.clause ∈ (["containers", "iterators", "ranges", "algorithms"] : List String)) :
    c.provides = .components [.algorithmsAndDataStructures] := by
  simp only [LibraryCategory.provides]
  simp only [List.mem_cons] at h
  cases h with
  | inl h => simp only [h]; rfl
  | inr h => cases h with
    | inl h => simp only [h]; rfl
    | inr h => cases h with
      | inl h => simp only [h]; rfl
      | inr h => cases h with
        | inl h => simp only [h]; rfl
        | inr h => cases h

/-- [library.general]/5: the language support library provides components for
memory allocation and exception processing. -/
theorem support_provides : (⟨"support", "Language support library"⟩ : LibraryCategory).provides =
    .languageSupport [.memoryAllocation, .exceptionProcessing] := rfl

/-- A category's provision list is non-empty. -/
def CategoryProvides.nonempty : CategoryProvides → Prop
  | .components ps => 0 < ps.length
  | .languageSupport rs => 0 < rs.length

instance : DecidablePred CategoryProvides.nonempty := by
  intro p; cases p <;> simp only [CategoryProvides.nonempty] <;> infer_instance

/-- Every row of the table provides at least one kind of component. -/
theorem provides_nonempty (c : LibraryCategory) (h : c ∈ libraryCategories) :
    c.provides.nonempty := by
  have all : libraryCategories.all (fun c => decide c.provides.nonempty) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all c h)

/-! ### Named components of [library.general]/5–18 -/

/-- Infrastructure components named in [library.general]/8: a predefined
storage allocator for dynamic storage management ([basic.stc.dynamic]) and
components such as tuples and function wrappers. -/
inductive InfrastructureComponent where
  /-- The predefined storage allocator ([basic.stc.dynamic]). -/
  | storageAllocator : InfrastructureComponent
  /-- Tuples. -/
  | tuple : InfrastructureComponent
  /-- Function wrappers. -/
  | functionWrapper : InfrastructureComponent
  deriving Repr, DecidableEq, Inhabited

/-- The character-like types whose sequences the strings library supports
([library.general]/11). -/
def characterLikeTypes : List String :=
  ["char", "char8_t", "char16_t", "char32_t", "wchar_t"]

/-- The strings library supports exactly the five named character types, and
sequences of any other character-like type. -/
theorem characterLikeTypes_length : characterLikeTypes.length = 5 := rfl
theorem characterLikeTypes_nodup : characterLikeTypes.Nodup := by decide

/-- Components of the numerics library ([library.general]/14). -/
inductive NumericComponent where
  /-- Numeric algorithms and complex number components. -/
  | numericAlgorithms : NumericComponent
  /-- `valarray`: n-at-a-time processing, potentially parallel. -/
  | valarray : NumericComponent
  /-- Pseudo-random number generation. -/
  | randomNumbers : NumericComponent
  deriving Repr, DecidableEq, Inhabited

/-- `valarray` provides n-at-a-time processing, potentially implemented as
parallel operations on platforms that support such processing. -/
inductive ValarrayProperty where
  /-- Processing n values at a time. -/
  | nAtATime : ValarrayProperty
  /-- Potentially parallel, on platforms supporting it. -/
  | potentiallyParallel : ValarrayProperty
  deriving Repr, DecidableEq, Inhabited

/-- Library elements the `iostream` components are used with
([library.general]/16). -/
inductive IoUsedWith where
  /-- Strings. -/
  | strings : IoUsedWith
  /-- Locales. -/
  | locales : IoUsedWith
  /-- Iterators. -/
  | iterators : IoUsedWith
  deriving Repr, DecidableEq, Inhabited

/-- Components of the concurrency support library ([library.general]/17). -/
inductive ConcurrencyComponent where
  /-- Atomic operations. -/
  | atomicOperations : ConcurrencyComponent
  /-- Mutual exclusion. -/
  | mutualExclusion : ConcurrencyComponent
  /-- Interthread communication. -/
  | interthreadCommunication : ConcurrencyComponent
  deriving Repr, DecidableEq, Inhabited

/-- Components of the text processing library ([library.general]/13):
formatting, internationalization support, and regular expression matching and
searching. -/
inductive TextComponent where
  /-- Formatting. -/
  | formatting : TextComponent
  /-- Internationalization support. -/
  | internationalization : TextComponent
  /-- Regular expression matching and searching. -/
  | regexMatching : TextComponent
  deriving Repr, DecidableEq, Inhabited

/-- Facilities of the metaprogramming library ([library.general]/9): type
traits, integer sequences, and rational arithmetic, for use in templates and
during constant evaluation. -/
inductive MetaFacility where
  /-- Type traits. -/
  | typeTraits : MetaFacility
  /-- Integer sequences. -/
  | integerSequences : MetaFacility
  /-- Rational arithmetic. -/
  | rationalArithmetic : MetaFacility
  /-- Usable in templates and during constant evaluation. -/
  | constantEvaluationUse : MetaFacility
  deriving Repr, DecidableEq, Inhabited

/-- The infrastructure of the general utilities library named in
[library.general]/8 is exactly the storage allocator, tuples and function
wrappers. -/
def infrastructureComponents : List InfrastructureComponent :=
  [.storageAllocator, .tuple, .functionWrapper]

theorem infrastructureComponents_complete (c : InfrastructureComponent) :
    c ∈ infrastructureComponents := by cases c <;> decide

/-- The facilities of the metaprogramming library named in
[library.general]/9. -/
def metaFacilities : List MetaFacility :=
  [.typeTraits, .integerSequences, .rationalArithmetic, .constantEvaluationUse]

theorem metaFacilities_complete (f : MetaFacility) : f ∈ metaFacilities := by
  cases f <;> decide

/-- The components of the text processing library named in
[library.general]/13. -/
def textComponents : List TextComponent :=
  [.formatting, .internationalization, .regexMatching]

theorem textComponents_complete (c : TextComponent) : c ∈ textComponents := by
  cases c <;> decide

/-- The components of the numerics library named in [library.general]/14. -/
def numericComponents : List NumericComponent :=
  [.numericAlgorithms, .valarray, .randomNumbers]

theorem numericComponents_complete (c : NumericComponent) : c ∈ numericComponents := by
  cases c <;> decide

/-- The properties of `valarray` stated in [library.general]/14. -/
def valarrayProperties : List ValarrayProperty := [.nAtATime, .potentiallyParallel]

theorem valarrayProperties_complete (p : ValarrayProperty) : p ∈ valarrayProperties := by
  cases p <;> decide

/-- The library elements named in [library.general]/16 with which the
`iostream` components can be used. -/
def ioUsableWith : List IoUsedWith := [.strings, .locales, .iterators]

theorem ioUsableWith_complete (c : IoUsedWith) : c ∈ ioUsableWith := by cases c <;> decide

/-- The components of the concurrency support library named in
[library.general]/17. -/
def concurrencyComponents : List ConcurrencyComponent :=
  [.atomicOperations, .mutualExclusion, .interthreadCommunication]

theorem concurrencyComponents_complete (c : ConcurrencyComponent) :
    c ∈ concurrencyComponents := by cases c <;> decide

/-- The language support library serves exactly the language requirements
whose components are listed in [library.general]/5. -/
theorem support_details_match_requirements :
    providesOfClause "support" = .languageSupport [.memoryAllocation, .exceptionProcessing] := rfl

/-- [library.general]/5: each language requirement corresponds to a component
named in the paragraph. -/
theorem languageRequirements_named : ∀ r : LanguageRequirement,
    r = .memoryAllocation ∨ r = .exceptionProcessing := by
  intro r; cases r <;> decide

/-! ### Labels of this unit -/

/-- The subclause labels of the library introduction covered by this unit,
in draft order. -/
def libIntroLabels : List String :=
  ["library", "library.general", "library.c", "description", "description.general",
   "structure", "structure.elements", "structure.summary", "structure.requirements",
   "structure.specifications", "structure.see.also", "conventions", "conventions.general",
   "expos.only.entity", "type.descriptions", "type.descriptions.general", "enumerated.types",
   "bitmask.types", "character.seq", "character.seq.general", "byte.strings",
   "multibyte.strings", "customization.point.object", "alg.func.obj",
   "functions.within.classes", "objects.within.classes", "freestanding.item", "requirements",
   "requirements.general", "organization", "organization.general", "contents", "headers",
   "std.modules", "compliance", "using", "using.overview", "using.headers", "using.linkage"]

/-- The unit covers 39 subclause labels. -/
theorem libIntroLabels_length : libIntroLabels.length = 39 := rfl

/-- No label is listed twice. -/
theorem libIntroLabels_nodup : libIntroLabels.Nodup := by decide

/-- The subclauses of [description] in this unit. -/
theorem description_subclauses :
    ["structure", "conventions"].all (· ∈ libIntroLabels) = true ∧
      libIntroLabels.filter ("description".toList.isPrefixOf ·.toList) =
        ["description", "description.general"] := by
  decide

/-! ## [library.c]: the C standard library -/

/-- A function signature: return type and parameter types. -/
structure Signature where
  /-- Return type. -/
  ret : QualType
  /-- Parameter types, in order. -/
  params : List QualType
  /-- Whether the C signature uses a `restrict` qualifier on some parameter,
  which implies a precondition ([library.c]/2). -/
  usesRestrict : Bool := false
  deriving Inhabited

/-- A function of the C standard library as made available by the C++ standard
library ([library.c]/1–3). -/
structure CStandardFunction where
  /-- Name of the function. -/
  name : String
  /-- Signature in the C standard library. -/
  cSignature : Signature
  /-- Signature(s) declared in this document; may differ from the C one. -/
  cppSignatures : List Signature
  /-- Additional overloads declared in this document. -/
  additionalOverloads : List Signature
  /-- Whether the behavior or preconditions are otherwise stated. -/
  otherwiseStated : Bool
  /-- Floating-point exceptions raised by a call (other than `FE_INEXACT`
  these make the call a non-constant library call). -/
  raises : List FPException
  /-- Whether `errno` is set by the call. -/
  setsErrno : Bool

/-- The floating-point exception flags of the C standard library `<fenv>`,
named `FE_*`. -/
inductive FPException where
  | inexact | divByZero | invalid | overflow | underflow
  deriving Repr, DecidableEq, Inhabited

/-- [library.c]/2: unless otherwise stated, the behavior and the preconditions
(including those implied by `restrict`) are those of the C standard library. -/
def CStandardFunction.sameAsC (f : CStandardFunction) : Prop :=
  ¬ f.otherwiseStated →
    (f.cppSignatures.any (·.usesRestrict = f.cSignature.usesRestrict))

/-- [library.c]/3: a call is a non-constant library call if it raises a
floating-point exception other than `FE_INEXACT`. -/
def CStandardFunction.isNonConstantCall (f : CStandardFunction) : Bool :=
  f.raises.any (· ≠ FPException.inexact)

/-- The note to [library.c]/3: equivalently, a call is a non-constant library
call if `errno` is set when `math_errhandling & MATH_ERRNO`. -/
def CStandardFunction.isNonConstantCall' (f : CStandardFunction)
    (mathErrno : Bool) : Bool :=
  mathErrno && f.setsErrno

/-- A call that raises only `FE_INEXACT` is a constant library call. -/
theorem isNonConstantCall_of_only_inexact {f : CStandardFunction}
    (h : ∀ e ∈ f.raises, e = FPException.inexact) : f.isNonConstantCall = false := by
  simp only [CStandardFunction.isNonConstantCall]
  rw [← Bool.not_eq_true, List.any_eq_true]
  intro hx
  match hx with
  | ⟨x, xm, xe⟩ =>
    have hx' := h x xm
    simp only [hx', ne_eq] at xe
    exact Bool.noConfusion xe

/-- A call that raises `FE_DIVBYZERO` is a non-constant library call. -/
theorem isNonConstantCall_divByZero {f : CStandardFunction}
    (h : FPException.divByZero ∈ f.raises) : f.isNonConstantCall = true := by
  simp [CStandardFunction.isNonConstantCall]; exact ⟨_, h, by decide⟩

/-- The semantics of a call evaluated as a core constant expression
([library.c]/3): those of ISO C Annex F, to the extent applicable to the
floating-point types that are parameter types of the called function. -/
def CStandardFunction.constantExpressionSemantics (f : CStandardFunction) :
    ExternalStandard × List Fundamental :=
  (isoC, f.cppSignatures.flatMap (·.params) |>.filterMap
    (fun q => match q.ty with
      | .fundamental t => if t.isFloatingPoint then some t else none
      | _ => none))

/-- Annex F specifies when floating-point exceptions are raised and the
behavior for NaNs and infinities passed as arguments (note to
[library.c]/3). -/
inductive AnnexFSubject where
  | exceptionsRaised : AnnexFSubject
  | nanArguments : AnnexFSubject
  | infinityArguments : AnnexFSubject
  deriving Repr, DecidableEq, Inhabited

end CppStd.LibIntro.Part01
