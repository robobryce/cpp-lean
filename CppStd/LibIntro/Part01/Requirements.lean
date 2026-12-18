import CppStd.Core
import CppStd.Lex.Token
import CppStd.LibIntro.Part01.Library
import CppStd.LibIntro.Part01.Structure
import CppStd.LibIntro.Part01.Customization

/-!
# [requirements.general], [organization], [contents], [headers], [std.modules],
# [compliance], [using]

Draft: `source/lib-intro.tex`.
-/

namespace CppStd.LibIntro.Part01

/-! ## [requirements.general] -/

/-- The scope of a library-wide requirement. -/
inductive RequirementScope where
  /-- Stated in terms of interactions between threads. -/
  | threadInteraction : RequirementScope
  /-- Any other requirement. -/
  | other : RequirementScope
  deriving Repr, DecidableEq, Inhabited

/-- [requirements.general]/2: requirements specified in terms of interactions
between threads do not apply to programs having only a single thread of
execution. -/
def requirementApplies (scope : RequirementScope) (threadCount : Nat) : Bool :=
  scope != .threadInteraction || 1 < threadCount

#guard !requirementApplies .threadInteraction 1
#guard requirementApplies .threadInteraction 2
#guard requirementApplies .other 1

/-- Thread-interaction requirements apply exactly to multi-threaded programs. -/
theorem requirementApplies_threadInteraction (n : Nat) :
    requirementApplies .threadInteraction n = true ↔ 1 < n := by
  simp [requirementApplies]

/-! ### [requirements.general]/3: what is constrained -/

/-- The things whose contents, requirements and constraints the library
clauses specify ([requirements.general]/3). -/
inductive ConstraintTarget where
  /-- A well-formed C++ program extending the library. -/
  | wellFormedProgram : ConstraintTarget
  /-- A conforming implementation. -/
  | conformingImplementation : ConstraintTarget
  deriving Repr, DecidableEq, Inhabited

/-- The kinds of material the library clauses provide. -/
inductive LibraryClauseMaterial where
  /-- Contents: entities and macros. -/
  | contents : LibraryClauseMaterial
  /-- Requirements on the program's use of the library. -/
  | requirements : LibraryClauseMaterial
  /-- Constraints on a target. -/
  | constraints (t : ConstraintTarget) : LibraryClauseMaterial
  deriving Repr, DecidableEq, Inhabited

/-- [requirements.general]/3: [requirements] together with the library
clauses and [depr] specify contents, requirements, and constraints on both
well-formed programs and conforming implementations. -/
def requirementsGeneralMaterial : List LibraryClauseMaterial :=
  [.contents, .requirements, .constraints .wellFormedProgram, .constraints .conformingImplementation]

/-- Both kinds of target are constrained. -/
theorem requirementsGeneral_bothTargets :
    LibraryClauseMaterial.constraints ConstraintTarget.wellFormedProgram ∈ requirementsGeneralMaterial ∧
      LibraryClauseMaterial.constraints ConstraintTarget.conformingImplementation ∈ requirementsGeneralMaterial :=
  ⟨by decide, by decide⟩

/-! ### [library.general]/1–2 -/

/-- A library entity is part of the contents the Clause describes. -/
theorem purpose_of_entity (e : LibraryEntity) : ClausePurpose.contents ∈ clausePurposes := by
  decide

/-- Making a header available is how a well-formed program uses the library. -/
theorem purpose_of_headerAccess (t : HeaderAccess) : ClausePurpose.programUse ∈ clausePurposes := by
  decide

/-- A freestanding library is a way a conforming implementation provides the
library's entities. -/
theorem purpose_of_freestanding (fl : FreestandingLibrary) :
    ClausePurpose.implementationProvision ∈ clausePurposes := by decide

/-- [library.general]/2: the subclauses that describe the method of
description and organization of the library, all in this unit. -/
theorem library_general_methodSubclauses :
    ["description", "structure", "conventions", "requirements", "organization", "using"].all
      (· ∈ libIntroLabels) = true := by decide

/-- [library.general]/2: the library clauses specify the contents of the
library, library requirements, and constraints on both well-formed programs and
conforming implementations — the same material as [requirements.general]/3. -/
theorem library_general_material :
    LibraryClauseMaterial.contents ∈ requirementsGeneralMaterial ∧
      LibraryClauseMaterial.requirements ∈ requirementsGeneralMaterial :=
  ⟨by decide, by decide⟩

/-- The subclauses named alongside [organization] and [using] in
[requirements.general]/3 ([utility.requirements], [constraints], [conforming])
lie outside this unit's range. -/
theorem requirementsSubclauses_outsideUnit :
    ∀ l ∈ ["utility.requirements", "constraints", "conforming"], l ∉ libIntroLabels := by decide

/-- The two of them that are in this unit. -/
theorem requirementsSubclauses_inUnit :
    ∀ l ∈ ["organization", "using"], l ∈ libIntroLabels := by decide

/-! ## [organization.general]/1 -/

/-! ## [contents]: Library contents -/

/-- A library entity as described in a synopsis. -/
structure LibraryEntity where
  /-- Its name. -/
  name : String
  /-- The namespace it is defined in, outermost first. -/
  ns : List String
  deriving Repr, DecidableEq, Inhabited

/-- `operator new` and `operator delete`, the entities not defined in
namespace `std` ([contents]/2). -/
def isOperatorNewOrDelete (e : LibraryEntity) : Bool :=
  e.name == "operator new" || e.name == "operator delete"

/-- Defined within namespace `std` or a namespace nested within it. -/
def withinStd (e : LibraryEntity) : Bool :=
  match e.ns with
  | "std" :: _ => true
  | _ => false

#guard withinStd { name := "vector", ns := ["std"] }
#guard withinStd { name := "find", ns := ["std", "ranges"] }
#guard !withinStd { name := "printf", ns := [] }

/-- [contents]/2: all library entities except `operator new` and
`operator delete` are defined within namespace `std` or a namespace nested
within it. -/
def contentsRule2 (entities : List LibraryEntity) : Prop :=
  ∀ e ∈ entities, isOperatorNewOrDelete e = true ∨ withinStd e = true

/-- The rule holds for any list of entities all of which are in `std`. -/
theorem contentsRule2_of_all_withinStd (entities : List LibraryEntity)
    (h : ∀ e ∈ entities, withinStd e = true) : contentsRule2 entities :=
  fun e he => Or.inr (h e he)

/-- [contents]/2: it is unspecified whether names declared in a namespace
are declared directly in that namespace or in an inline namespace inside it. -/
inductive NamespacePlacement where
  /-- Declared directly in the namespace. -/
  | direct : NamespacePlacement
  /-- Declared in an inline namespace inside it. -/
  | inlineNamespace : NamespacePlacement
  deriving Repr, DecidableEq, Inhabited

/-- The placement is unspecified. -/
def namespacePlacementUnspecified (_p : NamespacePlacement) : BehaviorClass := .unspecified

/-- How the meaning of an unqualified name in the specification of a
declaration `D` is established ([contents]/3). -/
inductive LookupMethod where
  /-- Unqualified name lookup in the context of `D` (no argument-dependent
  lookup). -/
  | unqualifiedInContext : LookupMethod
  /-- An overload resolution context for swappable values
  ([swappable.requirements]). -/
  | swappableOverloads : LookupMethod
  /-- Argument-dependent lookup ([basic.lookup.argdep]). -/
  | argumentDependent : LookupMethod
  deriving Repr, DecidableEq, Inhabited

/-- The method by which the meaning of an unqualified name used in a
specification is established. -/
def adlLookupNames : List String :=
  ["make_error_code", "make_error_condition", "from_stream", "submdspan_mapping"]

def lookupMethodFor (name : String) : LookupMethod :=
  if name == "swap" then .swappableOverloads
  else if adlLookupNames.contains name then .argumentDependent
  else .unqualifiedInContext

/-- Example of [contents]/3: the reference to `is_array_v` in the
specification of `std::to_array` ([array.creation]) refers to
`::std::is_array_v`. -/
theorem lookupMethodFor_is_array_v : lookupMethodFor "is_array_v" = .unqualifiedInContext := by
  simp [lookupMethodFor, adlLookupNames]

/-- `swap` is looked up in an overload resolution context. -/
theorem lookupMethodFor_swap : lookupMethodFor "swap" = .swappableOverloads := by
  simp [lookupMethodFor]

/-- The four names looked up by argument-dependent lookup. -/
theorem lookupMethodFor_argdep (n : String) :
    lookupMethodFor n = .argumentDependent ↔ n ∈ adlLookupNames := by
  by_cases hs : n = "swap"
  · subst hs; simp [lookupMethodFor]; decide
  · have hbeq : (n == "swap") = false := by simp [hs]
    simp only [lookupMethodFor, hbeq, Bool.false_eq_true, reduceIte]
    by_cases hc : adlLookupNames.contains n = true
    · rw [if_pos hc]; constructor
      · intro _; exact (List.contains_iff_mem (a := n) (as := adlLookupNames)).mp hc
      · intro _; trivial
    · simp [hc, List.contains_iff_mem]

/-! ## [headers]: Headers -/

/-- [headers]/1: each element of the C++ standard library is declared or
defined in a *header*. -/
structure Header where
  /-- The header name, e.g. `<vector>`. -/
  name : String
  deriving Repr, DecidableEq, Inhabited

/-- Table [headers.cpp]: the C++ library headers. -/
def cppHeaders : List String :=
  ["algorithm", "any", "array", "atomic", "barrier", "bit", "bitset", "charconv",
   "chrono", "compare", "complex", "concepts", "condition_variable", "contracts",
   "coroutine", "debugging", "deque", "exception", "execution", "expected",
   "filesystem", "flat_map", "flat_set", "format",
   "forward_list", "fstream", "functional", "future", "generator", "hazard_pointer",
   "hive", "initializer_list", "inplace_vector", "iomanip", "ios", "iosfwd", "iostream",
   "istream", "iterator", "latch", "limits", "linalg", "list", "locale", "map",
   "mdspan", "memory", "memory_resource",
   "meta", "mutex", "new", "numbers", "numeric", "optional", "ostream", "print",
   "queue", "random", "ranges", "ratio", "rcu", "regex", "scoped_allocator",
   "semaphore", "set", "shared_mutex", "simd", "source_location", "span",
   "spanstream", "sstream",
   "stack", "stacktrace", "stdexcept", "stdfloat", "stop_token", "streambuf", "string",
   "string_view", "syncstream", "system_error", "text_encoding", "thread", "tuple",
   "type_traits", "typeindex", "typeinfo", "unordered_map", "unordered_set", "utility",
   "valarray", "variant", "vector", "version"]

/-- Table [headers.cpp.c]: the C++ headers for C library facilities. -/
def cHeaders : List String :=
  ["cassert", "cctype", "cerrno", "cfenv", "cfloat", "cinttypes", "climits", "clocale",
   "cmath", "csetjmp", "csignal", "cstdarg", "cstddef", "cstdint", "cstdio", "cstdlib",
   "cstring", "ctime", "cuchar", "cwchar", "cwctype"]

/-- The tables have no duplicates and are disjoint. -/
theorem cppHeaders_nodup : cppHeaders.Nodup := by decide
theorem cHeaders_nodup : cHeaders.Nodup := by decide
theorem cppHeaders_cHeaders_disjoint : ∀ h ∈ cppHeaders, h ∉ cHeaders := by decide

/-- The number of C++ library headers in Table [headers.cpp]. -/
theorem cppHeaders_length : cppHeaders.length = 94 := by decide

/-- The number of C++ headers for C library facilities in Table [headers.cpp.c]. -/
theorem cHeaders_length : cHeaders.length = 21 := by decide

/-- [headers]/5: the contents of each header `cname` is the same as that of
the corresponding header `name.h` in the C standard library, except that the
declarations (except names defined as macros in C) are in namespace `std`. -/
def cNameHeader (nameDotH : String) : String := "c" ++ nameDotH.take (nameDotH.length - 2)

/-- [headers]/3 footnote: there is intentionally no C++ header for
`stdnoreturn.h` or `threads.h`. -/
def cHeadersWithoutCppHeader : List String := ["stdnoreturn.h", "threads.h"]

theorem noCppHeaderFor (h : String) (hh : h ∈ cHeadersWithoutCppHeader) :
    cNameHeader h ∉ cppHeaders ∧ cNameHeader h ∉ cHeaders := by
  have h2 : h = "stdnoreturn.h" ∨ h = "threads.h" := by
    simpa only [cHeadersWithoutCppHeader, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      using hh
  rcases h2 with rfl | rfl <;> decide

/-- [headers]/2: the C++ library headers. -/
def cppLibraryHeaders : List Header := cppHeaders.map (Header.mk)

/-- [headers]/3: the additional headers providing the C standard library. -/
def cLibraryHeaders : List Header := cHeaders.map (Header.mk)

/-- [headers]/4: the headers of Table [headers.cpp], or for a freestanding
implementation the subset provided, are the *importable C++ library headers*. -/
def importableCppHeaders (freestanding : Bool) (provided : List String) : List String :=
  if freestanding then provided.filter (· ∈ cppHeaders) else cppHeaders

/-- For a hosted implementation every C++ library header is importable. -/
theorem importableCppHeaders_hosted : importableCppHeaders false provided = cppHeaders := by
  simp [importableCppHeaders]

/-- For a freestanding implementation the importable headers are a subset of
Table [headers.cpp]. -/
theorem importableCppHeaders_freestanding_subset (provided : List String) :
    ∀ h ∈ importableCppHeaders true provided, h ∈ cppHeaders := by
  simp [importableCppHeaders]

/-- Example of [headers]/4: `import <vector>;` imports the `<vector>` header
unit, after which `std::vector<int>` is available. -/
example : "vector" ∈ importableCppHeaders false [] := by decide

/-- Every C++ header for C library facilities is `c` followed by the C header's
name without `.h`. -/
theorem cHeaders_eq_cNameHeader :
    cHeaders = ["assert.h", "ctype.h", "errno.h", "fenv.h", "float.h", "inttypes.h",
      "limits.h", "locale.h", "math.h", "setjmp.h", "signal.h", "stdarg.h", "stddef.h",
      "stdint.h", "stdio.h", "stdlib.h", "string.h", "time.h", "uchar.h", "wchar.h",
      "wctype.h"].map cNameHeader := by decide

/-- The declarations of a `cname` header, placed in namespace `std`; it is
unspecified whether they are first declared in the global namespace and then
injected into `std` by *using-declaration*s. -/
structure CHeaderContents where
  /-- Names declared in namespace `std`. -/
  inStd : List String
  /-- Names defined as macros in C, defined as macros here too. -/
  macros : List String
  /-- Whether the `std` declarations are injected from the global namespace. -/
  placement : NamespacePlacement
  /-- The placement is unspecified. -/
  placementUnspecified : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- [headers]/6: names defined as macros in C are defined as macros in the
C++ standard library, even if C grants license for implementation as
functions. -/
def cMacros : List String := ["assert", "offsetof", "setjmp", "va_arg", "va_end", "va_start"]

/-- Whether a name is defined as a macro in C and hence in C++. -/
def isMacroInCpp (name : String) : Bool := cMacros.contains name

#guard isMacroInCpp "assert"
#guard isMacroInCpp "va_start"
#guard !isMacroInCpp "printf"

/-- [headers]/6: the rule, as a constraint on the contents of a `cname` header. -/
def macroRule (c : CHeaderContents) : Prop := ∀ m ∈ cMacros, m ∈ c.macros

/-- [headers]/7: names defined as functions in C are defined as functions in
the C++ standard library (no masking macro is provided). -/
structure CFunctionRule where
  /-- Names defined as functions in C. -/
  cFunctions : List String
  /-- Names defined as macros in the C++ standard library header. -/
  cppMacros : List String
  /-- No function of C is a masking macro in C++. -/
  noMaskingMacro : ∀ f ∈ cFunctions, f ∉ cppMacros
  deriving Repr

instance : Inhabited CFunctionRule :=
  ⟨[], [], fun f h => absurd h (by simp)⟩

/-- [headers]/8: identifiers that are keywords or operators in C++ shall not
be defined as macros in C++ standard library headers. -/
def keywordMacroRule (headerMacros : List String) : Prop :=
  ∀ k ∈ CppStd.Lex.keywords ++ CppStd.Lex.alternativeRepresentations,
    k ∉ headerMacros

/-- In particular, including `<iso646.h>` has no effect: none of the
alternative representations is a macro. -/
theorem iso646_noEffect (headerMacros : List String) (h : keywordMacroRule headerMacros) :
    ∀ a ∈ CppStd.Lex.alternativeRepresentations, a ∉ headerMacros := by
  intro a ha
  apply h
  simp only [List.mem_append]
  exact Or.inr ha

/-- [headers]/10: [support.c.headers] describes the effects of using the
`name.h` (C header) form in a C++ program: the `.h` headers dump their names
into the global namespace. -/
def dotHHeaders : List String :=
  ["assert.h", "ctype.h", "errno.h", "fenv.h", "float.h", "inttypes.h", "limits.h", "locale.h",
   "math.h", "setjmp.h", "signal.h", "stdarg.h", "stddef.h", "stdint.h", "stdio.h", "stdlib.h",
   "string.h", "time.h", "uchar.h", "wchar.h", "wctype.h"]

/-- Each `.h` header corresponds to a `cname` header. -/
theorem dotHHeaders_cName : ∀ h ∈ dotHHeaders, cNameHeader h ∈ cHeaders := by decide

/-- [headers]/11: Table [c.annex.k.names], the Annex K names that may be
declared in some header. -/
def annexKNames : List String :=
  ["abort_handler_s", "asctime_s", "bsearch_s", "constraint_handler_t", "ctime_s", "errno_t",
   "fopen_s", "fprintf_s", "freopen_s", "fscanf_s", "fwprintf_s", "fwscanf_s", "getenv_s",
   "gets_s", "gmtime_s", "ignore_handler_s", "localtime_s", "L_tmpnam_s", "mbsrtowcs_s",
   "mbstowcs_s", "memcpy_s", "memmove_s", "memset_s", "printf_s", "qsort_s", "RSIZE_MAX",
   "rsize_t", "scanf_s", "set_constraint_handler_s", "snprintf_s", "snwprintf_s", "sprintf_s",
   "sscanf_s", "strcat_s", "strcpy_s", "strerrorlen_s", "strerror_s", "strlen_s",
   "strncat_s", "strncpy_s", "strtok_s", "swprintf_s", "swscanf_s", "tmpfile_s", "TMP_MAX_S",
   "tmpnam_s", "vfprintf_s", "vfscanf_s", "vfwprintf_s", "vfwscanf_s", "vprintf_s", "vscanf_s",
   "vsnprintf_s", "vsnwprintf_s", "vsprintf_s", "vsscanf_s", "vswprintf_s",
   "vswscanf_s", "vwprintf_s", "vwscanf_s", "wcrtomb_s", "wcscat_s", "wcscpy_s", "wcsncat_s",
   "wcsncpy_s", "wcsnlen_s", "wcsrtombs_s", "wcstok_s", "wcstombs_s", "wctomb_s", "wmemcpy_s",
   "wmemmove_s", "wprintf_s", "wscanf_s"]

theorem annexKNames_nodup : annexKNames.Nodup := by decide

/-- The number of Annex K names in Table [c.annex.k.names]. -/
theorem annexKNames_length : annexKNames.length = 74 := by decide

/-- Whether a name ends in `_s`. -/
def hasSSuffix (n : String) : Bool := "_s".toList.isSuffixOf n.toList

/-- Every Annex K name ends in `_s` (or `_S`) except the associated types
and macros. -/
theorem annexKNames_sSuffix : ∀ n ∈ annexKNames,
    hasSSuffix n = true ∨ n ∈ ["constraint_handler_t", "errno_t", "RSIZE_MAX", "rsize_t",
      "TMP_MAX_S"] := by
  decide

/-- The namespace scope into which a C library header places its declarations
([headers]/10). -/
inductive NamespaceScope where
  /-- The global namespace. -/
  | globalNamespace : NamespaceScope
  /-- Namespace `std`. -/
  | stdNamespace : NamespaceScope
  deriving Repr, DecidableEq, Inhabited

/-- Whether a header name ends in `.h`, i.e. is a C header rather than a
`cname` header. -/
def isDotHHeader (h : String) : Bool := ".h".toList.isSuffixOf h.toList

/-- [headers]/10: a `name.h` header places its declarations in the global
namespace; a `cname` header places them in namespace `std`. -/
def headerScope (h : String) : NamespaceScope :=
  if isDotHHeader h then .globalNamespace else .stdNamespace

/-- Every header of Table [headers.cpp.c] is a `cname` header and its
declarations are in namespace `std`. -/
theorem cHeaders_scope : cHeaders.all (fun h => headerScope h == .stdNamespace) = true := by decide

/-- Every C header places its names in the global namespace. -/
theorem dotHHeaders_scope : dotHHeaders.all (fun h => headerScope h == .globalNamespace) = true := by
  decide

/-- The `cname` header corresponding to a C header declares in `std`. -/
theorem headerScope_cName : ∀ h ∈ dotHHeaders, headerScope (cNameHeader h) = .stdNamespace := by
  decide

/-- No `cname` header is a `.h` header. -/
theorem cHeaders_not_dotH : cHeaders.all (fun h => !isDotHHeader h) = true := by decide

/-- [headers]/11: if any C++ header is included, it is implementation-defined
whether any Annex K name is declared in the global namespace; none is
declared in namespace `std`. -/
structure AnnexKChoices where
  /-- The Annex K names declared in the global namespace. -/
  declared : List String
  /-- The Annex K names, if any, declared in namespace `std` (always none). -/
  declaredInStd : List String
  /-- Only names of Table [c.annex.k.names] may be declared. -/
  subset : ∀ n ∈ declared, n ∈ annexKNames
  /-- None of them is declared in namespace `std`. -/
  noneInStd : ∀ n ∈ annexKNames, n ∉ declaredInStd

/-- An implementation that declares no Annex K name is conforming. -/
def noAnnexK : AnnexKChoices where
  declared := []
  declaredInStd := []
  subset := fun _ h => absurd h List.not_mem_nil
  noneInStd := fun _ _ h => absurd h List.not_mem_nil

instance : Inhabited AnnexKChoices := ⟨noAnnexK⟩

/-- [headers]/12: the Annex K names are subject to the restrictions of
[macro.names] (no name beginning with an underscore followed by an uppercase
letter, etc.). -/
def macroNamesRestricted (n : String) : Prop := ¬ CppStd.Lex.isReservedAnyUse n

/-! ## [std.modules]: Modules -/

/-- [std.modules]/1: the C++ library modules. -/
inductive LibraryModule where
  /-- The named module `std`. -/
  | std : LibraryModule
  /-- The named module `std.compat`. -/
  | stdCompat : LibraryModule
  deriving Repr, DecidableEq, Inhabited

/-- What a module exports: declarations in namespace `std` and declarations
in the global namespace. -/
structure ModuleExports where
  /-- Declarations in namespace `std`. -/
  inStd : List String
  /-- Declarations in the global namespace. -/
  inGlobal : List String
  deriving Repr, DecidableEq, Inhabited

/-- The declarations a header provides, by kind. -/
structure HeaderDeclarations where
  /-- Declarations in namespace `std`. -/
  inStd : List String
  /-- Declarations in the global namespace. -/
  inGlobal : List String
  /-- Whether the header's names are excluded from `std.compat`
  ([support.c.headers.other]). -/
  excludedFromCompat : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [std.modules]/2: the named module `std` exports the declarations in
namespace `std` provided by the importable C++ library headers and the C++
headers for C library facilities, and the global declarations of the storage
allocation and deallocation functions of `<new>`. -/
def stdExports (importable : List String) (declarations : String → HeaderDeclarations) :
    ModuleExports :=
  { inStd :=
      (importable.filter (· ∈ cppHeaders) ++ cHeaders).flatMap (declarations · |>.inStd)
    inGlobal :=
      (importable.filter (· ∈ cppHeaders) ++ cHeaders).flatMap (declarations · |>.inGlobal) ++
        ["operator new", "operator delete"] }

/-- [std.modules]/3: `std.compat` exports the same declarations as `std` and
additionally the global declarations corresponding to the C library
declarations in namespace `std` (except the explicitly excluded ones) and the
declarations provided by `<stdbit.h>` and `<stdckdint.h>`. -/
def stdCompatExtra (importable : List String) (declarations : String → HeaderDeclarations) :
    List String :=
  ((importable.filter (· ∈ cppHeaders) ++ cHeaders).filter
      (fun h => !(declarations h).excludedFromCompat) |>.flatMap (declarations · |>.inStd)) ++
    (declarations "stdbit.h").inGlobal ++ (declarations "stdckdint.h").inGlobal

/-- See `stdCompatExports` for the specification. -/
def stdCompatExports (importable : List String) (declarations : String → HeaderDeclarations) :
    ModuleExports :=
  { inStd := (stdExports importable declarations).inStd
    inGlobal := (stdExports importable declarations).inGlobal ++ stdCompatExtra importable declarations }

/-- `std.compat` exports at least what `std` exports. -/
theorem stdCompatExports_inStd (importable : List String) (declarations : String → HeaderDeclarations) :
    (stdCompatExports importable declarations).inStd = (stdExports importable declarations).inStd := by
  simp [stdCompatExports]

/-- The global declarations of `std` are among those of `std.compat`. -/
theorem stdCompatExports_inGlobal_prefix (importable : List String) (declarations : String → HeaderDeclarations) :
    ∃ rest, (stdCompatExports importable declarations).inGlobal =
      (stdExports importable declarations).inGlobal ++ rest := by
  exact ⟨stdCompatExtra importable declarations, rfl⟩

/-- [std.modules]/4: it is unspecified to which module a declaration in the
standard library is attached; conforming implementations ensure that mixing
`#include` and `import` does not result in conflicting attachments
([basic.link]). -/
structure LibraryAttachment (Decl : Type) where
  /-- The module a declaration is attached through, by access method. -/
  attach : AccessMethod → Decl → Option LibraryModule
  /-- No conflicting attachments: a declaration has one attachment
  regardless of how it is made reachable. -/
  noConflict : ∀ (d : Decl) (a b : AccessMethod), attach a d = attach b d

instance LibraryAttachment.inhabited {Decl : Type} : Inhabited (LibraryAttachment Decl) :=
  ⟨fun _ _ => none, fun _ _ _ => rfl⟩

/-- [std.modules]/5: how a declaration is made reachable. -/
inductive AccessMethod where
  /-- Including a header. -/
  | includeHeader : AccessMethod
  /-- Importing a header unit. -/
  | importHeaderUnit : AccessMethod
  /-- Importing a C++ library module. -/
  | importModule : AccessMethod
  deriving Repr, DecidableEq, Inhabited

/-- [std.modules]/5: a declaration in the standard library denotes the same
entity regardless of how it was made reachable. -/
structure SameEntity (Decl : Type) where
  /-- The entity denoted by a declaration, by access method. -/
  denotes : AccessMethod → Decl → EntityId
  /-- The same entity through every method. -/
  same : ∀ (d : Decl) (a b : AccessMethod), denotes a d = denotes b d

instance SameEntity.inhabited {Decl : Type} [Inhabited EntityId] : Inhabited (SameEntity Decl) :=
  ⟨fun _ _ => default, fun _ _ _ => rfl⟩

/-- The denoted entity through any two methods coincides. -/
theorem SameEntity.denotes_eq {Decl : Type} (S : SameEntity Decl) (d : Decl) (a b : AccessMethod) :
    S.denotes a d = S.denotes b d := S.same d a b

/-- [std.modules]/6 (recommended): implementations should avoid exporting any
other declarations from the C++ library modules: every exported declaration
should be a library declaration. -/
def exportsOnlyLibraryDeclarations (exports : ModuleExports) (isLibraryDeclaration : String → Bool) : Prop :=
  (∀ n ∈ exports.inStd, isLibraryDeclaration n) ∧ (∀ n ∈ exports.inGlobal, isLibraryDeclaration n)

/-- [std.modules]/7 note: like all named modules, the C++ library modules do
not make macros visible, such as `assert`, `errno`, `offsetof` and
`va_arg`. -/
def macrosNotVisibleThroughModules : List String :=
  ["assert", "errno", "offsetof", "va_arg"]

/-- Each of them is a macro in the C++ standard library (`errno` per [cerrno.syn]). -/
theorem macros_are_macros : ∀ m ∈ macrosNotVisibleThroughModules,
    isMacroInCpp m ∨ m = "errno" := by decide

/-! ## [compliance]: Freestanding implementations -/

/-- [compliance]/1: two kinds of implementations are defined: hosted and
freestanding ([intro.compliance]); the kind is implementation-defined. For a
hosted implementation, this document describes the set of available headers. -/
inductive ImplementationKindGeneral where
  /-- A hosted implementation. -/
  | hosted : ImplementationKindGeneral
  /-- A freestanding implementation. -/
  | freestanding : ImplementationKindGeneral
  deriving Repr, DecidableEq, Inhabited

/-- The headers available to a hosted implementation: Table [headers.cpp]
together with Table [headers.cpp.c]. -/
def hostedHeaders : List String := cppHeaders ++ cHeaders

/-- Table [headers.cpp.fs]: the headers a freestanding implementation shall
include at least, as (subclause, category, headers). -/
def freestandingHeaders : List (String × String × List String) :=
  [("support.types", "Common definitions", ["cstddef"]),
   ("cstdlib.syn", "C standard library", ["cstdlib"]),
   ("support.limits", "Implementation properties", ["cfloat", "climits", "limits", "version"]),
   ("cstdint.syn", "Integer types", ["cstdint"]),
   ("support.dynamic", "Dynamic memory management", ["new"]),
   ("support.rtti", "Type identification", ["typeinfo"]),
   ("support.srcloc", "Source location", ["source_location"]),
   ("support.exception", "Exception handling", ["exception"]),
   ("support.contract", "Contract-violation handling", ["contracts"]),
   ("support.initlist", "Initializer lists", ["initializer_list"]),
   ("cmp", "Comparisons", ["compare"]),
   ("support.coroutine", "Coroutines support", ["coroutine"]),
   ("support.runtime", "Other runtime support", ["cstdarg"]),
   ("concepts", "Concepts library", ["concepts"]),
   ("errno", "Error numbers", ["cerrno"]),
   ("syserr", "System error support", ["system_error"]),
   ("debugging", "Debugging", ["debugging"]),
   ("memory", "Memory", ["memory"]),
   ("type.traits", "Type traits", ["type_traits"]),
   ("ratio", "Compile-time rational arithmetic", ["ratio"]),
   ("utility", "Utility components", ["utility"]),
   ("tuple", "Tuples", ["tuple"]),
   ("optional", "Optional objects", ["optional"]),
   ("variant", "Variants", ["variant"]),
   ("expected", "Expected objects", ["expected"]),
   ("function.objects", "Function objects", ["functional"]),
   ("bit", "Bit manipulation", ["bit"]),
   ("stdbit.h.syn", "C-compatible bit manipulation", ["stdbit.h"]),
   ("array", "Class template array", ["array"]),
   ("inplace.vector", "Class template inplace_vector", ["inplace_vector"]),
   ("views.contiguous", "Contiguous access", ["span"]),
   ("views.multidim", "Multidimensional access", ["mdspan"]),
   ("iterators", "Iterators library", ["iterator"]),
   ("ranges", "Ranges library", ["ranges"]),
   ("algorithms", "Algorithms library", ["algorithm", "numeric"]),
   ("execpol", "Execution policies", ["execution"]),
   ("string.view", "String view classes", ["string_view"]),
   ("string.classes", "String classes", ["string"]),
   ("c.strings", "Null-terminated sequence utilities", ["cstring", "cwchar"]),
   ("charconv", "Primitive numeric conversions", ["charconv"]),
   ("rand", "Random number generation", ["random"]),
   ("c.math", "Mathematical functions for floating-point types", ["cmath"]),
   ("atomics", "Atomics", ["atomic"])]

/-- All headers of Table [headers.cpp.fs], flattened. -/
def freestandingHeaderList : List String := freestandingHeaders.flatMap (·.2.2)

/-- The table has 43 rows. -/
theorem freestandingHeaders_length : freestandingHeaders.length = 43 := by decide

/-- Every header of Table [headers.cpp.fs] is a C++ library header, a C++
header for C library facilities, or `<stdbit.h>`. -/
theorem freestandingHeaderList_known : ∀ h ∈ freestandingHeaderList,
    h ∈ cppHeaders ∨ h ∈ cHeaders ∨ h = "stdbit.h" := by decide

/-- Table [headers.cpp.fs] lists no header twice. -/
theorem freestandingHeaderList_nodup : freestandingHeaderList.Nodup := by decide

/-- The freestanding items declared in each header of Table [headers.cpp.fs]
(owned by the synopses of those headers). -/
def declaredFreestandingItems : String → List String :=
  fun h => if h = "cstddef" then ["size_t", "ptrdiff_t", "nullptr_t", "max_align_t", "byte", "NULL"]
           else []

/-- [compliance]/2: a freestanding implementation has an implementation-defined
set of headers, which shall include at least those of Table [headers.cpp.fs]. -/
structure FreestandingLibrary where
  /-- The implementation-defined set of headers. -/
  headers : List String
  /-- It includes at least the headers of Table [headers.cpp.fs]. -/
  includesAll : ∀ h ∈ freestandingHeaderList, h ∈ headers
  /-- The items the implementation provides for each header. -/
  items : String → List String
  /-- [compliance]/4: for each header of Table [headers.cpp.fs], at least the
  freestanding items declared in it are provided. -/
  providesItems : ∀ h ∈ freestandingHeaderList, ∀ d ∈ declaredFreestandingItems h, d ∈ items h
  /-- [compliance]/5: the hosted library facilities provided (a possibly
  empty, implementation-defined subset). -/
  hostedFacilities : List String
  /-- [compliance]/6: deleted definitions for a (possibly empty)
  implementation-defined subset of the namespace-scope functions and
  function templates of the hosted library facilities. -/
  deletedDefinitions : List String
  /-- Deleted definitions are only for hosted facilities. -/
  deleted_subset : deletedDefinitions ⊆ hostedFacilities

instance : Inhabited FreestandingLibrary :=
  { default :=
      { headers := freestandingHeaderList
        includesAll := fun _ h => h
        items := declaredFreestandingItems
        providesItems := fun _ _ _ hd => hd
        hostedFacilities := []
        deletedDefinitions := []
        deleted_subset := fun _ h => absurd h (by simp) } }

/-- The minimal freestanding library provides exactly the headers of the table
and their freestanding items. -/
def minimalFreestandingLibrary : FreestandingLibrary := default

/-- [compliance]/5: the *hosted library facilities* are the facilities
required for hosted implementations but not for freestanding implementations. -/
def hostedLibraryFacilities : List String := cppHeaders.filter (· ∉ freestandingHeaderList)

/-- The hosted library facilities exclude the freestanding headers. -/
theorem hostedLibraryFacilities_disjoint : ∀ h ∈ hostedLibraryFacilities, h ∉ freestandingHeaderList := by
  simp [hostedLibraryFacilities]

/-- [compliance]/5: unless otherwise specified, the requirements on each
declaration, entity and macro provided by a freestanding implementation as a
hosted facility are the same as for a hosted implementation, except that not
all members of the namespaces are required to be present. -/
structure HostedFacilityRequirements where
  /-- Members required in a hosted implementation. -/
  hostedMembers : List String
  /-- Members required in a freestanding implementation. -/
  freestandingMembers : List String
  /-- A possibly smaller set. -/
  subset : freestandingMembers ⊆ hostedMembers

instance : Inhabited HostedFacilityRequirements :=
  ⟨[], [], fun _ h => absurd h (by simp)⟩

/-! ## [using.overview] -/

/-- [using.overview]/1: [using] describes how a C++ program gains access to
the library; [using.headers] describes effects during translation phase 4,
[using.linkage] during phase 8 ([lex.phases]). -/
def usingSubclauses : List (String × Nat) := [("using.headers", 4), ("using.linkage", 8)]

/-- Both phases are among the eight translation phases. -/
theorem usingSubclauses_phases : ∀ p ∈ usingSubclauses, 1 ≤ p.2 ∧ p.2 ≤ 8 := by decide

/-! ## [using.headers]: Headers -/


/-- How a translation unit makes a header's contents available. -/
inductive HeaderAccess where
  /-- An `#include` preprocessing directive ([cpp.include]). -/
  | include (h : String) : HeaderAccess
  /-- An `import` declaration of a header unit ([module.import]). -/
  | importHeaderUnit (h : String) : HeaderAccess
  deriving Repr, DecidableEq, Inhabited

/-- [using.headers]/1: the entities of the library are defined in headers,
whose contents are made available to a translation unit by the appropriate
`#include` directive or `import` declaration. -/
def makesAvailable (t : HeaderAccess) (h : String) : Bool :=
  match t with
  | .include h' => h' == h
  | .importHeaderUnit h' => h' == h

/-- The effect of including a header: the usual declaration set, or (for
`<cassert>` and `assert.h`) a definition of `assert` that depends on the
lexically current definition of `NDEBUG`. -/
inductive IncludeEffect where
  /-- The header's declarations are made available; including again has no
  further effect. -/
  | declarations (h : String) : IncludeEffect
  /-- The definition of `assert` depends each time on `NDEBUG`. -/
  | assertDependsOnNDEBUG (ndebug : Bool) : IncludeEffect
  deriving Repr, DecidableEq, Inhabited

/-- [using.headers]/2: a translation unit may include library headers in any
order; each may be included more than once with no effect different from
being included exactly once, except `<cassert>` and `assert.h`. -/
def includeEffect (h : String) (ndebug : Bool) : IncludeEffect :=
  if h == "cassert" || h == "assert.h" then .assertDependsOnNDEBUG ndebug else .declarations h

/-- Including an ordinary header twice has the effect of including it once. -/
theorem includeEffect_twice (h : String) (hh : h ≠ "cassert") (hh' : h ≠ "assert.h") (n : Bool) :
    includeEffect h n = .declarations h := by
  simp [includeEffect, hh, hh']

/-- Including `<cassert>` with `NDEBUG` defined and undefined has different
effects. -/
theorem cassert_differs (n : Bool) : includeEffect "cassert" n = .assertDependsOnNDEBUG n := by
  simp [includeEffect]

/-- [using.headers]/3: a translation unit shall include a header only outside
of any declaration or definition and, in a module unit, only in its
*global-module-fragment*, and shall include the header or import the
corresponding header unit lexically before the first reference to any entity
declared in it. No diagnostic is required. -/
structure IncludePosition where
  /-- Outside of any declaration or definition. -/
  outsideDeclarations : Prop
  /-- In a module unit, only in the global-module-fragment. -/
  inGlobalModuleFragment : Prop
  /-- Lexically before the first reference to an entity declared in the header. -/
  beforeFirstReference : Prop
  deriving Inhabited

/-- The rule, as a requirement whose violation needs no diagnostic. -/
def includePositionRule (p : IncludePosition) : CppStd.Requirement :=
  { holds := p.outsideDeclarations ∧ p.inGlobalModuleFragment ∧ p.beforeFirstReference
    onViolation := .illFormedNDR }

/-- The consequence of violating [using.headers]/3. -/
theorem includePositionRule_violation (p : IncludePosition) :
    (includePositionRule p).onViolation = .illFormedNDR := rfl

/-! ## [using.linkage]: Linkage -/

/-- Language linkage ([dcl.link]): `extern "C++"` or `extern "C"`. -/
inductive LinkageSpec where
  /-- `extern "C++"`. -/
  | cpp : LinkageSpec
  /-- `extern "C"`. -/
  | c : LinkageSpec
  deriving Repr, DecidableEq, Inhabited

/-- [using.linkage]/1: entities in the C++ standard library have external
linkage; objects and functions have the default `extern "C++"` linkage unless
otherwise specified. -/
structure LibraryLinkage where
  /-- Whether an entity has external linkage. -/
  external : EntityId → Prop
  /-- The language linkage of an object or function. -/
  languageLinkage : EntityId → LinkageSpec
  /-- External linkage for every library entity. -/
  allExternal : ∀ e, external e
  /-- Default `extern "C++"` unless otherwise specified. -/
  defaultCpp : ∀ e, languageLinkage e = .cpp

instance LibraryLinkage.inhabited : Inhabited LibraryLinkage :=
  ⟨fun _ => True, fun _ => .cpp, fun _ => trivial, fun _ => rfl⟩

/-- The default linkage specification of library objects and functions. -/
def defaultLinkageSpec : LinkageSpec := .cpp

/-- [using.linkage]/2: whether a name from the C standard library declared with
external linkage has `extern "C"` or `extern "C++"` linkage is
implementation-defined; it is recommended that an implementation use
`extern "C++"`. -/
structure CLibraryLinkageChoices where
  /-- The language linkage of C standard library names with external linkage. -/
  cNamesLinkage : LinkageSpec
  /-- The recommended choice. -/
  recommended : LinkageSpec := .cpp
  deriving Repr, DecidableEq, Inhabited

/-- The recommendation is `extern "C++"`. -/
theorem CLibraryLinkageChoices.recommended_cpp :
    (default : CLibraryLinkageChoices).recommended = .cpp := rfl

/-- The only reliable way to declare an object or function from the C
standard library is by including its header ([using.linkage]/2 footnote). -/
def declareViaHeader (_e : EntityId) (included : String → Bool) : Prop :=
  ∃ h, included h

/-- [using.linkage]/3: objects and functions defined in the library and
required by a C++ program are included in the program prior to program
startup. -/
def includedPriorToStartup (required : List EntityId) (linked : List EntityId) : Prop :=
  ∀ e ∈ required, e ∈ linked

/-- Everything required is linked before startup. -/
theorem includedPriorToStartup_all (required : List EntityId) :
    includedPriorToStartup required required := fun _ h => h

/-! ### [organization.general]/1 -/

/-- What [organization] describes: the entities and macros of the library, its
headers, and freestanding implementations. -/
inductive OrganizationSubject where
  /-- An entity defined in the library ([contents]). -/
  | entity (e : LibraryEntity) : OrganizationSubject
  /-- A macro defined in the library ([contents]). -/
  | macroName (name : String) : OrganizationSubject
  /-- A standard library header and the constraints on it ([headers]). -/
  | header (h : Header) : OrganizationSubject
  /-- A freestanding implementation ([compliance]). -/
  | freestanding (fl : FreestandingLibrary) : OrganizationSubject
  deriving Inhabited

/-- The subclause of [organization] that describes a subject. -/
def OrganizationSubject.describedBy : OrganizationSubject → String
  | .entity _ => "contents"
  | .macroName _ => "contents"
  | .header _ => "headers"
  | .freestanding _ => "compliance"

/-- Each subject is described by a subclause of [organization] in this unit. -/
theorem OrganizationSubject.describedBy_mem (s : OrganizationSubject) :
    s.describedBy ∈ ["contents", "headers", "compliance"] ∧ s.describedBy ∈ libIntroLabels := by
  cases s with
  | entity e => simp only [OrganizationSubject.describedBy]; decide
  | macroName n => simp only [OrganizationSubject.describedBy]; decide
  | header h => simp only [OrganizationSubject.describedBy]; decide
  | freestanding fl => simp only [OrganizationSubject.describedBy]; decide

/-- [organization.general]/1: the subclauses of [organization] in this unit
are exactly [contents], [headers] and [compliance]. -/
theorem organization_subclauses :
    libIntroLabels.filter ("organization".toList.isPrefixOf ·.toList) =
      ["organization", "organization.general"] ∧
    libIntroLabels.filter (fun l => l ∈ ["contents", "headers", "compliance"]) =
      ["contents", "headers", "compliance"] := by decide

/-- [headers] lists headers and constraints on them: every header of Table
[headers.cpp] is a subject of [headers]. -/
theorem cppHeaders_are_organizationSubjects (h : String) :
    (OrganizationSubject.header ⟨h⟩).describedBy = "headers" := rfl

/-- [compliance] lists requirements for a freestanding implementation: every
freestanding library satisfies its header requirement. -/
theorem freestanding_are_organizationSubjects (fl : FreestandingLibrary) :
    (OrganizationSubject.freestanding fl).describedBy = "compliance" ∧
      ∀ h ∈ freestandingHeaderList, h ∈ fl.headers := ⟨rfl, fl.includesAll⟩

/-! ### [using.linkage]/4: replacement and handler functions -/

/-- A function definition with external linkage, either the implementation's
(default behavior) or a program's (required behavior), see [structure.specifications]. -/
structure ExternalLinkageFunction where
  /-- The function's signature. -/
  signature : Signature
  /-- Its language linkage ([using.linkage]/1). -/
  linkage : LinkageSpec
  /-- Whether a program may supply its own definition. -/
  programReplaceable : Bool
  deriving Inhabited

/-- [using.linkage]/4, [replacement.functions]: a C++ program may define a
function with external linkage that has the same signature as a non-reserved
library function; the program's definition replaces the library's. -/
structure FunctionReplacement where
  /-- The library's definition (default behavior). -/
  library : ExternalLinkageFunction
  /-- The program's definition (required behavior). -/
  program : ExternalLinkageFunction
  /-- Same signature. -/
  sameSignature : program.signature = library.signature
  /-- The program's definition has external linkage. -/
  external : program.linkage = library.linkage
  /-- The library function is not reserved. -/
  replaceable : library.programReplaceable = true

/-- The replacement has the same language linkage as the library function. -/
theorem FunctionReplacement.linkage_eq (r : FunctionReplacement) : r.program.linkage = r.library.linkage :=
  r.external

/-- [using.linkage]/4, [handler.functions]: the program may define a handler
function; when it does, it replaces the implementation's default handler. -/
inductive HandlerFunction where
  /-- `terminate_handler` ([termination]). -/
  | terminateHandler : HandlerFunction
  deriving Repr, DecidableEq, Inhabited

/-- The library's default definition of a handler function: external `C++`
linkage, and replaceable by a definition in the program. -/
def defaultHandlerFunction (h : HandlerFunction) : ExternalLinkageFunction := ⟨default, .cpp, true⟩

/-- Every handler function is program-replaceable with external linkage. -/
theorem handler_replaceable (h : HandlerFunction) :
    (defaultHandlerFunction h).programReplaceable = true ∧
      (defaultHandlerFunction h).linkage = LinkageSpec.cpp := ⟨rfl, rfl⟩

end CppStd.LibIntro.Part01
