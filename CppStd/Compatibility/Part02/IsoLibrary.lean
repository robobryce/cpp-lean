import CppStd.Compatibility.Part02.Diff
import CppStd.Compatibility.Part02.Iso
import CppStd.Core
import CppStd.Lex.Token

/-!
# [diff.library]: modifications to the C standard library
-/

namespace CppStd.Compatibility.Part02

/-! ## [diff.library.general]: form of the subclause -/

/-- The kinds of explicit changes to the C standard library that
[diff.library.general]/1 summarizes. -/
inductive LibraryChangeKind where
  /-- [diff.mods.to.headers]. -/
  | headers
  /-- [diff.mods.to.definitions]. -/
  | definitions
  /-- [diff.mods.to.declarations]. -/
  | declarations
  /-- [diff.mods.to.behavior]. -/
  | behavior
  deriving Repr, DecidableEq, Inhabited

/-- The name of a kind of library change. -/
def LibraryChangeKind.name : LibraryChangeKind → String
  | .headers => "headers"
  | .definitions => "definitions"
  | .declarations => "declarations"
  | .behavior => "behavior"

/-- Unlike the `\diffref` entries of [diff.iso], the entries of [diff.library]
are plain paragraphs without a *Difficulty of converting* or *How wide*
paragraph. -/
def libraryEntry (label : String) (kind : LibraryChangeKind) : DiffEntry :=
  { label, affected := [kind.name], effect := .semanticsChanged }

/-- The entries of [diff.library], one per subclause with content. -/
def isoLibraryEntries : List DiffEntry :=
  [libraryEntry "diff.mods.to.headers" .headers,
   libraryEntry "diff.mods.to.definitions" .definitions,
   libraryEntry "diff.char16" .definitions,
   libraryEntry "diff.wchar.t" .definitions,
   libraryEntry "diff.header.iso646.h" .definitions,
   libraryEntry "diff.null" .definitions,
   libraryEntry "diff.mods.to.declarations" .declarations,
   libraryEntry "diff.mods.to.behavior.general" .behavior,
   libraryEntry "diff.offsetof" .behavior,
   libraryEntry "diff.malloc" .behavior]

/-- No library entry carries a conversion difficulty. -/
theorem isoLibraryEntries_not_iso : ∀ e ∈ isoLibraryEntries, ¬ IsIsoEntry e := by
  intro e he
  simp only [isoLibraryEntries, libraryEntry, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [IsIsoEntry]

/-! ## [diff.mods.to.headers]: the C headers provided -/

/-- The C headers enumerated in [support.c.headers] that the C++ standard
library provides. -/
def cHeadersProvided : List String :=
  ["assert.h", "complex.h", "ctype.h", "errno.h", "fenv.h", "float.h", "inttypes.h", "iso646.h",
   "limits.h", "locale.h", "math.h", "setjmp.h", "signal.h", "stdalign.h", "stdarg.h",
   "stdatomic.h", "stdbool.h", "stddef.h", "stdint.h", "stdio.h", "stdlib.h", "string.h",
   "tgmath.h", "time.h", "uchar.h", "wchar.h", "wctype.h"]

/-- The content of a C header in the C++ standard library. -/
inductive HeaderStatus where
  /-- The header carries the C content (adapted as described in [diff.library]). -/
  | provided
  /-- The header contains none of the C content and merely includes other
  C++ headers. -/
  | wrapper
  /-- No C++ header of that name exists. -/
  | notProvided
  deriving Repr, DecidableEq, Inhabited

/-- [diff.mods.to.headers]/2–4. -/
def headerStatus (h : String) : HeaderStatus :=
  if h ∈ ["stdnoreturn.h", "threads.h"] then .notProvided
  else if h ∈ ["complex.h", "tgmath.h"] then .wrapper
  else if h ∈ cHeadersProvided then .provided
  else .notProvided

/- `complex.h` and `tgmath.h` are provided but as wrappers. -/
#guard headerStatus "complex.h" == .wrapper
#guard headerStatus "tgmath.h" == .wrapper
/- `stdnoreturn.h` and `threads.h` have no C++ header and are not part of C++. -/
#guard headerStatus "stdnoreturn.h" == .notProvided
#guard headerStatus "threads.h" == .notProvided
#guard headerStatus "stdio.h" == .provided

/-- A wrapper header is provided. -/
theorem headerStatus_wrapper_provided (h : String) (hh : headerStatus h = .wrapper) :
    h ∈ cHeadersProvided := by
  simp only [headerStatus] at hh
  by_cases h1 : h ∈ ["stdnoreturn.h", "threads.h"]
  · simp only [h1, ite_true] at hh; exact absurd hh (by simp)
  · simp only [h1, ite_false] at hh
    by_cases h2 : h ∈ ["complex.h", "tgmath.h"]
    · simp only [h2, ite_true] at hh
      rcases List.mem_cons.mp h2 with rfl | h2'
      · decide
      · rcases List.mem_cons.mp h2' with rfl | h'
        · decide
        · exact absurd h' (by simp)
    · simp only [h2, ite_false] at hh; split at hh <;> exact absurd hh (by decide)

/-! ## [diff.mods.to.definitions]: definitions changed -/

/-- [diff.char16], [diff.wchar.t]: `char8_t`, `char16_t`, `char32_t` and
`wchar_t` are distinct types here; in C they are typedefs to existing
integral types defined in `<uchar.h>` / `<stddef.h>` and others. -/
def charTypeIsKeyword (lang : Lang) (name : String) : Bool :=
  match lang with
  | .isoC => false
  | _ => name ∈ ["char8_t", "char16_t", "char32_t", "wchar_t"]

/-- Whether the header `h` defines the name `n` as a macro or type name. -/
def headerDefinesName (lang : Lang) (h : String) (n : String) : Bool :=
  match lang with
  | .isoC => (h == "uchar.h" && n ∈ ["char16_t", "char32_t"]) ||
      (h == "stddef.h" && n == "wchar_t")
  | _ => false

/- The headers named in [diff.char16] and [diff.wchar.t]. -/
#guard headerDefinesName .isoC "uchar.h" "char16_t" == true
#guard headerDefinesName .cpp "cuchar" "char16_t" == false
#guard headerDefinesName .cpp "cstddef" "wchar_t" == false
#guard charTypeIsKeyword .cpp "wchar_t" == true
#guard charTypeIsKeyword .isoC "wchar_t" == false

/-- The names of [diff.char16] are keywords here and never defined by
`<cuchar>`. -/
theorem char16_keyword_not_header (n : String) (hn : n ∈ ["char8_t", "char16_t", "char32_t"]) :
    charTypeIsKeyword .cpp n = true ∧ headerDefinesName .cpp "cuchar" n = false := by
  rcases List.mem_cons.mp hn with rfl | hn'
  · decide
  · rcases List.mem_cons.mp hn' with rfl | hn''
    · decide
    · rcases List.mem_cons.mp hn'' with rfl | h'
      · decide
      · exact absurd h' (by simp)

/-- The fundamental types they name. -/
def charTypeFundamental : String → Option Fundamental
  | "char8_t" => some .char8T
  | "char16_t" => some .char16T
  | "char32_t" => some .char32T
  | "wchar_t" => some .wcharT
  | _ => none

/-! ## [diff.header.iso646.h]: the alternative tokens -/

/-- The names that C's `<iso646.h>` defines as macros; here they are keywords
and `<ciso646>` defines nothing. -/
def iso646MacroNames : List String :=
  ["and", "and_eq", "bitand", "bitor", "compl", "not", "not_eq", "or", "or_eq", "xor", "xor_eq"]

/-- The macros defined by `<iso646.h>` in each language. -/
def iso646DefinesMacros (lang : Lang) : List String :=
  match lang with
  | .isoC => iso646MacroNames
  | _ => []

/-- The list is exactly the alternative representations of [lex.digraph]. -/
theorem iso646MacroNames_eq_alternatives : iso646MacroNames = CppStd.Lex.alternativeRepresentations := by
  decide

/-- Here `<iso646.h>` introduces none of them as a macro. -/
theorem iso646_no_macros_cpp : ∀ n, n ∉ iso646DefinesMacros .cpp := by
  intro n; simp [iso646DefinesMacros]

/- Here `<iso646.h>` defines no macro. -/
#guard iso646DefinesMacros .cpp == []
#guard iso646DefinesMacros .isoC == iso646MacroNames

/-! ## [diff.null]: the macro `NULL` -/

/-- The definitions of `NULL` in use. -/
inductive NullDefinition where
  /-- `0` or `0L`: an integral constant expression evaluating to zero. -/
  | integerLiteralZero
  /-- `((void*)0)`. -/
  | voidPtrZero
  /-- `nullptr`. -/
  | nullptr
  deriving Repr, DecidableEq, Inhabited

/-- The definitions permitted for `NULL` in each language: in C it is
`0` or `(void*)0`; here it is an implementation-defined null pointer
constant, so any of the three. -/
def nullDefinitions (lang : Lang) : List NullDefinition :=
  match lang with
  | .isoC => [.integerLiteralZero, .voidPtrZero]
  | _ => [.integerLiteralZero, .voidPtrZero, .nullptr]

/-- [support.types]: `NULL` here is an implementation-defined null pointer
constant ([expr.null]); every permitted definition is one. -/
def NullDefinition.isPointerConstant : NullDefinition → Bool
  | .integerLiteralZero => true
  | .voidPtrZero => true
  | .nullptr => true

/-- Every permitted definition of `NULL` is a null pointer constant
([support.types], [expr.null]). -/
theorem nullDefinitions_arePointerConstants (lang : Lang) :
    ∀ d ∈ nullDefinitions lang, d.isPointerConstant = true := by
  intro d hd
  cases lang <;> simp [nullDefinitions] at hd <;> rcases hd with rfl | rfl | rfl <;> rfl

/-- Every definition permitted in C is permitted here. -/
theorem nullDefinitions_cpp_superset : ∀ d ∈ nullDefinitions .isoC, d ∈ nullDefinitions .cpp := by
  decide

/- `nullptr` is permitted here only. -/
#guard .nullptr ∉ nullDefinitions .isoC
#guard .nullptr ∈ nullDefinitions .cpp

/-! ## [diff.mods.to.declarations]: declarations changed -/

/-- The functions of `<cstring>` and `<cwchar>` whose declarations differ:
C declares one version returning `char*` / `wchar_t*`; here a `const`
version is added. -/
def stringSearchOverloads (lang : Lang) (fn : String) : List (String × String) :=
  let narrow := ["strchr", "strpbrk", "strrchr", "strstr", "memchr"]
  let wide := ["wcschr", "wcspbrk", "wcsrchr", "wcsstr", "wmemchr"]
  if fn ∈ narrow then
    match lang with
    | .isoC => [("const char*", "char*")]
    | _ => [("const char*", "const char*"), ("char*", "char*")]
  else if fn ∈ wide then
    match lang with
    | .isoC => [("const wchar_t*", "wchar_t*")]
    | _ => [("const wchar_t*", "const wchar_t*"), ("wchar_t*", "wchar_t*")]
  else []

/- The example: `strchr` on a non-const string yields `char*` in both, on a
const string `const char*` here. -/
#guard stringSearchOverloads .isoC "strchr" == [("const char*", "char*")]
#guard stringSearchOverloads .cpp "strchr" == [("const char*", "const char*"), ("char*", "char*")]
#guard stringSearchOverloads .cpp "wcsstr" == [("const wchar_t*", "const wchar_t*"), ("wchar_t*", "wchar_t*")]
#guard stringSearchOverloads .cpp "strlen" == []

/-- The return type of a call with an argument of type `arg`. -/
def searchResultType (lang : Lang) (fn : String) (arg : String) : Option String :=
  let overloads := stringSearchOverloads lang fn
  let exact := overloads.filter fun (p, _) => p == arg
  let withQual := overloads.filter fun (p, _) => p == "const " ++ arg
  match exact[0]?, withQual[0]? with
  | some (_, r), _ => some r
  | none, some (_, r) => some r
  | none, none => none

/- `char* s; strchr(s, 'a')` has type `char*` in both languages;
`const char* s; strchr(s, 'a')` has type `char*` in C and `const char*` here. -/
#guard searchResultType .isoC "strchr" "char*" == some "char*"
#guard searchResultType .cpp "strchr" "char*" == some "char*"
#guard searchResultType .isoC "strchr" "const char*" == some "char*"
#guard searchResultType .cpp "strchr" "const char*" == some "const char*"

/-- The names `<cstddef>` declares in addition to the C `<stddef.h>` names. -/
def extraCstddefNames : List String :=
  ["nullptr_t", "byte", "to_integer", "operator==", "operator!=", "operator<", "operator>",
   "operator<=", "operator>=", "operator|", "operator&", "operator^", "operator~",
   "operator<<", "operator>>", "operator|=", "operator&=", "operator^=", "operator<<=", "operator>>="]

/-- The names of C's `<stddef.h>`. -/
def cStddefNames : List String :=
  ["ptrdiff_t", "size_t", "max_align_t", "wchar_t", "NULL", "offsetof"]

/-- Nothing of C's `<stddef.h>` is among the additions. -/
theorem extraCstddefNames_disjoint : ∀ n ∈ extraCstddefNames, n ∉ cStddefNames := by decide

/-! ## [diff.mods.to.behavior.general]: behavior changed -/

/-- [support.start.term]: `std::exit` calls the destructors of objects with
static storage duration and the functions registered with `std::atexit`;
`std::abort` terminates without calling them. -/
def callsStaticDestructors (fn : String) : Bool := fn == "exit"

/-- Functions registered with `std::atexit` may have C language linkage here. -/
def atexitAcceptsCLinkage (lang : Lang) : Bool :=
  match lang with
  | .isoC => false
  | _ => true

/-- [csetjmp.syn]: a `setjmp`/`longjmp` pair has undefined behavior here if
replacing it by `catch` and `throw` would invoke any non-trivial destructors
for objects with automatic storage duration; in C the behavior is defined. -/
def longjmpBehavior (lang : Lang) (nonTrivialDestructors : Bool) : BehaviorClass :=
  match lang with
  | .isoC => .defined
  | _ => if nonTrivialDestructors then .undefined else .defined

/-- Calling `setjmp` or `longjmp` in a coroutine suspension context is
undefined here. -/
def longjmpInCoroutine (lang : Lang) : BehaviorClass :=
  match lang with
  | .isoC => .defined
  | _ => .undefined

#guard longjmpBehavior .isoC true == .defined
#guard longjmpBehavior .cpp true == .undefined
#guard longjmpBehavior .cpp false == .defined
#guard longjmpInCoroutine .cpp == .undefined
#guard callsStaticDestructors "exit" == true
#guard callsStaticDestructors "abort" == false

/-! ## [diff.offsetof]: restriction to standard-layout classes -/

/-- [support.types.layout]: use of `offsetof` with a type other than a
standard-layout class is conditionally-supported here; in C it works for
every struct type. -/
def offsetofConformance (lang : Lang) (standardLayout : Bool) : Conformance :=
  match lang with
  | .isoC => .wellFormed
  | _ => if standardLayout then .wellFormed else .illFormedNDR

#guard offsetofConformance .isoC false == .wellFormed
#guard offsetofConformance .cpp false == .illFormedNDR
#guard offsetofConformance .cpp true == .wellFormed

/-! ## [diff.malloc]: memory allocation functions -/

/-- The C library memory allocation functions ([c.malloc], [new.delete.dataraces]). -/
def cAllocationFunctions : List String :=
  ["aligned_alloc", "calloc", "malloc", "realloc", "free"]

/-- The kinds of calls. -/
inductive AllocCall where
  /-- A call to `aligned_alloc`, `calloc`, `malloc` or `realloc`. -/
  | alloc
  /-- A call to `free` (or `realloc` as a deallocation). -/
  | dealloc
  deriving Repr, DecidableEq, Inhabited

/-- One call on one unit of storage, in the order the calls occur. -/
structure AllocEvent where
  /-- The unit of storage allocated or deallocated. -/
  unit : Nat
  /-- The kind of call. -/
  kind : AllocCall
  deriving Repr, DecidableEq

/-- Consecutive pairs of a list. -/
def pairs (l : List AllocEvent) : List (AllocEvent × AllocEvent) := l.zip l.tail

/-- [new.delete.dataraces]/1: calls that allocate or deallocate a particular
unit of storage occur in a single total order, and each deallocation call
happens before the next allocation of that unit, so in the sequence of
events on one unit every allocation is followed by a deallocation. -/
def WellOrdered (events : List AllocEvent) : Prop :=
  ∀ unit ∈ events.map (·.unit), ∀ p ∈ pairs (events.filter fun e => e.unit == unit),
    p.1.kind = .alloc → p.2.kind = .dealloc

/- An interleaving of two threads allocating and deallocating distinct units
is well ordered. -/
example : WellOrdered [{ unit := 0, kind := .alloc }, { unit := 1, kind := .alloc },
    { unit := 0, kind := .dealloc }, { unit := 1, kind := .dealloc }] := by
  intro unit hunit p hp
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hunit
  rcases hunit with rfl | rfl | rfl | rfl
  all_goals first
    | (have hp' : p ∈
          [(({ unit := 0, kind := AllocCall.alloc } : AllocEvent),
            { unit := 0, kind := AllocCall.dealloc })] := hp
       rcases List.mem_cons.mp hp' with rfl | h
       · intro _; rfl
       · exact absurd h (by simp))
    | (have hp' : p ∈
          [(({ unit := 1, kind := AllocCall.alloc } : AllocEvent),
            { unit := 1, kind := AllocCall.dealloc })] := hp
       rcases List.mem_cons.mp hp' with rfl | h
       · intro _; rfl
       · exact absurd h (by simp))
    | exact absurd hunit (by simp)
/- Allocating the same unit twice without an intervening deallocation is not. -/
example : ¬ WellOrdered [{ unit := 0, kind := .alloc }, { unit := 0, kind := .alloc }] := by
  intro h
  have h0 := h 0 (by decide)
  have hp : (({ unit := 0, kind := .alloc } : AllocEvent), { unit := 0, kind := .alloc }) ∈
      pairs ([{ unit := 0, kind := .alloc }, { unit := 0, kind := .alloc }].filter
        fun e => e.unit == 0) := by decide
  have := h0 _ hp rfl
  simp at this

/-- [c.malloc]/3: the allocation functions implicitly create objects in the
returned region of storage and return a pointer to a suitable created object;
in C no objects are created. -/
def implicitlyCreatesObjects (lang : Lang) : Bool :=
  match lang with
  | .isoC => false
  | _ => true

/-- [c.malloc]/5: `realloc` with a non-null pointer and size zero has
erroneous behavior with implementation-defined effects here. -/
def reallocSizeZeroBehavior (lang : Lang) : BehaviorClass :=
  match lang with
  | .isoC => .implementationDefined
  | _ => .erroneous

#guard implicitlyCreatesObjects .cpp == true
#guard implicitlyCreatesObjects .isoC == false
#guard reallocSizeZeroBehavior .cpp == .erroneous

/-- [new.delete.dataraces]: the library versions of `operator new`/`delete`
and the C allocation functions shall not introduce a data race. -/
def dataRaceFreeFunctions : List String :=
  cAllocationFunctions ++ ["operator new", "operator delete"]

/-- Every C allocation function is covered. -/
theorem cAllocationFunctions_subset : ∀ f ∈ cAllocationFunctions, f ∈ dataRaceFreeFunctions := by
  intro f hf
  simp only [dataRaceFreeFunctions, List.mem_append] at *
  exact Or.inl hf

end CppStd.Compatibility.Part02
