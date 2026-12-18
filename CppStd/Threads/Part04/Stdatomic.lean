import CppStd.Threads.Part04.Flag

/-!
# [stdatomic.h.syn] C compatibility

The synopsis of `<stdatomic.h>` is data; the paragraphs of the subclause are
predicates and theorems about it.
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace CppStd.Threads.Part04

/-- The header `<stdatomic.h>` ([stdatomic.h.syn]) and the header `<atomic>`
whose declarations it makes available. -/
def stdatomicHeader : String := "stdatomic.h"
/-- The header `<atomic>` ([atomics.syn]). -/
def atomicHeader : String := "atomic"

/-- One line of the synopsis of `<stdatomic.h>` ([stdatomic.h.syn]/1). -/
inductive StdatomicEntry where
  /-- The exposition-only alias `template<class T> using std-atomic = std::atomic<T>`. -/
  | alias
  /-- `#define NAME ...`: a macro. -/
  | macro (name : String)
  /-- `using std::A;`: a using-declaration for the name `A`. -/
  | usingDecl (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- The exposition-only name of the alias template. -/
def stdAtomicAliasName : String := "std-atomic"

/-- The name a synopsis entry declares in the global namespace: the macro's
name or the name `A` of the using-declaration; `none` for the alias, which
only introduces an exposition-only name. -/
def StdatomicEntry.globalName : StdatomicEntry → Option String
  | .macro n => some n
  | .usingDecl n => some n
  | .alias => none

/-- Whether the entry is a macro. -/
def StdatomicEntry.isMacro : StdatomicEntry → Bool
  | .macro _ => true
  | _ => false

/-- Whether the entry is a using-declaration. -/
def StdatomicEntry.isUsingDecl : StdatomicEntry → Bool
  | .usingDecl _ => true
  | _ => false

/-- The synopsis of `<stdatomic.h>` ([stdatomic.h.syn]/1), in the order of the
draft: the alias, the macros and the using-declarations. -/
def stdatomicSynopsis : List StdatomicEntry :=
  [
  .alias, .macro "_Atomic", .macro "ATOMIC_BOOL_LOCK_FREE",
  .macro "ATOMIC_CHAR_LOCK_FREE", .macro "ATOMIC_CHAR8_T_LOCK_FREE", .macro "ATOMIC_CHAR16_T_LOCK_FREE",
  .macro "ATOMIC_CHAR32_T_LOCK_FREE", .macro "ATOMIC_WCHAR_T_LOCK_FREE", .macro "ATOMIC_SHORT_LOCK_FREE",
  .macro "ATOMIC_INT_LOCK_FREE", .macro "ATOMIC_LONG_LOCK_FREE", .macro "ATOMIC_LLONG_LOCK_FREE",
  .macro "ATOMIC_POINTER_LOCK_FREE", .usingDecl "memory_order", .usingDecl "memory_order_relaxed",
  .usingDecl "memory_order_consume", .usingDecl "memory_order_acquire", .usingDecl "memory_order_release",
  .usingDecl "memory_order_acq_rel", .usingDecl "memory_order_seq_cst", .usingDecl "atomic_flag",
  .usingDecl "atomic_bool", .usingDecl "atomic_char", .usingDecl "atomic_schar",
  .usingDecl "atomic_uchar", .usingDecl "atomic_short", .usingDecl "atomic_ushort",
  .usingDecl "atomic_int", .usingDecl "atomic_uint", .usingDecl "atomic_long",
  .usingDecl "atomic_ulong", .usingDecl "atomic_llong", .usingDecl "atomic_ullong",
  .usingDecl "atomic_char8_t", .usingDecl "atomic_char16_t", .usingDecl "atomic_char32_t",
  .usingDecl "atomic_wchar_t", .usingDecl "atomic_int8_t", .usingDecl "atomic_uint8_t",
  .usingDecl "atomic_int16_t", .usingDecl "atomic_uint16_t", .usingDecl "atomic_int32_t",
  .usingDecl "atomic_uint32_t", .usingDecl "atomic_int64_t", .usingDecl "atomic_uint64_t",
  .usingDecl "atomic_int_least8_t", .usingDecl "atomic_uint_least8_t", .usingDecl "atomic_int_least16_t",
  .usingDecl "atomic_uint_least16_t", .usingDecl "atomic_int_least32_t", .usingDecl "atomic_uint_least32_t",
  .usingDecl "atomic_int_least64_t", .usingDecl "atomic_uint_least64_t", .usingDecl "atomic_int_fast8_t",
  .usingDecl "atomic_uint_fast8_t", .usingDecl "atomic_int_fast16_t", .usingDecl "atomic_uint_fast16_t",
  .usingDecl "atomic_int_fast32_t", .usingDecl "atomic_uint_fast32_t", .usingDecl "atomic_int_fast64_t",
  .usingDecl "atomic_uint_fast64_t", .usingDecl "atomic_intptr_t", .usingDecl "atomic_uintptr_t",
  .usingDecl "atomic_size_t", .usingDecl "atomic_ptrdiff_t", .usingDecl "atomic_intmax_t",
  .usingDecl "atomic_uintmax_t", .usingDecl "atomic_is_lock_free", .usingDecl "atomic_load",
  .usingDecl "atomic_load_explicit", .usingDecl "atomic_store", .usingDecl "atomic_store_explicit",
  .usingDecl "atomic_exchange", .usingDecl "atomic_exchange_explicit", .usingDecl "atomic_compare_exchange_strong",
  .usingDecl "atomic_compare_exchange_strong_explicit", .usingDecl "atomic_compare_exchange_weak", .usingDecl "atomic_compare_exchange_weak_explicit",
  .usingDecl "atomic_fetch_add", .usingDecl "atomic_fetch_add_explicit", .usingDecl "atomic_fetch_sub",
  .usingDecl "atomic_fetch_sub_explicit", .usingDecl "atomic_fetch_and", .usingDecl "atomic_fetch_and_explicit",
  .usingDecl "atomic_fetch_or", .usingDecl "atomic_fetch_or_explicit", .usingDecl "atomic_fetch_xor",
  .usingDecl "atomic_fetch_xor_explicit", .usingDecl "atomic_flag_test_and_set", .usingDecl "atomic_flag_test_and_set_explicit",
  .usingDecl "atomic_flag_clear", .usingDecl "atomic_flag_clear_explicit", .macro "ATOMIC_FLAG_INIT",
  .usingDecl "atomic_thread_fence", .usingDecl "atomic_signal_fence"
]

/-- The enumeration `memory_order` and its five variables ([atomics.order]),
as named in [atomics.syn]; the list `memoryOrderNames` of `MemoryOrder.lean`. -/
theorem memoryOrderNames_eq : memoryOrderNames =
  ["memory_order", "memory_order_relaxed", "memory_order_acquire",
    "memory_order_release", "memory_order_acq_rel", "memory_order_seq_cst"] := by decide

/-- The `atomic` typedefs and `atomic_flag` ([atomics.syn], [atomics.flag],
[atomics.ref], [atomics.types.charntypes], [atomics.types.integral]). -/
def atomicTypedefNames : List String :=
[    "atomic_bool", "atomic_char", "atomic_char16_t",
    "atomic_char32_t", "atomic_char8_t", "atomic_flag",
    "atomic_int", "atomic_int16_t", "atomic_int32_t",
    "atomic_int64_t", "atomic_int8_t", "atomic_int_fast16_t",
    "atomic_int_fast32_t", "atomic_int_fast64_t", "atomic_int_fast8_t",
    "atomic_int_least16_t", "atomic_int_least32_t", "atomic_int_least64_t",
    "atomic_int_least8_t", "atomic_intmax_t", "atomic_intptr_t",
    "atomic_llong", "atomic_long", "atomic_ptrdiff_t",
    "atomic_schar", "atomic_short", "atomic_signed_lock_free",
    "atomic_size_t", "atomic_uchar", "atomic_uint",
    "atomic_uint16_t", "atomic_uint32_t", "atomic_uint64_t",
    "atomic_uint8_t", "atomic_uint_fast16_t", "atomic_uint_fast32_t",
    "atomic_uint_fast64_t", "atomic_uint_fast8_t", "atomic_uint_least16_t",
    "atomic_uint_least32_t", "atomic_uint_least64_t", "atomic_uint_least8_t",
    "atomic_uintmax_t", "atomic_uintptr_t", "atomic_ullong",
    "atomic_ulong", "atomic_unsigned_lock_free", "atomic_ushort",
    "atomic_wchar_t"
]

/-- The non-member functions `atomic_init`, `atomic_is_lock_free`,
`atomic_is_always_lock_free`, the `atomic_*` operations, the waiting and
notifying operations and the fences ([atomics.syn]). -/
def atomicFunctionNames : List String :=
[    "atomic_compare_exchange_strong", "atomic_compare_exchange_strong_explicit", "atomic_compare_exchange_weak",
    "atomic_compare_exchange_weak_explicit", "atomic_exchange", "atomic_exchange_explicit",
    "atomic_fetch_add", "atomic_fetch_add_explicit", "atomic_fetch_and",
    "atomic_fetch_and_explicit", "atomic_fetch_max", "atomic_fetch_max_explicit",
    "atomic_fetch_min", "atomic_fetch_min_explicit", "atomic_fetch_or",
    "atomic_fetch_or_explicit", "atomic_fetch_sub", "atomic_fetch_sub_explicit",
    "atomic_fetch_xor", "atomic_fetch_xor_explicit", "atomic_flag_clear",
    "atomic_flag_clear_explicit", "atomic_flag_notify_all", "atomic_flag_notify_one",
    "atomic_flag_test", "atomic_flag_test_and_set", "atomic_flag_test_and_set_explicit",
    "atomic_flag_test_explicit", "atomic_flag_wait", "atomic_flag_wait_explicit",
    "atomic_load", "atomic_load_explicit", "atomic_notify_all",
    "atomic_notify_one", "atomic_store", "atomic_store_add",
    "atomic_store_add_explicit", "atomic_store_and", "atomic_store_and_explicit",
    "atomic_store_explicit", "atomic_store_max", "atomic_store_max_explicit",
    "atomic_store_min", "atomic_store_min_explicit", "atomic_store_or",
    "atomic_store_or_explicit", "atomic_store_sub", "atomic_store_sub_explicit",
    "atomic_store_xor", "atomic_store_xor_explicit", "atomic_wait",
    "atomic_wait_explicit", "atomic_thread_fence", "atomic_signal_fence", "atomic_init",
    "atomic_is_lock_free", "atomic_is_always_lock_free"]

/-- The names declared in namespace `std` by `<atomic>` ([atomics.syn]):
`memory_order` and its variables, `atomic_flag`, the `atomic` typedefs and
the non-member functions. This is a minimal local copy of what
[atomics.syn] declares; it does not contain `memory_order_consume`. -/
def atomicsSynNames : List String :=
  memoryOrderNames ++ atomicTypedefNames ++ atomicFunctionNames

theorem atomicsSynNames_length : atomicsSynNames.length = 112 := by decide

theorem memoryOrderNames_nodup : memoryOrderNames.Nodup := by decide
theorem atomicTypedefNames_nodup : atomicTypedefNames.Nodup := by decide
theorem atomicFunctionNames_nodup : atomicFunctionNames.Nodup := by decide

theorem not_mem_of_elem_false {a : String} {l : List String} (h : l.elem a = false) : a ∉ l :=
  fun hm => by rw [List.elem_iff.mpr hm] at h; exact Bool.noConfusion h

theorem atomicsSynNames_disjoint : (∀ a ∈ memoryOrderNames, a ∉ atomicTypedefNames ++ atomicFunctionNames) ∧
    (∀ a ∈ atomicTypedefNames, a ∉ atomicFunctionNames) := by
  have h₁ : memoryOrderNames.all
      (fun a => !(atomicTypedefNames.elem a) && !(atomicFunctionNames.elem a)) = true := by decide
  have h₂ : atomicTypedefNames.all (fun a => !(atomicFunctionNames.elem a)) = true := by decide
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h := List.all_eq_true.mp h₁ a ha
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact not_mem_of_elem_false h.1 h1
    · exact not_mem_of_elem_false h.2 h2
  · have h := List.all_eq_true.mp h₂ a ha
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact not_mem_of_elem_false h

theorem atomicsSynNames_nodup : atomicsSynNames.Nodup := by
  have hmt : (memoryOrderNames ++ atomicTypedefNames).Nodup :=
    List.nodup_append.mpr ⟨memoryOrderNames_nodup, atomicTypedefNames_nodup,
      fun a ha b _hab ab => atomicsSynNames_disjoint.1 a ha (ab ▸ List.mem_append.mpr (Or.inl ‹_›))⟩
  rw [show atomicsSynNames = (memoryOrderNames ++ atomicTypedefNames) ++ atomicFunctionNames from rfl]
  refine List.nodup_append.mpr ⟨hmt, atomicFunctionNames_nodup, ?_⟩
  intro a ha b hb
  rcases List.mem_append.mp ha with h1 | h2
  · exact fun ab => atomicsSynNames_disjoint.1 a h1 (ab ▸ List.mem_append.mpr (Or.inr hb))
  · exact fun ab => atomicsSynNames_disjoint.2 a h2 (ab ▸ hb)

/-- The `ATOMIC_..._LOCK_FREE` macros of [atomics.lockfree] and the
`ATOMIC_FLAG_INIT` macro of [atomics.flag], all defined in `<atomic>`. -/
def atomicsMacros : List String :=
  ["ATOMIC_BOOL_LOCK_FREE", "ATOMIC_CHAR_LOCK_FREE", "ATOMIC_CHAR8_T_LOCK_FREE",
    "ATOMIC_CHAR16_T_LOCK_FREE", "ATOMIC_CHAR32_T_LOCK_FREE", "ATOMIC_WCHAR_T_LOCK_FREE",
    "ATOMIC_SHORT_LOCK_FREE", "ATOMIC_INT_LOCK_FREE", "ATOMIC_LONG_LOCK_FREE",
    "ATOMIC_LLONG_LOCK_FREE", "ATOMIC_POINTER_LOCK_FREE", "ATOMIC_FLAG_INIT"]

/-- The synopsis has one alias, thirteen macros and eighty-one using-declarations. -/
theorem stdatomicSynopsis_counts :
    (stdatomicSynopsis.filter (·.isMacro)).length = 13 ∧
    (stdatomicSynopsis.filter (·.isUsingDecl)).length = 81 ∧
    (stdatomicSynopsis.filter (· == .alias)).length = 1 := by decide

theorem stdatomicSynopsis_length : stdatomicSynopsis.length = 95 := by decide

theorem stdatomicSynopsis_nodup : stdatomicSynopsis.Nodup := by decide

def ResolvesToAtomic (e : StdatomicEntry) : Prop := e.globalName ∈ atomicsSynNames.map some

/-- Whether the global name of an entry is declared in `<atomic>`. -/
def entryResolves : StdatomicEntry → Bool
  | .macro n => atomicsSynNames.elem n
  | .usingDecl n => atomicsSynNames.elem n
  | .alias => false

/-- Whether the global name of an entry is one of the macros of `<atomic>`. -/
def entryInMacros : StdatomicEntry → Bool
  | .macro n => atomicsMacros.elem n
  | .usingDecl n => atomicsMacros.elem n
  | .alias => false

theorem entryResolves_iff (e : StdatomicEntry) : entryResolves e = true ↔ ResolvesToAtomic e := by
  cases e <;> simp [entryResolves, ResolvesToAtomic, StdatomicEntry.globalName]

theorem entryInMacros_iff (e : StdatomicEntry) :
    entryInMacros e = true ↔ e.globalName ∈ atomicsMacros.map some := by
  cases e <;> simp [entryInMacros, StdatomicEntry.globalName]

/-- The `_Atomic(T)` macro is the only macro of the synopsis that is not
defined in `<atomic>`. -/
theorem stdatomic_macros_in_atomic : ∀ e ∈ stdatomicSynopsis,
    e.isMacro = true → e.globalName ≠ some "_Atomic" → e.globalName ∈ atomicsMacros.map some := by
  have h : stdatomicSynopsis.all
      (fun e => !e.isMacro || e.globalName == some "_Atomic" || entryInMacros e) = true := by decide
  intro e he hm ha
  have h' := (List.all_eq_true.mp h) e he
  simp only [Bool.or_eq_true] at h'
  simp [hm, ha] at h'
  exact entryInMacros_iff e |>.mp h'

/-- [stdatomic.h.syn]/2: each using-declaration for some name `A` in the
synopsis makes available the same entity as `std::A` declared in `<atomic>`.
Every using-declaration of the synopsis resolves to an entity of `<atomic>`
except `memory_order_consume`, for which `<atomic>` declares no entity in
this draft (the enumeration `memory_order` of [atomics.order]/1 has no
`consume` enumerator). -/
theorem stdatomic_usingDecls_resolve : ∀ e ∈ stdatomicSynopsis,
    e.isUsingDecl = true → e.globalName ≠ some "memory_order_consume" → ResolvesToAtomic e := by
  have h : stdatomicSynopsis.all
      (fun e => !e.isUsingDecl || e.globalName == some "memory_order_consume" ||
        entryResolves e) = true := by decide
  intro e he hu hc
  have h' := (List.all_eq_true.mp h) e he
  simp only [Bool.or_eq_true] at h'
  simp [hu, hc] at h'
  exact entryResolves_iff e |>.mp h'

/-- `memory_order_consume` is not declared in `<atomic>`: the draft's
statement in [stdatomic.h.syn]/2 does not hold for that name. -/
theorem memory_order_consume_not_in_atomic : "memory_order_consume" ∉ atomicsSynNames := by
  simp [atomicsSynNames, memoryOrderNames_eq, atomicTypedefNames, atomicFunctionNames]

/-- All other using-declared names are declared in `<atomic>`. -/
theorem usingDecls_except_consume :
    ∀ e ∈ stdatomicSynopsis.filter (·.isUsingDecl), e.globalName ≠ some "memory_order_consume" →
      e.globalName ∈ atomicsSynNames.map some :=
  fun e he hc => stdatomic_usingDecls_resolve e (List.mem_filter.mp he).1 (List.mem_filter.mp he).2 hc

/-! ## [stdatomic.h.syn]/3: the `intN_t` typedefs -/

/-- The widths `N` for which the synopsis has using-declarations for
`atomic_intN_t` and `atomic_uintN_t`. -/
def intNWidths : List Nat := [8, 16, 32, 64]

/-- The names of the using-declarations for `int$N$_t` and `uint$N$_t`. -/
def intNNames : List String :=
  intNWidths.flatMap fun n => ["atomic_int" ++ toString n ++ "_t", "atomic_uint" ++ toString n ++ "_t"]

/-- All eight of them are in the synopsis. -/
theorem intNNames_memSynopsis : ∀ n ∈ intNNames, .usingDecl n ∈ stdatomicSynopsis := by
  decide

theorem intNNames_length : intNNames.length = 8 := by decide

/-- What the implementation declares in `<atomic>` beyond the fixed part
([stdatomic.h.syn]/3): for each typedef-name, whether it is declared in
[atomics.syn]. -/
structure StdatomicImplementation where
  /-- Whether `std::A` is declared as a typedef-name in `<atomic>`. Only the
  `atomic_intN_t` and `atomic_uintN_t` names may be absent. -/
  declaresTypedef : String → Bool
  /-- Every other name of [atomics.syn] is declared. -/
  complete : ∀ n ∈ atomicsSynNames, n ∉ intNNames → declaresTypedef n = true

/-- [stdatomic.h.syn]/3: each of the using-declarations for `intN_t` and
`uintN_t` is declared if and only if the implementation declares the
corresponding typedef-name in [atomics.syn]. -/
def headerDeclares (I : StdatomicImplementation) (e : StdatomicEntry) : Bool :=
  match e with
  | .usingDecl n => if n ∈ intNNames then I.declaresTypedef n else true
  | _ => true

theorem headerDeclares_intN (I : StdatomicImplementation) (n : String) (hn : n ∈ intNNames) :
    headerDeclares I (.usingDecl n) ↔ I.declaresTypedef n = true := by
  simp [headerDeclares, hn]

theorem headerDeclares_other (I : StdatomicImplementation) (e : StdatomicEntry)
    (h : ∀ n, e = .usingDecl n → n ∉ intNNames) : headerDeclares I e = true := by
  cases e with
  | usingDecl n => simp [headerDeclares, h n rfl]
  | _ => rfl

/-- The declarations `<stdatomic.h>` provides under the implementation `I`. -/
def stdatomicDeclarations (I : StdatomicImplementation) : List StdatomicEntry :=
  stdatomicSynopsis.filter (headerDeclares I)

/-- Every entry that is not an `intN_t`/`uintN_t` using-declaration is
provided by every implementation. -/
theorem stdatomicDeclarations_of_non_intN (I : StdatomicImplementation) (e : StdatomicEntry)
    (he : e ∈ stdatomicSynopsis) (h : ∀ n, e = .usingDecl n → n ∉ intNNames) :
    e ∈ stdatomicDeclarations I :=
  List.mem_filter.mpr ⟨he, headerDeclares_other I e h⟩

/-! ## [stdatomic.h.syn]/4: no other header provides the global names -/

/-- What a standard library header provides: a relation between headers and
synopsis entries, given by the implementation. -/
structure HeaderProvides (α : Type) where
  provides : α → StdatomicEntry → Prop

/-- The `_Atomic` macro and the non-macro global namespace declarations of the
synopsis: everything in the synopsis that declares a global name. -/
def isGlobalDeclaration (e : StdatomicEntry) : Bool := e.globalName.isSome

/-- [stdatomic.h.syn]/4: neither the `_Atomic` macro, nor any of the non-macro
global namespace declarations, are provided by any C++ standard library
header other than `<stdatomic.h>`. -/
def OnlyStdatomicProvides (P : HeaderProvides String) : Prop :=
  ∀ h e, P.provides h e → isGlobalDeclaration e → h = stdatomicHeader

/-- If a header provides any global declaration of the synopsis, it is
`<stdatomic.h>` (or provides nothing else). -/
theorem onlyStdatomicProvides_of_eq (P : HeaderProvides String)
    (h : ∀ h e, P.provides h e → h = stdatomicHeader) : OnlyStdatomicProvides P :=
  fun _ _ hp _ => h _ _ hp

/-! ## [stdatomic.h.syn]/5: recommendation -/

/-- The mechanisms an implementation may use to make accesses atomic
([intro.progress], [atomics.lockfree]). -/
inductive Mechanism where
  | lockFree
  | lock
  deriving Repr, DecidableEq

/-- C and C++ representations of an atomic object of type `T`
([stdatomic.h.syn]/5): the bytes of `_Atomic(T)` and of `std::atomic<T>`
objects, and the mechanism that makes accesses atomic and ordered. -/
structure AtomicRepresentation where
  /-- The object representation of a `_Atomic(T)` object, for a C type name. -/
  cRep : String → List Nat
  /-- The object representation of a `std::atomic<T>` object, for a C++ type name. -/
  cppRep : String → List Nat
  /-- The mechanism (lock, lock-free instructions, ...) used for `_Atomic(T)`
  in C and for `std::atomic<T>` in C++. -/
  cMechanism : String → Mechanism
  cppMechanism : String → Mechanism
  /-- Whether the same object can be accessed as `_Atomic(T)` from C code
  and as `std::atomic<T>` from C++ code. -/
  sameObject : String → Prop

/-- [stdatomic.h.syn]/5 (recommended): implementations should ensure that C
and C++ representations of atomic objects are compatible, so that the same
object can be accessed both as `_Atomic(T)` from C code and as `std::atomic<T>`
from C++ code; the representations should be the same, and the mechanisms
used to ensure atomicity and memory ordering should be compatible. -/
def RepresentationsCompatible (r : AtomicRepresentation) : Prop :=
  ∃ T, r.sameObject T ∧ r.cRep T = r.cppRep T ∧ r.cMechanism T = r.cppMechanism T

/-- A recommendation ([stdatomic.h.syn]/5): a property implementations
*should* have; no diagnostic is required. -/
structure Recommendation where
  /-- The recommended property. -/
  holds : Prop

/-- The recommendation of [stdatomic.h.syn]/5. -/
def representationsCompatibleRecommended : Recommendation :=
  { holds := ∀ (r : AtomicRepresentation), (∃ T, r.sameObject T) → RepresentationsCompatible r }


end CppStd.Threads.Part04
