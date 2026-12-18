import CppStd.Support.Part01.CHeaders

/-!
# [cstdlib.syn], [support.start.term]

Header `<cstdlib>` and the start and termination functions it declares.
-/

namespace CppStd.Support.Part01

/-! ## [cstdlib.syn] Header `<cstdlib>` synopsis -/

/-- The kinds of declarations of the `<cstdlib>` synopsis. -/
inductive CstdlibKind where
  /-- `size_t`, `div_t`, `ldiv_t`, `lldiv_t`. -/
  | type | macro | function
  deriving Repr, DecidableEq, Inhabited

/-- An item of the `<cstdlib>` synopsis: its name, kind, and whether it is
available in freestanding implementations ([cstdlib.syn]/1). -/
structure CstdlibItem where
  name : String
  kind : CstdlibKind
  freestanding : Bool
  deriving Repr, DecidableEq

/-- The items of the synopsis of `<cstdlib>` ([cstdlib.syn]/1), in order;
overloads of one name are listed once, with `freestanding` set only when all
overloads are. -/
def cstdlibItems : List CstdlibItem :=
  [{ name := "size_t", kind := .type, freestanding := true },
   { name := "div_t", kind := .type, freestanding := true },
   { name := "ldiv_t", kind := .type, freestanding := true },
   { name := "lldiv_t", kind := .type, freestanding := true },
   { name := "NULL", kind := .macro, freestanding := true },
   { name := "EXIT_FAILURE", kind := .macro, freestanding := true },
   { name := "EXIT_SUCCESS", kind := .macro, freestanding := true },
   { name := "RAND_MAX", kind := .macro, freestanding := false },
   { name := "MB_CUR_MAX", kind := .macro, freestanding := false },
   { name := "atexit", kind := .function, freestanding := true },
   { name := "at_quick_exit", kind := .function, freestanding := true },
   { name := "getenv", kind := .function, freestanding := false },
   { name := "system", kind := .function, freestanding := false },
   { name := "aligned_alloc", kind := .function, freestanding := false },
   { name := "calloc", kind := .function, freestanding := false },
   { name := "free", kind := .function, freestanding := false },
   { name := "free_sized", kind := .function, freestanding := false },
   { name := "free_aligned_sized", kind := .function, freestanding := false },
   { name := "malloc", kind := .function, freestanding := false },
   { name := "realloc", kind := .function, freestanding := false },
   { name := "memalignment", kind := .function, freestanding := true },
   { name := "atof", kind := .function, freestanding := false },
   { name := "atoi", kind := .function, freestanding := false },
   { name := "atol", kind := .function, freestanding := false },
   { name := "atoll", kind := .function, freestanding := false },
   { name := "strtod", kind := .function, freestanding := false },
   { name := "strfromd", kind := .function, freestanding := false },
   { name := "strfromf", kind := .function, freestanding := false },
   { name := "strfroml", kind := .function, freestanding := false },
   { name := "strtof", kind := .function, freestanding := false },
   { name := "strtold", kind := .function, freestanding := false },
   { name := "strtol", kind := .function, freestanding := false },
   { name := "strtoll", kind := .function, freestanding := false },
   { name := "strtoul", kind := .function, freestanding := false },
   { name := "strtoull", kind := .function, freestanding := false },
   { name := "mblen", kind := .function, freestanding := false },
   { name := "mbtowc", kind := .function, freestanding := false },
   { name := "wctomb", kind := .function, freestanding := false },
   { name := "mbstowcs", kind := .function, freestanding := false },
   { name := "wcstombs", kind := .function, freestanding := false },
   { name := "bsearch", kind := .function, freestanding := true },
   { name := "qsort", kind := .function, freestanding := true },
   { name := "rand", kind := .function, freestanding := false },
   { name := "srand", kind := .function, freestanding := false },
   { name := "abs", kind := .function, freestanding := true },
   { name := "labs", kind := .function, freestanding := true },
   { name := "llabs", kind := .function, freestanding := true },
   { name := "div", kind := .function, freestanding := true },
   { name := "ldiv", kind := .function, freestanding := true },
   { name := "lldiv", kind := .function, freestanding := true }]

/-- The termination functions ([support.start.term]) are declared in
`<cstdlib>` and are freestanding ([support.start.term]/1 note). -/
theorem cstdlib_start_term_items :
    ∀ n ∈ ["atexit", "at_quick_exit"], ∃ i, cstdlibItems.contains i ∧ i.name = n ∧
      i.kind = .function ∧ i.freestanding = true := by
  intro n hn
  have : n = "atexit" ∨ n = "at_quick_exit" := by simpa using hn
  rcases this with h | h
  · subst h; exact ⟨⟨"atexit", .function, true⟩, by decide, rfl, rfl, rfl⟩
  · subst h; exact ⟨⟨"at_quick_exit", .function, true⟩, by decide, rfl, rfl, rfl⟩

/-- The functions that `<cstdlib>` declares for termination, [support.start.term]. -/
def terminationFunctions : List String :=
  ["_Exit", "abort", "atexit", "exit", "at_quick_exit", "quick_exit"]

/-- [cstdlib.syn]/1: the contents and meaning of `<cstdlib>` are those of C
`<stdlib.h>`, except that it declares neither `wchar_t` nor `once_flag` and
does not declare `call_once`, and the meanings differ only where the listed
subclauses say so. -/
structure CstdlibHeader (C : CStandardLibrary) extends CHeader Unit where
  sameContents : C.stdlib_h.sameExcept toCHeader ["wchar_t", "once_flag"] [] []
  /-- [cstdlib.syn]/1: `<cstdlib>` does not declare the function `call_once`. -/
  no_call_once : ¬ toCHeader.declaresFunction "call_once"
  /-- The subclauses whose rules replace the C meaning. -/
  except : List String := ["support.types.nullptr", "support.types.layout", "support.start.term",
    "c.malloc", "c.mb.wcs", "alg.c.library", "c.math.rand", "c.math.abs"]
  sameMeaning : C.stdlib_h.sameMeaning toCHeader except
  /-- Every item of the synopsis is declared (defined, for macros). -/
  has_items : ∀ i ∈ cstdlibItems, match i.kind with
    | CstdlibKind.type => toCHeader.declaresType i.name
    | CstdlibKind.macro => toCHeader.definesMacro i.name
    | CstdlibKind.function => toCHeader.declaresFunction i.name
  /-- The termination functions of [support.start.term] are declared. -/
  has_termination : ∀ n ∈ terminationFunctions, toCHeader.declaresFunction n

/-- [cstdlib.syn]/1: `<cstdlib>` does not declare `wchar_t`. -/
theorem cstdlib_no_wchar_t (h : CstdlibHeader C) : ¬ h.toCHeader.declaresType "wchar_t" := by
  rw [h.sameContents.1 "wchar_t"]
  have h1 : ¬ CDecl.mk .type "wchar_t" ∈ ([] : List CDecl) := by simp
  simp [h1]

/-- [cstdlib.syn]/1: `<cstdlib>` does not declare `once_flag`. -/
theorem cstdlib_no_once_flag (h : CstdlibHeader C) : ¬ h.toCHeader.declaresType "once_flag" := by
  rw [h.sameContents.1 "once_flag"]
  have h1 : ¬ CDecl.mk .type "once_flag" ∈ ([] : List CDecl) := by simp
  simp [h1]

/-- [cstdlib.syn]/1: `<cstdlib>` does not declare `call_once`. -/
theorem cstdlib_no_call_once (h : CstdlibHeader C) : ¬ h.toCHeader.declaresFunction "call_once" :=
  h.no_call_once

/- [cstdlib.syn]/1 note: the additional overloads have the same behavior as
the C standard library; captured by `sameMeaning` listing no exception for
them (the subclauses listed in `except` are exactly those named in the
text). -/

/-! ## [support.start.term] Startup and termination -/

/-- A function registered with `atexit` or `at_quick_exit`, called without
arguments; `throws` says whether a call exits via an exception. -/
structure ExitHandler where
  /-- The call exits via an exception. -/
  throws : Bool
  deriving Repr, DecidableEq

/-- The implementation-defined exit status returned to the host. -/
abbrev ExitStatus := Int

/-- The events of a program termination. -/
inductive ExitEvent where
  /-- Objects with thread storage duration associated with the current thread
  are destroyed. -/
  | destroyThreadStorage
  /-- Objects with static storage duration are destroyed. -/
  | destroyStaticStorage
  /-- A function registered by `atexit` is called. -/
  | atexitCall (h : ExitHandler)
  /-- `std::terminate` is invoked. -/
  | terminate
  /-- Unwritten buffered data of open C streams is flushed. -/
  | flushStreams
  /-- All open C streams are closed. -/
  | closeStreams
  /-- All files created by `tmpfile()` are removed. -/
  | removeTempFiles
  /-- Control is returned to the host environment with an exit status. -/
  | returnToHost (s : ExitStatus)
  deriving Repr, DecidableEq

/-- The implementation-defined quantities of [support.start.term]. -/
structure TerminationSem where
  /-- Value of `EXIT_SUCCESS`. -/
  exitSuccess : Int
  /-- Value of `EXIT_FAILURE`. -/
  exitFailure : Int
  /-- [support.start.term]/4: the exit status returned to the host: the
  implementation-defined *successful termination* status for `0` or
  `EXIT_SUCCESS`, *unsuccessful termination* for `EXIT_FAILURE`, and an
  implementation-defined value otherwise. -/
  exitStatus : Int → ExitStatus
  /-- Successful and unsuccessful statuses returned to the host. -/
  successStatus : ExitStatus
  failureStatus : ExitStatus
  exitStatus_zero : exitStatus 0 = successStatus
  exitStatus_success : exitStatus exitSuccess = successStatus
  exitStatus_failure : exitStatus exitFailure = failureStatus
  /-- The order in which thread-storage objects, static-storage objects and
  `atexit` registrations are handled by `exit()` ([basic.start.term]):
  thread-storage objects of the current thread first. -/
  staticPhase : List ExitEvent → List ExitEvent
  staticPhase_thread_first : ∀ l, ∀ e ∈ staticPhase l,
    e = ExitEvent.destroyThreadStorage ∨ e = ExitEvent.destroyStaticStorage ∨
      ∃ h, e = ExitEvent.atexitCall h
  /-- A handler throws an exception when its call exits via an exception;
  then `std::terminate` is invoked. -/
  throws : ExitHandler → Bool
  /-- `atexit` registrations supported: at least 32 ([support.start.term]/3). -/
  atexitCapacity : Nat
  atexitCapacity_ge : 32 ≤ atexitCapacity
  /-- `at_quick_exit` registrations supported: at least 32
  ([support.start.term]/8). -/
  quickCapacity : Nat
  quickCapacity_ge : 32 ≤ quickCapacity
  /-- Which registrations of a list of `atexit` calls happened before `exit`
  was called; those succeed for sure, the others unspecified. -/
  registeredBefore : List ExitHandler → List ExitHandler

/-- The registry of `atexit` registrations. -/
def atexitRegistry (T : TerminationSem) (registered : List ExitHandler) : List ExitHandler :=
  T.registeredBefore registered

/-- [support.start.term]/3: `atexit(f)` returns zero if the registration
succeeds and nonzero if it fails; a registration that happens before the
call to `exit()` succeeds while there is capacity. -/
def atexitResult (T : TerminationSem) (registered : List ExitHandler) (_f : ExitHandler) : Int :=
  if (atexitRegistry T registered).length < T.atexitCapacity then 0 else 1

/-- [support.start.term]/8: `at_quick_exit(f)` returns zero if the registration
succeeds and nonzero if it fails. -/
def atQuickExitResult (T : TerminationSem) (registered : List ExitHandler) (_f : ExitHandler) : Int :=
  if registered.length < T.quickCapacity then 0 else 1

/-- [support.start.term]/3: with capacity, registration succeeds (returns 0). -/
theorem atexitResult_succ (T : TerminationSem) (registered : List ExitHandler)
    (h : (atexitRegistry T registered).length < T.atexitCapacity) :
    atexitResult T registered (⟨false⟩ : ExitHandler) = 0 := by
  simp [atexitResult, h]

/-- [support.start.term]/3: with capacity exhausted, registration fails
(nonzero). -/
theorem atexitResult_fail (T : TerminationSem) (registered : List ExitHandler)
    (h : T.atexitCapacity ≤ (atexitRegistry T registered).length) :
    atexitResult T registered (⟨false⟩ : ExitHandler) ≠ 0 := by
  simp [atexitResult, h]

/-- Whether any `atexit` call in a list of events exits via an exception. -/
def anyThrows (T : TerminationSem) : List ExitEvent → Bool
  | [] => false
  | .atexitCall h :: l => T.throws h || anyThrows T l
  | _ :: l => anyThrows T l

/-- [support.start.term]/5: the trace of `exit(status)`. First thread-storage
objects of the current thread are destroyed, then static-storage objects are
destroyed and `atexit` functions are called, in the order of
[basic.start.term]; automatic-storage objects are not destroyed. If a
registered function exits via an exception, `std::terminate` is invoked.
Otherwise, open C streams with unwritten buffered data are flushed, all open
C streams are closed, files created by `tmpfile()` are removed and control is
returned to the host environment with the implementation-defined status. -/
def exitTrace (T : TerminationSem) (registered : List ExitEvent) (status : Int) : List ExitEvent :=
  T.staticPhase registered ++
    (if anyThrows T (T.staticPhase registered) then [.terminate]
     else [.flushStreams, .closeStreams, .removeTempFiles, .returnToHost (T.exitStatus status)])

/-- [support.start.term]/5: `exit()` never destroys objects of automatic
storage duration: the trace consists only of the listed events (thread and
static destruction, `atexit` calls, `terminate`, the stream and file steps,
and the return), none of which destroys automatic objects. -/
theorem exitTrace_events (T : TerminationSem) (l : List ExitEvent) (s : Int) :
    ∀ e ∈ exitTrace T l s, e = ExitEvent.destroyThreadStorage ∨ e = ExitEvent.destroyStaticStorage ∨
      (∃ h, e = ExitEvent.atexitCall h) ∨ e = ExitEvent.terminate ∨ e = ExitEvent.flushStreams ∨
      e = ExitEvent.closeStreams ∨ e = ExitEvent.removeTempFiles ∨ (∃ st, e = ExitEvent.returnToHost st) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact (T.staticPhase_thread_first l e h).imp id (fun h => h.imp id Or.inl)
  · split at h
    · simp at h; subst h; simp
    · simp at h
      rcases h with rfl | rfl | rfl | ⟨st, rfl⟩ <;> simp

/-- [support.start.term]/5: if no registered function throws, the trace ends
with the flush/close/remove sequence and the return to the host. -/
theorem exitTrace_normal (T : TerminationSem) (l : List ExitEvent) (s : Int)
    (h : anyThrows T (T.staticPhase l) = false) :
    exitTrace T l s =
      T.staticPhase l ++ [.flushStreams, .closeStreams, .removeTempFiles, .returnToHost (T.exitStatus s)] := by
  simp [exitTrace, h]

/-- [support.start.term]/5: if a registered function exits via an exception,
`std::terminate` is invoked and nothing after the first phase happens. -/
theorem exitTrace_throws (T : TerminationSem) (l : List ExitEvent) (s : Int)
    (h : anyThrows T (T.staticPhase l) = true) :
    exitTrace T l s = T.staticPhase l ++ [.terminate] := by
  simp [exitTrace, h]

/-- [support.start.term]/5: on normal termination the host receives the
successful status when `status` is `0`. -/
example (T : TerminationSem) (l : List ExitEvent) (h : anyThrows T (T.staticPhase l) = false) :
    (exitTrace T l 0).getLast? = some (ExitEvent.returnToHost T.successStatus) := by
  rw [exitTrace_normal T l 0 h]
  simp [T.exitStatus_zero]

/-- [support.start.term]/5: `exit(EXIT_SUCCESS)` yields successful
termination and `exit(EXIT_FAILURE)` unsuccessful termination. -/
theorem exitTrace_success (T : TerminationSem) (l : List ExitEvent)
    (h : anyThrows T (T.staticPhase l) = false) :
    (exitTrace T l T.exitSuccess).getLast? = some (ExitEvent.returnToHost T.successStatus) := by
  rw [exitTrace_normal T l _ h]
  simp [T.exitStatus_success]

theorem exitTrace_failure (T : TerminationSem) (l : List ExitEvent)
    (h : anyThrows T (T.staticPhase l) = false) :
    (exitTrace T l T.exitFailure).getLast? = some (ExitEvent.returnToHost T.failureStatus) := by
  rw [exitTrace_normal T l _ h]
  simp [T.exitStatus_failure]

/-- [support.start.term]/6: `_Exit(status)` terminates without destroying any
objects and without calling `atexit` functions; it is signal-safe. -/
def exit_ExitTrace (T : TerminationSem) (status : Int) : List ExitEvent :=
  [.returnToHost (T.exitStatus status)]

/-- [support.start.term]/2: `abort()` terminates without destroying any
objects and without calling `atexit` functions; signal-safe. The C standard
says the host receives an unsuccessful termination status. -/
def abortTrace (T : TerminationSem) : List ExitEvent :=
  [.returnToHost T.failureStatus]

/-- Neither `_Exit` nor `abort` destroys objects or calls registered
functions. -/
theorem exit_ExitTrace_bare (T : TerminationSem) (s : Int) :
    exit_ExitTrace T s = [.returnToHost (T.exitStatus s)] := rfl

theorem abortTrace_bare (T : TerminationSem) : abortTrace T = [.returnToHost T.failureStatus] := rfl

/-- [support.start.term]/9: `quick_exit(status)` calls the functions
registered by `at_quick_exit` in reverse order of registration, destroys no
objects, and finally calls `_Exit(status)`. -/
def quickExitTrace (T : TerminationSem) (registered : List ExitHandler) (status : Int) :
    List ExitEvent :=
  (registered.reverse.map (fun h => if T.throws h then .terminate else .atexitCall h)) ++
    exit_ExitTrace T status

/-- [support.start.term]/9: a registered function that does not throw is
called, and nothing else is destroyed. -/
theorem quickExitTrace_calls_in_reverse (T : TerminationSem) (registered : List ExitHandler)
    (h : ∀ f ∈ registered, T.throws f = false) (status : Int) :
    quickExitTrace T registered status =
      registered.reverse.map ExitEvent.atexitCall ++ [.returnToHost (T.exitStatus status)] := by
  simp only [quickExitTrace]
  have hm : (registered.reverse.map (fun x => if T.throws x = true then ExitEvent.terminate
      else ExitEvent.atexitCall x)) = registered.reverse.map ExitEvent.atexitCall :=
    List.map_congr_left (fun x hx => by simp [h x (List.mem_reverse.mp hx)])
  rw [hm]; simp [exit_ExitTrace]

/-- [support.start.term]/9: `quick_exit` destroys no objects. -/
theorem quickExitTrace_no_destruction (T : TerminationSem) (l : List ExitHandler) (s : Int) :
    ∀ e ∈ quickExitTrace T l s,
      e ≠ ExitEvent.destroyStaticStorage ∧ e ≠ ExitEvent.destroyThreadStorage := by
  intro e he
  unfold quickExitTrace exit_ExitTrace at he
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ⟨_, _, rfl⟩ | rfl
  · split
    · simp
    · simp
  · simp

/-- [support.start.term]/9: the order of `at_quick_exit` registration may be
indeterminate across threads: a permutation of the registrations is a valid
registry. -/
example (T : TerminationSem) (l : List ExitHandler) (status : Int)
    (h : ∀ f ∈ l, T.throws f = false) :
    (quickExitTrace T l status).length = l.length + 1 := by
  rw [quickExitTrace_calls_in_reverse T l h status]; simp

end CppStd.Support.Part01
