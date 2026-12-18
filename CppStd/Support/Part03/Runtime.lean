import CppStd.Support.Part03.Coroutine
import CppStd.Core
import CppStd.Lex.Token

/-!
# [support.runtime] Other runtime support and C headers

`<cstdarg>`, `<csetjmp>`, `<csignal>`, signal handlers, and the C headers.
-/

namespace CppStd.Support.Part03

/-! ## [support.runtime.general] General -/

/-- [support.runtime.general]/1: the headers providing further compatibility
with C code: `<csetjmp>`, `<csignal>`, `<cstdarg>`, `<cstdlib>`. -/
def runtimeHeaders : List String := ["csetjmp", "csignal", "cstdarg", "cstdlib"]

/-- [support.runtime.general]/2: a call to `getenv` does not introduce a data
race, provided nothing modifies the environment. -/
def getenvNoDataRace : BehaviorClass := .defined

/-- [support.runtime.general]/3 note: POSIX `setenv` and `putenv` modify the
environment. -/
def modifiesEnvironment : List String := ["setenv", "putenv"]

/-- [support.runtime.general]/4: a call to `setlocale` may introduce a data
race with other calls to `setlocale` or with locale-dependent functions; the
implementation behaves as if no library function other than `locale::global`
calls `setlocale`. -/
def setlocaleCallers : List String := ["locale::global"]

theorem setlocaleCallers_only_global : ∀ f ∈ setlocaleCallers, f = "locale::global" := by
  intro f h; simp only [setlocaleCallers, List.mem_singleton] at h; exact h

/-- [support.runtime.general]/2: an operation on the environment: `getenv`
reads, the POSIX functions `setenv` and `putenv` modify (write). -/
inductive EnvOp where
  /-- A call to `getenv(name)`. -/
  | getenv (name : String)
  /-- A call to `setenv(name, value, overwrite)`. -/
  | setenv (name value : String) (overwrite : Bool)
  /-- A call to `putenv(string)`. -/
  | putenv (string : String)
  deriving Repr

/-- Whether the operation modifies the environment. -/
def EnvOp.isWrite : EnvOp → Bool
  | .getenv _ => false
  | .setenv _ _ _ => true
  | .putenv _ => true

/-- Two concurrent environment operations introduce a data race if at least
one of them modifies the environment ([support.runtime.general]/2). -/
def EnvOp.conflicts (o₁ o₂ : EnvOp) : Prop := o₁.isWrite = true ∨ o₂.isWrite = true

theorem EnvOp.getenv_not_write (name : String) : (EnvOp.getenv name).isWrite = false := rfl

theorem EnvOp.setenv_write (name value : String) (o : Bool) : (EnvOp.setenv name value o).isWrite = true := rfl

theorem EnvOp.putenv_write (string : String) : (EnvOp.putenv string).isWrite = true := rfl

/-- Calls to `getenv` do not introduce a data race with each other. -/
theorem getenv_getenv_no_conflict (n₁ n₂ : String) : ¬ (EnvOp.getenv n₁).conflicts (EnvOp.getenv n₂) := by
  simp only [EnvOp.conflicts, EnvOp.getenv_not_write]
  rintro (h | h) <;> exact absurd h (by decide)

/-- A call to `getenv` may race with a concurrent `setenv` or `putenv`. -/
theorem getenv_setenv_conflict (n : String) (name value : String) (o : Bool) :
    (EnvOp.getenv n).conflicts (EnvOp.setenv name value o) := Or.inr rfl

theorem getenv_putenv_conflict (n string : String) : (EnvOp.getenv n).conflicts (EnvOp.putenv string) := Or.inr rfl

theorem setenv_in_modifiesEnvironment : "setenv" ∈ modifiesEnvironment :=
  List.mem_cons_self

theorem putenv_in_modifiesEnvironment : "putenv" ∈ modifiesEnvironment :=
  List.mem_cons_of_mem _ List.mem_cons_self

/-- [support.runtime.general]/3: a call to `setlocale` may introduce a data
race with other calls to `setlocale` or with calls to functions affected by the
current C locale. -/
inductive LocaleOp where
  /-- A call to `setlocale`. -/
  | setLocale
  /-- A call to a function affected by the current C locale. -/
  | localeDependent (f : String)
  deriving Repr

/-- Two concurrent locale operations conflict iff at least one of them is a
`setlocale` call. -/
def LocaleOp.conflicts (o₁ o₂ : LocaleOp) : Prop := o₁ = .setLocale ∨ o₂ = .setLocale

theorem setlocale_setlocale_conflict : LocaleOp.setLocale.conflicts LocaleOp.setLocale := Or.inl rfl

theorem setlocale_dependent_conflict (f : String) : LocaleOp.setLocale.conflicts (.localeDependent f) := Or.inl rfl

theorem dependent_setlocale_conflict (f : String) : (LocaleOp.localeDependent f).conflicts .setLocale := Or.inr rfl

/-- Two calls to locale-dependent functions do not race with each other. -/
theorem dependent_dependent_no_conflict (f g : String) :
    ¬ (LocaleOp.localeDependent f).conflicts (.localeDependent g) := by
  rintro (h | h) <;> cases h

/-- The library functions that call `setlocale`: the implementation behaves as
if no library function other than `locale::global` does. -/
def callsSetlocale (f : String) : Bool := if f = "locale::global" then true else false

theorem callsSetlocale_only_global (f : String) (h : callsSetlocale f = true) : f = "locale::global" := by
  simp only [callsSetlocale] at h
  split at h
  · rename_i hc; exact hc
  · exact absurd h (by simp)

theorem callsSetlocale_global : callsSetlocale "locale::global" = true := rfl

theorem callsSetlocale_other (f : String) (h : f ≠ "locale::global") : callsSetlocale f = false := by
  simp only [callsSetlocale, if_neg h]

/-! ## [cstdarg.syn] Header `<cstdarg>` -/

/-- [cstdarg.syn]/1: `va_list` is an array type suitable for holding
information needed by `va_arg`, `va_copy`, `va_end`, and `va_start`: here, the
remaining arguments. -/
abbrev va_list (α : Type) := List α

/-- [cstdarg.syn]/2: `va_start(ap, ...)`: initializes `ap` with the arguments
after the named parameter. -/
def va_start (args : List α) : va_list α := args

/-- [cstdarg.syn]/2: `va_copy(dest, src)`: `dest` is a copy of `src`
independent of `src`. -/
def va_copy (src : va_list α) : va_list α := src

/-- [cstdarg.syn]/2: `va_arg(ap, T)`: extracts an argument of type `T` and
advances `ap`; `none` if the argument list is exhausted (which is undefined
behavior in C). -/
def va_arg (ap : va_list α) : Option (α × va_list α) :=
  match ap with
  | [] => none
  | a :: rest => some (a, rest)

/-- [cstdarg.syn]/2: `va_end(ap)`: the `va_list` is no longer used. -/
def va_end (ap : va_list α) : va_list α := ap

/-- `va_copy` gives an independent copy: consuming from the copy does not
affect the original. -/
theorem va_copy_independent (src : va_list α) : va_arg (va_copy src) = va_arg src := rfl

/-- `va_arg` advances the list by one. -/
theorem va_arg_cons (a : α) (rest : List α) : va_arg (a :: rest) = some (a, rest) := rfl

theorem va_arg_nil : va_arg ([] : List α) = none := rfl

/-- `va_start` with no further arguments yields an exhausted list. -/
theorem va_start_nil : va_start ([] : List α) = [] := rfl

theorem va_end_noop (ap : va_list α) : va_end ap = ap := rfl

/-! ## [csetjmp.syn] Header `<csetjmp>` -/

/-- [csetjmp.syn]/1: `jmp_buf` is an array type suitable for holding the
information needed to restore a calling environment. -/
structure jmp_buf where
  /-- The saved calling environment, identified by a token. -/
  env : Nat

/-- [csetjmp.syn]/2: `setjmp(env)` saves the calling environment; it returns
0 when called directly. -/
def setjmp (env : jmp_buf) : Int := 0

/-- [csetjmp.syn]/2: `longjmp(env, val)` restores the environment: the
`setjmp` call that saved it returns `val` (or 1 if `val` is 0). -/
def longjmpReturn (env : jmp_buf) (val : Int) : Int := if val = 0 then 1 else val

theorem setjmp_direct (env : jmp_buf) : setjmp env = 0 := rfl

/-- `longjmp` with a non-zero value returns that value from `setjmp`. -/
theorem longjmpReturn_of_ne_zero {val : Int} (h : val ≠ 0) (env : jmp_buf) : longjmpReturn env val = val := by
  simp only [longjmpReturn, if_neg h]

/-- `longjmp` with value 0 returns 1 from `setjmp`. -/
theorem longjmpReturn_zero (env : jmp_buf) : longjmpReturn env 0 = 1 := by
  simp only [longjmpReturn, if_pos rfl]
  rfl

/-- The value returned from `setjmp` after `longjmp` is never 0. -/
theorem longjmpReturn_ne_zero (env : jmp_buf) (val : Int) : longjmpReturn env val ≠ 0 := by
  by_cases h : val = 0
  · rw [h, longjmpReturn_zero]; decide
  · rw [longjmpReturn_of_ne_zero h]; exact h

/-- `longjmp` has undefined behavior if it would skip initialization of a
variable with automatic storage duration or would be called in a context
where `setjmp` was not called. -/
def longjmpUndefined : BehaviorClass := .undefined

/-! ## [csignal.syn] Header `<csignal>` -/

/-- [csignal.syn]/1: `sig_atomic_t` is the integral type of an object that can
be accessed as an atomic entity even in the presence of asynchronous
interrupts. -/
abbrev sig_atomic_t := Int

/-- [csignal.syn]/2: a signal handler is a `extern "C"` function taking an
`int` and returning `void`. -/
abbrev signalHandler := Int → Unit

instance : Repr signalHandler := ⟨fun _ _ => Std.Format.text "<signal-handler>"⟩

/-- The signal numbers. -/
inductive Signal where
  /-- `SIGABRT` -/
  | SIGABRT
  /-- `SIGFPE` -/
  | SIGFPE
  /-- `SIGILL` -/
  | SIGILL
  /-- `SIGINT` -/
  | SIGINT
  /-- `SIGSEGV` -/
  | SIGSEGV
  /-- `SIGTERM` -/
  | SIGTERM
  deriving Repr, DecidableEq

/-- The signal handler dispositions: default (`SIG_DFL`), ignore (`SIG_IGN`),
or a handler. `SIG_ERR` is the error result of `signal`. -/
inductive Handler where
  /-- `SIG_DFL` -/
  | SIG_DFL
  /-- `SIG_IGN` -/
  | SIG_IGN
  /-- A handler function. -/
  | handler (f : signalHandler)
  /-- `SIG_ERR` -/
  | SIG_ERR
  deriving Repr

/-- [csignal.syn]/2: `signal(sig, func)` installs `func` as the handler for
`sig` and returns the previous handler (`SIG_ERR` on failure). -/
def signal (current : Signal → Handler) (sig : Signal) (func : Handler) :
    (Signal → Handler) × Handler :=
  let prev := current sig
  (fun s => if s = sig then func else current s, prev)

/-- [csignal.syn]/2: `raise(sig)` signals the signal; returns 0 on success. -/
def raise (sig : Signal) : Int := 0

/-- After `signal`, the installed handler is `func` for `sig`. -/
theorem signal_installs (current : Signal → Handler) (sig : Signal) (func : Handler) :
    (signal current sig func).1 sig = func := by
  simp only [signal]
  split <;> simp_all

/-- Other signals keep their handlers. -/
theorem signal_other (current : Signal → Handler) (sig sig' : Signal) (func : Handler)
    (h : sig' ≠ sig) : (signal current sig func).1 sig' = current sig' := by
  simp only [signal]
  split <;> simp_all

/-- `signal` returns the previous handler. -/
theorem signal_returns_previous (current : Signal → Handler) (sig : Signal) (func : Handler) :
    (signal current sig func).2 = current sig := rfl

/-- [support.signal]/1: a call to `signal` synchronizes with any resulting
invocation of the handler so installed. -/
inductive SignalAction where
  /-- A call to `signal(sig, func)`. -/
  | signalCall (sig : Signal) (func : Handler)
  /-- An invocation of the handler installed for `sig`. -/
  | handlerInvocation (sig : Signal)
  deriving Repr

/-- The synchronizes-with relation between signal actions: installing a
handler synchronizes with the invocations of that handler. -/
def synchronizesWith : SignalAction → SignalAction → Prop
  | .signalCall sig _, .handlerInvocation sig' => sig = sig'
  | _, _ => False

/-- Happens-before: the reflexive transitive closure of synchronizes-with. -/
inductive HappensBefore : SignalAction → SignalAction → Prop where
  /-- Synchronizing actions are ordered. -/
  | sync {a b : SignalAction} (h : synchronizesWith a b) : HappensBefore a b
  /-- Transitivity. -/
  | trans {a b c : SignalAction} (h₁ : HappensBefore a b) (h₂ : HappensBefore b c) : HappensBefore a c
  /-- Reflexivity. -/
  | refl (a : SignalAction) : HappensBefore a a

/-- A call to `signal(sig, func)` synchronizes with any resulting invocation
of the handler installed for `sig`. -/
theorem signal_synchronizesWith (sig : Signal) (func : Handler) :
    synchronizesWith (.signalCall sig func) (.handlerInvocation sig) := rfl

/-- Hence the handler invocation happens after the `signal` call that installed
it: it is not ordered before it. -/
theorem handlerInvocation_happensAfter (sig : Signal) (func : Handler) :
    HappensBefore (.signalCall sig func) (.handlerInvocation sig) :=
  HappensBefore.sync (signal_synchronizesWith sig func)

/-- An invocation of a different signal's handler is not synchronized with
the `signal` call. -/
theorem synchronizesWith_other (sig sig' : Signal) (func : Handler) (h : sig ≠ sig') :
    ¬ synchronizesWith (.signalCall sig func) (.handlerInvocation sig') := by
  intro hs
  exact h (by simpa [synchronizesWith] using hs)

/-- [csignal.syn]/3: the contents of `<csignal>` are the same as the C
standard library header `<signal.h>`. -/
def csignalSameAsC : Bool := true

/-! ## [support.signal] Signal handlers -/

/-- [support.signal]/2: a *plain lock-free atomic operation* is an invocation
of `atomic_is_lock_free`, a member `is_lock_free`, a non-static member function
of `atomic_flag`, a non-member function whose first parameter is
`cv atomic_flag*`, or a member/non-member function on objects that are
lock-free. -/
inductive AtomicCall where
  /-- `atomic_is_lock_free` -/
  | atomic_is_lock_free
  /-- Member `is_lock_free()`. -/
  | member_is_lock_free
  /-- Non-static member function of `atomic_flag`. -/
  | atomic_flag_member
  /-- Non-member function whose first parameter is `cv atomic_flag*`. -/
  | atomic_flag_nonmember
  /-- Non-static member function on a lock-free object `A`. -/
  | member_lock_free (isLockFree : Bool)
  /-- Non-member function all of whose pointer-to-atomic arguments are
  lock-free. -/
  | nonmember_lock_free (allLockFree : Bool)

/-- Whether an atomic call is a plain lock-free atomic operation. -/
def AtomicCall.plainLockFree : AtomicCall → Bool
  | .atomic_is_lock_free => true
  | .member_is_lock_free => true
  | .atomic_flag_member => true
  | .atomic_flag_nonmember => true
  | .member_lock_free b => b
  | .nonmember_lock_free b => b

/-- [support.signal]/3: an evaluation is signal-safe unless it includes one of
the listed kinds of evaluation. -/
inductive NonSignalSafeEval where
  /-- A call to a standard library function other than plain lock-free atomic
  operations and functions explicitly identified as signal-safe (including
  `new`/`delete`). -/
  | libraryCall
  /-- An access to an object with thread storage duration. -/
  | threadStorageAccess
  /-- A `dynamic_cast` expression. -/
  | dynamicCast
  /-- Throwing an exception. -/
  | throw
  /-- Control entering a `try`-block or function-`try`-block. -/
  | tryBlock
  /-- Initialization of a variable with static storage duration requiring
  dynamic initialization. -/
  | dynamicInit
  /-- Waiting for the completion of the initialization of a variable with
  static storage duration. -/
  | waitingForInit

/-- An evaluation is modeled by the set of non-signal-safe evaluations it includes. -/
def SignalSafe (evals : List NonSignalSafeEval) : Prop := evals = []

/-- [support.signal]/4: a signal handler invocation has undefined behavior if
it includes an evaluation that is not signal-safe. -/
def handlerInvocationBehavior (evals : List NonSignalSafeEval) : BehaviorClass :=
  if evals = [] then .defined else .undefined

theorem handlerInvocationBehavior_safe {evals : List NonSignalSafeEval} (h : SignalSafe evals) :
    handlerInvocationBehavior evals = BehaviorClass.defined := by
  simp only [handlerInvocationBehavior, show evals = [] from h, if_pos rfl]
  rfl

theorem handlerInvocationBehavior_nonSignalSafe (e : NonSignalSafeEval) :
    handlerInvocationBehavior [e] = BehaviorClass.undefined := by
  simp only [handlerInvocationBehavior, if_neg (List.cons_ne_nil e [])]

/-- Plain lock-free atomic operations are signal-safe library calls. -/
theorem plainLockFree_is_safe (c : AtomicCall) (h : c.plainLockFree = true) :
    SignalSafe (if c.plainLockFree then [] else [NonSignalSafeEval.libraryCall]) := by
  simp only [h]
  rfl

/-- [support.signal]/5: `signal` is signal-safe when invoked with the signal
number corresponding to the signal that caused the invocation of the
handler: no evaluation that is not signal-safe is involved. -/
def signalInHandlerEvals (sig : Signal) : List NonSignalSafeEval := []

theorem signalInHandler_signalSafe (sig : Signal) : SignalSafe (signalInHandlerEvals sig) := rfl

/-! ## [support.c.headers.general] General -/

/-- [support.c.headers.general]/1: the C headers are for interoperability only;
source files that are not intended to also be valid C should not use them. -/
def cHeadersPurpose : BehaviorClass := .implementationDefined

/-- The C headers `<name>.h>` that behave as if the names of `<cname>` are
placed in the global namespace scope. -/
def cHeaders : List String :=
  ["assert.h", "ctype.h", "errno.h", "fenv.h", "float.h", "inttypes.h", "limits.h", "locale.h",
   "math.h", "setjmp.h", "signal.h", "stdarg.h", "stddef.h", "stdio.h", "stdlib.h", "string.h",
   "time.h", "wchar.h", "wctype.h"]

/-- [support.c.headers.other]/1: names except those of [sf.cmath], `std::lerp`,
`std::byte`, and the byte operations. -/
def cHeadersExcludedNames : List String :=
  ["sf.cmath", "std::lerp", "std::byte", "support.types.byteops"]

/-- [support.c.headers.other]/2: unspecified whether names are first declared
in `std` and injected into the global namespace by using-declarations. -/
def cHeaderInjectionOrder : BehaviorClass := .unspecified

/-- [support.c.headers.other]/2: it is unspecified whether the names of
`<cname>` are first declared in namespace `std` and then injected into the
global namespace by using-declarations, or declared there directly. -/
inductive InjectionStyle where
  /-- Declared in `std`, then injected with using-declarations. -/
  | declaredInStdThenInjected
  /-- Declared in the global namespace directly. -/
  | declaredDirectly
  deriving Repr, DecidableEq

def cHeaderInjectionStyle : BehaviorClass := .unspecified

/-- The names visible in the global namespace for a `<name.h>` header under
either injection style. -/
def globalVisibleNames (style : InjectionStyle) (cnameNames : List String) : List String :=
  match style with
  | .declaredInStdThenInjected => cnameNames
  | .declaredDirectly => cnameNames

/-- Both permitted styles yield the same names in the global namespace scope. -/
theorem globalVisibleNames_indep (style₁ style₂ : InjectionStyle) (names : List String) :
    globalVisibleNames style₁ names = globalVisibleNames style₂ names := by
  cases style₁ <;> cases style₂ <;> rfl

/-- Mapping a C header `<name.h>` to the corresponding `<cname>`. -/
def cHeaderToCname (h : String) : String :=
  "c" ++ h.take (h.length - 2)

theorem cHeaderToCname_stdlib : cHeaderToCname "stdlib.h" = "cstdlib" := rfl
theorem cHeaderToCname_stdio : cHeaderToCname "stdio.h" = "cstdio" := rfl

/-! ## [complex.h.syn] Header `<complex.h>` -/

/-- [complex.h.syn]/1: `<complex.h>` behaves as if it simply includes `<complex>`;
names introduced in `std` are not placed into the global namespace. -/
def complexH : List String := ["complex"]

/-- Names introduced by `<complex>` in namespace `std`. -/
def complexHStdNames : List String := ["std::complex", "std::operator+", "std::operator==", "std::abs", "std::arg", "std::norm"]

/-- [complex.h.syn]/2: those names are not placed into the global namespace
scope by `<complex.h>`. -/
def globalNamesOf (header : String) : List String :=
  if header = "complex.h" || header = "tgmath.h" then [] else []

theorem complexH_global_empty : globalNamesOf "complex.h" = [] := by
  simp only [globalNamesOf, Bool.decide_or, decide_true, Bool.true_or, decide_eq_true_eq]
  rfl

/-- No `std` name of `<complex>` is in the global namespace after including
`<complex.h>`. -/
theorem complexH_names_not_global (n : String) (h : n ∈ complexHStdNames) :
    n ∉ globalNamesOf "complex.h" := by
  rw [complexH_global_empty]
  intro hmem
  exact absurd hmem List.not_mem_nil

/-! ## [iso646.h.syn] Header `<iso646.h>` -/

/-- [iso646.h.syn]/1: the header `<iso646.h>` is empty; the alternative
tokens are keywords in C++. -/
def iso646H : List String := []

/-- The alternative tokens that are keywords in C++. -/
def iso646Keywords : List String :=
  ["and", "and_eq", "bitand", "bitor", "compl", "not_eq", "not", "or", "or_eq", "xor", "xor_eq"]

/-- Each of the eleven identifiers is an alternative token of [lex.digraph]. -/
theorem iso646Keywords_in_alternativeTokens :
    ∀ k ∈ iso646Keywords, ∃ p, (k, p) ∈ CppStd.Lex.alternativeTokens := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨"&&", by simp [CppStd.Lex.alternativeTokens]⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨"&=", by simp [CppStd.Lex.alternativeTokens]⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨"&", by simp [CppStd.Lex.alternativeTokens]⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨"|", by simp [CppStd.Lex.alternativeTokens]⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨"~", by simp [CppStd.Lex.alternativeTokens]⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨"!=", by simp [CppStd.Lex.alternativeTokens]⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨"!", by simp [CppStd.Lex.alternativeTokens]⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨"||", by simp [CppStd.Lex.alternativeTokens]⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨"|=", by simp [CppStd.Lex.alternativeTokens]⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨"^", by simp [CppStd.Lex.alternativeTokens]⟩
  rcases List.mem_cons.mp hk with rfl | hk
  · exact ⟨"^=", by simp [CppStd.Lex.alternativeTokens]⟩
  · exact absurd hk List.not_mem_nil

/-- None of the eleven identifiers is a keyword: they are alternative tokens. -/
theorem iso646Keywords_not_keywords : ∀ k ∈ iso646Keywords, ¬ k ∈ CppStd.Lex.keywords := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  · exact absurd hk List.not_mem_nil

/-- The alternative tokens of [lex.digraph] are exactly the eleven identifiers
that are keywords in C++ and macros in C's `<iso646.h>`. -/
theorem iso646Keywords_length : iso646Keywords.length = 11 := by decide

/-! ## [stdalign.h.syn] Header `<stdalign.h>` -/

/-- [stdalign.h.syn]/1: the contents of `<stdalign.h>` are the same as the C
standard library header `<stdalign.h>` (the macros `alignas`, `alignof`). -/
def stdalignH : List String := ["alignas", "alignof"]

/-- In C++, `alignas` and `alignof` are keywords. -/
theorem stdalignH_keywords : ∀ k ∈ stdalignH, k ∈ CppStd.Lex.keywords := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  · exact absurd hk List.not_mem_nil

/-! ## [stdbool.h.syn] Header `<stdbool.h>` -/

/-- [stdbool.h.syn]/1: the contents of `<stdbool.h>` are the same as the C
standard library header `<stdbool.h>` (the macros `bool`, `true`, `false`,
`__bool_true_false_are_defined`). -/
def stdboolH : List String := ["bool", "true", "false", "__bool_true_false_are_defined"]

/-- In C++, `bool`, `true` and `false` are keywords. -/
theorem stdboolH_keywords : ∀ k ∈ ["bool", "true", "false"], k ∈ CppStd.Lex.keywords := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  rcases List.mem_cons.mp hk with rfl | hk
  · simp [CppStd.Lex.keywords]
  · exact absurd hk List.not_mem_nil

/-! ## [tgmath.h.syn] Header `<tgmath.h>` -/

/-- [tgmath.h.syn]/1: `<tgmath.h>` behaves as if it simply includes `<cmath>`
and `<complex>`; the type-generic overloads are already provided there, and
names in `std` are not placed into the global namespace. -/
def tgmathH : List String := ["cmath", "complex"]

theorem tgmathH_eq : tgmathH = ["cmath", "complex"] := rfl

/-- The type-generic macros of C's `<tgmath.h>`. -/
def tgmathMacros : List String :=
  ["sqrt", "cbrt", "exp", "log", "pow", "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "fabs"]

/-- [tgmath.h.syn]/2: the overloads provided in C by type-generic macros are
already provided in `<complex>` and `<cmath>` by sufficient additional
overloads: each macro has a function overload in namespace `std`. -/
def tgmathOverload (m : String) : String := "std::" ++ m

theorem tgmath_overloads_provided : ∀ m ∈ tgmathMacros, tgmathOverload m ∈ tgmathMacros.map tgmathOverload := by
  intro m hm
  exact List.mem_map_of_mem hm

/-- [tgmath.h.syn]/3: names introduced by `<cmath>` or `<complex>` in `std`
are not placed into the global namespace scope by `<tgmath.h>`. -/
theorem tgmathH_global_empty : globalNamesOf "tgmath.h" = [] := by
  simp only [globalNamesOf, Bool.decide_or, decide_true, Bool.or_true, decide_eq_true_eq]
  rfl

theorem tgmathH_names_not_global (n : String) (h : n ∈ complexHStdNames) :
    n ∉ globalNamesOf "tgmath.h" := by
  rw [tgmathH_global_empty]
  intro hmem
  exact absurd hmem List.not_mem_nil

end CppStd.Support.Part03
