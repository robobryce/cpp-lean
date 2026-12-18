import CppStd.Core

/-!
# Local vocabulary for the Concurrency support library

Shared definitions used throughout `CppStd.Threads.Part01`: execution agents,
outcomes with exceptions ([thread.req.exception]), implementation-defined
native handles ([thread.req.native]) and type-trait oracles that the
constructor constraints of [thread.thread.constr] and [thread.jthread.cons]
refer to.
-/

namespace CppStd.Threads.Part01

/-! ## Execution agents ([thread.req.lockable.general]/1) -/

/-- Kinds of execution agent: threads, and the other kinds "such as processes
or thread-pool tasks" that implementations or users can introduce. -/
inductive AgentKind where
  | thread
  | process
  | poolTask
  /-- Any other kind of agent. -/
  | other (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- [thread.req.lockable.general]/1: an execution agent is an entity such as a
thread that may perform work in parallel with other execution agents. An
agent is identified by its kind and a number unique among agents of that
kind. -/
structure Agent where
  kind : AgentKind
  number : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [thread.req.lockable.general]/1: two distinct execution agents may perform
work in parallel with each other. -/
def Parallel (a b : Agent) : Prop := a ≠ b

/-- [thread.req.lockable.general]/1: "the calling agent is determined by
context"; this is the agent that contains a call. It is a parameter of every
operation below. -/
abbrev CallingAgent := Agent

/-! ## Exceptions ([thread.req.exception]) -/

/-- Error condition values (`std::errc` enumerators, [system_error.errc])
that the functions of this Clause report. Only the ones named in this unit
are listed; the full enumeration is owned by [system_error.errc]. -/
inductive ErrCondition where
  | operation_not_permitted
  | resource_unavailable_try_again
  | resource_deadlock_would_occur
  | no_such_process
  | invalid_argument
  /-- Any other `std::errc` value, by name. -/
  | other (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- Exceptions thrown by the components of this Clause. -/
inductive Exception where
  /-- `std::bad_alloc` ([bad.alloc]); failure to allocate storage is reported
  as described in [res.on.exception.handling] and [thread.req.exception]/1. -/
  | badAlloc
  /-- `std::system_error` ([syserr.syserr]) reporting `code`. -/
  | systemError (code : ErrCondition)
  /-- Any other exception type, identified by a number. -/
  | other (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The `error_code` reported by an exception's `code()` member, if the
exception is of type `system_error` ([thread.req.exception]/2). -/
def Exception.reportedCode : Exception → Option ErrCondition
  | systemError c => some c
  | _ => none

/-- [thread.req.exception]/2: the `error_code` reported by an exception
thrown by a function whose error condition element is `conds` compares
equal to one of those conditions. -/
def ReportsSpecified (conds : List ErrCondition) (e : Exception) : Prop :=
  ∃ c, c ∈ conds ∧ e.reportedCode = some c

instance (conds : List ErrCondition) (e : Exception) : Decidable (ReportsSpecified conds e) := by
  unfold ReportsSpecified
  cases h : e.reportedCode with
  | none => exact isFalse (fun h' => by
    obtain ⟨c', _, heq⟩ := h'
    cases heq)
  | some c =>
    exact if hc : c ∈ conds then isTrue ⟨c, hc, rfl⟩
    else isFalse (fun h' => by
      obtain ⟨c', hc', heq⟩ := h'
      exact hc (Option.some.inj heq ▸ hc'))

/-- POSIX `errno` values, as reported by POSIX API calls ([thread.req.exception]/1
example). -/
inductive Errno where
  | EPERM
  | EAGAIN
  | EINVAL
  | ESRCH
  | other (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- The implementation's mapping of an underlying API's error to an
`error_condition` ([thread.req.exception]/1: "the implementation maps `EPERM`
to an `error_condition` of `operation_not_permitted`"). -/
structure ApiErrorMapping where
  /-- Error reported by an underlying operating system or other API call. -/
  ApiError : Type
  /-- The `error_condition` an API error is mapped to. -/
  condition : ApiError → ErrCondition
  /-- Errors that prevent the library function from meeting its
  specifications; other API errors do not make the function throw. -/
  preventsSpec : ApiError → Bool

/-- Outcome of a library function: a normal return or a thrown exception,
with the abstract state after the call. -/
inductive OutcomeS (S : Type) (α : Type) where
  /-- Returned normally with the post-state and the result. -/
  | ok (s' : S) (a : α)
  /-- Threw `e`, leaving the object in state `s'`. -/
  | throws (s' : S) (e : Exception)
  deriving Repr, DecidableEq, Inhabited

namespace OutcomeS

def map (f : α → β) : OutcomeS S α → OutcomeS S β
  | ok s a => ok s (f a)
  | throws s e => throws s e

theorem map_ok (f : α → β) (s : S) (a : α) : (ok s a : OutcomeS S α).map f = ok s (f a) := rfl
theorem map_throws (f : α → β) (s : S) (e : Exception) : (throws s e : OutcomeS S α).map f = throws s e := rfl

/-- Normal return carrying a post-state. -/
def returns (s : S) (a : α) : OutcomeS S α := ok s a

/-- Transform the post-state of an outcome, leaving the result or exception
unchanged. -/
def mapState (f : S → S') : OutcomeS S α → OutcomeS S' α
  | ok s a => ok (f s) a
  | throws s e => throws (f s) e

theorem mapState_ok (f : S → S') (s : S) (a : α) : (ok s a : OutcomeS S α).mapState f = ok (f s) a := rfl

theorem mapState_throws (f : S → S') (s : S) (e : Exception) :
    (throws s e : OutcomeS S α).mapState f = throws (f s) e := rfl

/-- An outcome transformed by `mapState` throws only if the original did. -/
theorem mapState_throws_inv {f : S → S'} {x : OutcomeS S α} {s' : S'} {e : Exception}
    (h : x.mapState f = .throws s' e) : ∃ s, x = .throws s e ∧ s' = f s := by
  cases x with
  | ok s a => simp only [mapState] at h; cases h
  | throws s e' =>
      simp only [mapState] at h
      cases h
      exact ⟨s, rfl, rfl⟩

end OutcomeS

/-- [thread.req.exception]/1: behavior of a function specified to throw
`system_error` and whose error condition element is `conds`. `detected` is
the error condition the function itself detects, `api` the condition an
underlying API error that prevents meeting the specifications is mapped to,
`storageFailure` whether storage allocation failed, and `result` the value
produced when nothing goes wrong. -/
def systemErrorBehavior (_conds : List ErrCondition) (detected api : Option ErrCondition)
    (storageFailure : Bool) (result : α) : OutcomeS Unit α :=
  match storageFailure, detected, api with
  | true, _, _ => .throws () .badAlloc
  | false, some c, _ => .throws () (.systemError c)
  | false, none, some c => .throws () (.systemError c)
  | false, none, none => .ok () result

/-- [thread.req.exception]/1, /2: the function throws `system_error` if one of
its error conditions is detected, or if an underlying API call fails in a way
that prevents the function from meeting its specifications; the thrown
exception's `code()` then compares equal to one of the function's error
conditions, provided the implementation maps the API error to such a
condition. A storage failure is reported as `bad_alloc`. -/
theorem systemErrorBehavior_spec (conds : List ErrCondition) (detected api : Option ErrCondition)
    (storageFailure : Bool) (result : α)
    (hdet : ∀ c, detected = some c → c ∈ conds) (hapi : ∀ c, api = some c → c ∈ conds) :
    ∀ e, systemErrorBehavior conds detected api storageFailure result = .throws () e →
      e = .badAlloc ∨ ReportsSpecified conds e := by
  intro e h
  cases hs : storageFailure <;> cases hd : detected <;> cases ha : api <;>
    simp only [systemErrorBehavior, hs, hd, ha] at h <;> cases h
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr ⟨_, hdet _ hd, rfl⟩
    | exact Or.inr ⟨_, hapi _ ha, rfl⟩

/-- [thread.req.exception]/1 example: a function reports
`operation_not_permitted` and an underlying POSIX API reports `EPERM`, which
POSIX specifies when "the caller does not have the privilege to perform the
operation"; the implementation maps it to an `error_condition` of
`operation_not_permitted` and a `system_error` with that code is thrown. -/
def posixMapping : ApiErrorMapping where
  ApiError := Errno
  condition
    | .EPERM => .operation_not_permitted
    | .EAGAIN => .resource_unavailable_try_again
    | .EINVAL => .invalid_argument
    | .ESRCH => .no_such_process
    | .other _ => .other "unknown"
  preventsSpec _ := true

#guard systemErrorBehavior [.operation_not_permitted] none (some (ApiErrorMapping.condition posixMapping .EPERM)) false ()
  == (OutcomeS.throws () (.systemError .operation_not_permitted) : OutcomeS Unit Unit)

example : ReportsSpecified [.operation_not_permitted]
    (.systemError ((ApiErrorMapping.condition posixMapping .EPERM))) := by decide

/-! ## Native handles ([thread.req.native]) -/

/-- [thread.req.native]/1: the implementation-defined presence and meaning of
the `native_handle_type` and `native_handle` members of a class whose
abstract state is `S`. -/
structure NativeHandles (S : Type) where
  /-- Whether the members are provided. -/
  present : Bool
  /-- `native_handle_type`. -/
  handleType : Type
  /-- Meaning of `native_handle()`: the handle of the implementation detail
  that the object gives access to. -/
  native_handle : S → handleType

/-- [thread.req.native]/1: a class has a `native_handle` member exactly when the
implementation provides one. -/
def HasNativeHandle (S : Type) (h : NativeHandles S) : Prop := h.present = true

/-! ## Type traits used by Constraints and Mandates -/

/-- `remove_cvref_t` ([meta.trans.cv]) on the types of this model. -/
def CppType.removeCVRef : CppType → CppType
  | .reference _ r => r.ty
  | t => t

/-- `decay_t` ([dcl.decay]): lvalue or rvalue reference to array or function
decays to a pointer; otherwise `remove_cvref_t`. -/
def CppType.decay : CppType → CppType
  | .reference _ (.mk _ (.array e _)) => .pointer e
  | .reference _ (.mk _ (.function r ps v cv rf ne)) => .pointer (.mk {} (.function r ps v cv rf ne))
  | t => CppType.removeCVRef t

/-- Oracles for the type traits the constraints of this unit refer to; their
content is owned by [meta.unary] and [meta.rel]. -/
structure TypeTraits where
  /-- `is_constructible_v<T, Args...>` -/
  isConstructible : CppType → List CppType → Bool
  /-- `is_invocable_v<T, Args...>` -/
  isInvocable : CppType → List CppType → Bool
  /-- `is_nothrow_constructible_v<T, Initializer>` -/
  isNothrowConstructible : CppType → List CppType → Bool
  /-- Whether `T` satisfies `invocable` ([concept.invocable]). -/
  invocable : CppType → Bool
  /-- Whether `T` satisfies `destructible` ([concept.destructible]). -/
  destructible : CppType → Bool
  /-- Whether `T` satisfies `copyable` ([concept.copyable]). -/
  copyable : CppType → Bool
  /-- Whether `T` satisfies `swappable` ([concept.swappable]). -/
  swappable : CppType → Bool
  /-- Whether `T` satisfies `equality_comparable` ([concept.equalitycomparable]). -/
  equalityComparable : CppType → Bool
  /-- `same_as<T, char>`; `name_hint` is constrained to `char`. -/
  sameAsChar : CppType → Bool
  /-- `same_as<T, thread>`; a `thread` argument must not be a `thread` object. -/
  sameAsThread : CppType → Bool
  /-- `is_clock_v<C>` ([time.clock.req]). -/
  isClock : CppType → Bool

/-- [thread.req.paramname]/1: `Predicate` is a function object type; `pred()`
shall be well-formed, `decltype(pred())` shall model `boolean-testable`
([concept.booleantestable]) and the value converted to `bool` yields `true`
if the corresponding test condition is satisfied, `false` otherwise. A
predicate is modeled by the result of that conversion. -/
def PredicateCorrect (cond : α → Bool) (pred : Unit → Bool) : Prop :=
  ∀ x, pred () = cond x

/-- [thread.req.paramname]/1: a template parameter named `Clock` must be
supplied a type `C` meeting the `Clock` requirements; the program is
ill-formed if `is_clock_v<C>` is `false`. -/
def ClockParameterRequirement (tt : TypeTraits) (C : CppType) : Requirement :=
  ⟨tt.isClock C = true, Conformance.illFormed⟩

/-- A recommended practice ([intro.recommendation]): no diagnostic is
required if it is not followed. -/
structure Recommendation where
  holds : Prop

end CppStd.Threads.Part01
