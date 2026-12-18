import CppStd.Core
import CppStd.Support.Part02.AllocErrors

/-!
# [support.exception] Exception handling: [exception], [bad.exception],
[exception.terminate], [uncaught.exceptions]
-/

namespace CppStd.Support.Part02

/-! ## [exception.syn] Header `<exception>` synopsis -/

/-- The declarations of `<exception>` ([exception.syn]); all freestanding. -/
inductive ExceptionSynEntity where
  /-- `class exception;` -/
  | exception
  /-- `class bad_exception;` -/
  | bad_exception
  /-- `class nested_exception;` -/
  | nested_exception
  /-- `using terminate_handler = void (*)();` -/
  | terminate_handler
  /-- `terminate_handler get_terminate() noexcept;` -/
  | get_terminate
  /-- `terminate_handler set_terminate(terminate_handler f) noexcept;` -/
  | set_terminate
  /-- `[[noreturn]] void terminate() noexcept;` -/
  | terminate
  /-- `int uncaught_exceptions() noexcept;` -/
  | uncaught_exceptions
  /-- `using exception_ptr = unspecified;` -/
  | exception_ptr
  /-- Exposition-only `constexpr exception_ptr current-exception() noexcept;`. -/
  | current_exception_expos
  /-- `exception_ptr current_exception() noexcept;` -/
  | current_exception
  /-- `[[noreturn]] constexpr void rethrow_exception(exception_ptr p);` -/
  | rethrow_exception
  /-- `template<class E> constexpr exception_ptr make_exception_ptr(E e) noexcept;` -/
  | make_exception_ptr
  /-- `template<class E> constexpr optional<const E&> exception_ptr_cast(const exception_ptr& p) noexcept;` -/
  | exception_ptr_cast
  /-- Deleted rvalue overload of `exception_ptr_cast`. -/
  | exception_ptr_cast_deleted
  /-- `template<class T> [[noreturn]] void throw_with_nested(T&& t);` -/
  | throw_with_nested
  /-- `template<class E> void rethrow_if_nested(const E& e);` -/
  | rethrow_if_nested
  deriving Repr, DecidableEq, Inhabited

/-- Whether the declaration is `noexcept`. -/
def ExceptionSynEntity.isNoexcept : ExceptionSynEntity → Bool
  | .terminate_handler | .exception_ptr | .throw_with_nested | .rethrow_if_nested
  | .rethrow_exception => false
  | _ => true

/-- Whether the declaration is `constexpr`. -/
def ExceptionSynEntity.isConstexpr : ExceptionSynEntity → Bool
  | .current_exception_expos | .current_exception | .rethrow_exception | .make_exception_ptr
  | .exception_ptr_cast => true
  | _ => false

/-- Whether the declaration is `[[noreturn]]`. -/
def ExceptionSynEntity.isNoreturn : ExceptionSynEntity → Bool
  | .terminate | .rethrow_exception | .throw_with_nested => true
  | _ => false

/-- [exception.syn]: the synopsis, in order. -/
def exceptionSynopsis : List ExceptionSynEntity :=
  [.exception, .bad_exception, .nested_exception, .terminate_handler, .get_terminate,
    .set_terminate, .terminate, .uncaught_exceptions, .exception_ptr, .current_exception_expos,
    .current_exception, .rethrow_exception, .make_exception_ptr, .exception_ptr_cast,
    .exception_ptr_cast_deleted, .throw_with_nested, .rethrow_if_nested]

#guard exceptionSynopsis.length == 17
#guard (exceptionSynopsis.filter ExceptionSynEntity.isNoreturn) == [.terminate, .rethrow_exception, .throw_with_nested]
#guard (exceptionSynopsis.filter (fun e => !e.isNoexcept)) == [.terminate_handler, .exception_ptr, .rethrow_exception, .throw_with_nested, .rethrow_if_nested]

/-! ## [support.exception.general] General -/

/-- [support.exception.general]/1: the header `<exception>` defines types and
functions related to the handling of exceptions: the synopsis above. -/
def exceptionHeaderDefines : List ExceptionSynEntity := exceptionSynopsis

/-! ## [exception] Class `exception` -/

/-- An exception object ([except.throw]): its dynamic type and the message
its `what()` returns. -/
structure ExceptionObject where
  /-- The dynamic type of the object, as a class name. -/
  dynType : String
  /-- The value returned by `what()`. -/
  what : String
  deriving Repr, DecidableEq, Inhabited

/-- [exception]/1: the class `exception` defines the base class for the
types of objects thrown as exceptions by standard library components and
certain expressions. -/
def exceptionClass : ExceptionClass := StdExceptionName.exception.toClass

/-- [exception]/3: the default constructor of `exception`. -/
def ExceptionObject.default : ExceptionObject := ⟨"exception", StdExceptionName.exception.what⟩

/-- [exception]/4: the copy constructor. -/
def ExceptionObject.copy (_o : ExceptionObject) : ExceptionObject := _o

/-- [exception]/4: the copy assignment operator. -/
def ExceptionObject.assign (_lhs : ExceptionObject) (_rhs : ExceptionObject) : ExceptionObject := _rhs

/-- [exception]/4 (Postconditions): if `*this` and `rhs` both have dynamic
type `exception` then `strcmp(what(), rhs.what())` is 0. -/
theorem ExceptionObject.copy_postcondition (o : ExceptionObject) (_h : o.dynType = "exception") :
    o.copy.what = o.what ∧ o.copy.dynType = o.dynType := ⟨rfl, rfl⟩

theorem ExceptionObject.assign_postconditions (lhs _o : ExceptionObject) :
    (lhs.assign o).what = o.what ∧ (lhs.assign o).dynType = o.dynType := ⟨rfl, rfl⟩

/-- [exception]/6 (Returns): `what()` returns an implementation-defined NTBS
which during constant evaluation is encoded with the ordinary literal
encoding ([lex.ccon]). -/
def ExceptionObject.whatImpl : CppStd.BehaviorClass := .implementationDefined

/-- [exception]/6 (Remarks): the return value remains valid until the
exception object from which it is obtained is destroyed or a non-`const`
member function of the exception object is called. -/
def whatValidUntil (_o : ExceptionObject) (destroyed : Bool) (nonConstCalled : Bool) : Prop :=
  ¬destroyed ∧ ¬nonConstCalled

/-- [exception]/2: each standard library class `T` derived from `exception`
has a non-throwing default constructor (unless the synopsis shows other
constructors), copy constructor and copy assignment operator, whose
postcondition is that `what()` is preserved by copying; this holds for the
`ExceptionClass` model. -/
theorem ExceptionClass.derived_has_special_members (n : StdExceptionName) :
    n.derivesFromException = true ∧ (n.toClass.copy.what = n.toClass.what) :=
  ⟨by cases n <;> decide, rfl⟩

/-! ## [bad.exception] Class `bad_exception` -/

/-- [bad.exception]/1: `bad_exception` is the type of the object referenced by
the `exception_ptr` returned from `current_exception` when the currently
active exception object fails to copy. -/
theorem badException_thrownFor : ThrownFor.thrownType .copyFailure = .bad_exception := rfl

def badExceptionClass : ExceptionClass := StdExceptionName.bad_exception.toClass

/-- [bad.exception]/2: `what()` returns an implementation-defined NTBS. -/
theorem badException_what : badExceptionClass.what = StdExceptionName.bad_exception.what := rfl

/-! ## [terminate.handler] Type `terminate_handler` -/

/-- [terminate.handler]/2: the outcome of a `terminate_handler` call; it has
no constructor for returning to the caller, so a handler can only terminate
execution. -/
inductive Termination (σ : Type) where
  /-- Execution terminated. -/
  | terminated
  /-- The implementation's `abort()` was called. -/
  | aborted
  deriving Repr, DecidableEq

/-- [terminate.handler]/1: the type of a handler function to be invoked by
`terminate` when terminating exception processing. -/
abbrev TerminateHandler (σ : Type) := σ → Termination σ

/- [terminate.handler]/2 (Required): a `terminate_handler` shall terminate
execution of the program without returning to the caller. The type
`Termination` has no constructor for "returned", so no handler can return. -/

/-- [terminate.handler]/3 (Default): the implementation's default
`terminate_handler` calls `abort()`. -/
def defaultTerminateHandler (σ : Type) : TerminateHandler σ := fun _ => .aborted

#guard defaultTerminateHandler Unit () == .aborted

/-! ## [set.terminate] `set_terminate`, [get.terminate] `get_terminate` -/

/-- The current `terminate_handler`. -/
structure TerminateHandlerState (σ : Type) where
  /-- The current handler function. -/
  handler : Option (TerminateHandler σ)

/-- [set.terminate]/1–2: establishes `f` as the current handler function for
terminating exception processing and returns the previous
`terminate_handler`. -/
def setTerminate (s : TerminateHandlerState σ) (f : Option (TerminateHandler σ)) :
    TerminateHandlerState σ × Option (TerminateHandler σ) := (⟨f⟩, s.handler)

/-- [get.terminate]/1: returns the current `terminate_handler`, which can be a
null pointer value. -/
def getTerminate (s : TerminateHandlerState σ) : Option (TerminateHandler σ) := s.handler

theorem setTerminate_returns_previous (s : TerminateHandlerState σ) (f : Option (TerminateHandler σ)) :
    (setTerminate s f).2 = getTerminate s := rfl

theorem getTerminate_setTerminate (s : TerminateHandlerState σ) (f : Option (TerminateHandler σ)) :
    getTerminate (setTerminate s f).1 = f := rfl

/-- [set.terminate]/3 (Remarks): it is unspecified whether a null pointer value
designates the default `terminate_handler`. -/
def nullDesignatesDefault : CppStd.BehaviorClass := .unspecified

/-! ## [terminate] `terminate` -/

/-- Which handler a call to `terminate` invokes. -/
inductive WhichHandler where
  /-- The current `terminate_handler`. -/
  | current
  /-- Unspecified: an exception was active during a call to `set_terminate`. -/
  | unspecified
  deriving Repr, DecidableEq, Inhabited

/-- [terminate]/1 (Effects): calls a `terminate_handler` function; it is
unspecified which if an exception is active during a call to `set_terminate`,
otherwise the current handler function. -/
def terminateWhich (exceptionActiveDuringSetTerminate : Bool) : WhichHandler :=
  if exceptionActiveDuringSetTerminate then .unspecified else .current

/-- The handler actually invoked, given the current handler and the
implementation's choice in the unspecified case. -/
def terminateCalls (s : TerminateHandlerState σ) (exceptionActiveDuringSetTerminate : Bool)
    (choice : TerminateHandler σ) : TerminateHandler σ :=
  match terminateWhich exceptionActiveDuringSetTerminate with
  | .current => s.handler.getD (defaultTerminateHandler σ)
  | .unspecified => choice

/-- [terminate]/1 note: a default `terminate_handler` is always considered a
callable handler in this context. -/
theorem terminateCalls_default_callable (s : TerminateHandlerState σ) (b : Bool) :
    terminateCalls s b (defaultTerminateHandler σ) = defaultTerminateHandler σ ∨
      terminateCalls s b (defaultTerminateHandler σ) = s.handler.getD (defaultTerminateHandler σ) := by
  cases b <;> simp [terminateCalls, terminateWhich]

/-- [terminate]/2 (Remarks): called by the implementation when exception
handling must be abandoned ([except.terminate]); may also be called
directly by the program. -/
inductive TerminateCaller where
  /-- The implementation, because exception handling must be abandoned. -/
  | implementation
  /-- The program, calling `std::terminate` directly. -/
  | program
  deriving Repr, DecidableEq, Inhabited

/-! ## [uncaught.exceptions] `uncaught_exceptions` -/

/-- [uncaught.exceptions]/1 (Returns): the number of uncaught exceptions
([except.throw]) in the current thread. -/
def uncaughtExceptions (uncaught : Nat) : Nat := uncaught

/-- [uncaught.exceptions]/2 (Remarks): when `uncaught_exceptions() > 0`,
throwing an exception can result in a call of `std::terminate`
([except.terminate]). -/
def mayTerminate (uncaught : Nat) : Prop := 0 < uncaught

theorem mayTerminate_iff (uncaught : Nat) : mayTerminate uncaught ↔ 0 < uncaughtExceptions uncaught := Iff.rfl

example : mayTerminate 1 := by unfold mayTerminate; decide
example : ¬ mayTerminate 0 := by unfold mayTerminate; decide

end CppStd.Support.Part02
