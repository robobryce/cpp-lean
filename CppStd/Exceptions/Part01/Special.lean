import CppStd.Core
import CppStd.Exceptions.Part01.Types
import CppStd.Exceptions.Part01.Throw
import CppStd.Exceptions.Part01.Handle

/-!
# [except.special]/1–2: special functions (`std::terminate`, `std::uncaught_exceptions`)
-/

namespace CppStd.Exceptions.Part01

/-! ## General ([except.special.general]/1) -/

/-- [except.special.general]/1: the special functions the exception handling
mechanism relies on. -/
inductive ExceptionSpecialFunction where
  /-- `std::terminate` ([except.terminate]): used by the exception handling
  mechanism for coping with errors related to the exception handling mechanism
  itself. -/
  | terminate
  /-- `std::uncaught_exceptions` ([uncaught.exceptions]): reports how many
  exceptions are uncaught in the current thread. -/
  | uncaughtExceptions
  /-- `std::current_exception` ([propagation]) and the class
  `std::nested_exception` ([except.nested]): used by a program to capture the
  currently handled exception. -/
  | captureCurrent
  deriving Repr, DecidableEq, Inhabited

/-- What `std::uncaught_exceptions` reports: the number of uncaught exceptions
in the current thread ([except.throw]/7). -/
def ExceptionSpecialFunction.uncaughtExceptionsValue (s : ThreadExceptionState) : Nat :=
  CppStd.Exceptions.Part01.uncaughtExceptions s

/-- `std::current_exception` captures the currently handled exception, if any. -/
def ExceptionSpecialFunction.currentException (handled : List ExceptionObject) : Option ExceptionObject :=
  match handled with
  | [] => none
  | e :: _ => some e

/-- Nothing is captured when no exception is being handled. -/
example : ExceptionSpecialFunction.currentException [] = none := rfl

/-! ## The `std::terminate` function ([except.terminate]/1) -/

/-- [except.terminate]/1: some errors in a program cannot be recovered from, such
as when an exception is not handled or a `std::thread` object is destroyed while
its thread function is still executing. In such cases `std::terminate` is
invoked. The situations in which it is invoked: -/
inductive TerminateSituation where
  /-- The exception handling mechanism, after completing the initialization of
  the exception object but before activation of a handler for the exception
  ([except.throw]), calls a function that exits via an exception. -/
  | mechanismCallExitsViaException
  /-- The exception handling mechanism cannot find a handler for a thrown
  exception ([except.handle]). -/
  | noHandlerFound
  /-- The search for a handler ([except.handle]) exits the function body of a
  function with a non-throwing exception specification ([except.spec]),
  including when a contract-violation handler invoked from an evaluation of a
  function contract assertion ([basic.contract.eval]) associated with the
  function exits via an exception. -/
  | exitsNonThrowingFunction
  /-- The destruction of an object during stack unwinding ([except.ctor])
  terminates by throwing an exception. -/
  | destructorThrowsDuringUnwind
  /-- Initialization of a non-block variable with static or thread storage
  duration ([basic.start.dynamic]) exits via an exception. -/
  | staticInitializationExitsViaException
  /-- Destruction of an object with static or thread storage duration exits
  via an exception ([basic.start.term]). -/
  | staticDestructionExitsViaException
  /-- Execution of a function registered with `std::atexit` or
  `std::at_quick_exit` exits via an exception ([support.start.term]). -/
  | atexitFunctionExitsViaException
  /-- A `throw-expression` ([expr.throw]) with no operand attempts to rethrow
  an exception and no exception is being handled ([except.throw]). -/
  | rethrowWithoutHandledException
  /-- `std::nested_exception::rethrow_nested` is called for an object that has
  captured no exception ([except.nested]). -/
  | rethrowNestedWithoutCapture
  /-- Execution of the initial function of a thread exits via an exception
  ([thread.thread.constr]). -/
  | threadFunctionExitsViaException
  /-- For a parallel algorithm whose `ExecutionPolicy` specifies such behavior
  ([execpol.seq], [execpol.par], [execpol.parunseq]), execution of an element
  access function ([algorithms.parallel.defns]) of the parallel algorithm exits
  via an exception ([algorithms.parallel.exceptions]). -/
  | parallelAlgorithmException
  /-- The destructor or the move assignment operator is invoked on an object of
  type `std::thread` that refers to a joinable thread
  ([thread.thread.destr], [thread.thread.assign]). -/
  | joinableThreadDestroyedOrMoved
  /-- A call to a `wait()`, `wait_until()`, or `wait_for()` function on a
  condition variable ([thread.condition.condvar], [thread.condition.condvarany])
  fails to meet a postcondition. -/
  | conditionVariablePostcondition
  /-- A callback invocation exits via an exception when requesting stop on a
  `std::stop_source` or `std::inplace_stop_source` ([stopsource.mem],
  [stopsource.inplace.mem]), or in the constructor of `std::stop_callback` or
  `std::inplace_stop_callback` ([stopcallback.cons], [stopcallback.inplace.cons])
  when a callback invocation exits via an exception. -/
  | stopCallbackExitsViaException
  /-- A `run_loop` object is destroyed that is still in the `running` state
  ([exec.run.loop]). -/
  | runLoopDestroyedWhileRunning
  /-- `unhandled_stopped` is called on a `with_awaitable_senders<T>` object
  ([exec.with.awaitable.senders]) whose continuation is not a handle to a
  coroutine whose promise type has an `unhandled_stopped` member function. -/
  | unhandledStoppedWithoutMember
  /-- An object `scope` of type `std::execution::simple_counting_scope` or
  `std::execution::counting_scope` is destroyed and `scope.state` is not equal
  to `joined`, `unused`, or `unused-and-closed`
  ([exec.simple.counting.ctor]). -/
  | countingScopeDestroyedNotJoined
  /-- `std::execution::get_parallel_scheduler` is called and
  `std::execution::parallel_scheduler_replacement::query_parallel_scheduler_backend()`
  returns a null pointer value ([exec.par.scheduler]). -/
  | parallelSchedulerBackendNull
  /-- An exception is thrown from a coroutine `std::execution::task`
  ([exec.task]) which doesn't support a `std::execution::set_error_t(std::exception_ptr)`
  completion. -/
  | taskWithoutSetError
  deriving Repr, DecidableEq, Inhabited

/-- Whether the given situation calls `std::terminate`: all listed ones do. -/
def callsTerminate (_s : TerminateSituation) : Bool := true

/-- Every situation in the list invokes `std::terminate`. -/
example : callsTerminate TerminateSituation.noHandlerFound = true := rfl

/-- [except.handle]/8 and [except.terminate]/1: `std::terminate` is invoked
when no matching handler is found. -/
theorem noHandlerFound_terminates (ctx : TypeContext) (E : CppType) (bs : List (List ExceptionDeclaration))
    (h : searchBlocks ctx E bs = HandlerSearch.continue) :
    callsTerminate TerminateSituation.noHandlerFound = true ∧
      noHandlerFound (searchBlocks ctx E bs) = true := by
  rw [h]
  exact ⟨rfl, rfl⟩

/-! ## Stack unwinding before `std::terminate` ([except.terminate]/2) -/

/-- How much of the stack is unwound before `std::terminate` is invoked. -/
inductive UnwindBeforeTerminate where
  /-- The stack is not unwound. -/
  | none
  /-- The stack is unwound partially. -/
  | partialUnwind
  /-- The stack is fully unwound. -/
  | full
  deriving Repr, DecidableEq, Inhabited

/-- The specification of unwinding before `std::terminate` for a situation
([except.terminate]/2). -/
inductive UnwindSpec where
  /-- Implementation-defined whether or not the stack is unwound. -/
  | implDefinedUnwoundOrNot
  /-- Implementation-defined whether the stack is unwound, unwound partially,
  or not unwound at all. -/
  | implDefinedAny
  /-- The stack shall not be unwound. -/
  | shallNotUnwind
  deriving Repr, DecidableEq, Inhabited

/-- [except.terminate]/2: where no matching handler is found, it is
implementation-defined whether or not the stack is unwound before
`std::terminate` is invoked; where the search for a handler exits the function
body of a function with a non-throwing exception specification, it is
implementation-defined whether the stack is unwound, unwound partially, or not
unwound at all; in all other situations the stack shall not be unwound before
`std::terminate` is invoked. -/
def unwindBeforeTerminate : TerminateSituation → UnwindSpec
  | .noHandlerFound => .implDefinedUnwoundOrNot
  | .exitsNonThrowingFunction => .implDefinedAny
  | _ => .shallNotUnwind

/-- The amounts of unwinding an implementation may choose for a situation. -/
def allowedUnwind (s : TerminateSituation) : List UnwindBeforeTerminate :=
  match unwindBeforeTerminate s with
  | .implDefinedUnwoundOrNot => [.none, .full]
  | .implDefinedAny => [.none, .partialUnwind, .full]
  | .shallNotUnwind => [.none]

theorem allowedUnwind_shallNot (s : TerminateSituation)
    (h : unwindBeforeTerminate s = UnwindSpec.shallNotUnwind) :
    allowedUnwind s = [UnwindBeforeTerminate.none] := by simp [allowedUnwind, h]

/-- In the two implementation-defined situations, not unwinding is allowed. -/
example : UnwindBeforeTerminate.none ∈ allowedUnwind TerminateSituation.noHandlerFound := by decide
example : UnwindBeforeTerminate.partialUnwind ∉ allowedUnwind TerminateSituation.noHandlerFound := by decide
example : UnwindBeforeTerminate.partialUnwind ∈ allowedUnwind TerminateSituation.exitsNonThrowingFunction := by decide

/-- In every other situation the stack shall not be unwound. -/
example : allowedUnwind TerminateSituation.destructorThrowsDuringUnwind = [UnwindBeforeTerminate.none] := by
  decide
example : allowedUnwind TerminateSituation.rethrowWithoutHandledException = [UnwindBeforeTerminate.none] := by
  decide

/-- Conformance of an implementation's choice of unwinding before invoking
`std::terminate`. -/
def unwindChoiceConformance (s : TerminateSituation) (actual : UnwindBeforeTerminate) : Conformance :=
  if actual ∈ allowedUnwind s then .wellFormed else .illFormedNDR

/-- Unwinding fully before `std::terminate` in a situation that requires no
unwinding is not conforming. -/
example : unwindChoiceConformance TerminateSituation.destructorThrowsDuringUnwind .full = .illFormedNDR := by
  decide
example : unwindChoiceConformance TerminateSituation.noHandlerFound .full = .wellFormed := by
  decide

/-- An implementation is not permitted to finish stack unwinding prematurely
based on a determination that the unwind process will eventually cause an
invocation of `std::terminate` ([except.terminate]/2). -/
def finishUnwindingPrematurely (unwindingWillTerminate : Bool) (finished : Bool) : Conformance :=
  if unwindingWillTerminate && finished then .illFormedNDR else .wellFormed

example : finishUnwindingPrematurely true true = .illFormedNDR := by decide
example : finishUnwindingPrematurely true false = .wellFormed := by decide
example : finishUnwindingPrematurely false true = .wellFormed := by decide

end CppStd.Exceptions.Part01
