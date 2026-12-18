import CppStd.Core
import CppStd.Exceptions.Part01.Types
import CppStd.Exceptions.Part01.Grammar
import CppStd.Exceptions.Part01.Throw
import CppStd.Exceptions.Part01.Handle
import CppStd.Exceptions.Part01.Unwind
import CppStd.Exceptions.Part01.Spec
import CppStd.Exceptions.Part01.PotentiallyThrowing
import CppStd.Exceptions.Part01.ImplicitSpec
import CppStd.Exceptions.Part01.Special

/-!
# [except] Exception handling (unit exceptions-01)

Formalization of clause [except] of the working draft (`exceptions.tex`,
lines 1–1184). The helper modules, one per group of subclauses, are imported
here; this module adds the content of [except.pre]/1.

* `CppStd.Exceptions.Part01.Types` — exception specifications as predicates,
  exception object types, exception-declarations, handler matching
  ([except.handle]/1–3, [except.throw]/3, 6, [except.spec]/1, 4).
* `CppStd.Exceptions.Part01.Grammar` — the grammar of [except.pre], try-block
  kinds, control-flow-limited statements, function-try-blocks.
* `CppStd.Exceptions.Part01.Throw` — throwing, exception objects, uncaught
  exceptions ([except.throw]/1–9).
* `CppStd.Exceptions.Part01.Handle` — handler selection, activation,
  function-try-blocks, initialization of the handler's variable
  ([except.handle]/4–16).
* `CppStd.Exceptions.Part01.Unwind` — stack unwinding ([except.ctor]/1–5).
* `CppStd.Exceptions.Part01.Spec`, `...PotentiallyThrowing`, `...ImplicitSpec` —
  exception specifications ([except.spec]/1–14).
* `CppStd.Exceptions.Part01.Special` — `std::terminate` and friends
  ([except.special.general]/1, [except.terminate]/1–2).
-/

namespace CppStd.Exceptions.Part01

/-! ## [except.pre]/1: what exception handling is -/

/-- A point in the execution of a thread, ordered by the thread's history. -/
structure ExecutionPoint where
  /-- Position in the thread's execution history: a handler is associated
  with a point previously passed by the execution. -/
  position : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A `throw` point and the handler it transfers control to. -/
structure HandlerAssociation where
  /-- The point the handler's try block was entered. -/
  enteredAt : ExecutionPoint
  /-- The point of the throw. -/
  thrownAt : ExecutionPoint
  deriving Repr, DecidableEq, Inhabited

/-- [except.pre]/1: exception handling provides a way of transferring control
and information from a point in the execution of a thread to an exception
handler associated with a point previously passed by the execution. -/
def HandlerAssociation.previouslyPassed (a : HandlerAssociation) : Bool :=
  a.enteredAt.position ≤ a.thrownAt.position

/-- Where code that throws lies, relative to a handler's try block. -/
inductive CodeLocation where
  /-- Code executed in the handler's try block. -/
  | inTryBlock
  /-- Code in a function called, directly or indirectly, from the handler's
  try block. -/
  | calledFromTryBlock
  /-- Code unrelated to the handler's try block. -/
  | elsewhere
  deriving Repr, DecidableEq, Inhabited

/-- [except.pre]/1: a handler will be invoked only by throwing an exception in
code executed in the handler's try block or in functions called from the
handler's try block. -/
def handlerInvokedBy (l : CodeLocation) : Bool :=
  match l with
  | .inTryBlock => true
  | .calledFromTryBlock => true
  | .elsewhere => false

/-- A handler is invoked exactly by throws from its try block or from
functions called from it. -/
theorem handlerInvokedBy_iff (l : CodeLocation) :
    handlerInvokedBy l = true ↔ l ≠ CodeLocation.elsewhere := by
  cases l <;> simp [handlerInvokedBy]

/-- Control is transferred to a handler of a previously entered try block
whose code (or code called from it) threw. -/
def transfersControl (a : HandlerAssociation) (l : CodeLocation) : Bool :=
  a.previouslyPassed && handlerInvokedBy l

/-- Unrelated code never invokes the handler. -/
theorem transfersControl_of_elsewhere (a : HandlerAssociation) :
    transfersControl a CodeLocation.elsewhere = false := by simp [transfersControl, handlerInvokedBy]

/-- A throw in the try block of an entered handler transfers control. -/
example : transfersControl ⟨⟨0⟩, ⟨1⟩⟩ CodeLocation.inTryBlock = true := by decide
example : transfersControl ⟨⟨1⟩, ⟨1⟩⟩ CodeLocation.calledFromTryBlock = true := by decide

end CppStd.Exceptions.Part01
