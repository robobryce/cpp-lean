import CppStd.Threads.Part01.Common

/-!
# [thread.general] General, [thread.req.paramname] Template parameter names

The exception ([thread.req.exception]) and native handle ([thread.req.native])
requirements are formalized in `CppStd.Threads.Part01.Common`; this file holds
the summary table of the Clause and the requirements on template parameter
names.
-/

namespace CppStd.Threads.Part01

/-! ## [thread.general]/1: summary -/

/-- One row of Table [thread.summary]: a subclause, its title and the
headers it is declared in. -/
structure SummaryRow where
  label : String
  title : String
  headers : List String
  deriving Repr, DecidableEq, Inhabited

/-- Table [thread.summary]: the Concurrency support library summary. -/
def threadSummary : List SummaryRow :=
  [⟨"thread.req", "Requirements", []⟩,
   ⟨"thread.stoptoken", "Stop tokens", ["<stop_token>"]⟩,
   ⟨"thread.threads", "Threads", ["<thread>"]⟩,
   ⟨"atomics", "Atomic operations", ["<atomic>", "<stdatomic.h>"]⟩,
   ⟨"thread.mutex", "Mutual exclusion", ["<mutex>", "<shared_mutex>"]⟩,
   ⟨"thread.condition", "Condition variables", ["<condition_variable>"]⟩,
   ⟨"thread.sema", "Semaphores", ["<semaphore>"]⟩,
   ⟨"thread.coord", "Coordination types", ["<latch>", "<barrier>"]⟩,
   ⟨"futures", "Futures", ["<future>"]⟩,
   ⟨"saferecl", "Safe reclamation", ["<rcu>", "<hazard_pointer>"]⟩]

#guard threadSummary.length == 10
#guard (threadSummary.getD 0 default).label == "thread.req"
#guard (threadSummary.getD 2 default).headers == ["<thread>"]

/-- [thread.general]/1: the subclauses described in this Clause are the
requirements, stop tokens, threads, atomics, mutual exclusion, condition
variables, semaphores, coordination types, futures and safe reclamation. -/
def DescribedSubclause (l : String) : Prop := l ∈ threadSummary.map SummaryRow.label

/-! ## [thread.req.paramname]/1 -/

/-- [thread.req.paramname]/1: a `Predicate` template parameter, given with
the test condition it expresses. `call ctx` is the value of `pred()` evaluated
in a context `ctx` that determines the corresponding test condition (the
expression `pred()` shall be well-formed); `toBool` is the conversion to
`bool` (which requires `decltype(pred())` to model `boolean-testable`,
[concept.booleantestable]) and yields `true` if the condition is satisfied
and `false` otherwise. -/
structure Predicate (α P : Type) where
  /-- `pred()` for an lvalue `pred` of type `Predicate = P`, in context `x`. -/
  call : α → P
  /-- Conversion of `decltype(pred())` to `bool`. -/
  toBool : P → Bool
  /-- The test condition of which `pred` is the predicate. -/
  cond : α → Bool
  /-- The value of `pred()` converted to `bool` yields `true` if the
  corresponding test condition is satisfied, and `false` otherwise. -/
  correct : ∀ x, toBool (call x) = cond x

/-- A predicate always agrees with its condition on every input. -/
theorem Predicate.eval (p : Predicate α P) (x : α) : p.toBool (p.call x) = p.cond x := p.correct x

/-- A predicate for a condition given as a decision procedure. -/
def Predicate.ofCond (cond : α → Bool) : Predicate α Bool := ⟨cond, id, cond, fun _ => rfl⟩

/-- [thread.req.paramname]/1: the requirement that `pred()` is well-formed
for an lvalue `pred` of type `P` and that `decltype(pred())` models
`boolean-testable`; its violation makes the program ill-formed. -/
def PredicateSyntaxRequirement (wellFormed : Prop) (bt : Prop) : Requirement :=
  ⟨wellFormed ∧ bt, Conformance.illFormed⟩

/-- [thread.req.paramname]/1: a template parameter named `Clock` is
supplied a type `C` meeting the `Clock` requirements ([time.clock.req]);
the program is ill-formed if `is_clock_v<C>` is `false`. -/
def clockParamRequirement (tt : TypeTraits) (C : CppType) : Requirement :=
  ClockParameterRequirement tt C

/-- [thread.req.paramname]/1: a `Clock` template parameter together with
the clock it denotes. -/
structure ClockParameter (tt : TypeTraits) where
  /-- The supplied type `C`. -/
  C : CppType
  /-- `is_clock_v<C>` is `true`. -/
  isClock : tt.isClock C = true

end CppStd.Threads.Part01
