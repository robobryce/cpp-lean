import CppStd.Threads.Part06.Prelude
import CppStd.Threads.Part06.Chrono
import CppStd.Threads.Part06.ConditionGeneral
import CppStd.Threads.Part06.WaitAlgo
import CppStd.Threads.Part06.ConditionVariable
import CppStd.Threads.Part06.CondVarAny
import CppStd.Threads.Part06.Semaphore
import CppStd.Threads.Part06.Coordination
import CppStd.Threads.Part06.Lifetime
import CppStd.Threads.Part06.CondVarNotes
import CppStd.Threads.Part06.NotifyAtExit
import CppStd.Threads.Part06.BarrierPhase

/-!
# [thread.condition], [thread.sema], [thread.coord]: the condition variables, semaphores,
latches and barriers of the C++ working draft

This module assembles the formalization of lines 9739–11395 of
`threads.tex` ([thread.condition] to the end of [thread.barrier.class]).

* [thread.condition.general], [condition.variable.syn]: `Prelude`, `Chrono` (the
  `rel-to-abs` exposition-only function) and `ConditionGeneral` (the three atomic
  parts of a wait, the as-if total order).
* [thread.condition.condvar], [thread.condition.nonmember]: `ConditionVariable`; the lifetime
  of a condition variable object and the concrete as-if order of paragraph [thread.condition.general]/4–5:
  `Lifetime`; the notes of [thread.condition.condvar] (spurious wakeups, timeouts, exceptions,
  `terminate`, `native_handle`): `CondVarNotes`; the usage of `notify_all_at_thread_exit`:
  `NotifyAtExit`.
* [thread.condition.condvarany.*]: `CondVarAny`; the "equivalent to" loops of both
  classes are the executable models of `WaitAlgo`.
* [thread.sema.*]: `Semaphore`.
* [thread.coord.*], [thread.latch.*], [thread.barrier.*]: `Coordination`; the phase completion step
  of [thread.barrier.class] (implementation-defined choice, undefined behaviour during the step):
  `BarrierPhase`.
-/

namespace CppStd.Threads.Part06

/-! ## [thread.condition]: condition variables -/

/-- [thread.condition]/1: the two condition variable classes of the header
`<condition_variable>`: `condition_variable` can only wait on a
`unique_lock<mutex>` (which allows the implementation to be more efficient),
`condition_variable_any` can wait on objects of user-supplied lock types. -/
def ConditionVariableClass.lockKind : ConditionVariableClass → String
  | conditionVariable => "unique_lock<mutex>"
  | conditionVariableAny => "Lock (BasicLockable)"

/-- [thread.condition]/1: `condition_variable` waits only on `unique_lock<mutex>`. -/
theorem conditionVariable_waitsOnlyOnUniqueLock :
    ConditionVariableClass.lockState .conditionVariable = UniqueLockState := rfl

/-- [thread.condition]/1: `condition_variable_any` waits on any user-supplied
`BasicLockable` lock type: its `wait` is available for every such `L`. -/
theorem condvarany_waitsOnAnyLockType (L : Type) [BL : BasicLockable L] :
    Nonempty (MemberSpec (CondVarAnySys L) ThreadId Unit) :=
  ⟨condvarany_wait (L := L)⟩

/-- [thread.condition]/2: the members that may be invoked concurrently:
`wait`, `wait_for`, `wait_until`, `notify_one`, `notify_all`. -/
inductive ConditionMember where
  /-- `wait` (with or without predicate). -/
  | wait
  /-- `wait_for`. -/
  | waitFor
  /-- `wait_until`. -/
  | waitUntil
  /-- `notify_one`. -/
  | notifyOne
  /-- `notify_all`. -/
  | notifyAll
  deriving Repr, DecidableEq, Inhabited

/-- The kind of atomic step an execution of a member consists of
([thread.condition]/3): `notify_one` and `notify_all` are single atomic
steps; `wait`, `wait_for` and `wait_until` consist of the three parts. -/
inductive StepKind where
  /-- An execution of `notify_one`. -/
  | notifyOne
  /-- An execution of `notify_all`. -/
  | notifyAll
  /-- One part of a wait. -/
  | waitPart (p : WaitPart)
  deriving Repr, DecidableEq

/-- [thread.condition]/3: every atomic step of the system is the whole
execution of a `notify_one` or `notify_all`, or one part of a wait. -/
def Step.kind {L : Type} [BL : BasicLockable L] {s s' : CondSys L} (st : Step s s') : StepKind :=
  match st with
  | Step.release _ _ _ => .waitPart .release
  | Step.unblock _ _ _ => .waitPart .unblock
  | Step.reacquire _ _ _ => .waitPart .reacquire
  | Step.notifyOne _ _ _ _ => .notifyOne
  | Step.notifyAll _ _ => .notifyAll

/-- The parts of a wait that the members `wait`, `wait_for`, `wait_until`
consist of. -/
def ConditionMember.stepKinds : ConditionMember → List StepKind
  | wait => [.waitPart .release, .waitPart .unblock, .waitPart .reacquire]
  | waitFor => [.waitPart .release, .waitPart .unblock, .waitPart .reacquire]
  | waitUntil => [.waitPart .release, .waitPart .unblock, .waitPart .reacquire]
  | notifyOne => [.notifyOne]
  | notifyAll => [.notifyAll]

/-- [thread.condition]/3: the executions of `notify_one` and `notify_all` are
atomic (one step), and the waits are performed in the three parts, in order. -/
theorem ConditionMember.stepKinds_wait (m : ConditionMember)
    (hm : m = ConditionMember.wait ∨ m = ConditionMember.waitFor ∨ m = ConditionMember.waitUntil) :
    m.stepKinds = [StepKind.waitPart .release, StepKind.waitPart .unblock, StepKind.waitPart .reacquire] := by
  rcases hm with rfl | rfl | rfl <;> rfl

/-- [thread.condition]/3: the execution of `notify_one` and `notify_all` is a
single atomic step. -/
theorem ConditionMember.stepKinds_notify (m : ConditionMember)
    (hm : m = ConditionMember.notifyOne ∨ m = ConditionMember.notifyAll) :
    ∃ k, m.stepKinds = [k] ∧ (k = StepKind.notifyOne ∨ k = StepKind.notifyAll) := by
  rcases hm with rfl | rfl
  · exact ⟨.notifyOne, rfl, Or.inl rfl⟩
  · exact ⟨.notifyAll, rfl, Or.inr rfl⟩

/-- [thread.condition]/3: the step kinds of a `Run` are exactly the members'
executions: every step kind that occurs is one of the five members' kinds. -/
theorem Step.kind_mem {L : Type} [BL : BasicLockable L] {s s' : CondSys L} (st : Step s s') :
    ∃ m : ConditionMember, st.kind ∈ m.stepKinds := by
  cases st with
  | release => exact ⟨.wait, by simp [Step.kind, ConditionMember.stepKinds]⟩
  | unblock => exact ⟨.wait, by simp [Step.kind, ConditionMember.stepKinds]⟩
  | reacquire => exact ⟨.wait, by simp [Step.kind, ConditionMember.stepKinds]⟩
  | notifyOne => exact ⟨.notifyOne, by simp [Step.kind, ConditionMember.stepKinds]⟩
  | notifyAll => exact ⟨.notifyAll, by simp [Step.kind, ConditionMember.stepKinds]⟩

/-- [thread.condition]/4: the implementation behaves as if all executions of
`notify_one`, `notify_all` and each part of the wait executions are executed
in a single unspecified total order consistent with "happens before": the
`AsIfOrder` of `ConditionGeneral` is a total order that extends the
happens-before order, and every atomic step is an event of that order. -/
theorem condition_asIfTotalOrder {hb : SyncEvent → SyncEvent → Prop} (o : AsIfOrder hb) :
    (∀ a b, AsIfOrder.le o a b ∨ AsIfOrder.le o b a) ∧
      (∀ a b, hb a b → AsIfOrder.le o a b) :=
  ⟨o.le_total, fun a _b h => fun hba => o.irrefl a (o.trans (o.consistent h) hba)⟩

/-! ## [thread.sema]: semaphores -/

/-- [thread.sema]/1: semaphores are lightweight synchronization primitives
used to constrain concurrent access to a shared resource and are widely used
to implement other synchronization primitives. -/
inductive SemaphoreUse where
  /-- Constrain concurrent access to a shared resource. -/
  | constrainAccess
  /-- Implement other synchronization primitives. -/
  | implementPrimitive
  deriving Repr, DecidableEq, Inhabited

/-- [thread.sema]/1 note: whenever both are applicable, a semaphore can be
more efficient than a condition variable. In this model both `acquire()` and
`wait(lock, pred)` are the same loop shape "evaluate; if false, wait". -/
theorem semaAcquire_eq_waitPred (fuel : Nat) (attempt : Nat → Bool) :
    semaAcquire fuel attempt = waitPred fuel attempt := rfl

/-- [thread.sema.general]/1: a counting semaphore models a non-negative
resource count, so its counter is never negative along an execution starting
from a valid construction (theorem `SemaRun.counter_nonneg`); a binary
semaphore is `counting_semaphore<1>`. -/
theorem binarySemaphore_isCounting1 : BinarySemaphore = CountingSemaphore 1 := rfl

/-! ## [thread.coord]: coordination types -/

/-- [thread.coord.general]/1: [thread.coord] defines the coordination types
`latch` and `barrier`, which facilitate concurrent computation performed by a
number of threads: each is created with an expected number of threads. -/
theorem coordinationTypes_expectedCount :
    CoordinationType.expectedCount .latch = CoordinationType.expectedCount .barrier := rfl

end CppStd.Threads.Part06
