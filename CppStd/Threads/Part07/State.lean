import CppStd.Threads.Part07.Syn

/-!
# [futures.state]: Shared state

The shared state of a future, promise or task: state information plus a
(possibly not yet evaluated) result. The transitions of [futures.state]/5–7
(release, make ready, abandon) are executable on a `FutureSys`, and the
synchronization statements of /9–10 and of [futures.async]/3 are relations on
the events of a trace.
-/

namespace CppStd.Threads.Part07

/-- Identity of a shared state. -/
abbrev StateId := Nat

/-- A (possibly void) value or an exception: the result of a shared state
([futures.state]/1). `exception none` is a null `exception_ptr`. -/
abbrev Result (R : Type) := Outcome R

/-- A function to compute a result, stored in a shared state by `async`
with `launch::deferred` ([futures.state]/2, [futures.async]/2): evaluated in
the thread that waits. -/
abbrev Deferred (R : Type) := ThreadId → Outcome R

/-- The "possibly not yet evaluated result" of a shared state ([futures.state]/1).
A value or exception can be stored without the state being ready (the
`*_at_thread_exit` functions), and a deferred function is stored unevaluated. -/
inductive Stored (R : Type) where
  /-- Nothing stored yet. -/
  | pending
  /-- A deferred function whose invocation computes the result. -/
  | deferred (f : Deferred R)
  /-- A value stored; readiness scheduled at thread exit. -/
  | valuePending (v : R)
  /-- An exception stored; readiness scheduled at thread exit. -/
  | exceptionPending (p : ExceptionPtr)
  /-- A stored value, ready for retrieval. -/
  | value (v : R)
  /-- A stored exception, ready for retrieval. -/
  | exception (p : ExceptionPtr)
  deriving Inhabited

/-- Shared state ([futures.state]/1): some state information and some
(possibly not yet evaluated) result. -/
structure SharedState (R : Type) where
  /-- State information: whether `get_future` has been called on a promise or
  task with this shared state ([futures.promise], [futures.task.members]). -/
  retrieved : Bool := false
  /-- The `thread` object stored in the shared state by `async` with
  `launch::async` ([futures.async]/2). -/
  thread : Option ThreadId := none
  /-- Execution agents blocked in a waiting function on this state
  ([futures.state]/6). -/
  waiters : List ThreadId := []
  /-- The allocator stored in the shared state by `packaged_task`
  ([futures.task.members]). -/
  allocator : Option Allocator := none
  /-- The result. -/
  result : Stored R := .pending
  deriving Inhabited

namespace Stored

/-- Whether the result is a stored value or exception, ready for retrieval. -/
def isReady : Stored R → Bool
  | value _ => true
  | exception _ => true
  | _ => false

/-- Whether a value or exception has been stored (ready or not). -/
def hasStored : Stored R → Bool
  | value _ => true
  | exception _ => true
  | valuePending _ => true
  | exceptionPending _ => true
  | _ => false

/-- Whether the result is a deferred function. -/
def isDeferred : Stored R → Bool
  | deferred _ => true
  | _ => false

/-- Marks the stored result as ready ([futures.state]/6): a pending value or
exception becomes a ready one; anything else is unchanged. -/
def makeReady : Stored R → Stored R
  | valuePending v => value v
  | exceptionPending p => exception p
  | s => s

/-- Stores an outcome as the ready result. -/
def ofOutcome : Outcome R → Stored R
  | .value v => value v
  | .exception p => exception p

/-- Stores an outcome as a not yet ready result. -/
def ofOutcomePending : Outcome R → Stored R
  | .value v => valuePending v
  | .exception p => exceptionPending p

/-- The ready outcome, if the state holds a value or exception. -/
def readyOutcome : Stored R → Option (Outcome R)
  | value v => some (Outcome.value v)
  | exception p => some (Outcome.exception p)
  | _ => none

theorem makeReady_isReady : ∀ s : Stored R, s.hasStored → (makeReady s).isReady := by
  intro s
  cases s <;> simp [makeReady, isReady, hasStored]

theorem makeReady_idem (s : Stored R) : makeReady (makeReady s) = makeReady s := by
  cases s <;> rfl

theorem isReady_hasStored : ∀ s : Stored R, s.isReady → s.hasStored := by
  intro s; cases s <;> simp [isReady, hasStored]

end Stored

namespace SharedState

/-- [futures.state]/8: a shared state is ready only if it holds a value or an
exception ready for retrieval. -/
def isReady (s : SharedState R) : Bool := s.result.isReady

/-- The state has a stored value or exception (ready or scheduled). -/
def hasStored (s : SharedState R) : Bool := s.result.hasStored

/-- The state contains a deferred function. -/
def isDeferred (s : SharedState R) : Bool := s.result.isDeferred

/-- [futures.state]/8: a ready state holds a value or an exception. -/
theorem isReady_hasStored (s : SharedState R) (h : s.isReady) : s.hasStored := by
  exact Stored.isReady_hasStored _ h

/-- [futures.state]/6: "first, the provider marks its shared state as ready". -/
def markReady (s : SharedState R) : SharedState R := { s with result := s.result.makeReady }

/-- [futures.state]/6: "second, the provider unblocks any execution agents
waiting for its shared state to become ready". -/
def unblock (s : SharedState R) : SharedState R := { s with waiters := [] }

/-- [futures.state]/6: make the shared state ready: mark it ready, then
unblock the waiting execution agents. -/
def makeReady (s : SharedState R) : SharedState R := (s.markReady).unblock

theorem makeReady_ready_of_stored (s : SharedState R) (h : s.hasStored) : (makeReady s).isReady :=
  Stored.makeReady_isReady _ h


/-- A waiter of `s` is no longer waiting after `s` is made ready
([futures.state]/6). -/
theorem makeReady_waiter_unblocked (s : SharedState R) (t : ThreadId) :
    t ∉ (makeReady s).waiters := by
  simp [makeReady, unblock]

/-- Store an outcome and make the state ready, as `set_value`,
`set_exception`, the invocation of a `packaged_task` and a deferred function
do. -/
def storeAndReady (s : SharedState R) (o : Outcome R) : SharedState R :=
  makeReady { s with result := Stored.ofOutcome o }

/-- Store an outcome without making the state ready, as the `*_at_thread_exit`
functions do ([futures.state]/10). -/
def storePending (s : SharedState R) (o : Outcome R) : SharedState R :=
  { s with result := Stored.ofOutcomePending o }

/-- Whether the state's readiness has been scheduled at thread exit: a value
or exception is stored but the state is not ready. -/
def ScheduledAtThreadExit (s : SharedState R) : Prop :=
  s.hasStored ∧ ¬ s.isReady

theorem scheduledAtThreadExit_notReady (s : SharedState R) (h : s.ScheduledAtThreadExit) :
    ¬ (makeReady s).ScheduledAtThreadExit := by
  rw [ScheduledAtThreadExit]
  intro h1
  exact h1.2 (makeReady_ready_of_stored s h.1)


/-- Entering a waiting function ([futures.state]/3): thread `t` blocks on
the state. -/
def enterWait (s : SharedState R) (t : ThreadId) : SharedState R :=
  { s with waiters := s.waiters ++ [t] }

theorem enterWait_mem (s : SharedState R) (t : ThreadId) :
    t ∈ (s.enterWait t).waiters := by
  simp [enterWait]

end SharedState

/-! ## [futures.state]/3: waiting functions -/

/-- [futures.state]/3: a waiting function "potentially blocks to wait for the
shared state to be made ready"; `mayBlock` records that, `canTimeOut`
whether the function "can return before the state is made ready because of a
timeout". -/
structure WaitingFunction where
  /-- The member potentially blocks to wait for the shared state to be made
  ready. -/
  mayBlock : Bool
  /-- The member can return before the state is made ready because of a
  timeout ([thread.req.lockable]). -/
  canTimeOut : Bool
  deriving Repr, DecidableEq, Inhabited

namespace WaitingFunction

/-- The member is a waiting function. -/
def IsWaitingFunction (m : WaitingFunction) : Prop := m.mayBlock = true

/-- The member is a timed waiting function ([futures.state]/3). -/
def IsTimedWaitingFunction (m : WaitingFunction) : Prop :=
  m.IsWaitingFunction ∧ m.canTimeOut = true

/-- The member is a non-timed waiting function ([futures.state]/3). -/
def IsNonTimedWaitingFunction (m : WaitingFunction) : Prop :=
  m.IsWaitingFunction ∧ m.canTimeOut = false

/-- [futures.state]/3: every waiting function is timed or non-timed, and
never both. -/
theorem waitingFunction_classification (m : WaitingFunction) (hm : m.IsWaitingFunction) :
    m.IsTimedWaitingFunction ∨ m.IsNonTimedWaitingFunction := by
  cases h : m.canTimeOut
  · exact Or.inr ⟨hm, h⟩
  · exact Or.inl ⟨hm, h⟩

theorem timed_not_nonTimed (m : WaitingFunction) (h : m.IsTimedWaitingFunction) :
    ¬ m.IsNonTimedWaitingFunction := by
  intro h1
  rw [IsTimedWaitingFunction] at h
  rw [IsNonTimedWaitingFunction] at h1
  rw [h1.2] at h; exact Bool.noConfusion h.2

end WaitingFunction

/-! ## [futures.state]/4: asynchronous providers and return objects -/

/-- An asynchronous return object ([futures.state]/3): an object that reads
results from a shared state. `state x = none` is `valid() == false`. -/
class AsyncReturn (F : Type) where
  /-- The shared state the object refers to, if any. -/
  state : F → Option StateId

/-- `valid()`: the object refers to a shared state. -/
def AsyncReturn.valid (F : Type) [AsyncReturn F] (x : F) : Bool := (AsyncReturn.state x).isSome

/-- An asynchronous provider ([futures.state]/4): an object that provides a
result to a shared state. -/
class AsyncProvider (P : Type) where
  /-- The shared state of the object, if any. -/
  state : P → Option StateId
  /-- `valid()`. -/
  valid : P → Bool

/-! ## System: shared states and references to them -/

/-- All shared states of a program with a reference count: how many
asynchronous return objects and providers reference each state
([futures.state]/5). States are looked up by identity. -/
structure FutureSys (R : Type) where
  /-- The live shared states. -/
  state : StateId → Option (SharedState R) := fun _ => none
  /-- Reference counts of the states. -/
  refs : StateId → Nat := fun _ => 0
  /-- Whether a state was created by a call to `std::async` ([futures.state]/5). -/
  createdByAsync : StateId → Bool := fun _ => false
  deriving Inhabited

namespace FutureSys

/-- The state with identity `s`, if live. -/
def find? (sys : FutureSys R) (s : StateId) : Option (SharedState R) := sys.state s

/-- Reference count of `s`. -/
def refCount (sys : FutureSys R) (s : StateId) : Nat := sys.refs s

/-- Add one reference to `s`: a return object or provider starts referring to
the state. -/
def acquire (sys : FutureSys R) (s : StateId) : FutureSys R :=
  { sys with refs := fun s' => if s' = s then sys.refs s + 1 else sys.refs s' }

theorem acquire_refCount (sys : FutureSys R) (s : StateId) : (sys.acquire s).refCount s = sys.refCount s + 1 := by
  simp [acquire, refCount]

/-- Acquiring a reference does not change the state. -/
theorem acquire_find? (sys : FutureSys R) (s : StateId) : (sys.acquire s).find? s = sys.find? s := rfl

/-- Create a state `st` with identity `s` and one reference; `byAsync`
records whether it is created by `std::async`. -/
def create (sys : FutureSys R) (s : StateId) (st : SharedState R) (byAsync : Bool) : FutureSys R :=
  { sys with
    state := fun s' => if s' = s then some st else sys.state s',
    refs := fun s' => if s' = s then 1 else sys.refs s',
    createdByAsync := fun s' => if s' = s then byAsync else sys.createdByAsync s' }

theorem create_find? (sys : FutureSys R) (s : StateId) (st : SharedState R) (b : Bool) :
    (sys.create s st b).find? s = some st := by simp [create, find?]

theorem create_refCount (sys : FutureSys R) (s : StateId) (st : SharedState R) (b : Bool) :
    (sys.create s st b).refCount s = 1 := by simp [create, refCount]

/-- [futures.state]/5: "the return object or provider holds the last reference
to its shared state". -/
abbrev holdsLastReference (sys : FutureSys R) (s : StateId) : Prop := sys.refCount s = 1

/-- [futures.state]/5: the release of a shared state by an object: destroy
the state if this was the last reference, give up the reference, and report
whether the release may block. -/
def release (sys : FutureSys R) (s : StateId) : FutureSys R × Bool :=
  let last := sys.refCount s == 1
  ( { sys with
      state := fun s' => if last ∧ s' = s then none else sys.state s',
      refs := fun s' => if s' = s then sys.refs s - 1 else sys.refs s',
      createdByAsync := fun s' => if last ∧ s' = s then false else sys.createdByAsync s' },
    last ∧ sys.createdByAsync s ∧ ((sys.find? s).map (fun st => !st.isReady)).getD false )

/-- [futures.state]/5: "if the return object or provider holds the last
reference to its shared state, the shared state is destroyed". -/
theorem release_last_destroys (sys : FutureSys R) (s : StateId)
    (h : sys.holdsLastReference s) : (sys.release s).1.find? s = none := by
  simp [release, h, find?]

/-- A release that is not the last reference keeps the state. -/
theorem release_notLast_keeps (sys : FutureSys R) (s : StateId)
    (h : ¬ sys.holdsLastReference s) : (sys.release s).1.find? s = sys.find? s := by
  simp [release, h, find?]

/-- [futures.state]/5: "the return object or provider gives up its reference to
its shared state": one reference fewer. -/
theorem release_givesUpReference (sys : FutureSys R) (s : StateId) :
    (sys.release s).1.refCount s = sys.refCount s - 1 := by
  simp only [release, refCount]
  simp

/-- [futures.state]/5: the release "will not block for the shared state to
become ready, except that it may block if all of the following are true: the
shared state was created by a call to `std::async`, the shared state is not
yet ready, and this was the last reference to the shared state". -/
theorem release_mayBlock_iff (sys : FutureSys R) (s : StateId) :
    (sys.release s).2 = true ↔
      sys.holdsLastReference s ∧ sys.createdByAsync s = true ∧
        ∃ st, sys.find? s = some st ∧ st.isReady = false := by
  simp only [release]
  cases hl : sys.find? s with
  | none => simp
  | some st => simp

theorem release_mayBlock_notLast (sys : FutureSys R) (s : StateId)
    (h : ¬ sys.holdsLastReference s) : (sys.release s).2 = false := by
  simp only [release]
  simp [h]

theorem release_mayBlock_notAsync (sys : FutureSys R) (s : StateId)
    (h : sys.createdByAsync s = false) : (sys.release s).2 = false := by
  simp only [release]
  simp [h]

theorem release_mayBlock_ready (sys : FutureSys R) (s : StateId) (st : SharedState R)
    (hl : sys.find? s = some st) (hr : st.isReady = true) : (sys.release s).2 = false := by
  simp only [release]
  simp [hl, hr]

/-- Replace the state `s` by `f st` if it is live. -/
def modify (sys : FutureSys R) (s : StateId) (f : SharedState R → SharedState R) : FutureSys R :=
  { sys with state := fun s' => if s' = s then (sys.state s').map f else sys.state s' }

/-- Modifying a state leaves the reference counts unchanged. -/
theorem modify_refCount (sys : FutureSys R) (s : StateId) (f : SharedState R → SharedState R) (s' : StateId) :
    (sys.modify s f).refCount s' = sys.refCount s' := rfl

/-- Modifying one state leaves other states unchanged. -/
theorem modify_other (sys : FutureSys R) (s s' : StateId) (f : SharedState R → SharedState R) (h : s' ≠ s) :
    (sys.modify s f).find? s' = sys.find? s' := by
  simp only [modify, find?, if_neg h]

theorem modify_find? (sys : FutureSys R) (s : StateId) (st : SharedState R)
    (f : SharedState R → SharedState R) (hl : sys.find? s = some st) :
    (sys.modify s f).find? s = some (f st) := by
  simp only [modify, find?]
  simp only [find?] at hl
  rw [hl]; simp

/-- [futures.state]/6: "make its shared state ready": mark the state ready
and unblock the waiting agents. -/
def makeReady (sys : FutureSys R) (s : StateId) : FutureSys R :=
  sys.modify s SharedState.makeReady

theorem makeReady_find? (sys : FutureSys R) (s : StateId) (st : SharedState R)
    (hl : sys.find? s = some st) : (sys.makeReady s).find? s = some st.makeReady :=
  modify_find? _ _ _ _ hl

/-- The exception object of type `future_error` with error condition
`broken_promise`, as stored when a provider abandons its shared state
([futures.state]/7). -/
def brokenPromiseException (impl : FuturesImpl) : Exception where
  type := "future_error"
  what := impl.category.message (impl.errcValue FutureErrc.broken_promise)

/-- [futures.state]/7: "abandon its shared state": first, if that state is
not ready, store an exception object of type `future_error` with an error
condition of `broken_promise` within its shared state and make its shared
state ready; second, release its shared state. -/
def abandon (impl : FuturesImpl) (sys : FutureSys R) (s : StateId) : FutureSys R :=
  match sys.find? s with
  | some st =>
    if st.isReady then (sys.release s).1
    else
      ((sys.modify s (fun st' => { st' with result := .exceptionPending (some (FutureSys.brokenPromiseException impl)) })).makeReady s).release s |>.1
  | none => sys

/-- Abandoning a state that is already ready only releases it
([futures.state]/7). -/
theorem abandon_ready (impl : FuturesImpl) (sys : FutureSys R) (s : StateId) (st : SharedState R)
    (hl : sys.find? s = some st) (hr : st.isReady = true) :
    FutureSys.abandon impl sys s = (sys.release s).1 := by
  simp only [abandon, hl]
  simp [hr]

/-- Abandoning a state that is not ready stores the `broken_promise`
exception and makes the state ready before releasing it ([futures.state]/7). -/
theorem abandon_notReady (impl : FuturesImpl) (sys : FutureSys R) (s : StateId) (st : SharedState R)
    (hl : sys.find? s = some st) (hr : st.isReady = false)
    (hlast : ¬ sys.holdsLastReference s) :
    (FutureSys.abandon impl sys s).find? s =
      some (SharedState.makeReady { st with result := .exceptionPending (some (FutureSys.brokenPromiseException impl)) }) := by
  simp only [abandon, hl]
  simp only [hr, Bool.false_eq_true, ite_false]
  have hB : ¬ (((sys.modify s fun st' => { st' with result := Stored.exceptionPending (some (FutureSys.brokenPromiseException impl)) })).makeReady s).holdsLastReference s := by
    simp [holdsLastReference, refCount, makeReady, modify]
    exact hlast
  rw [release_notLast_keeps _ _ hB]
  exact makeReady_find? _ _ _ (modify_find? _ _ _ _ hl)

theorem abandon_notReady_ready (impl : FuturesImpl) (sys : FutureSys R) (s : StateId) (st : SharedState R)
    (hl : sys.find? s = some st) (hr : st.isReady = false)
    (hlast : ¬ sys.holdsLastReference s) : ∃ st', (FutureSys.abandon impl sys s).find? s = some st' ∧ st'.isReady := by
  refine ⟨_, abandon_notReady impl sys s st hl hr hlast, ?_⟩
  exact SharedState.makeReady_ready_of_stored _ rfl

/-- Abandoning releases the shared state ([futures.state]/7: "second, the
provider releases its shared state"): the reference count decreases by one
whether or not the state was ready. -/
theorem abandon_releases (impl : FuturesImpl) (sys : FutureSys R) (s : StateId) (st : SharedState R)
    (hl : sys.find? s = some st) :
    (FutureSys.abandon impl sys s).refCount s = sys.refCount s - 1 := by
  simp only [abandon, hl]
  split
  · exact release_givesUpReference _ _
  · exact release_givesUpReference _ _

end FutureSys
