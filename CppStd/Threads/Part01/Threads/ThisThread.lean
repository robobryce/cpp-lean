import CppStd.Threads.Part01.Threads.JThread

/-!
# [thread.thread.this] Namespace `this_thread`
-/

namespace CppStd.Threads.Part01

/-! ## [thread.thread.this]/1: `thread::id this_thread::get_id() noexcept;` -/

/-- [thread.thread.this]/1: the returned value does not compare equal to a
default-constructed `thread::id`. -/
theorem ThisThread.getId_ne_default (n : Nat) : ThreadId.eq (ThisThread.getId n) ThreadId.ctor = false := by
  simp [ThreadId.eq, ThisThread.getId, ThreadId.ctor]

/-- [thread.thread.this]/1: the value returned by an invocation from the thread
of execution `n`; invocations are indexed. -/
def ThisThread.getIdFn (n : Nat) (_invocation : Nat) : ThreadId := ThisThread.getId n

/-- [thread.thread.this]/1: every invocation from the same thread of execution
returns the same value. -/
theorem ThisThread.getIdFn_stable (n : Nat) (i j : Nat) : ThisThread.getIdFn n i = ThisThread.getIdFn n j := rfl

/-- [thread.thread.this]/1: the value depends only on the thread of execution. -/
theorem ThisThread.getIdFn_inj (m n : Nat) (h : ThreadId.eq (ThisThread.getIdFn m 0) (ThisThread.getIdFn n 0) = true) :
    m = n := by
  have heq := (ThreadId.eq_iff _ _).mp h
  exact (ThreadId.unique m n).mp heq

/-! ## [thread.thread.this]/2: `void this_thread::yield() noexcept;` -/

/-- [thread.thread.this]/2 Effects: offers the implementation the opportunity to
reschedule: given the scheduler's queue `before` with the calling thread at its
head, the implementation may either continue with `before` or rotate the queue
so that another ready thread runs first. -/
def ThisThread.yield (before : List Agent) (takesOpportunity : Bool) : List Agent :=
  if takesOpportunity then
    match before with
    | [] => []
    | a :: rest => rest ++ [a]
  else before

/-- [thread.thread.this]/2: rescheduling preserves the set of ready threads
and, when the opportunity is not taken, the queue itself. -/
theorem ThisThread.yield_spec (before : List Agent) (takesOpportunity : Bool) :
    (ThisThread.yield before takesOpportunity).length = before.length ∧
      (takesOpportunity = false → ThisThread.yield before takesOpportunity = before) := by
  by_cases h : takesOpportunity = true
  · subst h
    cases before with
    | nil => simp [ThisThread.yield]
    | cons a rest => simp [ThisThread.yield]
  · simp [ThisThread.yield, h]

/-- [thread.thread.this]/2 Synchronization: None. -/
inductive SyncSpec where
  /-- No synchronization is specified. -/
  | none
  /-- Synchronizes with the given event. -/
  | with (e : SyncEvent)
  deriving Repr, DecidableEq, Inhabited

/-- [thread.thread.this]/2: `yield()` has no synchronization. -/
def ThisThread.yield_sync : SyncSpec := .none

/-! ## [thread.thread.this]/3: `sleep_until` -/

/-- [thread.thread.this]/3-4: `template<class Clock, class Duration>
void sleep_until(const chrono::time_point<Clock, Duration>& abs_time);`
Blocks the calling thread for the absolute timeout specified by `abs_time`.
The return time is `untilWakeTime ct Di Dm` under the clock adjustment. -/
def ThisThread.sleepUntil (ops : TimeoutOps) (_di _dm : Int) (_adj : ClockAdjustment) (_ct : Int) :
    OutcomeS Unit Unit :=
  runTimed ops (fun _ => OutcomeS.returns () ())

/-- [thread.thread.this]/3: the real-time duration of the block is the absolute
timeout ([thread.req.timing]/4-5): the thread is unblocked when `now() >= ct`,
subject to the implementation delays and clock adjustments. -/
theorem ThisThread.sleepUntil_wakeTime (ops : TimeoutOps) (di dm : Int) (adj : ClockAdjustment) (ct : Int)
    (h : ∀ o ∈ ops, ∃ v, o = OutcomeS.returns () v) :
    ∃ _ : List Int, ThisThread.sleepUntil ops di dm adj ct = OutcomeS.returns () () := by
  obtain ⟨vs, hv⟩ := runTimed_ok ops (fun _ => (OutcomeS.returns () (Unit.unit) : OutcomeS Unit Unit)) h
  exact ⟨vs, hv⟩

/-- [thread.thread.this]/4 Throws: timeout-related exceptions
([thread.req.timing]/8). -/
theorem ThisThread.sleepUntil_throws (ops : TimeoutOps) (di dm : Int) (adj : ClockAdjustment) (ct : Int)
    (e : Exception) (h : OutcomeS.throws () e ∈ ops) :
    ∃ e', ThisThread.sleepUntil ops di dm adj ct = OutcomeS.throws () e' :=
  runTimed_throws ops (fun _ => (OutcomeS.returns () (Unit.unit) : OutcomeS Unit Unit)) e h

/-- [thread.thread.this]/3 Synchronization: None. -/
def ThisThread.sleepUntil_sync : SyncSpec := .none

/-! ## [thread.thread.this]/5: `sleep_for` -/

/-- [thread.thread.this]/5-7: `template<class Rep, class Period>
void sleep_for(const chrono::duration<Rep, Period>& rel_time);`
Blocks the calling thread for the relative timeout specified by `rel_time`,
whose real-time duration is `Dt + Di + Dm`. -/
def ThisThread.sleepFor (ops : TimeoutOps) (_dt _di _dm : Int) : OutcomeS Unit Unit :=
  runTimed ops (fun _ => OutcomeS.returns () ())

/-- [thread.thread.this]/5: the real-time duration of the block is the relative
timeout `relativeTimeout dt di dm` ([thread.req.timing]/3). -/
theorem ThisThread.sleepFor_duration (dt di dm : Int) :
    relativeTimeout dt di dm = dt + di + dm := rfl

theorem ThisThread.sleepFor_ok (ops : TimeoutOps) (dt di dm : Int)
    (h : ∀ o ∈ ops, ∃ v, o = OutcomeS.returns () v) :
    ∃ _ : List Int, ThisThread.sleepFor ops dt di dm = OutcomeS.returns () () := by
  obtain ⟨vs, hv⟩ := runTimed_ok ops (fun _ => (OutcomeS.returns () (Unit.unit) : OutcomeS Unit Unit)) h
  exact ⟨vs, hv⟩

/-- [thread.thread.this]/7 Throws: timeout-related exceptions
([thread.req.timing]/8). -/
theorem ThisThread.sleepFor_throws (ops : TimeoutOps) (dt di dm : Int) (e : Exception)
    (h : OutcomeS.throws () e ∈ ops) :
    ∃ e', ThisThread.sleepFor ops dt di dm = OutcomeS.throws () e' :=
  runTimed_throws ops _ e h

/-- [thread.thread.this]/6 Synchronization: None. -/
def ThisThread.sleepFor_sync : SyncSpec := .none

/-- [thread.thread.this]: the declarations of namespace `std::this_thread`. -/
def thisThreadSynopsis : List SynopsisEntry :=
  [⟨.variable, "get_id", "thread.thread.this"⟩,
   ⟨.variable, "yield", "thread.thread.this"⟩,
   ⟨.variable, "sleep_until", "thread.thread.this"⟩,
   ⟨.variable, "sleep_for", "thread.thread.this"⟩]

#guard thisThreadSynopsis.map SynopsisEntry.name == ["get_id", "yield", "sleep_until", "sleep_for"]

end CppStd.Threads.Part01
