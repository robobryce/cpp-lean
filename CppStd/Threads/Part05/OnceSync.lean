import CppStd.Threads.Part05.Once
/-!
# Synchronization of `call_once` ([thread.once.callonce]/3) and the example (/5)

The executions of `call_once` on one flag are recorded as a history of
events: the start of an execution, the completion of an active execution
(returning or exceptional) and the return from a passive execution. The
draft's synchronization clause is stated on this history: all active
executions occur in a total order, the completion of an active execution
synchronizes with the start of the next active one, and the returning
execution synchronizes with the return from every passive execution.
-/

namespace CppStd.Threads.Part05

/-- An event in the history of the executions of `call_once` on one flag. -/
inductive OnceEvent where
  /-- An execution by thread `t` starts. -/
  | start (t : Thread)
  /-- A passive execution by `t` returns. -/
  | passiveReturn (t : Thread)
  /-- The active execution by `t` completes: it returned if `returned`,
  otherwise it threw. -/
  | complete (t : Thread) (returned : Bool)
  deriving DecidableEq, Repr

/-- The events of one completed execution. -/
def onceEventsOf (t : Thread) (e : Execution) : List OnceEvent :=
  OnceEvent.start t ::
    match e with
    | .passive => [OnceEvent.passiveReturn t]
    | .active r => [OnceEvent.complete t r]

/-- The history of a sequence of executions on one flag, in order: the
single total order in which the executions occur. An execution that blocks
(because another thread's active execution is in progress) contributes its
start only; the history stops there. -/
def onceEvents : List (Thread × CallResult) → OnceState → List OnceEvent
  | [], _ => []
  | (t, r) :: rest, s =>
      match callOnce t r s with
      | .returns _ (s', e) => onceEventsOf t e ++ onceEvents rest s'
      | .throws _ (s', e) => onceEventsOf t e ++ onceEvents rest s'
      | .blocks => [OnceEvent.start t]

/-- `u` occurs before `e` in the history `tr`: some occurrence of `u`
precedes some occurrence of `e`. -/
def OccursBefore (tr : List OnceEvent) (u e : OnceEvent) : Prop :=
  ∃ p q, tr = p ++ u :: q ∧ e ∈ q

/-- Something that occurs before an event of a suffix also occurs before
it in the whole history. -/
theorem OccursBefore.append_right (x : List OnceEvent) {q : List OnceEvent} {u e : OnceEvent}
    (h : OccursBefore q u e) : OccursBefore (x ++ q) u e := by
  obtain ⟨p, q', hq, he⟩ := h
  exact ⟨x ++ p, q', by rw [List.append_assoc, hq], he⟩

/-- An event of a prefix occurs before every event of the suffix. -/
theorem OccursBefore.append_left {x : List OnceEvent} {q : List OnceEvent} {u e : OnceEvent}
    (hu : u ∈ x) (he : e ∈ q) : OccursBefore (x ++ q) u e := by
  obtain ⟨p, q', hx⟩ := List.append_of_mem hu
  refine ⟨p, q' ++ q, ?_, List.mem_append_right _ he⟩
  rw [hx, List.append_assoc, List.cons_append]

/-- The head of a history occurs before every event of the tail. -/
theorem OccursBefore.cons_left {a : OnceEvent} {q : List OnceEvent} {u e : OnceEvent}
    (hu : u = a) (he : e ∈ q) : OccursBefore (a :: q) u e := by
  subst hu
  exact ⟨[], q, rfl, he⟩

/-- Two distinct events of a history are ordered: one occurs before the
other. Together with the list order this is the total order of
[thread.once.callonce]/3. -/
theorem OccursBefore.total (tr : List OnceEvent) {e e' : OnceEvent} (he : e ∈ tr)
    (he' : e' ∈ tr) (hne : e ≠ e') : OccursBefore tr e e' ∨ OccursBefore tr e' e := by
  induction tr with
  | nil => simp at he
  | cons a l ih =>
    by_cases ha : e = a
    · subst ha
      have h' : e' ∈ l := by
        rcases List.mem_cons.mp he' with h | h
        · exact absurd h.symm hne
        · exact h
      exact Or.inl (OccursBefore.cons_left rfl h')
    · have he_l : e ∈ l := (List.mem_cons.mp he).resolve_left ha
      by_cases ha' : e' = a
      · subst ha'
        exact Or.inr (OccursBefore.cons_left rfl he_l)
      · have he'_l : e' ∈ l := (List.mem_cons.mp he').resolve_left ha'
        rcases ih he_l he'_l with h | h
        · exact Or.inl (h.append_right [a])
        · exact Or.inr (h.append_right [a])

/-- The events of the history of executions on a flag in state `called`
are starts and passive returns only. -/
theorem mem_onceEvents_called (l : List (Thread × CallResult)) {e : OnceEvent}
    (h : e ∈ onceEvents l .called) : (∃ t, e = OnceEvent.start t) ∨ ∃ t, e = OnceEvent.passiveReturn t := by
  induction l with
  | nil => exact absurd h (by simp [onceEvents])
  | cons p rest ih =>
    obtain ⟨t, r⟩ := p
    simp only [onceEvents, callOnce_passive, onceEventsOf] at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, List.mem_singleton.mp h⟩
    · exact ih h

/-- From state `called` every execution is passive: the history is the
start and passive return of each execution in order. -/
theorem onceEvents_called (l : List (Thread × CallResult)) :
    onceEvents l .called = l.flatMap (fun (t, _) => [OnceEvent.start t, OnceEvent.passiveReturn t]) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨t, r⟩ := p
    simp only [onceEvents, callOnce_passive, onceEventsOf, ih, List.flatMap_cons]

/-- An execution is active: it calls its `func` and completes, returning
or throwing. -/
def IsActive (o : Outcome Unit (OnceState × Execution)) : Prop :=
  (∃ s' r, o = .returns () (s', .active r)) ∨ (∃ e s' r, o = .throws e (s', .active r))

/-- The thread whose active execution is in progress completes it as a
returning execution, whatever the recorded outcome of its callable. -/
theorem callOnce_inProgress_owner' (t : Thread) (r : CallResult) :
    callOnce t r (.inProgress t) = .returns () (.called, .active true) := by
  simp [callOnce]

/-- From the initial state the execution is active. -/
theorem callOnce_notCalled_isActive (t : Thread) (r : CallResult) :
    IsActive (callOnce t r .notCalled) := by
  cases r with
  | returned => exact Or.inl ⟨_, _, rfl⟩
  | threw e => exact Or.inr ⟨_, _, _, rfl⟩

/-- The first execution from the initial state that returns is recorded as
a start followed by its returning completion; every later execution is
passive and returns afterwards. -/
theorem onceEvents_returning (t : Thread) (rest : List (Thread × CallResult)) :
    onceEvents ((t, .returned) :: rest) .notCalled =
      [OnceEvent.start t, OnceEvent.complete t true] ++ onceEvents rest .called := by
  simp only [onceEvents, callOnce_returning_last_active, onceEventsOf]

/-- In a history consisting of a returning completion followed by passive
executions only, the returning completion occurs before every passive
return. -/
theorem returning_before_passive (a : Thread) (rest : List (Thread × CallResult))
    (tr : List OnceEvent)
    (htr : tr = [OnceEvent.start a, OnceEvent.complete a true] ++ onceEvents rest .called)
    (t u : Thread) (hcomp : OnceEvent.complete t true ∈ tr)
    (hpass : OnceEvent.passiveReturn u ∈ tr) :
    OccursBefore tr (OnceEvent.complete t true) (OnceEvent.passiveReturn u) := by
  rw [htr] at hcomp hpass ⊢
  rcases List.mem_append.mp hcomp with h | h
  · rcases List.mem_cons.mp h with h | h
    · simp at h
    · rw [List.mem_singleton.mp h]
      refine OccursBefore.append_left (x := [OnceEvent.start a, OnceEvent.complete a true])
        (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      rcases List.mem_append.mp hpass with h | h
      · simp at h
      · exact h
  · rcases mem_onceEvents_called rest h with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h

/-- A returning completion precedes every passive return of the history
([thread.once.callonce]/3: "the returning execution synchronizes with the
return from all passive executions"). -/
theorem onceEvents_returning_before_passive (l : List (Thread × CallResult)) :
    ∀ (s : OnceState) (t u : Thread), OnceEvent.complete t true ∈ onceEvents l s →
      OnceEvent.passiveReturn u ∈ onceEvents l s →
        OccursBefore (onceEvents l s) (OnceEvent.complete t true) (OnceEvent.passiveReturn u) := by
  induction l with
  | nil => intro s t u h; cases s <;> simp [onceEvents] at h
  | cons p rest ih =>
    obtain ⟨t₀, r⟩ := p
    intro s t u hcomp hpass
    cases s with
    | called =>
      rcases mem_onceEvents_called ((t₀, r) :: rest) hcomp with ⟨t', ht⟩ | ⟨t', ht⟩
      · injection ht
      · injection ht
    | notCalled =>
      cases r with
      | returned =>
        exact returning_before_passive t₀ rest _ (onceEvents_returning t₀ rest) t u hcomp hpass
      | threw e =>
        simp only [onceEvents, callOnce_exceptional_state, onceEventsOf, List.cons_append,
          List.nil_append] at hcomp hpass
        rcases List.mem_cons.mp hcomp with h | hcomp
        · simp at h
        rcases List.mem_cons.mp hcomp with h | hcomp
        · simp at h
        rcases List.mem_cons.mp hpass with h | hpass
        · simp at h
        rcases List.mem_cons.mp hpass with h | hpass
        · simp at h
        exact (ih .notCalled t u hcomp hpass).append_right _
    | inProgress w =>
      by_cases hw : w = t₀
      · subst hw
        have hcomp₀ := hcomp
        have hpass₀ := hpass
        have htr : onceEvents ((w, r) :: rest) (OnceState.inProgress w) =
            [OnceEvent.start w, OnceEvent.complete w true] ++ onceEvents rest .called := by
          simp only [onceEvents, callOnce_inProgress_owner', onceEventsOf, List.cons_append,
            List.nil_append]
        simp only [onceEvents, callOnce_inProgress_owner', onceEventsOf, List.cons_append,
          List.nil_append] at hcomp hpass
        rcases List.mem_cons.mp hcomp with h | hcomp
        · simp at h
        rcases List.mem_cons.mp hcomp with h | hcomp
        · exact returning_before_passive w rest _ htr t u hcomp₀ hpass₀
        rcases List.mem_cons.mp hpass with h | hpass
        · simp at h
        rcases List.mem_cons.mp hpass with h | hpass
        · simp at h
        rw [htr]
        exact (ih .called t u hcomp hpass).append_right _
      · rw [onceEvents, callOnce_inProgress_other t₀ w r hw] at hcomp
        simp at hcomp

/-- A synchronizes-with pair of the history: the completion of an active
execution and the start of the next active execution, or the returning
completion and the return from a passive execution
([thread.once.callonce]/3). -/
def OnceSyncPair (u e : OnceEvent) : Prop :=
  (∃ t, u = OnceEvent.complete t false ∧ ∃ t', e = OnceEvent.start t') ∨
    (∃ t, u = OnceEvent.complete t true ∧ ∃ t', e = OnceEvent.passiveReturn t')

/-- `u` synchronizes with `e` in the history `tr`: they form a
synchronizing pair and `u` occurs before `e`. -/
def OnceSynchronizesWith (tr : List OnceEvent) (u e : OnceEvent) : Prop :=
  OccursBefore tr u e ∧ OnceSyncPair u e

/-- The returning execution synchronizes with the return from every
passive execution of the history ([thread.once.callonce]/3). -/
theorem once_returning_syncs_with_passive (l : List (Thread × CallResult)) (s : OnceState) (t u : Thread)
    (hcomp : OnceEvent.complete t true ∈ onceEvents l s)
    (hpass : OnceEvent.passiveReturn u ∈ onceEvents l s) :
    OnceSynchronizesWith (onceEvents l s) (OnceEvent.complete t true) (OnceEvent.passiveReturn u) :=
  ⟨onceEvents_returning_before_passive l s t u hcomp hpass, Or.inr ⟨t, rfl, u, rfl⟩⟩

/-- The completion of an exceptional active execution is followed in the
history by the start of the next execution, which is active, and
synchronizes with it ([thread.once.callonce]/3: "completion of an active
execution synchronizes with the start of the next one in this total
order"). -/
theorem once_exceptional_syncs_with_next (t : Thread) (e : Exception) (t' : Thread)
    (r : CallResult) (rest : List (Thread × CallResult)) :
    ∃ q, onceEvents ((t, .threw e) :: (t', r) :: rest) .notCalled =
        [OnceEvent.start t, OnceEvent.complete t false, OnceEvent.start t'] ++ q ∧
      IsActive (callOnce t' r .notCalled) ∧
      OnceSynchronizesWith (onceEvents ((t, .threw e) :: (t', r) :: rest) .notCalled)
        (OnceEvent.complete t false) (OnceEvent.start t') := by
  have hsplit : onceEvents ((t, .threw e) :: (t', r) :: rest) .notCalled =
      [OnceEvent.start t, OnceEvent.complete t false] ++ onceEvents ((t', r) :: rest) .notCalled := by
    simp only [onceEvents, callOnce_exceptional_state, onceEventsOf]
  have hhead : ∀ q, onceEvents ((t', r) :: rest) .notCalled = OnceEvent.start t' :: q →
      ∃ q', onceEvents ((t, .threw e) :: (t', r) :: rest) .notCalled =
        [OnceEvent.start t, OnceEvent.complete t false, OnceEvent.start t'] ++ q' ∧
        OnceSynchronizesWith (onceEvents ((t, .threw e) :: (t', r) :: rest) .notCalled)
          (OnceEvent.complete t false) (OnceEvent.start t') := by
    intro q hq
    have htr : onceEvents ((t, .threw e) :: (t', r) :: rest) .notCalled =
        [OnceEvent.start t] ++ OnceEvent.complete t false :: OnceEvent.start t' :: q := by
      rw [hsplit, hq]
      rfl
    refine ⟨q, htr, ⟨[OnceEvent.start t], OnceEvent.start t' :: q, htr, List.mem_cons_self⟩,
      Or.inl ⟨t, rfl, t', rfl⟩⟩
  cases r with
  | returned =>
    obtain ⟨q, hq, hsync⟩ := hhead _ (by simp only [onceEvents, callOnce_returning_last_active,
      onceEventsOf, List.cons_append, List.nil_append]; rfl)
    exact ⟨q, hq, Or.inl ⟨_, _, rfl⟩, hsync⟩
  | threw e' =>
    obtain ⟨q, hq, hsync⟩ := hhead _ (by simp only [onceEvents, callOnce_exceptional_state,
      onceEventsOf, List.cons_append, List.nil_append]; rfl)
    exact ⟨q, hq, Or.inr ⟨_, _, _, rfl⟩, hsync⟩

/-! ## The example ([thread.once.callonce]/5) -/

/-- The example of [thread.once.callonce]/5: a global flag called by `f`
twice, a function-local flag `flag2` and a member flag `verified`. Each
first execution is active and returning; later executions are passive. -/
theorem callOnce_example :
    runOnce [(1, .returned), (2, .returned)] .notCalled = [(.called, .active true), (.called, .passive)] ∧
      runOnce [(3, .returned)] .notCalled = [(.called, .active true)] ∧
      onceEvents [(1, .returned), (2, .returned)] .notCalled =
        [OnceEvent.start 1, OnceEvent.complete 1 true, OnceEvent.start 2, OnceEvent.passiveReturn 2] ∧
      OnceSynchronizesWith (onceEvents [(1, .returned), (2, .returned)] .notCalled)
        (OnceEvent.complete 1 true) (OnceEvent.passiveReturn 2) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  refine once_returning_syncs_with_passive _ _ _ _ ?_ ?_
  · simp only [onceEvents_returning]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · simp only [onceEvents_returning, onceEvents_called, List.flatMap_cons]
    decide

/-- In the example the function object `initializer()` and the member
function `&information::verifier` are invoked exactly once: the number of
active executions per flag is one. -/
theorem callOnce_example_active_once :
    ((runOnce [(1, .returned), (2, .returned)] .notCalled).filter
      (fun se => se.2 = .active true)).length = 1 := by decide

end CppStd.Threads.Part05
