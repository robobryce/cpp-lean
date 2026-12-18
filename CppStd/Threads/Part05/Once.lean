import CppStd.Threads.Part05.Locks
/-!
# Call once ([thread.once]): `once_flag` and `call_once`
-/

namespace CppStd.Threads.Part05

/-! ## `once_flag` ([thread.once.onceflag]) -/

/-- The internal state of a `once_flag`: no function has been called, an
active execution is in progress (the flag is "held" by a thread), or a
returning execution has completed. -/
inductive OnceState where
  /-- No function has been called. -/
  | notCalled
  /-- An active execution by `t` is in progress. -/
  | inProgress (t : Thread)
  /-- A returning execution has completed. -/
  | called
  deriving DecidableEq, Repr, Inhabited

/-- `std::once_flag`: an opaque data structure used by `call_once`
([thread.once.onceflag]/1). -/
structure OnceFlag where
  /-- Internal state. -/
  state : OnceState
  deriving DecidableEq, Repr

/-- The `constexpr once_flag() noexcept` constructor: the object's internal
state indicates that no function has been called ([thread.once.onceflag]/2
Ensures). Its construction is not synchronized (Sync). -/
def once_flag : OnceFlag := ⟨.notCalled⟩

theorem once_flag_notCalled : once_flag.state = .notCalled := rfl

/-- `once_flag` is not copyable ([thread.once.onceflag] synopsis). -/
def onceFlagCopyable : Bool := false

/-! ## `call_once` ([thread.once.callonce]) -/

/-- The outcome of invoking the callable: it returns or throws
(`INVOKE(std::forward<Callable>(func), std::forward<Args>(args)...)`). -/
inductive CallResult where
  /-- Returning execution. -/
  | returned
  /-- Exceptional execution: the exception propagates to the caller of
  `call_once`. -/
  | threw (e : Exception)
  deriving DecidableEq, Repr

/-- The classification of an execution of `call_once` ([thread.once.callonce]/2). -/
inductive Execution where
  /-- An active execution: it calls its `func`. -/
  | active (returned : Bool)
  /-- A passive execution: it does not call its `func`. -/
  | passive
  deriving DecidableEq, Repr

/-- `call_once(flag, func, args...)` executed by thread `t` on a flag in
state `s`, where `func` has outcome `r`: an active execution in states
`notCalled` and (for another thread) `inProgress`... the model below blocks
while another thread's active execution is in progress; a passive execution
returns immediately in state `called`. Returns the flag's new state. -/
def callOnce (t : Thread) (r : CallResult) (s : OnceState) : Outcome Unit (OnceState × Execution) :=
  match s with
  | .notCalled =>
    match r with
    | .returned => .returns () (.called, .active true)
    | .threw e => .throws e (.notCalled, .active false)
  | .inProgress u => if u = t then .returns () (.called, .active true) else .blocks
  | .called => .returns () (.called, .passive)

/-- A passive execution leaves the flag in state `called`: it returns without
calling `func`. -/
theorem callOnce_passive (t : Thread) (r : CallResult) :
    callOnce t r .called = .returns () (.called, .passive) := rfl

/-- In state `notCalled` the execution is active: it is neither passive
nor blocking. -/
theorem callOnce_notCalled_active (t : Thread) (r : CallResult) :
    callOnce t r .notCalled ≠ .returns () (.called, .passive) ∧ callOnce t r .notCalled ≠ .blocks := by
  refine ⟨?_, ?_⟩ <;> intro h <;> cases r <;> simp [callOnce] at h

/-- A returning execution leaves the flag in state `called`; every later
execution on the flag is passive, so it is the last active execution
([thread.once.callonce]/2). -/
theorem callOnce_returning_last_active (t : Thread) :
    callOnce t .returned .notCalled = .returns () (.called, .active true) := rfl

theorem callOnce_exceptional_state (t : Thread) (e : Exception) :
    callOnce t (.threw e) .notCalled = .throws e (.notCalled, .active false) := rfl

/-- After an exceptional execution the flag is still `notCalled`: a later
execution is active again. -/
theorem callOnce_exceptional_then_active (t u : Thread) (e : Exception) (r : CallResult) :
    callOnce t (.threw e) .notCalled = .throws e (.notCalled, .active false) ∧
      callOnce u r .notCalled ≠ .returns () (.called, .passive) := by
  refine ⟨rfl, ?_⟩
  intro h; cases r <;> simp [callOnce] at h

/-- The thread whose active execution is in progress completes it as a
returning execution; other threads block until then. -/
theorem callOnce_inProgress_owner (t : Thread) : callOnce t .returned (.inProgress t) = .returns () (.called, .active true) := by
  simp [callOnce]

theorem callOnce_inProgress_other (t u : Thread) (r : CallResult) (h : u ≠ t) :
    callOnce t r (.inProgress u) = .blocks := by
  simp [callOnce, h]

/-- A sequence of executions of `call_once` on one flag by threads
`tᵢ` with callable outcomes `rᵢ`, from initial state `s`: the states and
executions in order. The list stops at an execution that blocks (another
thread's active execution is in progress); such an execution completes
when that active execution completes. -/
def runOnce : List (Thread × CallResult) → OnceState → List (OnceState × Execution)
  | [], _ => []
  | (t, r) :: rest, s =>
    match callOnce t r s with
    | .returns _ (s', e) => (s', e) :: runOnce rest s'
    | .throws _ (s', e) => (s', e) :: runOnce rest s'
    | .blocks => []

/-- From state `called` every execution is passive and leaves the flag
`called`: there are passive executions only after a returning execution, and
the returning execution is the last active one ([thread.once.callonce]/2). -/
theorem runOnce_called (l : List (Thread × CallResult)) :
    runOnce l .called = l.map (fun _ => (.called, .passive)) := by
  induction l with
  | nil => rfl
  | cons h rest ih =>
    obtain ⟨t, r⟩ := h
    rw [runOnce, callOnce]
    simp only
    rw [ih]
    rfl

theorem passive_list_dropWhile (l : List (Thread × CallResult)) :
    (l.map (fun _ : Thread × CallResult => (.called, .passive))).dropWhile
      (fun se : OnceState × Execution => se.2 ≠ .active true) = [] := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.map_cons, List.dropWhile_cons_of_pos (by decide), ih]

theorem passive_list_filter (l : List (Thread × CallResult)) :
    (l.map (fun _ : Thread × CallResult => (.called, .passive))).filter
      (fun se : OnceState × Execution => se.2 = .active true) = [] := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.map_cons, List.filter_cons_of_neg (by decide), ih]

/-- Every execution after a returning execution is passive: the list of
executions, from the first returning execution onwards (exclusive), is
entirely passive. -/
theorem runOnce_after_returning (l : List (Thread × CallResult)) :
    ∀ s : OnceState, ((runOnce l s).dropWhile (fun se => se.2 ≠ .active true)).drop 1 |>.all
      (fun se => se.2 = .passive) := by
  induction l with
  | nil => intro s; cases s <;> rfl
  | cons h rest ih =>
    obtain ⟨t, r⟩ := h
    intro s
    cases s with
    | called =>
      rw [runOnce, callOnce]
      simp only
      rw [List.dropWhile_cons_of_pos (by decide), runOnce_called, passive_list_dropWhile]
      rfl
    | notCalled =>
      cases r with
      | returned =>
        rw [runOnce, callOnce]
        simp only
        rw [List.dropWhile_cons_of_neg (by decide), runOnce_called]
        simp
      | threw e =>
        rw [runOnce, callOnce]
        simp only
        rw [List.dropWhile_cons_of_pos (by decide)]
        simpa using ih .notCalled
    | inProgress u =>
      by_cases hut : u = t
      · rw [runOnce, callOnce, ite_eq_left hut]
        simp only
        rw [List.dropWhile_cons_of_neg (by decide), runOnce_called]
        simp
      · rw [runOnce, callOnce, ite_eq_right hut]; rfl

/-- At most one returning execution among all executions for a flag: after
the first returning execution every execution is passive
([thread.once.callonce]/2). -/
theorem runOnce_at_most_one_returning (l : List (Thread × CallResult)) :
    ∀ s : OnceState, ((runOnce l s).filter (fun se => se.2 = .active true)).length ≤ 1 := by
  induction l with
  | nil => intro s; simp [runOnce]
  | cons h rest ih =>
    obtain ⟨t, r⟩ := h
    intro s
    cases s with
    | called =>
      rw [runOnce, callOnce]
      simp only
      rw [List.filter_cons_of_neg (by decide), runOnce_called, passive_list_filter]
      simp
    | notCalled =>
      cases r with
      | returned =>
        rw [runOnce, callOnce]
        simp only
        rw [List.filter_cons_of_pos (by decide), runOnce_called, passive_list_filter]
        simp
      | threw e =>
        rw [runOnce, callOnce]
        simp only
        rw [List.filter_cons_of_neg (by decide)]
        simpa using ih .notCalled
    | inProgress u =>
      by_cases hut : u = t
      · rw [runOnce, callOnce, ite_eq_left hut]
        simp only
        rw [List.filter_cons_of_pos (by decide), runOnce_called, passive_list_filter]
        simp
      · rw [runOnce, callOnce, ite_eq_right hut]; simp

/-- Passive executions occur only if there is a returning execution: from the
initial state the first execution is active. -/
theorem runOnce_first_notCalled_active (l : List (Thread × CallResult)) :
    ∀ se ∈ (runOnce l .notCalled).take 1, se.2 ≠ .passive := by
  cases l with
  | nil => simp [runOnce]
  | cons h rest =>
    obtain ⟨t, r⟩ := h
    cases r <;> rw [runOnce, callOnce] <;> simp

end CppStd.Threads.Part05
