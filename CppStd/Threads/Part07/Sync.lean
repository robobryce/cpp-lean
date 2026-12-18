import CppStd.Threads.Part07.State

/-!
# Synchronization of shared states ([futures.state]/9–11, [futures.async]/3)

Events of a program execution concerning shared states, the order of events
in a trace, the "synchronizes with" pairs the draft states, and the
happens-before relation they induce ([intro.races]).
-/

namespace CppStd.Threads.Part07

/-- An access to the result of a shared state ([futures.state]/11). -/
inductive AccessKind where
  /-- A read-only operation. -/
  | read
  /-- A modification. -/
  | modify
  deriving Repr, DecidableEq, Inhabited

/-- An access to a shared state's result by some thread. -/
structure Access where
  /-- The thread performing the access. -/
  thread : ThreadId
  /-- The shared state whose result is accessed. -/
  state : StateId
  /-- Read or modify. -/
  kind : AccessKind
  /-- The object accessed: e.g. the stored value, or the state itself. -/
  object : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [intro.races]/21: two accesses conflict if they touch the same object and
at least one is a modification. -/
def Access.conflicts (a b : Access) : Prop :=
  a.object = b.object ∧ (a.kind = AccessKind.modify ∨ b.kind = AccessKind.modify)

/-- Two accesses to the result of the same shared state ([futures.state]/11). -/
def Access.sameState (a b : Access) : Prop := a.state = b.state

/-- [futures.state]/11: access to the result of the same shared state may
conflict. -/
theorem sameState_mayConflict : ∃ a b : Access, a.sameState b ∧ a.conflicts b :=
  ⟨⟨0, 5, .modify, 0⟩, ⟨1, 5, .read, 0⟩, rfl, ⟨rfl, Or.inl rfl⟩⟩

/-- Read-only operations never conflict ([futures.state]/11 note: "concurrent
accesses ... must either use read-only operations or provide additional
synchronization"). -/
theorem reads_do_not_conflict (a b : Access) (ha : a.kind = AccessKind.read)
    (hb : b.kind = AccessKind.read) : ¬ a.conflicts b := by
  intro ⟨_, h⟩
  cases h with
  | inl h => rw[ha] at h; exact AccessKind.noConfusion h
  | inr h => rw[hb] at h; exact AccessKind.noConfusion h

/-- Events of an execution that concern shared states. -/
inductive Event where
  /-- A call that successfully sets the stored result of `s`
  ([futures.state]/9). -/
  | setResult (s : StateId)
  /-- The storage of a result (normal or exceptional) into `s`. -/
  | storeResult (s : StateId)
  /-- A call that successfully detects that `s` is ready. -/
  | detectReady (s : StateId)
  /-- The successful return from a call to a waiting function on `s`. -/
  | waitReturn (s : StateId)
  /-- The destruction of an object of thread storage duration ([basic.stc.thread]). -/
  | destroyThreadObj (o : ThreadObject)
  /-- A provider makes `s` ready ([futures.state]/6). -/
  | makeReady (s : StateId)
  /-- The invocation of `std::async` that creates `s` ([futures.async]/3). -/
  | asyncCall (s : StateId)
  /-- The invocation of the function `f` by `async` ([futures.async]/3). -/
  | invokeF (s : StateId)
  /-- The completion of `f`. -/
  | completeF (s : StateId)
  /-- The completion of the thread associated with `s` ([futures.async]/3). -/
  | threadComplete (s : StateId)
  /-- The return from a function that releases `s` ([futures.state]/5). -/
  | release (s : StateId)
  /-- An access to the result of `s` ([futures.state]/11). -/
  | access (a : Access)
  deriving Repr, DecidableEq, Inhabited

/-! ## Traces -/

/-- A trace of an execution: the events in the order they occur. -/
abbrev Trace := List Event

/-- `a` occurs before `b` in the trace: both occur and `a` comes first. -/
def Trace.OccursBefore (tr : Trace) (a b : Event) : Prop :=
  a ∈ tr ∧ b ∈ tr ∧ tr.idxOf a < tr.idxOf b

theorem Trace.OccursBefore.trans {tr : Trace} {a b c : Event} (h1 : tr.OccursBefore a b)
    (h2 : tr.OccursBefore b c) : tr.OccursBefore a c :=
  ⟨h1.1, h2.2.1, Nat.lt_trans h1.2.2 h2.2.2⟩

/-! ## [futures.state]/9: synchronization of setting and detecting a result -/

/-- The detection `det` results from the setting `set`: both concern the same
shared state, the detection occurs after the setting, and no other setting
of that state's result occurs in between. -/
def ResultsFrom (tr : Trace) (set det : Event) : Prop :=
  ∃ s, set = Event.setResult s ∧ det = Event.detectReady s ∧ tr.OccursBefore set det ∧
    ∀ e ∈ tr, e = Event.setResult s → tr.OccursBefore e set ∨ tr.OccursBefore det e

/-- [futures.async]/3: the function that detects the ready status of `s` first,
or the last function that releases `s`, whichever happens first. -/
def Trace.asyncSyncTarget (tr : Trace) (s : StateId) : Option Event :=
  let isDetect (e : Event) : Bool := e == Event.detectReady s
  let isRelease (e : Event) : Bool := e == Event.release s
  match tr.find? isDetect, tr.reverse.find? isRelease with
  | some d, some r => if tr.idxOf d ≤ tr.idxOf r then some d else some r
  | some d, none => some d
  | none, some r => some r
  | none, none => none

theorem asyncSyncTarget_find? (tr : Trace) (s : StateId) :
    tr.asyncSyncTarget s = (
      match tr.find? (· == Event.detectReady s), tr.reverse.find? (· == Event.release s) with
      | some d, some r => if tr.idxOf d ≤ tr.idxOf r then some d else some r
      | some d, none => some d
      | none, some r => some r
      | none, none => none) := rfl

/-- "Synchronizes with" ([intro.multithread], [futures.state]/9,
[futures.async]/3) between two events of a trace. -/
inductive SynchronizesWith (tr : Trace) : Event → Event → Prop where
  /-- [futures.state]/9: a call that successfully sets the stored result of a
  shared state synchronizes with a call that successfully detects the ready
  state resulting from that setting. -/
  | set_detect (set det : Event) : ResultsFrom tr set det → SynchronizesWith tr set det
  /-- [futures.state]/9: the storage of the result (whether normal or
  exceptional) into the shared state synchronizes with the successful return
  from a call to a waiting function on the shared state. -/
  | store_waitReturn (s : StateId) :
      SynchronizesWith tr (Event.storeResult s) (Event.waitReturn s)
  /-- [futures.async]/3: the invocation of `async` synchronizes with the
  invocation of `f`. -/
  | async_invoke (s : StateId) : SynchronizesWith tr (Event.asyncCall s) (Event.invokeF s)
  /-- [futures.async]/3: the completion of the associated thread synchronizes
  with the return from the function that detects the ready status first. -/
  | threadComplete_detect (s : StateId) :
      tr.asyncSyncTarget s = some (Event.detectReady s) →
      SynchronizesWith tr (Event.threadComplete s) (Event.detectReady s)
  /-- [futures.async]/3: ... or with the return from the last function that
  releases the shared state, whichever happens first. -/
  | threadComplete_release (s : StateId) :
      tr.asyncSyncTarget s = some (Event.release s) →
      SynchronizesWith tr (Event.threadComplete s) (Event.release s)

/-- The target of the thread-completion synchronization is a detection or a
release of the same state, and it occurs in the trace. -/
theorem asyncSyncTarget_spec (tr : Trace) (s : StateId) (e : Event)
    (h : tr.asyncSyncTarget s = some e) :
    (e = Event.detectReady s ∧ e ∈ tr) ∨ (e = Event.release s ∧ e ∈ tr) := by
  rw [asyncSyncTarget_find?] at h
  have hd : ∀ d, tr.find? (· == Event.detectReady s) = some d → d = Event.detectReady s ∧ d ∈ tr :=
    fun d hd => ⟨by simpa using List.find?_some hd, List.mem_of_find?_eq_some hd⟩
  have hr : ∀ r, tr.reverse.find? (· == Event.release s) = some r →
      r = Event.release s ∧ r ∈ tr := fun r hr =>
      ⟨by simpa using List.find?_some hr, List.mem_reverse.1 (List.mem_of_find?_eq_some hr)⟩
  cases hdm : tr.find? (· == Event.detectReady s) with
  | none =>
    cases hrm : tr.reverse.find? (· == Event.release s) with
    | none => rw [hdm, hrm] at h; exact absurd h (by simp)
    | some r =>
      simp only [hdm, hrm, Option.some.injEq] at h
      exact Or.inr (h ▸ hr r hrm)
  | some d =>
    cases hrm : tr.reverse.find? (· == Event.release s) with
    | none =>
      simp only [hdm, hrm, Option.some.injEq] at h
      exact Or.inl (h ▸ hd d hdm)
    | some r =>
      simp only [hdm, hrm] at h
      by_cases hle : tr.idxOf d ≤ tr.idxOf r
      · simp only [hle, ite_true] at h
        simp only [Option.some.injEq] at h
        exact Or.inl (h ▸ hd d hdm)
      · simp only [hle, ite_false] at h
        simp only [Option.some.injEq] at h
        exact Or.inr (h ▸ hr r hrm)

/-- If no waiting function ever detects `s` ready, the target is the last
release. -/
theorem asyncSyncTarget_noDetect (tr : Trace) (s : StateId)
    (hnd : ∀ e ∈ tr, e ≠ Event.detectReady s) (r : Event)
    (hr : tr.reverse.find? (· == Event.release s) = some r) :
    tr.asyncSyncTarget s = some r := by
  have hd : tr.find? (· == Event.detectReady s) = none := by
    rw [List.find?_eq_none]
    intro e he
    simp [hnd e he]
  simp [Trace.asyncSyncTarget, hd, hr]

/-- If no function releases `s`, the target is the first detection. -/
theorem asyncSyncTarget_noRelease (tr : Trace) (s : StateId)
    (hnr : tr.reverse.find? (· == Event.release s) = none) (d : Event)
    (hd : tr.find? (· == Event.detectReady s) = some d) :
    tr.asyncSyncTarget s = some d := by
  simp [Trace.asyncSyncTarget, hd, hnr]

/-- If the first detection occurs no later than the last release, the target
is the detection ("whichever happens first"). -/
theorem asyncSyncTarget_firstDetect (tr : Trace) (s : StateId) (d r : Event)
    (hd : tr.find? (· == Event.detectReady s) = some d)
    (hr : tr.reverse.find? (· == Event.release s) = some r)
    (hle : tr.idxOf d ≤ tr.idxOf r) : tr.asyncSyncTarget s = some d := by
  simp [Trace.asyncSyncTarget, hd, hr, hle]

/-- If the last release occurs strictly before the first detection, the target
is the release. -/
theorem asyncSyncTarget_lastRelease (tr : Trace) (s : StateId) (d r : Event)
    (hd : tr.find? (· == Event.detectReady s) = some d)
    (hr : tr.reverse.find? (· == Event.release s) = some r)
    (hlt : tr.idxOf r < tr.idxOf d) : tr.asyncSyncTarget s = some r := by
  simp [Trace.asyncSyncTarget, hd, hr, Nat.not_le.2 hlt]

/-! ## Happens before ([intro.races]) -/

/-- Happens before ([intro.races]/7): sequenced before, or synchronizes with,
or transitive. `seq` is the "is sequenced before" relation of the program. -/
inductive HappensBefore (seq : Event → Event → Prop) (tr : Trace) : Event → Event → Prop where
  /-- `a` is sequenced before `b`. -/
  | sequenced (a b : Event) : seq a b → HappensBefore seq tr a b
  /-- `a` synchronizes with `b`. -/
  | sync (a b : Event) : SynchronizesWith tr a b → HappensBefore seq tr a b
  /-- Transitivity. -/
  | trans (a b c : Event) : HappensBefore seq tr a b → HappensBefore seq tr b c →
      HappensBefore seq tr a c

/-! ## [futures.state]/10: thread storage duration and thread exit -/

/-- [futures.state]/10: for a shared state `s` whose readiness is delayed until
thread `t` exits, the destruction of each of `t`'s objects with thread storage
duration is sequenced before making `s` ready. -/
def sequencedBeforeThreadExit (t : ThreadId) (s : StateId) : Event → Event → Prop :=
  fun a b => (∃ o, a = Event.destroyThreadObj ⟨t, o⟩) ∧ b = Event.makeReady s

/-- [futures.state]/10 as a happens-before statement. -/
theorem threadExit_happensBefore (t : ThreadId) (s : StateId) (o : Nat) :
    HappensBefore (sequencedBeforeThreadExit t s) []
      (Event.destroyThreadObj ⟨t, o⟩) (Event.makeReady s) :=
  by
    apply HappensBefore.sequenced
    simp [sequencedBeforeThreadExit]

/-- Making the state ready at thread exit happens only after every object of
thread storage duration of `t` has been destroyed: the thread-exit rule is the
only sequencing of `makeReady s`, so no destruction of a `t` object is
sequenced after it. -/
theorem threadExit_noDestructionAfter (t : ThreadId) (s : StateId) (o : Nat) :
    ¬ sequencedBeforeThreadExit t s (Event.makeReady s) (Event.destroyThreadObj ⟨t, o⟩) := by
  intro h
  simp only [sequencedBeforeThreadExit] at h
  exact Event.noConfusion h.2

/-! ## [futures.state]/11: data races on the result -/

/-- [intro.races]/21 (restricted to non-atomic accesses): a data race is two
conflicting accesses in different threads, neither happening before the other. -/
def DataRace (seq : Event → Event → Prop) (tr : Trace) (a b : Access) : Prop :=
  a.conflicts b ∧ a.thread ≠ b.thread ∧
    ¬ HappensBefore seq tr (Event.access a) (Event.access b) ∧
    ¬ HappensBefore seq tr (Event.access b) (Event.access a)

/-- Read-only concurrent accesses to the result of the same shared state never
race ([futures.state]/11 note). -/
theorem reads_noDataRace (seq : Event → Event → Prop) (tr : Trace) (a b : Access)
    (ha : a.kind = AccessKind.read) (hb : b.kind = AccessKind.read) :
    ¬ DataRace seq tr a b := fun h => reads_do_not_conflict a b ha hb h.1

end CppStd.Threads.Part07
