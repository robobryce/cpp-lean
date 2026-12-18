import CppStd.Threads.Part05.MutexRequirements
/-!
# Traces of mutex operations ([thread.mutex.requirements.mutex]/4, [thread.mutex.requirements.general]/1)

The lock and unlock operations on a single mutex appear to occur in a single
total order and behave as atomic operations; each operation that obtains
ownership synchronizes with prior `unlock()` operations on the same object.
-/

namespace CppStd.Threads.Part05

/-- A mutex operation as recorded in a trace of calls on one mutex object.
Boolean arguments record whether a `try_lock`-style call obtained
ownership (returned `true`). -/
inductive MutexOp where
  /-- `m.lock()`. -/
  | lock
  /-- `m.try_lock()`, with its result. -/
  | tryLock (obtained : Bool)
  /-- `m.try_lock_for(rel_time)`, with its result. -/
  | tryLockFor (obtained : Bool)
  /-- `m.try_lock_until(abs_time)`, with its result. -/
  | tryLockUntil (obtained : Bool)
  /-- `m.unlock()`. -/
  | unlock
  /-- `m.lock_shared()`. -/
  | lockShared
  /-- `m.try_lock_shared()`, with its result. -/
  | tryLockShared (obtained : Bool)
  /-- `m.try_lock_shared_for(rel_time)`, with its result. -/
  | tryLockSharedFor (obtained : Bool)
  /-- `m.try_lock_shared_until(abs_time)`, with its result. -/
  | tryLockSharedUntil (obtained : Bool)
  /-- `m.unlock_shared()`. -/
  | unlockShared
  deriving DecidableEq, Repr, Inhabited

/-- One call on a mutex object: the calling thread, the operation and the
time at which it (starts and) ends; the draft requires lock and unlock
operations to appear to occur in a single total order, so each call is
modeled as taking effect at one instant. -/
structure Event where
  /-- The calling execution agent. -/
  thread : Thread
  /-- The operation. -/
  op : MutexOp
  /-- The instant at which the operation takes effect. -/
  time : Time
  deriving DecidableEq, Repr, Inhabited

namespace MutexOp

/-- Whether the operation acquires (exclusive or shared) ownership, i.e.
whether it is a lock operation that obtained ownership. -/
def obtains : MutexOp → Bool
  | lock | lockShared => true
  | tryLock r | tryLockFor r | tryLockUntil r => r
  | tryLockShared r | tryLockSharedFor r | tryLockSharedUntil r => r
  | unlock | unlockShared => false

/-- Whether the operation is a `lock()`-style operation on exclusive
ownership (the "lock operations" that `unlock()` and `unlock_shared()`
synchronize with). -/
def isExclusiveAcquire : MutexOp → Bool
  | lock | tryLock _ | tryLockFor _ | tryLockUntil _ => true
  | _ => false

/-- Whether the operation is a lock operation that obtained exclusive
ownership. -/
def obtainsExclusive (op : MutexOp) : Bool := op.isExclusiveAcquire && op.obtains

/-- Whether the operation is a shared lock operation that obtained shared
ownership. -/
def obtainsShared (op : MutexOp) : Bool :=
  (match op with
    | lockShared | tryLockShared _ | tryLockSharedFor _ | tryLockSharedUntil _ => true
    | _ => false) && op.obtains

/-- The operations that change ownership when they obtain it. -/
def changesOwnership (op : MutexOp) : Bool := op.obtains || op = unlock || op = unlockShared

@[simp] theorem obtains_lock : (MutexOp.lock : MutexOp).obtains = true := rfl
@[simp] theorem obtains_unlock : (MutexOp.unlock : MutexOp).obtains = false := rfl
@[simp] theorem obtains_tryLock_true : (MutexOp.tryLock true).obtains = true := rfl
@[simp] theorem obtains_tryLock_false : (MutexOp.tryLock false).obtains = false := rfl
@[simp] theorem obtains_lockShared : (MutexOp.lockShared : MutexOp).obtains = true := rfl
@[simp] theorem obtainsExclusive_lock : (MutexOp.lock : MutexOp).obtainsExclusive = true := rfl
@[simp] theorem obtainsExclusive_lockShared :
    (MutexOp.lockShared : MutexOp).obtainsExclusive = false := by decide

/-- Every operation that obtains ownership either obtains it exclusively or
as a shared lock, never both. -/
theorem obtains_exclusive_or_shared (op : MutexOp) :
    op.obtains = true → (op.obtainsExclusive = true ∧ op.obtainsShared = false) ∨
      (op.obtainsExclusive = false ∧ op.obtainsShared = true) := by
  cases op <;> intro h <;> simp_all [obtainsExclusive, obtainsShared, isExclusiveAcquire, obtains]

end MutexOp

/-! ## Atomic steps -/

/-- The atomic effect of an event on the state of one mutex object
([thread.mutex.requirements.mutex]/4: "the implementation provides lock and
unlock operations … these behave as atomic operations"). `none` means the
event cannot occur in this state (a lock that would block, or an unlock
by a non-owner: undefined behavior, which no state models). -/
def step (I : MutexImpl) (k : MutexKind) (s : MutexState) (e : Event) : Option MutexState :=
  match e.op with
  | .lock => if s.canAcquireExclusive k I.maxLevel e.thread then some (s.acquireExclusive e.thread) else none
  | .tryLock r | .tryLockFor r | .tryLockUntil r =>
      if r then (if s.canAcquireExclusive k I.maxLevel e.thread then some (s.acquireExclusive e.thread) else none)
      else some s
  | .unlock => if s.ownsExclusive e.thread then some s.releaseExclusive else none
  | .lockShared =>
      if MutexState.canAcquireShared I.maxShared s ∧ ¬ s.ownsShared e.thread = true then
        some (s.acquireShared e.thread) else none
  | .tryLockShared r | .tryLockSharedFor r | .tryLockSharedUntil r =>
      if r then
        (if MutexState.canAcquireShared I.maxShared s ∧ ¬ s.ownsShared e.thread = true then
          some (s.acquireShared e.thread) else none)
      else some s
  | .unlockShared => if s.ownsShared e.thread then some (s.releaseShared e.thread) else none

/-- Run a trace of events on one mutex object from state `s`; `none` if
some event cannot occur. -/
def run (I : MutexImpl) (k : MutexKind) (s : MutexState) : List Event → Option MutexState
  | [] => some s
  | e :: tr => match step I k s e with
    | some s' => run I k s' tr
    | none => none

/-- The invariant maintained by every step: the state stays well-formed. -/
theorem step_wf (I : MutexImpl) (k : MutexKind) (s : MutexState) (h : s.WF) (e : Event)
    (s' : MutexState) (hst : step I k s e = some s') : s'.WF := by
  have shared_step (hst : (if MutexState.canAcquireShared I.maxShared s ∧ ¬ s.ownsShared e.thread = true then
      some (s.acquireShared e.thread) else none) = some s') (hwf : s.WF) : s'.WF := by
    split at hst
    · next hc =>
      injection hst with hst; rw [← hst]
      exact MutexState.wf_acquireShared s hwf e.thread hc.2 hc.1.1
    · exact absurd hst (by simp)
  cases hop : e.op with
  | lock =>
      simp only [step, hop] at hst
      split at hst
      · injection hst with hst; rw [← hst]; exact MutexState.wf_acquireExclusive s e.thread
      · exact absurd hst (by simp)
  | lockShared =>
      simp only [step, hop] at hst
      exact shared_step hst h
  | tryLock r | tryLockFor r | tryLockUntil r =>
      cases r with
      | false => simp only [step, hop] at hst; injection hst with hst; rw [← hst]; exact h
      | true =>
          simp only [step, hop, ite_true] at hst
          split at hst
          · injection hst with hst; rw [← hst]; exact MutexState.wf_acquireExclusive s e.thread
          · exact absurd hst (by simp)
  | tryLockShared r | tryLockSharedFor r | tryLockSharedUntil r =>
      cases r with
      | false => simp only [step, hop] at hst; injection hst with hst; rw [← hst]; exact h
      | true =>
          simp only [step, hop, ite_true] at hst
          exact shared_step hst h
  | unlock =>
      simp only [step, hop] at hst
      split at hst
      · next ho => injection hst with hst; rw [← hst]; exact MutexState.wf_releaseExclusive s h
      · exact absurd hst (by simp)
  | unlockShared =>
      simp only [step, hop] at hst
      split at hst
      · next ho => injection hst with hst; rw [← hst]; exact MutexState.wf_releaseShared s h e.thread
      · exact absurd hst (by simp)

/-- Every state reachable by a trace of events from a well-formed state is
well-formed. -/
theorem run_wf (I : MutexImpl) (k : MutexKind) (s : MutexState) (tr : List Event)
    (h : s.WF) (s' : MutexState) (hr : run I k s tr = some s') : s'.WF := by
  induction tr generalizing s with
  | nil => rw [run] at hr; injection hr with hr; rw [← hr]; exact h
  | cons e tr ih =>
    rw [run] at hr
    cases hst : step I k s e with
    | none => rw [hst] at hr; simp at hr
    | some s'' =>
      rw [hst] at hr
      exact ih s'' (step_wf I k s h e s'' hst) hr

/-- Exclusive and shared ownership never coexist in a reachable state. -/
theorem run_no_mixed_ownership (I : MutexImpl) (k : MutexKind) (s : MutexState) (tr : List Event)
    (h : s.WF) (s' : MutexState) (hr : run I k s tr = some s') :
    s'.exclusiveOwner = none ∨ s'.shared = [] := (run_wf I k s tr h s' hr).2.2

/-- A blocking `lock()` cannot take a step while another thread owns the
mutex, so in any trace an obtaining `lock()` of thread `t` is preceded by a
state in which `t` could acquire. -/
theorem step_lock (I : MutexImpl) (k : MutexKind) (s : MutexState) (t : Thread) (e : Event)
    (he : e.op = .lock) (het : e.thread = t) (s' : MutexState) (hst : step I k s e = some s') :
    s.canAcquireExclusive k I.maxLevel t ∧ s' = s.acquireExclusive t := by
  simp only [step, he, het] at hst
  split at hst
  · next h => injection hst with hst; rw [← hst]; exact ⟨h, rfl⟩
  · exact absurd hst (by simp)

/-! ## Synchronizes with -/

/-- `Precedes tr a b`: event `a` occurs before event `b` in the trace `tr`
(the trace fixes the single total order of
[thread.mutex.requirements.mutex]/4): the position of `a` is less than the
position of `b`. -/
def Precedes (tr : List Event) (a b : Event) : Prop := tr.idxOf a < tr.idxOf b

/-- The trace is a total order: for any two events, one precedes the other
or they are the same event. -/
theorem Precedes.total (tr : List Event) (a b : Event) (ha : a ∈ tr) (hb : b ∈ tr) :
    Precedes tr a b ∨ Precedes tr b a ∨ a = b := by
  have ha' : tr.idxOf a < tr.length := List.idxOf_lt_length_of_mem ha
  have hb' : tr.idxOf b < tr.length := List.idxOf_lt_length_of_mem hb
  rcases Nat.lt_trichotomy (tr.idxOf a) (tr.idxOf b) with h | h | h
  · exact Or.inl h
  · right; right
    have hab : tr[tr.idxOf a] = a := List.getElem_idxOf ha'
    have hba : tr[tr.idxOf b] = b := List.getElem_idxOf hb'
    have he : tr[tr.idxOf b] = tr[tr.idxOf a] := getElem_congr rfl h.symm hb'
    rw [hab, hba] at he
    exact he.symm
  · exact Or.inr (Or.inl h)

/-- An event that precedes another one is in the trace. -/
theorem Precedes.mem_of {tr : List Event} {a b : Event} (h : Precedes tr a b) : a ∈ tr :=
  List.idxOf_lt_length_iff.mp (Nat.lt_of_lt_of_le h (List.idxOf_le_length))

/-- No event precedes itself. -/
theorem Precedes.irrefl (tr : List Event) (a : Event) : ¬ Precedes tr a a := fun h => Nat.lt_irrefl _ h

/-- Precedes is transitive. -/
theorem Precedes.trans {tr : List Event} {a b c : Event} (h1 : Precedes tr a b) (h2 : Precedes tr b c) :
    Precedes tr a c := Nat.lt_trans h1 h2

/-- Precedes is asymmetric. -/
theorem Precedes.asymm {tr : List Event} {a b : Event} (h : Precedes tr a b) : ¬ Precedes tr b a :=
  fun h2 => Nat.lt_irrefl _ (Nat.lt_trans h h2)

/-- In a trace without duplicate events, the decomposition
`tr = p ++ u :: e :: q` puts `u` before `e`. -/
theorem precedes_of_decomposition {tr : List Event} (hnd : tr.Nodup) {p q : List Event} {u e : Event}
    (h : tr = p ++ u :: e :: q) : Precedes tr u e := by
  have h' : (p ++ u :: e :: q).Nodup := by rw [← h]; exact hnd
  obtain ⟨_, _, hsep⟩ := List.nodup_append.mp h'
  have hnu : u ∉ p := fun hm => absurd rfl (hsep u hm u (by simp))
  have hne : e ∉ p := fun hm => absurd rfl (hsep e hm e (by simp))
  have heu : e ≠ u := by
    intro heq
    have hc : (u :: e :: q).Nodup := (List.nodup_append.mp h').2.1
    have h1 := (List.nodup_cons.mp hc).1
    rw [heq] at h1
    exact h1 List.mem_cons_self
  unfold Precedes
  rw [h, List.idxOf_append, ite_eq_right hnu, List.idxOf_append, ite_eq_right hne]
  have h1 : ¬ (u == e) = true := by simp [heu.symm]
  simp only [List.idxOf_cons_self, List.idxOf_cons (y := e), ite_eq_right h1]
  omega

/-- The pair `(u, e)` is a synchronizes-with pair for mutex operations
([thread.mutex.requirements.mutex.general]/8, /15, /23;
[thread.sharedmutex.requirements.general]/6, /13, /19): an `unlock()` on the
object synchronizes with a subsequent lock operation that obtains
ownership on the same object, and an `unlock_shared()` synchronizes with
subsequent `lock()` operations that obtain ownership. -/
def SyncPair (u e : Event) : Prop :=
  (u.op = .unlock ∧ e.op.obtains = true) ∨ (u.op = .unlockShared ∧ e.op.obtainsExclusive = true)

/-- The *synchronizes with* relation ([intro.multithread]) induced by a
trace of the mutex operations on one object: `u` synchronizes with `e` iff
`u` precedes `e` and they form a synchronizing pair. -/
def SynchronizesWith (tr : List Event) (u e : Event) : Prop :=
  ∃ p q, tr = p ++ u :: e :: q ∧ SyncPair u e

/-- Synchronizes with only relates ordered events of the trace. -/
theorem SynchronizesWith.precedes {tr : List Event} (hnd : tr.Nodup) {u e : Event}
    (h : SynchronizesWith tr u e) : Precedes tr u e := by
  obtain ⟨p, q, htr, _⟩ := h
  exact precedes_of_decomposition hnd htr

/-- No event synchronizes with itself. -/
theorem SynchronizesWith.irrefl {tr : List Event} (hnd : tr.Nodup) (e : Event) :
    ¬ SynchronizesWith tr e e := fun h => Precedes.irrefl tr e (precedes hnd h)

/-- Synchronizes with is consistent with the total order of the trace: if
`u` synchronizes with `e` then `e` does not synchronize with `u`. -/
theorem SynchronizesWith.asymm {tr : List Event} (hnd : tr.Nodup) {u e : Event}
    (h : SynchronizesWith tr u e) : ¬ SynchronizesWith tr e u :=
  fun h2 => (h.precedes hnd).asymm (h2.precedes hnd)

/-- Every synchronizes-with pair consists of events of the trace. -/
theorem SynchronizesWith.mem {tr : List Event} (hnd : tr.Nodup) {u e : Event}
    (h : SynchronizesWith tr u e) : u ∈ tr ∧ e ∈ tr := by
  obtain ⟨p, q, htr, _⟩ := h
  exact ⟨Precedes.mem_of (precedes_of_decomposition hnd htr), by rw [htr]; simp⟩

end CppStd.Threads.Part05
