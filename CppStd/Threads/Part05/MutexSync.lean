import CppStd.Threads.Part05.MutexTrace
/-!
# Properties of the mutex types ([thread.mutex.requirements.mutex.general]/2)
and the synchronization clauses (/4, /8, /15, /23–24)

A mutex type is a class with a state, an initialization, a destructor and
lock/unlock operations that meet the mutex requirements. The lock and unlock
operations on one object form a single total order (a trace); a lock
operation that obtains ownership can only occur after the previous owner's
`unlock()`, and that `unlock()` synchronizes with it.
-/

namespace CppStd.Threads.Part05

open MutexState

/-! ## The mutex types as classes ([thread.mutex.requirements.mutex.general]/2) -/

/-- A mutex type as a C++ class: its abstract state, its default
construction, its destructor and its lock/unlock operations. -/
structure MutexType (k : MutexKind) (I : MutexImpl) where
  /-- The member functions `lock`, `try_lock` and `unlock`. -/
  ops : MutexOps k I
  /-- Default construction: either the initial state or a thrown
  `system_error` ([thread.mutex.requirements.mutex.general]/2). -/
  init : InitOutcome
  /-- Destruction: ends the lifetime of the object; it has no other
  observable effect ([cppref] Destructible requirements). -/
  destroy : MutexState → Outcome Unit PUnit
  /-- The operations meet the mutex requirements. -/
  meetsOps : MeetsMutexRequirements k I ops
  /-- If initialization fails, an exception of type `system_error` is
  thrown; otherwise the object starts in the initial state. -/
  initOK : InitOK init
  /-- Destruction returns normally. -/
  destroyOK : ∀ s, destroy s = .returns () PUnit.unit

/-- Every mutex type is DefaultConstructible and Destructible
([thread.mutex.requirements.mutex.general]/2). -/
theorem mutexTypeProps_constructible (k : MutexKind) :
    (mutexTypeProps k).defaultConstructible = true ∧ (mutexTypeProps k).destructible = true := by
  simp [mutexTypeProps]

/-- A successfully default-constructed mutex object is in the initial
state, in which any thread can acquire it. -/
theorem MutexType.init_state {k : MutexKind} {I : MutexImpl} (M : MutexType k I)
    (s : MutexState) (h : M.init = .constructed s) : s = MutexState.init ∧
    ∀ t, s.canAcquireExclusive k I.maxLevel t := by
  have hi := M.initOK
  rw [h] at hi
  exact ⟨hi, fun t => hi ▸ canAcquireExclusive_init k I.maxLevel t⟩

/-- A mutex object can be destroyed in any state without throwing. -/
theorem MutexType.destroy_ok {k : MutexKind} {I : MutexImpl} (M : MutexType k I) (s : MutexState) :
    ∃ v : Unit, M.destroy s = .returns v PUnit.unit := ⟨(), M.destroyOK s⟩

/-- The reference mutex type: the reference operations, initialization to
the initial state and a trivial destructor. -/
def refMutexType (k : MutexKind) (I : MutexImpl) : MutexType k I where
  ops := refOps k I
  init := .constructed MutexState.init
  destroy := fun _ => .returns () PUnit.unit
  meetsOps := refOps_meets k I
  initOK := rfl
  destroyOK := fun _ => rfl

/-! ## The single total order of lock and unlock operations ([thread.mutex.requirements.mutex.general]/4) -/

/-- Running a trace in two parts is the same as running it as a whole: the
effect of each operation depends only on the state left by the operations
that precede it in the single total order. -/
theorem run_append (I : MutexImpl) (k : MutexKind) (s : MutexState) (p q : List Event) :
    run I k s (p ++ q) =
      match run I k s p with
      | some s₁ => run I k s₁ q
      | none => none := by
  induction p generalizing s with
  | nil =>
      rw [List.nil_append]
      have hnil : run I k s [] = some s := rfl
      rw [hnil]
  | cons e p ih =>
    rw [List.cons_append, run, run]
    cases h : step I k s e with
    | none => rfl
    | some s₁ => exact ih s₁

/-- The modification order of a mutex object ([intro.multithread]) is the
order in which its lock and unlock operations appear to occur, i.e. the
order of the trace. -/
def modificationOrder (tr : List Event) (a b : Event) : Prop := Precedes tr a b

/-- The modification order is a strict total order on the events of the
trace (note of [thread.mutex.requirements.mutex.general]/4). -/
theorem modificationOrder_total (tr : List Event) (a b : Event) (ha : a ∈ tr) (hb : b ∈ tr) :
    modificationOrder tr a b ∨ modificationOrder tr b a ∨ a = b :=
  Precedes.total tr a b ha hb

/-! ## Synchronizes with every prior unlock ([thread.mutex.requirements.mutex.general]/8, /15, /23–24) -/

/-- `u` is an `unlock()` (or `unlock_shared()`) that precedes the lock
operation `e`, which obtained ownership: `u` synchronizes with `e`. -/
def SynchronizesWithAny (tr : List Event) (u e : Event) : Prop :=
  Precedes tr u e ∧ SyncPair u e

/-- Two adjacent events that form a synchronizing pair are a
synchronizes-with pair for every prior unlock, not only the adjacent one. -/
theorem SynchronizesWithAny.of_synchronizesWith {tr : List Event} (hnd : tr.Nodup) {u e : Event}
    (h : SynchronizesWith tr u e) : SynchronizesWithAny tr u e := by
  obtain ⟨_, _, htr, hp⟩ := h
  exact ⟨precedes_of_decomposition hnd htr, hp⟩

/-- Every prior `unlock()` on the object synchronizes with a lock operation
that obtains ownership ([thread.mutex.requirements.mutex.general]/8, /15:
"If try_lock() returns true, prior unlock() operations on the same object
synchronize with this operation"). -/
theorem sync_all_prior_unlocks (tr : List Event) (u e : Event) (hu : u.op = .unlock)
    (hobt : e.op.obtains = true) (h : Precedes tr u e) : SynchronizesWithAny tr u e :=
  ⟨h, Or.inl ⟨hu, hobt⟩⟩

/-- Every prior `unlock_shared()` on the object synchronizes with a
subsequent `lock()` that obtains ownership
([thread.mutex.requirements.mutex.general]/23–24: "This operation
synchronizes with subsequent lock operations that obtain ownership on the
same object"). -/
theorem sync_all_prior_unlockShared (tr : List Event) (u e : Event) (hu : u.op = .unlockShared)
    (hobt : e.op.obtainsExclusive = true) (h : Precedes tr u e) :
    SynchronizesWithAny tr u e := ⟨h, Or.inr ⟨hu, hobt⟩⟩

/-- In a trace without duplicate events decomposed as `tr = p ++ u :: q`,
every event `e` of the tail `q` comes after `u`. -/
theorem precedes_of_decomposition_tail {tr : List Event} (hnd : tr.Nodup) {p q : List Event}
    {u e : Event} (h : tr = p ++ u :: q) (he : e ∈ q) : Precedes tr u e := by
  have h' : (p ++ u :: q).Nodup := by rw [← h]; exact hnd
  obtain ⟨_, _, hsep⟩ := List.nodup_append.mp h'
  have hnu : u ∉ p := fun hm => absurd rfl (hsep u hm u (by simp))
  have hne : e ∉ p := fun hm => absurd rfl (hsep e hm e (List.mem_cons_of_mem _ he))
  have heu : e ≠ u := by
    intro heq
    rw [heq] at he
    have hc : (u :: q).Nodup := (List.nodup_append.mp h').2.1
    exact (List.nodup_cons.mp hc).1 he
  unfold Precedes
  rw [h, List.idxOf_append, ite_eq_right hnu, List.idxOf_append, ite_eq_right hne]
  simp only [List.idxOf_cons_self, List.idxOf_cons (y := e),
    ite_eq_right (by intro h; exact heu (beq_iff_eq.mp h).symm)]
  have := List.idxOf_lt_length_of_mem he
  omega

/-- An event of the prefix `p` precedes `e` in the trace `p ++ e :: q`. -/
theorem Precedes.of_mem_prefix (hnd : (p ++ e :: q : List Event).Nodup) {d : Event} (hd : d ∈ p) :
    Precedes (p ++ e :: q) d e := by
  obtain ⟨s, t, hs⟩ := List.append_of_mem hd
  have htr : p ++ e :: q = s ++ d :: (t ++ e :: q) := by rw [hs, List.append_assoc]; rfl
  exact precedes_of_decomposition_tail hnd htr (by simp)

/-! ### A lock that obtains ownership needs a prior unlock by the owner -/

/-- No event in `p` is an `unlock()` by thread `u`. -/
def NoUnlockBy (u : Thread) (p : List Event) : Prop := ∀ e ∈ p, ¬ (e.op = .unlock ∧ e.thread = u)

/-- If some event of the list is an `unlock()` by `u`, the list does not
satisfy `NoUnlockBy`. -/
theorem exists_unlock_of_not {u : Thread} {p : List Event} (h : ¬ NoUnlockBy u p) :
    ∃ d ∈ p, d.op = .unlock ∧ d.thread = u := by
  induction p with
  | nil => exact absurd (fun e he => absurd he (by simp)) h
  | cons e p ih =>
    by_cases hq : e.op = .unlock ∧ e.thread = u
    · exact ⟨e, List.mem_cons_self, hq⟩
    · have h' : ¬ NoUnlockBy u p := fun hn => h (fun d hd => by
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hq
        · exact hn d hd)
      obtain ⟨d, hd, hq'⟩ := ih h'
      exact ⟨d, List.mem_cons_of_mem _ hd, hq'⟩

/-- `s.ownsExclusive t` determines the exclusive owner. -/
theorem ownsExclusive_owner (s : MutexState) (t : Thread) (h : s.ownsExclusive t = true) :
    s.exclusiveOwner = some t := by
  simp only [ownsExclusive, exclusiveOwner, beq_iff_eq] at h
  exact h

/-- An operation that is not `unlock()` by the owner `u` leaves `u` the
exclusive owner (when it can take a step at all): `lock`, `try_lock` and the
shared lock operations cannot succeed while `u` owns the mutex unless they
are issued by `u` itself on a recursive mutex, `unlock_shared()` keeps the
exclusive owner, and a failed `try_lock` has no effect. -/
theorem step_owner_of_not_unlock (I : MutexImpl) (k : MutexKind) (s : MutexState) (u : Thread)
    (e : Event) (ho : s.exclusiveOwner = some u)
    (he : ¬ (e.op = .unlock ∧ e.thread = u)) (s' : MutexState) (hst : step I k s e = some s') :
    s'.exclusiveOwner = some u := by
  have acquire_case (hc : s.canAcquireExclusive k I.maxLevel e.thread)
      (hs' : s'.exclusiveOwner = (s.acquireExclusive e.thread).exclusiveOwner) :
      s'.exclusiveOwner = some u := by
    rw [hs', acquireExclusive, exclusiveOwner]
    rcases hc with ⟨h1, _⟩ | ⟨_, hown, _⟩
    · rw [h1] at ho; simp at ho
    · have hut : e.thread = u := by
        have hown' := ownsExclusive_owner s e.thread hown
        rw [ho] at hown'
        simpa using hown'.symm
      rw [hut]
      rfl
  cases hop : e.op with
  | lock =>
      simp only [step, hop] at hst
      split at hst
      · next hc =>
        injection hst with hst
        subst hst
        exact acquire_case hc rfl
      · exact absurd hst (by simp)
  | tryLock r | tryLockFor r | tryLockUntil r =>
      cases r with
      | false => simp only [step, hop] at hst; injection hst with hst; rw [← hst]; exact ho
      | true =>
          simp only [step, hop, ite_true] at hst
          split at hst
          · next hc =>
            injection hst with hst
            subst hst
            exact acquire_case hc rfl
          · exact absurd hst (by simp)
  | unlock =>
      simp only [step, hop] at hst
      split at hst
      · next ho' =>
        have hut : e.thread = u := by
          have := ownsExclusive_owner s e.thread (by simpa using ho')
          rw [ho] at this
          simpa using this.symm
        exact absurd ⟨hop, hut⟩ he
      · exact absurd hst (by simp)
  | lockShared =>
      simp only [step, hop] at hst
      split at hst
      · next hc =>
        exact absurd hc.1 (MutexState.cannotAcquireShared_of_owner I.maxShared s u ho)
      · exact absurd hst (by simp)
  | tryLockShared r | tryLockSharedFor r | tryLockSharedUntil r =>
      cases r with
      | false => simp only [step, hop] at hst; injection hst with hst; rw [← hst]; exact ho
      | true =>
          simp only [step, hop, ite_true] at hst
          split at hst
          · next hc =>
            exact absurd hc.1 (MutexState.cannotAcquireShared_of_owner I.maxShared s u ho)
          · exact absurd hst (by simp)
  | unlockShared =>
      simp only [step, hop] at hst
      split at hst
      · next ho' =>
        injection hst with hst
        rw [← hst]
        show s.excl.map Prod.fst = some u
        exact ho
      · exact absurd hst (by simp)

/-- While no `unlock()` by the owner occurs, the owner stays the owner. -/
theorem run_stays_owned (I : MutexImpl) (k : MutexKind) (u : Thread) (s : MutexState)
    (ho : s.exclusiveOwner = some u) (p : List Event) (hn : NoUnlockBy u p)
    (s₁ : MutexState) (hr : run I k s p = some s₁) : s₁.exclusiveOwner = some u := by
  induction p generalizing s with
  | nil => rw [run] at hr; injection hr with hr; rw [← hr]; exact ho
  | cons e p ih =>
    rw [run] at hr
    cases hst : step I k s e with
    | none => rw [hst] at hr; simp at hr
    | some s'' =>
      rw [hst] at hr
      refine ih s'' (step_owner_of_not_unlock I k s u e ho (hn e List.mem_cons_self) s'' hst) ?_ hr
      exact fun d hd => hn d (List.mem_cons_of_mem _ hd)

/-- While `u` is the exclusive owner and does not call `unlock()`, no other
thread can obtain a lock: a `lock()` (or `try_lock()`) by `t` cannot take a
step. -/
theorem step_lock_none_of_owner (I : MutexImpl) (k : MutexKind) (s : MutexState) (t u : Thread)
    (htu : t ≠ u) (ho : s.exclusiveOwner = some u) (e : Event) (het : e.thread = t)
    (hop : e.op = .lock ∨ e.op = .tryLock true) : step I k s e = none := by
  have hnc : ¬ s.canAcquireExclusive k I.maxLevel t := by
    intro hc
    rcases hc with ⟨h1, _⟩ | ⟨_, hown, _⟩
    · rw [h1] at ho; simp at ho
    · have hut : t = u := by
        have hown' := ownsExclusive_owner s t hown
        rw [ho] at hown'
        simpa using hown'.symm
      exact htu hut
  subst het
  rcases hop with h | h
  · unfold step
    rw [h]
    exact ite_eq_right hnc
  · unfold step
    rw [h]
    simp only [ite_true]
    exact ite_eq_right hnc

/-- If a thread `t` other than the owner `u` obtains a lock on a
non-recursive mutex in a trace that starts while `u` owns it, then `u`
called `unlock()` earlier in the trace: a lock that obtains ownership is
always preceded by the previous owner's release
([thread.mutex.requirements.mutex.general]/7–8). -/
theorem obtaining_lock_has_prior_unlock (I : MutexImpl) (k : MutexKind)
    (s : MutexState) (p q : List Event) (e : Event) (t u : Thread)
    (hown : s.exclusiveOwner = some u) (htu : t ≠ u)
    (he : e.op = .lock ∨ e.op = .tryLock true) (het : e.thread = t)
    (s' : MutexState) (hr : run I k s (p ++ e :: q) = some s') :
    ∃ d ∈ p, d.op = .unlock ∧ d.thread = u := by
  rcases Classical.em (NoUnlockBy u p) with hn | hn
  · exfalso
    rw [run_append] at hr
    cases hr' : run I k s p with
    | none => rw [hr'] at hr; simp at hr
    | some s₁ =>
      rw [hr'] at hr
      have hred : (match (some s₁ : Option MutexState) with
          | some s₂ => run I k s₂ (e :: q)
          | none => none) = run I k s₁ (e :: q) := rfl
      rw [hred, run] at hr
      rw [step_lock_none_of_owner I k s₁ t u htu (run_stays_owned I k u s hown p hn s₁ hr') e het he] at hr
      simp at hr
  · exact exists_unlock_of_not hn

/-- The prior `unlock()` found by `obtaining_lock_has_prior_unlock` precedes
the lock operation and synchronizes with it ([thread.mutex.requirements.mutex.general]/8). -/
theorem obtaining_lock_synchronizes_with_prior_unlock (I : MutexImpl) (k : MutexKind)
    (s : MutexState) (p q : List Event) (e : Event) (t u : Thread)
    (hown : s.exclusiveOwner = some u) (htu : t ≠ u)
    (he : e.op = .lock ∨ e.op = .tryLock true) (het : e.thread = t)
    (s' : MutexState) (hr : run I k s (p ++ e :: q) = some s')
    (hnd : (p ++ e :: q).Nodup) :
    ∃ d : Event, d.op = .unlock ∧ d.thread = u ∧ SynchronizesWithAny (p ++ e :: q) d e := by
  obtain ⟨d, hd, hu⟩ := obtaining_lock_has_prior_unlock I k s p q e t u hown htu he het s' hr
  refine ⟨d, hu.1, hu.2, Precedes.of_mem_prefix hnd hd, Or.inl ⟨hu.1, ?_⟩⟩
  rcases he with h | h <;> rw [h] <;> rfl

end CppStd.Threads.Part05
