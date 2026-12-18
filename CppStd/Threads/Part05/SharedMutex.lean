import CppStd.Threads.Part05.TimedMutex
/-!
# Shared mutex requirements ([thread.sharedmutex.requirements]) and the
shared timed operations ([thread.sharedtimedmutex.requirements])
-/

namespace CppStd.Threads.Part05

open MutexState

/-! ## Shared mutex requirements ([thread.sharedmutex.requirements.general]) -/

/-- The precondition of the shared locking operations: the calling thread
has no ownership of the mutex ([thread.sharedmutex.requirements.general]/3). -/
def SharedLockPre (s : MutexState) (t : Thread) : Prop := s.hasNoOwnership t = true

/-- Semantics of `m.lock_shared()` ([thread.sharedmutex.requirements.general]/6–10):
blocks until the thread can obtain shared ownership; if obtained, the
thread holds a shared lock; otherwise throws `system_error`. -/
def LockSharedOK (I : MutexImpl) (t : Thread) (s : MutexState) : Outcome Unit MutexState → Prop
  | .returns _ s' => s.canAcquireShared I.maxShared ∧ s' = s.acquireShared t
  | .throws e s' => s' = s ∧ e = .systemError none
  | .blocks => ¬ s.canAcquireShared I.maxShared

/-- Semantics of `m.try_lock_shared()` (/11–17): attempts without blocking;
returns `true` iff shared ownership was obtained; a spurious failure is
allowed; never throws. -/
def TryLockSharedOK (I : MutexImpl) (t : Thread) (s : MutexState) : Outcome Bool MutexState → Prop
  | .returns r s' => (r = true ∧ s.canAcquireShared I.maxShared ∧ s' = s.acquireShared t) ∨
      (r = false ∧ s' = s)
  | .throws _ _ => False
  | .blocks => False

/-- Semantics of `m.unlock_shared()` (/18–20): relinquishes shared
ownership; the precondition is that the thread holds a shared lock. Returns
without exception. -/
def UnlockSharedOK (t : Thread) (s : MutexState) : Outcome Unit MutexState → Prop
  | .returns _ s' => s.ownsShared t = true ∧ s' = s.releaseShared t
  | .throws _ _ => False
  | .blocks => False

/-- Semantics of `m.try_lock_shared_for(rel_time)`
([thread.sharedtimedmutex.requirements]/4–10) starting at time `start`. -/
def TryLockSharedForOK (I : MutexImpl) (t : Thread) (rel : Duration) (start : Time)
    (s : MutexState) : TimedOutcome Bool MutexState → Prop
  | ⟨.returns r s', finish⟩ =>
      ((r = true ∧ s.canAcquireShared I.maxShared ∧ s' = s.acquireShared t) ∨
        (r = false ∧ s' = s)) ∧
      (0 < rel.rep → finish ≤ start + rel.rep → r = true) ∧
      (rel.nonpos = true → finish = start)
  | ⟨.blocks, _⟩ => False
  | ⟨.throws e s', _finish⟩ => s' = s ∧ e = .timeoutRelated ∧ rel.nonpos = false

/-- Semantics of `m.try_lock_shared_until(abs_time)`
([thread.sharedtimedmutex.requirements]/11–17) starting at time `start`. -/
def TryLockSharedUntilOK (I : MutexImpl) (t : Thread) (abs : TimePoint) (start : Time)
    (s : MutexState) : TimedOutcome Bool MutexState → Prop
  | ⟨.returns r s', finish⟩ =>
      ((r = true ∧ s.canAcquireShared I.maxShared ∧ s' = s.acquireShared t) ∨
        (r = false ∧ s' = s)) ∧
      (finish < abs.ticks → r = true) ∧
      (abs.passed start = true → finish = start)
  | ⟨.blocks, _⟩ => False
  | ⟨.throws e s', _finish⟩ => s' = s ∧ e = .timeoutRelated ∧ abs.passed start = false

/-- The operations of a shared mutex ([thread.sharedmutex.class]) including
the timed shared operations of `shared_timed_mutex`
([thread.sharedtimedmutex.class]); the latter are absent for `shared_mutex`. -/
structure SharedMutexOps (k : MutexKind) (I : MutexImpl) extends TimedMutexOps k I where
  lockShared : Thread → MutexState → Outcome Unit MutexState
  tryLockShared : Thread → MutexState → Outcome Bool MutexState
  unlockShared : Thread → MutexState → Outcome Unit MutexState
  tryLockSharedFor : Thread → Duration → Time → MutexState → TimedOutcome Bool MutexState
  tryLockSharedUntil : Thread → TimePoint → Time → MutexState → TimedOutcome Bool MutexState

/-- [thread.sharedmutex.requirements.general]: a shared mutex meets the
mutex requirements, and the shared operations have the stated semantics. -/
structure MeetsSharedMutexRequirements (k : MutexKind) (I : MutexImpl)
    (ops : SharedMutexOps k I) : Prop where
  /-- The mutex requirements. -/
  mutex : MeetsMutexRequirements k I ops.toMutexOps
  /-- `lock_shared` has the semantics of /6–10. -/
  lock_shared : ∀ t s, SharedLockPre s t → LockSharedOK I t s (ops.lockShared t s)
  /-- `try_lock_shared` has the semantics of /11–17. -/
  try_lock_shared : ∀ t s, SharedLockPre s t → TryLockSharedOK I t s (ops.tryLockShared t s)
  /-- `unlock_shared` has the semantics of /18–20. -/
  unlock_shared : ∀ t s, s.ownsShared t = true → UnlockSharedOK t s (ops.unlockShared t s)

/-- The timed shared requirements of `shared_timed_mutex`
([thread.sharedtimedmutex.requirements.general]): both timed shared
operations have the stated semantics. -/
structure MeetsSharedTimedMutexRequirements (I : MutexImpl) (ops : SharedMutexOps .sharedTimedMutex I)
    extends MeetsSharedMutexRequirements .sharedTimedMutex I ops where
  try_lock_shared_for : ∀ t rel start s, SharedLockPre s t →
    TryLockSharedForOK I t rel start s (ops.tryLockSharedFor t rel start s)
  try_lock_shared_until : ∀ t abs start s, SharedLockPre s t →
    TryLockSharedUntilOK I t abs start s (ops.tryLockSharedUntil t abs start s)

/-! ### Consequences -/

/-- After a successful `lock_shared` the thread holds shared ownership. -/
theorem LockSharedOK_owns {I : MutexImpl} {t : Thread} {s s' : MutexState}
    (h : LockSharedOK I t s (.returns () s')) : s'.ownsShared t = true := by
  rw [h.2]; simp [acquireShared, ownsShared]

/-- `lock_shared` blocks only when shared ownership cannot be obtained: an
exclusive owner exists or the maximum number of sharers has been reached. -/
theorem LockSharedOK_blocks {I : MutexImpl} {t : Thread} {s : MutexState}
    (h : LockSharedOK I t s .blocks) : s.exclusiveOwner ≠ none ∨ I.maxShared ≤ s.shared.length := by
  simp only [LockSharedOK] at h
  cases hS : s.excl with
  | none =>
    refine Or.inr ?_
    simp only [canAcquireShared, exclusiveOwner, hS, Option.map_none] at h
    simp only [true_and, Nat.not_lt] at h
    exact h
  | some p =>
    refine Or.inl ?_
    intro he
    rw [exclusiveOwner, hS, Option.map_some] at he
    simp at he

/-- `try_lock_shared` never throws or blocks. -/
theorem TryLockSharedOK_returns {I : MutexImpl} {t : Thread} {s : MutexState}
    {o : Outcome Bool MutexState} (h : TryLockSharedOK I t s o) : ∃ r s', o = .returns r s' := by
  cases o with
  | returns r s' => exact ⟨r, s', rfl⟩
  | blocks => exact absurd h (by simp [TryLockSharedOK])
  | throws _ _ => exact absurd h (by simp [TryLockSharedOK])

/-- `try_lock_shared` returning `true` yields shared ownership. -/
theorem TryLockSharedOK_true_owns {I : MutexImpl} {t : Thread} {s s' : MutexState}
    (h : TryLockSharedOK I t s (.returns true s')) : s'.ownsShared t = true := by
  rcases h with ⟨_, _, h2⟩ | ⟨ht, _⟩
  · rw [h2]; simp [acquireShared, ownsShared]
  · simp at ht

/-- `unlock_shared` leaves the thread without shared ownership. -/
theorem UnlockSharedOK_not_owns {t : Thread} {s s' : MutexState} (hw : s.WF)
    (h : UnlockSharedOK t s (.returns () s')) : s'.ownsShared t = false := by
  rw [h.2]
  exact Bool.eq_false_of_ne_true (fun h => releaseShared_notOwns s hw t h)

/-- After `unlock_shared` returns, another thread that could not acquire
because the set of sharers was full can now acquire. -/
theorem UnlockSharedOK_then_canAcquire {I : MutexImpl} {t u : Thread} {s s' : MutexState}
    (hw : s.WF) (h : UnlockSharedOK t s (.returns () s')) (_hu : t ≠ u)
    (hs : s.shared.length = I.maxShared) : s'.canAcquireShared I.maxShared := by
  rw [h.2]
  refine canAcquireShared_after_releaseShared I.maxShared s t hw (by simpa [ownsShared] using h.1) hs

/-- Reference shared operations. -/
def refSharedOps (k : MutexKind) (I : MutexImpl) : SharedMutexOps k I where
  toTimedMutexOps := refTimedOps k I
  lockShared t s :=
    if s.canAcquireShared I.maxShared then .returns () (s.acquireShared t)
    else if I.maxShared ≤ s.shared.length then .blocks
    else .throws (.systemError none) s
  tryLockShared t s :=
    if s.canAcquireShared I.maxShared then .returns true (s.acquireShared t) else .returns false s
  unlockShared t s :=
    if s.ownsShared t then .returns () (s.releaseShared t) else .throws (.systemError none) s
  tryLockSharedFor t rel start s :=
    if s.canAcquireShared I.maxShared then ⟨.returns true (s.acquireShared t), start⟩
    else if rel.nonpos then ⟨.returns false s, start⟩
    else ⟨.returns false s, start + rel.rep + 1⟩
  tryLockSharedUntil t abs start s :=
    if s.canAcquireShared I.maxShared then ⟨.returns true (s.acquireShared t), start⟩
    else if abs.passed start then ⟨.returns false s, start⟩
    else ⟨.returns false s, abs.ticks⟩

/-- Well-formedness is preserved by the shared operations: a successful
`lock_shared`/`try_lock_shared` from a state in which the thread has no
ownership, and every `unlock_shared` by a sharer. -/
theorem refSharedOps_wf (I : MutexImpl) (s : MutexState) (hw : s.WF) (t : Thread)
    (hp : s.hasNoOwnership t = true)
    (hc : s.canAcquireShared I.maxShared) : (s.acquireShared t).WF := by
  have ht : s.ownsShared t = false := by
    simp only [hasNoOwnership, Bool.and_eq_true] at hp
    simpa using hp.2
  exact wf_acquireShared s hw t (by simp [ht]) hc.1

theorem refSharedOps_meets (k : MutexKind) (I : MutexImpl) :
    MeetsSharedMutexRequirements k I (refSharedOps k I) := by
  refine ⟨refOps_meets k I, ?_, ?_, ?_⟩
  · intro t s _
    simp only [refSharedOps]
    by_cases hc : s.canAcquireShared I.maxShared
    · rw [ite_eq_left hc]
      simp only [LockSharedOK]
      exact ⟨hc, trivial⟩
    · rw [ite_eq_right hc]
      by_cases hm : I.maxShared ≤ s.shared.length
      · simp only [hm, ite_true, LockSharedOK]
        exact hc
      · simp only [hm, ite_false, LockSharedOK]
        refine ⟨?_, ?_⟩ <;> simp
  · intro t s _
    simp only [refSharedOps]
    by_cases hc : s.canAcquireShared I.maxShared
    · rw [ite_eq_left hc]
      simp only [TryLockSharedOK]
      refine Or.inl ⟨?_, hc, ?_⟩ <;> simp
    · rw [ite_eq_right hc]
      simp only [TryLockSharedOK]
      refine Or.inr ⟨?_, ?_⟩ <;> simp
  · intro t s h
    simp only [refSharedOps]
    rw [ite_eq_left (by simpa using h)]
    simp only [UnlockSharedOK]
    refine ⟨?_, ?_⟩ <;> simp [h]

/-- `unlock_shared` by a sharer preserves well-formedness. -/
theorem refSharedOps_unlockShared_wf (k : MutexKind) (I : MutexImpl) (s : MutexState) (hw : s.WF)
    (t : Thread) (h : s.ownsShared t = true) :
    (refSharedOps k I).unlockShared t s = .returns () (s.releaseShared t) ∧ (s.releaseShared t).WF := by
  simp only [refSharedOps]
  rw [ite_eq_left (by simpa using h)]
  exact ⟨rfl, wf_releaseShared s hw t⟩

/-- The timed shared operations of the reference implementation meet the
timed shared requirements of `shared_timed_mutex`. -/
theorem refSharedOps_meets_sharedTimed (I : MutexImpl) :
    MeetsSharedTimedMutexRequirements I (refSharedOps .sharedTimedMutex I) := by
  refine ⟨refSharedOps_meets _ I, ?_, ?_⟩
  · intro t rel start s _
    simp only [refSharedOps]
    by_cases hc : s.canAcquireShared I.maxShared
    · rw [ite_eq_left hc]
      exact ⟨Or.inl ⟨rfl, hc, rfl⟩, fun _ _ => rfl, fun _ => rfl⟩
    · by_cases hn : rel.nonpos = true
      · rw [ite_eq_right hc]
        simp only [hn, ite_true]
        refine ⟨Or.inr ⟨rfl, rfl⟩, fun hpos => ?_, fun _ => rfl⟩
        simp only [Duration.nonpos, decide_eq_true_iff] at hn
        exact absurd hpos (by omega)
      · rw [ite_eq_right hc]
        simp only [hn]
        refine ⟨Or.inr ⟨rfl, rfl⟩, fun _ hlt => ?_, fun h => absurd h hn⟩
        have hn' : 0 < rel.rep := by
          simp only [Duration.nonpos, Bool.not_eq_true, decide_eq_false_iff_not] at hn
          omega
        have h1 : (start + rel.rep) + 1 ≤ start + rel.rep := by simpa using hlt
        have h2 := Int.add_le_add_right h1 (-(start + rel.rep))
        simp at h2
        omega
  · intro t abs start s _
    simp only [refSharedOps]
    by_cases hc : s.canAcquireShared I.maxShared
    · rw [ite_eq_left hc]
      exact ⟨Or.inl ⟨rfl, hc, rfl⟩, fun _ => rfl, fun _ => rfl⟩
    · by_cases hp : abs.passed start = true
      · rw [ite_eq_right hc]
        simp only [hp, ite_true]
        refine ⟨Or.inr ⟨rfl, rfl⟩, fun hlt => ?_, fun _ => rfl⟩
        simp only [TimePoint.passed, decide_eq_true_eq] at hp
        exact absurd (Int.lt_trans hp hlt) (Int.lt_irrefl _)
      · rw [ite_eq_right hc]
        simp only [hp]
        exact ⟨Or.inr ⟨rfl, rfl⟩, fun hlt => absurd hlt (Int.lt_irrefl _), fun h => absurd h hp⟩

end CppStd.Threads.Part05
