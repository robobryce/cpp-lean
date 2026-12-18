import CppStd.Threads.Part06.CondVarNotes

/-!
# [thread.condition.nonmember]/4–5: using `notify_all_at_thread_exit`

The two notes of the subclause as a small model: the exiting thread sets the
condition while holding the lock, calls `notify_all_at_thread_exit` without
releasing the lock in between, and the lock is held until the thread exits.
Waiters may wake spuriously before the thread has finished, so they have to
evaluate the condition under the lock.
-/

namespace CppStd.Threads.Part06

/-- [thread.condition.nonmember]/2, /5: the state shared between a thread
that calls `notify_all_at_thread_exit` and the threads waiting for it: the
condition being waited for (`finished`), the mutex protecting it, whether
the exit notification is scheduled, and whether the thread has exited. -/
structure ExitExample where
  /-- The condition being waited for: the thread has finished its work. -/
  finished : Bool
  /-- The state of the mutex and of the exiting thread's `unique_lock`. -/
  lock : UniqueLockState
  /-- `notify_all_at_thread_exit` has been called (the lock is in internal
  storage). -/
  pending : Bool
  /-- The thread has exited: the notification and the unlock have been done. -/
  exited : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `lk` is locked by `t`. -/
def ExitExample.owns (s : ExitExample) (t : ThreadId) : Bool :=
  s.lock.ownsLock && s.lock.mutexLockedBy t

theorem ExitExample.owns_eq (s : ExitExample) (t : ThreadId) :
    s.owns t = (s.lock.owns && s.lock.owner == some t) := rfl

/-- [thread.condition.nonmember]/2, /5: the steps of the model. -/
inductive NotifyExitStep : ExitExample → ExitExample → Prop where
  /-- The exiting thread `t` satisfies the condition while holding the lock
  ([thread.condition.nonmember]/5: "the condition being waited for is
  satisfied while holding the lock on `lk`"). -/
  | setFinished (t : ThreadId) (s : ExitExample) (h : s.owns t = true) :
      NotifyExitStep s ⟨true, s.lock, s.pending, s.exited⟩
  /-- `notify_all_at_thread_exit(cond, lk)` by `t`: the lock is transferred
  into internal storage and the notification is scheduled. The lock has not
  been released since the condition was satisfied ([thread.condition.nonmember]/5). -/
  | schedule (t : ThreadId) (s : ExitExample) (h : s.owns t = true) (hf : s.finished = true) :
      NotifyExitStep s ⟨s.finished, s.lock, true, s.exited⟩
  /-- The thread exits: `cond.notify_all(); lk.unlock();`
  ([thread.condition.nonmember]/2–3). -/
  | threadExit (s : ExitExample) (h : s.pending = true) :
      NotifyExitStep s ⟨s.finished, ⟨false, none⟩, false, true⟩
  /-- A thread releases the lock (possible only while no exit notification is
  scheduled: the lock is then in internal storage). -/
  | unlock (t : ThreadId) (s : ExitExample) (h : s.owns t = true) (hp : s.pending = false) :
      NotifyExitStep s ⟨s.finished, uniqueLockBasicLockable.unlock t s.lock, s.pending, s.exited⟩
  /-- A waiter that was unblocked (by the notification or spuriously)
  reacquires the lock once it is free. -/
  | relock (w : ThreadId) (s : ExitExample) (hfree : ∀ t, s.owns t = false)
      (hp : s.pending = false) :
      NotifyExitStep s ⟨s.finished, uniqueLockBasicLockable.lock w s.lock, s.pending, s.exited⟩

/-- A finite execution. -/
inductive NotifyExitRun : ExitExample → List ExitExample → Prop where
  /-- The empty execution. -/
  | nil (s : ExitExample) : NotifyExitRun s []
  /-- One step followed by a further execution. -/
  | cons (s s' : ExitExample) (st : NotifyExitStep s s') (path : List ExitExample) :
      NotifyExitRun s' path → NotifyExitRun s (s' :: path)

/-- [thread.condition.nonmember]/5: once satisfied, the condition stays
satisfied; a waiter that evaluates it after the exit sees it `true`. -/
theorem NotifyExitStep.finished_mono {s s' : ExitExample} (st : NotifyExitStep s s')
    (h : s.finished = true) : s'.finished = true := by
  cases st with
  | setFinished => rfl
  | schedule => exact h
  | threadExit => exact h
  | unlock => exact h
  | relock => exact h

/-- [thread.condition.nonmember]/4 note: "The supplied lock is held until the
thread exits": while the notification is scheduled no step changes the lock
except the thread exit itself, and no other thread can acquire it. -/
theorem NotifyExitStep.lock_fixed_while_pending {s s' : ExitExample} (st : NotifyExitStep s s')
    (h : s.pending = true) : s'.lock = s.lock ∨ s'.exited = true := by
  cases st with
  | setFinished => exact Or.inl rfl
  | schedule => exact Or.inl rfl
  | threadExit => exact Or.inr rfl
  | unlock _ _ _ hp => rw [h] at hp; exact absurd hp (by simp)
  | relock _ _ _ hp => rw [h] at hp; exact absurd hp (by simp)

/-- [thread.condition.nonmember]/4 note: the lock being held until the thread
exits "might cause deadlock due to lock ordering issues": from a state with a
scheduled notification in which the exiting thread still needs the lock to be
released by another thread, no step of another thread changes the lock. -/
theorem NotifyExitStep.no_other_thread_locks_while_pending {s s' : ExitExample}
    (st : NotifyExitStep s s') (t : ThreadId) (h : s.pending = true) (ht : s.owns t = false) :
    s'.owns t = false ∨ s'.exited = true := by
  rcases st.lock_fixed_while_pending h with hlock | hexited
  · refine Or.inl ?_
    simp only [ExitExample.owns, UniqueLockState.ownsLock, UniqueLockState.mutexLockedBy] at ht ⊢
    rw [hlock]
    exact ht
  · exact Or.inr hexited

/-- [thread.condition.nonmember]/5: a waiter that experiences a spurious wakeup
before the thread has finished must not conclude that the thread has
finished: the waiter can reacquire the lock with `finished` still `false`. -/
theorem spurious_wakeup_before_finished (w : ThreadId) :
    NotifyExitRun ⟨false, ⟨false, none⟩, false, false⟩
      [⟨false, ⟨true, some w⟩, false, false⟩] := by
  refine NotifyExitRun.cons _ _ (NotifyExitStep.relock w _ ?_ rfl) _ ?_
  · intro t
    simp [ExitExample.owns, UniqueLockState.ownsLock, UniqueLockState.mutexLockedBy]
  · exact NotifyExitRun.nil _

/-- [thread.condition.nonmember]/2, /5: the intended usage: the thread
satisfies the condition under the lock, schedules the exit notification
without releasing the lock, and exits; a waiter that then reacquires the
lock sees the condition satisfied. -/
theorem notifyAllAtThreadExit_example (T w : ThreadId) :
    NotifyExitRun ⟨false, ⟨true, some T⟩, false, false⟩
      [⟨true, ⟨true, some T⟩, false, false⟩,
       ⟨true, ⟨true, some T⟩, true, false⟩,
       ⟨true, ⟨false, none⟩, false, true⟩,
       ⟨true, ⟨true, some w⟩, false, true⟩] := by
  refine NotifyExitRun.cons _ _ (NotifyExitStep.setFinished T _ (by simp [ExitExample.owns, UniqueLockState.ownsLock, UniqueLockState.mutexLockedBy])) _ ?_
  refine NotifyExitRun.cons _ _ (NotifyExitStep.schedule T _ (by simp [ExitExample.owns, UniqueLockState.ownsLock, UniqueLockState.mutexLockedBy]) rfl) _ ?_
  refine NotifyExitRun.cons _ _ (NotifyExitStep.threadExit _ rfl) _ ?_
  refine NotifyExitRun.cons _ _ (NotifyExitStep.relock w _ ?_ rfl) _ ?_
  · intro t
    simp [ExitExample.owns, UniqueLockState.ownsLock, UniqueLockState.mutexLockedBy]
  · exact NotifyExitRun.nil _

/-- [thread.condition.nonmember]/5: after the exit notification, a waiter
holding the lock finds the condition satisfied, whatever wakeups it
experienced before. -/
theorem NotifyExitRun.waiter_sees_finished_after_exit (T w : ThreadId) :
    NotifyExitRun ⟨false, ⟨true, some T⟩, false, false⟩
        [⟨true, ⟨true, some T⟩, false, false⟩,
         ⟨true, ⟨true, some T⟩, true, false⟩,
         ⟨true, ⟨false, none⟩, false, true⟩,
         ⟨true, ⟨true, some w⟩, false, true⟩] ∧
      (⟨true, ⟨true, some w⟩, false, true⟩ : ExitExample).finished = true :=
  ⟨notifyAllAtThreadExit_example T w, rfl⟩

/-- [thread.condition.nonmember]/5: with the predicate overload, the waiter
evaluates the condition (under the lock) after each wakeup, spurious or not,
and returns only when it is `true`: `wait(lock, pred)` with
`pred() = finished`. -/
theorem waiter_pred_loop (fuel : Nat) (finished : Nat → Bool) {k : Nat}
    (h : waitPred fuel finished = some k) : finished k = true ∧ ∀ m < k, finished m = false :=
  waitPred_spec fuel finished h

#guard waitPred 10 (fun k => k == 2) = some 2
#guard waitPred 10 (fun k => k == 2) ≠ some 1

end CppStd.Threads.Part06
