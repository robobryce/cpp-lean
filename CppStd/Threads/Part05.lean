import CppStd.Threads.Part05.Model
import CppStd.Threads.Part05.MutexRequirements
import CppStd.Threads.Part05.MutexTrace
import CppStd.Threads.Part05.TimedMutex
import CppStd.Threads.Part05.SharedMutex
import CppStd.Threads.Part05.Locks
import CppStd.Threads.Part05.Once
import CppStd.Threads.Part05.MutexSync
import CppStd.Threads.Part05.LockMembers
import CppStd.Threads.Part05.LockAlgorithm
import CppStd.Threads.Part05.OnceSync

/-!
# [thread.mutex]: Mutual exclusion (unit threads-05)

Formalization of [thread.mutex] of the C++ working draft: the mutex types
([thread.mutex.class]–[thread.sharedtimedmutex.class]), their requirements
([thread.mutex.requirements], [thread.timedmutex.requirements],
[thread.sharedmutex.requirements]), the locks ([thread.lock]), the generic
locking algorithms ([thread.lock.algorithm]) and call once ([thread.once]).

## Organization

- `CppStd.Threads.Part05.Model` — threads, error conditions, outcomes, time,
  the abstract state of a mutex object and its well-formedness.
- `CppStd.Threads.Part05.MutexRequirements` — the `Lockable` requirements of the
  mutex types, the semantics of `lock`/`try_lock`/`unlock`, error
  conditions, recommended practice and a reference implementation.
- `CppStd.Threads.Part05.MutexTrace` — atomic steps over a trace of operations,
  happens-before and synchronizes-with for mutex operations.
- `CppStd.Threads.Part05.TimedMutex` — the timed mutex requirements and the
  synopses/undefined behavior of the six mutex classes.
- `CppStd.Threads.Part05.SharedMutex` — the shared mutex requirements and the
  timed shared operations of `shared_timed_mutex`.
- `CppStd.Threads.Part05.Locks` — tag types, `lock_guard`, `scoped_lock`,
  `unique_lock` and the generic `lock`/`try_lock` algorithms.
- `CppStd.Threads.Part05.Once` — `once_flag` and `call_once`.
- `CppStd.Threads.Part05.MutexSync` — the `MutexType` requirements
  (DefaultConstructible/Destructible), the total order on modifications and
  the synchronization clauses of [thread.mutex.requirements.mutex.general].
- `CppStd.Threads.Part05.LockMembers` — the member functions of `unique_lock`
  and `shared_lock` as specified: precondition violations, timed members,
  move construction/assignment.
- `CppStd.Threads.Part05.LockAlgorithm` — the deadlock-avoidance and
  try-and-back-off call sequences of [thread.lock.algorithm].
- `CppStd.Threads.Part05.OnceSync` — the synchronization clause of `call_once`
  ([thread.once.callonce]).

This module adds the header synopses ([mutex.syn], [shared.mutex.syn]),
`shared_lock` ([thread.lock.shared]), the free `swap` functions and the
summary paragraphs, and ties the parts together.
-/



/-!
# [thread.mutex]: Mutual exclusion (unit threads-05)

Formalization of [thread.mutex] of the C++ working draft: the mutex types
([thread.mutex.class]–[thread.sharedtimedmutex.class]), their requirements
([thread.mutex.requirements], [thread.timedmutex.requirements],
[thread.sharedmutex.requirements]), the locks ([thread.lock]), the generic
locking algorithms ([thread.lock.algorithm]) and call once ([thread.once]).

## Organization

- `CppStd.Threads.Part05.Model` — threads, error conditions, outcomes, time,
  the abstract state of a mutex object and its well-formedness.
- `CppStd.Threads.Part05.MutexRequirements` — the `Lockable` requirements of the
  mutex types, the semantics of `lock`/`try_lock`/`unlock`, error
  conditions, recommended practice and a reference implementation.
- `CppStd.Threads.Part05.MutexTrace` — atomic steps over a trace of operations,
  happens-before and synchronizes-with for mutex operations.
- `CppStd.Threads.Part05.TimedMutex` — the timed mutex requirements and the
  synopses/undefined behavior of the six mutex classes.
- `CppStd.Threads.Part05.SharedMutex` — the shared mutex requirements and the
  timed shared operations of `shared_timed_mutex`.
- `CppStd.Threads.Part05.Locks` — tag types, `lock_guard`, `scoped_lock`,
  `unique_lock` and the generic `lock`/`try_lock` algorithms.
- `CppStd.Threads.Part05.Once` — `once_flag` and `call_once`.
- `CppStd.Threads.Part05.MutexSync` — the `MutexType` requirements
  (DefaultConstructible/Destructible), the total order on modifications and
  the synchronization clauses of [thread.mutex.requirements.mutex.general].
- `CppStd.Threads.Part05.LockMembers` — the member functions of `unique_lock`
  and `shared_lock` as specified: precondition violations, timed members,
  move construction/assignment.
- `CppStd.Threads.Part05.LockAlgorithm` — the deadlock-avoidance and
  try-and-back-off call sequences of [thread.lock.algorithm].
- `CppStd.Threads.Part05.OnceSync` — the synchronization clause of `call_once`
  ([thread.once.callonce]).

This module adds the header synopses ([mutex.syn], [shared.mutex.syn]),
`shared_lock` ([thread.lock.shared]), the free `swap` functions and the
summary paragraphs, and ties the parts together.
-/

namespace CppStd.Threads.Part05

/-! ## Header synopses -/

/-- The declarations of the header `<mutex>` ([mutex.syn]). -/
def mutexHeader : List String :=
  ["mutex", "recursive_mutex", "timed_mutex", "recursive_timed_mutex",
   "defer_lock_t", "try_to_lock_t", "adopt_lock_t", "defer_lock", "try_to_lock", "adopt_lock",
   "lock_guard", "scoped_lock", "unique_lock", "swap",
   "try_lock", "lock", "once_flag", "call_once"]

/-- The declarations of the header `<shared_mutex>` ([shared.mutex.syn]). -/
def sharedMutexHeader : List String :=
  ["shared_mutex", "shared_timed_mutex", "shared_lock", "swap"]

/-- Both synopses are free of duplicates. -/
theorem mutexHeader_nodup : mutexHeader.Nodup := by decide
theorem sharedMutexHeader_nodup : sharedMutexHeader.Nodup := by decide

/-- The six mutex classes are declared in the two headers. -/
theorem mutexTypes_in_headers (k : MutexKind) : k.spelling ∈ mutexHeader ++ sharedMutexHeader := by
  cases k <;> decide

/-- The three tag types and their objects are declared in `<mutex>`. -/
theorem tags_in_mutexHeader : "defer_lock_t" ∈ mutexHeader ∧ "try_to_lock_t" ∈ mutexHeader ∧
    "adopt_lock_t" ∈ mutexHeader ∧ "defer_lock" ∈ mutexHeader ∧ "try_to_lock" ∈ mutexHeader ∧
    "adopt_lock" ∈ mutexHeader := by decide

/-- The lock templates and the generic algorithms are declared in `<mutex>`. -/
theorem locks_in_mutexHeader : "lock_guard" ∈ mutexHeader ∧ "scoped_lock" ∈ mutexHeader ∧
    "unique_lock" ∈ mutexHeader ∧ "try_lock" ∈ mutexHeader ∧ "lock" ∈ mutexHeader ∧
    "once_flag" ∈ mutexHeader ∧ "call_once" ∈ mutexHeader := by decide

/-- `shared_lock` is declared only in `<shared_mutex>`. -/
theorem shared_lock_in_sharedMutexHeader : "shared_lock" ∈ sharedMutexHeader ∧
    "shared_lock" ∉ mutexHeader := by decide

/-- The header synopses list the same class names as the class synopses of
[thread.mutex.class]–[thread.sharedtimedmutex.class]. -/
theorem header_matches_synopses : ∀ k ∈ MutexKind.mutexTypes, k.spelling ∈ mutexHeader ++ sharedMutexHeader := by
  intro k _
  exact mutexTypes_in_headers k

/-! ## [thread.mutex.general], [thread.mutex.requirements.general] -/

/-- [thread.mutex.general]/1: the subclause provides mechanisms for mutual
exclusion: mutexes, locks, and call once. -/
theorem general_mechanisms : MutexKind.mutexTypes.length = 6 ∧ mutexHeader.length = 18 ∧
    sharedMutexHeader.length = 4 := by decide

/-- [thread.mutex.requirements.general]/1: an execution agent owns a mutex
from the time it successfully calls one of the lock functions until it calls
`unlock` — captured by `ownsExclusive` after `LockOK` returns and its loss
after `UnlockOK` returns. -/
theorem owns_from_lock_to_unlock {k : MutexKind} {I : MutexImpl} {ops : MutexOps k I}
    (hm : MeetsMutexRequirements k I ops) (t : Thread) (s : MutexState) (s' s'' : MutexState)
    (hl : ops.lock t s = .returns () s') (hlevel : s'.levels t = 1)
    (hu : ops.unlock t s' = .returns () s'') : s'.ownsExclusive t = true ∧ ¬ s''.ownsExclusive t := by
  refine ⟨LockOK.returns_owns (hl ▸ hm.lock t s), ?_⟩
  have h : UnlockOK k I t s' (ops.unlock t s') := hm.unlock t s' (LockOK.returns_owns (hl ▸ hm.lock t s))
  exact UnlockOK_releases hlevel (hu ▸ h)

/-! ## `shared_lock` ([thread.lock.shared]) -/

/-- The \oldconcept{SharedLockable} requirements ([thread.req.lockable.shared]):
`lock_shared`, `try_lock_shared` and `unlock_shared`. -/
structure SharedLockable (σ : Type) where
  lockShared : σ → Outcome Unit σ
  tryLockShared : σ → Outcome Bool σ
  unlockShared : σ → Outcome Unit σ

/-- A shared mutex as a `SharedLockable` over `MutexState`, as seen by `t`. -/
def sharedMutexLockable (k : MutexKind) (I : MutexImpl) (t : Thread) : SharedLockable MutexState where
  lockShared s := (refSharedOps k I).lockShared t s
  tryLockShared s := (refSharedOps k I).tryLockShared t s
  unlockShared s := (refSharedOps k I).unlockShared t s

/-- `shared_lock<Mutex>` is modelled exactly like `unique_lock`, over a
`SharedLockable`: every member operation is the corresponding shared
operation of the mutex ([thread.lock.shared.cons], [thread.lock.shared.locking],
[thread.lock.shared.mod], [thread.lock.shared.obs]). -/
def sharedLockOps (S : SharedLockable σ) : UniqueLockOps σ ⟨S.lockShared, S.tryLockShared, S.unlockShared⟩ :=
  uniqueLockOps ⟨S.lockShared, S.tryLockShared, S.unlockShared⟩

/-- `shared_lock::lock()` calls `m.lock_shared()` and yields ownership when
it returns. -/
theorem sharedLockOps_lock_returns {σ : Type} (S : SharedLockable σ) (m : σ) (m' : σ)
    (h : S.lockShared m = .returns () m') :
    (sharedLockOps S).lock ⟨some m, false⟩ = some (.returns () ⟨some m', true⟩) :=
  uniqueLockOps_lock_returns ⟨_, _, _⟩ m m' h

/-- `shared_lock::try_lock()` calls `m.try_lock_shared()`. -/
theorem sharedLockOps_tryLock {σ : Type} (S : SharedLockable σ) (m : σ) (r : Bool) (m' : σ)
    (h : S.tryLockShared m = .returns r m') :
    (sharedLockOps S).try_lock ⟨some m, false⟩ = some (.returns r ⟨some m', r⟩) :=
  uniqueLockOps_tryLock ⟨_, _, _⟩ m r m' h

/-- `shared_lock::unlock()` calls `m.unlock_shared()`. -/
theorem sharedLockOps_unlock {σ : Type} (S : SharedLockable σ) (m : σ) (m' : σ)
    (h : S.unlockShared m = .returns () m') :
    (sharedLockOps S).unlock ⟨some m, true⟩ = some (.returns () ⟨some m', false⟩) :=
  uniqueLockOps_unlock ⟨_, _, _⟩ m m' h

/-! ## The free `swap` functions ([thread.lock.unique.mod], [thread.lock.shared.mod]) -/

/-- `swap(x, y)` exchanges the states of two `unique_lock` (or `shared_lock`)
objects; `x`'s mutex and ownership become `y`'s and conversely. -/
def swapLocks (x y : LockObj σ) : LockObj σ × LockObj σ := (y, x)

theorem swapLocks_symmetric (x y : LockObj σ) : swapLocks x y = (y, x) ∧ swapLocks y x = (x, y) := by
  simp [swapLocks]

theorem swapLocks_involutive (x y : LockObj σ) : (swapLocks x y).2 = x ∧ (swapLocks x y).1 = y := by
  simp [swapLocks]

/-- After `swap`, `x.owns_lock()` is `y`'s former ownership
([thread.lock.unique.mod]/7: Effects: Exchanges the state of the two
objects). -/
theorem swapLocks_owns (x y : LockObj σ) : ((swapLocks x y).1).owns = y.owns ∧
    ((swapLocks x y).2).owns = x.owns := by simp [swapLocks]

/-! ## Consistency of the reference implementation with the trace model -/

/-- Every operation of the reference mutex operations is well-formed in the
trace model: `MutexTrace.run` preserves `WF` from the initial state. -/
example (k : MutexKind) (I : MutexImpl) (evs : List Event) (s' : MutexState)
    (h : run I k MutexState.init evs = some s') : s'.WF := run_wf I k MutexState.init evs MutexState.wf_init s' h

/-- The reference mutex operations meet the mutex requirements for all six
mutex types, and the reference timed and shared operations meet their
requirements. -/
theorem reference_implementation_meets_all (I : MutexImpl) (k : MutexKind) :
    MeetsMutexRequirements k I (refOps k I) ∧ MeetsSharedMutexRequirements k I (refSharedOps k I) :=
  ⟨refOps_meets k I, refSharedOps_meets k I⟩

/-- `shared_timed_mutex` also meets the timed shared requirements. -/
theorem reference_sharedTimed_meets (I : MutexImpl) :
    MeetsSharedTimedMutexRequirements I (refSharedOps .sharedTimedMutex I) :=
  refSharedOps_meets_sharedTimed I

/-- Every timed mutex kind has a reference implementation meeting the timed
requirements. -/
theorem reference_timed_meets (k : MutexKind) (I : MutexImpl) :
    MeetsTimedMutexRequirements k I (refTimedOps k I) := refTimedOps_meets k I

end CppStd.Threads.Part05
