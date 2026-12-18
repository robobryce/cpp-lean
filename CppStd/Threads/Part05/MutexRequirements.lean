import CppStd.Threads.Part05.Model
/-!
# Mutex requirements ([thread.mutex.requirements]) and mutex types

[thread.mutex.requirements.general], [thread.mutex.requirements.mutex.general]:
the six mutex types, their common requirements on `lock`, `try_lock` and
`unlock`, and the error conditions they report.
-/

namespace CppStd.Threads.Part05

/-! ## Mutex types -/

/-- The six mutex types ([thread.mutex.requirements.mutex.general]/1). -/
inductive MutexKind where
  /-- `std::mutex` ([thread.mutex.class]). -/
  | mutex
  /-- `std::recursive_mutex` ([thread.mutex.recursive]). -/
  | recursiveMutex
  /-- `std::timed_mutex` ([thread.timedmutex.class]). -/
  | timedMutex
  /-- `std::recursive_timed_mutex` ([thread.timedmutex.recursive]). -/
  | recursiveTimedMutex
  /-- `std::shared_mutex` ([thread.sharedmutex.class]). -/
  | sharedMutex
  /-- `std::shared_timed_mutex` ([thread.sharedtimedmutex.class]). -/
  | sharedTimedMutex
  deriving DecidableEq, Repr, Inhabited

namespace MutexKind

/-- The spelling of the class. -/
def spelling : MutexKind → String
  | mutex => "mutex"
  | recursiveMutex => "recursive_mutex"
  | timedMutex => "timed_mutex"
  | recursiveTimedMutex => "recursive_timed_mutex"
  | sharedMutex => "shared_mutex"
  | sharedTimedMutex => "shared_timed_mutex"

/-- A recursive mutex lets its owner acquire additional levels of ownership. -/
def isRecursive : MutexKind → Bool
  | recursiveMutex | recursiveTimedMutex => true
  | _ => false

/-- A mutex with `try_lock_for` and `try_lock_until`. -/
def isTimed : MutexKind → Bool
  | timedMutex | recursiveTimedMutex | sharedTimedMutex => true
  | _ => false

/-- A mutex with a shared lock ownership mode. -/
def isShared : MutexKind → Bool
  | sharedMutex | sharedTimedMutex => true
  | _ => false

/-- The mutex types, in the order of [thread.mutex.requirements.mutex.general]/1. -/
def mutexTypes : List MutexKind :=
  [.mutex, .recursiveMutex, .timedMutex, .recursiveTimedMutex, .sharedMutex, .sharedTimedMutex]

/-- The timed mutex types ([thread.timedmutex.requirements.general]/1). -/
def timedMutexTypes : List MutexKind := [.timedMutex, .recursiveTimedMutex, .sharedTimedMutex]

/-- The shared mutex types ([thread.sharedmutex.requirements.general]/1). -/
def sharedMutexTypes : List MutexKind := [.sharedMutex, .sharedTimedMutex]

/-- The shared timed mutex types ([thread.sharedtimedmutex.requirements.general]/1). -/
def sharedTimedMutexTypes : List MutexKind := [.sharedTimedMutex]

/-- Every mutex type is either recursive or non-recursive
([thread.mutex.requirements.general]/1). -/
theorem recursive_or_not (k : MutexKind) : k.isRecursive = true ∨ k.isRecursive = false := by
  cases k <;> simp

/-- Every mutex type grants ownership to one agent only (exclusive) or to
many agents as well (shared). -/
theorem exclusive_or_shared (k : MutexKind) : k.isShared = true ∨ k.isShared = false := by
  cases k <;> simp

/-- The mutex types are six distinct kinds. -/
theorem mutexTypes_nodup : mutexTypes.Nodup := by decide
theorem mutexTypes_length : mutexTypes.length = 6 := by decide

/-- Every mutex type is a standard-library type that is timed iff it has the
timed members, shared iff it has shared members; the table of
[thread.mutex.requirements.mutex.general]/1 is exhaustive. -/
theorem mem_mutexTypes (k : MutexKind) : k ∈ mutexTypes := by
  cases k <;> decide

/-- The timed mutex types are exactly the timed mutex types. -/
theorem mem_timedMutexTypes_iff (k : MutexKind) : k ∈ timedMutexTypes ↔ k.isTimed = true := by
  cases k <;> decide

/-- The shared mutex types are exactly the shared mutex types. -/
theorem mem_sharedMutexTypes_iff (k : MutexKind) : k ∈ sharedMutexTypes ↔ k.isShared = true := by
  cases k <;> decide

/-- The shared timed mutex types are both timed and shared. -/
theorem mem_sharedTimedMutexTypes_iff (k : MutexKind) :
    k ∈ sharedTimedMutexTypes ↔ (k.isTimed = true ∧ k.isShared = true) := by
  cases k <;> decide

end MutexKind

/-! ## Implementation-defined quantities -/

/-- Implementation-defined quantities of the mutex types. -/
structure MutexImpl where
  /-- Maximum number of levels of ownership a single thread can acquire on a
  recursive mutex ([thread.mutex.recursive]/3: unspecified). -/
  maxLevel : Nat
  /-- At least one level can be acquired. -/
  maxLevel_pos : 1 ≤ maxLevel
  /-- Maximum number of execution agents that can share a shared lock on a
  single shared mutex type ([thread.sharedmutex.requirements.general]/2:
  unspecified, but at least 10000). -/
  maxShared : Nat
  maxShared_ge : 10000 ≤ maxShared

/-- Default implementation parameters (the smallest allowed). -/
def MutexImpl.default : MutexImpl := ⟨1, by decide, 10000, by decide⟩

/-! ## When ownership can be obtained -/

/-- The precondition of `lock`, `try_lock`, `try_lock_for` and
`try_lock_until` for non-recursive mutex types: the calling thread does not
own the mutex ([thread.mutex.requirements.mutex.general]/5, /12). -/
def LockPre (k : MutexKind) (s : MutexState) (t : Thread) : Prop :=
  k.isRecursive = true ∨ ¬ s.ownsExclusive t

/-- Whether `t` can obtain (a further level of) exclusive ownership of a
mutex of kind `k` in state `s` without waiting for another agent. -/
def MutexState.canAcquireExclusive (k : MutexKind) (maxLevel : Nat)
    (s : MutexState) (t : Thread) : Prop :=
  (s.exclusiveOwner = none ∧ s.shared = []) ∨
  (k.isRecursive = true ∧ s.ownsExclusive t ∧ s.levels t < maxLevel)

/-- Whether a thread that holds no ownership can obtain a shared lock in
state `s` (no exclusive owner, fewer than `maxShared` shared owners). -/
def MutexState.canAcquireShared (maxShared : Nat) (s : MutexState) : Prop :=
  s.exclusiveOwner = none ∧ s.shared.length < maxShared

namespace MutexState

/-- Another thread than the exclusive owner cannot acquire a non-recursive
mutex: `try_lock` fails and `lock` blocks until the owner releases
([thread.mutex.class]/1). -/
theorem cannotAcquire_other (k : MutexKind) (hk : k.isRecursive = false) (maxLevel : Nat)
    (s : MutexState) (t u : Thread) (h : s.exclusiveOwner = some u) :
    ¬ s.canAcquireExclusive k maxLevel t := by
  intro hc
  rcases hc with ⟨h1, _⟩ | h2
  · rw [h] at h1; simp at h1
  · have hr := h2.1
    rw [hk] at hr; simp at hr

/-- The exclusive owner of a non-recursive mutex cannot acquire it again:
`lock()` would deadlock ([thread.mutex.class]/4 note, /5). -/
theorem cannotAcquire_self_nonrecursive (k : MutexKind) (hk : k.isRecursive = false) (maxLevel : Nat)
    (s : MutexState) (t : Thread) (h : s.ownsExclusive t) : ¬ s.canAcquireExclusive k maxLevel t := by
  intro hc
  rcases hc with ⟨h1, _⟩ | h2
  · have ho : s.exclusiveOwner = some t := by simpa [ownsExclusive] using h
    rw [ho] at h1; simp at h1
  · have hr := h2.1
    rw [hk] at hr; simp at hr

/-- A recursive mutex cannot be acquired beyond the maximum level
([thread.mutex.recursive]/3). -/
theorem cannotAcquire_maxLevel (maxLevel : Nat) (hm : 0 < maxLevel) (s : MutexState) (t : Thread)
    (h : s.levels t = maxLevel) : ¬ s.canAcquireExclusive .recursiveMutex maxLevel t := by
  intro hc
  have hpos : 0 < s.levels t := by rw [h]; exact hm
  obtain ⟨n, h1, h2'⟩ := excl_of_levels s t hpos
  rcases hc with ⟨ho, _⟩ | h2
  · have hot : s.exclusiveOwner = some t := by simp [exclusiveOwner, h1]
    rw [hot] at ho; simp at ho
  · have hl := h2.2.2
    rw [h] at hl
    exact absurd hl (Nat.lt_irrefl maxLevel)

/-- After the exclusive owner of a well-formed state has released every level
of ownership, any thread can acquire the mutex ([thread.mutex.recursive]/3,
[thread.mutex.class]/1). -/
theorem canAcquireExclusive_after_releaseAll (k : MutexKind) (maxLevel : Nat)
    (s : MutexState) (t u : Thread) (ho : s.exclusiveOwner = some u) (hwf : s.WF) :
    s.releaseAll.canAcquireExclusive k maxLevel t := by
  refine Or.inl ⟨releaseAll_owner s, ?_⟩
  have hs : s.shared = [] := by
    rcases hwf.2.2 with h | h
    · rw [h] at ho; simp at ho
    · exact h
  show (match s.excl with | some val => (⟨none, s.shared⟩ : MutexState) | none => s).shared = []
  split
  · exact hs
  · next heq =>
    simp only [exclusiveOwner, heq, Option.map_none] at ho
    exact absurd ho (by simp)

/-- An unowned mutex can be acquired by any thread. -/
theorem canAcquireExclusive_init (k : MutexKind) (maxLevel : Nat) (t : Thread) :
    MutexState.init.canAcquireExclusive k maxLevel t := by
  refine Or.inl ⟨?_, rfl⟩
  simp [init, exclusiveOwner]

/-- A well-formed initial state admits a shared lock. -/
theorem canAcquireShared_of_empty (maxShared : Nat) (h : 0 < maxShared) :
    MutexState.init.canAcquireShared maxShared := by
  refine ⟨?_, h⟩
  simp [init, exclusiveOwner]

/-- At the maximum number of shared owners no further shared lock can be
obtained: the excess agents block
([thread.sharedmutex.requirements.general]/2). -/
theorem cannotAcquireShared_max (maxShared : Nat) (s : MutexState)
    (h : s.shared.length = maxShared) : ¬ s.canAcquireShared maxShared := by
  intro hc; unfold canAcquireShared at hc; omega

/-- Releasing one shared lock at the maximum lets a waiting agent acquire
it. -/
theorem canAcquireShared_after_releaseShared (maxShared : Nat) (s : MutexState) (t : Thread)
    (hwf : s.WF) (ho : s.ownsShared t) (h : s.shared.length = maxShared) :
    (s.releaseShared t).canAcquireShared maxShared := by
  refine ⟨?_, ?_⟩
  · rw [releaseShared]; exact exclusiveOwner_of_ownsShared s hwf t ho
  · have hpos : 0 < maxShared := by
      rw [← h]; exact List.length_pos_of_mem (List.mem_of_elem_eq_true ho)
    rw [releaseShared, List.length_erase_of_mem (List.mem_of_elem_eq_true ho), h]
    omega

/-- A shared lock cannot be obtained while an exclusive lock is held. -/
theorem cannotAcquireShared_of_owner (maxShared : Nat) (s : MutexState) (u : Thread)
    (h : s.exclusiveOwner = some u) : ¬ s.canAcquireShared maxShared := by
  intro hc; unfold canAcquireShared at hc; rw [h] at hc; simp at hc

/-- The list `List.range n` has no duplicates. -/
theorem range_nodup : ∀ n : Nat, (List.range n).Nodup
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ]
    refine (List.nodup_append).mpr ⟨range_nodup n, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    simp only [List.mem_range] at ha
    omega

/-- At least 10000 execution agents can simultaneously share a shared lock:
for every `n` below the maximum there is a well-formed state with `n`
distinct shared owners that still admits one more. -/
theorem exists_shared_n (I : MutexImpl) (n : Nat) (hn : n < I.maxShared) :
    ∃ s : MutexState, s.shared.length = n ∧ s.shared.Nodup ∧ s.canAcquireShared I.maxShared := by
  refine ⟨⟨none, List.range n⟩, List.length_range, range_nodup n, ⟨rfl, ?_⟩⟩
  rw [List.length_range]; exact hn

end MutexState

open MutexState

/-! ## Semantics of the mutex operations -/

/-- The semantics of `m.lock()` ([thread.mutex.requirements.mutex.general]/5–11):
Returns `void` with the calling thread owning one more level, and only once
ownership can be obtained (Effects: "blocks the calling thread until
ownership of the mutex can be obtained"); otherwise it blocks. If it throws,
it throws `system_error` with error condition `operation_not_permitted` or
`resource_deadlock_would_occur` and has no effect. -/
def LockOK (k : MutexKind) (I : MutexImpl) (t : Thread) (s : MutexState) :
    Outcome Unit MutexState → Prop
  | .returns v s' => v = () ∧ s.canAcquireExclusive k I.maxLevel t ∧ s' = s.acquireExclusive t
  | .blocks => ¬ s.canAcquireExclusive k I.maxLevel t
  | .throws e s' => s' = s ∧ ∃ c, e = .systemError (some c) ∧
      (c = .operationNotPermitted ∨ c = .resourceDeadlockWouldOccur)

/-- The semantics of `m.try_lock()` ([thread.mutex.requirements.mutex.general]/12–19):
attempts without blocking; `true` iff ownership was obtained; on failure no
effect; an implementation may fail spuriously; throws nothing. -/
def TryLockOK (k : MutexKind) (I : MutexImpl) (t : Thread) (s : MutexState) :
    Outcome Bool MutexState → Prop
  | .returns r s' => (r = true ∧ s.canAcquireExclusive k I.maxLevel t ∧ s' = s.acquireExclusive t) ∨
      (r = false ∧ s' = s)
  | .blocks => False
  | .throws _ _ => False

/-- The semantics of `m.unlock()` ([thread.mutex.requirements.mutex.general]/20–25):
Precondition: the calling thread owns the mutex. Effects: releases one level
of ownership. Returns `void`. Throws nothing. -/
def UnlockOK (_k : MutexKind) (_I : MutexImpl) (t : Thread) (s : MutexState) :
    Outcome Unit MutexState → Prop
  | .returns v s' => s.ownsExclusive t ∧ s' = s.releaseExclusive ∧ v = ()
  | .blocks => False
  | .throws _ _ => False

/-- The operations of a mutex object of kind `k` on its abstract state. -/
structure MutexOps (k : MutexKind) (I : MutexImpl) where
  lock : Thread → MutexState → Outcome Unit MutexState
  tryLock : Thread → MutexState → Outcome Bool MutexState
  unlock : Thread → MutexState → Outcome Unit MutexState

/-- [thread.mutex.requirements.mutex]/1–2 (notes): the mutex types meet the
Lockable requirements; the requirements on the three expressions for every
state and thread. -/
structure MeetsMutexRequirements (k : MutexKind) (I : MutexImpl)
    (ops : MutexOps k I) : Prop where
  /-- `m.lock()` is well-formed and has the semantics of /5–11. -/
  lock : ∀ t s, LockOK k I t s (ops.lock t s)
  /-- `m.try_lock()` is well-formed and has the semantics of /12–19. -/
  try_lock : ∀ t s, TryLockOK k I t s (ops.tryLock t s)
  /-- `m.unlock()` is well-formed and, when the calling thread owns the mutex
  (Preconditions), has the semantics of /20–25. -/
  unlock : ∀ t s, s.ownsExclusive t = true → UnlockOK k I t s (ops.unlock t s)

/-! ### Consequences of the semantics -/

/-- After `lock()` returns, the calling thread owns the mutex
([thread.mutex.requirements.mutex.general]/9: Postconditions). -/
theorem LockOK.returns_owns {k : MutexKind} {I : MutexImpl} {t : Thread} {s : MutexState}
    {s' : MutexState} (h : LockOK k I t s (.returns () s')) : s'.ownsExclusive t := by
  obtain ⟨_, _, h2⟩ := h
  rw [h2]; simp

/-- If `lock()` returns in a state where another thread owns a non-recursive
mutex, the semantics is violated: `lock()` blocks. -/
theorem LockOK_blocks_of_other_owner {k : MutexKind} {I : MutexImpl} (hk : k.isRecursive = false)
    {t u : Thread} {s : MutexState} {s' : MutexState}
    (h : s.exclusiveOwner = some u) : ¬ LockOK k I t s (.returns () s') := by
  intro hl
  obtain ⟨_, hc, _⟩ := hl
  exact MutexState.cannotAcquire_other k hk I.maxLevel s t u h hc

/-- A recursive mutex lets the owner call `lock()` again: the state after a
second `lock()` has one more level than before. -/
theorem LockOK_recursive_two_levels {I : MutexImpl} {t : Thread} {s : MutexState}
    {s' : MutexState} (H : LockOK .recursiveMutex I t s (.returns () s')) :
    s'.levels t = s.levels t + 1 := by
  obtain ⟨_, _, h2⟩ := H
  rw [h2, acquireExclusive_owns]

/-- In a recursive mutex whose owner is below the maximum level, `lock()` by
the owner can return (need not block). -/
theorem canAcquire_recursive_owner {I : MutexImpl} {t : Thread} {s : MutexState}
    (h : s.ownsExclusive t) (hl : s.levels t < I.maxLevel) :
    s.canAcquireExclusive .recursiveMutex I.maxLevel t :=
  Or.inr ⟨rfl, h, hl⟩

/-- `try_lock()` returning `false` is conforming in every state: an
implementation may fail to obtain the lock even if it is not held by any
other thread ([thread.mutex.requirements.mutex.general]/13). -/
theorem TryLockOK_spurious (k : MutexKind) (I : MutexImpl) (t : Thread) (s : MutexState) :
    TryLockOK k I t s (.returns false s) := by
  simp [TryLockOK]

/-- `try_lock()` never throws or blocks, and returns `true` only when
ownership was obtainable. -/
theorem TryLockOK_true_of_canAcquire {k : MutexKind} {I : MutexImpl} {t : Thread}
    {s : MutexState} (h : s.canAcquireExclusive k I.maxLevel t) :
    TryLockOK k I t s (.returns true (s.acquireExclusive t)) := by
  simp [TryLockOK, h]

/-- `try_lock()` returning `true` means the calling thread owns the mutex. -/
theorem TryLockOK_returns_true_owns {k : MutexKind} {I : MutexImpl} {t : Thread}
    {s s' : MutexState} (h : TryLockOK k I t s (.returns true s')) : s'.ownsExclusive t := by
  obtain ⟨_, _, h2⟩ | ⟨ht, _⟩ := h
  · rw [h2]; simp
  · simp at ht

/-- After `unlock()` returns from a single level, the thread no longer owns
the mutex ([thread.mutex.requirements.mutex.general]/22). -/
theorem UnlockOK_releases {k : MutexKind} {I : MutexImpl} {t : Thread} {s s' : MutexState}
    (hl : s.levels t = 1) (h : UnlockOK k I t s (.returns () s')) : ¬ s'.ownsExclusive t := by
  obtain ⟨_, h2, _⟩ := h
  rw [h2]
  simp only [ownsExclusive, releaseExclusive_last s t hl]
  simp

/-- `unlock()` by the sole owner of a well-formed state yields a state in
which any thread can acquire the mutex. -/
theorem UnlockOK_then_canAcquire {k : MutexKind} {I : MutexImpl} {t u : Thread} {s s' : MutexState}
    (hwf : s.WF) (hl : s.levels t = 1) (h : UnlockOK k I t s (.returns () s')) :
    s'.canAcquireExclusive k I.maxLevel u := by
  obtain ⟨ho, h2, _⟩ := h
  have hs : s.shared = [] := by
    rcases hwf.2.2 with h1 | h1
    · simp [ownsExclusive, h1] at ho
    · exact h1
  rw [h2]
  refine Or.inl ⟨releaseExclusive_last s t hl, ?_⟩
  rw [releaseExclusive_shared, hs]

/-- The result of a `try_lock()` call, as a Boolean (a thrown or blocked
call has no result; it is recorded as `false`). -/
def Outcome.resultBool {σ : Type} : Outcome Bool σ → Bool
  | .returns r _ => r
  | _ => false

/-- Recommended practice ([thread.mutex.requirements.mutex.general]/14): an
implementation should ensure that `try_lock()` does not consistently return
`false` in the absence of contending acquisitions. Modelled on the list of
results of an uncontended sequence of calls. -/
def NotConsistentlyFalse (results : List Bool) : Prop := results.any (· = true) = true

/-- Any sequence containing a `true` result is not consistently false. -/
theorem notConsistentlyFalse_of_mem_true {results : List Bool} (h : true ∈ results) :
    NotConsistentlyFalse results := by
  simp only [NotConsistentlyFalse, List.any_eq_true]
  exact ⟨true, h, rfl⟩

/-- The empty sequence of results is consistently false. -/
theorem notConsistentlyFalse_nil : ¬ NotConsistentlyFalse [] := by
  simp only [NotConsistentlyFalse, List.any_nil]; decide

/-- Recommended practice, modelled: over a sequence of states visited by an
uncontended mutex, the results of `try_lock()` should not be consistently
`false`. -/
def TryLockFair (k : MutexKind) (I : MutexImpl) (ops : MutexOps k I) (t : Thread)
    (states : List MutexState) : Prop :=
  NotConsistentlyFalse (states.map (fun s => (ops.tryLock t s).resultBool))

/-- A sequence of states in which a `try_lock()` returning `true` occurred
is fair. -/
theorem tryLockFair_of_returns_true {k : MutexKind} {I : MutexImpl} {ops : MutexOps k I}
    {t : Thread} {states : List MutexState} {s : MutexState} {s' : MutexState}
    (hs : s ∈ states) (h : ops.tryLock t s = .returns true s') :
    TryLockFair k I ops t states := by
  apply notConsistentlyFalse_of_mem_true
  simp only [List.mem_map]
  exact ⟨s, hs, by rw [h]; rfl⟩

/-! ### A reference implementation -/

instance (k : MutexKind) (maxLevel : Nat) (s : MutexState) (t : Thread) :
    Decidable (s.canAcquireExclusive k maxLevel t) := by
  unfold canAcquireExclusive; infer_instance

instance (maxShared : Nat) (s : MutexState) : Decidable (s.canAcquireShared maxShared) := by
  unfold canAcquireShared; infer_instance

/-- A reference implementation of a mutex of kind `k`: `lock()` returns as
soon as ownership can be obtained, blocks while another thread owns the
mutex, and reports a detected deadlock (`resource_deadlock_would_occur`) when
the owner of a non-recursive mutex calls `lock()`; `try_lock()` never fails
spuriously; `unlock()` releases one level (its precondition is assumed). -/
def refOps (k : MutexKind) (I : MutexImpl) : MutexOps k I where
  lock t s :=
    if s.canAcquireExclusive k I.maxLevel t then .returns () (s.acquireExclusive t)
    else if s.ownsExclusive t then .throws (.systemError (some .resourceDeadlockWouldOccur)) s
    else .blocks
  tryLock t s :=
    if s.canAcquireExclusive k I.maxLevel t then .returns true (s.acquireExclusive t)
    else .returns false s
  unlock t s := if s.ownsExclusive t then .returns () (s.releaseExclusive) else .returns () s

/-- The reference implementation meets the mutex requirements. -/
theorem refOps_meets (k : MutexKind) (I : MutexImpl) : MeetsMutexRequirements k I (refOps k I) := by
  refine ⟨fun t s => ?_, fun t s => ?_, fun t s => ?_⟩
  · by_cases h : s.canAcquireExclusive k I.maxLevel t
    · have ho : (refOps k I).lock t s = .returns () (s.acquireExclusive t) := by simp [refOps, h]
      rw [ho]; exact ⟨rfl, h, rfl⟩
    · by_cases ho : s.ownsExclusive t = true
      · have hw : (refOps k I).lock t s =
            .throws (.systemError (some .resourceDeadlockWouldOccur)) s := by simp [refOps, h, ho]
        rw [hw]; exact ⟨rfl, _, rfl, Or.inr rfl⟩
      · have hw : (refOps k I).lock t s = .blocks := by simp [refOps, h, ho]
        rw [hw]; exact h
  · by_cases h : s.canAcquireExclusive k I.maxLevel t
    · have ho : (refOps k I).tryLock t s = .returns true (s.acquireExclusive t) := by simp [refOps, h]
      rw [ho]; exact Or.inl ⟨rfl, h, rfl⟩
    · have ho : (refOps k I).tryLock t s = .returns false s := by simp [refOps, h]
      rw [ho]; exact Or.inr ⟨rfl, rfl⟩
  · intro h
    have ho : (refOps k I).unlock t s = .returns () (s.releaseExclusive) := by simp [refOps, h]
    rw [ho]
    exact ⟨h, rfl, rfl⟩

/-! ## Error conditions ([thread.mutex.requirements.mutex]/3) -/

/-- The situations that give rise to error conditions reported by member
functions of the mutex types. -/
inductive ErrorCause where
  /-- Any native handle type manipulated is not available. -/
  | nativeHandleUnavailable
  /-- The thread does not have the privilege to perform the operation. -/
  | noPrivilege
  /-- A native handle type manipulated as part of mutex construction is
  incorrect. -/
  | invalidNativeHandle
  deriving DecidableEq, Repr, Inhabited

/-- Table [thread.mutex.requirements.mutex]/3: error conditions and their
causes. -/
def mutexErrorConditions : List (ErrCond × ErrorCause) :=
  [(.resourceUnavailableTryAgain, .nativeHandleUnavailable),
   (.operationNotPermitted, .noPrivilege),
   (.invalidArgument, .invalidNativeHandle)]

/-- The error conditions of the table are distinct. -/
theorem mutexErrorConditions_nodup : mutexErrorConditions.map Prod.fst |>.Nodup := by decide

/-- The error conditions named for `lock()` ([thread.mutex.requirements.mutex.general]/7). -/
def lockErrorConditions : List ErrCond := [.operationNotPermitted, .resourceDeadlockWouldOccur]

/-- The error conditions named for `lock()` are exactly those `LockOK` allows
to be thrown. -/
theorem LockOK_throws_cond {k : MutexKind} {I : MutexImpl} {t : Thread} {s : MutexState}
    {e : Exception} {s' : MutexState} (h : LockOK k I t s (.throws e s')) :
    ∃ c ∈ lockErrorConditions, e = .systemError (some c) := by
  obtain ⟨_, c, hc, hcd⟩ := h
  exact ⟨c, by simp [lockErrorConditions, hcd], hc⟩

/-! ## Properties of the mutex types ([thread.mutex.requirements.mutex]/2) -/

/-- The syntactic properties the draft states for a library type. -/
structure TypeProps where
  /-- Meets the DefaultConstructible requirements. -/
  defaultConstructible : Bool
  /-- Meets the Destructible requirements. -/
  destructible : Bool
  /-- Is copyable. -/
  copyable : Bool
  /-- Is movable. -/
  movable : Bool
  /-- Is a standard-layout class ([class.prop]). -/
  standardLayout : Bool
  deriving DecidableEq, Repr

/-- All mutex types are default-constructible and destructible, neither
copyable nor movable ([thread.mutex.requirements.mutex]/2), and
standard-layout classes ([thread.mutex.class]/3,
[thread.mutex.recursive]/2, [thread.timedmutex.class]/2,
[thread.timedmutex.recursive]/2, [thread.sharedmutex.class]/2,
[thread.sharedtimedmutex.class]/2). -/
def mutexTypeProps : MutexKind → TypeProps := fun _ =>
  ⟨true, true, false, false, true⟩

/-- The outcome of default-initializing a mutex object: either the initial
state, or an exception of type `system_error`
([thread.mutex.requirements.mutex]/2). -/
inductive InitOutcome where
  /-- Initialization succeeded. -/
  | constructed (state : MutexState)
  /-- Initialization failed. -/
  | failed (e : Exception)
  deriving DecidableEq, Repr

/-- If initialization fails, a `system_error` is thrown. -/
def InitOK : InitOutcome → Prop
  | .constructed s => s = MutexState.init
  | .failed e => e = .systemError none

/-- Deleted copy and assignment ([thread.mutex.class] synopsis): the mutex
types are neither copyable nor movable. -/
theorem mutexTypeProps_not_copyable (k : MutexKind) :
    (mutexTypeProps k).copyable = false ∧ (mutexTypeProps k).movable = false := by
  simp [mutexTypeProps]

end CppStd.Threads.Part05
