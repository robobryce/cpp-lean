import CppStd.Threads.Part05.MutexRequirements
/-!
# Timed mutex types ([thread.timedmutex.requirements]) and the six mutex classes

[thread.timedmutex.requirements.general]: `try_lock_for` and `try_lock_until`.
[thread.mutex.class], [thread.mutex.recursive], [thread.timedmutex.class],
[thread.timedmutex.recursive], [thread.sharedmutex.class],
[thread.sharedtimedmutex.class]: the classes, their synopses and the
behavior of programs that misuse them.
-/

namespace CppStd.Threads.Part05

open MutexState

/-! ## Timed mutex requirements ([thread.timedmutex.requirements.general]) -/

/-- The precondition of the timed locking operations: for `timed_mutex` and
`shared_timed_mutex` the calling thread does not own the mutex
([thread.timedmutex.requirements.general]/2, /8). -/
def TimedLockPre (k : MutexKind) (s : MutexState) (t : Thread) : Prop := LockPre k s t

/-- The semantics of `m.try_lock_for(rel_time)` ([thread.timedmutex.requirements.general]/2–7)
for a call starting at time `start`. Effects: attempts to obtain ownership
within the relative timeout; if `rel_time` is not positive it attempts
without blocking; it returns within the timeout only if it has obtained
ownership. Returns `true` iff ownership was obtained. Throws timeout-related
exceptions only. -/
def TryLockForOK (k : MutexKind) (I : MutexImpl) (t : Thread) (rel : Duration) (start : Time) (s : MutexState) :
    TimedOutcome Bool MutexState → Prop
  | ⟨.returns r s', finish⟩ =>
      ((r = true ∧ s.canAcquireExclusive k I.maxLevel t ∧ s' = s.acquireExclusive t) ∨
        (r = false ∧ s' = s)) ∧
      (0 < rel.rep → finish ≤ start + rel.rep → r = true) ∧
      (rel.nonpos = true → finish = start)
  | ⟨.blocks, _⟩ => False
  | ⟨.throws e s', finish⟩ =>
      s' = s ∧ e = .timeoutRelated ∧ rel.nonpos = false ∧ finish ≤ start + rel.rep

/-- The semantics of `m.try_lock_until(abs_time)` ([thread.timedmutex.requirements.general]/8–14)
for a call starting at time `start`. If `abs_time` has already passed it
attempts without blocking; it returns before the absolute timeout only if
it has obtained ownership. -/
def TryLockUntilOK (k : MutexKind) (I : MutexImpl) (t : Thread) (abs : TimePoint) (start : Time) (s : MutexState) :
    TimedOutcome Bool MutexState → Prop
  | ⟨.returns r s', finish⟩ =>
      ((r = true ∧ s.canAcquireExclusive k I.maxLevel t ∧ s' = s.acquireExclusive t) ∨
        (r = false ∧ s' = s)) ∧
      (finish < abs.ticks → r = true) ∧
      (abs.passed start = true → finish = start)
  | ⟨.blocks, _⟩ => False
  | ⟨.throws e s', finish⟩ =>
      s' = s ∧ e = .timeoutRelated ∧ abs.passed start = false ∧ finish < abs.ticks

/-- The operations of a timed mutex: the mutex operations and the two timed
locking operations, each with the time at which the call starts. -/
structure TimedMutexOps (k : MutexKind) (I : MutexImpl) extends MutexOps k I where
  tryLockFor : Thread → Duration → Time → MutexState → TimedOutcome Bool MutexState
  tryLockUntil : Thread → TimePoint → Time → MutexState → TimedOutcome Bool MutexState

/-- [thread.timedmutex.requirements.general]: a timed mutex of kind `k`
meets the mutex requirements and the semantics of the two timed
operations. -/
structure MeetsTimedMutexRequirements (k : MutexKind) (I : MutexImpl)
    (ops : TimedMutexOps k I) : Prop where
  /-- The mutex requirements. -/
  mutex : MeetsMutexRequirements k I ops.toMutexOps
  /-- `try_lock_for` has the semantics of /2–7. -/
  try_lock_for : ∀ t rel start s, TryLockForOK k I t rel start s (ops.tryLockFor t rel start s)
  /-- `try_lock_until` has the semantics of /8–14. -/
  try_lock_until : ∀ t abs start s, TryLockUntilOK k I t abs start s (ops.tryLockUntil t abs start s)

/-! ### Consequences -/

/-- A timed locking operation that returns `true` has obtained ownership
for the calling thread (Returns). -/
theorem TryLockForOK_returns_true_owns {k : MutexKind} {I : MutexImpl} {t : Thread}
    {rel : Duration} {start : Time} {s s' : MutexState} {finish : Time}
    (h : TryLockForOK k I t rel start s ⟨.returns true s', finish⟩) : s'.ownsExclusive t := by
  obtain ⟨hres, _, _⟩ := h
  exact hres.elim (fun h1 => by rw [h1.2.2]; simp) (fun h2 => absurd h2.1 (by simp))

theorem TryLockUntilOK_returns_true_owns {k : MutexKind} {I : MutexImpl} {t : Thread}
    {abs : TimePoint} {start : Time} {s s' : MutexState} {finish : Time}
    (h : TryLockUntilOK k I t abs start s ⟨.returns true s', finish⟩) : s'.ownsExclusive t := by
  obtain ⟨hres, _, _⟩ := h
  exact hres.elim (fun h1 => by rw [h1.2.2]; simp) (fun h2 => absurd h2.1 (by simp))

/-- A timed locking operation never blocks or throws when the timeout is not
positive: it then returns at the time it started (as if by `try_lock()`). -/
theorem TryLockForOK_nonpos {k : MutexKind} {I : MutexImpl} {t : Thread}
    {rel : Duration} (hrel : rel.nonpos = true) {start : Time} {s : MutexState}
    {o : TimedOutcome Bool MutexState} (h : TryLockForOK k I t rel start s o) :
    ∃ r s', o = ⟨.returns r s', start⟩ := by
  cases o with
  | mk outcome finish =>
    cases outcome with
    | returns r s' =>
      obtain ⟨_, _, hn⟩ := h
      exact ⟨r, s', by rw [hn hrel]⟩
    | blocks => exact absurd h (by simp [TryLockForOK])
    | throws _ _ =>
      obtain ⟨_, _, hn, _⟩ := h
      rw [hrel] at hn; simp at hn

/-- With an already-passed deadline the operation returns at the time it
started. -/
theorem TryLockUntilOK_passed {k : MutexKind} {I : MutexImpl} {t : Thread}
    {abs : TimePoint} {start : Time} (hp : abs.passed start = true) {s : MutexState}
    {o : TimedOutcome Bool MutexState} (h : TryLockUntilOK k I t abs start s o) :
    ∃ r s', o = ⟨.returns r s', start⟩ := by
  cases o with
  | mk outcome finish =>
    cases outcome with
    | returns r s' =>
      obtain ⟨_, _, hn⟩ := h
      exact ⟨r, s', by rw [hn hp]⟩
    | blocks => exact absurd h (by simp [TryLockUntilOK])
    | throws _ _ =>
      obtain ⟨_, _, hn, _⟩ := h
      rw [hp] at hn; simp at hn

/-- A timed locking operation with a positive timeout that returns `false`
returned after the timeout: "returns within the timeout only if it has
obtained ownership". -/
theorem TryLockForOK_false_after_timeout {k : MutexKind} {I : MutexImpl} {t : Thread}
    {rel : Duration} (hpos : 0 < rel.rep) {start : Time} {s s' : MutexState} {finish : Time}
    (h : TryLockForOK k I t rel start s ⟨.returns false s', finish⟩) : start + rel.rep < finish := by
  obtain ⟨hres, hwithin, _⟩ := h
  exact Int.not_le.mp (fun hle => absurd (hwithin hpos hle) (by simp))

/-- A timed locking operation that returns `false` did not return before
the deadline. -/
theorem TryLockUntilOK_false_after_deadline {k : MutexKind} {I : MutexImpl} {t : Thread}
    {abs : TimePoint} {start : Time} {s s' : MutexState} {finish : Time}
    (h : TryLockUntilOK k I t abs start s ⟨.returns false s', finish⟩) : abs.ticks ≤ finish := by
  obtain ⟨hres, hwithin, _⟩ := h
  exact Int.not_lt.mp (fun hlt => absurd (hwithin hlt) (by simp))

/-- With a non-positive timeout the outcome is a `try_lock()` outcome. -/
theorem TryLockForOK_nonpos_tryLockOK {k : MutexKind} {I : MutexImpl} {t : Thread}
    {rel : Duration} (hrel : rel.nonpos = true) {start : Time} {s : MutexState}
    {o : TimedOutcome Bool MutexState} (h : TryLockForOK k I t rel start s o) :
    TryLockOK k I t s o.outcome := by
  obtain ⟨r, s', ho⟩ := TryLockForOK_nonpos hrel h
  subst ho
  obtain ⟨hres, _, _⟩ := h
  cases r with
  | true =>
    exact hres.elim (fun h1 => Or.inl ⟨rfl, h1.2.1, h1.2.2⟩) (fun h2 => absurd h2.1 (by simp))
  | false =>
    exact hres.elim (fun h1 => absurd h1.1 (by simp)) (fun h2 => Or.inr ⟨rfl, h2.2⟩)

/-- With an already-passed deadline the outcome is a `try_lock()` outcome. -/
theorem TryLockUntilOK_passed_tryLockOK {k : MutexKind} {I : MutexImpl} {t : Thread}
    {abs : TimePoint} {start : Time} (hp : abs.passed start = true) {s : MutexState}
    {o : TimedOutcome Bool MutexState} (h : TryLockUntilOK k I t abs start s o) :
    TryLockOK k I t s o.outcome := by
  obtain ⟨r, s', ho⟩ := TryLockUntilOK_passed hp h
  subst ho
  obtain ⟨hres, _, _⟩ := h
  cases r with
  | true =>
    exact hres.elim (fun h1 => Or.inl ⟨rfl, h1.2.1, h1.2.2⟩) (fun h2 => absurd h2.1 (by simp))
  | false =>
    exact hres.elim (fun h1 => absurd h1.1 (by simp)) (fun h2 => Or.inr ⟨rfl, h2.2⟩)

/-! ### Reference implementation -/

/-- Reference timed operations: obtain immediately when possible (at the
start time), otherwise return `false` at the start time when the timeout is
not positive or already passed, and after the timeout otherwise; never
throw, never block. -/
def refTimedOps (k : MutexKind) (I : MutexImpl) : TimedMutexOps k I where
  toMutexOps := refOps k I
  tryLockFor t rel start s :=
    if s.canAcquireExclusive k I.maxLevel t then ⟨.returns true (s.acquireExclusive t), start⟩
    else if rel.nonpos then ⟨.returns false s, start⟩
    else ⟨.returns false s, start + rel.rep + 1⟩
  tryLockUntil t abs start s :=
    if s.canAcquireExclusive k I.maxLevel t then ⟨.returns true (s.acquireExclusive t), start⟩
    else if abs.passed start then ⟨.returns false s, start⟩
    else ⟨.returns false s, abs.ticks⟩

/-- The reference implementation meets the timed mutex requirements for
every timed mutex kind. -/
theorem refTimedOps_meets (k : MutexKind) (I : MutexImpl) :
    MeetsTimedMutexRequirements k I (refTimedOps k I) := by
  refine ⟨refOps_meets k I, ?_, ?_⟩
  · intro t rel start s
    by_cases hc : s.canAcquireExclusive k I.maxLevel t
    · have ho : (refTimedOps k I).tryLockFor t rel start s =
          TimedOutcome.mk (.returns true (s.acquireExclusive t)) start := by simp [refTimedOps, hc]
      rw [ho]
      exact ⟨Or.inl ⟨rfl, hc, rfl⟩, fun _ _ => rfl, fun _ => rfl⟩
    · by_cases hn : rel.nonpos = true
      · have ho : (refTimedOps k I).tryLockFor t rel start s =
            TimedOutcome.mk (.returns false s) start := by simp [refTimedOps, hc, hn]
        rw [ho]
        refine ⟨Or.inr ⟨rfl, rfl⟩, fun hlt => ?_, fun _ => rfl⟩
        have hn' : rel.rep ≤ 0 := by
          simp only [Duration.nonpos] at hn
          exact of_decide_eq_true hn
        omega
      · have ho : (refTimedOps k I).tryLockFor t rel start s =
            TimedOutcome.mk (.returns false s) (start + rel.rep + 1) := by simp [refTimedOps, hc, hn]
        rw [ho]
        refine ⟨Or.inr ⟨rfl, rfl⟩, fun hlt => ?_, fun h => absurd h hn⟩
        have hn' : 0 < rel.rep := by
          simp only [Duration.nonpos] at hn
          omega
        intro hlt
        have h1 : (start + rel.rep) + 1 ≤ start + rel.rep := by simpa using hlt
        have h2 := Int.add_le_add_right h1 (-(start + rel.rep))
        simp at h2
        omega
  · intro t abs start s
    by_cases hc : s.canAcquireExclusive k I.maxLevel t
    · have ho : (refTimedOps k I).tryLockUntil t abs start s =
          TimedOutcome.mk (.returns true (s.acquireExclusive t)) start := by simp [refTimedOps, hc]
      rw [ho]
      exact ⟨Or.inl ⟨rfl, hc, rfl⟩, fun _ => rfl, fun _ => rfl⟩
    · by_cases hp : abs.passed start = true
      · have ho : (refTimedOps k I).tryLockUntil t abs start s =
            TimedOutcome.mk (.returns false s) start := by simp [refTimedOps, hc, hp]
        rw [ho]
        refine ⟨Or.inr ⟨rfl, rfl⟩, fun hlt => ?_, fun _ => rfl⟩
        simp only [TimePoint.passed, decide_eq_true_eq] at hp
        exact absurd (Int.lt_trans hp hlt) (Int.lt_irrefl _)
      · have ho : (refTimedOps k I).tryLockUntil t abs start s =
            TimedOutcome.mk (.returns false s) abs.ticks := by simp [refTimedOps, hc, hp]
        rw [ho]
        exact ⟨Or.inr ⟨rfl, rfl⟩, fun hlt => absurd hlt (Int.lt_irrefl _), fun h => absurd h hp⟩

/-! ## Synopses of the mutex classes -/

/-- One declaration in a class synopsis. -/
structure MemberDecl where
  /-- Name of the member (constructors are named after the class). -/
  name : String
  /-- Spelling of the parameters, in order. -/
  params : List String
  /-- Return type spelling (`""` for constructors and destructors). -/
  ret : String
  /-- Declared `noexcept`. -/
  noexcept : Bool
  /-- Comment attached in the synopsis (e.g. `blocking`). -/
  comment : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Whether a class synopsis declares a member with this name. -/
def hasDecl (ms : List MemberDecl) (name : String) : Bool := ms.any (·.name == name)

/-- Native handle members ([thread.req.native]): every mutex class declares
an implementation-defined `native_handle_type` and a `native_handle()`. -/
def nativeHandleMembers : List MemberDecl :=
  [{ name := "native_handle_type", params := [], ret := "implementation-defined", noexcept := false,
     comment := "see [thread.req.native]" },
   { name := "native_handle", params := [], ret := "native_handle_type", noexcept := false,
     comment := "see [thread.req.native]" }]

/-- The deleted copy constructor and copy assignment operator of every
mutex class. -/
def deletedCopyMembers (className : String) : List MemberDecl :=
  [{ name := className, params := ["const " ++ className ++ "&"], ret := "", noexcept := false },
   { name := "operator=", params := ["const " ++ className ++ "&"], ret := className ++ "&", noexcept := false }]

/-- The destructor. -/
def destructor : MemberDecl := { name := "~", params := [], ret := "", noexcept := false }

/-- The synopsis of each mutex class ([thread.mutex.class],
[thread.mutex.recursive], [thread.timedmutex.class],
[thread.timedmutex.recursive], [thread.sharedmutex.class],
[thread.sharedtimedmutex.class]). `mutex()` is `constexpr` and `noexcept`;
`try_lock()` is `noexcept` exactly for the recursive classes. -/
def mutexSynopsis (k : MutexKind) : List MemberDecl :=
  let n := k.spelling
  let ctor := { name := n, params := [], ret := "", noexcept := true, comment := if k == .mutex then "constexpr" else "" }
  let exclusive :=
    [{ name := "lock", params := [], ret := "void", noexcept := false, comment := "blocking" },
     { name := "try_lock", params := [], ret := "bool", noexcept := k.isRecursive }] ++
    (if k.isTimed then
      [{ name := "try_lock_for", params := ["const chrono::duration<Rep, Period>& rel_time"], ret := "bool", noexcept := false },
       { name := "try_lock_until", params := ["const chrono::time_point<Clock, Duration>& abs_time"], ret := "bool", noexcept := false }]
     else []) ++
    [{ name := "unlock", params := [], ret := "void", noexcept := false }]
  let shared :=
    if k.isShared then
      [{ name := "lock_shared", params := [], ret := "void", noexcept := false, comment := "blocking" },
       { name := "try_lock_shared", params := [], ret := "bool", noexcept := false }] ++
      (if k.isTimed then
        [{ name := "try_lock_shared_for", params := ["const chrono::duration<Rep, Period>& rel_time"], ret := "bool", noexcept := false },
         { name := "try_lock_shared_until", params := ["const chrono::time_point<Clock, Duration>& abs_time"], ret := "bool", noexcept := false }]
       else []) ++
      [{ name := "unlock_shared", params := [], ret := "void", noexcept := false }]
    else []
  [ctor, destructor] ++ deletedCopyMembers n ++ exclusive ++ shared ++ nativeHandleMembers

/-- Every mutex class has a `constexpr`/`noexcept` default constructor, a
destructor, deleted copy operations, `lock`, `try_lock`, `unlock` and the
native handle members. -/
theorem mutexSynopsis_core (k : MutexKind) :
    (hasDecl (mutexSynopsis k)) k.spelling ∧ (hasDecl (mutexSynopsis k)) "~" ∧ (hasDecl (mutexSynopsis k)) "operator=" ∧
    (hasDecl (mutexSynopsis k)) "lock" ∧ (hasDecl (mutexSynopsis k)) "try_lock" ∧ (hasDecl (mutexSynopsis k)) "unlock" ∧
    (hasDecl (mutexSynopsis k)) "native_handle_type" ∧ (hasDecl (mutexSynopsis k)) "native_handle" := by
  simp only [mutexSynopsis, hasDecl, List.any_append, beq_iff_eq]
  cases k <;> decide

/-- Exactly the timed mutex classes declare `try_lock_for` and
`try_lock_until`. -/
theorem mutexSynopsis_timed_iff (k : MutexKind) :
    (hasDecl (mutexSynopsis k)) "try_lock_for" ∧ (hasDecl (mutexSynopsis k)) "try_lock_until" ↔ k.isTimed = true := by
  simp only [mutexSynopsis, hasDecl, List.any_append, beq_iff_eq]
  cases k <;> decide

/-- Exactly the shared mutex classes declare the shared ownership members. -/
theorem mutexSynopsis_shared_iff (k : MutexKind) :
    (hasDecl (mutexSynopsis k)) "lock_shared" ∧ (hasDecl (mutexSynopsis k)) "try_lock_shared" ∧
      (hasDecl (mutexSynopsis k)) "unlock_shared" ↔ k.isShared = true := by
  simp only [mutexSynopsis, hasDecl, List.any_append, beq_iff_eq]
  cases k <;> decide

/-- Exactly `mutex` has a `constexpr` constructor (the second declaration
named like the class is its deleted copy constructor, without comment). -/
theorem mutexSynopsis_constexpr (k : MutexKind) :
    ((mutexSynopsis k).filter (fun m => m.name == k.spelling)).map (·.comment) = ["constexpr", ""] ↔ k = .mutex := by
  simp only [mutexSynopsis, List.filter_cons, List.filter_append, beq_iff_eq]
  cases k <;> decide

/-- `try_lock()` is `noexcept` exactly for the recursive mutex classes. -/
theorem mutexSynopsis_try_lock_noexcept (k : MutexKind) :
    ((mutexSynopsis k).filter (fun m => m.name == "try_lock")).map (·.noexcept) = [k.isRecursive] := by
  simp only [mutexSynopsis, List.filter_cons, List.filter_append, beq_iff_eq]
  cases k <;> decide

/-- The number of members declared in each class synopsis (synopsis check). -/
theorem mutexSynopsis_length (k : MutexKind) : (mutexSynopsis k).length =
    (if k = .mutex then 9 else if k = .recursiveMutex then 9 else if k = .timedMutex then 11
    else if k = .recursiveTimedMutex then 11 else if k = .sharedMutex then 12 else 16) := by
  simp only [mutexSynopsis]; cases k <;> decide

/-! ## Undefined behavior -/

/-- Misuses of a mutex object that make the behavior of the program
undefined ([thread.mutex.class]/5, [thread.mutex.recursive]/4,
[thread.timedmutex.class]/3, [thread.timedmutex.recursive]/4,
[thread.sharedmutex.class]/3, [thread.sharedtimedmutex.class]/3). -/
inductive UbEvent where
  /-- Destroys a mutex object of kind `k` owned by any thread. -/
  | destroysOwnedMutex (k : MutexKind)
  /-- A thread terminates while owning a mutex object of kind `k`. -/
  | threadTerminatesWhileOwning (k : MutexKind)
  /-- A thread that owns a `timed_mutex` calls `lock()`, `try_lock()`,
  `try_lock_for()` or `try_lock_until()` on it. -/
  | relocksOwnedTimedMutex
  /-- A thread attempts to recursively gain any ownership of a shared mutex
  of kind `k`. -/
  | recursiveOwnershipOfSharedMutex (k : MutexKind)
  deriving DecidableEq, Repr

/-- Each misuse has undefined behavior. -/
def UbEvent.behavior : UbEvent → BehaviorClass
  | .destroysOwnedMutex _ | .threadTerminatesWhileOwning _ | .relocksOwnedTimedMutex
  | .recursiveOwnershipOfSharedMutex _ => .undefined

/-- The list of undefined-behavior cases the draft states for each mutex
class. -/
def ubEvents (k : MutexKind) : List UbEvent :=
  [.destroysOwnedMutex k, .threadTerminatesWhileOwning k] ++
  (if k = .timedMutex then [.relocksOwnedTimedMutex] else []) ++
  (if k.isShared then [.recursiveOwnershipOfSharedMutex k] else [])

/-- Every listed case has undefined behavior. -/
theorem ubEvents_undefined (k : MutexKind) : ∀ e ∈ ubEvents k, e.behavior = .undefined := by
  intro e _
  cases e <;> rfl

/-- Destroying an owned mutex or terminating while owning it is undefined
for all six mutex types. -/
theorem ubEvents_core (k : MutexKind) :
    .destroysOwnedMutex k ∈ ubEvents k ∧ .threadTerminatesWhileOwning k ∈ ubEvents k := by
  simp only [ubEvents, List.mem_append, List.mem_cons]
  cases k <;> decide

/-- Relocking an owned mutex is undefined only for `timed_mutex`; for
`mutex` it is a (detected or undetected) deadlock. -/
theorem ubEvents_relock_iff : .relocksOwnedTimedMutex ∈ ubEvents .timedMutex ∧
    ∀ k, k ≠ .timedMutex → .relocksOwnedTimedMutex ∉ ubEvents k := by
  constructor
  · simp [ubEvents]
  · intro k hk; cases k <;> simp_all [ubEvents]

/-- Recursive ownership of a shared mutex is undefined for both shared mutex
types. -/
theorem ubEvents_recursive_shared_iff (k : MutexKind) :
    .recursiveOwnershipOfSharedMutex k ∈ ubEvents k ↔ k.isShared = true := by
  simp only [ubEvents, List.mem_append, List.mem_cons]
  cases k <;> decide

/-- [thread.mutex.class]/4 (note): a program can deadlock if the owner of a
`mutex` calls `lock()`; a conforming implementation may detect it and
report `resource_deadlock_would_occur`. -/
example (I : MutexImpl) (t : Thread) : (refOps .mutex I).lock t (MutexState.init.acquireExclusive t) =
    .throws (.systemError (some .resourceDeadlockWouldOccur)) (MutexState.init.acquireExclusive t) := by
  simp only [refOps]
  rw [ite_eq_right (cannotAcquire_self_nonrecursive .mutex rfl _ _ _ (by
    simp [ownsExclusive, acquireExclusive, exclusiveOwner]))]
  rw [ite_eq_left (by simp [ownsExclusive, acquireExclusive, exclusiveOwner])]

end CppStd.Threads.Part05
