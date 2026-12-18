import CppStd.Core
import CppStd.Threads.Part08.Exec
import CppStd.Threads.Part08.Protectable
import CppStd.Threads.Part08.Rcu
import CppStd.Threads.Part08.RcuBase

/-!
# Class `rcu_domain` ([saferecl.rcu.domain])

Abstract state: the evaluations pending in the domain and the stack of open
regions (most recent first) with the thread that opened each.
-/

namespace CppStd.Threads.Part08

/-- An open region of RCU protection in the state of a domain: the thread
that opened it and a fresh identity. -/
structure OpenRegion where
  /-- The thread whose `lock` opened the region. -/
  thread : ThreadId
  /-- Identity of the region. -/
  id : Nat
  deriving Repr, DecidableEq

/-- Abstract state of an `rcu_domain` object. -/
structure RcuDomainState (D : Type) where
  /-- Evaluations scheduled in the domain and not yet invoked. -/
  pending : List (ScheduledEval D) := []
  /-- Open regions, most recently opened first. -/
  openRegions : List OpenRegion := []
  /-- Fresh names for regions. -/
  nextId : Nat := 0
  deriving Repr

namespace RcuDomainState

/-- The regions of thread `t` that are open. -/
def openOf (D : Type) (s : RcuDomainState D) (t : ThreadId) : List OpenRegion :=
  s.openRegions.filter fun r => r.thread == t

/-- The unclosed region of `t` that was most recently opened, if any. -/
def mostRecent? (D : Type) (s : RcuDomainState D) (t : ThreadId) : Option OpenRegion :=
  (s.openOf D t).head?

end RcuDomainState

/-! ## [saferecl.rcu.domain.general]: synopsis and Lockable -/

/-- A function signature: return type, parameter types, `noexcept`. -/
structure Signature where
  ret : QualType
  params : List QualType
  isNoexcept : Bool

/-- [thread.req.lockable.req]: the `Lockable` requirements are the three
member functions `lock`, `try_lock` and `unlock`. -/
structure Lockable where
  lock : Signature
  tryLock : Signature
  unlock : Signature

/-- [saferecl.rcu.domain.general]/1: `rcu_domain` meets the `Lockable`
requirements; its synopsis declares a deleted copy constructor and assignment
and the three members, all `noexcept`. -/
def rcuDomainLockable : Lockable where
  lock := ⟨.unqual (.fundamental .void), [], true⟩
  tryLock := ⟨.unqual (.fundamental .bool), [], true⟩
  unlock := ⟨.unqual (.fundamental .void), [], true⟩

/-- The copy constructor and copy assignment of `rcu_domain` are deleted
(synopsis). -/
structure RcuDomainCopyMembers where
  copyCtorDeleted : Bool
  copyAssignDeleted : Bool

def rcuDomainCopyMembers : RcuDomainCopyMembers :=
  ⟨true, true⟩

/-! ## [saferecl.rcu.domain.members] Member functions -/

/-- [saferecl.rcu.domain.members]/1: Effects of `lock()` called by thread `t`:
opens a region of RCU protection. -/
def LockEffect (D : Type) (t : ThreadId) (s s' : RcuDomainState D) : Prop :=
  s'.openRegions = ⟨t, s.nextId⟩ :: s.openRegions ∧ s'.nextId = s.nextId + 1 ∧ s'.pending = s.pending

/-- [saferecl.rcu.domain.members]/2 (Remarks): calls to `lock` do not introduce
a data race involving `*this`. -/
def LockNoRace (x : Execution) (lockCalls : Eval → Bool) (thisLoc : MemLoc) : Prop :=
  x.NoDataRaceInvolving lockCalls thisLoc

/-- [saferecl.rcu.domain.members]/3–/4: `try_lock()` is equivalent to
`lock()` and returns `true`. -/
def TryLockSpec (D : Type) (t : ThreadId) (s s' : RcuDomainState D) (result : Bool) : Prop :=
  LockEffect D t s s' ∧ result = true

theorem try_lock_returns_true (D : Type) (t : ThreadId) {s s' : RcuDomainState D} {r : Bool}
    (h : TryLockSpec D t s s' r) : r = true := h.2

/-- [saferecl.rcu.domain.members]/6: Preconditions of `unlock()` called by
thread `t`: a call to `lock` that opened an unclosed region is sequenced
before the call. -/
def UnlockPre (D : Type) (t : ThreadId) (s : RcuDomainState D) : Prop :=
  (s.mostRecent? D t).isSome = true

/-- [saferecl.rcu.domain.members]/7: Effects of `unlock()`: closes the
unclosed region most recently opened by `t` and may invoke scheduled
evaluations in `*this`. -/
structure UnlockEffect (D : Type) (t : ThreadId) (s s' : RcuDomainState D) : Prop where
  /-- The region closed: the most recent one of `t`. -/
  closed : ∃ r, s.mostRecent? D t = some r ∧ s'.openRegions = s.openRegions.erase r
  /-- Scheduled evaluations may have been invoked. -/
  invoked : MayInvoke D s.pending s'.pending

/-- [saferecl.rcu.domain.members]/10 (Remarks): calls to `unlock` do not
introduce a data race involving `*this`; evaluation of scheduled evaluations
can still cause a data race. -/
def UnlockNoRace (x : Execution) (unlockCalls : Eval → Bool) (thisLoc : MemLoc) : Prop :=
  x.NoDataRaceInvolving unlockCalls thisLoc

theorem mem_openOf_of_mostRecent (D : Type) (t : ThreadId) (s : RcuDomainState D) (r : OpenRegion)
    (h : s.mostRecent? D t = some r) : r ∈ s.openRegions := by
  rw [RcuDomainState.mostRecent?] at h
  obtain ⟨ys, hy⟩ := List.head?_eq_some_iff.mp h
  have hmem : r ∈ s.openOf D t := hy ▸ List.mem_cons_self ..
  exact (List.mem_filter.mp (show r ∈ List.filter _ _ from hmem)).1

/-- Closing a region decreases the number of open regions by one. -/
theorem unlock_length (D : Type) (t : ThreadId) {s s' : RcuDomainState D} (h : UnlockEffect D t s s') :
    s'.openRegions.length + 1 = s.openRegions.length := by
  obtain ⟨r, hr, he⟩ := h.closed
  have hmem := mem_openOf_of_mostRecent D t s r hr
  rw [he, List.length_erase_of_mem hmem]
  have := List.length_pos_of_mem hmem
  omega

/-- Every other open region stays open. -/
theorem unlock_keeps_others (D : Type) (t : ThreadId) {s s' : RcuDomainState D} (h : UnlockEffect D t s s')
    (r : OpenRegion) (hr : r ∈ s'.openRegions) : r ∈ s.openRegions := by
  obtain ⟨c, _, he⟩ := h.closed
  rw [he] at hr
  exact List.mem_of_mem_erase hr

/-- [saferecl.rcu.domain.members]/6 (Note): if scheduled evaluations acquire
resources held across an invocation of `unlock` on `*this`, deadlock can
occur; `DeadlockPossible` applied to `unlock` is unspecified exactly when
such evaluations acquire resources. -/
theorem unlock_deadlock_iff (acquires : Bool) :
    DeadlockPossible acquires = BehaviorClass.unspecified ↔ acquires = true := by
  simp [DeadlockPossible]

/-! ## [saferecl.rcu.domain.func] Non-member functions -/

/-- [saferecl.rcu.domain.func]: `rcu_default_domain` returns a reference to a
static-duration object of type `rcu_domain`; the same object every time. -/
structure DefaultDomain where
  /-- The object's identity. -/
  obj : DomainId
  /-- Static storage duration ([basic.stc.static]). -/
  duration : StorageDuration := .static
  deriving Repr

/-- The reference returned by the `i`th call to `rcu_default_domain`. -/
def rcuDefaultDomainRef (dd : DefaultDomain) (_i : Nat) : DomainId := dd.obj

/-- A reference to the same object is returned every time. -/
theorem rcu_default_domain_same (dd : DefaultDomain) (i j : Nat) :
    rcuDefaultDomainRef dd i = rcuDefaultDomainRef dd j := rfl

/-- [saferecl.rcu.domain.func] `rcu_synchronize(dom)`: Effects: if the call
does not strongly happen before the lock opening a region `R` on `dom`, it
blocks until the `unlock` closing `R` happens; Synchronization: that `unlock`
strongly happens before the return from `rcu_synchronize`. -/
structure RcuSynchronizeSpec (x : RcuExecution) (call ret : Eval) (d : DomainId) : Prop where
  /-- Effects: for every region `R` on `dom` whose lock the call does not
  strictly precede, the closing `unlock` happens before the call returns. -/
  effects : ∀ t (R : Region (x.trace t d)),
    x.StronglyHappensBefore call (x.regionStart t d R) ∨
      x.HappensBefore (x.regionEnd t d R) ret
  /-- Synchronization: the `unlock` closing `R` strongly happens before the
  return. -/
  sync : ∀ t (R : Region (x.trace t d)),
    x.StronglyHappensBefore call (x.regionStart t d R) ∨
      x.StronglyHappensBefore (x.regionEnd t d R) ret

/-- [saferecl.rcu.domain.func] `rcu_barrier(dom)`: may evaluate any scheduled
evaluations in `dom`; blocks until every evaluation scheduled before the call
has been evaluated; Synchronization: those evaluations strongly happen before
the return. -/
structure RcuBarrierSpec (D : Type) (x : RcuExecution) (call ret : Eval) (d : DomainId)
    (s s' : RcuDomainState D) : Prop where
  /-- Effects: may evaluate scheduled evaluations in `dom`. -/
  invoked : MayInvoke D s.pending s'.pending
  /-- For every evaluation `E` that happens before the call and schedules `F`
  in `dom`, `F` strongly happens before the return. -/
  sync : ∀ E F, x.schedules E F = some d → x.HappensBefore E call →
    x.StronglyHappensBefore F ret

/-- [saferecl.rcu.domain.func] `rcu_retire(p, d, dom)`: the possible outcomes
of the Effects clause. -/
inductive RcuRetireOutcome (D : Type) (ops : DeleterOps D) (p : Pointer) (d : D) :
    RcuDomainState D → RcuDomainState D → Type where
  /-- May allocate memory: the allocation fails with `bad_alloc`; no effects. -/
  | badAlloc : RcuRetireOutcome D ops p d s s
  /-- Initializing `d1` from `std::move(d)` exits via an exception; no
  evaluation is scheduled. -/
  | initThrows (e : Exception) (h : ops.moveCtor d = .throws e) :
      RcuRetireOutcome D ops p d s s
  /-- Initializes `d1` from `std::move(d)`, schedules `d1(p)` in `dom`, and
  may invoke scheduled evaluations in `dom`. -/
  | schedules (d1 : D) (h : ops.moveCtor d = .ok d1) :
      MayInvoke D (s.pending ++ [{ ptr := p, del := d1 }]) s'.pending →
      RcuRetireOutcome D ops p d s s'

/-- How `rcu_retire` exits, for each outcome. -/
inductive RcuRetireExit {D : Type} {ops : DeleterOps D} {p : Pointer} {d : D} {s : RcuDomainState D} :
    (s' : RcuDomainState D) → RcuRetireOutcome D ops p d s s' → Prop where
  /-- Exits via `bad_alloc`. -/
  | badAlloc : RcuRetireExit s .badAlloc
  /-- Exits via the exception thrown by the initialization of `d1`. -/
  | initThrows (e : Exception) (h : ops.moveCtor d = .throws e) : RcuRetireExit s (.initThrows e h)
  /-- Exits normally after scheduling an evaluation. -/
  | schedules (d1 : D) (h : ops.moveCtor d = .ok d1) (m : MayInvoke D (s.pending ++ [{ ptr := p, del := d1 }]) s'.pending) :
      RcuRetireExit s' (.schedules d1 h m)

/-- Every outcome exits in one of the three ways. -/
theorem rcu_retire_exit {D : Type} {ops : DeleterOps D} {p : Pointer} {d : D} {s s' : RcuDomainState D}
    (h : RcuRetireOutcome D ops p d s s') : RcuRetireExit s' h := by
  cases h with
  | badAlloc => exact .badAlloc
  | initThrows e he => exact .initThrows e he
  | schedules d1 he hm => exact .schedules d1 he hm

/-- The outcome exits via an exception ([saferecl.rcu.domain.func] Throws
clause: `bad_alloc` or any exception thrown by the initialization of `d1`). -/
def ExitsViaException {D : Type} {ops : DeleterOps D} {p : Pointer} {d : D} {s s' : RcuDomainState D}
    (h : RcuRetireOutcome D ops p d s s') : Prop :=
  match h with
  | .badAlloc => True
  | .initThrows _ _ => True
  | .schedules _ _ _ => False

/-- Throws clause: `bad_alloc`, or an exception thrown by the initialization of `d1`. -/
def AllowedRcuRetireThrow (D : Type) (ops : DeleterOps D) (d : D) (e : Exception) : Prop :=
  e = Exception.bad_alloc ∨ ops.moveCtor d = .throws e

/-- Every exception `rcu_retire` exits via is one the Throws clause allows. -/
theorem rcu_retire_throws {D : Type} {ops : DeleterOps D} {p : Pointer} {d : D} {s s' : RcuDomainState D}
    (h : RcuRetireOutcome D ops p d s s') (he : ExitsViaException h) :
    ∃ e, AllowedRcuRetireThrow D ops d e := by
  cases h with
  | badAlloc => exact ⟨.bad_alloc, Or.inl rfl⟩
  | initThrows e' he' => exact ⟨e', Or.inr he'⟩
  | schedules _ _ _ => simp [ExitsViaException] at he

/-- Note in [saferecl.rcu.domain.func]: if `rcu_retire` exits via an
exception, no evaluation is scheduled and nothing else happens. -/
theorem rcu_retire_exception_no_effect {D : Type} {ops : DeleterOps D} {p : Pointer} {d : D}
    {s s' : RcuDomainState D} (h : RcuRetireOutcome D ops p d s s') (he : ExitsViaException h) :
    s' = s := by
  cases h with
  | badAlloc => rfl
  | initThrows _ _ => rfl
  | schedules _ _ _ => simp [ExitsViaException] at he

/-- If the initialization of `d1` does not throw, `rcu_retire` does not exit
via an exception thrown by it: the exit is `bad_alloc` or normal. -/
theorem rcu_retire_exit_of_moveCtor_ok {D : Type} {ops : DeleterOps D} {p : Pointer} {d : D}
    {s s' : RcuDomainState D} (h : RcuRetireOutcome D ops p d s s')
    (hc : ∃ d1, ops.moveCtor d = .ok d1) (he : ExitsViaException h) :
    s' = s ∧ ¬ ∃ e, ops.moveCtor d = .throws e := by
  cases h with
  | badAlloc =>
      obtain ⟨d1, hc⟩ := hc
      refine ⟨rfl, fun ⟨e, hth⟩ => ?_⟩
      exact absurd (hth.symm.trans hc) (by simp)
  | initThrows e' he' =>
      obtain ⟨d1, hc⟩ := hc
      exact absurd (he'.symm.trans hc) (by simp)
  | schedules _ _ _ => simp [ExitsViaException] at he

/-- Requirements on `D` that [saferecl.rcu.domain.func] states for
`rcu_retire`: Mandates `is_move_constructible_v<D>` and `d(p)` well-formed;
Expects `D` meets `Cpp17MoveConstructible` and `Cpp17Destructible`. The
requirements of [cpp17.moveconstructible] and [cpp17.destructible] are owned
by the library clauses and are parameters here. -/
structure RcuRetireReqs (D : Type) (ops : DeleterOps D) (p : Pointer) : Type where
  /-- Mandates: `is_move_constructible_v<D>` is `true`. -/
  moveConstructible : Prop
  /-- Expects: `D` meets `Cpp17Destructible`. -/
  destructible : Prop

/-- Mandates: `d(p)` is well-formed for every `d` of type `D`: `call` is total. -/
theorem rcu_retire_callWellFormed (D : Type) (ops : DeleterOps D) (p : Pointer) (d : D) :
    ∃ o, ops.call d p = o :=
  ⟨ops.call d p, rfl⟩

/-- The mandates and preconditions of `rcu_retire` for a requirement record
`r` hold when both of its requirements do. -/
def MeetsRcuRetireReqs (r : RcuRetireReqs D ops p) : Prop :=
  r.moveConstructible ∧ r.destructible

end CppStd.Threads.Part08
