import CppStd.Threads.Part06.ConditionVariable

/-!
# [thread.condition.general]/5, /4: the lifetime of a condition variable, and a
concrete "as if" order

`ConditionGeneral` treats the constructor and destructor as non-steps. This
file makes that explicit: an object has a lifetime stage, member executions
are steps only while the object is live, and the destructor may run once no
thread is waiting for a notification ([thread.condition.condvar]/3 note); a
notified thread then finishes its wait (unblock, relock) after destruction.
Paragraph 4's unspecified total order is derived concretely from the position
order of a trace of steps, which extends the program order of each thread.
-/

namespace CppStd.Threads.Part06

/-! ## Threads that still wait for a notification -/

/-- The threads blocked on the condition variable that have not been
notified yet: they are the threads "blocked on `*this`" in the sense of the
precondition of the destructor ([thread.condition.condvar]/3). -/
def CondVarState.unnotified (c : CondVarState) : List ThreadId :=
  (c.waiters.filter fun w => !w.notified).map Waiter.thread

/-- With no waiter there is no unnotified thread. -/
theorem CondVarState.unnotified_of_isEmpty (c : CondVarState) (h : c.waiters = []) :
    c.unnotified = [] := by simp [CondVarState.unnotified, h]

/-- Every unnotified thread is blocked. -/
theorem CondVarState.mem_unnotified (c : CondVarState) {t : ThreadId}
    (h : t ∈ c.unnotified) : t ∈ c.blocked := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨w, (List.mem_filter.mp hw).1, rfl⟩

/-- `notify_all` notifies every waiter, so no thread waits for a notification
any more ([thread.condition.condvar]/6). -/
theorem CondVarState.notifyAll_unnotified (c : CondVarState) : c.notifyAll.unnotified = [] := by
  simp [CondVarState.unnotified, CondVarState.notifyAll]

/-- The destructor precondition as stated ([thread.condition.condvar]/3: no
thread blocked on `*this`) implies that no thread waits for a notification. -/
theorem CondVarDtorPrecondition.unnotified (s : CondVarSys) (h : CondVarDtorPrecondition s) :
    s.cv.unnotified = [] :=
  CondVarState.unnotified_of_isEmpty _ h

/-- [thread.condition.condvar]/3 note: "all threads have been notified" is
what has to hold before destruction; the threads notified but not yet
unblocked are allowed to finish their wait later. -/
def CondVarDtorRefinedPrecondition (s : CondVarSys) : Prop := s.cv.unnotified = []

/-! ## [thread.condition.general]/5: the lifetime of a condition variable object -/

/-- Stages of the lifetime of one condition variable object. -/
inductive LifetimeStage where
  /-- Not constructed yet. -/
  | notConstructed
  /-- Between the end of the constructor and the start of the destructor. -/
  | live
  /-- The destructor has been started. -/
  | destroyed
  deriving Repr, DecidableEq, Inhabited

/-- A condition variable object together with its lifetime stage and the
abstract state of [thread.condition.general]/3. -/
structure CvObject where
  /-- Lifetime stage of the object. -/
  stage : LifetimeStage
  /-- State of the condition variable and of the calling thread's lock. -/
  sys : CondVarSys
  deriving Repr

/-- [thread.condition.general]/5: construction and destruction are ordinary
steps that need not be synchronized with the member executions: the member
steps are available only while the object is live, the constructor makes the
object live with no waiter, and the destructor may start once no thread waits
for a notification. A notified thread still finishes its wait after the
destructor has started ([thread.condition.condvar]/3 note). -/
inductive LifetimeStep : CvObject → CvObject → Prop where
  /-- The constructor: the object becomes live with no thread blocked
  ([thread.condition.condvar]/2). -/
  | construct (s : CondVarSys) : LifetimeStep ⟨.notConstructed, s⟩ ⟨.live, ⟨s.lock, ⟨[]⟩⟩⟩
  /-- Any atomic step of the member executions, while the object is live. -/
  | member {s s' : CondVarSys} (st : Step s s') : LifetimeStep ⟨.live, s⟩ ⟨.live, s'⟩
  /-- The destructor starts: no thread waits for a notification. -/
  | destroy (s : CondVarSys) (h : CondVarDtorRefinedPrecondition s) :
      LifetimeStep ⟨.live, s⟩ ⟨.destroyed, s⟩
  /-- Part 2 of the wait of a thread that was notified before the destructor
  started: it leaves the (destroyed) object's waiter set. -/
  | leaveNotified (t : ThreadId) (s : CondVarSys) (h : t ∈ s.cv.blocked)
      (hn : t ∉ s.cv.unnotified) :
      LifetimeStep ⟨.destroyed, s⟩ ⟨.destroyed, ⟨s.lock, s.cv.unblock t⟩⟩
  /-- Part 3 of the wait: the thread reacquires the lock after the object has
  been destroyed ("they can subsequently block on the lock specified in the
  wait"). -/
  | relockAfterDestroy (t : ThreadId) (s : CondVarSys) (h : t ∉ s.cv.blocked) :
      LifetimeStep ⟨.destroyed, s⟩ ⟨.destroyed, ⟨uniqueLockBasicLockable.lock t s.lock, s.cv⟩⟩

/-- A finite execution of a condition variable object. -/
inductive LifetimeRun : CvObject → List CvObject → Prop where
  /-- The empty execution. -/
  | nil (o : CvObject) : LifetimeRun o []
  /-- One step followed by a further execution. -/
  | cons (o o' : CvObject) (st : LifetimeStep o o') (path : List CvObject) :
      LifetimeRun o' path → LifetimeRun o (o' :: path)

/-- The behaviour of an execution of a member of `condition_variable` on an
object in a given stage: member executions are defined only on a live object
([thread.condition.general]/5: since construction and destruction need not be
synchronized, a program has to order them itself). -/
def CvObject.executionBehavior (o : CvObject) (_e : SyncEvent) : CppStd.BehaviorClass :=
  if o.stage = LifetimeStage.live then .defined else .undefined

/-- [thread.condition.condvar]/3 note: "Undefined behavior ensues if a thread
waits on `*this` once the destructor has been started". -/
theorem CvObject.executionBehavior_wait_after_destroy (s : CondVarSys) (t : ThreadId)
    (p : WaitPart) :
    CvObject.executionBehavior ⟨.destroyed, s⟩ (SyncEvent.waitPart t p) = .undefined := by
  simp [CvObject.executionBehavior]

/-- Member executions on a live object have defined behaviour. -/
theorem CvObject.executionBehavior_live (s : CondVarSys) (e : SyncEvent) :
    CvObject.executionBehavior ⟨.live, s⟩ e = .defined := by
  simp [CvObject.executionBehavior]

/-- After the destructor has started, no thread can enter the waiting state:
the only steps out of a destroyed object leave or relock an already notified
thread, and neither adds a waiter. -/
theorem LifetimeStep.destroyed_no_enter {s : CondVarSys} {o' : CvObject}
    (st : LifetimeStep ⟨.destroyed, s⟩ o') (t : ThreadId) : o'.sys.cv ≠ s.cv.enter t := by
  cases st with
  | leaveNotified t' _ _ _ =>
      intro heq
      have h1 := CondVarState.enter_length s.cv t
      rw [← heq] at h1
      have h4 : (⟨LifetimeStage.destroyed, ⟨s.lock, s.cv.unblock t'⟩⟩ : CvObject).sys.cv.waiters.length
          = (s.cv.unblock t').waiters.length := rfl
      rw [h4] at h1
      have h2 := CondVarState.unblock_length_le s.cv t'
      omega
  | relockAfterDestroy _ _ _ =>
      intro heq
      have h1 := CondVarState.enter_length s.cv t
      rw [← heq] at h1
      have h4 : (⟨LifetimeStage.destroyed,
          ⟨uniqueLockBasicLockable.lock t s.lock, s.cv⟩⟩ : CvObject).sys.cv.waiters.length =
          s.cv.waiters.length := rfl
      rw [h4] at h1
      omega

/-- [thread.condition.condvar]/3 note: "Only the notification to unblock the
wait needs to happen before destruction." A waiter that has been notified
before the destructor started finishes its wait afterwards: it is unblocked
and reacquires the lock, so its `wait` returns with the postcondition of
[thread.condition.condvar]/11 even though the object is gone. -/
theorem LifetimeRun.notified_waiter_finishes_after_destroy (w t : ThreadId) (s : CondVarSys)
    (hown : uniqueLockBasicLockable.owns s.lock w = true) : LifetimeRun ⟨.live, s⟩
    [⟨.live, ⟨uniqueLockBasicLockable.unlock w s.lock, s.cv.enter w⟩⟩,
       ⟨.live, ⟨uniqueLockBasicLockable.unlock w s.lock, (s.cv.enter w).notifyAll⟩⟩,
       ⟨.destroyed, ⟨uniqueLockBasicLockable.unlock w s.lock, (s.cv.enter w).notifyAll⟩⟩,
       ⟨.destroyed, ⟨uniqueLockBasicLockable.unlock w s.lock, (s.cv.enter w).notifyAll.unblock w⟩⟩,
       ⟨.destroyed, ⟨uniqueLockBasicLockable.lock w (uniqueLockBasicLockable.unlock w s.lock), (s.cv.enter w).notifyAll.unblock w⟩⟩] := by
  have hw : w ∈ ((s.cv.enter w).notifyAll).blocked := by
    rw [CondVarState.blocked_notifyAll]; simp [CondVarState.blocked_enter]
  have hd : CondVarDtorRefinedPrecondition
      ⟨uniqueLockBasicLockable.unlock w s.lock, (s.cv.enter w).notifyAll⟩ :=
    CondVarState.notifyAll_unnotified _
  refine LifetimeRun.cons _ _ (LifetimeStep.member (Step.release w s hown)) _ ?_
  refine LifetimeRun.cons _ _ (LifetimeStep.member (Step.notifyAll t _)) _ ?_
  refine LifetimeRun.cons _ _ (LifetimeStep.destroy _ hd) _ ?_
  refine LifetimeRun.cons _ _ (LifetimeStep.leaveNotified w _ hw ?_) _ ?_
  · simp [CondVarState.unnotified, CondVarState.notifyAll]
  · refine LifetimeRun.cons _ _ (LifetimeStep.relockAfterDestroy w _ ?_) _ ?_
    · simpa [CondVarState.blocked_unblock] using CondVarState.blocked_unblock _ w
    · exact LifetimeRun.nil _

/-- The end state of the previous execution: the notified thread owns the
lock again after the object has been destroyed. -/
theorem LifetimeRun.notified_waiter_owns_lock_after_destroy (w t : ThreadId) (s : CondVarSys)
    (hown : uniqueLockBasicLockable.owns s.lock w = true) :
    uniqueLockBasicLockable.owns (uniqueLockBasicLockable.lock w (uniqueLockBasicLockable.unlock w s.lock)) w = true ∧
      w ∉ ((s.cv.enter w).notifyAll.unblock w).blocked :=
  ⟨uniqueLockBasicLockable.lock_owns w _, CondVarState.blocked_unblock _ w⟩

/-- [thread.condition.condvar]/13: the loop `while (!pred()) wait(lock);`
performs another `wait(lock)` whenever `pred()` evaluates to `false`; the
remaining loop is the same loop one evaluation further. -/
theorem waitPred_go_shift (pred : Nat → Bool) (fuel k : Nat) :
    waitPred.go pred (k + 1) fuel = (waitPred.go (fun n => pred (n + 1)) k fuel).map (fun r => r + 1) := by
  induction fuel generalizing k with
  | zero => simp only [waitPred.go]; split <;> simp
  | succ n ih => simp only [waitPred.go]; split <;> simp [ih]

/-- [thread.condition.condvar]/13: if `pred()` is initially `false`, the loop
waits once and continues with the predicate shifted by one evaluation. -/
theorem waitPred_rewaits (pred : Nat → Bool) (fuel : Nat) (h : pred 0 = false) :
    waitPred (fuel + 1) pred = (waitPred fuel (fun n => pred (n + 1))).map (fun r => r + 1) := by
  simp only [waitPred, waitPred.go, h]
  exact waitPred_go_shift pred fuel 0

/-- [thread.condition.condvar]/3 note: a waiting thread "calling the wait
functions in a loop" re-executes `wait` after each `false` evaluation of
the predicate. After the destructor has started (which is allowed once every
thread has been notified), that next `wait` is not a step of a live object:
its behaviour is undefined, and no step can add the thread to the waiter set
of the destroyed object. -/
theorem wait_loop_after_destroy (pred : Nat → Bool) (fuel : Nat) (h : pred 0 = false)
    (s : CondVarSys) (t : ThreadId) {o' : CvObject}
    (st : LifetimeStep ⟨.destroyed, s⟩ o') :
    waitPred (fuel + 1) pred = (waitPred fuel (fun n => pred (n + 1))).map (fun r => r + 1) ∧
      o'.sys.cv ≠ s.cv.enter t ∧
      CvObject.executionBehavior ⟨.destroyed, s⟩ (SyncEvent.waitPart t WaitPart.release) = .undefined :=
  ⟨waitPred_rewaits pred fuel h, st.destroyed_no_enter t,
    CvObject.executionBehavior_wait_after_destroy s t WaitPart.release⟩

/-! ## [thread.condition.general]/4: a concrete "as if" order -/

variable {L : Type} [BL : BasicLockable L]

/-- A step as an event of the "as if" order, performed by its thread. -/
def Step.event {L : Type} [BL : BasicLockable L] {s s' : CondSys L} (st : Step s s') : SyncEvent :=
  match st with
  | release t _ _ => .waitPart t WaitPart.release
  | unblock t _ _ => .waitPart t WaitPart.unblock
  | reacquire t _ _ => .waitPart t WaitPart.reacquire
  | notifyOne t _ _ _ => .notifyOne t
  | notifyAll t _ => .notifyAll t

/-- An execution that records each step together with its source and target
state. -/
abbrev CondTrace (L : Type) [BL : BasicLockable L] :=
  List ((s : CondSys L) × (s' : CondSys L) × Step s s')

/-- A trace whose steps are consecutive. -/
inductive TracedRun : CondSys L → CondTrace L → Prop where
  /-- The empty execution. -/
  | nil (s : CondSys L) : TracedRun s []
  /-- One step followed by a further execution. -/
  | cons (s s' : CondSys L) (st : Step s s') (path : CondTrace L) :
      TracedRun s' path → TracedRun s (⟨s, s', st⟩ :: path)

/-- The states of a traced run form a `Run`. -/
theorem TracedRun.toRun {s : CondSys L} {tr : CondTrace L} (h : TracedRun s tr) :
    Run s (tr.map fun p => p.2.1) := by
  induction h with
  | nil => exact Run.nil _
  | cons s s' st path _ ih => exact Run.cons s s' st _ ih

/-- The positioned events of a trace: the event of each step with its index. -/
def CondTrace.events (tr : CondTrace L) : List (SyncEvent × Nat) :=
  tr.zipIdx.map fun q => (q.1.2.2.event, q.2)

/-- Program order within a thread ([intro.multithread]): an event at an
earlier position of the trace of the same thread happens before it. -/
def TraceHappensBefore (a b : SyncEvent × Nat) : Prop := a.2 < b.2 ∧ a.1.thread = b.1.thread

/-- A key that distinguishes the three parts of a wait. -/
def WaitPart.toNat : WaitPart → Nat
  | release => 0
  | unblock => 1
  | reacquire => 2

/-- A key that distinguishes events: the kind of event, the thread and the
part of the wait. -/
def SyncEvent.key : SyncEvent → Nat × Nat × Nat
  | notifyOne t => (0, t, 0)
  | notifyAll t => (1, t, 0)
  | waitPart t p => (2, t, WaitPart.toNat p)

/-- The key distinguishes events. -/
theorem SyncEvent.key_injective {e f : SyncEvent} (h : e.key = f.key) : e = f := by
  cases e with
  | notifyOne t =>
      cases f with
      | notifyOne t' => simp only [SyncEvent.key, Prod.mk.injEq] at h <;> (simp at h) <;> rw [h]
      | notifyAll t' => simp only [SyncEvent.key, Prod.mk.injEq] at h <;> (try simp at h)
      | waitPart t' p' => cases p' <;> simp only [SyncEvent.key, Prod.mk.injEq, WaitPart.toNat] at h <;> (try simp at h)
  | notifyAll t =>
      cases f with
      | notifyOne t' => simp only [SyncEvent.key, Prod.mk.injEq] at h <;> (try simp at h)
      | notifyAll t' => simp only [SyncEvent.key, Prod.mk.injEq] at h <;> (simp at h) <;> rw [h]
      | waitPart t' p' => cases p' <;> simp only [SyncEvent.key, Prod.mk.injEq, WaitPart.toNat] at h <;> (try simp at h)
  | waitPart t p =>
      cases f with
      | notifyOne t' => cases p <;> simp only [SyncEvent.key, Prod.mk.injEq, WaitPart.toNat] at h <;> (try simp at h)
      | notifyAll t' => cases p <;> simp only [SyncEvent.key, Prod.mk.injEq, WaitPart.toNat] at h <;> (try simp at h)
      | waitPart t' p' =>
          cases p <;> cases p' <;>
            simp only [SyncEvent.key, Prod.mk.injEq, WaitPart.toNat] at h <;> (simp at h) <;> rw [h]

/-- Lexicographic order on keys. -/
def KeyLt (x y : Nat × Nat × Nat) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 < y.2.2)))

theorem KeyLt_irrefl (x : Nat × Nat × Nat) : ¬ KeyLt x x := by unfold KeyLt; omega

theorem KeyLt_trans {x y z : Nat × Nat × Nat} (h₁ : KeyLt x y) (h₂ : KeyLt y z) : KeyLt x z := by
  unfold KeyLt at h₁ h₂ ⊢
  omega

theorem KeyLt_total (x y : Nat × Nat × Nat) (h : x ≠ y) : KeyLt x y ∨ KeyLt y x := by
  unfold KeyLt
  rcases Nat.lt_or_ge x.1 y.1 with h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases Nat.lt_or_ge y.1 x.1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · have e1 : x.1 = y.1 := Nat.le_antisymm h2 h1
      rcases Nat.lt_or_ge x.2.1 y.2.1 with h3 | h3
      · exact Or.inl (Or.inr ⟨e1, Or.inl h3⟩)
      · rcases Nat.lt_or_ge y.2.1 x.2.1 with h4 | h4
        · exact Or.inr (Or.inr ⟨e1.symm, Or.inl h4⟩)
        · have e2 : x.2.1 = y.2.1 := Nat.le_antisymm h4 h3
          have hne : x.2.2 ≠ y.2.2 := by
            intro he
            apply h
            exact Prod.ext e1 (Prod.ext e2 he)
          rcases Nat.lt_or_ge x.2.2 y.2.2 with h5 | h5
          · exact Or.inl (Or.inr ⟨e1, Or.inr ⟨e2, h5⟩⟩)
          · have h5' : y.2.2 < x.2.2 := by omega
            exact Or.inr (Or.inr ⟨e1.symm, Or.inr ⟨e2.symm, h5'⟩⟩)

/-- The "as if" order of a trace: the position order; the key breaks ties
between distinct events at the same position. -/
def TraceLt (a b : SyncEvent × Nat) : Prop := a.2 < b.2 ∨ (a.2 = b.2 ∧ KeyLt a.1.key b.1.key)

theorem TraceLt.irrefl (a : SyncEvent × Nat) : ¬ TraceLt a a := by
  intro h
  rcases h with h | ⟨_, hk⟩
  · exact Nat.lt_irrefl _ h
  · exact KeyLt_irrefl _ hk

theorem TraceLt.trans {a b c : SyncEvent × Nat} (h₁ : TraceLt a b) (h₂ : TraceLt b c) : TraceLt a c := by
  unfold TraceLt at h₁ h₂ ⊢
  rcases h₁ with h₁ | ⟨h₁, hk₁⟩ <;> rcases h₂ with h₂ | ⟨h₂, hk₂⟩
  · exact Or.inl (Nat.lt_trans h₁ h₂)
  · exact Or.inl (Nat.lt_of_lt_of_le h₁ (Nat.le_of_eq h₂))
  · exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_of_eq h₁) h₂)
  · exact Or.inr ⟨h₁.trans h₂, KeyLt_trans hk₁ hk₂⟩

/-- A strict total order on a set of events that is consistent with a
"happens before" relation: the generic form of `AsIfOrder`
([thread.condition.general]/4). -/
structure TotalOrderExtension (E : Type) (hb : E → E → Prop) where
  /-- `lt a b`: `a` is executed before `b`. -/
  lt : E → E → Prop
  /-- Irreflexive. -/
  irrefl (a : E) : ¬ lt a a
  /-- Transitive. -/
  trans {a b c : E} : lt a b → lt b c → lt a c
  /-- Total on distinct events. -/
  total (a b : E) (h : a ≠ b) : lt a b ∨ lt b a
  /-- Consistent with happens-before. -/
  consistent {a b : E} : hb a b → lt a b

/-- Every `AsIfOrder` is a total order extension of happens-before. -/
def AsIfOrder.toTotalOrderExtension {hb : SyncEvent → SyncEvent → Prop} (o : AsIfOrder hb) :
    TotalOrderExtension SyncEvent hb where
  lt := o.lt
  irrefl := o.irrefl
  trans := o.trans
  total := o.total
  consistent := o.consistent

/-- [thread.condition.general]/4: the position order of a trace of atomic
steps is a single unspecified total order that is consistent with the
happens-before (program) order: a total order extension derived from a
concrete relation rather than postulated. -/
def traceAsIfOrder : TotalOrderExtension (SyncEvent × Nat) TraceHappensBefore where
  lt := TraceLt
  irrefl := TraceLt.irrefl
  trans := TraceLt.trans
  total a b h := by
    unfold TraceLt
    by_cases hpos : a.2 = b.2
    · have hne : a.1.key ≠ b.1.key := fun hk => h (by
        cases a; cases b
        simp only [Prod.mk.injEq]
        exact ⟨SyncEvent.key_injective hk, hpos⟩)
      rcases KeyLt_total _ _ hne with hk | hk
      · exact Or.inl (Or.inr ⟨hpos, hk⟩)
      · exact Or.inr (Or.inr (And.intro hpos.symm hk))
    · omega
  consistent h := Or.inl h.1

/-- The as-if order of a trace places the parts of one thread's wait in
program order. -/
theorem traceAsIfOrder_programOrder (t : ThreadId) (i j : Nat) (h : i < j) :
    TraceLt (SyncEvent.waitPart t WaitPart.release, i) (SyncEvent.waitPart t WaitPart.reacquire, j) :=
  Or.inl h

end CppStd.Threads.Part06

