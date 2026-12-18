import CppStd.Threads.Part06.Chrono

/-!
# [thread.condition.general]: condition variables in general

Paragraphs 1–5 are modelled by a small-step transition system over the
abstract state of one condition variable together with the state of the lock
its waiters use: the three atomic parts of every wait ([thread.condition.general]/3)
are single steps, notifications are single steps, and the "as if" total order of
[thread.condition.general]/4 is a strict total order on these steps consistent
with happens-before. Paragraph 6 (`rel-to-abs`) is in `CppStd.Threads.Part06.Chrono`.
-/

namespace CppStd.Threads.Part06

variable {L : Type} [BL : BasicLockable L]

/-! ## Abstract state of a condition variable -/

/-- A thread blocked in a wait on a condition variable, together with whether a
notification has reached it ([thread.condition.condvar]/8: unblocks when
signaled by `notify_one`/`notify_all`, or spuriously). -/
structure Waiter where
  /-- The blocked thread. -/
  thread : ThreadId
  /-- Whether a `notify_one`/`notify_all` has selected this waiter. -/
  notified : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Abstract state of a `condition_variable` ([thread.condition.condvar]):
the threads currently blocked in a wait on it. -/
structure CondVarState where
  waiters : List Waiter
  deriving Repr, DecidableEq, Inhabited

/-- [thread.condition.condvar]/3 (destructor precondition): there is no
thread blocked on the condition variable. -/
def CondVarState.noneBlocked (c : CondVarState) : Prop := c.waiters = []

/-- Threads blocked on the condition variable. -/
def CondVarState.blocked (c : CondVarState) : List ThreadId := c.waiters.map Waiter.thread

/-- [thread.condition.condvar]/5 `notify_one`: "if any threads are blocked
waiting for `*this`, unblocks one of those threads". If none is blocked
there is no effect; otherwise any one of the blocked threads may be the one
selected; the selected waiter is marked as notified. -/
def CondVarState.markNotified (c : CondVarState) (t : ThreadId) : CondVarState :=
  ⟨c.waiters.map fun w => if w.thread = t then { w with notified := true } else w⟩

/-- The possible results of `notify_one()`: one per blocked thread, or the
unchanged state if no thread is blocked. -/
def CondVarState.notifyOneOutcomes (c : CondVarState) : List CondVarState :=
  if c.waiters.isEmpty then [c]
  else c.blocked.map (c.markNotified ·)

/-- [thread.condition.condvar]/6 `notify_all`: "unblocks all threads that are
blocked waiting for `*this`". -/
def CondVarState.notifyAll (c : CondVarState) : CondVarState :=
  ⟨c.waiters.map fun w => { w with notified := true }⟩

/-- The waiting thread `t` leaves the set of waiters ([thread.condition.general]/3,
part 2: the unblocking of the wait). -/
def CondVarState.unblock (c : CondVarState) (t : ThreadId) : CondVarState :=
  ⟨c.waiters.filter fun w => w.thread != t⟩

/-- Thread `t` enters the set of waiters, unnotified ([thread.condition.general]/3,
part 1: entry into the waiting state). -/
def CondVarState.enter (c : CondVarState) (t : ThreadId) : CondVarState :=
  ⟨c.waiters ++ [⟨t, false⟩]⟩

theorem CondVarState.blocked_notifyAll (c : CondVarState) :
    c.notifyAll.blocked = c.blocked := by
  simp [CondVarState.notifyAll, CondVarState.blocked]

theorem CondVarState.blocked_enter (c : CondVarState) (t : ThreadId) :
    (c.enter t).blocked = c.blocked ++ [t] := by
  simp [CondVarState.enter, CondVarState.blocked]

theorem CondVarState.blocked_unblock (c : CondVarState) (t : ThreadId) :
    t ∉ (c.unblock t).blocked := by
  simp [CondVarState.unblock, CondVarState.blocked]
/-- Entering the waiting state adds exactly one waiter; leaving and
notifications never add one. -/
theorem CondVarState.enter_length (c : CondVarState) (t : ThreadId) :
    (c.enter t).waiters.length = c.waiters.length + 1 := by
  simp [CondVarState.enter]

theorem CondVarState.unblock_length_le (c : CondVarState) (t : ThreadId) :
    (c.unblock t).waiters.length ≤ c.waiters.length := by
  simp [CondVarState.unblock]; exact List.length_filter_le _ _

theorem CondVarState.markNotified_length (c : CondVarState) (t : ThreadId) :
    (c.markNotified t).waiters.length = c.waiters.length := by
  simp [CondVarState.markNotified]

theorem CondVarState.notifyAll_length (c : CondVarState) :
    c.notifyAll.waiters.length = c.waiters.length := by
  simp [CondVarState.notifyAll]

theorem CondVarState.notifyOneOutcomes_length (c : CondVarState) {c' : CondVarState}
    (h : c' ∈ c.notifyOneOutcomes) : c'.waiters.length = c.waiters.length := by
  simp only [CondVarState.notifyOneOutcomes] at h
  split at h
  · simp only [List.mem_singleton] at h; subst h; rfl
  · simp only [List.mem_map] at h
    obtain ⟨t, _, rfl⟩ := h; exact CondVarState.markNotified_length c t


theorem CondVarState.unblock_keep (c : CondVarState) (t u : ThreadId) (h : u ∈ c.blocked)
    (htu : u ≠ t) : u ∈ (c.unblock t).blocked := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
  refine List.mem_map.mpr ⟨w, ?_, rfl⟩
  simp only [CondVarState.unblock, List.mem_filter, hw, true_and, bne_iff_ne]
  exact htu

/-- `notify_all` marks every waiter as notified. -/
theorem CondVarState.notifyAll_notified (c : CondVarState) :
    ∀ w ∈ c.notifyAll.waiters, w.notified = true := by
  simp [CondVarState.notifyAll]

theorem CondVarState.markNotified_thread (c : CondVarState) (t : ThreadId) (w : Waiter)
    (hw : w ∈ (c.markNotified t).waiters) : ∃ v, v ∈ c.waiters ∧ v.thread = w.thread := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  refine ⟨v, hv, ?_⟩
  split <;> rfl

/-- `notify_one` changes no waiter except by marking one as notified: the set
of blocked threads is unchanged. -/
theorem CondVarState.notifyOneOutcomes_blocked (c : CondVarState) {c' : CondVarState}
    (h : c' ∈ c.notifyOneOutcomes) : c'.blocked = c.blocked := by
  simp only [CondVarState.notifyOneOutcomes] at h
  split at h
  · simp only [List.mem_singleton] at h; subst h; rfl
  · simp only [List.mem_map] at h
    obtain ⟨t, _, rfl⟩ := h
    simp only [CondVarState.blocked, CondVarState.markNotified, List.map_map]
    apply List.map_congr_left
    intro w hw
    by_cases hwt : w.thread = t <;> simp [hwt]

/-- `notify_one` with no blocked thread leaves the state unchanged. -/
theorem CondVarState.notifyOneOutcomes_of_isEmpty (c : CondVarState) (h : c.waiters.isEmpty) :
    c.notifyOneOutcomes = [c] := by simp [CondVarState.notifyOneOutcomes, h]

/-- Every `notify_one` outcome with a blocked thread marks some blocked
thread as notified and leaves every other waiter untouched. -/
theorem CondVarState.notifyOneOutcomes_mem (c : CondVarState) {c' : CondVarState}
    (h : c' ∈ c.notifyOneOutcomes) (hne : c.waiters ≠ []) :
    ∃ t ∈ c.blocked, c' = c.markNotified t := by
  have hw : ¬ c.waiters.isEmpty := by simp [List.isEmpty_iff]; exact hne
  simp only [CondVarState.notifyOneOutcomes, hw] at h
  simpa [eq_comm] using h

/-! ## [thread.condition.general]/3: the three atomic parts of a wait -/

/-- The three atomic parts into which every execution of `wait`, `wait_for`
and `wait_until` is performed ([thread.condition.general]/3). -/
inductive WaitPart where
  /-- 1. the release of the mutex and entry into the waiting state. -/
  | release
  /-- 2. the unblocking of the wait. -/
  | unblock
  /-- 3. the reacquisition of the lock. -/
  | reacquire
  deriving Repr, DecidableEq, Inhabited

/-- System state: the state `L` of the lock used by the waiters (any
`BasicLockable` state, see [thread.condition.condvarany.general]/1) and the
condition variable. -/
structure CondSys (L : Type) where
  lock : L
  cv : CondVarState
  deriving Repr

/-- One atomic step of the transition system: a part of a wait by thread `t`,
or a notification by thread `t`. Each constructor is one of the executions
that [thread.condition.general]/3–4 require to be atomic and totally ordered.
Constructor and destructor executions are deliberately not steps: their
execution need not be synchronized ([thread.condition.general]/5). -/
inductive Step : CondSys L → CondSys L → Type where
  /-- Part 1: atomically calls `lock.unlock()` and blocks on the condition
  variable. Precondition: `t` owns the lock ([thread.condition.condvar]/9). -/
  | release (t : ThreadId) (s : CondSys L) : BL.owns s.lock t = true →
      Step s ⟨BL.unlock t s.lock, s.cv.enter t⟩
  /-- Part 2: the unblocking of the wait of `t`. Precondition: `t` is blocked. -/
  | unblock (t : ThreadId) (s : CondSys L) : t ∈ s.cv.blocked →
      Step s ⟨s.lock, s.cv.unblock t⟩
  /-- Part 3: the reacquisition of the lock by `t`. Precondition: `t` has been
  unblocked (is no longer waiting). -/
  | reacquire (t : ThreadId) (s : CondSys L) : t ∉ s.cv.blocked →
      Step s ⟨BL.lock t s.lock, s.cv⟩
  /-- `notify_one()` by thread `t`. -/
  | notifyOne (t : ThreadId) (s : CondSys L) (c' : CondVarState) :
      c' ∈ s.cv.notifyOneOutcomes → Step s ⟨s.lock, c'⟩
  /-- `notify_all()` by thread `t`. -/
  | notifyAll (t : ThreadId) (s : CondSys L) :
      Step s ⟨s.lock, s.cv.notifyAll⟩

/-- A finite execution from state `s` through the list `path` of successive
states: each is reached from the previous one by one atomic step. -/
inductive Run : CondSys L → List (CondSys L) → Prop where
  /-- The empty execution. -/
  | nil (s : CondSys L) : Run s []
  /-- One step followed by a further execution. -/
  | cons (s s' : CondSys L) (st : Step s s') (path : List (CondSys L)) :
      Run s' path → Run s (s' :: path)

/-- The steps of a `wait` by thread `t` in order: release, unblock, reacquire
([thread.condition.general]/3). -/
def waitSteps (t : ThreadId) (s : CondSys L) : List (CondSys L) :=
  [⟨BL.unlock t s.lock, s.cv.enter t⟩,
    ⟨BL.unlock t s.lock, (s.cv.enter t).unblock t⟩,
    ⟨BL.lock t (BL.unlock t s.lock), (s.cv.enter t).unblock t⟩]

theorem run_waitSteps (t : ThreadId) (s : CondSys L) (h : BL.owns s.lock t = true) :
    Run s (waitSteps t s) := by
  refine Run.cons _ _ (Step.release t s h) _ ?_
  refine Run.cons _ _ (Step.unblock t _ (by simp [CondVarState.blocked_enter])) _ ?_
  exact Run.cons _ _ (Step.reacquire t _ (CondVarState.blocked_unblock _ t)) _ (Run.nil _)

/-- [thread.condition.condvar]/9 (postcondition of `wait`): after the three
parts of its wait, the thread owns the lock again and is no longer blocked,
and the postcondition holds regardless of what the notifications did in
between (the unblocking may even be spurious). -/
theorem waitSteps_postcondition (t : ThreadId) (s : CondSys L) :
    let path := waitSteps t s
    ∃ final, path.getLast? = some final ∧ BL.owns final.lock t = true ∧
      final.cv.blocked = ((s.cv.enter t).unblock t).blocked := by
  simp [waitSteps]

/-! ## Invariants -/

/-- Invariant: no thread blocked on the condition variable owns the lock
([thread.condition.general]/3: the release of the mutex and entry into the
waiting state are one atomic step, so a waiter has released the lock). -/
def CondSys.waitersDoNotOwnLock (s : CondSys L) : Prop :=
  ∀ w ∈ s.cv.waiters, BL.owns s.lock w.thread = false

/-- Invariant: each thread is blocked at most once. -/
def CondSys.noDuplicateWaiters (s : CondSys L) : Prop :=
  (s.cv.waiters.map Waiter.thread).eraseDups = s.cv.waiters.map Waiter.thread

theorem Step.preserves_waitersDoNotOwnLock {s s' : CondSys L} (st : Step s s')
    (h : s.waitersDoNotOwnLock) : s'.waitersDoNotOwnLock := by
  cases st with
  | release t _ hown =>
      intro w hw
      rw [CondVarState.enter] at hw
      rw [List.mem_append] at hw
      rcases hw with hw | hw
      · -- an old waiter `w` is not `t` (who owns the lock), so its ownership is unchanged
        have hwt : w.thread ≠ t := by
          intro heq; subst heq; have := h w hw; simp [hown] at this
        simpa [BL.unlock_other t w.thread _ hown (Ne.symm hwt)] using h w hw
      · simp only [List.mem_singleton] at hw; subst hw
        simp [BL.unlock_not_owns]
  | unblock t _ _ =>
      intro w hw
      simp only [CondVarState.unblock, List.mem_filter] at hw
      exact h w hw.1
  | reacquire t _ hnt =>
      intro w hw
      have hwt : t ≠ w.thread := by
        intro heq; subst heq; exact hnt (List.mem_map.mpr ⟨w, hw, rfl⟩)
      simp only [BL.lock_not_other t w.thread _ hwt]
  | notifyOne _ _ c' hc =>
      intro w hw
      simp only at hw
      by_cases hne : s.cv.waiters = []
      · rw [CondVarState.notifyOneOutcomes_of_isEmpty s.cv (by simp [hne])] at hc
        simp only [List.mem_singleton] at hc; subst hc; exact h w hw
      · obtain ⟨t, _, rfl⟩ := CondVarState.notifyOneOutcomes_mem s.cv hc hne
        obtain ⟨v, hv, hown⟩ := CondVarState.markNotified_thread s.cv t w hw
        rw [← hown]; exact h v hv
  | notifyAll _ _ =>
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      simpa using h v hv

/-- Invariants are preserved along every execution. -/
theorem Run.invariant {P : CondSys L → Prop} (hstep : ∀ s s', Step s s' → P s → P s')
    (s : CondSys L) (path : List (CondSys L)) (hrun : Run s path) (h0 : P s) :
    ∀ s' ∈ path, P s' := by
  refine Run.rec (motive := fun s path _ => P s → ∀ s' ∈ path, P s') ?_ ?_ hrun h0
  · intro _ _ u h; simp at h
  · intro a b st rest _hrun ih h0 u hu
    cases List.mem_cons.mp hu with
    | inl h => subst h; exact hstep a u st h0
    | inr hu => exact ih (hstep a b st h0) u hu

/-- [thread.condition.general]/3: along any execution that starts with no
waiter owning the lock, no thread blocked on the condition variable owns the
lock: the release of the mutex and the entry into the waiting state are one
atomic step. -/
theorem Run.waitersDoNotOwnLock {s : CondSys L} {path : List (CondSys L)}
    (hrun : Run s path) (h0 : s.waitersDoNotOwnLock) :
    ∀ s' ∈ path, s'.waitersDoNotOwnLock :=
  hrun.invariant (fun _ _ st h => st.preserves_waitersDoNotOwnLock h) s path h0

theorem Step.release_not_blocked (t : ThreadId) (s : CondSys L) (hinv : s.waitersDoNotOwnLock)
    (s' : CondSys L) (st : Step s s') (heq : s' = ⟨BL.unlock t s.lock, s.cv.enter t⟩) :
    t ∉ s.cv.blocked := by
  cases st with
  | release t' _ hown =>
      injection heq with _ h2
      -- the entering thread `t'` is in the set entered by `t`, so it was blocked or is `t`
      have h1 : t' ∈ s.cv.blocked ∨ t' = t := by
        have hmem : t' ∈ (s.cv.enter t').blocked := by rw [CondVarState.blocked_enter]; simp
        rw [h2, CondVarState.blocked_enter] at hmem
        rcases List.mem_append.mp hmem with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_singleton.mp h)
      rcases h1 with h | h
      · obtain ⟨w, hw, hwt⟩ := List.mem_map.mp h
        have := hinv w hw
        rw [hwt, hown] at this
        exact absurd this (by simp)
      · subst h
        intro hm
        obtain ⟨w, hw, hwt⟩ := List.mem_map.mp hm
        have := hinv w hw
        rw [hwt, hown] at this
        exact absurd this (by simp)
  | unblock t' _ _ =>
      injection heq with _ h2
      have := CondVarState.unblock_length_le s.cv t'
      rw [h2] at this
      have := CondVarState.enter_length s.cv t
      omega
  | reacquire _ _ _ =>
      injection heq with _ h2
      have := CondVarState.enter_length s.cv t
      rw [← h2] at this
      omega
  | notifyOne _ _ c' hc =>
      injection heq with _ h2
      have := CondVarState.notifyOneOutcomes_length s.cv hc
      rw [h2, CondVarState.enter_length] at this
      omega
  | notifyAll _ _ =>
      injection heq with _ h2
      have := CondVarState.notifyAll_length s.cv
      rw [h2, CondVarState.enter_length] at this
      omega

/-! ## [thread.condition.general]/2, /4: the "as if" total order -/

/-- The executions that the implementation behaves as if totally ordered
([thread.condition.general]/4): every `notify_one`, every `notify_all`, and
each of the three parts of every `wait`, `wait_for` and `wait_until`
execution. -/
inductive SyncEvent where
  /-- An execution of `notify_one()`. -/
  | notifyOne (thread : ThreadId)
  /-- An execution of `notify_all()`. -/
  | notifyAll (thread : ThreadId)
  /-- One atomic part of a wait execution. -/
  | waitPart (thread : ThreadId) (part : WaitPart)
  deriving Repr, DecidableEq, Inhabited

/-- The thread that performs an event. -/
def SyncEvent.thread : SyncEvent → ThreadId
  | notifyOne t | notifyAll t | waitPart t _ => t

/-- [thread.condition.general]/2: the member functions `wait`, `wait_for`,
`wait_until`, `notify_one` and `notify_all` may be invoked concurrently: a
set of executions by distinct threads with no happens-before relation among
them. -/
def Concurrent (hb : SyncEvent → SyncEvent → Prop) (events : List SyncEvent) : Prop :=
  List.Nodup events ∧ (∀ e ∈ events, ∀ f ∈ events, e ≠ f → e.thread ≠ f.thread) ∧
    ∀ e ∈ events, ∀ f ∈ events, e ≠ f → ¬ hb e f ∧ ¬ hb f e

/-- [thread.condition.general]/4: the implementation behaves as if all the
synchronized executions are executed in a single unspecified total order
consistent with the "happens before" order ([intro.races]). -/
structure AsIfOrder (hb : SyncEvent → SyncEvent → Prop) where
  /-- The unspecified total order: `lt a b` when `a` is executed before `b`. -/
  lt : SyncEvent → SyncEvent → Prop
  /-- Irreflexive. -/
  irrefl (a : SyncEvent) : ¬ lt a a
  /-- Transitive. -/
  trans {a b c : SyncEvent} : lt a b → lt b c → lt a c
  /-- Total on distinct events. -/
  total (a b : SyncEvent) (h : a ≠ b) : lt a b ∨ lt b a
  /-- Consistent with happens-before. -/
  consistent {a b : SyncEvent} : hb a b → lt a b

variable {hb : SyncEvent → SyncEvent → Prop} (o : AsIfOrder hb)

/-- The non-strict version of the as-if order. -/
def AsIfOrder.le (a b : SyncEvent) : Prop := ¬ o.lt b a

theorem AsIfOrder.le_refl (a : SyncEvent) : o.le a a := fun h => o.irrefl a h

theorem AsIfOrder.le_trans {a b c : SyncEvent} (h₁ : o.le a b) (h₂ : o.le b c) : o.le a c := by
  intro hca
  have hab : a ≠ b := by intro heq; subst heq; exact h₂ hca
  rcases o.total a b hab with hab' | hba
  · exact h₂ (o.trans hca hab')
  · exact h₁ hba

theorem AsIfOrder.le_antisymm {a b : SyncEvent} (h₁ : o.le a b) (h₂ : o.le b a) : a = b := by
  refine Classical.byContradiction fun hne => ?_
  rcases o.total a b hne with h | h
  · exact h₂ h
  · exact h₁ h

theorem AsIfOrder.le_total (a b : SyncEvent) : o.le a b ∨ o.le b a := by
  refine Classical.byContradiction fun h => ?_
  have hba : o.lt b a := Classical.byContradiction fun hn => h (Or.inl hn)
  have hab : o.lt a b := Classical.byContradiction fun hn => h (Or.inr hn)
  exact o.irrefl a (o.trans hab hba)

/-- `le` is a linear (total) order: reflexive, transitive, antisymmetric and
total. -/
theorem AsIfOrder.linearOrder (a b c : SyncEvent) :
    o.le a a ∧ (o.le a b → o.le b c → o.le a c) ∧ (o.le a b → o.le b a → a = b) ∧
    (o.le a b ∨ o.le b a) :=
  ⟨o.le_refl a, fun h₁ h₂ => o.le_trans h₁ h₂, fun h₁ h₂ => o.le_antisymm h₁ h₂,
    o.le_total a b⟩

/-- Incomparability under the as-if order is the equality relation, so it is
an equivalence relation (the as-if order is a strict weak order). -/
theorem AsIfOrder.incomparable_iff_eq (a b : SyncEvent) :
    (¬ o.lt a b ∧ ¬ o.lt b a) ↔ a = b := by
  constructor
  · intro h; exact o.le_antisymm (fun hlt => h.2 hlt) (fun hlt => h.1 hlt)
  · intro h; subst h; exact ⟨o.irrefl a, o.irrefl a⟩

/-- [thread.condition.general]/2: concurrent invocations are totally ordered
by the as-if order, which is what "permit concurrent invocation" guarantees. -/
theorem AsIfOrder.concurrent_is_totally_ordered (events : List SyncEvent)
    (hc : Concurrent hb events) : List.Pairwise (fun a b => o.lt a b ∨ o.lt b a) events := by
  induction events with
  | nil => exact List.Pairwise.nil
  | cons e es ih =>
      refine List.Pairwise.cons ?_ ?_
      · intro f hf
        have hne : e ≠ f := fun heq => (List.nodup_cons.mp hc.1).1 (heq ▸ hf)
        exact o.total e f hne
      · apply ih
        refine ⟨(List.nodup_cons.mp hc.1).2,
          fun g hg f hf hgf => hc.2.1 g (List.mem_cons_of_mem _ hg) f (List.mem_cons_of_mem _ hf) hgf,
          fun g hg f hf hgf => hc.2.2 g (List.mem_cons_of_mem _ hg) f (List.mem_cons_of_mem _ hf) hgf⟩

/-- The three parts of a single wait are distinct events ([thread.condition.general]/3),
so the as-if order is total on them. -/
theorem waitParts_distinct (t : ThreadId) :
    SyncEvent.waitPart t WaitPart.release ≠ SyncEvent.waitPart t WaitPart.unblock ∧
      SyncEvent.waitPart t WaitPart.unblock ≠ SyncEvent.waitPart t WaitPart.reacquire ∧
      SyncEvent.waitPart t WaitPart.release ≠ SyncEvent.waitPart t WaitPart.reacquire := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> injection h with _ h' <;> simp at h'

/-- The as-if order is total on the three parts of a wait of one thread. -/
theorem AsIfOrder.wait_parts_total (t : ThreadId) (p q : WaitPart) (h : p ≠ q) :
    o.lt (SyncEvent.waitPart t p) (SyncEvent.waitPart t q) ∨
      o.lt (SyncEvent.waitPart t q) (SyncEvent.waitPart t p) :=
  o.total _ _ (by intro heq; injection heq with _ h'; exact h h')

end CppStd.Threads.Part06
