import CppStd.Core
/-!
# Shared model for [thread.mutex]: execution agents, mutex state, outcomes

Everything in this file is in namespace `CppStd.Threads.Part05`.
-/

namespace CppStd.Threads.Part05

/-! ## Execution agents and error reporting -/

/-- An *execution agent* ([defns.execution.agent], used by
[thread.req.lockable]): the entity that calls `lock`, `try_lock` and
`unlock`. Threads are identified by a natural number. -/
abbrev Thread := Nat

/-- Error conditions of `<system_error>` that the mutex types report
([thread.mutex.requirements.mutex]/3, owned by [system_error.syn]). -/
inductive ErrCond where
  /-- `resource_unavailable_try_again`: a native handle type is not
  available. -/
  | resourceUnavailableTryAgain
  /-- `operation_not_permitted`: the thread does not have the privilege. -/
  | operationNotPermitted
  /-- `invalid_argument`: a native handle type is incorrect. -/
  | invalidArgument
  /-- `resource_deadlock_would_occur`: the implementation detects that a
  deadlock would occur. -/
  | resourceDeadlockWouldOccur
  deriving DecidableEq, Repr, Inhabited

/-- The spelling of an error condition in the draft. -/
def ErrCond.spelling : ErrCond → String
  | resourceUnavailableTryAgain => "resource_unavailable_try_again"
  | operationNotPermitted => "operation_not_permitted"
  | invalidArgument => "invalid_argument"
  | resourceDeadlockWouldOccur => "resource_deadlock_would_occur"

/-- Exceptions thrown by the members of this subclause. -/
inductive Exception where
  /-- `system_error`; the error condition, if the draft names one. -/
  | systemError (cond : Option ErrCond)
  /-- "Timeout-related exceptions" ([thread.req.timing]). -/
  | timeoutRelated
  /-- Any other exception (e.g. thrown by a user-supplied callable). -/
  | other (what : String)
  deriving DecidableEq, Repr, Inhabited

/-- Outcome of a mutex operation that starts in state `σ`: it returns a
value with the object in a new state, throws with the object in some
state, or blocks (does not return while the state is as it is). -/
inductive Outcome (α σ : Type) where
  | returns (value : α) (state' : σ)
  | throws (ex : Exception) (state' : σ)
  /-- The call blocks until the state changes; it has no result in this
  state. -/
  | blocks
  deriving Repr

/-- The result of a `void` operation. -/
abbrev Unit := PUnit

/-! ## Time ([time.duration], [time.point], [thread.req.timing]) -/

/-- Minimal model of a `chrono::duration` specialization (owned by
[thread.req.timing], [time.duration]): a signed tick count. -/
structure Duration where
  /-- Tick count; `rep` is an integral or floating-point representation in
  the draft. -/
  rep : Int
  deriving DecidableEq, Repr, Inhabited

namespace Duration
/-- `rel_time.zero()`. -/
def zero : Duration := ⟨0⟩
/-- `rel_time <= rel_time.zero()`. -/
def nonpos (d : Duration) : Bool := d.rep ≤ 0
/-- Order of durations. -/
def le (a b : Duration) : Bool := a.rep ≤ b.rep

@[simp] theorem zero_nonpos : Duration.zero.nonpos = true := by decide
@[simp] theorem nonpos_zero (d : Duration) (h : d.nonpos = true) : d.le Duration.zero = true := by
  have hz : Duration.zero.rep = 0 := rfl
  simp only [nonpos, le, hz] at h ⊢
  omega
end Duration

/-- A reading of a clock ([time.clock]); `Time` is an instant. -/
abbrev Time := Int

/-- Minimal model of a `chrono::time_point` specialization (owned by
[thread.req.timing], [time.point]): an instant on some clock. -/
structure TimePoint where
  ticks : Time
  deriving DecidableEq, Repr, Inhabited

/-- "abs_time has already passed" at time `now`. -/
def TimePoint.passed (now : Time) (p : TimePoint) : Bool := p.ticks < now

/-- A timed call: the outcome together with the time at which it returned.
Calls that block or throw also end at some time. -/
structure TimedOutcome (α σ : Type) where
  outcome : Outcome α σ
  /-- Time at which the call returned or threw. -/
  endTime : Time
  deriving Repr

/-! ## Abstract state of a mutex object -/

/-- The abstract state of a mutex object, for every mutex kind. -/
structure MutexState where
  /-- The thread holding the exclusive (non-shared) lock together with the
  number of levels of ownership it holds; `none` if there is no exclusive
  owner. -/
  excl : Option (Thread × Nat)
  /-- The threads holding a shared lock ([thread.sharedmutex.requirements.general]/2). -/
  shared : List Thread
  deriving DecidableEq, Repr, Inhabited

namespace MutexState

/-- The initial state: no thread has any ownership. -/
def init : MutexState := ⟨none, []⟩

/-- Number of levels of exclusive ownership held by `t`. -/
def levels (s : MutexState) (t : Thread) : Nat :=
  match s.excl with
  | some (u, n) => if u = t then n else 0
  | none => 0

/-- The exclusive owner, if any. -/
def exclusiveOwner (s : MutexState) : Option Thread := s.excl.map Prod.fst

/-- `t` owns the mutex exclusively (holds a non-shared lock): it is the
exclusive owner. -/
def ownsExclusive (s : MutexState) (t : Thread) : Bool := s.exclusiveOwner == some t

/-- `t` holds a shared lock. -/
def ownsShared (s : MutexState) (t : Thread) : Bool := s.shared.elem t

/-- `t` has no ownership at all. -/
def hasNoOwnership (s : MutexState) (t : Thread) : Bool :=
  !s.ownsExclusive t && !s.ownsShared t

/-- Well-formedness of a state: every exclusive owner holds at least one
level, no thread holds two shared locks (a shared mutex is non-recursive),
and no agent holds a shared lock while another holds an exclusive lock
([thread.sharedmutex.requirements.general]/2). -/
def WF (s : MutexState) : Prop :=
  (∀ t n, s.excl = some (t, n) → 1 ≤ n) ∧ s.shared.Nodup ∧ (s.exclusiveOwner = none ∨ s.shared = [])

/-- Acquire one more level of exclusive ownership for `t`. -/
def acquireExclusive (s : MutexState) (t : Thread) : MutexState :=
  ⟨some (t, s.levels t + 1), []⟩

/-- Release one level of exclusive ownership. -/
def releaseExclusive (s : MutexState) : MutexState :=
  match s.excl with
  | some (t, n + 1) => if n = 0 then ⟨none, s.shared⟩ else ⟨some (t, n), s.shared⟩
  | _ => s

/-- Acquire a shared lock for `t`. -/
def acquireShared (s : MutexState) (t : Thread) : MutexState :=
  ⟨s.excl, t :: s.shared⟩

/-- Release the shared lock of `t`. -/
def releaseShared (s : MutexState) (t : Thread) : MutexState :=
  ⟨s.excl, s.shared.erase t⟩

/-- Release every level of exclusive ownership. -/
def releaseAll (s : MutexState) : MutexState :=
  match s.excl with
  | some _ => ⟨none, s.shared⟩
  | none => s

/-- In a well-formed state, `t` owns exclusively iff it holds a positive
number of levels. -/
theorem ownsExclusive_levels (s : MutexState) (h : s.WF) (t : Thread) :
    s.ownsExclusive t = true ↔ 0 < s.levels t := by
  simp only [ownsExclusive, exclusiveOwner, beq_iff_eq, Option.map_eq_some_iff]
  constructor
  · intro ho; obtain ⟨⟨u, n⟩, h1, h2⟩ := ho
    have : u = t := by simpa using h2
    subst this
    have hn : 1 ≤ n := h.1 u n h1
    simp [levels, h1]; omega
  · intro hl
    obtain ⟨n, h1, h2⟩ : ∃ n, s.excl = some (t, n) ∧ s.levels t = n := by
      cases h' : s.excl with
      | none => simp only [levels, h'] at hl; simp at hl
      | some p =>
        obtain ⟨u, n⟩ := p
        simp only [levels, h'] at hl
        split at hl
        · next hut => rw [hut] at h'; exact ⟨n, by rw [hut], by simp [levels, h']⟩
        · simp at hl
    exact ⟨⟨t, n⟩, h1, rfl⟩

@[simp] theorem levels_init (t : Thread) : MutexState.init.levels t = 0 := by
  simp [init, levels]

theorem levels_of_excl (s : MutexState) (t : Thread) (n : Nat) (h : s.excl = some (t, n)) :
    s.levels t = n := by simp [levels, h]

/-- A positive level count means `t` is the exclusive owner, and the level
count is the stored number. -/
theorem excl_of_levels (s : MutexState) (t : Thread) (h : 0 < s.levels t) :
    ∃ n, s.excl = some (t, n) ∧ s.levels t = n := by
  cases h' : s.excl with
  | none => simp only [levels, h'] at h; simp at h
  | some p =>
    obtain ⟨u, n⟩ := p
    simp only [levels, h'] at h
    split at h
    · next hut => rw [hut] at h'; exact ⟨n, by rw [hut], by simp [levels, h']⟩
    · simp at h

@[simp] theorem acquireExclusive_owns (s : MutexState) (t : Thread) :
    (s.acquireExclusive t).levels t = s.levels t + 1 := by simp [acquireExclusive, levels]

@[simp] theorem acquireExclusive_owner (s : MutexState) (t : Thread) :
    (s.acquireExclusive t).ownsExclusive t = true := by
  simp [ownsExclusive, exclusiveOwner, acquireExclusive]

@[simp] theorem acquireExclusive_shared (s : MutexState) (t : Thread) :
    (s.acquireExclusive t).shared = [] := rfl

@[simp] theorem acquireShared_owner (s : MutexState) (t : Thread) :
    (s.acquireShared t).exclusiveOwner = s.exclusiveOwner := rfl

@[simp] theorem acquireShared_owns (s : MutexState) (t : Thread) :
    (s.acquireShared t).ownsShared t = true := by simp [acquireShared, ownsShared]

theorem acquireShared_other (s : MutexState) (t u : Thread) (htu : t ≠ u) (h : ¬ s.ownsShared u) :
    ¬ (s.acquireShared t).ownsShared u := by
  simp only [acquireShared, ownsShared, List.elem_cons]
  split
  · next hut =>
    have h' : u = t := by simpa using hut
    exact absurd h'.symm htu
  · simp only [ownsShared, List.elem_iff] at h
    simpa using h

/-- Releasing the last level leaves no exclusive owner. -/
@[simp] theorem releaseExclusive_last (s : MutexState) (t : Thread) (h : s.levels t = 1) :
    (s.releaseExclusive).exclusiveOwner = none := by
  obtain ⟨n, h1, h2⟩ := excl_of_levels s t (by omega)
  have hn : n = 1 := by rw [← h2]; exact h
  simp only [releaseExclusive]
  rw [h1, hn]
  simp [exclusiveOwner]

/-- Releasing one level of several keeps the owner with one level less. -/
theorem releaseExclusive_levels (s : MutexState) (t : Thread) (h : 2 ≤ s.levels t) :
    (s.releaseExclusive).levels t = s.levels t - 1 := by
  obtain ⟨n, h1, h2⟩ := excl_of_levels s t (by omega)
  have hn : 2 ≤ n := by rw [← h2]; exact h
  have hm : n = n - 1 + 1 := by omega
  simp only [releaseExclusive]
  rw [h1, hm]
  simp only [levels, h1]
  have hz : ¬ (n - 1 = 0) := by omega
  simp only [hz, ite_false]
  simp

/-- `releaseExclusive` leaves the set of shared owners unchanged. -/
@[simp] theorem releaseExclusive_shared (s : MutexState) : s.releaseExclusive.shared = s.shared := by
  cases h : s.excl with
  | none => simp only [releaseExclusive, h]
  | some p =>
    obtain ⟨u, n⟩ := p
    cases n with
    | zero => simp only [releaseExclusive, h]
    | succ n => simp only [releaseExclusive, h]; split <;> rfl

/-- `releaseExclusive` leaves a state without owner unchanged. -/
@[simp] theorem releaseExclusive_none (s : MutexState) (h : s.exclusiveOwner = none) :
    s.releaseExclusive = s := by
  simp only [exclusiveOwner, Option.map_eq_none_iff] at h
  simp [releaseExclusive, h]

/-- Releasing the shared lock of another thread leaves `u`'s lock. -/
theorem mem_erase_of_ne (t u : Thread) (h : t ≠ u) : ∀ {l : List Thread}, u ∈ l → u ∈ l.erase t := by
  intro l ho
  exact (List.mem_erase_of_ne (fun e => h e.symm)).mpr ho

/-- Releasing a shared lock of a thread that holds it removes it. -/
theorem releaseShared_notOwns (s : MutexState) (h : s.WF) (t : Thread) :
    ¬ (s.releaseShared t).ownsShared t := by
  simp only [releaseShared, ownsShared, List.elem_iff]
  exact List.Nodup.not_mem_erase h.2.1

/-- Releasing the shared lock of another thread leaves `u`'s lock. -/
theorem releaseShared_keeps (s : MutexState) (t u : Thread) (h : t ≠ u)
    (ho : s.ownsShared u = true) : (s.releaseShared t).ownsShared u = true := by
  simp only [releaseShared, ownsShared, List.elem_iff]
  exact mem_erase_of_ne t u h (List.mem_of_elem_eq_true ho)

@[simp] theorem releaseAll_owner (s : MutexState) : s.releaseAll.exclusiveOwner = none := by
  cases h : s.excl <;> simp [releaseAll, exclusiveOwner, h]

@[simp] theorem releaseAll_levels (s : MutexState) (t : Thread) : s.releaseAll.levels t = 0 := by
  cases h : s.excl <;> simp [releaseAll, levels, h]

/-- In a well-formed state, a thread holding a shared lock implies there
is no exclusive owner. -/
theorem exclusiveOwner_of_ownsShared (s : MutexState) (h : s.WF) (t : Thread)
    (ho : s.ownsShared t) : s.exclusiveOwner = none := by
  rcases h.2.2 with hx | hx
  · exact hx
  · exfalso
    have hm : t ∈ s.shared := List.mem_of_elem_eq_true ho
    rw [hx] at hm; simp at hm

/-- After the owner has released every level, any other thread can be the
next exclusive owner ([thread.mutex.recursive]/3: only when all levels of
ownership have been released may ownership be acquired by another thread). -/
theorem acquireExclusive_after_releaseAll (s : MutexState) (t : Thread) :
    (s.releaseAll.acquireExclusive t).exclusiveOwner = some t := by
  simp [acquireExclusive, exclusiveOwner]

/-- Exclusive and shared ownership never coexist in the reachable states:
  acquiring exclusive clears the shared set; acquiring shared keeps the
  (absent) exclusive owner. -/
theorem exclusive_clears_shared (s : MutexState) (t : Thread) :
    (s.acquireExclusive t).ownsExclusive t = true ∧ (s.acquireExclusive t).shared = [] := by
  simp

theorem wf_init : MutexState.init.WF := by
  refine ⟨fun t n h => ?_, by simp [init], Or.inl rfl⟩
  simp [init] at h

@[simp] theorem wf_acquireExclusive (s : MutexState) (t : Thread) : (s.acquireExclusive t).WF := by
  refine ⟨?_, by simp [acquireExclusive], Or.inr rfl⟩
  intro u n h; simp [acquireExclusive] at h; obtain ⟨rfl, hn⟩ := h; omega

@[simp] theorem wf_acquireShared (s : MutexState) (h : s.WF) (t : Thread)
    (ht : ¬ s.ownsShared t) (he : s.exclusiveOwner = none) : (s.acquireShared t).WF := by
  refine ⟨?_, ?_, ?_⟩
  · intro u n h'; simp [acquireShared] at h'; exact h.1 u n h'
  · simp only [acquireShared, List.nodup_cons]
    exact ⟨fun hm => ht (List.elem_eq_true_of_mem hm), h.2.1⟩
  · exact Or.inl he

@[simp] theorem wf_releaseExclusive (s : MutexState) (h : s.WF) : (s.releaseExclusive).WF := by
  obtain ⟨hw, hn, hx⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro u n hk
    cases h' : s.excl with
    | none => simp [releaseExclusive, h'] at hk
    | some p =>
      obtain ⟨a, m⟩ := p
      cases m with
      | zero => exact absurd (hw a 0 h') (by simp [releaseExclusive, h'] at hk; simp)
      | succ m =>
        simp only [releaseExclusive, h'] at hk
        split at hk
        · simp at hk
        · obtain ⟨rfl, hm⟩ := hk; omega
  · show (match s.excl with
      | some (t, n + 1) => if n = 0 then (⟨none, s.shared⟩ : MutexState) else ⟨some (t, n), s.shared⟩
      | _ => s).shared.Nodup
    split
    · split <;> exact hn
    · exact hn
  · rcases hx with hx | hx
    · rw [releaseExclusive_none s hx]; exact Or.inl hx
    · simp only [releaseExclusive]; split
      · split <;> simp [exclusiveOwner] <;> first | exact Or.inr hx | exact hx
      · exact Or.inr hx

theorem wf_releaseShared (s : MutexState) (h : s.WF) (t : Thread) :
    (s.releaseShared t).WF := by
  refine ⟨h.1, ?_, ?_⟩
  · simp only [releaseShared]
    exact List.Nodup.erase t h.2.1
  · rcases h.2.2 with hx | hx
    · simp only [releaseShared]; exact Or.inl hx
    · simp only [releaseShared]; rw [hx]; simp

theorem wf_releaseAll (s : MutexState) (h : s.WF) : s.releaseAll.WF := by
  refine ⟨fun u n hk => ?_, ?_, ?_⟩
  · simp only [releaseAll] at hk; split at hk <;> simp_all
  · simp only [releaseAll]; split <;> exact h.2.1
  · simp only [releaseAll, exclusiveOwner]; split <;> simp_all


end MutexState

end CppStd.Threads.Part05
