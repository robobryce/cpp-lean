import CppStd.Core
import CppStd.Basic.Part05.Execution
import CppStd.Basic.Part05.Multithread
import CppStd.Basic.Part05.Races

/-! # [intro.progress]: Forward progress -/

namespace CppStd.Basic.Part05

/-! ## [intro.progress]/1: what the implementation may assume -/

/-- The things the implementation may assume any thread will eventually do
([intro.progress]/1). -/
inductive ThreadEvent where
  /-- Terminate. -/
  | terminate
  /-- Invoke the function `std::this_thread::yield`. -/
  | yield
  /-- Make a call to a library I/O function. -/
  | libraryIO
  /-- Perform an access through a volatile glvalue. -/
  | volatileAccess
  /-- Perform an atomic or synchronization operation other than an atomic
  modify-write operation. -/
  | atomicOrSync
  /-- Continue execution of a trivial infinite loop ([stmt.iter.general]). -/
  | trivialInfiniteLoop
  deriving Repr, DecidableEq, Inhabited

/-- The implementation may assume ([intro.progress]/1) that any thread will
eventually do one of the listed things: a thread that does none of them may
be assumed not to make progress that could be observed. -/
def mayAssume (eventsOf : Thread E → List ThreadEvent) (t : Thread E) : Prop :=
  ∃ e, e ∈ eventsOf t

/-- An infinite loop of the thread. -/
inductive Loop where
  /-- A loop whose body has no observable behaviour: it may be removed,
  merged or reordered. -/
  | empty
  /-- A trivial infinite loop ([stmt.iter.general]): it cannot be removed nor
  reordered. -/
  | trivialInfinite
  deriving Repr, DecidableEq, Inhabited

/-- [intro.progress]/1 note: this is intended to allow compiler
transformations such as removal, merging, and reordering of empty loops, even
when termination cannot be proven. -/
def removable (l : Loop) : Bool :=
  match l with
  | .empty => true
  | .trivialInfinite => false

/-- An affordance is made for trivial infinite loops, which cannot be removed
nor reordered. -/
theorem trivialInfiniteLoop_not_removable : removable Loop.trivialInfinite = false := rfl

/-- The note: under the assumption, an empty loop whose body has no observable
behaviour can be removed, since the thread's observable events are the same. -/
def removeEmptyLoops (loops : List Loop) : List Loop := loops.filter (fun l => !removable l)

theorem removeEmptyLoops_keeps_trivialInfinite (n : Nat) :
    removeEmptyLoops (List.replicate n Loop.trivialInfinite) = List.replicate n Loop.trivialInfinite := by
  induction n with
  | zero => rfl
  | succ n ih => simp [removeEmptyLoops, List.replicate_succ, removable]

theorem removeEmptyLoops_removes_empty (n : Nat) : removeEmptyLoops (List.replicate n Loop.empty) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [removeEmptyLoops, List.replicate_succ, removable]

/-! ## [intro.progress]/2: lock-free executions -/

/-- Executions of atomic functions that are either defined to be lock-free or
indicated as lock-free are *lock-free executions*. -/
structure AtomicFunction where
  lockFree : Bool

/-- A lock-free execution of an atomic function. -/
structure LockFreeExecution (E : Type) where
  f : AtomicFunction
  thread : Nat
  lockFree : f.lockFree = true

/-- Threads blocked in a standard library function ([defns.block]). -/
def Blocked (E : Type) (blockedIn : Thread E → Bool) (t : Thread E) : Prop := blockedIn t = true

/-- [intro.progress]/2: if there is only one thread that is not blocked in a
standard library function, a lock-free execution in that thread shall
complete (obstruction-free). -/
def ObstructionFree (E : Type) (blockedIn : Thread E → Bool) (threads : List (Thread E))
    (completes : LockFreeExecution E → Prop) : Prop :=
  ∀ t ∈ threads, ¬ Blocked E blockedIn t →
    (∀ t' ∈ threads, t' ≠ t → Blocked E blockedIn t') →
    ∀ x : LockFreeExecution E, x.thread = t.id → completes x

/-- With a single unblocked thread `t`, every lock-free execution in `t`
completes. -/
theorem ObstructionFree.single {E : Type} {blockedIn : Thread E → Bool} {threads : List (Thread E)}
    {completes} (h : ObstructionFree E blockedIn threads completes) {t : Thread E}
    (ht : t ∈ threads) (hu : ¬ Blocked E blockedIn t)
    (ho : ∀ t' ∈ threads, t' ≠ t → Blocked E blockedIn t') (x : LockFreeExecution E)
    (hx : x.thread = t.id) : completes x := h t ht hu ho x hx

/-- [intro.progress]/2: when one or more lock-free executions run concurrently,
at least one should complete (recommended). -/
def ConcurrentCompletionRecommended (completes : LockFreeExecution E → Prop)
    (xs : List (LockFreeExecution E)) : Prop :=
  xs ≠ [] → ∃ x ∈ xs, completes x

/-! ## [intro.progress]/3: execution steps -/

/-- [intro.progress]/3: each of the following is an *execution step* of a
thread. -/
inductive ExecutionStep where
  /-- Termination of the thread of execution. -/
  | terminate
  /-- Performing an access through a volatile glvalue. -/
  | volatileAccess
  /-- Completion of a call to a library I/O function. -/
  | libraryIOCompletion
  /-- Completion of an atomic or synchronization operation other than an atomic
  modify-write operation. -/
  | atomicOrSyncCompletion
  deriving Repr, DecidableEq, Inhabited

/-- Every execution step is one of the things the implementation may assume
of a thread ([intro.progress]/1). -/
def ExecutionStep.toEvent : ExecutionStep → ThreadEvent
  | .terminate => .terminate
  | .volatileAccess => .volatileAccess
  | .libraryIOCompletion => .libraryIO
  | .atomicOrSyncCompletion => .atomicOrSync

/-! ## [intro.progress]/4: blocking calls -/

/-- A step of a blocking library function: a check whether the blocked-on
condition is satisfied consists of one or more execution steps. -/
structure BlockingCall (E : Type) where
  /-- The condition the call blocks on. -/
  satisfied : E → Prop
  /-- While waiting, the invocation is considered to continuously execute
  -- steps: each check consists of at least one execution step. -/
  checks : List (List ExecutionStep)
  nonempty_checks : ∀ c ∈ checks, c ≠ []

/-- [intro.progress]/4: an invocation of a standard library function that
blocks is considered to continuously execute execution steps while waiting
for the condition to be satisfied. -/
def continuouslySteps (b : BlockingCall E) (steps : List ExecutionStep) : Prop :=
  steps = b.checks.flatten

/-- [intro.progress]/4 example: a library I/O function that blocks until the
I/O operation is complete can be considered to continuously check whether the
operation is complete; each such check consists of one or more execution
steps. -/
def ioBlockingCall (E : Type) : BlockingCall E where
  satisfied := fun _ => True
  checks := [[.libraryIOCompletion], [.libraryIOCompletion]]
  nonempty_checks := by
    intro c hc
    simp at hc
    rcases hc with rfl | rfl <;> simp

theorem ioBlockingCall_steps (E : Type) : (ioBlockingCall E).checks.flatten.length = 2 := rfl

/-! ## [intro.progress]/5: making progress -/

/-- [intro.progress]/5: a thread of execution *makes progress* when an execution
step occurs or a lock-free execution does not complete because there are
other concurrent threads that are not blocked in a standard library function. -/
def MakesProgress (E : Type) (blockedIn : Thread E → Bool) (threads : List (Thread E))
    (stepsOf : Thread E → List ExecutionStep) (completes : LockFreeExecution E → Prop)
    (t : Thread E) : Prop :=
  (stepsOf t).length > 0 ∨
    ∃ x : LockFreeExecution E, x.thread = t.id ∧ ¬ completes x ∧
      ∃ t' ∈ threads, t' ≠ t ∧ ¬ Blocked E blockedIn t'

/-- An execution step makes progress. -/
theorem makesProgress_of_step {E : Type} {blockedIn : Thread E → Bool} {threads : List (Thread E)}
    {stepsOf : Thread E → List ExecutionStep} {completes} {t : Thread E} (s : ExecutionStep)
    (h : s ∈ stepsOf t) : MakesProgress E blockedIn threads stepsOf completes t := by
  exact Or.inl (List.length_pos_of_mem h)

/-- A thread with no steps whose lock-free execution completes makes no
progress under the first two clauses of the definition. -/
theorem not_makesProgress_no_steps {E : Type} {blockedIn : Thread E → Bool} {threads : List (Thread E)}
    {stepsOf : Thread E → List ExecutionStep} {completes} {t : Thread E}
    (h₀ : stepsOf t = []) (hc : ∀ x : LockFreeExecution E, x.thread = t.id → completes x) :
    ¬ MakesProgress E blockedIn threads stepsOf completes t := by
  intro h
  rcases h with h | ⟨x, ht, hnc, -⟩
  · rw [h₀] at h
    simp at h
  · exact hnc (hc x ht)

/-! ## [intro.progress]/6–12: forward progress guarantees -/

/-- The kind of forward progress guarantees provided to a thread. -/
inductive ProgressGuarantee where
  /-- [intro.progress]/6: the implementation ensures that the thread will
  eventually make progress for as long as it has not terminated. -/
  | concurrent
  /-- [intro.progress]/8: the implementation is not required to ensure that the
  thread will eventually make progress if it has not yet executed any execution
  step; once this thread has executed a step, it provides concurrent forward
  progress guarantees. -/
  | parallel
  /-- [intro.progress]/10: the implementation does not ensure that the thread
  will eventually make progress. -/
  | weaklyParallel
  deriving Repr, DecidableEq, Inhabited

/-- The step a thread of execution performs at each point in time (`none`
before it occurs). -/
abbrev Trajectory (E : Type) := Thread E → Nat → Option ExecutionStep

/-- [intro.progress]/6: for a thread providing *concurrent forward progress
guarantees*, the implementation ensures that the thread will eventually make
progress for as long as it has not terminated, regardless of whether other
threads of execution (if any) have been or are making progress; this happens
in an unspecified but finite amount of time. -/
def ConcurrentForwardProgress (stepsOf : Trajectory E) (terminated : Thread E → Bool)
    (t : Thread E) : Prop :=
  ¬ terminated t → ∀ n, ∃ m ≥ n, stepsOf t m ≠ none

/-- A thread that terminates eventually satisfies the guarantee. -/
theorem ConcurrentForwardProgress.of_terminates {stepsOf : Trajectory E}
    {terminated : Thread E → Bool} {t : Thread E} (h : ∀ n, ∃ m ≥ n, stepsOf t m = some .terminate) :
    ConcurrentForwardProgress stepsOf terminated t := by
  intro _ n
  obtain ⟨m, hm, hs⟩ := h n
  exact ⟨m, hm, by rw [hs]; simp⟩

/-- [intro.progress]/8: for a thread providing *parallel forward progress
guarantees*, the implementation is not required to ensure that the thread
will eventually make progress if it has not yet executed any execution step;
once this thread has executed a step, it provides concurrent forward progress
guarantees. -/
def ParallelForwardProgress (stepsOf : Trajectory E) (terminated : Thread E → Bool)
    (t : Thread E) : Prop :=
  (∀ n, stepsOf t n = none) ∨ ConcurrentForwardProgress stepsOf terminated t

/-- A thread that has executed no step satisfies the requirements (nothing is
required of it). -/
theorem parallel_no_steps_ok {stepsOf : Trajectory E} {terminated : Thread E → Bool} {t : Thread E}
    (h : ∀ n, stepsOf t n = none) : ParallelForwardProgress stepsOf terminated t := Or.inl h

/-- A thread providing concurrent guarantees satisfies the parallel
requirements. -/
theorem concurrent_implies_parallel {stepsOf : Trajectory E} {terminated : Thread E → Bool}
    {t : Thread E} (h : ConcurrentForwardProgress stepsOf terminated t) :
    ParallelForwardProgress stepsOf terminated t := Or.inr h

/-- The meaning of the guarantees in terms of the behaviors they allow. -/
structure GuaranteeSemantics (E : Type) (terminated : Thread E → Bool) where
  /-- The behaviors compatible with a guarantee. -/
  BehaviorsOf : ProgressGuarantee → Trajectory E → Prop
  /-- [intro.progress]/6. -/
  concurrent_spec : ∀ stepsOf, BehaviorsOf .concurrent stepsOf ↔
      ∀ t, ConcurrentForwardProgress stepsOf terminated t
  /-- [intro.progress]/8. -/
  parallel_spec : ∀ stepsOf, BehaviorsOf .parallel stepsOf ↔
      ∀ t, ParallelForwardProgress stepsOf terminated t
  /-- [intro.progress]/10: nothing is ensured, so every behavior is compatible. -/
  weaklyParallel_spec : ∀ stepsOf, BehaviorsOf .weaklyParallel stepsOf

/-- [intro.progress]/12: concurrent forward progress guarantees are stronger
than parallel forward progress guarantees, which in turn are stronger than
weakly parallel forward progress guarantees: every behavior allowed by the
stronger guarantee is allowed by the weaker one. -/
def StrongerThan (G : GuaranteeSemantics E terminated) : ProgressGuarantee → ProgressGuarantee → Prop
  | .concurrent, .parallel => ∀ stepsOf, G.BehaviorsOf .concurrent stepsOf → G.BehaviorsOf .parallel stepsOf
  | .concurrent, .weaklyParallel =>
      ∀ stepsOf, G.BehaviorsOf .concurrent stepsOf → G.BehaviorsOf .weaklyParallel stepsOf
  | .parallel, .weaklyParallel =>
      ∀ stepsOf, G.BehaviorsOf .parallel stepsOf → G.BehaviorsOf .weaklyParallel stepsOf
  | _, _ => False

theorem concurrent_stronger_parallel (G : GuaranteeSemantics E terminated) :
    StrongerThan G .concurrent .parallel := by
  intro stepsOf h
  rw [G.parallel_spec]
  intro t
  exact Or.inr ((G.concurrent_spec stepsOf).mp h t)

theorem concurrent_stronger_weakly (G : GuaranteeSemantics E terminated) :
    StrongerThan G .concurrent .weaklyParallel := by
  intro stepsOf _
  exact G.weaklyParallel_spec stepsOf

theorem parallel_stronger_weakly (G : GuaranteeSemantics E terminated) :
    StrongerThan G .parallel .weaklyParallel := by
  intro stepsOf _
  exact G.weaklyParallel_spec stepsOf

/-- A behavior in which no thread ever makes progress is compatible with the
weakly parallel guarantee: the implementation does not ensure progress. -/
def neverProgressing (E : Type) : Trajectory E := fun _ _ => none

theorem weaklyParallel_allows_no_progress (G : GuaranteeSemantics E terminated) :
    G.BehaviorsOf .weaklyParallel (neverProgressing E) := G.weaklyParallel_spec _

/-- Consequently, the weakly parallel guarantee does not ensure concurrent
forward progress. -/
theorem weaklyParallel_not_ensured (G : GuaranteeSemantics E terminated) (t : Thread E)
    (ht : ¬ terminated t) :
    ¬ ∀ stepsOf, G.BehaviorsOf .weaklyParallel stepsOf → ConcurrentForwardProgress stepsOf terminated t := by
  intro h
  have := h (neverProgressing E) (G.weaklyParallel_spec _)
  obtain ⟨m, _, hm⟩ := this ht 0
  exact hm rfl

/-- [intro.progress]/7: it is implementation-defined whether the
implementation-created thread of execution that executes `main` and the
threads of execution created by `std::thread` or `std::jthread` provide
concurrent forward progress guarantees. -/
inductive ThreadOrigin where
  /-- The implementation-created thread that executes `main`. -/
  | main
  /-- Created by `std::thread`. -/
  | stdThread
  /-- Created by `std::jthread`. -/
  | jthread
  deriving Repr, DecidableEq, Inhabited

/-- The implementation-defined forward progress choices of [intro.progress]/7:
which guarantee the thread that executes `main` and the threads created by
`std::thread` or `std::jthread` provide. -/
structure ProgressImplementation (E : Type) (terminated : Thread E → Bool) where
  semantics : GuaranteeSemantics E terminated
  /-- The guarantee provided to a thread of execution, depending on its origin. -/
  guaranteeOf : ThreadOrigin → ProgressGuarantee

/-- General-purpose implementations should provide concurrent forward progress
guarantees to these threads ([intro.progress]/7, recommended). -/
def generalPurposeProvidesConcurrent (I : ProgressImplementation E terminated) : Prop :=
  ∀ o, I.guaranteeOf o = .concurrent

/-- Every guarantee is one of the three kinds. -/
theorem guarantee_is_one_of_three (I : ProgressImplementation E terminated) (o : ThreadOrigin) :
    I.guaranteeOf o = .concurrent ∨ I.guaranteeOf o = .parallel ∨ I.guaranteeOf o = .weaklyParallel := by
  cases I.guaranteeOf o <;> simp

/-- [intro.progress]/9 note: a thread of execution that provides concurrent
forward progress guarantees and executes tasks from a set of tasks in an
arbitrary order, one after the other, satisfies the requirements of parallel
forward progress for these tasks. -/
def TasksOfThread (E : Type) (task : Thread E → Nat → Option Nat) (stepsOf : Trajectory E)
    (t : Thread E) : Prop :=
  ∀ n, stepsOf t n ≠ none → task t n ≠ none

/-- At least as strong as `g'` (for the given semantics). -/
def AtLeastAsStrong (G : GuaranteeSemantics E terminated) (g g' : ProgressGuarantee) : Prop :=
  g = g' ∨ StrongerThan G g g'

/-- A task `k` of a thread: the steps performed while the task is running. -/
def stepOfTask (stepsOf : Trajectory E) (task : Thread E → Nat → Option Nat) (t : Thread E)
    (k n : Nat) : Prop := task t n = some k ∧ stepsOf t n ≠ none

/-- Parallel forward progress for a task: before the task's first step nothing
is required; afterwards, whenever the task is running the thread makes
progress (unless it has terminated). -/
def TaskParallelForwardProgress (stepsOf : Trajectory E)
    (task : Thread E → Nat → Option Nat) (t : Thread E) (k : Nat) : Prop :=
  (∀ n, task t n ≠ some k) ∨ ∀ n, task t n = some k → ∃ m ≥ n, stepsOf t m ≠ none

/-- [intro.progress]/9 note: a thread of execution that provides concurrent
forward progress guarantees and executes tasks from a set of tasks in an
arbitrary order, one after the other, satisfies the requirements of parallel
forward progress for these tasks. -/
theorem parallel_for_tasks {E : Type} {terminated : Thread E → Bool} {task : Thread E → Nat → Option Nat}
    {stepsOf : Trajectory E} {t : Thread E} (h : ConcurrentForwardProgress stepsOf terminated t)
    (hrun : ∀ n, task t n ≠ none → ¬ terminated t) (k : Nat) :
    TaskParallelForwardProgress stepsOf task t k := by
  by_cases hk : ∀ n, task t n ≠ some k
  · exact Or.inl hk
  · refine Or.inr fun n hn => h (hrun n (fun eq => by rw [hn] at eq; contradiction)) n

/-! ## [intro.progress]/13–16: blocking with forward progress guarantee delegation -/

/-- [intro.progress]/13: when a thread of execution `P` is specified to *block
with forward progress guarantee delegation* on the completion of a set `S` of
threads of execution, then throughout the whole time of `P` being blocked on
`S`, the implementation shall ensure that the forward progress guarantees
provided by at least one thread of execution in `S` is at least as strong as
`P`'s forward progress guarantees. -/
structure Delegation (E : Type) (terminated : Thread E → Bool) (G : GuaranteeSemantics E terminated)
    (guarantee : Thread E → ProgressGuarantee) where
  /-- The blocked thread. -/
  P : Thread E
  /-- The member of `S` through which the delegation chain of the note
  ([intro.progress]/14) continues (`B` when `P` is `A`). -/
  B : Thread E
  /-- The members of `S` at each time while `P` is blocked. -/
  S : Nat → List (Thread E)
  /-- Whether a thread is blocked at a time. -/
  blockedAt : Thread E → Nat → Bool
  /-- `P` is blocked on `S` exactly while `S` is nonempty. -/
  blocked : ∀ n, blockedAt P n = !(S n).isEmpty
  /-- Throughout the time `P` is blocked, at least one thread in `S` provides
  a guarantee at least as strong as `P`'s (it is unspecified which thread and
  for how many execution steps; the strengthening is not permanent). -/
  strengthened : ∀ n, (S n).isEmpty = false →
      ∃ t ∈ S n, AtLeastAsStrong G (guarantee t) (guarantee P)
  /-- Once a thread of execution in `S` terminates, it is removed from `S`
  and no new member is added while `P` is blocked. -/
  removed_on_termination : ∀ n t, t ∈ S n → terminated t = true → ∀ m, n ≤ m → t ∉ S m
  /-- Members of `S` at a later time were members earlier. -/
  shrinks : ∀ n m, n ≤ m → ∀ t, t ∈ S m → t ∈ S n

/-- Once `S` is empty, `P` is unblocked. -/
theorem Delegation.unblocked_when_empty {E : Type} {terminated : Thread E → Bool}
    {G : GuaranteeSemantics E terminated} {guarantee : Thread E → ProgressGuarantee} (d : Delegation E terminated G guarantee) (n : Nat)
    (h : (d.S n).isEmpty = true) : d.blockedAt d.P n = false := by
  rw [d.blocked, h]
  rfl

/-- [intro.progress]/13 note: it is unspecified which thread or threads of
execution in `S` are chosen and for which number of execution steps. -/
theorem Delegation.chosen_member {E : Type} {terminated : Thread E → Bool}
    {G : GuaranteeSemantics E terminated} {guarantee : Thread E → ProgressGuarantee} (d : Delegation E terminated G guarantee) (n : Nat)
    (hne : (d.S n).isEmpty = false) : ∃ t ∈ d.S n, AtLeastAsStrong G (guarantee t) (guarantee d.P) :=
  d.strengthened n hne

/-- [intro.progress]/14 note: a thread `B` can temporarily provide an
effectively stronger forward progress guarantee for a certain amount of time,
due to a second thread `A` being blocked on it with forward progress guarantee
delegation; if `B` then blocks with delegation on `C`, this can also
temporarily provide a stronger guarantee to `C`. -/
structure DelegationChain (E : Type) (terminated : Thread E → Bool) (G : GuaranteeSemantics E terminated)
    (guarantee : Thread E → ProgressGuarantee) where
  /-- `A` blocks with delegation on a set containing `B`. -/
  ab : Delegation E terminated G guarantee
  /-- `B` blocks with delegation on a set containing `C`. -/
  bc : Delegation E terminated G guarantee
  /-- The time at which both delegations are in place. -/
  n : Nat
  A_blocks_on_B : ab.B ∈ ab.S n
  B_blocks_on_C : bc.B ∈ bc.S n

/-- [intro.progress]/15 note: if all threads of execution in `S` finish
executing (they terminate and do not use blocking synchronization incorrectly),
then `P`'s execution of the operation that blocks with forward progress
guarantee delegation will not result in `P`'s progress guarantee being
effectively weakened: once `S` is empty, `P` is unblocked. -/
theorem Delegation.unblocked_when_all_terminate {E : Type} {terminated : Thread E → Bool}
    {G : GuaranteeSemantics E terminated} {guarantee : Thread E → ProgressGuarantee} (d : Delegation E terminated G guarantee) (n : Nat)
    (hall : ∀ t ∈ d.S n, terminated t = true) : ∀ m, n ≤ m → (d.S m).isEmpty = true := by
  intro m hm
  cases h : d.S m with
  | nil => rfl
  | cons t ts =>
    have hmem : t ∈ d.S m := h ▸ List.mem_cons_self
    have htn : t ∈ d.S n := d.shrinks n m hm t hmem
    exact absurd hmem (d.removed_on_termination n t htn (hall t htn) m hm)

/-- [intro.progress]/16 note: delegation does not remove any constraints
regarding blocking synchronization for threads providing parallel or weakly
parallel forward progress guarantees. In particular, the requirement is only
that *at least one* thread of `S` be strengthened at each time: a member
whose guarantee is strictly weaker than `P`'s is allowed, as long as some
other member is at least as strong. -/
theorem Delegation.weak_member_allowed {E : Type} {terminated : Thread E → Bool}
    {G : GuaranteeSemantics E terminated} {guarantee : Thread E → ProgressGuarantee} (d : Delegation E terminated G guarantee) (n : Nat)
    (t : Thread E) (ht : t ∈ d.S n) (hw : ¬ AtLeastAsStrong G (guarantee t) (guarantee d.P)) :
    ∃ t' ∈ d.S n, t' ≠ t ∧ AtLeastAsStrong G (guarantee t') (guarantee d.P) := by
  have hne : (d.S n).isEmpty = false := by
    cases hd : d.S n with
    | nil => rw [hd] at ht; exact absurd ht (List.not_mem_nil)
    | cons _ _ => rfl
  obtain ⟨t', ht', hstrong⟩ := d.strengthened n hne
  refine ⟨t', ht', ?_, hstrong⟩
  intro h
  rw [h] at hstrong
  exact hw hstrong

/-! ## [intro.progress]/17: visibility of the last value -/

/-- [intro.progress]/17: an implementation should ensure that the last value
(in modification order) assigned by an atomic or synchronization operation
will become visible to all other threads in a finite period of time
(recommended). -/
def LastValueVisible (σ : Synchronization) (objs : List Loc) (threads : List Nat)
    (acts : List Action) (mo : StrictOrder acts) : Prop :=
  ∀ (l : Loc), l ∈ objs → ∀ w ∈ acts, w.modifies l → (∀ w' ∈ acts, ¬ mo.lt w w') →
    ∀ t ∈ threads, ∃ b ∈ acts, b.thread = t ∧ σ.readsFrom b w

end CppStd.Basic.Part05
