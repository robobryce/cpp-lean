import CppStd.Threads.Part04.MemoryOrder

/-!
# Execution model — local copies of [intro.execution], [intro.races], [atomics.order], [atomics.wait]

The fence rules of [atomics.fences]/2–4 are statements about an execution:
evaluations, the *sequenced before* relation, the modification order of an
atomic object, which load reads which store, and the *synchronizes with*
relation. None of that is in `CppStd.Core`, so this file gives the minimal
model that the three subclauses of this unit need. Each definition names the
subclause that owns the concept.
-/

set_option linter.unusedSectionVars false

namespace CppStd.Threads.Part04

/-! ## Fences and atomic actions -/

/-- Identity of an atomic object in an execution ([intro.races]/4). -/
abbrev ObjectId := Nat

/-- Which library function produced a fence: `atomic_thread_fence` or
`atomic_signal_fence` ([atomics.fences]/5, /7). -/
inductive FenceKind where
  | thread
  | signal
  deriving Repr, DecidableEq, Inhabited

/-- What a fence does, depending on the value of `order` ([atomics.fences]/6). -/
inductive FenceEffect where
  /-- `order == memory_order::relaxed`: has no effects. -/
  | none
  /-- An acquire fence ([atomics.fences]/1). -/
  | acquire
  /-- A release fence ([atomics.fences]/1). -/
  | release
  /-- Both an acquire fence and a release fence. -/
  | acquireAndRelease
  /-- A sequentially consistent acquire and release fence: a
  `memory_order::seq_cst` operation, hence part of the single total order
  `S` of [atomics.order]/4. -/
  | seqCstAcquireAndRelease
  deriving Repr, DecidableEq, Inhabited

/-- The effect of a fence with the given memory order ([atomics.fences]/6). -/
def fenceEffect (order : MemoryOrder) : FenceEffect :=
  match order with
  | .relaxed => .none
  | .acquire => .acquire
  | .release => .release
  | .acq_rel => .acquireAndRelease
  | .seq_cst => .seqCstAcquireAndRelease

namespace FenceEffect

/-- Whether the fence is an acquire fence. -/
def isAcquire : FenceEffect → Bool
  | .acquire | .acquireAndRelease | .seqCstAcquireAndRelease => true
  | _ => false

/-- Whether the fence is a release fence. -/
def isRelease : FenceEffect → Bool
  | .release | .acquireAndRelease | .seqCstAcquireAndRelease => true
  | _ => false

/-- Whether the fence is a sequentially consistent operation. -/
def isSeqCst : FenceEffect → Bool
  | .seqCstAcquireAndRelease => true
  | _ => false

/-- Only the relaxed fence has no effect. -/
theorem not_acquire_and_not_release_iff_none (f : FenceEffect) :
    f.isAcquire = false ∧ f.isRelease = false ↔ f = .none := by
  cases f <;> simp [isAcquire, isRelease]

end FenceEffect

/-- What one evaluation does ([intro.races]/3: synchronization operations,
relaxed atomic operations and atomic read-modify-write operations;
[atomics.order]/6: modify-write operations; [atomics.fences]/1: fences). -/
inductive Action where
  /-- Not an atomic operation on the modelled object. -/
  | other
  /-- Atomic load with the given memory order. -/
  | load (order : MemoryOrder)
  /-- Atomic store (a modification) with the given memory order. -/
  | store (order : MemoryOrder)
  /-- Atomic read-modify-write operation; `modifyWrite = true` makes it an
  *atomic modify-write operation* ([atomics.order]/6), which has weaker
  synchronization requirements ([atomics.fences]/2). -/
  | rmw (order : MemoryOrder) (modifyWrite : Bool)
  /-- A fence with the given memory order, from `atomic_thread_fence`
  (`thread`) or `atomic_signal_fence` (`signal`). -/
  | fence (order : MemoryOrder) (kind : FenceKind)
  deriving Repr, DecidableEq, Inhabited

/-- The effect of a fence evaluation; `none` for non-fences. -/
def Action.fenceEffect? : Action → Option FenceEffect
  | .fence o _ => some (fenceEffect o)
  | _ => none

namespace Action

/-- The action is an atomic operation: a load, a store or a read-modify-write. -/
def isAtomicOp : Action → Bool
  | .load _ | .store _ | .rmw _ _ => true
  | _ => false

/-- The action is a load. -/
def isLoad : Action → Bool
  | .load _ => true
  | _ => false

/-- The action is a modification of its object ([intro.races]/4): a store or
a read-modify-write. -/
def modifies : Action → Bool
  | .store _ | .rmw _ _ => true
  | _ => false

/-- The action is an atomic read-modify-write operation. -/
def isRMW : Action → Bool
  | .rmw _ _ => true
  | _ => false

/-- The action is an *atomic modify-write operation* ([atomics.order]/6). -/
def isModifyWrite : Action → Bool
  | .rmw _ true => true
  | _ => false

/-- [atomics.order]/1: a store operation that performs a release operation on
its memory location. -/
def performsRelease : Action → Bool
  | .store o | .rmw o _ => o.performsRelease
  | _ => false

/-- [atomics.order]/1: a load operation that performs an acquire operation on
its memory location (a read-modify-write reads). -/
def performsAcquire : Action → Bool
  | .load o | .rmw o _ => o.performsAcquire
  | _ => false

/-- [atomics.order]/4: a `memory_order::seq_cst` operation, fence included. -/
def isSeqCstOp : Action → Bool
  | .load o | .store o | .rmw o _ | .fence o _ => o.isSeqCst
  | _ => false

/-- The action is a fence ([atomics.fences]/1). -/
def isFence : Action → Bool
  | .fence _ _ => true
  | _ => false

/-- The action is a fence produced by `atomic_signal_fence`. -/
def isSignalFence : Action → Bool
  | .fence _ .signal => true
  | _ => false

/-- The action is an acquire fence: a fence with acquire semantics
([atomics.fences]/1). -/
def isAcquireFence : Action → Bool
  | .fence o _ => (fenceEffect o).isAcquire
  | _ => false

/-- The action is a release fence: a fence with release semantics
([atomics.fences]/1). -/
def isReleaseFence : Action → Bool
  | .fence o _ => (fenceEffect o).isRelease
  | _ => false

end Action

/-! ## Executions -/

/-- An execution: the data the memory model of [intro.races] is stated on.
`E` is the type of evaluations. -/
structure Exec (E : Type) where
  /-- The atomic object an evaluation operates on. -/
  obj : E → ObjectId
  /-- What each evaluation does. -/
  action : E → Action
  /-- The thread of execution containing the evaluation
  ([intro.multithread.general]/1); a signal handler invocation is contained
  in some thread ([intro.multithread.general]/2). -/
  thread : E → Nat
  /-- *Sequenced before* ([intro.execution]/...): an asymmetric, transitive,
  pairwise relation between evaluations executed by a single thread. It is
  a parameter of the execution here; `SequencedBefore` below records the
  properties the draft states for it. -/
  sb : E → E → Prop
  /-- The modification order of `M` ([intro.races]/4): a single total order
  in which all modifications to `M` occur, as a list (earlier elements
  first). -/
  modOrder : ObjectId → List E
  /-- `readsFrom Y = some X`: `Y` reads the value written by `X`
  ([atomics.order]/3, [intro.races]/9). -/
  readsFrom : E → Option E
  /-- The *synchronizes with* cases that come from other library calls
  ([intro.races]/9, e.g. mutexes in [thread.mutex]). -/
  swOther : E → E → Prop

namespace Exec

variable {E : Type} (ex : Exec E)

/-- `e` is an atomic operation: a load, a store or a read-modify-write. -/
def isAtomicOp (e : E) : Bool := (ex.action e).isAtomicOp
/-- `e` is a load. -/
def isLoad (e : E) : Bool := (ex.action e).isLoad
/-- `e` is a modification of its object ([intro.races]/4). -/
def modifies (e : E) : Bool := (ex.action e).modifies
/-- `e` is an atomic read-modify-write operation. -/
def isRMW (e : E) : Bool := (ex.action e).isRMW
/-- `e` is an *atomic modify-write operation* ([atomics.order]/6). -/
def isModifyWrite (e : E) : Bool := (ex.action e).isModifyWrite
/-- [atomics.order]/1: `e` performs a release operation on its memory location. -/
def performsRelease (e : E) : Bool := (ex.action e).performsRelease
/-- [atomics.order]/1: `e` performs an acquire operation on its memory location. -/
def performsAcquire (e : E) : Bool := (ex.action e).performsAcquire
/-- [atomics.order]/4: `e` is a `memory_order::seq_cst` operation. -/
def isSeqCstOp (e : E) : Bool := (ex.action e).isSeqCstOp
/-- `e` is a fence ([atomics.fences]/1). -/
def isFence (e : E) : Bool := (ex.action e).isFence
/-- `e` is a fence produced by `atomic_signal_fence`. -/
def isSignalFence (e : E) : Bool := (ex.action e).isSignalFence
/-- `e` is an acquire fence ([atomics.fences]/1). -/
def isAcquireFence (e : E) : Bool := (ex.action e).isAcquireFence
/-- `e` is a release fence ([atomics.fences]/1). -/
def isReleaseFence (e : E) : Bool := (ex.action e).isReleaseFence

/-- [atomics.fences]/8: a signal fence establishes ordering constraints only
between evaluations in the same thread (a thread and a signal handler
executed in that thread). Thread fences constrain all threads. -/
def fenceScope (A B : E) : Prop :=
  (ex.isSignalFence A → ex.thread A = ex.thread B) ∧
  (ex.isSignalFence B → ex.thread A = ex.thread B)

/-- `Y` reads the value written by `X` ([intro.races]/9). -/
def ReadsValueFrom (Y X : E) : Prop := ex.readsFrom Y = some X

/-- `Y` reads the value written by `X` or a value written by some side
effect in the sequence `seq`. -/
def ReadsValueFromSeq (Y X : E) (seq : List E) : Prop :=
  ex.ReadsValueFrom Y X ∨ ∃ W, W ∈ seq ∧ ex.ReadsValueFrom Y W

/-- The properties the draft states of *sequenced before*
([intro.execution]/...): it is asymmetric, transitive and only relates
evaluations of one thread. -/
structure SequencedBefore : Prop where
  asym : ∀ a b, ex.sb a b → ¬ ex.sb b a
  trans : ∀ a b c, ex.sb a b → ex.sb b c → ex.sb a c
  sameThread : ∀ a b, ex.sb a b → ex.thread a = ex.thread b

/-- The properties of modification orders ([intro.races]/4, [atomics.order]/8). -/
structure ModOrdersWellFormed [DecidableEq E] : Prop where
  /-- The modification order of `M` lists exactly the modifications of `M`. -/
  exact : ∀ M e, (e ∈ ex.modOrder M ↔ ex.modifies e ∧ ex.obj e = M)
  /-- No two modifications of `M` are equal. -/
  nodup : ∀ M, (ex.modOrder M).Nodup

end Exec

/-! ## Release sequences -/

/-- Splits a list at the first element that is not a read-modify-write
operation: `spanRMW isRMW l = (prefix, rest)`. -/
def spanRMW (isRMW : E → Bool) : List E → List E × List E
  | [] => ([], [])
  | e :: rest => if isRMW e then (e :: (spanRMW isRMW rest).1, (spanRMW isRMW rest).2) else ([], e :: rest)

theorem spanRMW_append (isRMW : E → Bool) : ∀ l : List E,
    l = (spanRMW isRMW l).1 ++ (spanRMW isRMW l).2 := by
  intro l
  induction l with
  | nil => rfl
  | cons e rest ih =>
    simp only [spanRMW]
    split
    · rw [List.cons_append]; exact congrArg _ ih
    · rfl

theorem spanRMW_fst_mem (isRMW : E → Bool) : ∀ {l : List E} {w : E}, w ∈ (spanRMW isRMW l).1 → w ∈ l := by
  intro l
  induction l with
  | nil => intro w h; exact h
  | cons e rest ih =>
    simp only [spanRMW]
    split
    · intro w h
      cases List.mem_cons.mp h with
      | inl h' => exact h' ▸ List.mem_cons_self ..
      | inr h' => exact List.mem_cons_of_mem _ (ih h')
    · intro w h; exact absurd h (by simp)

theorem spanRMW_fst_isRMW (isRMW : E → Bool) : ∀ {l : List E} {w : E}, w ∈ (spanRMW isRMW l).1 → isRMW w = true := by
  intro l
  induction l with
  | nil => intro w h; cases h
  | cons e rest ih =>
    simp only [spanRMW]
    split
    · intro w h
      cases List.mem_cons.mp h with
      | inl h' => rw [h']; assumption
      | inr h' => exact ih h'
    · intro w h; exact absurd h (by simp)

theorem spanRMW_snd_head_not (isRMW : E → Bool) : ∀ {l : List E} {e : E} {rest : List E},
    (spanRMW isRMW l).2 = e :: rest → isRMW e = false := by
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons a l ih =>
    simp only [spanRMW]
    split
    · intro _ _ h; exact ih h
    · next hr =>
      intro _ _ h
      simp at h
      obtain ⟨h₁, _⟩ := h
      rw [← h₁]
      rw [Bool.not_eq_true] at hr
      exact hr

/-- The suffix of a list starting at `head`; `[]` if `head` is not in the list. -/
def suffixFrom [DecidableEq E] (head : E) : List E → List E
  | [] => []
  | e :: rest => if e = head then e :: rest else suffixFrom head rest

theorem suffixFrom_mem [DecidableEq E] {head w : E} : ∀ {mo : List E}, w ∈ suffixFrom head mo → w ∈ mo := by
  intro mo
  induction mo with
  | nil => intro h; cases h
  | cons e rest ih =>
    intro h
    simp only [suffixFrom] at h
    split at h
    · exact h
    · exact List.mem_cons_of_mem _ (ih h)

theorem suffixFrom_head_mem_iff [DecidableEq E] {head : E} : ∀ {mo : List E},
    head ∈ suffixFrom head mo ↔ head ∈ mo := by
  intro mo
  induction mo with
  | nil => simp [suffixFrom]
  | cons e rest ih =>
    simp only [suffixFrom]
    split
    · simp_all
    · next hne =>
      have hne' : head ≠ e := fun h => hne h.symm
      simp_all

/-- The *release sequence* headed by `head` in the modification order `mo`
([intro.races]/5): the maximal contiguous sub-sequence of side effects in
the modification order that starts with `head` and continues while the
modifications are atomic read-modify-write operations; `[]` if `head` is
not a modification in `mo`. The definition does not use that the head is a
release operation, which is what [atomics.fences]/2–3 call the
*hypothetical* release sequence `head` would head if it were a release
operation. -/
def releaseSequence [DecidableEq E] (isRMW : E → Bool) (head : E) : List E → List E
  | [] => []
  | e :: rest => if e = head then e :: (spanRMW isRMW rest).1 else releaseSequence isRMW head rest

namespace releaseSequence

variable [DecidableEq E] {isRMW : E → Bool} {head : E}

/-- A release sequence is a subsequence of the modification order. -/
theorem mem_of_mem : ∀ {mo : List E} {w : E}, w ∈ releaseSequence isRMW head mo → w ∈ mo := by
  intro mo
  induction mo with
  | nil => intro w h; cases h
  | cons e rest ih =>
    intro w h
    simp only [releaseSequence] at h
    split at h
    · cases List.mem_cons.mp h with
      | inl h' => exact h' ▸ List.mem_cons_self ..
      | inr h' => exact List.mem_cons_of_mem _ (spanRMW_fst_mem isRMW h')
    · exact List.mem_cons_of_mem _ (ih h)

/-- The head is the first element of its release sequence exactly when it is
in the modification order. -/
theorem head_mem_iff : ∀ {mo : List E}, head ∈ releaseSequence isRMW head mo ↔ head ∈ mo := by
  intro mo
  induction mo with
  | nil => simp [releaseSequence]
  | cons e rest ih =>
    simp only [releaseSequence]
    split
    · simp_all
    · next hne =>
      have hne' : head ≠ e := fun h => hne h.symm
      simp_all

/-- Every element after the head of a release sequence is a read-modify-write
operation ([intro.races]/5). -/
theorem tail_isRMW {mo : List E} {w : E} (h : w ∈ releaseSequence isRMW head mo) (hne : w ≠ head) :
    isRMW w = true := by
  induction mo with
  | nil => cases h
  | cons e rest ih =>
    simp only [releaseSequence] at h
    split at h
    · next he =>
      cases List.mem_cons.mp h with
      | inl h' => exact absurd (h'.trans he) hne
      | inr h' => exact spanRMW_fst_isRMW isRMW h'
    · exact ih h

/-- Maximality: the suffix of the modification order from the head is the
release sequence followed either by nothing or by a modification that is
not a read-modify-write operation. -/
theorem maximal : ∀ mo : List E, ∃ post, suffixFrom head mo = releaseSequence isRMW head mo ++ post ∧
    (post = [] ∨ ∀ e rest, post = e :: rest → isRMW e = false) := by
  intro mo
  induction mo with
  | nil => exact ⟨[], rfl, Or.inl rfl⟩
  | cons e rest ih =>
    simp only [suffixFrom, releaseSequence]
    by_cases hE : e = head
    · rw [ite_eq_left hE, ite_eq_left hE]
      refine ⟨(spanRMW isRMW rest).2, ?_, Or.inr (fun _ _ h => spanRMW_snd_head_not isRMW h)⟩
      rw [List.cons_append]
      exact congrArg _ (spanRMW_append isRMW rest)
    · rw [ite_eq_right hE, ite_eq_right hE]; exact ih

/-- Since the head is in its own release sequence whenever it is in the
modification order, "reads from `X` or from its hypothetical release
sequence" is just "reads from the hypothetical release sequence". -/
theorem reads_iff {Y : E} {mo : List E} (hX : head ∈ mo) (ex : Exec E) :
    ex.ReadsValueFromSeq Y head (releaseSequence isRMW head mo) ↔
      ∃ W, W ∈ releaseSequence isRMW head mo ∧ ex.ReadsValueFrom Y W := by
  rw [Exec.ReadsValueFromSeq]
  constructor
  · rintro (h | h)
    · exact ⟨head, head_mem_iff.mpr hX, h⟩
    · exact h
  · rintro ⟨W, hW, hr⟩
    exact Or.inr ⟨W, hW, hr⟩

end releaseSequence

/-! ## Synchronizes with -/

variable {E : Type} [DecidableEq E] (ex : Exec E)

/-- `SynchronizesWith ex A B`: the library call `A` *synchronizes with* the
library call `B` ([intro.races]/9). The first constructor is the rule for
atomic operations ([atomics.order]/3), included here as a minimal local
definition because the fence rules are its counterparts. The next three are
the fence rules of [atomics.fences]/2, /3 and /4. -/
inductive SynchronizesWith : E → E → Prop where
  /-- [atomics.order]/3: an atomic operation `A` performing a release
  operation on `M` synchronizes with an atomic operation `B` performing an
  acquire operation on `M` that takes its value from any side effect in the
  release sequence headed by `A`. -/
  | atomic {A B : E} {M : ObjectId} : ex.performsRelease A → ex.obj A = M →
      ex.performsAcquire B → ex.obj B = M →
      ex.ReadsValueFromSeq B A (releaseSequence ex.isRMW A (ex.modOrder M)) →
      SynchronizesWith A B
  /-- [atomics.fences]/2: a release fence `A` synchronizes with an acquire
  fence `B` if there exist atomic operations `X` and `Y`, `Y` not an atomic
  modify-write operation, both operating on some atomic object `M`, such
  that `A` is sequenced before `X`, `X` modifies `M`, `Y` is sequenced
  before `B`, and `Y` reads the value written by `X` or a value written by
  any side effect in the hypothetical release sequence `X` would head if it
  were a release operation. -/
  | fenceFence {A B : E} {M : ObjectId} : ex.isReleaseFence A → ex.isAcquireFence B →
      ex.fenceScope A B → ∀ ⦃X Y : E⦄, ex.sb A X → ex.modifies X → ex.obj X = M →
      ex.isAtomicOp Y → ex.isModifyWrite Y = false → ex.obj Y = M → ex.sb Y B →
      ex.ReadsValueFromSeq Y X (releaseSequence ex.isRMW X (ex.modOrder M)) →
      SynchronizesWith A B
  /-- [atomics.fences]/3: a release fence `A` synchronizes with an atomic
  operation `B` that performs an acquire operation on `M` if there exists an
  atomic operation `X` such that `A` is sequenced before `X`, `X` modifies
  `M`, and `B` reads the value written by `X` or a value written by any side
  effect in the hypothetical release sequence `X` would head if it were a
  release operation. -/
  | fenceOp {A B : E} {M : ObjectId} : ex.isReleaseFence A → ex.performsAcquire B →
      ex.obj B = M → ∀ ⦃X : E⦄, ex.sb A X → ex.modifies X → ex.obj X = M →
      ex.ReadsValueFromSeq B X (releaseSequence ex.isRMW X (ex.modOrder M)) →
      SynchronizesWith A B
  /-- [atomics.fences]/4: an atomic operation `A` that is a release operation
  on `M` synchronizes with an acquire fence `B` if there exists some atomic
  operation `X` on `M` such that `X` is sequenced before `B` and reads the
  value written by `A` or a value written by any side effect in the release
  sequence headed by `A`. -/
  | opFence {A B : E} {M : ObjectId} : ex.performsRelease A → ex.obj A = M →
      ex.isAcquireFence B → ∀ ⦃X : E⦄, ex.isAtomicOp X → ex.obj X = M → ex.sb X B →
      ex.ReadsValueFromSeq X A (releaseSequence ex.isRMW A (ex.modOrder M)) →
      SynchronizesWith A B
  /-- Other library calls synchronize with other library calls performed by
  another thread ([intro.races]/9), e.g. on mutexes ([thread.mutex]). -/
  | other {A B : E} : ex.swOther A B → SynchronizesWith A B

/-- *Happens before* ([intro.races]/...): `A` happens before `B` if `A` is
sequenced before `B`, `A` synchronizes with `B`, or through an
intermediate evaluation. -/
inductive HappensBefore : E → E → Prop where
  | sb {A B : E} : ex.sb A B → HappensBefore A B
  | sw {A B : E} : SynchronizesWith ex A B → HappensBefore A B
  | trans {A B C : E} : HappensBefore A B → HappensBefore B C → HappensBefore A C

/-- Synchronization implies happens before. -/
theorem SynchronizesWith.happensBefore {A B : E} (h : SynchronizesWith ex A B) :
    HappensBefore ex A B := .sw h

theorem Exec.relaxedFence_isReleaseFence (ex : Exec E) (e : E) (k : FenceKind)
    (h : ex.action e = .fence .relaxed k) : ex.isReleaseFence e = false := by
  simp [Exec.isReleaseFence, Action.isReleaseFence, h, fenceEffect, FenceEffect.isRelease]

theorem Exec.relaxedFence_isAcquireFence (ex : Exec E) (e : E) (k : FenceKind)
    (h : ex.action e = .fence .relaxed k) : ex.isAcquireFence e = false := by
  simp [Exec.isAcquireFence, Action.isAcquireFence, h, fenceEffect, FenceEffect.isAcquire]

/-- [atomics.fences]/6: a relaxed fence has no effects: it is neither an
acquire fence nor a release fence, so no rule of [atomics.fences]/2–4 and no
rule of [atomics.order]/3 applies with it as the synchronizing operation. -/
theorem SynchronizesWith.no_relaxed_fence_rule {A B : E} (hA : ex.action A = .fence .relaxed kA)
    (hB : ex.action B = .fence .relaxed kB)
    (hother : ∀ a b, ex.swOther a b → a ≠ A ∧ b ≠ B) : ¬ SynchronizesWith ex A B := by
  intro h
  have hA' : ex.isReleaseFence A = false := ex.relaxedFence_isReleaseFence A kA hA
  have hB' : ex.isAcquireFence B = false := ex.relaxedFence_isAcquireFence B kB hB
  cases h with
  | atomic h₁ _ _ _ _ =>
    rw [show ex.performsRelease A = (ex.action A).performsRelease from rfl, hA] at h₁
    simp only [Action.performsRelease] at h₁
    exact Bool.noConfusion h₁
  | fenceFence h₁ _ _ _ _ _ _ _ _ _ _ => rw [hA'] at h₁; exact Bool.noConfusion h₁
  | fenceOp h₁ _ _ _ _ _ _ => rw [hA'] at h₁; exact Bool.noConfusion h₁
  | opFence _ _ h₃ _ _ _ _ => rw [hB'] at h₃; exact Bool.noConfusion h₃
  | other h => obtain ⟨h₁, h₂⟩ := hother A B h; exact h₁ rfl

/-! ## Signal fences and thread fences -/

namespace Exec

/-- The execution in which every signal fence is replaced by a thread fence
of the same memory order ([atomics.fences]/8: a signal fence is equivalent
to a thread fence, with constraints restricted to the same thread). -/
def promoteSignalFences (ex : Exec E) : Exec E :=
  { ex with action := fun e => match ex.action e with
    | .fence o .signal => .fence o .thread
    | a => a }

theorem promoteSignalFences.obj (ex : Exec E) (e : E) : ex.promoteSignalFences.obj e = ex.obj e := rfl
theorem promoteSignalFences.thread (ex : Exec E) (e : E) : ex.promoteSignalFences.thread e = ex.thread e := rfl
theorem promoteSignalFences.sb (ex : Exec E) (a b : E) : ex.promoteSignalFences.sb a b ↔ ex.sb a b := Iff.rfl
theorem promoteSignalFences.readsFrom (ex : Exec E) (e : E) : ex.promoteSignalFences.readsFrom e = ex.readsFrom e := rfl
theorem promoteSignalFences.modOrder (ex : Exec E) (M : ObjectId) : ex.promoteSignalFences.modOrder M = ex.modOrder M := rfl
theorem promoteSignalFences.swOther (ex : Exec E) (a b : E) : ex.promoteSignalFences.swOther a b ↔ ex.swOther a b := Iff.rfl

/-- The promoted action of an evaluation. -/
theorem promoteSignalFences_action_eq (ex : Exec E) (e : E) : ex.promoteSignalFences.action e =
    (match ex.action e with
    | .fence o .signal => (.fence o .thread : Action)
    | a => a) := rfl

/-- A predicate on actions that ignores the fence kind is unchanged by promotion. -/
theorem promoteSignalFences_action (ex : Exec E) (f : Action → Bool) (e : E)
    (hf : ∀ o, f (.fence o .signal) = f (.fence o .thread)) :
    f (ex.promoteSignalFences.action e) = f (ex.action e) := by
  rw [ex.promoteSignalFences_action_eq e]
  cases h : ex.action e with
  | fence o k => cases k <;> simp [hf]
  | _ => rfl

/-- Every predicate of `Action` that the synchronization rules use ignores the
fence kind, so promotion leaves it unchanged. -/
theorem promoteSignalFences_isAcquireFence (ex : Exec E) (e : E) :
    ex.promoteSignalFences.isAcquireFence e = ex.isAcquireFence e :=
  ex.promoteSignalFences_action _ e (fun _ => rfl)

theorem promoteSignalFences_isReleaseFence (ex : Exec E) (e : E) :
    ex.promoteSignalFences.isReleaseFence e = ex.isReleaseFence e :=
  ex.promoteSignalFences_action _ e (fun _ => rfl)

theorem promoteSignalFences_performsRelease (ex : Exec E) (e : E) :
    ex.promoteSignalFences.performsRelease e = ex.performsRelease e :=
  ex.promoteSignalFences_action _ e (fun _ => rfl)

theorem promoteSignalFences_performsAcquire (ex : Exec E) (e : E) :
    ex.promoteSignalFences.performsAcquire e = ex.performsAcquire e :=
  ex.promoteSignalFences_action _ e (fun _ => rfl)

theorem promoteSignalFences_isRMW (ex : Exec E) (e : E) :
    ex.promoteSignalFences.isRMW e = ex.isRMW e :=
  ex.promoteSignalFences_action _ e (fun _ => rfl)

theorem promoteSignalFences_modifies (ex : Exec E) (e : E) :
    ex.promoteSignalFences.modifies e = ex.modifies e :=
  ex.promoteSignalFences_action _ e (fun _ => rfl)

theorem promoteSignalFences_isAtomicOp (ex : Exec E) (e : E) :
    ex.promoteSignalFences.isAtomicOp e = ex.isAtomicOp e :=
  ex.promoteSignalFences_action _ e (fun _ => rfl)

theorem promoteSignalFences_isModifyWrite (ex : Exec E) (e : E) :
    ex.promoteSignalFences.isModifyWrite e = ex.isModifyWrite e :=
  ex.promoteSignalFences_action _ e (fun _ => rfl)

/-- After promotion there are no signal fences. -/
theorem promoteSignalFences_isSignalFence (ex : Exec E) (e : E) :
    ex.promoteSignalFences.isSignalFence e = false := by
  rw [show ex.promoteSignalFences.isSignalFence e = (ex.promoteSignalFences.action e).isSignalFence from rfl,
    ex.promoteSignalFences_action_eq e]
  cases h : ex.action e with
  | fence o k => cases k <;> rfl
  | _ => rfl

/-- Promotion leaves the release sequence of every operation unchanged. -/
theorem promoteSignalFences_releaseSequence (ex : Exec E) (head : E) (mo : List E) :
    releaseSequence ex.promoteSignalFences.isRMW head mo = releaseSequence ex.isRMW head mo := by
  congr 1
  funext w
  exact ex.promoteSignalFences_isRMW w

/-- In the promoted execution every fence scope is unrestricted. -/
theorem promoteSignalFences_fenceScope (ex : Exec E) (a b : E) :
    ex.promoteSignalFences.fenceScope a b :=
  ⟨fun h => absurd h (by simp [ex.promoteSignalFences_isSignalFence]),
   fun h => absurd h (by simp [ex.promoteSignalFences_isSignalFence])⟩

end Exec

/-- [atomics.fences]/8: the ordering constraints a signal fence establishes
are a subset of those the equivalent thread fence establishes: every
*synchronizes with* edge survives when all signal fences are promoted. -/
theorem SynchronizesWith.promoteSignalFences {A B : E} (h : SynchronizesWith ex A B) :
    SynchronizesWith ex.promoteSignalFences A B := by
  induction h with
  | atomic h₁ h₂ h₃ h₄ h₅ =>
    rename_i M
    have h₅' : ex.promoteSignalFences.ReadsValueFromSeq B A
        (releaseSequence ex.promoteSignalFences.isRMW A (ex.promoteSignalFences.modOrder M)) := by
      rw [ex.promoteSignalFences_releaseSequence]; exact h₅
    refine SynchronizesWith.atomic ?_ h₂ ?_ h₄ h₅'
    · rw [ex.promoteSignalFences_performsRelease]; exact h₁
    · rw [ex.promoteSignalFences_performsAcquire]; exact h₃
  | fenceFence h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ =>
    rename_i M X Y
    have h₁₁' : ex.promoteSignalFences.ReadsValueFromSeq Y X
        (releaseSequence ex.promoteSignalFences.isRMW X (ex.promoteSignalFences.modOrder M)) := by
      rw [ex.promoteSignalFences_releaseSequence]; exact h₁₁
    refine SynchronizesWith.fenceFence ?_ ?_ (ex.promoteSignalFences_fenceScope _ _) h₄ ?_ h₆ ?_ ?_ h₉ h₁₀ h₁₁'
    · rw [ex.promoteSignalFences_isReleaseFence]; exact h₁
    · rw [ex.promoteSignalFences_isAcquireFence]; exact h₂
    · rw [ex.promoteSignalFences_modifies]; exact h₅
    · rw [ex.promoteSignalFences_isAtomicOp]; exact h₇
    · rw [ex.promoteSignalFences_isModifyWrite]; exact h₈
  | fenceOp h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    rename_i M X
    have h₇' : ex.promoteSignalFences.ReadsValueFromSeq B X
        (releaseSequence ex.promoteSignalFences.isRMW X (ex.promoteSignalFences.modOrder M)) := by
      rw [ex.promoteSignalFences_releaseSequence]; exact h₇
    refine SynchronizesWith.fenceOp ?_ ?_ h₃ h₄ ?_ h₆ h₇'
    · rw [ex.promoteSignalFences_isReleaseFence]; exact h₁
    · rw [ex.promoteSignalFences_performsAcquire]; exact h₂
    · rw [ex.promoteSignalFences_modifies]; exact h₅
  | opFence h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
    rename_i M X
    have h₇' : ex.promoteSignalFences.ReadsValueFromSeq X A
        (releaseSequence ex.promoteSignalFences.isRMW A (ex.promoteSignalFences.modOrder M)) := by
      rw [ex.promoteSignalFences_releaseSequence]; exact h₇
    refine SynchronizesWith.opFence ?_ h₂ ?_ ?_ h₅ h₆ h₇'
    · rw [ex.promoteSignalFences_performsRelease]; exact h₁
    · rw [ex.promoteSignalFences_isAcquireFence]; exact h₃
    · rw [ex.promoteSignalFences_isAtomicOp]; exact h₄
  | other h => exact SynchronizesWith.other h

/-- Happens-before edges also survive promotion. -/
theorem HappensBefore.promoteSignalFences {A B : E} (h : HappensBefore ex A B) :
    HappensBefore ex.promoteSignalFences A B := by
  induction h with
  | sb h => exact HappensBefore.sb h
  | sw h => exact HappensBefore.sw (SynchronizesWith.promoteSignalFences ex h)
  | trans _ _ ih₁ ih₂ => exact HappensBefore.trans ih₁ ih₂
end CppStd.Threads.Part04
