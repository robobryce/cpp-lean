import CppStd.Threads.Part04.Exec

/-!
# [atomics.fences] Fences

`std::atomic_thread_fence` and `std::atomic_signal_fence` are modelled as the
fence actions they produce in an execution ([atomics.fences]/5, /7); their
*Effects* ([atomics.fences]/6, /8) are theorems about those actions, and the
three *synchronizes with* rules of [atomics.fences]/2–4 are the constructors
`SynchronizesWith.fenceFence`, `fenceOp` and `opFence` of the execution model.
-/

set_option linter.unusedSectionVars false

namespace CppStd.Threads.Part04

/-! ## [atomics.fences]/1: fences -/

/-- [atomics.fences]/1: a *fence* is a synchronization primitive without an
associated memory location ([intro.races]/3); it can have acquire semantics,
release semantics, or both. -/
def IsFence (a : Action) : Bool := a.isFence

/-- [atomics.fences]/1: a fence with acquire semantics is an *acquire fence*. -/
def IsAcquireFence (a : Action) : Bool := a.isAcquireFence

/-- [atomics.fences]/1: a fence with release semantics is a *release fence*. -/
def IsReleaseFence (a : Action) : Bool := a.isReleaseFence

/-- Every acquire fence and every release fence is a fence. -/
theorem IsAcquireFence.isFence {a : Action} (h : a.isAcquireFence = true) : a.isFence = true := by
  cases a with
  | fence _ _ => rfl
  | _ => simp [Action.isAcquireFence] at h

theorem IsReleaseFence.isFence {a : Action} (h : a.isReleaseFence = true) : a.isFence = true := by
  cases a with
  | fence _ _ => rfl
  | _ => simp [Action.isReleaseFence] at h

/-- A fence with `memory_order::acq_rel` is both an acquire fence and a
release fence; one with `memory_order::relaxed` is neither ([atomics.fences]/6). -/
theorem acq_rel_fence_both (k : FenceKind) :
    (Action.fence .acq_rel k).isAcquireFence = true ∧ (Action.fence .acq_rel k).isReleaseFence = true := by
  simp [Action.isAcquireFence, Action.isReleaseFence, FenceEffect.isAcquire, FenceEffect.isRelease, fenceEffect]

theorem relaxed_fence_neither (k : FenceKind) :
    (Action.fence .relaxed k).isAcquireFence = false ∧ (Action.fence .relaxed k).isReleaseFence = false := by
  simp [Action.isAcquireFence, Action.isReleaseFence, FenceEffect.isAcquire, FenceEffect.isRelease, fenceEffect]

/-! ## [atomics.fences]/5–6: `atomic_thread_fence` -/

/-- `extern "C" constexpr void atomic_thread_fence(memory_order order) noexcept;`
([atomics.fences]/5): the fence it performs in an execution. The function
has C language linkage and is `constexpr` and `noexcept`. -/
def atomic_thread_fence (order : MemoryOrder) : Action := .fence order .thread

/-- It is declared `extern "C"`: a function with C language linkage. -/
def atomic_thread_fence_linkage : Linkage := .external

/-- It is `noexcept`. -/
def atomic_thread_fence_isNoexcept : Bool := true

/-- *Effects* ([atomics.fences]/6): depending on the value of `order`, the
operation has no effects, is an acquire fence, is a release fence, is both,
or is a sequentially consistent acquire and release fence. -/
def atomic_thread_fence_effect (order : MemoryOrder) : FenceEffect := fenceEffect order

theorem atomic_thread_fence_effect_relaxed : atomic_thread_fence_effect .relaxed = .none := rfl
theorem atomic_thread_fence_effect_acquire : atomic_thread_fence_effect .acquire = .acquire := rfl
theorem atomic_thread_fence_effect_release : atomic_thread_fence_effect .release = .release := rfl
theorem atomic_thread_fence_effect_acq_rel : atomic_thread_fence_effect .acq_rel = .acquireAndRelease := rfl
theorem atomic_thread_fence_effect_seq_cst :
    atomic_thread_fence_effect .seq_cst = .seqCstAcquireAndRelease := rfl

/-- The effect of the fence is the effect named by its memory order. -/
theorem atomic_thread_fence_fenceEffect (order : MemoryOrder) :
    (atomic_thread_fence order).fenceEffect? = some (atomic_thread_fence_effect order) := rfl

/-- [atomics.fences]/6: `atomic_thread_fence(order)` is an acquire fence
exactly when `order` performs an acquire operation, and a release fence
exactly when `order` performs a release operation. -/
theorem atomic_thread_fence_isAcquireFence (order : MemoryOrder) :
    (atomic_thread_fence order).isAcquireFence = order.performsAcquire := by
  cases order <;> simp [Action.isAcquireFence, MemoryOrder.performsAcquire, FenceEffect.isAcquire, fenceEffect, atomic_thread_fence]

theorem atomic_thread_fence_isReleaseFence (order : MemoryOrder) :
    (atomic_thread_fence order).isReleaseFence = order.performsRelease := by
  cases order <;> simp [Action.isReleaseFence, MemoryOrder.performsRelease, FenceEffect.isRelease, fenceEffect, atomic_thread_fence]

/-- `memory_order::relaxed`: the operation has no effects: it is neither an
acquire fence nor a release fence. -/
theorem atomic_thread_fence_relaxed_no_effects :
    (atomic_thread_fence .relaxed).isAcquireFence = false ∧
    (atomic_thread_fence .relaxed).isReleaseFence = false :=
  relaxed_fence_neither .thread

/-- `memory_order::acq_rel`: the operation is both an acquire fence and a
release fence. -/
theorem atomic_thread_fence_acq_rel_both :
    (atomic_thread_fence .acq_rel).isAcquireFence = true ∧
    (atomic_thread_fence .acq_rel).isReleaseFence = true :=
  acq_rel_fence_both .thread

/-- `memory_order::seq_cst`: the operation is a sequentially consistent
acquire and release fence: an acquire fence, a release fence and a
`memory_order::seq_cst` operation, which takes part in the single total
order `S` of [atomics.order]/4. -/
theorem atomic_thread_fence_seq_cst :
    (atomic_thread_fence .seq_cst).isAcquireFence = true ∧
    (atomic_thread_fence .seq_cst).isReleaseFence = true ∧
    (atomic_thread_fence .seq_cst).isSeqCstOp = true := by
  simp [Action.isAcquireFence, Action.isReleaseFence, Action.isSeqCstOp, MemoryOrder.isSeqCst,
    FenceEffect.isAcquire, FenceEffect.isRelease, fenceEffect, atomic_thread_fence]

/-- A fence that is not a sequentially consistent operation is not a `seq_cst`
fence: only `order == memory_order::seq_cst` gives a fence in `S`. -/
theorem atomic_thread_fence_isSeqCst_iff (order : MemoryOrder) :
    (atomic_thread_fence order).isSeqCstOp = true ↔ order = .seq_cst := by
  cases order <;> simp [Action.isSeqCstOp, atomic_thread_fence, MemoryOrder.isSeqCst]

/-- For every order the operation is a fence. -/
theorem atomic_thread_fence_isFence (order : MemoryOrder) : (atomic_thread_fence order).isFence = true := by
  simp [Action.isFence, atomic_thread_fence]

/-! ## [atomics.fences]/7–9: `atomic_signal_fence` -/

/-- `extern "C" constexpr void atomic_signal_fence(memory_order order) noexcept;`
([atomics.fences]/7): the fence it performs in an execution. -/
def atomic_signal_fence (order : MemoryOrder) : Action := .fence order .signal

/-- It is declared `extern "C"`. -/
def atomic_signal_fence_linkage : Linkage := .external

/-- It is `noexcept`. -/
def atomic_signal_fence_isNoexcept : Bool := true

/-- *Effects* ([atomics.fences]/8): equivalent to `atomic_thread_fence(order)`
except that the resulting ordering constraints are established only between a
thread and a signal handler executed in the same thread. The fence itself
has the same effect: whether it is an acquire fence or a release fence
depends only on `order`. -/
theorem atomic_signal_fence_effect (order : MemoryOrder) :
    (atomic_signal_fence order).fenceEffect? = (atomic_thread_fence order).fenceEffect? := rfl

theorem atomic_signal_fence_isAcquireFence (order : MemoryOrder) :
    (atomic_signal_fence order).isAcquireFence = order.performsAcquire := by
  cases order <;> simp [Action.isAcquireFence, MemoryOrder.performsAcquire, FenceEffect.isAcquire, fenceEffect, atomic_signal_fence]

theorem atomic_signal_fence_isReleaseFence (order : MemoryOrder) :
    (atomic_signal_fence order).isReleaseFence = order.performsRelease := by
  cases order <;> simp [Action.isReleaseFence, MemoryOrder.performsRelease, FenceEffect.isRelease, fenceEffect, atomic_signal_fence]

/-- [atomics.fences]/8: a signal fence's ordering constraints hold only
between a thread and a signal handler executed in the same thread: a
synchronizes-with edge through a signal fence requires the two fences to be
in the same thread. -/
theorem atomic_signal_fence_scope {E : Type} (ex : Exec E) (A B : E) (order : MemoryOrder)
    (hA : ex.action A = atomic_signal_fence order) : ex.fenceScope A B → ex.thread A = ex.thread B := by
  intro h
  exact h.1 (by simp [Exec.isSignalFence, hA, atomic_signal_fence, Action.isSignalFence])

/-- Every synchronizes-with edge through signal fences is an edge through the
equivalent thread fences: replacing each signal fence by the thread fence of
the same order only adds edges ([atomics.fences]/8). -/
theorem SynchronizesWith.signal_to_thread {E : Type} [DecidableEq E] (ex : Exec E) {A B : E}
    (h : SynchronizesWith ex A B) : SynchronizesWith ex.promoteSignalFences A B :=
  SynchronizesWith.promoteSignalFences ex h

/-- In the promoted execution no fence is a signal fence, so its fence rules
apply without the same-thread restriction. -/
theorem promoteSignalFences_no_signal_fences {E : Type} [DecidableEq E] (ex : Exec E) (e : E) :
    (ex.promoteSignalFences.action e).isSignalFence = false := by
  rw [show (ex.promoteSignalFences.action e).isSignalFence = ex.promoteSignalFences.isSignalFence e from rfl]
  exact ex.promoteSignalFences_isSignalFence e

/-- [atomics.fences]/9 (note): a signal fence can be used to specify the order
in which actions performed by the thread become visible to the signal
handler; compiler reorderings are inhibited as with `atomic_thread_fence`, but
no hardware fence instructions are emitted. This is a note about
implementations; the model records it as the absence of any effect on
evaluations other than through the synchronization rules. -/
theorem atomic_signal_fence_only_synchronizes {E : Type} (ex : Exec E) (e : E)
    (order : MemoryOrder) (h : ex.action e = atomic_signal_fence order) :
    ¬ ex.modifies e ∧ ¬ ex.isAtomicOp e := by
  simp [Exec.modifies, Exec.isAtomicOp, h, atomic_signal_fence, Action.modifies, Action.isAtomicOp]

/-! ## [atomics.fences]/2–4: the fence rules for the library fences -/

/-- [atomics.fences]/2 for the library fences: a thread fence with a release
order, `A`, synchronizes with a thread fence with an acquire order, `B`, when
atomic operations `X` and `Y` on an object `M` exist with `A` sequenced before
`X`, `X` modifying `M`, `Y` (not a modify-write operation) sequenced before
`B` and reading the value written by `X` or by a side effect in the
hypothetical release sequence of `X`. -/
theorem SynchronizesWith.threadFences {E : Type} [DecidableEq E] (ex : Exec E) {A B X Y : E}
    {M : ObjectId} {oA oB : MemoryOrder} (hA : ex.action A = atomic_thread_fence oA)
    (hB : ex.action B = atomic_thread_fence oB) (hr : oA.performsRelease = true)
    (ha : oB.performsAcquire = true) (hsb₁ : ex.sb A X) (hm : ex.modifies X) (hM : ex.obj X = M)
    (hY : ex.isAtomicOp Y) (hnmw : ex.isModifyWrite Y = false) (hMY : ex.obj Y = M)
    (hsb₂ : ex.sb Y B)
    (hread : ex.ReadsValueFromSeq Y X (releaseSequence ex.isRMW X (ex.modOrder M))) :
    SynchronizesWith ex A B := by
  refine SynchronizesWith.fenceFence ?_ ?_ ⟨fun h => absurd h (by simp [Exec.isSignalFence, hA, atomic_thread_fence, Action.isSignalFence]),
    fun h => absurd h (by simp [Exec.isSignalFence, hB, atomic_thread_fence, Action.isSignalFence])⟩ hsb₁ hm hM hY hnmw hMY hsb₂ hread
  · rw [show ex.isReleaseFence A = (ex.action A).isReleaseFence from rfl, hA, atomic_thread_fence_isReleaseFence]
    exact hr
  · rw [show ex.isAcquireFence B = (ex.action B).isAcquireFence from rfl, hB, atomic_thread_fence_isAcquireFence]
    exact ha

/-- [atomics.fences]/3 for the library fences: a thread fence with a release
order, `A`, synchronizes with an atomic operation `B` performing an acquire
operation on `M` when an atomic operation `X` exists with `A` sequenced before
`X`, `X` modifying `M`, and `B` reading the value written by `X` or by a side
effect in the hypothetical release sequence of `X`. -/
theorem SynchronizesWith.threadFenceOp {E : Type} [DecidableEq E] (ex : Exec E) {A B X : E}
    {M : ObjectId} {oA : MemoryOrder} (hA : ex.action A = atomic_thread_fence oA)
    (hr : oA.performsRelease = true) (ha : ex.performsAcquire B) (hB : ex.obj B = M)
    (hsb : ex.sb A X) (hm : ex.modifies X) (hM : ex.obj X = M)
    (hread : ex.ReadsValueFromSeq B X (releaseSequence ex.isRMW X (ex.modOrder M))) :
    SynchronizesWith ex A B := by
  refine SynchronizesWith.fenceOp ?_ ha hB hsb hm hM hread
  rw [show ex.isReleaseFence A = (ex.action A).isReleaseFence from rfl, hA, atomic_thread_fence_isReleaseFence]
  exact hr

/-- [atomics.fences]/4 for the library fences: an atomic operation `A` that
performs a release operation on `M` synchronizes with a thread fence `B` with
an acquire order when an atomic operation `X` on `M` is sequenced before `B`
and reads the value written by `A` or by a side effect in the release
sequence headed by `A`. -/
theorem SynchronizesWith.opThreadFence {E : Type} [DecidableEq E] (ex : Exec E) {A B X : E}
    {M : ObjectId} {oB : MemoryOrder} (hB : ex.action B = atomic_thread_fence oB)
    (hr : ex.performsRelease A) (hA : ex.obj A = M) (ha : oB.performsAcquire = true)
    (hX : ex.isAtomicOp X) (hMX : ex.obj X = M) (hsb : ex.sb X B)
    (hread : ex.ReadsValueFromSeq X A (releaseSequence ex.isRMW A (ex.modOrder M))) :
    SynchronizesWith ex A B := by
  refine SynchronizesWith.opFence hr hA ?_ hX hMX hsb hread
  rw [show ex.isAcquireFence B = (ex.action B).isAcquireFence from rfl, hB, atomic_thread_fence_isAcquireFence]
  exact ha

/-- No fence rule applies to relaxed fences: `atomic_thread_fence(relaxed)`
has no effects ([atomics.fences]/6). -/
theorem SynchronizesWith.no_relaxed_thread_fence {E : Type} [DecidableEq E] (ex : Exec E) {A B : E}
    (hA : ex.action A = atomic_thread_fence .relaxed) (hB : ex.action B = atomic_thread_fence .relaxed)
    (hother : ∀ a b, ex.swOther a b → a ≠ A ∧ b ≠ B) : ¬ SynchronizesWith ex A B :=
  SynchronizesWith.no_relaxed_fence_rule (ex := ex) hA hB hother

/-! ## A check of the model: a release fence, a store, a load, an acquire fence -/

/-- An execution with evaluations `0` (release fence), `1` (store of `M`),
`2` (load of `M`), `3` (acquire fence), in which `0` is sequenced before `1`
and `2` is sequenced before `3`, and the load reads the store. -/
def fenceExample : Exec Nat where
  obj := fun _ => 0
  action := fun e => [atomic_thread_fence .release, .store .relaxed, .load .relaxed,
    atomic_thread_fence .acquire, .other].getD e .other
  thread := fun e => if e < 2 then 0 else 1
  sb := fun a b => (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)
  modOrder := fun _ => [1]
  readsFrom := fun e => if e = 2 then some 1 else none
  swOther := fun _ _ => False

/-- The store `1` modifies `M` and the load `2` reads its value. -/
theorem fenceExample_store : fenceExample.modifies 1 = true ∧ fenceExample.obj 1 = 0 := by
  simp [fenceExample, Exec.modifies, Action.modifies]

theorem fenceExample_load : fenceExample.isAtomicOp 2 = true ∧ fenceExample.isModifyWrite 2 = false ∧
    fenceExample.obj 2 = 0 ∧ fenceExample.ReadsValueFrom 2 1 := by
  simp [fenceExample, Exec.isAtomicOp, Exec.isModifyWrite, Exec.ReadsValueFrom, Action.isAtomicOp, Action.isModifyWrite]

/-- In this execution the release fence `0` synchronizes with the acquire
fence `3` ([atomics.fences]/2), although in different threads. -/
example : SynchronizesWith fenceExample 0 3 := by
  refine SynchronizesWith.threadFences fenceExample rfl rfl rfl rfl (Or.inl ⟨rfl, rfl⟩)
    fenceExample_store.1 fenceExample_store.2 fenceExample_load.1 fenceExample_load.2.1
    fenceExample_load.2.2.1 (Or.inr ⟨rfl, rfl⟩) (Or.inl fenceExample_load.2.2.2)

/-- Hence the release fence happens before the acquire fence. -/
example : HappensBefore fenceExample 0 3 := SynchronizesWith.happensBefore fenceExample (by
  refine SynchronizesWith.threadFences fenceExample rfl rfl rfl rfl (Or.inl ⟨rfl, rfl⟩)
    fenceExample_store.1 fenceExample_store.2 fenceExample_load.1 fenceExample_load.2.1
    fenceExample_load.2.2.1 (Or.inr ⟨rfl, rfl⟩) (Or.inl fenceExample_load.2.2.2))

/-- The same execution with two relaxed fences instead. -/
def fenceExampleRelaxed : Exec Nat :=
  { fenceExample with action := fun e => [atomic_thread_fence .relaxed, .store .relaxed, .load .relaxed,
      atomic_thread_fence .relaxed, .other].getD e .other }

/-- Two relaxed fences in the same situation synchronize with nothing: a
relaxed fence has no effects ([atomics.fences]/6). -/
example : ¬ SynchronizesWith fenceExampleRelaxed 0 3 := by
  refine SynchronizesWith.no_relaxed_thread_fence (ex := fenceExampleRelaxed) rfl rfl ?_
  intro a b h; exact absurd h (by simp [fenceExampleRelaxed, fenceExample])

end CppStd.Threads.Part04
