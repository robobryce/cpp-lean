import CppStd.Core

/-!
# [atomics.order] Order and consistency

`memory_order`, release sequences, "coherence-ordered before", the single
total order `S` on `memory_order::seq_cst` operations, read-modify-write
reads, atomic modify-write operations and the out-of-thin-air recommendation.

Relations owned by [intro.races] and [intro.multithread] (happens before,
strongly happens before, the modification order, reads-from) are fields of
`CppStd.Threads.Part02.AtomicModel`, the execution model this subclause is
parametrized over.
-/

namespace CppStd.Threads.Part02

/-! ## The enumeration `memory_order` -/

/-- [atomics.order]: `enum class memory_order : unspecified { relaxed = 0,
acquire = 2, release = 3, acq_rel = 4, seq_cst = 5 }`. -/
inductive MemoryOrder where
  | relaxed | acquire | release | acqRel | seqCst
  deriving Repr, DecidableEq, Inhabited

/-- The enumerator values. -/
def MemoryOrder.toNat : MemoryOrder → Nat
  | .relaxed => 0 | .acquire => 2 | .release => 3 | .acqRel => 4 | .seqCst => 5

#guard MemoryOrder.relaxed.toNat = 0
#guard MemoryOrder.acquire.toNat = 2
#guard MemoryOrder.release.toNat = 3
#guard MemoryOrder.acqRel.toNat = 4
#guard MemoryOrder.seqCst.toNat = 5
#guard (List.map MemoryOrder.toNat [MemoryOrder.relaxed, .acquire, .release, .acqRel, .seqCst]).eraseDups.length = 5

/-- [atomics.order]/1: a store operation with this order performs a release
operation on the affected memory location (`release`, `acq_rel`, `seq_cst`). -/
def MemoryOrder.storeReleases : MemoryOrder → Bool
  | .release | .acqRel | .seqCst => true
  | _ => false

/-- [atomics.order]/1: a load operation with this order performs an acquire
operation on the affected memory location (`acquire`, `acq_rel`, `seq_cst`). -/
def MemoryOrder.loadAcquires : MemoryOrder → Bool
  | .acquire | .acqRel | .seqCst => true
  | _ => false

/-- Whether an operation with this order is a synchronization operation
([intro.races]): it performs a release (as a store) or an acquire (as a load). -/
def MemoryOrder.ordersMemory (m : MemoryOrder) : Bool := m.storeReleases || m.loadAcquires

/-- [atomics.order]/1: `relaxed`: no operation orders memory. -/
theorem MemoryOrder.relaxed_orders_nothing : MemoryOrder.relaxed.ordersMemory = false := rfl

/-- Every other order orders memory. -/
theorem MemoryOrder.ordersMemory_of_ne {m : MemoryOrder} (h : m ≠ .relaxed) : m.ordersMemory = true := by
  cases m with
  | relaxed => exact absurd rfl h
  | _ => rfl

/-- The orders that are valid for a store: `relaxed`, `release`, `seq_cst`
([atomics.ref.ops] `store`, [atomics.types.operations]). -/
def MemoryOrder.isStoreOrder : MemoryOrder → Bool
  | .relaxed | .release | .seqCst => true
  | _ => false

/-- The orders that are valid for a load: `relaxed`, `acquire`, `seq_cst`. -/
def MemoryOrder.isLoadOrder : MemoryOrder → Bool
  | .relaxed | .acquire | .seqCst => true
  | _ => false

/-- A store order performs a release operation unless it is `relaxed`. -/
theorem MemoryOrder.storeReleases_of_storeOrder {m : MemoryOrder} (h : m.isStoreOrder = true)
    (hne : m ≠ .relaxed) : m.storeReleases = true := by
  cases m with
  | relaxed => exact absurd rfl hne
  | release | seqCst => rfl
  | acquire | acqRel => exact Bool.noConfusion h

/-- A load order performs an acquire operation unless it is `relaxed`. -/
theorem MemoryOrder.loadAcquires_of_loadOrder {m : MemoryOrder} (h : m.isLoadOrder = true)
    (hne : m ≠ .relaxed) : m.loadAcquires = true := by
  cases m with
  | relaxed => exact absurd rfl hne
  | acquire | seqCst => rfl
  | release | acqRel => exact Bool.noConfusion h

/-- The failure order derived from a single `memory_order` argument of
`compare_exchange` ([atomics.ref.ops]): `acq_rel` becomes `acquire`, `release`
becomes `relaxed`, everything else is unchanged. -/
def MemoryOrder.failureOrderOf : MemoryOrder → MemoryOrder
  | .acqRel => .acquire
  | .release => .relaxed
  | m => m

/-- The derived failure order is a load order. -/
theorem MemoryOrder.failureOrderOf_isLoadOrder (m : MemoryOrder) : (m.failureOrderOf).isLoadOrder = true := by
  cases m <;> rfl

/-- A derived failure order is neither `release` nor `acq_rel`: it never
performs a release without an acquire. -/
theorem MemoryOrder.failureOrderOf_ne (m : MemoryOrder) :
    m.failureOrderOf ≠ .release ∧ m.failureOrderOf ≠ .acqRel := by
  cases m <;> exact ⟨fun h => MemoryOrder.noConfusion h, fun h => MemoryOrder.noConfusion h⟩

/-- The derived failure order of an order that is neither `acq_rel` nor
`release` is the order itself. -/
theorem MemoryOrder.failureOrderOf_eq (m : MemoryOrder) (h : m ≠ .acqRel ∧ m ≠ .release) :
    m.failureOrderOf = m := by
  cases m with
  | acqRel => exact absurd rfl h.1
  | release => exact absurd rfl h.2
  | _ => rfl

#guard MemoryOrder.acqRel.failureOrderOf = MemoryOrder.acquire
#guard MemoryOrder.release.failureOrderOf = MemoryOrder.relaxed
#guard MemoryOrder.seqCst.failureOrderOf = MemoryOrder.seqCst

/-! ## The execution model -/

/-- An execution of atomic operations, sufficient to state the rules of
[atomics.order], [atomics.wait] and [atomics.ref.generic.general]. The
relations owned by [intro.races] are fields. -/
structure AtomicModel where
  /-- Atomic objects. -/
  Obj : Type
  /-- Operations (evaluations) of the program. -/
  Op : Type
  /-- The atomic object an operation accesses; `none` for an operation without
  an associated memory location (a fence). -/
  objOf : Op → Option Obj
  /-- Atomic operations ([intro.races]). -/
  isAtomic : Op → Prop
  /-- Fences ([atomics.fences]): synchronization operations without an
  associated memory location. -/
  isFence : Op → Prop
  /-- Memory order of an atomic operation or fence. -/
  orderOf : Op → MemoryOrder
  /-- Side effects on atomic objects: stores and read-modify-writes
  ([intro.races]). -/
  isSideEffect : Op → Prop
  /-- Atomic read-modify-write operations ([intro.races]). -/
  isRMW : Op → Prop
  /-- "A reads the value stored by B". -/
  readsFrom : Op → Op → Prop
  /-- The modification order of `M` ([intro.races]): a total order of the side
  effects on `M`. -/
  modBefore : Obj → Op → Op → Prop
  /-- A modification precedes itself never. -/
  modBefore_irrefl : ∀ M a, ¬ modBefore M a a
  /-- The modification order is transitive. -/
  modBefore_trans : ∀ M a b c, modBefore M a b → modBefore M b c → modBefore M a c
  /-- The modification order is total on distinct side effects on `M`. -/
  modBefore_total : ∀ M a b, isSideEffect a → isSideEffect b → objOf a = some M →
    objOf b = some M → a ≠ b → modBefore M a b ∨ modBefore M b a
  /-- Only side effects on `M` are ordered by the modification order of `M`. -/
  modBefore_objs : ∀ M a b, modBefore M a b →
    isSideEffect a ∧ isSideEffect b ∧ objOf a = some M ∧ objOf b = some M
  /-- Every read-modify-write operation is a side effect on its object. -/
  isRMW_sideEffect : ∀ a, isRMW a → isSideEffect a
  /-- A read reads the value stored by a side effect on the same object. -/
  readsFrom_sideEffect : ∀ a b, readsFrom a b → isSideEffect b ∧ objOf a = objOf b
  /-- An atomic read-modify-write operation reads the value stored by some
  side effect. -/
  rmw_reads : ∀ a, isRMW a → ∃ x, readsFrom a x
  /-- Atomic operations with an object are accesses to that object. -/
  atomic_obj : ∀ a, isAtomic a → objOf a ≠ none
  /-- Fences are not accesses to an object. -/
  fence_noObj : ∀ a, isFence a → objOf a = none
  /-- Happens before ([intro.races]). -/
  happensBefore : Op → Op → Prop
  /-- Strongly happens before ([intro.races]). -/
  stronglyHappensBefore : Op → Op → Prop
  /-- Atomic modify-write operations ([atomics.order]/10): read-modify-writes
  with the weaker synchronization requirements of [atomics.fences]. -/
  isModifyWrite : Op → Prop
  /-- [atomics.wait]/4: a waiting operation `w` has blocked after observing the
  result of the side effect `X`. -/
  unblocks : Op → Op → Prop
  blocksAfter : Op → Op → Prop
  /-- An operation may block ([intro.progress]). -/
  mayBlock : Op → Prop

variable {E : AtomicModel}

/-- The operations that are `memory_order::seq_cst` operations ([atomics.order]/4). -/
def AtomicModel.isSeqCst (E : AtomicModel) (a : E.Op) : Prop := E.isAtomic a ∧ E.orderOf a = .seqCst

/-- A store operation performs a release operation on the memory location
([atomics.order]/1): an atomic access whose order includes a release. -/
def AtomicModel.performsRelease (E : AtomicModel) (a : E.Op) : Prop :=
  E.isAtomic a ∧ E.isSideEffect a ∧ (E.orderOf a).storeReleases = true

/-- A load operation performs an acquire operation on the memory location
([atomics.order]/1). -/
def AtomicModel.performsAcquire (E : AtomicModel) (a : E.Op) : Prop :=
  E.isAtomic a ∧ ¬ E.isSideEffect a ∧ (E.orderOf a).loadAcquires = true

/-- `X` immediately precedes `Y` in the modification order of `M`: `X` precedes
`Y` and nothing lies between them. -/
def AtomicModel.immediatelyPrecedes (E : AtomicModel) (M : E.Obj) (X Y : E.Op) : Prop :=
  E.modBefore M X Y ∧ ¬ ∃ Z, E.modBefore M X Z ∧ E.modBefore M Z Y

/-- If `X` immediately precedes `Y` and `Z` precedes `Y` then `X` precedes `Z`
or `X = Z`: nothing is strictly between. -/
theorem AtomicModel.immediatelyPrecedes_split (E : AtomicModel) (M : E.Obj) (X Y Z : E.Op)
    (h : E.immediatelyPrecedes M X Y) (hz : E.modBefore M Z Y) :
    Z = X ∨ E.modBefore M Z X := by
  have hX := E.modBefore_objs M X Y h.1
  have hZ := E.modBefore_objs M Z Y hz
  by_cases hzx : Z = X
  · exact Or.inl hzx
  rcases E.modBefore_total M Z X hZ.1 hX.1 hZ.2.2.1 hX.2.2.1 hzx with
    hzx | hxz
  · exact Or.inr hzx
  · exact absurd ⟨Z, hxz, hz⟩ h.2

/-! ## [atomics.order]/2: synchronizes with -/

/-- [intro.races]: a release sequence headed by `A` on `M` is a maximal
contiguous sub-sequence of side effects in the modification order of `M`, where
the first operation is `A`, and every subsequent operation is an atomic
read-modify-write operation. -/
inductive AtomicModel.InReleaseSequence (E : AtomicModel) (M : E.Obj) : E.Op → E.Op → Prop where
  /-- The heading operation. -/
  | head (A : E.Op) : E.isSideEffect A → E.objOf A = some M → E.InReleaseSequence M A A
  /-- A read-modify-write immediately following a member of the sequence. -/
  | next (A X Y : E.Op) : E.InReleaseSequence M A X → E.immediatelyPrecedes M X Y →
      E.isRMW Y → E.InReleaseSequence M A Y

/-- The head of a release sequence is one of its members. -/
theorem AtomicModel.InReleaseSequence.head_mem (E : AtomicModel) (M : E.Obj) (A : E.Op)
    (h : E.isSideEffect A) (ho : E.objOf A = some M) : E.InReleaseSequence M A A :=
  .head A h ho

/-- Every member of a release sequence is a side effect on `M`. -/
theorem AtomicModel.InReleaseSequence_sideEffect (E : AtomicModel) (M : E.Obj) (A X : E.Op)
    (h : E.InReleaseSequence M A X) : E.isSideEffect X ∧ E.objOf X = some M := by
  induction h with
  | head hs ho => exact ⟨hs, ho⟩
  | next X Y hrec him hr => exact ⟨(E.modBefore_objs M X Y him.1).2.1, (E.modBefore_objs M X Y him.1).2.2.2⟩

/-- Every member after the head is a read-modify-write, and the sequence is
contiguous in the modification order. -/
theorem AtomicModel.InReleaseSequence_rmw_after_head (E : AtomicModel) (M : E.Obj) (A X : E.Op)
    (h : E.InReleaseSequence M A X) (hne : X ≠ A) : E.isRMW X := by
  induction h with
  | head => exact absurd rfl hne
  | next X Y hrec him hr => exact hr

/-- [atomics.order]/2: an atomic operation `A` that performs a release
operation on `M` synchronizes with an atomic operation `B` that performs an
acquire operation on `M` and takes its value from any side effect in the
release sequence headed by `A`. -/
def AtomicModel.synchronizesWithAtomic (E : AtomicModel) (A B : E.Op) : Prop :=
  E.performsRelease A ∧ E.performsAcquire B ∧ E.objOf A = E.objOf B ∧ E.objOf A ≠ none ∧
    ∃ M, E.objOf A = some M ∧ ∃ X, E.InReleaseSequence M A X ∧ E.readsFrom B X

/-- If `A` synchronizes with `B` then `B` reads a value stored by a side
effect in the release sequence headed by `A`. -/
theorem AtomicModel.synchronizesWithAtomic_reads (E : AtomicModel) (A B : E.Op)
    (h : E.synchronizesWithAtomic A B) :
    ∃ M X, E.objOf A = some M ∧ E.objOf B = some M ∧ E.isSideEffect X ∧
      E.InReleaseSequence M A X ∧ E.readsFrom B X := by
  rcases h with ⟨hrel, hacq, hobj, hne, M, ho, X, hX, hr⟩
  refine ⟨M, X, ho, ?_, (E.InReleaseSequence_sideEffect M A X hX).1, hX, hr⟩
  rw [← hobj]
  exact ho

/-- `A` synchronizes with `B` only if `B` takes its value from a side effect
on the same object as `A`. -/
theorem AtomicModel.synchronizesWithAtomic_sameObj (E : AtomicModel) (A B : E.Op)
    (h : E.synchronizesWithAtomic A B) (X : E.Op) (hr : E.readsFrom B X) :
    ∃ M, E.objOf A = some M ∧ E.objOf X = some M := by
  rcases h.2.2.2.2 with ⟨M, ho, _⟩
  refine ⟨M, ho, ?_⟩
  rw [← (E.readsFrom_sideEffect B X hr).2, ← h.2.2.1]
  exact ho

/-! ## [atomics.order]/3: coherence-ordered before -/

/-- [atomics.order]/3: an atomic operation `A` on `M` is *coherence-ordered
before* another atomic operation `B` on `M` if one of the following holds. -/
inductive AtomicModel.CoherenceOrderedBefore (E : AtomicModel) (M : E.Obj) : E.Op → E.Op → Prop where
  /-- `A` is a modification and `B` reads the value stored by `A`. -/
  | reads (A B : E.Op) : E.isSideEffect A → E.readsFrom B A →
      E.objOf A = some M → E.objOf B = some M → E.CoherenceOrderedBefore M A B
  /-- `A` precedes `B` in the modification order of `M`. -/
  | modOrder (A B : E.Op) : E.modBefore M A B → E.CoherenceOrderedBefore M A B
  /-- `A` and `B` are not the same atomic read-modify-write operation, and
  there exists an atomic modification `X` of `M` such that `A` reads the value
  stored by `X` and `X` precedes `B` in the modification order of `M`. -/
  | viaX (A B X : E.Op) : A ≠ B → E.readsFrom A X → E.modBefore M X B →
      E.CoherenceOrderedBefore M A B
  /-- There exists an atomic modification `X` of `M` such that `A` is
  coherence-ordered before `X` and `X` is coherence-ordered before `B`. -/
  | trans (A B X : E.Op) : E.CoherenceOrderedBefore M A X → E.CoherenceOrderedBefore M X B →
      E.CoherenceOrderedBefore M A B

/-- Coherence-ordered before is transitive. -/
theorem AtomicModel.CoherenceOrderedBefore_trans (E : AtomicModel) (M : E.Obj) (A B C : E.Op)
    (h₁ : E.CoherenceOrderedBefore M A B) (h₂ : E.CoherenceOrderedBefore M B C) :
    E.CoherenceOrderedBefore M A C := .trans A C B h₁ h₂

/-- If `A` precedes `B` in the modification order of `M` then `A` is
coherence-ordered before `B`. -/
theorem AtomicModel.CoherenceOrderedBefore_of_modBefore (E : AtomicModel) (M : E.Obj) (A B : E.Op)
    (h : E.modBefore M A B) : E.CoherenceOrderedBefore M A B := .modOrder A B h

/-- If `B` reads the value stored by a modification `A` of `M` then `A` is
coherence-ordered before `B`. -/
theorem AtomicModel.CoherenceOrderedBefore_of_readsFrom (E : AtomicModel) (M : E.Obj) (A B : E.Op)
    (hs : E.isSideEffect A) (hr : E.readsFrom B A) (hM : E.objOf A = some M) :
    E.CoherenceOrderedBefore M A B :=
  .reads A B hs hr hM (by rw [(E.readsFrom_sideEffect B A hr).2]; exact hM)

/-! ## [atomics.order]/4: the single total order `S` -/

/-- [atomics.order]/4: a single total order `S` on all `memory_order::seq_cst`
operations, including fences, satisfying the constraints of the paragraph. -/
structure AtomicModel.SeqCstOrder (E : AtomicModel) where
  /-- `A` precedes `B` in `S`. -/
  lt : E.Op → E.Op → Prop
  /-- `S` is a strict order. -/
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  /-- `S` is total on distinct `memory_order::seq_cst` operations. -/
  total : ∀ a b, E.isSeqCst a → E.isSeqCst b → a ≠ b → lt a b ∨ lt b a
  /-- If `A` and `B` are `memory_order::seq_cst` operations and `A` strongly
  happens before `B`, then `A` precedes `B` in `S`. -/
  strongly : ∀ A B, E.stronglyHappensBefore A B → E.isSeqCst A → E.isSeqCst B → lt A B
  /-- If `A` and `B` are both `memory_order::seq_cst` operations and `A` is
  coherence-ordered before `B` on `M`, then `A` precedes `B` in `S`. -/
  cob_both (M : E.Obj) : ∀ A B, E.CoherenceOrderedBefore M A B → E.isSeqCst A → E.isSeqCst B → lt A B
  /-- If `A` is a `memory_order::seq_cst` operation coherence-ordered before
  `B` and `B` happens before a `memory_order::seq_cst` fence `Y`, then `A`
  precedes `Y` in `S`. -/
  cob_fence_after (M : E.Obj) : ∀ A B Y, E.CoherenceOrderedBefore M A B → E.isSeqCst A →
      E.happensBefore B Y → E.isFence Y → E.isSeqCst Y → lt A Y
  /-- If a `memory_order::seq_cst` fence `X` happens before `A` and `B` is a
  `memory_order::seq_cst` operation, then `X` precedes `B` in `S`. -/
  cob_fence_before (M : E.Obj) : ∀ A B X, E.CoherenceOrderedBefore M A B → E.isFence X →
      E.isSeqCst X → E.happensBefore X A → E.isSeqCst B → lt X B
  /-- If a `memory_order::seq_cst` fence `X` happens before `A` and `B` happens
  before a `memory_order::seq_cst` fence `Y`, then `X` precedes `Y` in `S`. -/
  cob_fences (M : E.Obj) : ∀ A B X Y, E.CoherenceOrderedBefore M A B → E.isFence X →
      E.isSeqCst X → E.happensBefore X A → E.happensBefore B Y → E.isFence Y →
      E.isSeqCst Y → lt X Y

/-- [atomics.order]/4 (note): `S` is consistent with the modification order of
any atomic object `M`: among `memory_order::seq_cst` side effects on `M`,
modification order implies precedence in `S`. -/
theorem AtomicModel.SeqCstOrder.consistentWithModOrder {E : AtomicModel} (S : E.SeqCstOrder)
    (M : E.Obj) (A B : E.Op) (h : E.modBefore M A B) (ha : E.isSeqCst A) (hb : E.isSeqCst B) :
    S.lt A B :=
  S.cob_both M A B (.modOrder A B h) ha hb

/-- Two `memory_order::seq_cst` operations on the same object are not
coherence-ordered before each other in both directions: coherence-ordered
before is asymmetric on `memory_order::seq_cst` operations. -/
theorem AtomicModel.SeqCstOrder.cob_asymmetric {E : AtomicModel} (S : E.SeqCstOrder) (M : E.Obj)
    (A B : E.Op) (ha : E.isSeqCst A) (hb : E.isSeqCst B)
    (h₁ : E.CoherenceOrderedBefore M A B) (h₂ : E.CoherenceOrderedBefore M B A) : False :=
  S.irrefl A (S.trans A B A (S.cob_both M A B h₁ ha hb) (S.cob_both M B A h₂ hb ha))

/-- A `memory_order::seq_cst` operation is not coherence-ordered before
itself. -/
theorem AtomicModel.SeqCstOrder.cob_irrefl {E : AtomicModel} (S : E.SeqCstOrder) (M : E.Obj)
    (A : E.Op) (ha : E.isSeqCst A) : ¬ E.CoherenceOrderedBefore M A A :=
  fun h => S.cob_asymmetric M A A ha ha h h

/-- Two distinct `memory_order::seq_cst` modifications of `M` that are
coherence-ordered in one direction are not coherence-ordered in the other. -/
theorem AtomicModel.SeqCstOrder.total_of_cob {E : AtomicModel} (S : E.SeqCstOrder) (M : E.Obj)
    (A B : E.Op) (ha : E.isSeqCst A) (hb : E.isSeqCst B)
    (h₁ : E.CoherenceOrderedBefore M A B ∨ E.CoherenceOrderedBefore M B A) :
    S.lt A B ∨ S.lt B A := by
  rcases h₁ with h | h
  · exact Or.inl (S.cob_both M A B h ha hb)
  · exact Or.inr (S.cob_both M B A h hb ha)

/-! ## [atomics.order]/9: read-modify-write operations -/

/-- [atomics.order]/9: an atomic read-modify-write operation always reads the
value from the side effect that immediately precedes its own side effect in
the modification order. -/
def AtomicModel.rmwReadsImmediatePredecessor (E : AtomicModel) : Prop :=
  ∀ R, E.isRMW R → ∀ M, E.objOf R = some M →
    ∃ X, E.immediatelyPrecedes M X R ∧ E.readsFrom R X ∧ E.isSideEffect X

/-- Under that rule, the side effect read by a read-modify-write is
coherence-ordered before it, and precedes it in the modification order. -/
theorem AtomicModel.CoherenceOrderedBefore_of_rmw (E : AtomicModel)
    (hrule : E.rmwReadsImmediatePredecessor) (M : E.Obj) (R : E.Op) (hr : E.isRMW R)
    (ho : E.objOf R = some M) :
    ∃ X, E.readsFrom R X ∧ E.modBefore M X R ∧ E.CoherenceOrderedBefore M X R := by
  rcases hrule R hr M ho with ⟨X, hX, hread, hs⟩
  exact ⟨X, hread, hX.1, .reads X R hs hread (E.modBefore_objs M X R hX.1).2.2.1 ho⟩

/-- A read-modify-write operation is coherence-ordered after every side
effect that precedes it in the modification order of its object. -/
theorem AtomicModel.CoherenceOrderedBefore_rmw_after_modBefore (E : AtomicModel)
    (_hrule : E.rmwReadsImmediatePredecessor) (M : E.Obj) (R Y : E.Op) (_hr : E.isRMW R)
    (_ho : E.objOf R = some M) (hy : E.modBefore M Y R) : E.CoherenceOrderedBefore M Y R :=
  .modOrder Y R hy

/-- A read-modify-write operation on `M` is a side effect on `M`. -/
theorem AtomicModel.isRMW_obj (E : AtomicModel) (M : E.Obj) (R Y : E.Op)
    (h : E.modBefore M R Y) : E.objOf R = some M := (E.modBefore_objs M R Y h).2.2.1

/-- [atomics.order]/10: an *atomic modify-write operation*: an atomic
read-modify-write operation with weaker synchronization requirements as
specified in [atomics.fences]. -/
def AtomicModel.IsAtomicModifyWrite (E : AtomicModel) (a : E.Op) : Prop :=
  E.isRMW a ∧ E.isModifyWrite a

/-- Every atomic modify-write operation is a side effect. -/
theorem AtomicModel.IsAtomicModifyWrite_sideEffect (E : AtomicModel) (a : E.Op)
    (h : E.IsAtomicModifyWrite a) : E.isSideEffect a := E.isRMW_sideEffect a h.1

/-- Every atomic modify-write operation is atomic. -/
theorem AtomicModel.IsAtomicModifyWrite_isAtomic (E : AtomicModel) (isModifyWrite_atomic : ∀ a, E.isModifyWrite a → E.isAtomic a)
    (a : E.Op) (h : E.IsAtomicModifyWrite a) : E.isAtomic a := isModifyWrite_atomic a h.2

/-! ## [atomics.order]/8: out-of-thin-air values (recommended) -/

/-- Value-flow reachability: `a`'s value contributes, through a chain of
dependencies and reads, to `b`'s value. -/
inductive AtomicModel.Reaches (E : AtomicModel) (dep : E.Op → E.Op → Prop) : E.Op → E.Op → Prop where
  /-- Direct flow. -/
  | dep (a b : E.Op) : dep a b → E.Reaches dep a b
  /-- `b` is a load that reads the value stored by `a`. -/
  | read (a b : E.Op) : E.readsFrom b a → E.Reaches dep a b
  /-- Composition. -/
  | trans (a b c : E.Op) : E.Reaches dep a b → E.Reaches dep b c → E.Reaches dep a c

/-- An out-of-thin-air value: an operation whose value circularly depends on
its own computation. -/
def AtomicModel.OutOfThinAir (E : AtomicModel) (dep : E.Op → E.Op → Prop) (a : E.Op) : Prop :=
  E.Reaches dep a a

/-- [atomics.order]/8 (recommended): the implementation should ensure that no
"out-of-thin-air" values are computed that circularly depend on their own
computation. -/
def AtomicModel.NoOutOfThinAir (E : AtomicModel) (dep : E.Op → E.Op → Prop) : Prop :=
  ∀ a, ¬ E.OutOfThinAir dep a

/-- Reaches is transitive. -/
theorem AtomicModel.Reaches_trans (E : AtomicModel) (dep : E.Op → E.Op → Prop) (a b c : E.Op)
    (h₁ : E.Reaches dep a b) (h₂ : E.Reaches dep b c) : E.Reaches dep a c :=
  @AtomicModel.Reaches.trans E dep a b c h₁ h₂

/-- A cycle in the value-flow graph makes every operation on it
out-of-thin-air. -/
theorem AtomicModel.OutOfThinAir_of_cycle (E : AtomicModel) (dep : E.Op → E.Op → Prop) (a b : E.Op)
    (h₁ : E.Reaches dep a b) (h₂ : E.Reaches dep b a) : E.OutOfThinAir dep a :=
  E.Reaches_trans dep a b a h₁ h₂

/-- A sufficient condition: if a strict ranking increases along every dependency
and every read, no value can circularly depend on itself. -/
theorem AtomicModel.Reaches_ranking (E : AtomicModel) (dep : E.Op → E.Op → Prop)
    (rank : E.Op → Nat)
    (hdep : ∀ a b, dep a b → rank a < rank b)
    (hread : ∀ a b, E.readsFrom b a → rank a < rank b) :
    ∀ a b, E.Reaches dep a b → rank a < rank b := by
  intro a b h
  induction h with
  | dep a b hd => exact hdep a b hd
  | read a b hr' => exact hread a b hr'
  | trans a b c _ _ ih₁ ih₂ => omega

/-- A sufficient condition: if a strict ranking increases along every dependency
and every read, no value can circularly depend on itself. -/
theorem AtomicModel.NoOutOfThinAir_of_ranking (E : AtomicModel) (dep : E.Op → E.Op → Prop)
    (rank : E.Op → Nat)
    (hdep : ∀ a b, dep a b → rank a < rank b)
    (hread : ∀ a b, E.readsFrom b a → rank a < rank b) : E.NoOutOfThinAir dep := by
  intro a hota
  have := E.Reaches_ranking dep rank hdep hread a a hota
  omega

/-! ## The out-of-thin-air example -/

/-- The operations of the [atomics.order]/8 example: with `x` and `y` initially
zero, thread 1 does `r1 = y.load(relaxed); x.store(r1, relaxed)` and thread 2
does `r2 = x.load(relaxed); y.store(r2, relaxed)`. -/
inductive ExOp where
  /-- `y.load` in thread 1, into `r1`. -/
  | loadY1
  /-- `x.store(r1)` in thread 1. -/
  | storeX1
  /-- `x.load` in thread 2, into `r2`. -/
  | loadX2
  /-- `y.store(r2)` in thread 2. -/
  | storeY2
  deriving Repr, DecidableEq, Inhabited

/-- The value dependencies: each store stores the value previously loaded by
the same thread. -/
def exDep (a b : ExOp) : Prop := (a = .loadY1 ∧ b = .storeX1) ∨ (a = .loadX2 ∧ b = .storeY2)

instance (a b : ExOp) : Decidable (exDep a b) := by unfold exDep; infer_instance

/-- The reads-from relation in an execution of the example with observed
values `r1`, `r2`: a load that observes 42 (which is not the initial value)
must have read the other thread's store. -/
def exReadsFrom (r1 r2 : Int) (a b : ExOp) : Prop :=
  (r1 = 42 ∧ a = .loadY1 ∧ b = .storeY2) ∨ (r2 = 42 ∧ a = .loadX2 ∧ b = .storeX1)

/-- The value-flow graph of the example in an execution with observed
values `r1`, `r2`: a dependency edge or a read edge, closed under
composition. -/
inductive ExReaches (r1 r2 : Int) : ExOp → ExOp → Prop where
  /-- Direct dependency. -/
  | dep (a b : ExOp) : exDep a b → ExReaches r1 r2 a b
  /-- `a` is a store that the load `b` reads. -/
  | read (a b : ExOp) : exReadsFrom r1 r2 b a → ExReaches r1 r2 a b
  /-- Composition. -/
  | trans (a b c : ExOp) : ExReaches r1 r2 a b → ExReaches r1 r2 b c → ExReaches r1 r2 a c

/-- The discouraged outcome `r1 == r2 == 42`. -/
def otaExample_discouraged (r1 r2 : Int) : Prop := r1 = 42 ∧ r2 = 42

/-- The discouraged outcome makes the value of every operation in the example
circularly depend on its own computation: the store of 42 to `y` is only
possible if the store to `x` stores 42, which circularly depends on the store
to `y` storing 42. -/
theorem exReaches_self_of_42 {r1 r2 : Int} (h : otaExample_discouraged r1 r2) (a : ExOp) :
    ExReaches r1 r2 a a := by
  have hy : ExReaches r1 r2 .loadY1 .storeX1 :=
    @ExReaches.dep r1 r2 .loadY1 .storeX1 (Or.inl ⟨rfl, rfl⟩)
  have hx : ExReaches r1 r2 .loadX2 .storeY2 :=
    @ExReaches.dep r1 r2 .loadX2 .storeY2 (Or.inr ⟨rfl, rfl⟩)
  have h1 : ExReaches r1 r2 .storeX1 .loadX2 :=
    @ExReaches.read r1 r2 .storeX1 .loadX2 (Or.inr ⟨h.2, rfl, rfl⟩)
  have h2 : ExReaches r1 r2 .storeY2 .loadY1 :=
    @ExReaches.read r1 r2 .storeY2 .loadY1 (Or.inl ⟨h.1, rfl, rfl⟩)
  have t (p q s : ExOp) (h₁ : ExReaches r1 r2 p q) (h₂ : ExReaches r1 r2 q s) :
      ExReaches r1 r2 p s := @ExReaches.trans r1 r2 p q s h₁ h₂
  cases a with
  | loadY1 => exact t _ _ _ (t _ _ _ hy h1) (t _ _ _ hx h2)
  | storeX1 => exact t _ _ _ h1 (t _ _ _ (t _ _ _ hx h2) hy)
  | loadX2 => exact t _ _ _ (t _ _ _ hx h2) (t _ _ _ hy h1)
  | storeY2 => exact t _ _ _ h2 (t _ _ _ (t _ _ _ hy h1) hx)

/-- When both loads observe the initial value 0 no read edge exists: only the
two dependency edges remain. -/
theorem exReaches_of_zero {r1 r2 : Int} (h : r1 = 0 ∧ r2 = 0) (a b : ExOp)
    (hr : ExReaches r1 r2 a b) : exDep a b := by
  induction hr with
  | dep a b hd => exact hd
  | read a b hread =>
    rcases hread with ⟨h1, _, _⟩ | ⟨h2, _, _⟩
    · rw [h.1] at h1; exact absurd (eq_comm.mp h1) (by decide)
    · rw [h.2] at h2; exact absurd (eq_comm.mp h2) (by decide)
  | trans a b c _ _ ih₁ ih₂ =>
    exfalso
    rcases ih₁ with ⟨_, hb⟩ | ⟨_, hb⟩ <;> rcases ih₂ with ⟨hb2, _⟩ | ⟨hb2, _⟩ <;>
      rw [hb] at hb2 <;> exact absurd hb2 (by decide)

/-- No operation depends on itself. -/
theorem exDep_not_self (a : ExOp) : ¬ exDep a a := by
  cases a <;> decide

/-- Hence with both loads observing 0 no value is out-of-thin-air: no
operation flows into itself. -/
theorem exReaches_not_self_of_zero {r1 r2 : Int} (h : r1 = 0 ∧ r2 = 0) (a : ExOp) :
    ¬ ExReaches r1 r2 a a := fun hr => exDep_not_self a (exReaches_of_zero h a a hr)

/-- In the example the dependency edges never compose: a dependency goes from
a load to the store in the same thread. -/
example : ∀ a b c, exDep a b → exDep b c → False := by
  intro a b c
  cases a <;> cases b <;> cases c <;> decide

end CppStd.Threads.Part02
