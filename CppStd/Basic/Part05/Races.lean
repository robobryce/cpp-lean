import CppStd.Core
import CppStd.Basic.Part05.Execution
import CppStd.Basic.Part05.Multithread

/-! # [intro.races]: Data races -/

namespace CppStd.Basic.Part05

/-! ## Actions -/

/-- The kind of an evaluation with respect to memory. -/
inductive ActionKind where
  /-- A value computation using the value of an object. -/
  | valueComputation
  /-- A modification (a side effect that writes) of a memory location. -/
  | modification
  /-- Starting the lifetime of an object. -/
  | lifetimeStart
  /-- Ending the lifetime of an object. -/
  | lifetimeEnd
  deriving Repr, DecidableEq, Inhabited

/-- Synchronization classification of an evaluation ([intro.races]/3). -/
inductive SyncKind where
  /-- Not an atomic or synchronization operation. -/
  | plain
  /-- Relaxed atomic operation: not a synchronization operation. -/
  | relaxed
  /-- Acquire operation on memory locations. -/
  | acquire
  /-- Release operation on memory locations. -/
  | release
  /-- Acquire and release operation. -/
  | acquireRelease
  /-- Atomic read-modify-write operation. -/
  | rmw
  /-- Acquire fence (no associated memory location). -/
  | fenceAcquire
  /-- Release fence. -/
  | fenceRelease
  /-- Acquire and release fence. -/
  | fenceAcquireRelease
  deriving Repr, DecidableEq, Inhabited

/-- An action in the abstract machine: an evaluation that accesses memory,
performed by a thread, possibly as part of a signal handler invocation. -/
structure Action where
  kind : ActionKind
  /-- The memory location accessed; `none` for fences and operations without
  an associated memory location. -/
  loc : Option Loc
  /-- Synchronization classification; `plain` means not atomic. -/
  sync : SyncKind
  /-- The thread that performs the action. -/
  thread : Nat
  /-- The signal handler invocation performing the action, if any. -/
  handler : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-- Whether the action is atomic (an atomic operation). -/
def Action.atomic (a : Action) : Bool := a.sync != .plain

/-- Whether the action is a synchronization operation ([intro.races]/3):
acquire, release, or acquire-and-release operations and fences. -/
def Action.isSynchronization (a : Action) : Bool :=
  match a.sync with
  | .acquire | .release | .acquireRelease | .fenceAcquire | .fenceRelease | .fenceAcquireRelease => true
  | _ => false

/-- Whether the action is a fence: a synchronization operation without an
associated memory location. -/
def Action.isFence (a : Action) : Bool :=
  match a.sync with
  | .fenceAcquire | .fenceRelease | .fenceAcquireRelease => true
  | _ => false

/-- Whether the action is a relaxed atomic operation. -/
def Action.isRelaxed (a : Action) : Bool := a.sync == .relaxed

/-- Whether the action is an atomic read-modify-write operation. -/
def Action.isRmw (a : Action) : Bool := a.sync == .rmw

/-- Whether the action is sequentially consistent ([atomics.order]): here,
every atomic operation that is neither relaxed nor an acquire/release
operation. -/
def Action.isSeqCst (a : Action) : Bool :=
  a.sync == .rmw || (a.atomic && !a.isRelaxed && !a.isSynchronization)

/-- An action is a side effect ([intro.execution]/7): a modification, or the
start or end of the lifetime of an object. -/
def Action.isSideEffect (a : Action) : Bool := a.kind != .valueComputation

/-- [intro.races]/2: an action *modifies* a memory location or starts or ends
the lifetime of an object in a memory location. -/
def Action.isWrite (a : Action) : Bool := a.kind != .valueComputation

/-- [intro.races]/2: the action reads or modifies the memory location `l`. -/
def Action.accesses (a : Action) (l : Loc) : Prop := a.loc = some l

/-- Whether the action modifies (or starts or ends the lifetime of an object
in) the memory location `l`. -/
def Action.modifies (a : Action) (l : Loc) : Prop := a.isWrite = true ∧ a.accesses l

/-- Whether the action is a value computation of the object at `l`. -/
def Action.computesValueOf (a : Action) (l : Loc) : Prop := a.kind = .valueComputation ∧ a.accesses l

theorem Action.modifies.isWrite {a : Action} {l : Loc} (h : a.modifies l) : a.isWrite = true := h.1
theorem Action.modifies.accesses {a : Action} {l : Loc} (h : a.modifies l) : a.accesses l := h.2
theorem Action.computesValueOf.accesses {a : Action} {l : Loc} (h : a.computesValueOf l) :
    a.accesses l := h.2

/-! ## [intro.races]/1: values visible to a thread -/

/-- The value of an object visible to a thread `T` at a particular point is the
initial value of the object, a value assigned to the object by `T`, or a
value assigned to the object by another thread according to the rules below
(`visibleByRules`, the synchronizes-with and happens-before rules of this
subclause). -/
def VisibleValue (visibleByRules : Action → Prop) (initial : Loc → Nat)
    (stored : Action → Nat) (T : Nat) (l : Loc) (v : Nat) : Prop :=
  v = initial l ∨
    (∃ a, a.isWrite = true ∧ a.accesses l ∧ a.thread = T ∧ stored a = v) ∨
    (∃ a, a.isWrite = true ∧ a.accesses l ∧ a.thread ≠ T ∧ stored a = v ∧ visibleByRules a)

theorem visibleValue_initial (visibleByRules : Action → Prop) (initial : Loc → Nat)
    (stored : Action → Nat) (T : Nat) (l : Loc) :
    VisibleValue visibleByRules initial stored T l (initial l) :=
  Or.inl rfl

theorem visibleValue_own_write (visibleByRules : Action → Prop) (initial : Loc → Nat)
    (stored : Action → Nat) (a : Action) (hl : a.modifies l) :
    VisibleValue visibleByRules initial stored a.thread l (stored a) :=
  Or.inr (Or.inl ⟨a, hl.1, hl.2, rfl, rfl⟩)

/-! ## [intro.races]/2: conflicts -/

/-- Whether two memory locations overlap ([intro.memory]): the same location,
or a location nested in the other (members of the same object are distinct
locations; a union's members are the same location, which is modelled by
identity). -/
def overlaps (l l' : Loc) : Bool := l == l'

/-- [intro.races]/2: two expression evaluations *conflict* if one of them
modifies a memory location or starts or ends the lifetime of an object in a
memory location and the other one reads or modifies the same memory location
or starts or ends the lifetime of an object occupying storage that overlaps
with the memory location. -/
def conflict (a b : Action) : Prop :=
  a.isWrite ∧
    ∃ l, a.accesses l ∧
      (b.accesses l ∨ ∃ o, b.isWrite ∧ b.loc == some o ∧ overlaps l o)

theorem conflict_self (a : Action) (h : a.isWrite = true) (l : Loc) (hl : a.accesses l) : conflict a a :=
  ⟨h, l, hl, Or.inl hl⟩

/-- A modification can still conflict even if it does not alter the value of
any bits ([intro.races]/2 note): writing the stored value is a conflict. -/
theorem conflict_same_value (x : Loc) (t : Nat) (_v : Nat) :
    conflict ⟨.modification, some x, .plain, t, none⟩ ⟨.valueComputation, some x, .plain, t, none⟩ :=
  ⟨rfl, x, rfl, Or.inl rfl⟩

theorem conflict_symm_of_writes (a b : Action) (h : a.isWrite = true) (hb : b.isWrite = true)
    (l : Loc) (hl : a.accesses l) (hbl : b.accesses l) : conflict a b ∧ conflict b a :=
  ⟨⟨h, l, hl, Or.inl hbl⟩, ⟨hb, l, hbl, Or.inl hl⟩⟩

/-! ## [intro.races]/3: synchronization operations -/

/-- The classification of synchronization operations of the library: an
operation on one or more memory locations is an acquire, a release, or an
acquire and release operation; an operation without an associated memory
location is a fence (acquire, release, or both); there are also relaxed atomic
operations, which are not synchronization operations, and atomic
read-modify-write operations. -/
theorem isSynchronization_iff (a : Action) : a.isSynchronization ↔
    a.sync == .acquire ∨ a.sync == .release ∨ a.sync == .acquireRelease ∨ a.isFence := by
  rcases a with ⟨kind, loc, sync, thread, handler⟩
  cases sync <;> simp [Action.isSynchronization, Action.isFence]

/-- A fence is a synchronization operation without an associated memory
location. -/
theorem isFence_iff (a : Action) : a.isFence ↔
    a.sync == .fenceAcquire ∨ a.sync == .fenceRelease ∨ a.sync == .fenceAcquireRelease := by
  rcases a with ⟨kind, loc, sync, thread, handler⟩
  cases sync <;> simp [Action.isFence]

/-- A fence is a synchronization operation. -/
theorem isFence_isSynchronization (a : Action) : a.isFence → a.isSynchronization := by
  intro h
  rcases a with ⟨kind, loc, sync, thread, handler⟩
  have hf := (isFence_iff _).mp h
  simp only [beq_iff_eq] at hf
  rcases hf with rfl | rfl | rfl <;> rfl

/-- A synchronization operation with an associated memory location is an
acquire, a release, or an acquire and release operation. -/
theorem isSynchronization_with_location (a : Action) (h : a.isSynchronization) :
    a.sync == .acquire ∨ a.sync == .release ∨ a.sync == .acquireRelease ∨ a.isFence :=
  (isSynchronization_iff a).mp h

/-- A relaxed atomic operation is not a synchronization operation. -/
theorem relaxed_not_synchronization (a : Action) (h : a.isRelaxed) : ¬a.isSynchronization := by
  rcases a with ⟨kind, loc, sync, thread, handler⟩
  simp only [Action.isRelaxed, beq_iff_eq] at h
  subst h
  simp [Action.isSynchronization]

/-- A mutex ([thread.mutex]): its lock and unlock operations are acquire and
release operations on the locations comprising the mutex. -/
structure Mutex where
  /-- The locations comprising the mutex. -/
  locations : List Loc
  nonempty : locations ≠ []

/-- Locking a mutex: an acquire operation on the locations of the mutex. -/
def Mutex.lockAction (m : Mutex) (t : Nat) : Action :=
  ⟨.valueComputation, (m.locations.head m.nonempty), .acquire, t, none⟩

/-- Unlocking: a release operation on the same locations. -/
def Mutex.unlockAction (m : Mutex) (t : Nat) : Action :=
  ⟨.modification, (m.locations.head m.nonempty), .release, t, none⟩

/-- [intro.races]/3 note: a call that acquires a mutex performs an acquire
operation on the locations comprising the mutex; a call that releases the
same mutex performs a release operation on those same locations. -/
theorem Mutex.lock_acquire (m : Mutex) (t : Nat) : (m.lockAction t).isSynchronization := by
  simp [Mutex.lockAction, Action.isSynchronization]

theorem Mutex.unlock_release (m : Mutex) (t : Nat) : (m.unlockAction t).isSynchronization := by
  simp [Mutex.unlockAction, Action.isSynchronization]

theorem Mutex.lock_unlock_sameLocation (m : Mutex) (t t' : Nat) :
    (m.lockAction t).loc = (m.unlockAction t').loc := rfl

/- Informally, performing a release operation on `A` forces prior side effects
on other memory locations to become visible to other threads that later
perform an acquire operation on `A`: this is the content of
`HappensBefore.via_mutex` below. -/

/-! ## [intro.races]/4: modification order -/

/-- A strict total order on a set of actions. -/
structure StrictOrder (carrier : List Action) where
  lt : Action → Action → Prop
  irrefl : ∀ a, lt a a → False
  trans : ∀ a b c, lt a b → lt b c → lt a c
  connex : ∀ a ∈ carrier, ∀ b ∈ carrier, a ≠ b → lt a b ∨ lt b a

/-- The modifications of the atomic object at `l` in an execution. -/
def modificationsOf (acts : List Action) (l : Loc) : List Action :=
  acts.filter (fun a => a.isWrite && a.loc == some l)

/-- [intro.races]/4: all modifications to a particular atomic object `M` occur
in some particular total order, called the modification order of `M`; a
separate order for each atomic object ([intro.races]/4 note). -/
structure ModificationOrder (acts : List Action) (l : Loc) extends StrictOrder (modificationsOf acts l)

theorem mem_modificationsOf {acts : List Action} {l : Loc} {a : Action} :
    a ∈ modificationsOf acts l ↔ a ∈ acts ∧ a.isWrite = true ∧ a.accesses l := by
  simp [modificationsOf, Action.accesses]

/-- A modification (relaxed atomic store) of `l` by thread `t`. -/
def writeAction (l : Loc) (t : Nat) : Action := ⟨.modification, some l, .relaxed, t, none⟩

/-- A non-atomic modification of `l` by thread `t`. -/
def nonAtomicWrite (l : Loc) (t : Nat) : Action := ⟨.modification, some l, .plain, t, none⟩

theorem nonAtomicWrite_modifies (l : Loc) (t : Nat) : (nonAtomicWrite l t).modifies l := ⟨rfl, rfl⟩

theorem nonAtomicWrite_thread (l : Loc) (t : Nat) : (nonAtomicWrite l t).thread = t := rfl

theorem nonAtomicWrite_not_atomic (l : Loc) (t : Nat) : ¬ ((nonAtomicWrite l t).atomic = true) := by
  simp [nonAtomicWrite, Action.atomic]

/-- The modification order of a single location whose modifications, by
threads 0, 1 and 2, are ordered by thread. -/
def moExample : StrictOrder [writeAction (Loc.var 1) 0, writeAction (Loc.var 1) 1, writeAction (Loc.var 1) 2] where
  lt a b := a.thread < b.thread
  irrefl := by intro a; omega
  trans := by intro a b c; omega
  connex := by
    intro a ha b hb hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with (rfl | rfl | rfl) <;> rcases hb with (rfl | rfl | rfl) <;>
      simp [writeAction] at hab ⊢ <;> omega

/-- [intro.races]/4 note: there is a separate order for each atomic object;
there is no requirement that these can be combined into a single total order
for all objects: the orders of two objects `x` and `y` are independent strict
orders on their own modifications, and each may order the writes of two
threads either way. -/
def InconsistentOrders (ox : StrictOrder [writeAction (Loc.var 1) 0, writeAction (Loc.var 1) 1])
    (oy : StrictOrder [writeAction (Loc.var 2) 1, writeAction (Loc.var 2) 0]) : Prop :=
  ox.lt (writeAction (Loc.var 1) 0) (writeAction (Loc.var 1) 1) ∧
    oy.lt (writeAction (Loc.var 2) 1) (writeAction (Loc.var 2) 0)

/-- Example: thread 0's write of `x` precedes thread 1's write of `x`, while
thread 1's write of `y` precedes thread 0's write of `y`; no common total
order of all four writes is consistent with both orders, and none is
required. -/
theorem inconsistentOrdersExample : InconsistentOrders
    ⟨fun a b => a.thread < b.thread, fun _ h => Nat.lt_irrefl _ h, fun _ _ _ h₁ h₂ => Nat.lt_trans h₁ h₂,
      fun a ha b hb hab => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with (rfl | rfl) <;> rcases hb with (rfl | rfl) <;> simp [writeAction] at hab ⊢ <;> omega⟩
    ⟨fun a b => a.thread > b.thread, fun _ h => Nat.lt_irrefl _ h, fun _ _ _ h₁ h₂ => Nat.lt_trans h₂ h₁,
      fun a ha b hb hab => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with (rfl | rfl) <;> rcases hb with (rfl | rfl) <;> simp [writeAction] at hab ⊢ <;> omega⟩ :=
  ⟨by decide, by decide⟩

/-! ## [intro.races]/5: release sequence -/

/-- [intro.races]/5: a release sequence headed by a release operation `A` on
an atomic object `M` is a maximal contiguous sub-sequence of side effects in
the modification order of `M`, where the first operation is `A` and every
subsequent operation is an atomic read-modify-write operation. -/
structure ReleaseSequence (mo : List Action) where
  /-- The release operation heading the sequence. -/
  first : Action
  /-- The subsequent operations. -/
  rest : List Action
  headed : first.sync == .release ∧ first.loc.isSome
  /-- The sequence is contiguous in the modification order. -/
  contiguous : ∃ pre post, mo = pre ++ (first :: rest) ++ post
  /-- Every subsequent operation is an atomic read-modify-write operation. -/
  rmw_rest : ∀ x ∈ rest, x.isRmw

/-- A release operation alone heads a (one-element) release sequence. -/
def ReleaseSequence.singleton (A : Action) (h : A.sync == .release ∧ A.loc.isSome) :
    ReleaseSequence [A] where
  first := A
  rest := []
  headed := h
  contiguous := ⟨[], [], by simp⟩
  rmw_rest := by intro x hx; simp at hx

/-- Extending a release sequence by a read-modify-write operation on the same
object preserves its properties (maximality: the sequence extends until an
operation that is not a read-modify-write). -/
def ReleaseSequence.extend (r : ReleaseSequence mo) (x : Action) (hx : x.isRmw)
    (h : mo = pre ++ (r.first :: r.rest ++ [x]) ++ post) : ReleaseSequence mo where
  first := r.first
  rest := r.rest ++ [x]
  headed := r.headed
  contiguous := ⟨pre, post, h⟩
  rmw_rest := by
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact r.rmw_rest y hy
    · exact hx

/-! ## [intro.races]/6: synchronize with -/

/-- The reading of atomic loads and the library's synchronization cases. -/
structure Synchronization where
  /-- `readsFrom b a`: the value computation `b` takes its value from the
  side effect `a` ([intro.races]/16: an association of atomic loads with the
  modifications they observe). -/
  readsFrom : Action → Action → Prop
  /-- A load takes its value from one modification. -/
  read_single : ∀ b x y, readsFrom b x → readsFrom b y → x = y
  /-- Library-specified synchronization cases ([atomics.order], [thread]). -/
  library : Action → Action → Prop

/-- [intro.races]/6: certain library calls *synchronize with* other library
calls performed by another thread. -/
inductive SynchronizesWith (σ : Synchronization) : Action → Action → Prop where
  /-- An atomic store-release synchronizes with a load-acquire that takes its
  value from the store ([atomics.order]). -/
  | storeRelease_loadAcquire {a b : Action} (hr : σ.readsFrom b a) (ha : a.sync == .release)
      (hb : b.sync == .acquire) (h : a.thread ≠ b.thread) : SynchronizesWith σ a b
  /-- Each mutex acquisition reads the value written by the last mutex
  release; that release synchronizes with the acquisition ([thread.mutex]). -/
  | mutex {a b : Action} (hr : σ.readsFrom b a) (ha : a.sync == .release) (hb : b.sync == .acquire)
      (h : a.thread ≠ b.thread) : SynchronizesWith σ a b
  /-- Other cases specified by the library; each is defined through the
  value read by the synchronizing load. -/
  | other {a b : Action} (hr : σ.readsFrom b a) (h : σ.library a b) (ht : a.thread ≠ b.thread) :
      SynchronizesWith σ a b

theorem SynchronizesWith.different_threads {σ : Synchronization} {a b : Action}
    (h : SynchronizesWith σ a b) : a.thread ≠ b.thread := by
  cases h with
  | storeRelease_loadAcquire _ _ _ h => exact h
  | mutex _ _ _ h => exact h
  | other _ _ h => exact h

theorem SynchronizesWith.reads {σ : Synchronization} {a b : Action}
    (h : SynchronizesWith σ a b) : σ.readsFrom b a := by
  cases h with
  | storeRelease_loadAcquire hr _ _ _ => exact hr
  | mutex hr _ _ _ => exact hr
  | other hr _ _ => exact hr

/-- Except in the specified cases, reading a later value does not necessarily
ensure visibility ([intro.races]/6 note): a load that reads from a release
that is not one of the library's cases does not synchronize with it. -/
theorem no_synchronization_unless_specified {σ : Synchronization} {a b : Action}
    (_hr : σ.readsFrom b a) (hl : ¬ σ.library a b) (hrel : ¬ a.sync == .release ∨ ¬ b.sync == .acquire) :
    ¬ SynchronizesWith σ a b := by
  intro h
  cases h with
  | storeRelease_loadAcquire _ ha hb _ => rcases hrel with h | h; exact h ha; exact h hb
  | mutex _ ha hb _ => rcases hrel with h | h; exact h ha; exact h hb
  | other _ hl' _ => exact hl hl'

/-! ## [intro.races]/7: happens before -/

/-- Sequencing of actions in a program: sequenced-before relates only actions
of the same thread ([intro.execution]/8). -/
structure ActionSequencing (S : Sequencing Action) : Prop where
  same_thread : ∀ a b, S.seqBefore a b → a.thread = b.thread

theorem Sequencing.same_thread_of {S : Sequencing Action} (hs : ActionSequencing S) {a b : Action}
    (h : S.seqBefore a b) : a.thread = b.thread := hs.same_thread a b h

/-- [intro.races]/7: an evaluation `A` *happens before* an evaluation `B` if
`A` is sequenced before `B`, or `A` synchronizes with `B`, or `A` happens
before `X` and `X` happens before `B`. -/
inductive HappensBefore (S : Sequencing Action) (σ : Synchronization) : Action → Action → Prop where
  | seq {a b : Action} (h : S.seqBefore a b) : HappensBefore S σ a b
  | sync {a b : Action} (h : SynchronizesWith σ a b) : HappensBefore S σ a b
  | trans {a x b : Action} (h₁ : HappensBefore S σ a x) (h₂ : HappensBefore S σ x b) :
      HappensBefore S σ a b

theorem HappensBefore.trans' (S : Sequencing Action) (σ : Synchronization) {a b c : Action}
    (h₁ : HappensBefore S σ a b) (h₂ : HappensBefore S σ b c) : HappensBefore S σ a c :=
  .trans h₁ h₂

/-- Happens-before derivations indexed by a size bound, for strong induction. -/
inductive HappensBeforeS (S : Sequencing Action) (σ : Synchronization) : Nat → Action → Action → Prop where
  | seq {a b : Action} (h : S.seqBefore a b) : HappensBeforeS S σ 1 a b
  | sync {a b : Action} (h : SynchronizesWith σ a b) : HappensBeforeS S σ 1 a b
  | trans {m k : Nat} {a x b : Action} (h₁ : HappensBeforeS S σ m a x) (h₂ : HappensBeforeS S σ k x b) :
      HappensBeforeS S σ (m + k + 1) a b

/-- Strong induction on the natural numbers. -/
theorem Nat.strongRec' {P : Nat → Prop} (H : ∀ n, (∀ m, m < n → P m) → P n) :
    ∀ n, P n := by
  have aux : ∀ n m, m ≤ n → P m := by
    intro n
    induction n with
    | zero => intro m hm; exact H m (fun k hk => absurd hk (by omega))
    | succ n ih =>
        intro m hm
        exact H m (fun k hk => ih k (by omega))
  intro n
  exact aux n n (Nat.le_refl n)

theorem HappensBeforeS.pos {n : Nat} {a b : Action} (h : HappensBeforeS S σ n a b) : 0 < n := by
  cases h with
  | seq _ => decide
  | sync _ => decide
  | trans h₁ h₂ => simp

theorem HappensBefore.sized {a b : Action} (h : HappensBefore S σ a b) :
    ∃ n, HappensBeforeS S σ n a b := by
  induction h with
  | seq h => exact ⟨1, .seq h⟩
  | sync h => exact ⟨1, .sync h⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨m, hm⟩ := ih₁
    obtain ⟨k, hk⟩ := ih₂
    exact ⟨m + k + 1, .trans hm hk⟩

theorem HappensBeforeS.toHappensBefore {n : Nat} {a b : Action} (h : HappensBeforeS S σ n a b) :
    HappensBefore S σ a b := by
  cases h with
  | seq h => exact .seq h
  | sync h => exact .sync h
  | trans h₁ h₂ => exact .trans h₁.toHappensBefore h₂.toHappensBefore


/-- Sequencing stays within a thread. -/
theorem Sequencing.Seq_same_thread {S : Sequencing Action} (hs : ActionSequencing S)
    {a b : Action} (h : S.Seq a b) : a.thread = b.thread := by
  induction h with
  | refl => rfl
  | step _ hbc ih => rw [ih]; exact hs.same_thread _ _ hbc

/-- A chain of sequenced-before steps between distinct evaluations is a
happens-before step. -/
theorem HappensBefore.of_seq_ne {S : Sequencing Action} {σ : Synchronization} {a b : Action}
    (h : S.Seq a b) (hne : a ≠ b) : HappensBefore S σ a b := by
  induction h with
  | refl => exact absurd rfl hne
  | @step x y _ hbc ih =>
    by_cases hab : a = x
    · subst hab; exact HappensBefore.seq hbc
    · exact HappensBefore.trans (ih hab) (.seq hbc)

/-- Read-write coherence ([intro.races]/13) specialized: a load does not take
its value from a side effect that happens before it. -/
def ReadsNotFromHappenedBefore (S : Sequencing Action) (σ : Synchronization) : Prop :=
  ∀ b z, σ.readsFrom b z → ¬ HappensBefore S σ b z

/-- Core lemma: a happens-before derivation never runs against sequencing and
never closes a cycle, by strong induction on the size of the derivation. -/
theorem HappensBefore.acyclic_core (S : Sequencing Action) (σ : Synchronization)
    (hs : ActionSequencing S) (hr : ReadsNotFromHappenedBefore S σ) :
    ∀ n, (∀ a b (_h : HappensBeforeS S σ n a b),
        S.Seq b a → a ≠ b → False) ∧
      (∀ a (_h : HappensBeforeS S σ n a a), False) := by
  intro n
  induction n using Nat.strongRec' with
  | H n ih =>
    constructor
    · intro a b h hseq hne
      cases h with
      | seq h =>
        exact hne (Sequencing.Seq.antisymm S (Sequencing.Seq.single S h) hseq)
      | sync h =>
        exact SynchronizesWith.different_threads h (Sequencing.Seq_same_thread hs hseq).symm
      | @trans m k a x b h₁ h₂ =>
        have inner : ∀ k' x' (h₂ : HappensBeforeS S σ k' x' b) (m' : Nat),
            m' + k' ≤ m + k + 1 → HappensBeforeS S σ m' a x' → S.Seq b a → a ≠ b → False := by
          intro k'
          induction k' using Nat.strongRec' with
          | H k' ihk =>
            intro x' h₂ m' hle hax hseq' hne'
            have hk' : 0 < k' := h₂.pos
            cases h₂ with
            | seq hs₂ =>
              have hm' : m' < m + k + 1 := by omega
              by_cases hax' : a = x'
              · subst hax'; exact (ih m' hm').2 a hax
              · exact (ih m' hm').1 a x' hax
                  (Sequencing.Seq.trans S (Sequencing.Seq.single S hs₂) hseq') hax'
            | sync hsync =>
              exact hr _ _ hsync.reads
                (HappensBefore.trans (HappensBefore.of_seq_ne hseq' (Ne.symm hne')) hax.toHappensBefore)
            | @trans k₁ k₂ u y b' h₂₁ h₂₂ =>
              have hk₂ : 0 < k₂ := h₂₂.pos
              have hle' : (m' + k₁ + 1) + k₂ ≤ m + k + 1 := by omega
              exact ihk k₂ (by omega) y h₂₂ (m' + k₁ + 1) hle'
                (HappensBeforeS.trans hax h₂₁) hseq' hne'
        exact inner k x h₂ m (by omega) h₁ hseq hne
    · intro a h
      cases h with
      | seq h => exact S.asymmetric a a h h
      | sync h => exact SynchronizesWith.different_threads h rfl
      | @trans m k a x a' h₁ h₂ =>
        have inner : ∀ k' x' (h₂ : HappensBeforeS S σ k' x' a) (m' : Nat),
            m' + k' ≤ m + k + 1 → HappensBeforeS S σ m' a x' → False := by
          intro k'
          induction k' using Nat.strongRec' with
          | H k' ihk =>
            intro x' h₂ m' hle hax
            have hk' : 0 < k' := h₂.pos
            cases h₂ with
            | seq hs₂ =>
              have hm' : m' < m + k + 1 := by omega
              by_cases hax' : a = x'
              · subst hax'; exact (ih m' hm').2 a hax
              · exact (ih m' hm').1 a x' hax (Sequencing.Seq.single S hs₂) hax'
            | sync hsync => exact hr _ _ hsync.reads hax.toHappensBefore
            | @trans k₁ k₂ u y a'' h₂₁ h₂₂ =>
              have hk₂ : 0 < k₂ := h₂₂.pos
              have hle' : (m' + k₁ + 1) + k₂ ≤ m + k + 1 := by omega
              exact ihk k₂ (by omega) y h₂₂ (m' + k₁ + 1) hle' (HappensBeforeS.trans hax h₂₁)
        exact inner k x h₂ m (by omega) h₁
/-- A happens-before step cannot run against sequencing: if `B` is reachable
from `A` by sequencing (and `A ≠ B`), `B` does not happen before `A`. -/
theorem HappensBefore.vs_seq (S : Sequencing Action) (σ : Synchronization) (hs : ActionSequencing S)
    (hr : ReadsNotFromHappenedBefore S σ) {a b : Action} (h : HappensBefore S σ a b)
    (hseq : S.Seq b a) (hne : a ≠ b) : False := by
  obtain ⟨n, hn⟩ := h.sized
  exact (HappensBefore.acyclic_core S σ hs hr n).1 a b hn hseq hne

/-- An evaluation does not happen before itself ([intro.races]/7 note). -/
theorem HappensBefore.not_self (S : Sequencing Action) (σ : Synchronization) (hs : ActionSequencing S)
    (hr : ReadsNotFromHappenedBefore S σ) (a : Action) : ¬ HappensBefore S σ a a := by
  intro h
  obtain ⟨n, hn⟩ := h.sized
  exact (HappensBefore.acyclic_core S σ hs hr n).2 a hn

/-- Two evaluations cannot happen before each other. -/
theorem HappensBefore.antisymm (S : Sequencing Action) (σ : Synchronization) (hs : ActionSequencing S)
    (hr : ReadsNotFromHappenedBefore S σ) (a b : Action) (h : HappensBefore S σ a b) :
    ¬ HappensBefore S σ b a :=
  fun h' => HappensBefore.not_self S σ hs hr a (HappensBefore.trans h h')

/-- Without any synchronization, happens-before relates only evaluations of the
same thread. -/
theorem HappensBefore.same_thread_without_sync (S : Sequencing Action) (σ : Synchronization)
    (hs : ActionSequencing S) (hns : ∀ a b, ¬ SynchronizesWith σ a b) {a b : Action}
    (h : HappensBefore S σ a b) : a.thread = b.thread := by
  induction h with
  | seq h => exact hs.same_thread _ _ h
  | sync h => exact absurd h (hns _ _)
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-! ## [intro.races]/8: strongly happens before -/

/-- [intro.races]/8: `A` *strongly happens before* `D` if `A` is sequenced
before `D`; or `A` synchronizes with `D` and both are sequentially consistent
atomic operations; or there are `B`, `C` with `A` sequenced before `B`, `B`
happens before `C`, `C` sequenced before `D`; or there is `B` such that `A`
strongly happens before `B` and `B` strongly happens before `D`. -/
inductive StronglyHappensBefore (S : Sequencing Action) (σ : Synchronization) : Action → Action → Prop where
  | seq {a d : Action} (h : S.seqBefore a d) : StronglyHappensBefore S σ a d
  | sync {a d : Action} (h : SynchronizesWith σ a d) (ha : a.isSeqCst) (hd : d.isSeqCst) :
      StronglyHappensBefore S σ a d
  | via {a b c d : Action} (h₁ : S.seqBefore a b) (h₂ : HappensBefore S σ b c)
      (h₃ : S.seqBefore c d) : StronglyHappensBefore S σ a d
  | trans {a b d : Action} (h₁ : StronglyHappensBefore S σ a b) (h₂ : StronglyHappensBefore S σ b d) :
      StronglyHappensBefore S σ a d

/-- Strongly happens before implies happens before. -/
theorem StronglyHappensBefore.implies (S : Sequencing Action) (σ : Synchronization) {a d : Action}
    (h : StronglyHappensBefore S σ a d) : HappensBefore S σ a d := by
  induction h with
  | seq h => exact .seq h
  | sync h _ _ => exact .sync h
  | via h₁ h₂ h₃ => exact .trans (.seq h₁) (.trans h₂ (.seq h₃))
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- [intro.races]/17: two actions are *potentially concurrent* if they are
performed by different threads, or they are unsequenced, at least one is
performed by a signal handler, and they are not both performed by the same
signal handler invocation. -/
def PotentiallyConcurrent (S : Sequencing Action) (a b : Action) : Prop :=
  a.thread ≠ b.thread ∨
    (S.unsequenced a b ∧ (a.handler.isSome ∨ b.handler.isSome) ∧ a.handler ≠ b.handler)

theorem PotentiallyConcurrent.of_different_threads (S : Sequencing Action) {a b : Action}
    (h : a.thread ≠ b.thread) : PotentiallyConcurrent S a b := Or.inl h

theorem PotentiallyConcurrent.of_handlers (S : Sequencing Action) {a b : Action}
    (hu : S.unsequenced a b) (h : a.handler.isSome) (hne : a.handler ≠ b.handler) :
    PotentiallyConcurrent S a b := Or.inr ⟨hu, Or.inl h, hne⟩

/-- Actions of the same thread that are not in different handler invocations
are not potentially concurrent. -/
theorem not_potentiallyConcurrent_same_thread (S : Sequencing Action) {a b : Action}
    (ht : a.thread = b.thread) (hh : a.handler = b.handler) : ¬ PotentiallyConcurrent S a b := by
  rintro (h | ⟨_, hsome, hne⟩)
  · exact h ht
  · exact hne hh

/-- An access to a `volatile std::sig_atomic_t` object ([intro.races]/18);
`sigAtomic l` holds for the locations of such objects. -/
def SigAtomicAccess (sigAtomic : Loc → Bool) (a : Action) : Prop :=
  ∃ l, a.loc == some l ∧ sigAtomic l

/-- [intro.races]/17: the execution of a program contains a *data race* if it
contains two potentially concurrent conflicting actions, at least one of
which is not atomic, and neither happens before the other, except for the
special case for signal handlers described in [intro.races]/18. -/
structure DataRace (S : Sequencing Action) (σ : Synchronization) (sigAtomic : Loc → Bool) where
  a : Action
  b : Action
  concurrent : PotentiallyConcurrent S a b
  conflicts : conflict a b ∨ conflict b a
  nonAtomic : ¬a.atomic ∨ ¬b.atomic
  unordered : ¬ HappensBefore S σ a b ∧ ¬ HappensBefore S σ b a
  /-- Not the special case: two accesses to the same non-bit-field object of
  type `volatile std::sig_atomic_t` occurring in the same thread. -/
  notSignalHandlerException : ¬ (a.thread = b.thread ∧ SigAtomicAccess sigAtomic a ∧
    SigAtomicAccess sigAtomic b)

/-- Any such data race results in undefined behavior. -/
def DataRace.behavior {S : Sequencing Action} {σ : Synchronization} {sigAtomic : Loc → Bool}
    (_r : DataRace S σ sigAtomic) : BehaviorClass := .undefined

/-- Two accesses to the same non-bit-field object of type
`volatile std::sig_atomic_t` do not result in a data race if both occur in
the same thread, even if one or more occurs in a signal handler
([intro.races]/18). -/
theorem no_dataRace_sigAtomic_same_thread (S : Sequencing Action) (σ : Synchronization)
    (sigAtomic : Loc → Bool) {a b : Action} (ht : a.thread = b.thread)
    (ha : SigAtomicAccess sigAtomic a) (hb : SigAtomicAccess sigAtomic b)
    (r : DataRace S σ sigAtomic) (h'a : r.a = a) (h'b : r.b = b) : False := by
  subst h'a; subst h'b
  exact r.notSignalHandlerException ⟨ht, ha, hb⟩

/-! ## [intro.races]/9: visible side effects -/

/-- [intro.races]/9: a visible side effect `A` on a scalar object or bit-field
`M` with respect to a value computation `B` of `M`: `A` happens before `B` and
there is no other side effect `X` on `M` such that `A` happens before `X` and
`X` happens before `B`. -/
def VisibleSideEffect (S : Sequencing Action) (σ : Synchronization) (l : Loc) (A B : Action) : Prop :=
  A.modifies l ∧ HappensBefore S σ A B ∧
    ∀ X, X.modifies l → HappensBefore S σ A X → HappensBefore S σ X B → False

/-- [intro.races]/9: the value of a non-atomic scalar object or bit-field `M`,
as determined by evaluation `B`, is the value stored by the visible side
effect `A`. -/
def NonAtomicValue (S : Sequencing Action) (σ : Synchronization) (stored : Action → Nat)
    (l : Loc) (B : Action) (v : Nat) : Prop :=
  ∃ A, VisibleSideEffect S σ l A B ∧ stored A = v

/-- Two visible side effects for the same evaluation store the same value
(between two writes to a non-atomic object visible to the same evaluation,
one happens before the other or they race). -/
theorem VisibleSideEffect.stored_agree (S : Sequencing Action) (σ : Synchronization)
    (stored : Action → Nat) {l : Loc} {B A₁ A₂ : Action}
    (h₁ : VisibleSideEffect S σ l A₁ B) (h₂ : VisibleSideEffect S σ l A₂ B) :
    stored A₁ = stored A₂ ∨ ¬ A₁ = A₂ ∧ ¬ HappensBefore S σ A₁ A₂ ∧ ¬ HappensBefore S σ A₂ A₁ := by
  by_cases hab : HappensBefore S σ A₁ A₂
  · exact absurd hab (fun hab => h₁.2.2 A₂ h₂.1 hab h₂.2.1)
  by_cases hba : HappensBefore S σ A₂ A₁
  · exact absurd hba (fun hba => h₂.2.2 A₁ h₁.1 hba h₁.2.1)
  by_cases h : A₁ = A₂
  · exact Or.inl (by rw [h])
  · exact Or.inr ⟨h, hab, hba⟩

/-- If there is ambiguity about which side effect to a non-atomic object is
visible ([intro.races]/9 note): two distinct visible side effects of the same
evaluation that are not ordered by happens-before conflict; if they are
potentially concurrent (different threads) and non-atomic, they form a data
race. -/
def VisibleSideEffect.ambiguity (S : Sequencing Action) (σ : Synchronization)
    (sigAtomic : Loc → Bool) {l : Loc} {B A₁ A₂ : Action}
    (h₁ : VisibleSideEffect S σ l A₁ B) (h₂ : VisibleSideEffect S σ l A₂ B)
    (_hne : A₁ ≠ A₂) (hnb : ¬ HappensBefore S σ A₁ A₂) (hna : ¬ HappensBefore S σ A₂ A₁)
    (hpc : PotentiallyConcurrent S A₁ A₂) (hna₁ : ¬ (A₁.atomic = true)) (_hna₂ : ¬ (A₂.atomic = true))
    (hsig : ¬ (A₁.thread = A₂.thread)) : DataRace S σ sigAtomic :=
  { a := A₁, b := A₂
    concurrent := hpc
    conflicts := Or.inl ⟨h₁.1.1, l, h₁.1.2, Or.inl h₂.1.2⟩
    nonAtomic := Or.inl hna₁
    unordered := ⟨hnb, hna⟩
    notSignalHandlerException := by
      rintro ⟨h, _, _⟩
      exact hsig h }

/-! ## [intro.races]/10: value of an atomic object -/

/-- [intro.races]/10: the value of an atomic object `M`, as determined by
evaluation `B`, is the value stored by some unspecified side effect `A` that
modifies `M`, where `B` does not happen before `A`. -/
def AtomicValue (S : Sequencing Action) (σ : Synchronization) (stored : Action → Nat)
    (l : Loc) (B : Action) (v : Nat) : Prop :=
  ∃ A, A.modifies l ∧ stored A = v ∧ ¬ HappensBefore S σ B A

/-- Every read of an atomic object is explained by `AtomicValue`. -/
theorem AtomicValue.of_readsFrom (S : Sequencing Action) (σ : Synchronization) (stored : Action → Nat)
    (hr : ReadsNotFromHappenedBefore S σ) {l : Loc} {B X : Action} (h : σ.readsFrom B X)
    (hX : X.modifies l) : AtomicValue S σ stored l B (stored X) :=
  ⟨X, hX, rfl, fun hb => hr B X h hb⟩

/-! ## [intro.races]/11–14: coherence requirements -/

/-- The coherence requirements: the modification orders and the happens-before
relation are related as follows for every atomic object `M`. -/
structure Coherence (S : Sequencing Action) (σ : Synchronization) (acts : List Action)
    (objs : List Loc) (mo : ∀ l ∈ objs, ModificationOrder acts l) where
  /-- [intro.races]/11 write-write coherence: if an operation `A` that modifies
  `M` happens before an operation `B` that modifies `M`, then `A` is earlier
  than `B` in the modification order of `M`. -/
  writeWrite : ∀ l (hl : l ∈ objs), ∀ A B, A.modifies l → B.modifies l →
      HappensBefore S σ A B → (mo l hl).lt A B
  /-- [intro.races]/12 read-read coherence: if a value computation `A` of `M`
  happens before a value computation `B` of `M`, and `A` takes its value from
  a side effect `X` on `M`, then the value computed by `B` is either the value
  stored by `X` or the value stored by a side effect `Y` on `M` where `Y`
  follows `X` in the modification order of `M`. -/
  readRead : ∀ l (hl : l ∈ objs), ∀ A B X, A.computesValueOf l → B.computesValueOf l →
      HappensBefore S σ A B → σ.readsFrom A X → X.modifies l →
      σ.readsFrom B X ∨ ∃ Y, Y.modifies l ∧ (mo l hl).lt X Y ∧ σ.readsFrom B Y
  /-- [intro.races]/13 read-write coherence: if a value computation `A` of `M`
  happens before an operation `B` that modifies `M`, then `A` takes its value
  from a side effect `X` on `M` where `X` precedes `B` in the modification
  order of `M`. -/
  readWrite : ∀ l (hl : l ∈ objs), ∀ A B, A.computesValueOf l → B.modifies l →
      HappensBefore S σ A B → ∃ X, X.modifies l ∧ σ.readsFrom A X ∧ (mo l hl).lt X B
  /-- [intro.races]/14 write-read coherence: if a side effect `X` on `M`
  happens before a value computation `B` of `M`, then `B` takes its value from
  `X` or from a side effect `Y` that follows `X` in the modification order
  of `M`. -/
  writeRead : ∀ l (hl : l ∈ objs), ∀ X B, X.modifies l → B.computesValueOf l →
      HappensBefore S σ X B → σ.readsFrom B X ∨ ∃ Y, Y.modifies l ∧ (mo l hl).lt X Y ∧ σ.readsFrom B Y

/-- [intro.races]/15 note: the four coherence requirements effectively disallow
compiler reordering of atomic operations on a single object, even if both
operations are relaxed loads: if `A` reads `X` and then `B` reads `Y`, `Y`
does not precede `X` in the modification order. -/
theorem Coherence.readRead_no_reordering (S : Sequencing Action) (σ : Synchronization)
    {acts : List Action} {objs : List Loc} {mo : ∀ l ∈ objs, ModificationOrder acts l}
    (c : Coherence S σ acts objs mo) {l : Loc} (hl : l ∈ objs) {A B X Y : Action}
    (hA : A.computesValueOf l) (hB : B.computesValueOf l) (hab : HappensBefore S σ A B)
    (hrA : σ.readsFrom A X) (hX : X.modifies l) (hrB : σ.readsFrom B Y) (_hY : Y.modifies l) :
    ¬ (mo l hl).lt Y X := by
  intro hYX
  rcases c.readRead l hl A B X hA hB hab hrA hX with h | ⟨Z, hZ, hXZ, hrZ⟩
  · have hXY : X = Y := σ.read_single B X Y h hrB
    rw [← hXY] at hYX
    exact (mo l hl).irrefl X hYX
  · have hZY : Z = Y := σ.read_single B Z Y hrZ hrB
    rw [hZY] at hXZ
    exact (mo l hl).irrefl X ((mo l hl).trans X Y X hXZ hYX)

/-- Write-read coherence makes the value stored by a side effect that happens
before a load the value of the load, unless a later write intervenes. -/
theorem Coherence.writeRead_visible (S : Sequencing Action) (σ : Synchronization)
    {acts : List Action} {objs : List Loc} {mo : ∀ l ∈ objs, ModificationOrder acts l}
    (c : Coherence S σ acts objs mo) {l : Loc} (hl : l ∈ objs) {X B : Action}
    (hX : X.modifies l) (hB : B.computesValueOf l) (hab : HappensBefore S σ X B)
    (hlast : ∀ Y, Y.modifies l → (mo l hl).lt X Y → ¬ σ.readsFrom B Y) : σ.readsFrom B X := by
  rcases c.writeRead l hl X B hX hB hab with h | ⟨Y, hY, hXY, hrY⟩
  · exact h
  · exact absurd hrY (hlast Y hY hXY)

/-! ## [intro.races]/16: consistency of an execution -/

/-- [intro.races]/16 note: the value observed by a load of an atomic depends on
the happens-before relation, which depends on the values observed by loads of
atomics. The intended reading is that there must exist an association of
atomic loads with modifications they observe (`σ.readsFrom`) that, together
with suitably chosen modification orders and the happens-before relation
derived as described, satisfy the resulting constraints. -/
structure ConsistentExecution (S : Sequencing Action) (acts : List Action) (objs : List Loc) where
  σ : Synchronization
  mo : ∀ l ∈ objs, ModificationOrder acts l
  -- the happens-before relation is the one derived from `σ`
  coherence : Coherence S σ acts objs mo
  /-- An evaluation does not happen before itself ([intro.races]/7 note),
  which follows from read-write coherence for the loads that synchronize. -/
  no_read_from_happened_before : ReadsNotFromHappenedBefore S σ
  /-- Every value computation of an atomic object reads from some modification
  of it in the execution. -/
  reads_from_modification : ∀ b ∈ acts, ∀ l ∈ objs, b.computesValueOf l →
      ∃ x ∈ acts, x.modifies l ∧ σ.readsFrom b x

/-! ## [intro.races]/17: potentially concurrent actions and data races -/

/-- Writes to the same non-atomic location by different threads that do not
synchronize form a data race. -/
def dataRace_unsynchronized_writes (S : Sequencing Action) (σ : Synchronization)
    (sigAtomic : Loc → Bool) (x : Loc) (t₁ t₂ : Nat) (ht : t₁ ≠ t₂) (hs : ActionSequencing S)
    (hns : ∀ a b, ¬ SynchronizesWith σ a b) : DataRace S σ sigAtomic := by
  have key : ∀ t t' (h : t ≠ t'), ¬ HappensBefore S σ (nonAtomicWrite x t) (nonAtomicWrite x t') := by
    intro t t' h hbe
    exact h (HappensBefore.same_thread_without_sync S σ hs hns hbe)
  refine DataRace.mk (nonAtomicWrite x t₁) (nonAtomicWrite x t₂) ?hc ?hf ?hna ⟨key t₁ t₂ ht, key t₂ t₁ ht.symm⟩
    ?hsig
  · case hc => exact PotentiallyConcurrent.of_different_threads S ht
  · case hf => exact Or.inl ⟨rfl, x, rfl, Or.inl rfl⟩
  · case hna => exact Or.inl (nonAtomicWrite_not_atomic x t₁)
  · case hsig =>
    rintro ⟨h, _, _⟩
    simp only [nonAtomicWrite] at h
    exact ht h

/-- Non-atomic writes to the same location by different threads that are
ordered by happens-before (through a mutex) are not a data race: no data
race can have exactly those two actions as its actions. -/
theorem not_dataRace_ordered (S : Sequencing Action) (σ : Synchronization) (sigAtomic : Loc → Bool)
    {a b : Action} (hab : HappensBefore S σ a b) (r : DataRace S σ sigAtomic)
    (ha : r.a = a) (hb : r.b = b) : False := by
  subst ha; subst hb
  exact r.unordered.1 hab

/-- A mutex makes a write by the thread that held the lock happen before a
write by the thread that acquires it afterwards ([intro.races]/3 note):
performing a release operation on `A` forces prior side effects on other
memory locations to become visible to threads that later perform an acquire
operation on `A`. -/
theorem HappensBefore.via_mutex (S : Sequencing Action) (σ : Synchronization) (m : Mutex)
    {a b : Action} (ht : a.thread ≠ b.thread)
    (ha : HappensBefore S σ a (m.unlockAction a.thread))
    (hlock : σ.readsFrom (m.lockAction b.thread) (m.unlockAction a.thread))
    (hb : HappensBefore S σ (m.lockAction b.thread) b) : HappensBefore S σ a b :=
  HappensBefore.trans (HappensBefore.trans ha (.sync (.mutex hlock rfl rfl ht))) hb

/-- Non-atomic writes to the same location by different threads that do
synchronize (through a mutex) do not race. -/
theorem no_dataRace_through_mutex (S : Sequencing Action) (σ : Synchronization)
    (sigAtomic : Loc → Bool) (m : Mutex) {_x : Loc} {a b : Action}
    (ht : a.thread ≠ b.thread)
    (ha : HappensBefore S σ a (m.unlockAction a.thread))
    (hlock : σ.readsFrom (m.lockAction b.thread) (m.unlockAction a.thread))
    (hb : HappensBefore S σ (m.lockAction b.thread) b) (r : DataRace S σ sigAtomic)
    (h'a : r.a = a) (h'b : r.b = b) : False :=
  not_dataRace_ordered S σ sigAtomic (HappensBefore.via_mutex S σ m ht ha hlock hb) r h'a h'b

/-! ## [intro.races]/18: the signal handler partition -/

/-- [intro.races]/18: for each signal handler invocation, evaluations performed
by the thread invoking a signal handler can be divided into two groups `A`
and `B` such that no evaluations in `B` happen before evaluations in `A`, and
the evaluations of `volatile std::sig_atomic_t` objects take values as though
all evaluations in `A` happened before the execution of the signal handler and
the execution of the signal handler happened before all evaluations in `B`. -/
structure SigAtomicPartition (S : Sequencing Action) (σ : Synchronization) (sigAtomic : Loc → Bool)
    (h : Nat) (evals : List Action) where
  A : List Action
  B : List Action
  partition : ∀ e ∈ evals, e.handler ≠ some h → (e ∈ A ∨ e ∈ B)
  no_B_before_A : ∀ a ∈ A, ∀ b ∈ B, ¬ HappensBefore S σ b a
  /-- The evaluations of `volatile std::sig_atomic_t` objects take values as
  though all of `A` happened before the handler and the handler before `B`. -/
  values : ∀ e ∈ evals, e.handler == some h → SigAtomicAccess sigAtomic e →
    ∀ a ∈ A, HappensBefore S σ a e ∧ ∀ b ∈ B, HappensBefore S σ e b

/-- The trivial partition of a thread's evaluations without any handler
invocation `h` satisfies the requirements. -/
def SigAtomicPartition.trivial (S : Sequencing Action) (σ : Synchronization) (sigAtomic : Loc → Bool)
    (h : Nat) (evals : List Action) (hn : ∀ e ∈ evals, e.handler ≠ some h) :
    SigAtomicPartition S σ sigAtomic h evals where
  A := evals
  B := []
  partition := by intro e he _; exact Or.inl he
  no_B_before_A := by intro a _ b hb; simp at hb
  values := by
    intro e he hh
    simp only [beq_iff_eq] at hh
    exact absurd hh (hn e he)

/-! ## [intro.races]/19–20: notes on compiler transformations -/

/-- [intro.races]/19 note: compiler transformations that introduce assignments
to a potentially shared memory location that would not be modified by the
abstract machine are generally precluded, since such an assignment might
overwrite another assignment by a different thread in cases in which an
abstract machine execution would not have encountered a data race. -/
def introduced_write_races (S : Sequencing Action) (σ : Synchronization) (sigAtomic : Loc → Bool)
    (x : Loc) (t t' : Nat) (ht : t ≠ t') (w : Action) (hw : w.modifies x) (hwt : w.thread = t)
    (hna : ¬ (w.atomic = true))
    (hun : ¬ HappensBefore S σ w (nonAtomicWrite x t') ∧ ¬ HappensBefore S σ (nonAtomicWrite x t') w) :
    DataRace S σ sigAtomic :=
  { a := w, b := nonAtomicWrite x t'
    concurrent := PotentiallyConcurrent.of_different_threads S (by
      simp only [nonAtomicWrite]; rw [hwt]; exact ht)
    conflicts := Or.inl ⟨hw.1, x, hw.2, Or.inl rfl⟩
    nonAtomic := Or.inl hna
    unordered := ⟨hun.1, hun.2⟩
    notSignalHandlerException := by
      rintro ⟨h, _, _⟩
      rw [hwt] at h
      exact ht h }

/-- [intro.races]/20 note: transformations that introduce a speculative read
of a potentially shared memory location do not preserve the semantics of the
program, since they potentially introduce a data race. -/
def readAction (l : Loc) (t : Nat) : Action := ⟨.valueComputation, some l, .plain, t, none⟩

def introduced_read_races (S : Sequencing Action) (σ : Synchronization) (sigAtomic : Loc → Bool)
    (x : Loc) (t t' : Nat) (ht : t ≠ t') (w : Action) (hw : w.modifies x) (hwt : w.thread = t)
    (hna : ¬ (w.atomic = true))
    (hun : ¬ HappensBefore S σ w (readAction x t') ∧ ¬ HappensBefore S σ (readAction x t') w) :
    DataRace S σ sigAtomic :=
  { a := w, b := readAction x t'
    concurrent := PotentiallyConcurrent.of_different_threads S (by
      simp only [readAction]; rw [hwt]; exact ht)
    conflicts := Or.inl ⟨hw.1, x, hw.2, Or.inl rfl⟩
    nonAtomic := Or.inl hna
    unordered := ⟨hun.1, hun.2⟩
    notSignalHandlerException := by
      rintro ⟨h, _, _⟩
      rw [hwt] at h
      exact ht h }

/-! ## Connection with the expression model -/

/-- The action performed by an event of an expression, in a thread. -/
def Event.toAction (thread : Nat) (handler : Option Nat) : Event → Action
  | .read l => ⟨.valueComputation, some l, .plain, thread, handler⟩
  | .write l => ⟨.modification, some l, .plain, thread, handler⟩
  | .lifetimeStart l => ⟨.lifetimeStart, some l, .plain, thread, handler⟩
  | .lifetimeEnd l => ⟨.lifetimeEnd, some l, .plain, thread, handler⟩

theorem Event.toAction_write (l : Loc) (t : Nat) (e : Event) (he : e = .write l) :
    (Event.toAction t none e).modifies l := by
  subst he; exact ⟨rfl, rfl⟩

theorem Event.toAction_read (l : Loc) (t : Nat) (e : Event) (he : e = .read l) :
    (Event.toAction t none e).computesValueOf l := by
  subst he; exact ⟨rfl, rfl⟩

/-- Two conflicting non-atomic events of different threads, neither happening
before the other, form a data race. -/
def dataRace_of_events (S : Sequencing Action) (σ : Synchronization) (sigAtomic : Loc → Bool)
    (x : Loc) (t₁ t₂ : Nat) (ht : t₁ ≠ t₂)
    (hun : ¬ HappensBefore S σ (Event.toAction t₁ none (.write x)) (Event.toAction t₂ none (.read x)) ∧
      ¬ HappensBefore S σ (Event.toAction t₂ none (.read x)) (Event.toAction t₁ none (.write x))) :
    DataRace S σ sigAtomic :=
  { a := Event.toAction t₁ none (.write x), b := Event.toAction t₂ none (.read x)
    concurrent := PotentiallyConcurrent.of_different_threads S (by simp [Event.toAction, ht])
    conflicts := Or.inl ⟨rfl, x, rfl, Or.inl rfl⟩
    nonAtomic := Or.inl (by simp [Event.toAction, Action.atomic])
    unordered := hun
    notSignalHandlerException := by
      intro ⟨h, _, _⟩
      simp [Event.toAction, ht] at h }

end CppStd.Basic.Part05
