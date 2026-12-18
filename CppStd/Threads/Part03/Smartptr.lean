import CppStd.Threads.Part03.Memop

/-!
# [util.smartptr.atomic] Specializations for smart pointers

A smart pointer is modeled as a stored pointer together with an ownership
(control block); two smart pointers are *equivalent* when they store the same
pointer and either share ownership or are both empty.
-/

namespace CppStd.Threads.Part03

/-- A `shared_ptr<T>` or `weak_ptr<T>` ([util.sharedptr]): the stored pointer
(0 for a null pointer) and the control block it shares ownership with (`none`
if empty). -/
structure SmartPtr where
  /-- The stored pointer value. -/
  raw : Nat
  /-- The control block, if any. -/
  ctrl : Option Nat
  deriving Repr, DecidableEq, Inhabited

/-- The empty (value-initialized) smart pointer. -/
def SmartPtr.empty : SmartPtr := ⟨0, none⟩

/-- [util.smartptr.atomic.shared] (Remarks): "Two `shared_ptr` objects are
equivalent if they store the same pointer value and either share ownership or
are both empty." -/
def SmartPtr.Equiv (a b : SmartPtr) : Prop :=
  a.raw = b.raw ∧ (a.ctrl = b.ctrl ∨ (a.ctrl = none ∧ b.ctrl = none))

instance (a b : SmartPtr) : Decidable (SmartPtr.Equiv a b) := by
  unfold SmartPtr.Equiv; infer_instance

/-- Equivalence as a decision procedure. -/
def SmartPtr.equiv (a b : SmartPtr) : Bool := decide (SmartPtr.Equiv a b)

theorem SmartPtr.equiv_iff (a b : SmartPtr) : a.equiv b = true ↔ SmartPtr.Equiv a b :=
  decide_eq_true_iff

/-- Equivalence of smart pointers is an equivalence relation, so it can be used
as the value-representation comparison of the atomic smart pointer
specializations. -/
def smartPtrReprEq : ValueReprEq SmartPtr where
  eqv := SmartPtr.equiv
  refl a := by simp [SmartPtr.equiv, SmartPtr.Equiv]
  symm h := by
    rw [SmartPtr.equiv_iff] at h ⊢
    obtain ⟨h1, h2 | h2⟩ := h
    · exact ⟨h1.symm, Or.inl h2.symm⟩
    · exact ⟨h1.symm, Or.inr ⟨h2.2, h2.1⟩⟩

theorem SmartPtr.equiv_refl (a : SmartPtr) : a.equiv a = true := smartPtrReprEq.refl a

theorem SmartPtr.equiv_symm {a b : SmartPtr} (h : a.equiv b = true) : b.equiv a = true :=
  smartPtrReprEq.symm (v := a) (w := b) h

theorem SmartPtr.equiv_trans {a b c : SmartPtr} (h1 : a.equiv b = true) (h2 : b.equiv c = true) :
    a.equiv c = true := by
  rw [SmartPtr.equiv_iff] at h1 h2 ⊢
  obtain ⟨r1, hOr1⟩ := h1
  obtain ⟨r2, hOr2⟩ := h2
  rcases hOr1 with o1 | o1 <;> rcases hOr2 with o2 | o2
  · exact ⟨r1.trans r2, Or.inl (o1.trans o2)⟩
  · exact ⟨r1.trans r2, Or.inr ⟨o1.trans o2.1, o2.2⟩⟩
  · exact ⟨r1.trans r2, Or.inr ⟨o1.1, o2.symm.trans o1.2⟩⟩
  · exact ⟨r1.trans r2, Or.inr ⟨o1.1, o2.2⟩⟩

/-- Equivalent smart pointers store the same pointer. -/
theorem SmartPtr.raw_eq_of_equiv {a b : SmartPtr} (h : a.equiv b = true) : a.raw = b.raw :=
  ((SmartPtr.equiv_iff a b).1 h).1

/-! ## [util.smartptr.atomic.general] General -/

/-- [util.smartptr.atomic.general]/1: "The library provides
specializations of the `atomic` template for shared-ownership smart pointers
([util.sharedptr]) ... The specializations are declared in header
`<memory>`." -/
def smartPtrHeader : String := "memory"

/-- [util.smartptr.atomic.general]/1: "The template parameter `T` of these
specializations may be an incomplete type": unlike the primary
template, no completeness or trait requirement is imposed. -/
def smartPtrArgOK (_t : Type) : Bool := true


/-- [util.smartptr.atomic.general]/1: "The behavior of all operations is as
specified in [atomics.types.generic], unless specified otherwise." The
specializations below therefore extend `AtomicOps`.

Events of an operation on an atomic smart pointer ([util.smartptr.atomic.general]/2). -/
inductive SpEvent where
  /-- The atomic update step, with the `use_count` increments it performs. -/
  | atomicStep (useCountIncrements : Nat)
  /-- A `use_count` decrement. -/
  | useCountDecrement
  /-- Deletion of the managed object. -/
  | destruction
  /-- Deallocation. -/
  | deallocation
  deriving Repr, DecidableEq

/-- [util.smartptr.atomic.general]/2: "All changes to an atomic smart pointer
... and all associated `use_count` increments are guaranteed to be performed
atomically. Associated `use_count` decrements are sequenced after the atomic
operation, but are not required to be part of it. Any associated deletion and
deallocation are sequenced after the atomic update step and are not part of
the atomic operation." -/
def wellSequenced (evs : List SpEvent) : Prop :=
  ∃ n pre post, evs = pre ++ [SpEvent.atomicStep n] ++ post ∧
    ∀ e ∈ pre, ∃ m, e = SpEvent.atomicStep m

/-- Every event of a well-sequenced trace that precedes the atomic step of
the operation is itself an atomic step; hence every `use_count` decrement,
deletion and deallocation of the operation is sequenced after it. -/
theorem wellSequenced_decrements_after {evs : List SpEvent} (h : wellSequenced evs) :
    ∃ n pre post, evs = pre ++ [SpEvent.atomicStep n] ++ post ∧
      ∀ e ∈ pre, e ≠ SpEvent.useCountDecrement ∧ e ≠ SpEvent.destruction ∧ e ≠ SpEvent.deallocation := by
  obtain ⟨n, pre, post, hrfl, hpre⟩ := h
  refine ⟨n, pre, post, hrfl, fun e he => ?_⟩
  obtain ⟨m, rfl⟩ := hpre e he
  simp

/-- A trace consisting of the atomic step only is well sequenced. -/
theorem wellSequenced_single (n : Nat) : wellSequenced [SpEvent.atomicStep n] :=
  ⟨n, [], [], rfl, by simp⟩

/-- A trace with decrements, destruction and deallocation after the atomic
step is well sequenced. -/
theorem wellSequenced_typical (n : Nat) :
    wellSequenced [SpEvent.atomicStep n, .useCountDecrement, .destruction, .deallocation] :=
  ⟨n, [], _, rfl, by simp⟩

/-- A trace in which a decrement precedes the atomic step is not well
sequenced. -/
theorem not_wellSequenced_decrement_first (n : Nat) :
    ¬ wellSequenced [SpEvent.useCountDecrement, SpEvent.atomicStep n] := by
  rintro ⟨n', pre, post, hrfl, hpre⟩
  cases pre with
  | nil => simp at hrfl
  | cons p pre' =>
    obtain ⟨m, hm⟩ := hpre p (by simp)
    simp only [List.cons_append, List.cons.injEq] at hrfl
    rw [← hrfl.1] at hm
    simp at hm

/-- [util.smartptr.atomic.general]/2 (Note): "If the atomic operation uses
locks, locks acquired by the implementation will be held when any `use_count`
adjustments are performed, and will not be held when any destruction or
deallocation resulting from this is performed." -/
def locksHeld (usesLocks : Bool) : SpEvent → Bool
  | .atomicStep _ => usesLocks
  | .useCountDecrement => usesLocks
  | .destruction | .deallocation => false

/-- The note's guarantee: adjustments under the locks, destruction and
deallocation outside them. -/
theorem locksHeld_spec (usesLocks : Bool) (e : SpEvent) :
    (e = SpEvent.useCountDecrement → locksHeld usesLocks e = usesLocks) ∧
      (e = SpEvent.destruction ∨ e = SpEvent.deallocation → locksHeld usesLocks e = false) := by
  cases e <;> simp [locksHeld]

/-! ## [util.smartptr.atomic.shared] `atomic<shared_ptr<T>>` -/

/-- A `constexpr`, non-`volatile`, `noexcept` overload. -/
def Overload.constexprNoexcept : List Overload := [⟨false, true, true, false⟩]

/-- [util.smartptr.atomic.shared]: the synopsis of `atomic<shared_ptr<T>>` as
the list of members with their overloads. Every operation is `constexpr` and
`noexcept`; no `volatile` overload is provided; `compare_exchange_*` has a
three-argument and a four-argument form; `operator=` has a `shared_ptr` and a
`nullptr_t` form. -/
def sharedSynopsis : List (Member × List Overload) :=
  [(.ctorDefault, Overload.constexprNoexcept), (.ctorValue, Overload.constexprNoexcept),
   (.copyCtor, Overload.deletedCopy), (.copyAssign, Overload.deletedCopy)] ++
  [(.isLockFree, Overload.constexprNoexcept), (.store, Overload.constexprNoexcept),
   (.assign, Overload.constexprNoexcept), (.load, Overload.constexprNoexcept),
   (.conv, Overload.constexprNoexcept), (.exchange, Overload.constexprNoexcept),
   (.casWeak, Overload.constexprNoexcept ++ Overload.constexprNoexcept),
   (.casStrong, Overload.constexprNoexcept ++ Overload.constexprNoexcept),
   (.wait, Overload.constexprNoexcept), (.notifyOne, Overload.constexprNoexcept),
   (.notifyAll, Overload.constexprNoexcept)]

/-- Every overload of `atomic<shared_ptr<T>>` is `constexpr` and `noexcept`
unless it is a deleted copy operation; none is `volatile`. -/
theorem sharedSynopsis_noexcept_constexpr :
    ∀ m ∈ sharedSynopsis, ∀ o ∈ m.2, o.deleted = true ∨ (o.constexpr = true ∧ o.noexcept = true ∧ o.volatile = false) := by
  decide

/-- `atomic<shared_ptr<T>>` and `atomic<weak_ptr<T>>` with the operations of
[util.smartptr.atomic.shared] and [util.smartptr.atomic.weak]: the primary
operations on smart pointers (comparing by equivalence) plus the `nullptr_t`
forms. -/
structure SmartPtrOps extends AtomicOps SmartPtr smartPtrReprEq where
  /-- `atomic(nullptr_t)`: "Equivalent to `atomic()`": value-initializes `p`. -/
  ctorNullptr : defaultValue = SmartPtr.empty
  /-- `store(desired, order)`: the new `p` and the new `desired`, "as if by
  `p.swap(desired)`": the post-state value and the returned `desired`. -/
  swapStore : MemoryOrder → SmartPtr → SmartPtr → SmartPtr × SmartPtr
  /-- Effects of `store`, `exchange`: `p` becomes `desired` (the primary
  `store_spec`) and `desired` becomes the previous value. -/
  swapStore_spec : ∀ o desired v, swapStore o desired v = (desired, v) ∧ store o desired v = desired
  /-- `operator=(nullptr_t)`: "Equivalent to `store(nullptr)`". -/
  assignNullptr : MemoryOrder → SmartPtr → SmartPtr
  assignNullptr_spec : ∀ o v, assignNullptr o v = store o SmartPtr.empty v

/-- `load(order)`: Expects `order` to be `relaxed`, `acquire` or `seq_cst`
([util.smartptr.atomic.shared], `load`). -/
theorem smartptr_loadPrecondition (o : MemoryOrder) : (loadPrecondition o).holds ↔
    o = .relaxed ∨ o = .acquire ∨ o = .seqCst := by
  cases o <;> simp [loadPrecondition, MemoryOrder.isLoadOrder]

/-- `store(desired, order)`: Expects `order` to be `relaxed`, `release` or
`seq_cst`. -/
theorem smartptr_storePrecondition (o : MemoryOrder) : (storePrecondition o).holds ↔
    o = .relaxed ∨ o = .release ∨ o = .seqCst := by
  cases o <;> simp [storePrecondition, MemoryOrder.isStoreOrder]

/-- `compare_exchange_*` Remarks: "If the operation returns `true`, `expected`
is not accessed after the atomic update and the operation is an atomic
read-modify-write operation; otherwise it is an atomic load operation and
`expected` is updated with the existing value read from the atomic object in
the attempted atomic update. The `use_count` update corresponding to the write
to `expected` is part of the atomic operation. The write to `expected` itself
is not required to be part of the atomic operation." -/
theorem SmartPtrOps.cas_remarks (a : SmartPtrOps) (so fo : MemoryOrder) (e d v : SmartPtr) :
    (a.casStrong so fo e d v).1 = true ∧ (a.casStrong so fo e d v).2 = (e, d) ∧ v.equiv e = true ∨
      (a.casStrong so fo e d v).1 = false ∧ (a.casStrong so fo e d v).2.2 = v ∧
        (a.casStrong so fo e d v).2.1 = v := by
  have h' : smartPtrReprEq.eqv = SmartPtr.equiv := rfl
  by_cases h : v.equiv e = true
  · rw [a.casStrong_spec so fo e d v, h', h]
    simp only [reduceIte]
    refine Or.inl ⟨?_, ?_, ?_⟩ <;> simp [h]
  · rw [a.casStrong_spec so fo e d v, h']
    simp only [h, Bool.false_eq_true, reduceIte]
    refine Or.inr ⟨?_, ?_, ?_⟩ <;> simp

/-- The weak form may fail spuriously; see [atomics.types.operations]. -/
theorem SmartPtrOps.casWeak_spurious (a : SmartPtrOps) (so fo : MemoryOrder) (e d v : SmartPtr) :
    (a.casWeak so fo e d v).1 = false → v.equiv e = true →
      (a.casWeak so fo e d v).2.1.equiv e = true := by
  intro hf he
  exact (a.casWeak_failure so fo e d v hf).2.2 he

/-- `wait(old, order)`: "Repeatedly performs the following steps: evaluates
`load(order)` and compares it to `old`; if the two are not equivalent, returns;
blocks until it is unblocked by an atomic notifying operation or is unblocked
spuriously." Comparison is by equivalence of smart pointers. -/
theorem SmartPtrOps.wait_compares_equiv (_a : SmartPtrOps) (old v : SmartPtr) (h : v.equiv old = true) :
    smartPtrReprEq.eqv v old = true := by
  rw [show smartPtrReprEq.eqv = SmartPtr.equiv from rfl, h]

/-! ## [util.smartptr.atomic.weak] `atomic<weak_ptr<T>>` -/

/-- [util.smartptr.atomic.weak]: the synopsis of `atomic<weak_ptr<T>>` is that
of `atomic<shared_ptr<T>>` with `shared_ptr<T>` replaced by `weak_ptr<T>`. -/
def weakSynopsis : List (Member × List Overload) := sharedSynopsis

theorem weakSynopsis_noexcept_constexpr :
    ∀ m ∈ weakSynopsis, ∀ o ∈ m.2, o.deleted = true ∨ (o.constexpr = true ∧ o.noexcept = true ∧ o.volatile = false) :=
  sharedSynopsis_noexcept_constexpr

/-- The initialization of an atomic smart pointer "is not an atomic operation"
([util.smartptr.atomic.shared], `atomic(shared_ptr<T> desired)`): "It is
possible to have an access to an atomic object `A` race with its construction
... This results in undefined behavior." -/
theorem smartptr_ctor_race : raceWithConstruction = BehaviorClass.undefined := rfl

/-- [util.smartptr.atomic.general]/3 (Example): the `atomic_list::push_front`
loop `while (!head.compare_exchange_weak(p->next, p)) {}` is the `compare_
exchange_weak` retry loop of [atomics.types.operations] (`casLoop`), with
`p->next` taking the role of `expected` and the new node `p` that of `desired`. -/
def atomic_list_push_front (a : SmartPtrOps) (desired : SmartPtr) (expected : SmartPtr)
    (observations : List SmartPtr) : Option (SmartPtr × Nat) :=
  casLoop a.toAtomicOps (fun _ => desired) expected observations

/-- The loop returns the new node once a `compare_exchange_weak` has
succeeded, after at most one attempt per observation; on every failed attempt
`expected` is updated with a value equivalent to the one read. -/
theorem atomic_list_push_front_spec (a : SmartPtrOps) (desired : SmartPtr) :
    ∀ observations d n expected cur, atomic_list_push_front a desired expected (cur :: observations) = some (d, n) →
      1 ≤ n ∧ n ≤ observations.length + 1 ∧ d = desired := by
  intro observations
  induction observations with
  | nil =>
    intro d n expected cur h
    obtain ⟨h1, h2, ⟨e, cur', hd, -, -⟩⟩ :=
      casLoop_spec a.toAtomicOps (fun _ => desired) [] d n expected cur h
    exact ⟨h1, h2, hd⟩
  | cons x rest ih =>
    intro d n expected cur h
    obtain ⟨h1, h2, ⟨e, cur', hd, -, -⟩⟩ :=
      casLoop_spec a.toAtomicOps (fun _ => desired) (x :: rest) d n expected cur h
    exact ⟨h1, h2, hd⟩

/-! ## Checks -/

example : SmartPtr.empty.equiv SmartPtr.empty = true := by decide
example : (⟨1, some 5⟩ : SmartPtr).equiv ⟨1, some 5⟩ = true := by decide
example : (⟨1, some 5⟩ : SmartPtr).equiv ⟨1, some 6⟩ = false := by decide
example : (⟨1, none⟩ : SmartPtr).equiv ⟨2, none⟩ = false := by decide
example : wellSequenced [SpEvent.atomicStep 1] := wellSequenced_single 1
example : wellSequenced [SpEvent.atomicStep 0, .useCountDecrement, .destruction] :=
  ⟨0, [], _, rfl, by simp⟩
example : locksHeld true SpEvent.useCountDecrement = true := by decide
example : locksHeld true SpEvent.destruction = false := by decide
example : (⟨1, some 5⟩ : SmartPtr).equiv ⟨1, some 5⟩ = true := by decide

end CppStd.Threads.Part03
