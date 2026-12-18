import CppStd.Core

/-!
# Shared vocabulary for `CppStd.Threads.Part03`

Local definitions of notions the unit relies on that are owned by other
subclauses and are not part of `CppStd.Core`:

- `MemoryOrder`: the enumeration `std::memory_order` ([atomics.order]).
- `OpKind`: classification of operations as atomic load / store /
  read-modify-write / modify-write / waiting / notifying operations, or
  non-atomic ([intro.multithread], [atomics.order], [atomics.wait]).
- `TypeTraits`: the type-trait oracles the constraints of
  [atomics.types.generic.general] refer to.
- `ValueReprEq`: equality of value representations (the `memcmp` semantics of
  `compare_exchange`, [atomics.types.operations]).
- The abstract `wait` loop and `notify` effects ([atomics.types.operations]).
-/

namespace CppStd.Threads.Part03

/-! ## [atomics.order]: `memory_order` -/

/-- The enumeration `std::memory_order` ([atomics.order]/1) with its
enumerated values. -/
inductive MemoryOrder where
  /-- `relaxed = 0`: no operation orders memory. -/
  | relaxed
  /-- `acquire = 2`: a load performs an acquire operation. -/
  | acquire
  /-- `release = 3`: a store performs a release operation. -/
  | release
  /-- `acq_rel = 4`. -/
  | acqRel
  /-- `seq_cst = 5`. -/
  | seqCst
  deriving Repr, DecidableEq, Inhabited

/-- The enumerator values of [atomics.order]/1. -/
def MemoryOrder.toNum : MemoryOrder → Nat
  | .relaxed => 0 | .acquire => 2 | .release => 3 | .acqRel => 4 | .seqCst => 5

theorem MemoryOrder.toNum_inj (a b : MemoryOrder) : a.toNum = b.toNum → a = b := by
  cases a <;> cases b <;> simp_all [toNum]

/-- [atomics.order]/1: `memory_order::relaxed`, `memory_order::release` and
`memory_order::seq_cst` are the orders a store may be given ("`order` is
`memory_order::relaxed`, `memory_order::release`, or `memory_order::seq_cst`"). -/
def MemoryOrder.isStoreOrder : MemoryOrder → Bool
  | .relaxed | .release | .seqCst => true
  | _ => false

/-- [atomics.order]/1: the orders a load may be given ("`memory_order::relaxed`,
`memory_order::acquire`, or `memory_order::seq_cst`"). -/
def MemoryOrder.isLoadOrder : MemoryOrder → Bool
  | .relaxed | .acquire | .seqCst => true
  | _ => false

/-- The orders a `failure` argument may be given ([atomics.types.operations],
`compare_exchange_weak` / `compare_exchange_strong`: "`failure` is
`memory_order::relaxed`, `memory_order::acquire`, or `memory_order::seq_cst`"). -/
def MemoryOrder.isFailureOrder : MemoryOrder → Bool
  | .relaxed | .acquire | .seqCst => true
  | _ => false

/-- [atomics.order]/1: a store operation with this order performs a release
operation on the affected memory location. -/
def MemoryOrder.performsRelease : MemoryOrder → Bool
  | .release | .acqRel | .seqCst => true
  | _ => false

/-- [atomics.order]/1: a load operation with this order performs an acquire
operation on the affected memory location. -/
def MemoryOrder.performsAcquire : MemoryOrder → Bool
  | .acquire | .acqRel | .seqCst => true
  | _ => false

/-- The `failure` order of the single-`memory_order`-argument form of
`compare_exchange_weak` / `compare_exchange_strong` ([atomics.types.operations]):
"the value of `failure` is `order` except that a value of
`memory_order::acq_rel` shall be replaced by the value `memory_order::acquire`
and a value of `memory_order::release` shall be replaced by the value
`memory_order::relaxed`". -/
def MemoryOrder.failOrder : MemoryOrder → MemoryOrder
  | .acqRel => .acquire
  | .release => .relaxed
  | o => o

theorem MemoryOrder.failOrder_isFailureOrder (o : MemoryOrder) : o.failOrder.isFailureOrder = true := by
  cases o <;> decide

theorem MemoryOrder.isLoadOrder_iff (o : MemoryOrder) : o.isLoadOrder = true ↔ o.failOrder = o := by
  cases o <;> decide

theorem MemoryOrder.failOrder_idem (o : MemoryOrder) : o.failOrder.failOrder = o.failOrder := by
  cases o <;> decide

/-- A load order is always a valid failure order. -/
theorem MemoryOrder.isLoadOrder_isFailureOrder (o : MemoryOrder) : o.isLoadOrder = true → o.isFailureOrder = true := by
  cases o <;> decide

/-- The store order replaced by `failOrder` maps to a valid failure order. -/
theorem MemoryOrder.failOrder_store (o : MemoryOrder) : o.isStoreOrder = true → o.failOrder.isFailureOrder = true := by
  cases o <;> decide

/-! ## Kinds of operations ([intro.multithread], [atomics.order], [atomics.wait]) -/

/-- Classification of the library operations of this unit, as the draft names
them: "atomic load operation", "atomic (read-)modify-write operation",
"atomic waiting operation", "atomic notifying operation"; and operations that
are *not* atomic (construction). -/
inductive OpKind where
  /-- Not an atomic operation (initialization, [atomics.types.operations]). -/
  | nonAtomic
  /-- Atomic load operation ([intro.multithread]). -/
  | atomicLoad
  /-- Atomic store operation ([intro.multithread]). -/
  | atomicStore
  /-- Atomic read-modify-write operation ([intro.multithread], [intro.races]). -/
  | atomicRMW
  /-- Atomic modify-write operation ([atomics.order]): no value is returned. -/
  | atomicModifyWrite
  /-- Atomic waiting operation ([atomics.wait]). -/
  | atomicWaiting
  /-- Atomic notifying operation ([atomics.wait]). -/
  | atomicNotifying
  deriving Repr, DecidableEq, Inhabited

/-- A precondition of a library function: "if a precondition is not satisfied,
the behavior is undefined" ([res.on.required], [structure.requirements]). -/
structure Precondition where
  /-- The condition the draft states under "Expects" / "Preconditions". -/
  holds : Prop
  /-- Consequence of violating it. -/
  onViolation : BehaviorClass := .undefined

/-! ## Type traits ([atomics.types.generic.general]/1) -/

/-- The type-trait oracles of the template argument `T` of `atomic<T>` that
the draft refers to ([atomics.types.generic.general]/1,
[atomics.types.operations]). Owned by [meta.type.synopsis]; the values for a
given `T` are parameters here. -/
structure TypeTraits where
  /-- `is_trivially_copyable_v<T>` ([term.trivially.copyable]). -/
  isTriviallyCopyable : Bool
  /-- `is_copy_constructible_v<T>` ([concept.copyconstructible]). -/
  isCopyConstructible : Bool
  /-- `is_move_constructible_v<T>` ([concept.moveconstructible]). -/
  isMoveConstructible : Bool
  /-- `is_copy_assignable_v<T>` ([concept.copyassignable]). -/
  isCopyAssignable : Bool
  /-- `is_move_assignable_v<T>` ([concept.moveassignable]). -/
  isMoveAssignable : Bool
  /-- `is_same_v<T, remove_cv_t<T>>` ([term.same.type],
  [basic.type.qualifier]): `T` is cv-unqualified. -/
  isSameRemoveCV : Bool
  /-- `is_default_constructible_v<T>` ([concept.default.initializable]). -/
  isDefaultConstructible : Bool
  /-- `is_nothrow_default_constructible_v<T>`. -/
  isNothrowDefaultConstructible : Bool
  /-- `T` meets the *CopyConstructible* requirements ([concept.copyconstructible]). -/
  meetsCopyConstructible : Bool
  /-- `T` meets the *CopyAssignable* requirements ([concept.copyassignable]). -/
  meetsCopyAssignable : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [atomics.types.generic.general]/1: "The template argument for `T` shall
meet the CopyConstructible and CopyAssignable requirements." -/
def TypeTraits.shallMeetCopyRequirements (tt : TypeTraits) : CppStd.Requirement :=
  ⟨tt.meetsCopyConstructible = true ∧ tt.meetsCopyAssignable = true, .illFormed⟩

/-- [atomics.types.generic.general]/1: "The program is ill-formed if any of
`is_trivially_copyable_v<T>`, `is_copy_constructible_v<T>`,
`is_move_constructible_v<T>`, `is_copy_assignable_v<T>`,
`is_move_assignable_v<T>`, or `is_same_v<T, remove_cv_t<T>>` is `false`." -/
def TypeTraits.sixTraitsTrue (tt : TypeTraits) : Bool :=
  tt.isTriviallyCopyable && tt.isCopyConstructible && tt.isMoveConstructible &&
    tt.isCopyAssignable && tt.isMoveAssignable && tt.isSameRemoveCV

/-- Translation-time status of `atomic<T>` for template argument with traits
`tt` ([atomics.types.generic.general]/1). -/
def TypeTraits.genericArgConformance (tt : TypeTraits) : CppStd.Conformance :=
  if tt.sixTraitsTrue then .wellFormed else .illFormed

theorem TypeTraits.sixTraitsTrue_iff (tt : TypeTraits) :
    tt.sixTraitsTrue = true ↔ tt.isTriviallyCopyable = true ∧ tt.isCopyConstructible = true ∧
      tt.isMoveConstructible = true ∧ tt.isCopyAssignable = true ∧ tt.isMoveAssignable = true ∧
      tt.isSameRemoveCV = true := by
  simp only [sixTraitsTrue, Bool.and_eq_true, and_assoc]

/-- [atomics.types.operations] `atomic()`: "`noexcept(is_nothrow_default_constructible_v<T>)`. -/
def TypeTraits.defaultCtorNoexcept (tt : TypeTraits) : Bool := tt.isNothrowDefaultConstructible

/-- [atomics.types.operations] `atomic()`: "Constraints:
`is_default_constructible_v<T>` is `true`." -/
def TypeTraits.defaultCtorAllowed (tt : TypeTraits) : CppStd.Requirement :=
  ⟨tt.isDefaultConstructible = true, .illFormed⟩

/-! ## Class properties ([atomics.types.generic.general]/2) -/

/-- Properties of an `atomic` specialization that the draft states:
"is a standard-layout struct", "has a trivial destructor"
([atomics.types.generic.general]/2, [atomics.types.int]/1,
[atomics.types.float]/1, [atomics.types.pointer]/1). `none` means the draft
says nothing. -/
structure ClassProps where
  /-- The specialization is a standard-layout struct ([class.prop]). -/
  standardLayout : Option Bool
  /-- The specialization has a trivial destructor ([class.dtor]. -/
  trivialDestructor : Option Bool
  deriving Repr, DecidableEq, Inhabited

/-- Properties of a specialization the draft specifies as "a standard-layout
struct" that "has a trivial destructor". -/
def ClassProps.standardLayoutStruct : ClassProps := ⟨some true, some true⟩

/-! ## Implementation choices -/

/-- Implementation-defined properties of the atomic specializations
([atomics.types.generic.general]/3, [atomics.types.operations]). -/
structure AtomicImplChoices where
  /-- [atomics.types.operations] `is_always_lock_free`: "implementation-defined
  whether a given `atomic` type's operations are always lock free", indexed by
  the specialization. -/
  isAlwaysLockFree : Nat → Bool
  /-- [atomics.types.generic.general]/3 (note): the size of the representation
  of an atomic specialization, which need not equal that of `T`. -/
  sizeOf : Nat → Nat
  /-- [atomics.types.generic.general]/3 (note): alignment requirement of a
  specialization, which need not equal that of `T`. -/
  alignOf : Nat → Nat
  deriving Inhabited

/-! ## Equality of value representations -/

/-- Equality of value representations: the relation under which
`compare_exchange` compares ([atomics.types.operations]) and `wait` compares
its `old` argument ([atomics.types.operations]). For the generic and the
arithmetic specializations it is the `memcmp` semantics of the note (identity of
the object representations, ignoring padding bits that do not participate in
the value representation). -/
structure ValueReprEq (V : Type) where
  /-- `eqv v w`: the value representations of `v` and `w` compare equal. -/
  eqv : V → V → Bool
  /-- A value representation compares equal to itself. -/
  refl (v : V) : eqv v v = true
  /-- Comparison of value representations is symmetric. -/
  symm {v w : V} : eqv v w = true → eqv w v = true

/-- Value-representation equality on a type with decidable equality
(`memcmp` semantics for objects without padding bits or alternate
representations). -/
def ValueReprEq.ofDecidableEq (V : Type) [DecidableEq V] : ValueReprEq V where
  eqv v w := decide (v = w)
  refl v := by simp
  symm h := by
    have e : _ = _ := of_decide_eq_true h
    simp [e.symm]

/-! ## The `wait` loop ([atomics.types.operations], `wait`) -/

/-- State of the `wait` loop. -/
inductive WaitState where
  /-- About to evaluate `load(order)` and compare against `old`. -/
  | check
  /-- Blocked until unblocked by an atomic notifying operation or spuriously. -/
  | blocked
  /-- Returned. -/
  | done
  deriving Repr, DecidableEq, Inhabited

/-- One step of the `wait` loop ([atomics.types.operations], Effects of
`wait`). An observation is the value `v` returned by `load(order)` together
with whether the blocked thread is unblocked (`u`).

* In state `check`: if the value representation of `v` compares unequal to
  that of `old`, return; otherwise block.
* In state `blocked`: an unblocking (`u = true`) leads back to `check`;
  otherwise keep blocking. The value of an unblocking observation is not a
  load and is ignored. -/
def WaitState.step (R : ValueReprEq V) (old : V) : WaitState → V × Bool → WaitState
  | .check, (v, _) => if R.eqv v old then .blocked else .done
  | .blocked, (_, true) => .check
  | .blocked, (_, false) => .blocked
  | .done, _ => .done

/-- Run the `wait` loop on a trace of observations. -/
def WaitState.run (R : ValueReprEq V) (old : V) : WaitState → List (V × Bool) → WaitState
  | s, [] => s
  | s, o :: os => WaitState.run R old (WaitState.step R old s o) os

theorem WaitState.run_done (R : ValueReprEq V) (old : V) (os : List (V × Bool)) :
    WaitState.run R old .done os = .done := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [WaitState.run, WaitState.step, ih]

theorem WaitState.step_returns_iff (R : ValueReprEq V) (old v : V) (u : Bool) (s : WaitState) :
    WaitState.step R old s (v, u) = .done ↔
      (s = .check ∧ R.eqv v old = false) ∨ s = .done := by
  cases s with
  | check =>
    simp only [WaitState.step]
    split <;> simp_all
  | blocked => cases u <;> simp [WaitState.step]
  | done => simp [WaitState.step]

/-- The loop returns only after some load returned a value whose representation
compares unequal to that of `old` ([atomics.types.operations], Effects of
`wait`: "If they compare unequal, returns"). -/
theorem WaitState.run_done_observed_unequal (R : ValueReprEq V) (old : V) (s : WaitState)
    (hs : s ≠ .done) (os : List (V × Bool)) : WaitState.run R old s os = .done →
    ∃ v, v ∈ os.map Prod.fst ∧ R.eqv v old = false := by
  induction os generalizing s with
  | nil =>
    intro hrun
    exact (hs (by simpa [WaitState.run] using hrun)).elim
  | cons o os ih =>
    intro hrun
    by_cases h : WaitState.step R old s o = .done
    · rw [WaitState.step_returns_iff] at h
      obtain ⟨hc, he⟩ := h.resolve_right hs
      exact ⟨o.1, by simp, he⟩
    · obtain ⟨v, hv, he⟩ := ih (WaitState.step R old s o) h (by simpa [WaitState.run] using hrun)
      exact ⟨v, by simp [hv], he⟩

/-- A thread that is never unblocked keeps blocking: with every observation
unproductive (`false`), the loop never returns. -/
theorem WaitState.run_never_unblocked (R : ValueReprEq V) (old v : V) (h : R.eqv v old = true)
    (n : Nat) : WaitState.run R old .check (List.replicate n (v, false)) ≠ .done := by
  have inv : ∀ n s, s ≠ .done → WaitState.run R old s (List.replicate n (v, false)) ≠ .done := by
    intro n
    induction n with
    | zero => intro s hs hrun; exact hs (by simpa [WaitState.run] using hrun)
    | succ n ih =>
      intro s hs hrun
      have hr : WaitState.run R old (WaitState.step R old s (v, false)) (List.replicate n (v, false)) = .done := by
        simpa [WaitState.run, List.replicate_succ] using hrun
      cases s with
      | done => exact absurd rfl hs
      | check =>
        have h1 : WaitState.step R old .check (v, false) ≠ .done := by simp [WaitState.step, h]
        exact ih _ h1 hr
      | blocked =>
        have h1 : WaitState.step R old .blocked (v, false) ≠ .done := by simp [WaitState.step]
        exact ih _ h1 hr
  exact inv n .check (by decide)

/-- A blocked thread that is unblocked, re-evaluates `load(order)` and
observes a value unequal to `old` returns. -/
theorem WaitState.run_unblocked_unequal (R : ValueReprEq V) (old v w : V)
    (h₁ : R.eqv v old = true) (h₂ : R.eqv w old = false) :
    WaitState.run R old .check [(v, false), (w, true), (w, false)] = .done := by
  simp [WaitState.run, WaitState.step, h₁, h₂]
/-! ## Notifying operations ([atomics.types.operations], `notify_one` / `notify_all`) -/

/-- An atomic waiting operation on an atomic object, identified by a number,
together with whether it is *eligible to be unblocked* by a given call of an
atomic notifying operation on that object ([atomics.wait]/4). -/
structure Waiter where
  /-- Identity of the waiting operation. -/
  id : Nat
  /-- Eligible to be unblocked by the call under consideration. -/
  eligible : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Effects of `notify_one` ([atomics.types.operations]): "Unblocks the
execution of at least one atomic waiting operation that is eligible to be
unblocked by this call, if any such atomic waiting operations exist."
`ws` are the waiting operations on the object, `unblocked` those whose
execution this call unblocks. -/
def NotifyOneEffect (ws unblocked : List Waiter) : Prop :=
  ((∃ w ∈ ws, w.eligible = true) →
      unblocked ≠ [] ∧ ∀ w ∈ unblocked, w ∈ ws ∧ w.eligible = true) ∧
    ((∀ w ∈ ws, w.eligible ≠ true) → unblocked = [])

/-- Effects of `notify_all` ([atomics.types.operations]): "Unblocks the
execution of all atomic waiting operations that are eligible to be unblocked by
this call." -/
def NotifyAllEffect (ws unblocked : List Waiter) : Prop :=
  ((∃ w ∈ ws, w.eligible = true) → ∀ w, w ∈ unblocked ↔ w ∈ ws ∧ w.eligible = true) ∧
    ((∀ w ∈ ws, w.eligible ≠ true) → unblocked = [])

/-- A canonical `notify_one`: unblocks the first eligible waiting operation,
if any. -/
def notifyOneModel (ws : List Waiter) : List Waiter :=
  match ws.find? (·.eligible) with
  | some w => [w]
  | none => []

/-- A canonical `notify_all`: unblocks every eligible waiting operation. -/
def notifyAllModel (ws : List Waiter) : List Waiter := ws.filter (·.eligible)

theorem notifyOneModel_spec (ws : List Waiter) : NotifyOneEffect ws (notifyOneModel ws) := by
  cases hf : ws.find? (·.eligible) with
  | some w =>
    have hmem : w ∈ ws := List.mem_of_find?_eq_some hf
    have hel : w.eligible = true := List.find?_some hf
    simp only [notifyOneModel, hf]
    refine ⟨fun _ => ⟨List.cons_ne_nil w _, fun x hx => by
      obtain rfl := List.mem_singleton.1 hx
      exact ⟨hmem, hel⟩⟩, fun hall => absurd hel (hall w hmem)⟩
  | none =>
    simp only [notifyOneModel, hf]
    constructor
    · intro hex
      obtain ⟨x, hx, hx2⟩ := hex
      exact (List.find?_eq_none.1 hf x hx hx2).elim
    · intro _; rfl

theorem notifyAllModel_spec (ws : List Waiter) : NotifyAllEffect ws (notifyAllModel ws) := by
  refine ⟨fun _ w => List.mem_filter.trans (by simp [and_comm]), fun hall => ?_⟩
  exact List.filter_eq_nil_iff.2 hall

/-- Every waiting operation unblocked by `notify_one` is also unblocked by
`notify_all` on the same waiting operations. -/
theorem NotifyAllEffect.subset {ws : List Waiter} {uall uone : List Waiter}
    (h₁ : NotifyAllEffect ws uall) (h₂ : NotifyOneEffect ws uone) : ∀ w ∈ uone, w ∈ uall := by
  intro w hw
  unfold NotifyAllEffect at h₁
  unfold NotifyOneEffect at h₂
  by_cases hex : ∃ w ∈ ws, w.eligible = true
  · exact (h₁.1 hex w).mpr ((h₂.1 hex).2 w hw)
  · have hall : ∀ w ∈ ws, w.eligible ≠ true := fun a ha h => hex ⟨a, ha, h⟩
    rw [h₂.2 hall] at hw
    exact absurd hw (by simp)
end CppStd.Threads.Part03
