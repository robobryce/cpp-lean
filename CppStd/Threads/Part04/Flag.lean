import CppStd.Threads.Part04.Exec

/-!
# [atomics.flag] Flag type and operations

The abstract state of `std::atomic_flag` is a `FlagState` (set or clear). Each
member function and each non-member function is specified by a `FlagOp`
(precondition, effect on the state, return value, memory effect); `wait` and
the notifying operations are specified separately ([atomics.wait]).
-/

set_option linter.unusedSectionVars false

namespace CppStd.Threads.Part04

/-! ## [atomics.flag]/1–2: the type and its synopsis -/

/-- The two states of an `atomic_flag` object: set and clear ([atomics.flag]/2). -/
inductive FlagState where
  /-- The clear state: `test` returns `false`. -/
  | clear
  /-- The set state: `test` returns `true`. -/
  | set
  deriving Repr, DecidableEq, Inhabited

/-- The `bool` that `test` returns for the state. -/
def FlagState.toBool : FlagState → Bool
  | .clear => false | .set => true

theorem FlagState.toBool_eq_true_iff {s : FlagState} : s.toBool = true ↔ s = .set := by
  cases s <;> simp [FlagState.toBool]

theorem FlagState.toBool_eq_false_iff {s : FlagState} : s.toBool = false ↔ s = .clear := by
  cases s <;> simp [FlagState.toBool]

/-- Kinds of access an atomic operation performs ([intro.races]/3). -/
inductive AccessKind where
  /-- A load: reads the value. -/
  | load
  /-- A store: a modification. -/
  | store
  /-- An atomic read-modify-write operation. -/
  | rmw
  deriving Repr, DecidableEq, Inhabited

/-- The memory effect of an operation: the kind of access and the memory
order it is performed with ([atomics.order]/1). -/
structure AtomicAccess where
  kind : AccessKind
  order : MemoryOrder
  deriving Repr, DecidableEq

/-- [atomics.order]/1: a load operation with an acquire order performs an
acquire operation; a read-modify-write reads. -/
def AtomicAccess.performsAcquire (a : AtomicAccess) : Bool :=
  (a.kind ≠ .store) && a.order.performsAcquire

/-- [atomics.order]/1: a store operation with a release order performs a
release operation; a read-modify-write writes. -/
def AtomicAccess.performsRelease (a : AtomicAccess) : Bool :=
  (a.kind ≠ .load) && a.order.performsRelease

/-- [atomics.order]/4: the operation is a `memory_order::seq_cst` operation. -/
def AtomicAccess.isSeqCst (a : AtomicAccess) : Bool := a.order.isSeqCst

/-- The operations on an `atomic_flag` object with a memory-order parameter
([atomics.flag]). -/
inductive FlagOpKind where
  | test | test_and_set | clear | wait | notify_one | notify_all
  deriving Repr, DecidableEq, Inhabited

/-- Specification of one state-transitioning `atomic_flag` operation
([structure.specifications]/3). -/
structure FlagOp where
  /-- Which operation. -/
  kind : FlagOpKind
  /-- *Expects*: the precondition ([structure.specifications]/3.4); a call
  violating it has undefined behavior. -/
  pre : Prop
  /-- *Effects*: the state of the object after the call, given the state before. -/
  next : FlagState → FlagState
  /-- *Returns*: the value returned, given the state of the object
  immediately before the effects; `none` for `void`. -/
  ret : FlagState → Option Bool
  /-- *Effects* on memory: the access performed and its order ("Memory is
  affected according to the value of `order`"). -/
  access : AtomicAccess

namespace FlagOp

/-- `true` if the operation performs an acquire operation on the flag. -/
def performsAcquire (op : FlagOp) : Bool := op.access.performsAcquire
/-- `true` if the operation performs a release operation on the flag. -/
def performsRelease (op : FlagOp) : Bool := op.access.performsRelease
/-- `true` if the operation is a read-modify-write operation. -/
def isRMW (op : FlagOp) : Bool := op.access.kind == .rmw

/-- Running the operation on a state: the resulting state and return value. -/
def run (op : FlagOp) (s : FlagState) : FlagState × Option Bool := (op.next s, op.ret s)

/-- Running a sequence of operations one after another, each seeing the
state the previous one left. -/
def runAll : List FlagOp → FlagState → FlagState
  | [], s => s
  | op :: ops, s => runAll ops (op.next s)

end FlagOp

/-! ## [atomics.flag]/6–11: `test` -/

/-- `atomic_flag::test(order)`, `atomic_flag_test` and
`atomic_flag_test_explicit` ([atomics.flag]/6–11). -/
def test (order : MemoryOrder) : FlagOp where
  kind := .test
  pre := order.isLoadOrder = true
  next := id
  ret := fun s => some s.toBool
  access := ⟨.load, order⟩

/-- *Expects* ([atomics.flag]/8): `order` is `memory_order::relaxed`,
`memory_order::acquire` or `memory_order::seq_cst`. -/
theorem test_pre (order : MemoryOrder) : (test order).pre ↔
    order = .relaxed ∨ order = .acquire ∨ order = .seq_cst := by
  cases order <;> simp [test, MemoryOrder.isLoadOrder]

/-- *Returns* ([atomics.flag]/10): atomically, the value of the object. -/
theorem test_run (order : MemoryOrder) (s : FlagState) :
    (test order).run s = (s, some s.toBool) := by
  simp [FlagOp.run, test]

/-- A load: `test` performs an acquire operation exactly when `order` is an
acquire order ([atomics.order]/1) and never performs a release operation. -/
theorem test_performsAcquire (order : MemoryOrder) :
    (test order).performsAcquire = order.performsAcquire := by
  simp [FlagOp.performsAcquire, AtomicAccess.performsAcquire, test]

theorem test_performsRelease (order : MemoryOrder) : (test order).performsRelease = false := by
  simp [FlagOp.performsRelease, AtomicAccess.performsRelease, test]

theorem test_isRMW (order : MemoryOrder) : (test order).isRMW = false := by
  simp [FlagOp.isRMW, test]

/-- `test` does not modify the object. -/
theorem test_next (order : MemoryOrder) (s : FlagState) : (test order).next s = s := rfl

/-- For `atomic_flag_test` ([atomics.flag]/7), `order` is
`memory_order::seq_cst`. -/
def atomic_flag_test_order : MemoryOrder := .seq_cst

/-- The default order satisfies the precondition of `test`, of `clear` and
of `wait`. -/
theorem seq_cst_isLoadOrder : MemoryOrder.seq_cst.isLoadOrder = true := by decide
theorem seq_cst_isStoreOrder : MemoryOrder.seq_cst.isStoreOrder = true := by decide

/-! ## [atomics.flag]/12–13: `test_and_set` -/

/-- `atomic_flag::test_and_set(order)`, `atomic_flag_test_and_set` and
`atomic_flag_test_and_set_explicit` ([atomics.flag]/12–13). No precondition
is stated for it. -/
def test_and_set (order : MemoryOrder) : FlagOp where
  kind := .test_and_set
  pre := True
  next := fun _ => .set
  ret := fun s => some s.toBool
  access := ⟨.rmw, order⟩

/-- *Effects* ([atomics.flag]/12): atomically sets the value to `true`
(the set state). -/
theorem test_and_set_next (order : MemoryOrder) (s : FlagState) :
    (test_and_set order).next s = .set := rfl

/-- *Returns* ([atomics.flag]/13): atomically, the value of the object
immediately before the effects. -/
theorem test_and_set_run (order : MemoryOrder) (s : FlagState) :
    (test_and_set order).run s = (.set, some s.toBool) := rfl

/-- These operations are atomic read-modify-write operations
([atomics.flag]/12, [intro.multithread]). -/
theorem test_and_set_isRMW (order : MemoryOrder) : (test_and_set order).isRMW = true := by
  simp [FlagOp.isRMW, test_and_set]

/-- A read-modify-write both reads (acquire) and writes (release)
([atomics.order]/1). -/
theorem test_and_set_performsAcquire (order : MemoryOrder) :
    (test_and_set order).performsAcquire = order.performsAcquire := by
  simp [FlagOp.performsAcquire, AtomicAccess.performsAcquire, test_and_set]

theorem test_and_set_performsRelease (order : MemoryOrder) :
    (test_and_set order).performsRelease = order.performsRelease := by
  simp [FlagOp.performsRelease, AtomicAccess.performsRelease, test_and_set]

/-- Every memory order is accepted by `test_and_set`. -/
theorem test_and_set_pre (order : MemoryOrder) : (test_and_set order).pre := trivial

/-- Calling `test_and_set` twice in a row returns `false` then `true`: the
first call observes the clear state of a default-initialized flag and sets
it, the second observes the set state. -/
example : (test_and_set .seq_cst).run .clear = (.set, some false) := by decide
example : (test_and_set .seq_cst).run .set = (.set, some true) := by decide

/-! ## [atomics.flag]/14–16: `clear` -/

/-- `atomic_flag::clear(order)`, `atomic_flag_clear` and
`atomic_flag_clear_explicit` ([atomics.flag]/14–16). -/
def clear (order : MemoryOrder) : FlagOp where
  kind := .clear
  pre := order.isStoreOrder = true
  next := fun _ => .clear
  ret := fun _ => none
  access := ⟨.store, order⟩

/-- *Expects* ([atomics.flag]/15): `order` is `memory_order::relaxed`,
`memory_order::release` or `memory_order::seq_cst`. -/
theorem clear_pre (order : MemoryOrder) : (clear order).pre ↔
    order = .relaxed ∨ order = .release ∨ order = .seq_cst := by
  cases order <;> simp [clear, MemoryOrder.isStoreOrder]

/-- *Effects* ([atomics.flag]/16): atomically sets the value to `false`
(the clear state); nothing is returned. -/
theorem clear_run (order : MemoryOrder) (s : FlagState) :
    (clear order).run s = (.clear, none) := rfl

/-- A store: `clear` performs a release operation exactly when `order` is a
release order ([atomics.order]/1) and never performs an acquire operation. -/
theorem clear_performsRelease (order : MemoryOrder) :
    (clear order).performsRelease = order.performsRelease := by
  simp [FlagOp.performsRelease, AtomicAccess.performsRelease, clear]

theorem clear_performsAcquire (order : MemoryOrder) : (clear order).performsAcquire = false := by
  simp [FlagOp.performsAcquire, AtomicAccess.performsAcquire, clear]

theorem clear_isRMW (order : MemoryOrder) : (clear order).isRMW = false := by
  simp [FlagOp.isRMW, clear]

/-- `acquire` is not a valid order for `clear`: a call with it has
undefined behavior ([structure.specifications]/3.4). -/
example : (clear .acquire).pre ↔ False := by simp [clear, MemoryOrder.isStoreOrder]

/-- Classic test-and-set usage: `test_and_set` then `clear` leaves the flag
clear, and a following `test` returns `false`. -/
example :
    FlagOp.runAll [test_and_set .seq_cst, clear .seq_cst, test .seq_cst] .clear = .clear := by
  decide

/-- `test_and_set` followed by `test` yields `true`. -/
example (s : FlagState) : ((test .relaxed).run ((test_and_set .relaxed).next s)).2 = some true := by
  cases s <;> rfl

/-! ## Preconditions and undefined behavior -/

/-- [structure.specifications]/3.4: violation of a precondition results in
undefined behavior. -/
structure Precondition where
  /-- The condition the function assumes to hold whenever it is called. -/
  holds : Prop
  /-- The behavior of a call that violates it. -/
  onViolation : BehaviorClass := .undefined

/-- Every `atomic_flag` operation's precondition is well-formed in the sense
of [structure.specifications]: it is a precondition with the stated
consequence. -/
def opPrecondition (op : FlagOp) : Precondition := { holds := op.pre }

theorem opPrecondition_violation (op : FlagOp) : (opPrecondition op).onViolation = .undefined := rfl

/-- The precondition of an operation holds for every order it accepts; the
default argument `memory_order::seq_cst` of every member function of
`atomic_flag` satisfies its precondition. -/
theorem default_orders_satisfy_preconditions :
    (test atomic_flag_test_order).pre ∧ (test_and_set .seq_cst).pre ∧ (clear .seq_cst).pre := by
  refine ⟨?_, test_and_set_pre _, ?_⟩
  · simp [test, atomic_flag_test_order, MemoryOrder.isLoadOrder]
  · simp [clear, MemoryOrder.isStoreOrder]

/-- The order that `atomic_flag_test`, `atomic_flag_test_and_set` and
`atomic_flag_clear` use: `memory_order::seq_cst` ([atomics.flag]/7). -/
theorem nonMember_default_orders :
    atomic_flag_test_order = .seq_cst := rfl

end CppStd.Threads.Part04
