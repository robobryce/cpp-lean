import CppStd.Threads.Part02.RefGeneral

/-!
# [atomics.ref.ops] Operations

Specification of every member of `atomic_ref<T>` ([atomics.ref.ops]) on an
abstract state: the referenced value. Preconditions ("expects"), constraints,
effects and return values are relations; "memory is affected according to
`order`" is the synchronization classification of [atomics.order]/1.
-/

namespace CppStd.Threads.Part02

/-! ## The abstract state and value representations -/

/-- Equality of value representations ([basic.types]) of values of the value
type: `compare_exchange` compares value representations, not values. -/
structure RepEq (A : Type) where
  /-- Two values have the same value representation. -/
  same : A → A → Prop
  same_refl : ∀ a, same a a
  same_symm : ∀ a b, same a b → same b a
  same_trans : ∀ a b c, same a b → same b c → same a c

/-- The abstract state of the object referenced by an `atomic_ref` with value
type `A`: its value. -/
abbrev RefState (A : Type) := A

/-- The `expected` argument of `compare_exchange` is passed by reference and
may be modified; an operation maps a state and an `expected` value to a
result, a new `expected` value and a new state. -/
abbrev OpOutcome (A R : Type) := R × A × RefState A

/-! ## Memory effects -/

/-- [atomics.order]/1: how memory is affected by an operation with a given
order: a store performs a release operation on the memory location when its
order includes a release; a load performs an acquire operation when its order
includes an acquire. -/
def MemoryAffected (isStore : Bool) (order : MemoryOrder) : Prop :=
  if isStore then order.storeReleases = true ∨ order = .relaxed else
    order.loadAcquires = true ∨ order = .relaxed

/-- A store with a release order performs a release operation. -/
theorem MemoryAffected_store_release {order : MemoryOrder} (h : order.storeReleases = true) :
    MemoryAffected true order := by
  simp [MemoryAffected, h]

/-- A load with an acquire order performs an acquire operation. -/
theorem MemoryAffected_load_acquire {order : MemoryOrder} (h : order.loadAcquires = true) :
    MemoryAffected false order := by
  simp [MemoryAffected, h]

/-- A relaxed operation affects memory only in the relaxed sense. -/
theorem MemoryAffected_relaxed (isStore : Bool) : MemoryAffected isStore .relaxed := by
  cases isStore <;> simp [MemoryAffected]

/-- The orders allowed for a store make memory affected according to the order. -/
theorem MemoryAffected_of_storeOrder {order : MemoryOrder} (h : order.isStoreOrder = true) :
    MemoryAffected true order := by
  cases order with
  | relaxed => exact Or.inr rfl
  | release | seqCst => exact Or.inl rfl
  | acquire | acqRel => exact Bool.noConfusion h

/-- The orders allowed for a load make memory affected according to the order. -/
theorem MemoryAffected_of_loadOrder {order : MemoryOrder} (h : order.isLoadOrder = true) :
    MemoryAffected false order := by
  cases order with
  | relaxed => exact Or.inr rfl
  | acquire | seqCst => exact Or.inl rfl
  | release | acqRel => exact Bool.noConfusion h

/-- [atomics.order]/4: memory is affected according to `order` for a
read-modify-write operation: the order's constraints apply in the direction(s)
they constrain (`acq_rel`/`seq_cst`: both; `release`: store; `acquire`: load;
`relaxed`: nothing). -/
def MemoryAffectedRMW (order : MemoryOrder) : Prop :=
  MemoryAffected true order ∨ MemoryAffected false order

theorem MemoryAffectedRMW_relaxed : MemoryAffectedRMW .relaxed := Or.inl (MemoryAffected_relaxed true)

theorem MemoryAffectedRMW_of_storeOrder {order : MemoryOrder} (h : order.isStoreOrder = true) :
    MemoryAffectedRMW order := Or.inl (MemoryAffected_of_storeOrder h)

theorem MemoryAffectedRMW_of_loadOrder {order : MemoryOrder} (h : order.isLoadOrder = true) :
    MemoryAffectedRMW order := Or.inr (MemoryAffected_of_loadOrder h)

/-- Every `memory_order` is usable by a read-modify-write operation. -/
theorem MemoryAffectedRMW_all (order : MemoryOrder) : MemoryAffectedRMW order := by
  cases order <;> simp [MemoryAffectedRMW, MemoryAffected, MemoryOrder.storeReleases, MemoryOrder.loadAcquires]

/-! ## [atomics.ref.ops]/1–3: alignment and lock-freedom -/

/-- [atomics.ref.ops]/1: `required_alignment` is at least `alignof(T)`. -/
theorem requiredAlignment_ge (I : AtomicImpl) (T : QualType) : I.alignof T ≤ I.requiredAlignment T :=
  I.requiredAlignment_ge T

/-- The rule of [atomics.ref.ops]/1 and /3: the value is the same for every
type `U` similar to `T`, as for `atomic_ref<remove_cv_t<U>>`. -/
def SimilarInvariance {α : Type} (f : QualType → α) (similar : QualType → QualType → Prop) : Prop :=
  ∀ T U, similar T U → f T = f U.removeCV

/-- [atomics.ref.ops]/1: for any type `U` similar to `T`, the value of
`required_alignment` is the same as `atomic_ref<remove_cv_t<U>>::required_alignment`,
given the implementation respects similarity. -/
theorem requiredAlignment_similar (I : AtomicImpl) (traits : RefTraits) (T U : QualType)
    (hs : SimilarInvariance I.requiredAlignment traits.similar) (h : traits.similar T U) :
    I.requiredAlignment T = I.requiredAlignment U.removeCV := hs T U h

/-- [atomics.ref.ops]/3: `is_always_lock_free` is `true` iff the
`atomic_ref` type's operations are always lock-free. -/
def AlwaysLockFree (I : AtomicImpl) (T : QualType) : Prop := I.refAlwaysLockFree T = true

theorem refAlwaysLockFree_similar (I : AtomicImpl) (traits : RefTraits) (T U : QualType)
    (hs : SimilarInvariance I.refAlwaysLockFree traits.similar) (h : traits.similar T U) :
    I.refAlwaysLockFree T = I.refAlwaysLockFree U.removeCV := hs T U h

/-- [atomics.ref.ops]/4: `is_lock_free()` returns `true` if operations on all
objects of the type `atomic_ref<T>` are lock-free, `false` otherwise. The
lock-free property is per object; the result is the conjunction over objects. -/
structure LockFreeObjects (Obj : Type) where
  /-- Whether operations on the object are lock-free. -/
  lockFree : Obj → Bool

/-- The result of `is_lock_free()` for a type. -/
def LockFreeObjects.isLockFree (L : LockFreeObjects Obj) (objs : List Obj) : Bool :=
  objs.all L.lockFree

/-- `is_lock_free()` is `true` exactly when every object is lock-free. -/
theorem LockFreeObjects.isLockFree_iff (L : LockFreeObjects Obj) (objs : List Obj) :
    L.isLockFree objs = true ↔ ∀ o ∈ objs, L.lockFree o = true := List.all_eq_true

/-- If the type is always lock-free, every object is lock-free, so
`is_lock_free()` is `true`. -/
theorem LockFreeObjects.isLockFree_of_always (L : LockFreeObjects Obj) (objs : List Obj)
    (h : ∀ o, L.lockFree o = true) : L.isLockFree objs = true := by
  rw [L.isLockFree_iff]
  exact fun o _ => h o

/-- [atomics.ref.ops]/2 (note): an implementation may raise
`required_alignment` above `alignof(T)` so that operations on *all* objects
of type `atomic_ref<T>` are lock-free, i.e. `is_always_lock_free` holds. -/
def RaisedAlignmentForLockFree (I I' : AtomicImpl) (T : QualType) : Prop :=
  I.alignof T ≤ I.requiredAlignment T ∧
    I.requiredAlignment T ≤ I'.requiredAlignment T ∧
    I'.refAlwaysLockFree T = true ∧ I'.alignof = I.alignof

/-- A raised alignment that makes every object of the type lock-free: given a
per-object lock-free property that holds for all objects aligned to the raised
value, `is_lock_free()` is `true` for every set of objects. -/
theorem raisedAlignment_isLockFree (I I' : AtomicImpl) (T : QualType) (L : LockFreeObjects Obj)
    (_h : RaisedAlignmentForLockFree I I' T)
    (hl : ∀ o : Obj, L.lockFree o = true) (objs : List Obj) :
    L.isLockFree objs = true := L.isLockFree_of_always objs hl

/-! ## [atomics.ref.ops]/5–9: constructors -/

/-- The referenced object is aligned to `required_alignment` (precondition of
the constructor). -/
def AlignedTo (I : AtomicImpl) (T : QualType) (alignOfObj : Nat) : Prop :=
  I.requiredAlignment T ≤ alignOfObj

/-- [atomics.ref.ops]/5–7 `atomic_ref(T& obj)`: expects the referenced object
aligned to `required_alignment`; ensures `*this` references `obj`; throws
nothing. -/
structure CtorSpec (Obj : Type) where
  /-- The object referenced after construction. -/
  refs : Obj → Obj → Prop
  refs_refl : ∀ o, refs o o
  /-- Throws: the constructor is `noexcept` and throws nothing. -/
  throws : Prop := False

/-- The precondition and postcondition of `atomic_ref(T& obj)`: after
construction `*this` references `obj`. -/
def CtorSpec.ok (E : AtomicModel) (T : QualType) (c : CtorSpec E.Obj) (obj : E.Obj)
    (r : AtomicRef E T) : Prop :=
  c.refs r.ref obj

/-- [atomics.ref.ops]/8: the copy constructor ensures `*this` references the
object referenced by `ref`. -/
def CtorSpec.copy_ok (E : AtomicModel) (T : QualType) (c : CtorSpec E.Obj) (ref r : AtomicRef E T) : Prop :=
  c.refs r.ref ref.ref

/-- [atomics.ref.ops]/9: the converting constructor: `T` and `U` are similar
types and `is_convertible_v<U*, T*>` is `true`; ensures `*this` references the
object referenced by `ref`. -/
def ConvertingCtorConstraints (traits : RefTraits) (T U : QualType) : Prop :=
  traits.similar T U ∧ traits.isConvertiblePtr U T

/-- The constraints are symmetric in the sense that `T` and `U` are similar in
either order. -/
theorem ConvertingCtorConstraints_symm (traits : RefTraits) (T U : QualType)
    (h : ConvertingCtorConstraints traits T U) : traits.similar U T :=
  traits.similar_symm T U h.1

/-! ## [atomics.ref.ops]/10–12: `store`, `operator=` -/

/-- [atomics.ref.ops]/10: `store(desired, order)`: atomically replaces the value
referenced by `*ptr` with `desired`; memory is affected according to `order`. -/
def StoreSpec (desired : A) (order : MemoryOrder) (s s' : RefState A) : Prop :=
  s' = desired ∧ MemoryAffected true order

/-- After a store the state is `desired`, whatever the earlier state. -/
theorem StoreSpec_of (desired : A) (order : MemoryOrder) (h : MemoryAffected true order)
    (s : RefState A) : StoreSpec desired order s desired := ⟨rfl, h⟩

/-- The store orders ([atomics.ref.ops]/10 expects). -/
theorem StoreSpec_memory_of_storeOrder (desired : A) (order : MemoryOrder)
    (h : order.isStoreOrder = true) (s : RefState A) : StoreSpec desired order s desired :=
  ⟨rfl, MemoryAffected_of_storeOrder h⟩

/-- [atomics.ref.ops]/11: `operator=(desired)` is equivalent to
`store(desired); return desired;`: the state becomes `desired` with order
`seq_cst` and the result is `desired`. -/
def AssignSpec_ok (desired : A) (s s' : RefState A) (result : A) : Prop :=
  StoreSpec desired .seqCst s s' ∧ result = desired

/-- `operator=` returns its argument and leaves it in the object. -/
theorem AssignSpec_ok_iff (desired : A) (s' : RefState A) (result : A) :
    AssignSpec_ok desired s s' result ↔ s' = desired ∧ result = desired := by
  constructor
  · intro h
    exact ⟨h.1.1, h.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, MemoryAffected_store_release rfl⟩, h2⟩

/-! ## [atomics.ref.ops]/13–15: `load`, `operator value_type` -/

/-- [atomics.ref.ops]/13: `load(order)`: memory is affected according to
`order`; atomically returns the value referenced by `*ptr`. -/
def LoadSpec (order : MemoryOrder) (s : RefState A) (result : A) : Prop :=
  result = s ∧ MemoryAffected false order

/-- [atomics.ref.ops]/15: `operator value_type()` is equivalent to
`return load();`. -/
theorem LoadSpec_conv (order : MemoryOrder) (s : RefState A) (result : A)
    (h : LoadSpec order s result) : LoadSpec .seqCst s result :=
  ⟨h.1, MemoryAffected_load_acquire rfl⟩

/-! ## [atomics.ref.ops]/16: `exchange` -/

/-- [atomics.ref.ops]/16: `exchange(desired, order)`: atomically replaces the
value referenced by `*ptr` with `desired`; memory is affected according to
`order`; it is an atomic read-modify-write operation; returns the value
immediately before the effects. -/
def ExchangeSpec (desired : A) (order : MemoryOrder) (s s' : RefState A) (result : A) : Prop :=
  s' = desired ∧ result = s ∧ MemoryAffectedRMW order

/-- `exchange` is a read-modify-write: it both reads and writes. -/
theorem ExchangeSpec_rmw (desired : A) (order : MemoryOrder) (s s' : RefState A) (result : A)
    (h : ExchangeSpec desired order s s' result) : s' = desired ∧ result = s := ⟨h.1, h.2.1⟩

/-! ## [atomics.ref.ops]/17–20: `compare_exchange_weak` / `compare_exchange_strong` -/

/-- [atomics.ref.ops]/18: the failure order derived when only one
`memory_order` argument is supplied: `success` is `order` and `failure` is
`order` with `acq_rel` replaced by `acquire` and `release` by `relaxed`. -/
def casOrders (order : MemoryOrder) : MemoryOrder × MemoryOrder :=
  (order, order.failureOrderOf)

/-- The derived failure order is one of `relaxed`, `acquire`, `seq_cst`. -/
theorem casOrders_failure_loadOrder (order : MemoryOrder) :
    (casOrders order).2.isLoadOrder = true := MemoryOrder.failureOrderOf_isLoadOrder order

/-- [atomics.ref.ops]/18: the comparison of the value representation of the
object's value with `expected`. -/
def casCompare (rep : RepEq A) (s : RefState A) (expected : A) : Prop := rep.same s expected

/-- The possible outcomes of a compare-and-exchange on state `s` with
`expected` and `desired`: `(result, expected', state')`. -/
inductive casOutcomes (rep : RepEq A) (weak : Bool) (s : RefState A) (expected desired : A) :
    Bool × A × RefState A → Prop where
  /-- Comparison true: the object is replaced by `desired`, `expected` is
  unchanged, the result is `true`. -/
  | success (h : rep.same s expected) : casOutcomes rep weak s expected desired (true, expected, desired)
  /-- Comparison false: the object is unchanged, `expected` is replaced by the
  value read, the result is `false`. -/
  | failure (h : ¬ rep.same s expected) : casOutcomes rep weak s expected desired (false, s, s)
  /-- Remarks: a weak operation may fail spuriously even when the value
  representations compare equal. -/
  | spurious (w : weak = true) (h : rep.same s expected) :
      casOutcomes rep weak s expected desired (false, expected, s)

/-- [atomics.ref.ops]/17–18: specification of `compare_exchange_weak` /
`compare_exchange_strong`: the outcome is one of the possible outcomes, and
memory is affected according to `success` if the comparison is `true` and
according to `failure` otherwise. -/
def CompareExchangeSpec (rep : RepEq A) (weak : Bool) (expected desired : A)
    (success failure : MemoryOrder) (s : RefState A) (out : OpOutcome A Bool) : Prop :=
  casOutcomes rep weak s expected desired out ∧
    MemoryAffected (out.1 = true) (if out.1 then success else failure)

/-- A strong compare-and-exchange succeeds exactly when the value
representations compare equal, and leaves `expected` unchanged then. -/
theorem CompareExchangeSpec_strong_success (rep : RepEq A) (expected desired : A)
    (success failure : MemoryOrder) (s : RefState A) (out : OpOutcome A Bool)
    (h : CompareExchangeSpec rep false expected desired success failure s out)
    (hs : rep.same s expected) : out = (true, expected, desired) := by
  rcases h.1 with _ | hf | ⟨w, _⟩
  · rfl
  · exact absurd hs hf
  · exact Bool.noConfusion w

/-- A compare-and-exchange that succeeds has equal value representations. -/
theorem CompareExchangeSpec_success_same (rep : RepEq A) (weak : Bool) (expected desired : A)
    (success failure : MemoryOrder) (s : RefState A) (out : OpOutcome A Bool)
    (h : CompareExchangeSpec rep weak expected desired success failure s out)
    (hr : out.1 = true) : rep.same s expected ∧ out.2.1 = expected ∧ out.2.2 = desired := by
  rcases h.1 with hs | _ | ⟨_, hs⟩
  · exact ⟨hs, rfl, rfl⟩
  · exact Bool.noConfusion hr
  · exact Bool.noConfusion hr

/-- A failed compare-and-exchange leaves the object unchanged. -/
theorem CompareExchangeSpec_failure_state (rep : RepEq A) (weak : Bool) (expected desired : A)
    (success failure : MemoryOrder) (s : RefState A) (out : OpOutcome A Bool)
    (h : CompareExchangeSpec rep weak expected desired success failure s out)
    (hr : out.1 = false) : out.2.2 = s := by
  rcases h.1 with _ | _ | ⟨_, _⟩
  · exact Bool.noConfusion hr
  · rfl
  · rfl

/-- A strong failed compare-and-exchange writes the value read into `expected`. -/
theorem CompareExchangeSpec_failure_expected_strong (rep : RepEq A) (expected desired : A)
    (success failure : MemoryOrder) (s : RefState A) (out : OpOutcome A Bool)
    (h : CompareExchangeSpec rep false expected desired success failure s out)
    (hr : out.1 = false) : out.2.1 = s ∧ ¬ rep.same s expected := by
  rcases h.1 with _ | hf | ⟨w, _⟩
  · exact Bool.noConfusion hr
  · exact ⟨rfl, hf⟩
  · exact Bool.noConfusion w

/-- A weak failed compare-and-exchange leaves `expected` unchanged (spurious
failure) or writes the value read. -/
theorem CompareExchangeSpec_failure_expected_weak (rep : RepEq A) (expected desired : A)
    (success failure : MemoryOrder) (s : RefState A) (out : OpOutcome A Bool)
    (h : CompareExchangeSpec rep true expected desired success failure s out)
    (hr : out.1 = false) : out.2.1 = expected ∨ (out.2.1 = s ∧ ¬ rep.same s expected) := by
  rcases h.1 with _ | hf | ⟨_, _⟩
  · exact Bool.noConfusion hr
  · exact Or.inr ⟨rfl, hf⟩
  · exact Or.inl rfl

/-- On success memory is affected according to `success`. -/
theorem CompareExchangeSpec_memory (rep : RepEq A) (weak : Bool) (expected desired : A)
    (success failure : MemoryOrder) (s : RefState A) (out : OpOutcome A Bool)
    (h : CompareExchangeSpec rep weak expected desired success failure s out) :
    MemoryAffected (out.1 = true) (if out.1 then success else failure) := h.2

/-! ## [atomics.ref.ops]/21–22: `wait` -/

/-- [atomics.ref.ops]/21: `wait(old, order)` repeatedly: evaluates
`load(order)`, compares its value representation with that of `old`; if they
compare unequal, returns; otherwise blocks until unblocked by an atomic
notifying operation or spuriously. With fuel `n`, the function returns the
step at which it returns, or `none` if the fuel runs out. `differs x old` is
the comparison of value representations; `loadAt k` is the value loaded at
step `k`; `unblockedAt k` tells whether the block at step `k` ended. -/
def waitFuel (differs : A → A → Bool) (old : A) (loadAt : Nat → A) (unblockedAt : Nat → Bool) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, step =>
      if differs (loadAt step) old then some step
      else if unblockedAt step then waitFuel differs old loadAt unblockedAt fuel (step + 1) else none

/-- `wait` returns at the first step whose loaded value has a different value
representation from `old`, provided every earlier blocking phase was unblocked. -/
theorem waitFuel_returns (differs : A → A → Bool) (old : A) (loadAt : Nat → A)
    (unblockedAt : Nat → Bool) (k : Nat) :
    (∀ start, (∀ i < k, differs (loadAt (start + i)) old = false ∧ unblockedAt (start + i) = true) →
      differs (loadAt (start + k)) old = true →
      waitFuel differs old loadAt unblockedAt (k + 1) start = some (start + k)) := by
  induction k with
  | zero =>
      intro start _ hne
      show (if differs (loadAt (start + 0)) old = true then some (start + 0) else _) = some (start + 0)
      rw [if_pos hne]
  | succ k ih =>
      intro start hk hne
      have h0 := hk 0 (Nat.zero_lt_succ k)
      simp only [Nat.add_zero] at h0
      rw [waitFuel]
      simp only [h0.1, Bool.false_eq_true, Bool.false_and, if_false, h0.2, if_true]
      rw [ih (start + 1) (fun i hi => (by rw [Nat.add_right_comm]; exact hk (i + 1) (by omega)))]
      congr 1
      omega
      rw [Nat.add_right_comm]
      exact hne

/-- A returned step has a loaded value with a different value representation
from `old`. -/
theorem waitFuel_of_eq_some (differs : A → A → Bool) (old : A) (loadAt : Nat → A)
    (unblockedAt : Nat → Bool) (n s k : Nat)
    (h : waitFuel differs old loadAt unblockedAt n s = some k) :
    s ≤ k ∧ k - s < n ∧ differs (loadAt k) old = true := by
  induction n generalizing s k with
  | zero => simp [waitFuel] at h
  | succ n ih =>
      rw [waitFuel] at h
      by_cases hc : differs (loadAt s) old = true
      · rw [if_pos hc] at h
        cases h
        exact ⟨Nat.le_refl s, by omega, hc⟩
      · rw [if_neg hc] at h
        by_cases hu : unblockedAt s = true
        · rw [if_pos hu] at h
          match ih (s + 1) k h with
          | ⟨h1, h2, h3⟩ => exact ⟨by omega, by omega, h3⟩
        · rw [if_neg hu] at h
          cases h

/- Example: `wait` with `old = 1` blocks while the value is 1 (each block
ended by a notification) and returns when the value changes to 2 (step 2). -/
#guard waitFuel (fun a b : Int => a != b) 1 (fun k => if k < 2 then 1 else 2) (fun _ => true) 5 0 = some 2
#guard waitFuel (fun a b : Int => a != b) 1 (fun _ => 1) (fun _ => true) 0 0 = none
#guard waitFuel (fun a b : Int => a != b) 1 (fun _ => 1) (fun _ => false) 5 0 = none

/-! ## [atomics.ref.ops]/23–26: `notify_one`, `notify_all` -/

/-- [atomics.ref.ops]/23–26: `notify_one()` and `notify_all()` are atomic
notifying operations on `*ptr` (remarks) with the effects of [atomics.wait]. -/
def NotifySpec (E : AtomicModel) (n : E.Op) (all : Bool) : Prop :=
  E.isAtomic n ∧ (if all then E.NotifyAllEffect n else E.NotifyOneEffect n)

/-- `notify_all` satisfies the `notify_one` effect. -/
theorem NotifySpec_all_implies_one (E : AtomicModel) (n : E.Op)
    (h : NotifySpec E n true) : NotifySpec E n false := by
  refine ⟨h.1, ?_⟩
  simp only [NotifySpec, Bool.false_eq_true, ite_false] at h ⊢
  simpa using E.NotifyAllEffect_includes_one n (by simpa using h.2)

/-- [atomics.ref.ops]/25: if the operation returns `true` it is an atomic
read-modify-write operation on the object (memory affected according to
`success`); otherwise it is an atomic load operation (memory affected
according to `failure`). -/
def casOperationClass (out : OpOutcome A Bool) (success failure : MemoryOrder) : Prop :=
  if out.1 = true then MemoryAffectedRMW success else MemoryAffected false failure

/-- The compare-and-exchange specification entails its operation class. -/
theorem CompareExchangeSpec_class (rep : RepEq A) (weak : Bool) (expected desired : A)
    (success failure : MemoryOrder) (s : RefState A) (out : OpOutcome A Bool)
    (h : CompareExchangeSpec rep weak expected desired success failure s out) :
    casOperationClass out success failure := by
  unfold casOperationClass
  by_cases hr : out.1 = true
  · rw [if_pos hr]
    exact MemoryAffectedRMW_all success
  · rw [if_neg hr]
    have hf : out.1 = false := by
      cases h' : out.1
      · rfl
      · exact absurd h' hr
    have h2 := h.2
    rw [hf] at h2
    simpa using h2

/-- [atomics.ref.ops]/27 (remarks): a weak compare-and-exchange may fail
spuriously: the spurious outcome satisfies the specification. -/
theorem CompareExchangeSpec_spurious (rep : RepEq A) (expected desired : A)
    (success failure : MemoryOrder) (s : RefState A)
    (h : rep.same s expected) (hm : MemoryAffected false failure) :
    CompareExchangeSpec rep true expected desired success failure s (false, expected, s) :=
  ⟨casOutcomes.spurious rfl h, hm⟩

/-- [atomics.ref.ops]/27: a strong compare-and-exchange never fails when the
value representations compare equal. -/
theorem CompareExchangeSpec_strong_no_spurious (rep : RepEq A) (expected desired : A)
    (success failure : MemoryOrder) (s : RefState A) (out : OpOutcome A Bool)
    (h : CompareExchangeSpec rep false expected desired success failure s out)
    (hr : out.1 = false) : ¬ rep.same s expected := by
  exact (CompareExchangeSpec_failure_expected_strong rep expected desired success failure s out h hr).2

/-! ## [atomics.ref.ops]/28–30: `wait` as an atomic waiting operation -/

/-- [atomics.ref.ops]/30 (remarks): `wait(old, order)` is an atomic waiting
operation on the object referenced by `*ptr`; its precondition is a load
order ([atomics.ref.ops]/28). -/
def WaitSpec (E : AtomicModel) (w : E.Op) (obj : E.Obj) (order : MemoryOrder) : Prop :=
  order.isLoadOrder = true ∧ E.IsAtomicWaitingOperation w ∧ E.objOf w = some obj

theorem WaitSpec_intro (E : AtomicModel) (w : E.Op) (obj : E.Obj) (order : MemoryOrder)
    (ho : order.isLoadOrder = true) (hw : E.IsAtomicWaitingOperation w)
    (hm : E.objOf w = some obj) : WaitSpec E w obj order := ⟨ho, hw, hm⟩

/-- A `wait` with a load order is an atomic waiting operation. -/
theorem WaitSpec_waiting (E : AtomicModel) (w : E.Op) (obj : E.Obj) (order : MemoryOrder)
    (h : WaitSpec E w obj order) : E.IsAtomicWaitingOperation w := h.2.1

/-- The `wait` loop ([atomics.ref.ops]/29) returns only when the loaded value
differs in value representation from `old`: a step that returns at `k` with
fuel running from `s` has `differs (loadAt k) old`. -/
theorem wait_spec_returns_on_difference (differs : A → A → Bool) (old : A) (loadAt : Nat → A)
    (unblockedAt : Nat → Bool) (n s k : Nat)
    (h : waitFuel differs old loadAt unblockedAt n s = some k) : differs (loadAt k) old = true :=
  (waitFuel_of_eq_some differs old loadAt unblockedAt n s k h).2.2


/-! ## [atomics.ref.ops]/31–36: `notify_one` / `notify_all` as notifying operations -/

/-- Unblocking soundness: every waiting operation that `n` unblocks is an
atomic waiting operation on the same object `M` (part of the meaning of an
atomic notifying operation, [atomics.wait]/1). -/
def UnblocksSound (E : AtomicModel) (n : E.Op) (M : E.Obj) : Prop :=
  ∀ w, E.unblocks n w → E.IsAtomicWaitingOperation w ∧ E.objOf w = some M

/-- [atomics.ref.ops]/33, /36 (remarks): a `notify_one` / `notify_all` call on
`*ptr` whose unblocking is sound is an atomic notifying operation on `*ptr`. -/
theorem NotifySpec_notifying (E : AtomicModel) (n : E.Op) (obj : E.Obj) (all : Bool)
    (hm : E.objOf n = some obj) (hs : UnblocksSound E n obj)
    (h : NotifySpec E n all) : E.IsAtomicNotifyingOperation n :=
  ⟨h.1, obj, hm, hs⟩

/-- The `notify` effects are about the object of the call. -/
theorem NotifySpec_objOf (E : AtomicModel) (n : E.Op) (all : Bool)
    (h : NotifySpec E n all) : ∃ M, E.objOf n = some M := by
  rw [NotifySpec] at h
  rcases h with ⟨_, h2⟩
  cases hb : all
  · rw [hb, if_neg (by decide)] at h2
    exact ⟨_, (Exists.choose_spec h2).1⟩
  · rw [hb, if_pos rfl] at h2
    exact ⟨_, (Exists.choose_spec (E.NotifyAllEffect_includes_one n h2)).1⟩

/-! ## [atomics.ref.ops]/37: `address` -/

/-- [atomics.ref.ops]/27: `address()` returns `ptr`. -/
def AddressSpec (r : AtomicRef E T) (a : E.Obj) : Prop := a = r.ref

/-- `address()` returns the referenced object. -/
theorem AddressSpec_intro (r : AtomicRef E T) : AddressSpec r r.ref := rfl

end CppStd.Threads.Part02
