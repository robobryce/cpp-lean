import CppStd.Future.Part01.Filesystems

/-!
# [depr.atomics], [depr.atomics.general], [depr.atomics.volatile],
# [depr.atomics.nonmembers], [depr.atomics.types.operations], [depr.atomics.order]
-/

namespace CppStd.Future.Part01

/-- The `std::memory_order` enumeration ([atomics.order]). -/
inductive MemoryOrder where
  /-- `relaxed` -/
  | relaxed
  /-- `consume` (deprecated, [depr.atomics.order]/1) -/
  | consume
  /-- `acquire` -/
  | acquire
  /-- `release` -/
  | release
  /-- `acq_rel` -/
  | acq_rel
  /-- `seq_cst` -/
  | seq_cst
  deriving Repr, DecidableEq, Inhabited

/-- [depr.atomics.order]/1: the enumerator `consume = 1` in addition to
the enumerators of [atomics.order]. -/
def memoryOrderEnumerators : List (MemoryOrder × Nat) :=
  [(.relaxed, 0), (.consume, 1), (.acquire, 2), (.release, 3), (.acq_rel, 4), (.seq_cst, 5)]
#guard memoryOrderEnumerators.lookup .consume = some 1
#guard memoryOrderEnumerators.length = 6

/-- The deprecated inline variable `memory_order_consume`. -/
def memoryOrderConsume : MemoryOrder := .consume

/-- The meaning of `consume` is the meaning of `acquire`. -/
def MemoryOrder.meaning (m : MemoryOrder) : MemoryOrder :=
  match m with
  | .consume => .acquire
  | m => m

/-- `memory_order::consume` is allowed wherever `acquire` is allowed: an
API admits an ordering by its meaning. -/
def MemoryOrder.allowedIn (api : MemoryOrder → Bool) (m : MemoryOrder) : Bool := api m.meaning

/-- Wherever `acquire` is allowed, so is `consume`. -/
theorem MemoryOrder.consume_allowed_of_acquire (api : MemoryOrder → Bool) (h : api .acquire = true) :
    MemoryOrder.allowedIn api .consume = true := by
  simp [MemoryOrder.allowedIn, MemoryOrder.meaning, h]

/-- `consume` has the same meaning as `acquire`. -/
theorem MemoryOrder.consume_meaning : MemoryOrder.consume.meaning = .acquire := rfl

/-- `kill_dependency` ([depr.atomics.order]/2 Returns: `y`). -/
def kill_dependency {T : Type} (y : T) : T := y

/-- It returns `y`. -/
theorem kill_dependency_eq (y : T) : kill_dependency y = y := rfl

/-- It is `constexpr` and `noexcept`: it is a pure value function. -/
def kill_dependency_sig : String := "template<class T> constexpr T kill_dependency(T y) noexcept"
#guard kill_dependency_sig.endsWith "noexcept"

/-! ## [depr.atomics.general] General -/

/-- Entries of the header `<atomic>` synopsis additions. -/
inductive AtomicsSynopsisEntry where
  /-- `atomic_init` on `volatile atomic<T>*`. -/
  | atomic_init_volatile
  /-- `atomic_init` on `atomic<T>*`. -/
  | atomic_init
  /-- `kill_dependency` (freestanding). -/
  | kill_dependency
  /-- `memory_order_consume` (freestanding). -/
  | memory_order_consume
  /-- The macro `ATOMIC_VAR_INIT`. -/
  | ATOMIC_VAR_INIT
  deriving Repr, DecidableEq, Inhabited

/-- Whether the entry is a macro. -/
def AtomicsSynopsisEntry.isMacro : AtomicsSynopsisEntry → Bool
  | .ATOMIC_VAR_INIT => true
  | _ => false

/-- Whether the entry is freestanding. -/
def AtomicsSynopsisEntry.freestanding : AtomicsSynopsisEntry → Bool
  | .kill_dependency | .memory_order_consume => true
  | _ => false

/-- [depr.atomics.general]/1: the header `<atomic>` additions, in order. -/
def atomicsSynopsis : List AtomicsSynopsisEntry :=
  [.atomic_init_volatile, .atomic_init, .kill_dependency, .memory_order_consume, .ATOMIC_VAR_INIT]
#guard atomicsSynopsis.length = 5

/-- Exactly one entry is a macro: `ATOMIC_VAR_INIT`. -/
theorem atomicsSynopsis_one_macro : atomicsSynopsis.filter AtomicsSynopsisEntry.isMacro = [.ATOMIC_VAR_INIT] := by
  decide

/-- Exactly the two freestanding entries are marked freestanding. -/
theorem atomicsSynopsis_freestanding :
    atomicsSynopsis.filter AtomicsSynopsisEntry.freestanding = [.kill_dependency, .memory_order_consume] := by
  decide

/-- An atomic object. -/
structure Atomic (T : Type) where
  /-- The stored value. -/
  value : T
  /-- Whether operations on this specialization are always lock-free. -/
  isAlwaysLockFree : Bool

/-- The atomic store with explicit ordering. -/
def atomic_store_explicit (a : Atomic T) (desired : T) (_order : MemoryOrder) : Atomic T :=
  { a with value := desired }

/-- [depr.atomics.nonmembers]/2 Effects: `atomic_init(object, desired)` is
equivalent to `atomic_store_explicit(object, desired, memory_order::relaxed)`. -/
def atomic_init (a : Atomic T) (desired : T) : Atomic T :=
  atomic_store_explicit a desired .relaxed

/-- The Effects clause. -/
theorem atomic_init_eq (a : Atomic T) (desired : T) :
    atomic_init a desired = atomic_store_explicit a desired .relaxed := rfl

/-- The result stores `desired`. -/
theorem atomic_init_value (a : Atomic T) (desired : T) : (atomic_init a desired).value = desired := rfl

/-- Both overloads (`volatile atomic<T>*` and `atomic<T>*`) have the same
effects; they are `noexcept`. -/
def atomic_init_overloads : List String :=
  ["void atomic_init(volatile atomic<T>*, typename atomic<T>::value_type) noexcept",
   "void atomic_init(atomic<T>*, typename atomic<T>::value_type) noexcept"]
#guard atomic_init_overloads.length = 2

/-! ## [depr.atomics.volatile] Volatile access -/

/-- The deprecated `volatile` overloads of an `atomic<T>` specialization. -/
inductive VolatileOverload where
  | store | assign | load | conversion | exchange
  | compare_exchange_weak2 | compare_exchange_strong2
  | compare_exchange_weak | compare_exchange_strong
  | fetch_key | op_key_assign | fetch_key_ptrdiff
  | postInc | postDec | preInc | preDec | wait | notify_one | notify_all
  deriving Repr, DecidableEq, Inhabited

/-- The list of [depr.atomics.volatile]/1, in order. -/
def volatileOverloads : List VolatileOverload :=
  [.store, .assign, .load, .conversion, .exchange, .compare_exchange_weak2, .compare_exchange_strong2,
   .compare_exchange_weak, .compare_exchange_strong, .fetch_key, .op_key_assign, .fetch_key_ptrdiff,
   .postInc, .postDec, .preInc, .preDec, .wait, .notify_one, .notify_all]
#guard volatileOverloads.length = 19

/-- [depr.atomics.volatile]/1: such an overload participates in overload
resolution even if `atomic<T>::is_always_lock_free` is `false`. -/
def participatesInOverloadResolution (o : VolatileOverload) (_a : Atomic T) : Bool :=
  volatileOverloads.contains o
#guard volatileOverloads.length = 19
#guard participatesInOverloadResolution .store ⟨0, false⟩ = true

/-- Participation does not depend on `is_always_lock_free`. -/
theorem participatesInOverloadResolution_indep (o : VolatileOverload) (a a' : Atomic T) :
    participatesInOverloadResolution o a = participatesInOverloadResolution o a' := by
  simp only [participatesInOverloadResolution]

/-- Every listed overload participates even when not lock-free. -/
theorem participates_notLockFree (o : VolatileOverload) (_a : Atomic T) (h : o ∈ volatileOverloads) :
    participatesInOverloadResolution o _a = true := by
  simp only [participatesInOverloadResolution]
  exact List.elem_iff.2 h

/-- The list of [depr.atomics.volatile]/1 in source form. -/
def volatileOverloadSignatures : List String :=
  ["void store(T desired, memory_order order = memory_order::seq_cst) volatile noexcept",
   "T operator=(T desired) volatile noexcept",
   "T load(memory_order order = memory_order::seq_cst) const volatile noexcept",
   "operator T() const volatile noexcept",
   "T exchange(T desired, memory_order order = memory_order::seq_cst) volatile noexcept",
   "bool compare_exchange_weak(T& expected, T desired, memory_order success, memory_order failure) volatile noexcept",
   "bool compare_exchange_strong(T& expected, T desired, memory_order success, memory_order failure) volatile noexcept",
   "bool compare_exchange_weak(T& expected, T desired, memory_order order = memory_order::seq_cst) volatile noexcept",
   "bool compare_exchange_strong(T& expected, T desired, memory_order order = memory_order::seq_cst) volatile noexcept",
   "T fetch_KEY(T operand, memory_order order = memory_order::seq_cst) volatile noexcept",
   "T operator OP=(T operand) volatile noexcept",
   "T* fetch_KEY(ptrdiff_t operand, memory_order order = memory_order::seq_cst) volatile noexcept",
   "value_type operator++(int) volatile noexcept",
   "value_type operator--(int) volatile noexcept",
   "value_type operator++() volatile noexcept",
   "value_type operator--() volatile noexcept",
   "void wait(T old, memory_order order = memory_order::seq_cst) const volatile noexcept",
   "void notify_one() volatile noexcept",
   "void notify_all() volatile noexcept"]
#guard volatileOverloadSignatures.length = volatileOverloads.length

/-- The qualifiers of each listed overload: it is `volatile`-qualified
and `noexcept`. -/
def VolatileOverload.isVolatile : VolatileOverload → Bool
  | _ => true

def VolatileOverload.isNoexcept : VolatileOverload → Bool
  | _ => true

/-- Every listed overload is `volatile`-qualified and `noexcept` ([depr.atomics.volatile]/1). -/
theorem volatileOverloads_volatile_noexcept (o : VolatileOverload) :
    o.isVolatile = true ∧ o.isNoexcept = true := by
  cases o <;> constructor <;> rfl

/-- All 19 listed overloads are `volatile` and `noexcept`. -/
theorem volatileOverloads_all_volatile_noexcept :
    volatileOverloads.all (fun o => o.isVolatile && o.isNoexcept) = true := by
  decide

/-! ## [depr.atomics.types.operations] Operations on atomic types -/

/-- The macro `ATOMIC_VAR_INIT(value)`. -/
def ATOMIC_VAR_INIT_sig : String := "#define ATOMIC_VAR_INIT(value) see below"
#guard ATOMIC_VAR_INIT_sig.startsWith "#define ATOMIC_VAR_INIT(value)"

/-- A token sequence suitable for constant initialization of an atomic
variable with static storage duration. -/
structure AtomicVarInit (T : Type) where
  /-- The initial value. -/
  value : T
  /-- The expansion is suitable for constant initialization. -/
  suitableForConstantInitialization : Bool
  /-- Note: this operation possibly needs to initialize locks. -/
  possiblyInitializesLocks : Bool
  /-- Concurrent access to the variable being initialized, even via an
  atomic operation, constitutes a data race. -/
  concurrentAccessIsDataRace : Bool

/-- [depr.atomics.types.operations]/1: the expansion's properties. -/
def ATOMIC_VAR_INIT (v : T) : AtomicVarInit T :=
  ⟨v, true, true, true⟩

/-- The example: `atomic<int> v = ATOMIC_VAR_INIT(5);`. -/
def exampleAtomicVarInit : AtomicVarInit Nat := ATOMIC_VAR_INIT 5

#guard exampleAtomicVarInit.value = 5
#guard exampleAtomicVarInit.suitableForConstantInitialization = true
#guard exampleAtomicVarInit.possiblyInitializesLocks = true
#guard exampleAtomicVarInit.concurrentAccessIsDataRace = true

/-- Constant initialization of an atomic variable from `ATOMIC_VAR_INIT(v)`
yields an atomic object holding `v`. -/
def Atomic.ofVarInit (i : AtomicVarInit T) (lockFree : Bool) : Atomic T := ⟨i.value, lockFree⟩

/-- The initialized object holds the value. -/
theorem Atomic.ofVarInit_value (i : AtomicVarInit T) (lockFree : Bool) :
    (Atomic.ofVarInit i lockFree).value = i.value := rfl

/-- The header synopsis ([depr.atomics.general]/1) names the macro. -/
theorem atomicsSynopsis_mentions_macro : atomicsSynopsis.any AtomicsSynopsisEntry.isMacro = true := by
  decide

end CppStd.Future.Part01
