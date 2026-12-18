import CppStd.Threads.Part03.Common

/-!
# [atomics.types.generic] Class template `atomic`

The primary template `atomic<T>` ([atomics.types.generic.general]) and the
specification of its operations ([atomics.types.operations]).

An atomic object is modeled by its abstract state: the stored value, of type
`V`. Every operation is a function from the pre-state value (and the
arguments) to the return value and the post-state value; `AtomicOps` bundles
these functions with the laws the draft states for them. Because every
operation is `noexcept`, no exception outcome is needed.
-/

namespace CppStd.Threads.Part03

/-! ## Synopsis of the primary template -/

/-- Members of `atomic<T>` named in the synopsis of [atomics.types.generic]
(and, with the arithmetic keys, of its specializations). -/
inductive Member where
  /-- `bool is_lock_free() const volatile noexcept; bool is_lock_free() const noexcept;` -/
  | isLockFree
  /-- `constexpr atomic() noexcept(is_nothrow_default_constructible_v<T>);` -/
  | ctorDefault
  /-- `constexpr atomic(T) noexcept;` -/
  | ctorValue
  /-- `atomic(const atomic&) = delete;` -/
  | copyCtor
  /-- `atomic& operator=(const atomic&) = delete;` and its `volatile` form. -/
  | copyAssign
  /-- `void store(T, memory_order = memory_order::seq_cst) ...` -/
  | store
  /-- `T operator=(T) ...` -/
  | assign
  /-- `T load(memory_order = memory_order::seq_cst) const ...` -/
  | load
  /-- `operator T() const ...` -/
  | conv
  /-- `T exchange(T, memory_order = memory_order::seq_cst) ...` -/
  | exchange
  /-- `compare_exchange_weak(T&, T, memory_order, memory_order) ...` -/
  | casWeak
  /-- `compare_exchange_strong(T&, T, memory_order, memory_order) ...` -/
  | casStrong
  /-- `void wait(T, memory_order = memory_order::seq_cst) const ...` -/
  | wait
  /-- `void notify_one() ...` -/
  | notifyOne
  /-- `void notify_all() ...` -/
  | notifyAll
  /-- `fetch_key(...)`, e.g. `fetch_add` ([atomics.types.int],
  [atomics.types.float], [atomics.types.pointer]). -/
  | fetch (key : String)
  /-- `store_key(...)` ([atomics.order] "modify-write" operations). -/
  | storeKey (key : String)
  /-- `operator op=` (`operator+=`, `operator-=`, ...) with the key `key`. -/
  | opAssign (key : String)
  /-- `value_type operator++(int) ...` -/
  | postInc
  /-- `value_type operator--(int) ...` -/
  | postDec
  /-- `value_type operator++() ...` -/
  | preInc
  /-- `value_type operator--() ...` -/
  | preDec
  deriving Repr, DecidableEq, Inhabited

/-- One declared overload of a member, as the synopses of [atomics.types.generic]
and its specializations spell them out. -/
structure Overload where
  /-- Declared with the `volatile` qualifier (on the member function). -/
  volatile : Bool
  /-- Declared `constexpr`. -/
  constexpr : Bool
  /-- Declared `noexcept`. -/
  noexcept : Bool
  /-- Declared `= delete`. -/
  deleted : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The `volatile` overload and the non-`volatile` overload of an operation,
as declared for every operation of the primary template that is not a
constructor: `volatile` ones are not `constexpr`, the others are. -/
def Overload.pair (deleted : Bool := false) : List Overload :=
  [⟨true, false, true, deleted⟩, ⟨false, true, true, deleted⟩]

/-- Constructor overloads: not `constexpr` when `volatile` is impossible
(constructors have no `volatile` qualifier); `constexpr`, with `noexcept`
depending on `T` for the default constructor. -/
def Overload.ctor (noexcept : Bool) : List Overload := [⟨false, true, noexcept, false⟩]

/-- The deleted copy operations: `atomic(const atomic&) = delete`,
`atomic& operator=(const atomic&) = delete`, `atomic& operator=(const
atomic&) volatile = delete`. -/
def Overload.deletedCopy : List Overload :=
  [⟨false, false, false, true⟩, ⟨false, false, false, true⟩, ⟨true, false, false, true⟩]

/-- [atomics.types.generic] and [atomics.types.operations]: the synopsis of the
primary template `atomic<T>`, as the list of its members with their declared
overloads. The default constructor's `noexcept` is that of `tt`. -/
def primarySynopsis (tt : TypeTraits) : List (Member × List Overload) :=
  [(.ctorDefault, Overload.ctor tt.defaultCtorNoexcept),
   (.ctorValue, Overload.ctor true),
   (.copyCtor, [⟨false, false, false, true⟩]),
   (.copyAssign, [⟨false, false, false, true⟩, ⟨true, false, false, true⟩]),
   (.isLockFree, Overload.pair),
   (.store, Overload.pair), (.assign, Overload.pair), (.load, Overload.pair), (.conv, Overload.pair),
   (.exchange, Overload.pair),
   (.casWeak, Overload.pair), (.casStrong, Overload.pair),
   (.wait, Overload.pair), (.notifyOne, Overload.pair), (.notifyAll, Overload.pair)]

/-- Every declared overload in the synopsis is `noexcept`, unless it is a
deleted copy operation or the default constructor, whose `noexcept` is that of
`is_nothrow_default_constructible_v<T>`. -/
theorem primarySynopsis_noexcept (tt : TypeTraits) :
    ∀ m ∈ primarySynopsis tt, ∀ o ∈ m.2, o.deleted = true ∨ m.1 = Member.ctorDefault ∨ o.noexcept = true :=
  of_decide_eq_true rfl

/-- The default constructor is declared `noexcept(is_nothrow_default_constructible_v<T>)`. -/
theorem primarySynopsis_defaultCtorNoexcept (tt : TypeTraits) :
    (primarySynopsis tt).lookup Member.ctorDefault = some [⟨false, true, tt.isNothrowDefaultConstructible, false⟩] := rfl

/-- An overload in a pair `Overload.pair` is `constexpr` if and only if it is
not the `volatile` overload. -/
theorem Overload.mem_pair {d : Bool} {o : Overload} (ho : o ∈ Overload.pair d) :
    o.constexpr = !o.volatile := by
  simp only [Overload.pair, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> rfl

/-- The synopsis of the primary template lists, for every operation that has
a `volatile` overload, exactly the pair `Overload.pair`: the `volatile`
non-`constexpr` overload and the `constexpr` non-`volatile` overload. -/
theorem primarySynopsis_operations (tt : TypeTraits) (m : Member)
    (hm : m ∈ [.isLockFree, .store, .assign, .load, .conv, .exchange, .casWeak, .casStrong, .wait,
      .notifyOne, .notifyAll]) : (primarySynopsis tt).lookup m = some (Overload.pair false) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- In the synopsis of the primary template, an overload of an operation is
`constexpr` if and only if it is not the `volatile` overload. -/
theorem primarySynopsis_constexpr_iff_not_volatile (tt : TypeTraits) (m : Member) (o : Overload)
    (hm : m ∈ [.isLockFree, .store, .assign, .load, .conv, .exchange, .casWeak, .casStrong, .wait,
      .notifyOne, .notifyAll]) (ho : o ∈ ((primarySynopsis tt).lookup m).getD []) :
    o.constexpr = !o.volatile := by
  rw [primarySynopsis_operations tt m hm] at ho
  exact Overload.mem_pair ho

/-! ## [atomics.types.generic.general] General -/

/-- [atomics.types.generic.general]/1: `atomic<T>` with template argument
`T` whose traits are `tt` has a well-formed specialization if `T` meets the
CopyConstructible and CopyAssignable requirements and none of the six listed
traits is `false`. -/
def TypeTraits.atomicArgOK (tt : TypeTraits) : Bool :=
  tt.meetsCopyConstructible && tt.meetsCopyAssignable && tt.sixTraitsTrue

theorem TypeTraits.atomicArgOK_iff (tt : TypeTraits) :
    tt.atomicArgOK = true ↔
      tt.shallMeetCopyRequirements.holds ∧ tt.genericArgConformance = .wellFormed := by
  simp only [atomicArgOK, TypeTraits.shallMeetCopyRequirements, TypeTraits.genericArgConformance,
    TypeTraits.sixTraitsTrue, Bool.and_eq_true, and_assoc]
  cases tt.meetsCopyConstructible <;> simp_all

/-- [atomics.types.generic.general]/2: "The specialization `atomic<bool>` is a
standard-layout struct. It has a trivial destructor." -/
def atomicBoolProps : ClassProps := ClassProps.standardLayoutStruct

/-! ## [atomics.types.operations] Operations on atomic types: specification -/

/-- The operations of `atomic<T>` ([atomics.types.operations]) on an object
whose abstract state is its value of type `V`. Each operation maps the pre-state
value and its arguments to the return value and the post-state value; the
fields named `*_spec` are the Effects and Returns elements of the draft. -/
structure AtomicOps (V : Type) (R : ValueReprEq V) where
  /-- `atomic()`: "Initializes the atomic object with the value of `T()`". -/
  defaultValue : V
  /-- `is_always_lock_free`. -/
  isAlwaysLockFree : Bool
  /-- `is_lock_free()` on an object with value `v`. -/
  isLockFree : V → Bool
  /-- Note: "The return value of the `is_lock_free` member function is
  consistent with the value of `is_always_lock_free` for the same type": if the
  type's operations are always lock-free, so are the object's. -/
  isLockFree_consistent : ∀ v, isAlwaysLockFree = true → isLockFree v = true
  /-- `load(order)` on the value `v`: the returned value. -/
  load : MemoryOrder → V → V
  /-- Effects: "Memory is affected according to the value of `order`"; the
  object is unchanged. Returns: "Atomically returns the value pointed to by
  `this`". -/
  load_spec : ∀ o v, load o v = v
  /-- `store(desired, order)` on the value `v`: the post-state value. -/
  store : MemoryOrder → V → V → V
  /-- Effects: "Atomically replaces the value pointed to by `this` with the
  value of `desired`." -/
  store_spec : ∀ o desired v, store o desired v = desired
  /-- `exchange(desired, order)`: the returned value and the post-state value. -/
  exchange : MemoryOrder → V → V → V × V
  /-- Effects: replaces the value with `desired`. Returns: "Atomically returns
  the value pointed to by `this` immediately before the effects". -/
  exchange_spec : ∀ o desired v, exchange o desired v = (v, desired)
  /-- `compare_exchange_weak(expected, desired, success, failure)` on the value
  `v`: `(result, expected', value')`. -/
  casWeak : MemoryOrder → MemoryOrder → V → V → V → Bool × V × V
  /-- On success (`true`), the comparison was true and the value becomes
  `desired`; `expected` is not modified. -/
  casWeak_success : ∀ so fo e d v, (casWeak so fo e d v).1 = true →
    (casWeak so fo e d v).2 = (e, d) ∧ R.eqv v e = true
  /-- On failure (`false`) the value is unchanged, `expected` is replaced by
  the value found when it compared unequal, and a *spurious* failure (Remarks:
  "even when the value representations referred to by `expected` and `this`
  compare equal, it may return `false` and store back to `expected` the same
  value representation that was originally there") leaves a value representation
  equal to that of `expected`. -/
  casWeak_failure : ∀ so fo e d v, (casWeak so fo e d v).1 = false →
    (casWeak so fo e d v).2.2 = v ∧
      (R.eqv v e = false → (casWeak so fo e d v).2.1 = v) ∧
      (R.eqv v e = true → R.eqv (casWeak so fo e d v).2.1 e = true)
  /-- `compare_exchange_strong(expected, desired, success, failure)` on `v`. -/
  casStrong : MemoryOrder → MemoryOrder → V → V → V → Bool × V × V
  /-- Returns: "The result of the comparison" of value representations. Effects:
  "if true, replaces the value pointed to by `this` with that in `desired`" and
  "if and only if the comparison is false then, after the atomic operation, the
  value in `expected` is replaced by the value pointed to by `this` during the
  atomic comparison". The strong form never fails spuriously. -/
  casStrong_spec : ∀ so fo e d v, casStrong so fo e d v =
    (R.eqv v e, if R.eqv v e = true then e else v, if R.eqv v e = true then d else v)

/-- [atomics.types.operations] `compare_exchange_weak` / `compare_exchange_strong`
with one `memory_order` argument: "the value of `success` is `order`, and the
value of `failure` is `order` except that a value of `memory_order::acq_rel`
shall be replaced by the value `memory_order::acquire` and a value of
`memory_order::release` shall be replaced by the value
`memory_order::relaxed`". -/
def AtomicOps.casWeak1 (a : AtomicOps V R) (o : MemoryOrder) (e d v : V) : Bool × V × V :=
  a.casWeak o o.failOrder e d v

/-- Single-argument `compare_exchange_strong`. -/
def AtomicOps.casStrong1 (a : AtomicOps V R) (o : MemoryOrder) (e d v : V) : Bool × V × V :=
  a.casStrong o o.failOrder e d v

/-- [atomics.types.operations] `operator=(desired)`: "Equivalent to
`store(desired)`" and "Returns: `desired`". -/
def AtomicOps.assign (a : AtomicOps V R) (o : MemoryOrder) (desired v : V) : V × V :=
  (desired, a.store o desired v)

/-- [atomics.types.operations] `operator T()`: "Equivalent to: `return
load();`". -/
def AtomicOps.conv (a : AtomicOps V R) (v : V) : V := a.load .seqCst v

theorem AtomicOps.conv_load (a : AtomicOps V R) (v : V) : a.conv v = a.load .seqCst v := rfl

/-- [atomics.types.operations], Constraints of every operation that has a
`volatile` overload: "For the `volatile` overload of this function,
`is_always_lock_free` is `true`." -/
def AtomicOps.volatileAllowed (a : AtomicOps V R) : CppStd.Requirement :=
  ⟨a.isAlwaysLockFree = true, .illFormed⟩

/-- Whether the program is well-formed when it uses the `volatile` overload of
an operation of this specialization. -/
def AtomicOps.volatileConformance (a : AtomicOps V R) : CppStd.Conformance :=
  if a.isAlwaysLockFree then .wellFormed else .illFormed

/-- The precondition common to `store`, `operator=`, and the `store_key`
operations: "`order` is `memory_order::relaxed`, `memory_order::release`, or
`memory_order::seq_cst`". -/
def storePrecondition (o : MemoryOrder) : Precondition := ⟨o.isStoreOrder = true, .undefined⟩

/-- The precondition of `load`, the conversion function and `wait`: "`order`
is `memory_order::relaxed`, `memory_order::acquire`, or
`memory_order::seq_cst`". -/
def loadPrecondition (o : MemoryOrder) : Precondition := ⟨o.isLoadOrder = true, .undefined⟩

/-- The precondition of `compare_exchange_*`: "`failure` is
`memory_order::relaxed`, `memory_order::acquire`, or
`memory_order::seq_cst`". -/
def casPrecondition (failure : MemoryOrder) : Precondition := ⟨failure.isFailureOrder = true, .undefined⟩

theorem casWeak1_precondition (o : MemoryOrder) : (casPrecondition o.failOrder).holds :=
  MemoryOrder.failOrder_isFailureOrder o

/-- [atomics.types.operations]: kinds of the operations. Constructors are not
atomic operations ("Initialization is not an atomic operation"); `load` and
the conversion are atomic load operations; `store` and `operator=` atomic store
operations; `exchange` is an atomic read-modify-write operation; a
`compare_exchange` that returns `true` is a read-modify-write operation and
one that returns `false` an atomic load operation; `wait` is an atomic waiting
operation and `notify_one` / `notify_all` are atomic notifying operations. -/
def AtomicOps.kind (_a : AtomicOps V R) : Member → Option OpKind
  | .ctorDefault | .ctorValue => some .nonAtomic
  | .load | .conv => some .atomicLoad
  | .store | .assign => some .atomicStore
  | .exchange => some .atomicRMW
  | .wait => some .atomicWaiting
  | .notifyOne | .notifyAll => some .atomicNotifying
  | _ => none

/-- Kind of a `compare_exchange_*` call: a read-modify-write operation when it
returns `true`, an atomic load operation otherwise. -/
def AtomicOps.casKind (_a : AtomicOps V R) (r : Bool) : OpKind :=
  if r then .atomicRMW else .atomicLoad

theorem AtomicOps.casStrong_success_iff (a : AtomicOps V R) (so fo : MemoryOrder) (e d v : V) :
    (a.casStrong so fo e d v).1 = true ↔ R.eqv v e = true := by
  rw [a.casStrong_spec]

theorem AtomicOps.casStrong_failure_expected (a : AtomicOps V R) (so fo : MemoryOrder) (e d v : V)
    (h : R.eqv v e = false) : (a.casStrong so fo e d v).2 = (v, v) := by
  rw [a.casStrong_spec, h]
  simp

theorem AtomicOps.casStrong_success (a : AtomicOps V R) (so fo : MemoryOrder) (e d v : V)
    (h : R.eqv v e = true) : a.casStrong so fo e d v = (true, e, d) := by
  rw [a.casStrong_spec, h]
  simp

/-- The strong form satisfies the success law of the weak form. -/
theorem AtomicOps.casStrong_success' (a : AtomicOps V R) (so fo : MemoryOrder) (e d v : V)
    (h : (a.casStrong so fo e d v).1 = true) : (a.casStrong so fo e d v).2 = (e, d) ∧ R.eqv v e = true := by
  rw [a.casStrong_success so fo e d v (a.casStrong_success_iff so fo e d v |>.1 h)]
  exact ⟨rfl, a.casStrong_success_iff so fo e d v |>.1 h⟩

/-- The strong form satisfies the failure law of the weak form: it never fails
spuriously, so on failure the value is unchanged and `expected` gets the
unequal value that was found. -/
theorem AtomicOps.casStrong_failure' (a : AtomicOps V R) (so fo : MemoryOrder) (e d v : V)
    (h : (a.casStrong so fo e d v).1 = false) :
    (a.casStrong so fo e d v).2.2 = v ∧
      (R.eqv v e = false → (a.casStrong so fo e d v).2.1 = v) ∧
      (R.eqv v e = true → R.eqv (a.casStrong so fo e d v).2.1 e = true) := by
  have he : R.eqv v e = false := by
    cases he : R.eqv v e
    · rfl
    · exact absurd (a.casStrong_success_iff so fo e d v |>.2 he) (by rw [h]; simp)
  rw [a.casStrong_failure_expected so fo e d v he]
  exact ⟨rfl, fun _ => rfl, fun hc => absurd hc (by rw [he]; simp)⟩

/-! ## The `memcmp` model -/

/-- [atomics.types.operations] (note): "the effect of `compare_exchange_strong`
on objects without padding bits is `if (memcmp(this, &expected, sizeof(*this))
== 0) memcpy(this, &desired, sizeof(*this)); else memcpy(&expected, this,
sizeof(*this));`", read as a function of the values. -/
def memcmpCAS (R : ValueReprEq V) (expected desired current : V) : Bool × V × V :=
  if R.eqv current expected = true then (true, expected, desired) else (false, current, current)

theorem memcmpCAS_strong_spec (R : ValueReprEq V) (e d v : V) :
    memcmpCAS R e d v = (R.eqv v e, if R.eqv v e = true then e else v, if R.eqv v e = true then d else v) := by
  rw [memcmpCAS]
  cases h : R.eqv v e <;> simp

/-- [atomics.types.operations], Remarks: a weak compare-and-exchange "may fail
spuriously": this model fails spuriously exactly when `spur` is `true` and the
value representations compare equal; otherwise it behaves as the `memcmp` model. -/
def spuriousCAS (R : ValueReprEq V) (spur : Bool) (expected desired current : V) : Bool × V × V :=
  if R.eqv current expected = true then
    if spur then (false, expected, current) else (true, expected, desired)
  else (false, current, current)

/-- A spurious failure: the value representations compare equal but the result
is `false`, and the value representation stored back to `expected` is the
one that was originally there. -/
theorem spuriousCAS_spurious (R : ValueReprEq V) (e d v : V) (he : R.eqv v e = true) :
    spuriousCAS R true e d v = (false, e, v) := by
  simp [spuriousCAS, he]

/-- Without a spurious failure, equal value representations give success. -/
theorem spuriousCAS_success (R : ValueReprEq V) (e d v : V) (he : R.eqv v e = true) :
    spuriousCAS R false e d v = (true, e, d) := by
  simp [spuriousCAS, he]

/-- Unequal value representations always give failure. -/
theorem spuriousCAS_unequal (R : ValueReprEq V) (spur : Bool) (e d v : V) (he : R.eqv v e = false) :
    spuriousCAS R spur e d v = (false, v, v) := by
  simp [spuriousCAS, he]

/-- The canonical specialization of `atomic<T>` whose `compare_exchange_weak`
fails spuriously only when `spur e d v` holds: every law of
[atomics.types.operations] holds for it. -/
def genericOps (R : ValueReprEq V) (defaultValue : V) (isAlwaysLockFree : Bool)
    (spur : V → V → V → Bool) : AtomicOps V R where
  defaultValue := defaultValue
  isAlwaysLockFree := isAlwaysLockFree
  isLockFree := fun _ => isAlwaysLockFree
  isLockFree_consistent := fun _ h => h
  load := fun _ v => v
  load_spec := fun _ _ => rfl
  store := fun _ desired _ => desired
  store_spec := fun _ _ _ => rfl
  exchange := fun _ desired v => (v, desired)
  exchange_spec := fun _ _ _ => rfl
  casWeak := fun _ _ e d v => spuriousCAS R (spur e d v) e d v
  casWeak_success := by
    intro so fo e d v h
    have he : R.eqv v e = true := by
      cases he : R.eqv v e with
      | true => rfl
      | false =>
        rw [spuriousCAS_unequal R _ e d v he] at h
        simp at h
    cases hs : spur e d v with
    | true =>
      rw [hs, spuriousCAS_spurious R e d v he] at h
      simp at h
    | false =>
      rw [spuriousCAS_success R e d v he]
      exact ⟨rfl, he⟩
  casWeak_failure := by
    intro so fo e d v h
    cases he : R.eqv v e with
    | false =>
      rw [spuriousCAS_unequal R _ e d v he]
      exact ⟨rfl, fun _ => rfl, fun hc => absurd hc (by simp)⟩
    | true =>
      cases hs : spur e d v with
      | true =>
        rw [spuriousCAS_spurious R e d v he]
        exact ⟨rfl, fun hc => absurd hc (by simp), fun _ => R.refl e⟩
      | false =>
        rw [hs, spuriousCAS_success R e d v he] at h
        simp at h
  casStrong := fun _ _ e d v => memcmpCAS R e d v
  casStrong_spec := fun _ _ e d v => memcmpCAS_strong_spec R e d v

/-! ## The expected use of compare-and-exchange (example) -/

/-- [atomics.types.operations] (example): "The expected use of the
compare-and-exchange operations is as follows. The compare-and-exchange
operations will update `expected` when another iteration of the loop is
needed":
```
expected = current.load();
do {
  desired = function(expected);
} while (!current.compare_exchange_weak(expected, desired));
```
`env` lists the successive values of `current` observed by the calls. The
result is the `desired` value of the successful iteration and the number of
iterations, or `none` if the environment is exhausted. -/
def casLoop (a : AtomicOps V R) (f : V → V) (expected : V) : List V → Option (V × Nat)
  | [] => none
  | cur :: rest =>
    let res := a.casWeak .seqCst .seqCst expected (f expected) cur
    if res.1 then some (f expected, 1)
    else
      match casLoop a f res.2.1 rest with
      | some (d, n) => some (d, n + 1)
      | none => none

theorem casLoop_none (a : AtomicOps V R) (f : V → V) (expected : V) : casLoop a f expected [] = none := rfl

/-- One iteration of the loop when the call fails: the loop continues with
the updated `expected`. -/
theorem casLoop_cons_fail (a : AtomicOps V R) (f : V → V) (expected cur : V) (rest : List V)
    (h : (a.casWeak .seqCst .seqCst expected (f expected) cur).1 = false) :
    casLoop a f expected (cur :: rest) =
      match casLoop a f (a.casWeak .seqCst .seqCst expected (f expected) cur).2.1 rest with
      | some (d, n) => some (d, n + 1)
      | none => none := by
  simp only [casLoop]
  rw [h]
  simp

/-- When the loop returns, at least one and at most `length + 1` calls were
made, and the successful call compared the then-current value (an element of
the environment) equal to the `expected` value of that iteration, whose
`desired` value is returned. -/
theorem casLoop_spec (a : AtomicOps V R) (f : V → V) :
    ∀ (rest : List V) (d : V) (n : Nat) (expected cur : V), casLoop a f expected (cur :: rest) = some (d, n) →
      1 ≤ n ∧ n ≤ rest.length + 1 ∧
        ∃ e cur', d = f e ∧ (cur' = cur ∨ cur' ∈ rest) ∧ R.eqv cur' e = true := by
  intro rest
  induction rest with
  | nil =>
    intro d n expected cur h
    by_cases hs : (a.casWeak .seqCst .seqCst expected (f expected) cur).1 = true
    · have he := a.casWeak_success .seqCst .seqCst expected (f expected) cur hs
      simp only [casLoop, hs, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl 1, Nat.le_refl 1, expected, cur, rfl, Or.inl rfl, he.2⟩
    · rw [casLoop_cons_fail a f expected cur [] (by simpa using hs), casLoop_none] at h
      simp at h
  | cons c cs ih =>
    intro d n expected cur h
    by_cases hs : (a.casWeak .seqCst .seqCst expected (f expected) cur).1 = true
    · have he := a.casWeak_success .seqCst .seqCst expected (f expected) cur hs
      simp only [casLoop, hs, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl 1, by omega, expected, cur, rfl, Or.inl rfl, he.2⟩
    · rw [casLoop_cons_fail a f expected cur (c :: cs) (by simpa using hs)] at h
      cases hrec : casLoop a f (a.casWeak .seqCst .seqCst expected (f expected) cur).2.1 (c :: cs) with
      | none =>
        rw [hrec] at h
        simp at h
      | some p =>
        obtain ⟨h1, hle, e, cur', hd', hm, he⟩ :=
          ih p.1 p.2 (a.casWeak .seqCst .seqCst expected (f expected) cur).2.1 c hrec
        rw [hrec] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by omega, (by simp only [List.length_cons]; omega), e, cur', hd',
          hm.elim (fun h => Or.inr (List.mem_cons.mpr (Or.inl h)))
            (fun h => Or.inr (List.mem_cons.mpr (Or.inr h))), he⟩

/-- Check of the example with `int`-like values and a non-spurious
implementation: starting from `expected = 0` with `current` successively
`5, 7, 7`, the loop updates `expected` on each failure and succeeds on the
third call with `desired = 8`. -/
example : casLoop (genericOps (ValueReprEq.ofDecidableEq Nat) 0 true (fun _ _ _ => false))
    (fun n => n + 1) 0 [5, 7, 7] = some (8, 3) := by decide

/-- With a spurious failure at every call where the values compare equal and an
unchanging `current`, the loop keeps iterating (here it exhausts the
environment and returns `none`). -/
example : casLoop (genericOps (ValueReprEq.ofDecidableEq Nat) 0 true (fun _ _ _ => true))
    (fun n => n + 1) 7 [7, 7] = none := by decide

/-! ## Construction and data races (notes) -/

/-- [atomics.types.operations] (note): an access to an atomic object `A` that
races with its construction (the address of the just-constructed object is
communicated to another thread via `memory_order::relaxed` operations on an
atomic pointer) "results in undefined behavior". -/
def raceWithConstruction : BehaviorClass := .undefined

end CppStd.Threads.Part03
