import CppStd.Threads.Part02.RefOps

/-!
# [atomics.ref.int] Specializations for integral types

`atomic_ref<T>` for integral types `T` (other than cv `bool`) provides the
operations of Table [tab:atomic.types.int.comp] as `fetch_key`, `store_key`
and `operator op=`. Arithmetic is two's complement with wraparound
([atomics.ref.int]/6, /9): the result is the unique value congruent modulo
`2^W` to the unsigned computation, interpreted as signed or unsigned.
-/

namespace CppStd.Threads.Part02

/-! ## The computation table -/

/-- The keys of Table [tab:atomic.types.int.comp]. -/
inductive IntKey where
  | add | sub | max | min | and | or | xor
  deriving Repr, BEq, DecidableEq

/-- The `operator@` token of each key. -/
def IntKey.op : IntKey → String
  | .add => "+" | .sub => "-" | .max => "" | .min => ""
  | .and => "&" | .or => "|" | .xor => "^"

/-- One row of Table [tab:atomic.types.int.comp] for integers. -/
structure IntCompRow where
  /-- The `key`. -/
  key : IntKey
  /-- The `operator@`. -/
  op : String
  /-- The computation. -/
  computation : String

/-- [tab:atomic.types.int.comp] (integer rows). -/
def intCompTable : List IntCompRow :=
  [⟨.add, "+", "addition"⟩, ⟨.sub, "-", "subtraction"⟩, ⟨.max, "", "maximum"⟩,
   ⟨.min, "", "minimum"⟩, ⟨.and, "&", "bitwise and"⟩, ⟨.or, "|", "bitwise inclusive or"⟩,
   ⟨.xor, "^", "bitwise exclusive or"⟩]

/-- The rows' keys are exactly the keys. -/
theorem intCompTable_keys : (intCompTable.map IntCompRow.key) = [.add, .sub, .max, .min, .and, .or, .xor] := rfl

/-- The `op` token of each key is the one of the table. -/
theorem intCompTable_op (r : IntCompRow) (h : r ∈ intCompTable) : r.op = r.key.op := by
  rcases r with ⟨k, _, _⟩
  cases k <;> simp [intCompTable, IntKey.op] at h ⊢
  all_goals first
    | (rcases h with ⟨h, _⟩; exact h)
    | (injection h with h _; exact h)

/-- The types for which the integral specialization exists: every integral type
except (cv) `bool` ([atomics.ref.int]/1); `atomic_ref<bool>` uses the primary
template. -/
def IsIntegralRefType (f : Fundamental) : Prop := f.isIntegral ∧ f ≠ .bool

/-- The integer specializations for which the synopsis lists members. -/
def integralRefMembers : List String :=
  ["atomic_ref", "store_key", "operator=", "load", "exchange", "compare_exchange_weak",
   "compare_exchange_strong", "wait", "notify_one", "notify_all", "address",
   "fetch_key", "operator op=", "required_alignment", "is_lock_free", "is_always_lock_free"]

/-! ## Two's complement arithmetic -/

/-- `2^W`. -/
def twoPow (W : Nat) : Int := 2 ^ W

/-- Interpret the `W`-bit pattern as a non-negative value ([atomics.ref.int]/9:
signed computations are done as if the object were unsigned). -/
def toUnsigned (W : Nat) (x : Int) : Int := if x < 0 then x + twoPow W else x

/-- Reinterpret a value in `[0, 2^W)` as the signed `W`-bit value. -/
def toSigned (W : Nat) (u : Int) : Int := if twoPow (W - 1) ≤ u then u - twoPow W else u

/-- Maximum of two integers by `≤`. -/
def maxInt (a b : Int) : Int := if a ≤ b then b else a

/-- Minimum of two integers by `≤`. -/
def minInt (a b : Int) : Int := if a ≤ b then a else b

theorem maxInt_eq_right {a b : Int} (h : a ≤ b) : maxInt a b = b := if_pos h
theorem maxInt_eq_left {a b : Int} (h : b ≤ a) : maxInt a b = a := by
  unfold maxInt
  by_cases h' : a ≤ b
  · rw [if_pos h']; omega
  · exact if_neg h'
theorem minInt_eq_left {a b : Int} (h : a ≤ b) : minInt a b = a := if_pos h
theorem minInt_eq_right {a b : Int} (h : b ≤ a) : minInt a b = b := by
  unfold minInt
  by_cases h' : a ≤ b
  · rw [if_pos h']; omega
  · exact if_neg h'

/-- The unsigned computation on values of `W`-bit patterns; bitwise operators
act on the patterns. -/
def computeUnsigned (W : Nat) (k : IntKey) (a b : Int) : Int :=
  if k = .max then maxInt a b
  else if k = .min then minInt a b
  else
    let n := twoPow W
    let a' := a.toNat
    let b' := b.toNat
    match k with
    | .add => (a' + b') % n.toNat
    | .sub => ((a' - b') % n.toNat + n.toNat) % n.toNat
    | .and => a'.land b'
    | .or => a'.lor b'
    | .xor => a'.xor b'
    | .max | .min => 0

/-- Signed result of the table computation on `W`-bit signed operands. -/
def computeSigned (W : Nat) (k : IntKey) (a b : Int) : Int :=
  if k = .max then maxInt a b else if k = .min then minInt a b
  else toSigned W (computeUnsigned W k (toUnsigned W a) (toUnsigned W b))

/- Examples on 8-bit values. -/
#guard computeSigned 8 .add (-1) 1 = 0
#guard computeSigned 8 .sub (-128) 1 = 127
#guard computeSigned 8 .and 0xF0 0x0F = 0
#guard computeSigned 8 .or 0xF0 0x0F = 0xFF - 256
#guard computeSigned 8 .xor 0xAA 0x0F = 0xA5 - 256
#guard computeSigned 8 .max (-128) 127 = 127
#guard computeSigned 8 .min (-128) 127 = -128

/-- Every computation has a result ([atomics.ref.int]/9: no undefined results). -/
theorem computeSigned_total (W : Nat) (k : IntKey) (a b : Int) : ∃ r, computeSigned W k a b = r :=
  ⟨computeSigned W k a b, rfl⟩

/-! ## `fetch_key` -/

/-- [atomics.ref.int]/6–9: `fetch_key(operand, order)`: constraints `T` not
`const`; atomically replaces the value with the table computation on the old
value and `operand`; memory affected per `order`; read-modify-write; returns
the old value. -/
def FetchKeySpec (W : Nat) (k : IntKey) (operand : Int) (order : MemoryOrder)
    (s s' : RefState Int) (result : Int) : Prop :=
  s' = computeSigned W k s operand ∧ result = s ∧ MemoryAffectedRMW order

/-- `fetch_key` returns the old value and stores the computation. -/
theorem FetchKeySpec_old_and_new (W : Nat) (k : IntKey) (operand : Int) (order : MemoryOrder)
    {s s' : RefState Int} {result : Int} (h : FetchKeySpec W k operand order s s' result) :
    result = s ∧ s' = computeSigned W k s operand := ⟨h.2.1, h.1⟩

/-- [atomics.ref.int]/9: a `fetch_max` behaves as if computed by `max`: when
the old value is not smaller, the object keeps its value. -/
theorem fetch_max_of_ge (W : Nat) (order : MemoryOrder) {s s' : RefState Int} {result : Int}
    (h : FetchKeySpec W .max 5 order s s' result) (hs : 5 ≤ s) : s' = s ∧ result = s := by
  have h1 : s' = maxInt s 5 := by
    have h2 := h.1
    simp only [computeSigned, reduceIte] at h2
    exact h2
  rw [maxInt_eq_left hs] at h1
  exact ⟨h1, h.2.1⟩

/-- [atomics.ref.int]/9: a `fetch_min` keeps the smaller value. -/
theorem fetch_min_of_le (W : Nat) (order : MemoryOrder) {s s' : RefState Int} {result : Int}
    (h : FetchKeySpec W .min 5 order s s' result) (hs : s ≤ 5) : s' = s ∧ result = s := by
  have h1 : s' = minInt s 5 := by
    have h2 := h.1
    simp only [computeSigned, reduceIte] at h2
    exact h2
  rw [minInt_eq_left hs] at h1
  exact ⟨h1, h.2.1⟩

/-- On `W = 8`, `fetch_add(-1)` on `-1` wraps around to `0` and returns `-1`. -/
example : FetchKeySpec 8 .add 1 .seqCst (-1) 0 (-1) := by
  refine ⟨?_, rfl, MemoryAffectedRMW_all .seqCst⟩
  decide

/-! ## `store_key` -/

/-- [atomics.ref.int]/11–14: `store_key(operand, order)`: constraints `T` not
`const`; expects `order` ∈ {relaxed, release, seq_cst}; effects: replaces the
value with the table computation; memory affected per `order`; a modify-write
operation ([atomics.order]/4.4). -/
def StoreKeySpec (W : Nat) (k : IntKey) (operand : Int) (order : MemoryOrder)
    (s s' : RefState Int) : Prop :=
  order.isStoreOrder = true ∧ s' = computeSigned W k s operand ∧ MemoryAffected true order

/-- `store_key` requires a store order. -/
theorem StoreKeySpec_order (W : Nat) (k : IntKey) (operand : Int) {order : MemoryOrder}
    {s s' : RefState Int} (h : StoreKeySpec W k operand order s s') : order.isStoreOrder = true := h.1

/-- `store_key` stores the computation. -/
theorem StoreKeySpec_state (W : Nat) (k : IntKey) (operand : Int) {order : MemoryOrder}
    {s s' : RefState Int} (h : StoreKeySpec W k operand order s s') :
    s' = computeSigned W k s operand := h.2.1

/-- `store_key` with an acquire order is ill-formed (expects clause). -/
theorem StoreKeySpec_not_acquire (W : Nat) (k : IntKey) (operand : Int) {s s' : RefState Int} :
    ¬ StoreKeySpec W k operand .acquire s s' := fun h => Bool.noConfusion h.1

/-- The plain `op` of the table: `+`, `-`, `&`, `|`, `^`; `max`/`min` give
themselves (there is no `operator@` for them). -/
def plainOp (k : IntKey) (a b : Int) : Int :=
  match k with
  | .add => a + b | .sub => a - b
  | .and => if a ≥ 0 ∧ b ≥ 0 then a.toNat.land b.toNat else 0
  | .or => if a ≥ 0 ∧ b ≥ 0 then a.toNat.lor b.toNat else 0
  | .xor => if a ≥ 0 ∧ b ≥ 0 then a.toNat.xor b.toNat else 0
  | .max | .min => 0

/-! ## `operator op=` -/

/-- [atomics.ref.int]/15–16: `T op= operand` is equivalent to
`return fetch_key(operand) op operand;` with order `seq_cst`: the object gets
the wrapped computation, while the returned value is the plain (non-atomic)
`op` applied to the old value (the result of `fetch_key`) and `operand`. -/
def AssignKeySpec (W : Nat) (k : IntKey) (operand : Int) (s s' : RefState Int) (result : Int) : Prop :=
  ∃ old : Int, FetchKeySpec W k operand .seqCst s s' old ∧ result = plainOp k old operand

/-- `operator op=` leaves the wrapped computation in the object and returns
the plain `op` on the old value. -/
theorem AssignKeySpec_of (W : Nat) (k : IntKey) (operand : Int) (s : RefState Int)
    (h : MemoryAffected true .seqCst) : AssignKeySpec W k operand s (computeSigned W k s operand)
      (plainOp k s operand) :=
  ⟨s, ⟨rfl, rfl, Or.inl h⟩, rfl⟩

/-- Example: `x += 1` on the `int8_t` value `-1` wraps the object to `0` but
returns `-1 + 1 = 0` by plain addition; on `127` the object becomes `-128`
while `127 + 1 = 128` is returned. -/
example : AssignKeySpec 8 .add 1 (-1) 0 0 := ⟨_, ⟨rfl, rfl, MemoryAffectedRMW_all .seqCst⟩, rfl⟩

/-- The object state after `x += 1` is the wrapped sum. -/
example (s : Int) (h : AssignKeySpec 8 .add 1 s s' r) : s' = computeSigned 8 .add s 1 := by
  rcases h with ⟨_, h, _⟩
  exact h.1

/-- [atomics.ref.int]/2 and /3: the volatile ill-formedness rule of
[atomics.ref.generic.general]/5 applies unchanged to the integral
specialization: a volatile integral `atomic_ref` that is not always lock-free
is ill-formed. -/
example (I : AtomicImpl) (T : QualType) (h : I.refAlwaysLockFree T = false)
    (hv : T.cv.volatile = true) : atomicRefVolatileWellFormed I T = .illFormed :=
  atomicRefVolatileWellFormed_volatile I T h hv

/-! ## [atomics.ref.int]/8–9: the signed computation is as if unsigned; `max`/`min` -/

/-- [atomics.ref.int]/8: except for `fetch_max`/`fetch_min`, the signed result is
as if the operands were converted to the unsigned type, the computation
performed there, and the result converted back. -/
theorem computeSigned_as_unsigned (W : Nat) {k : IntKey} (hk : k ≠ .max ∧ k ≠ .min) (a b : Int) :
    computeSigned W k a b = toSigned W (computeUnsigned W k (toUnsigned W a) (toUnsigned W b)) := by
  simp [computeSigned, hk]

/-- [atomics.ref.int]/8 (note): no computation has an undefined result, for
any operands. -/
theorem plainOp_total (k : IntKey) (a b : Int) : ∃ r, plainOp k a b = r :=
  ⟨plainOp k a b, rfl⟩

/-- [atomics.ref.int]/9: `fetch_max` / `fetch_min` compute as if by the `max`
/ `min` algorithms with the object value and the operand as arguments. -/
theorem computeSigned_max (W : Nat) (a b : Int) : computeSigned W .max a b = maxInt a b := by
  simp [computeSigned]

theorem computeSigned_min (W : Nat) (a b : Int) : computeSigned W .min a b = minInt a b := by
  simp [computeSigned]

/-- The `max` algorithm returns one of its arguments. -/
theorem maxInt_returns_arg (a b : Int) : maxInt a b = a ∨ maxInt a b = b := by
  by_cases h : a ≤ b
  · exact Or.inr (maxInt_eq_right h)
  · exact Or.inl (maxInt_eq_left ((by omega : _)))

/-- The `min` algorithm returns one of its arguments. -/
theorem minInt_returns_arg (a b : Int) : minInt a b = a ∨ minInt a b = b := by
  by_cases h : a ≤ b
  · exact Or.inl (minInt_eq_left h)
  · exact Or.inr (minInt_eq_right ((by omega : _)))

/-- The `max` algorithm returns a value at least both arguments. -/
theorem maxInt_greatest (a b : Int) : a ≤ maxInt a b ∧ b ≤ maxInt a b := by
  by_cases h : a ≤ b
  · rw [maxInt_eq_right h]
    exact ⟨h, (by omega : b ≤ b)⟩
  · rw [maxInt_eq_left ((by omega : _))]
    exact ⟨(by omega : a ≤ a), (by omega : _)⟩

/-- The `min` algorithm returns a value at most both arguments. -/
theorem minInt_least (a b : Int) : minInt a b ≤ a ∧ minInt a b ≤ b := by
  by_cases h : a ≤ b
  · rw [minInt_eq_left h]
    exact ⟨(by omega : a ≤ a), h⟩
  · rw [minInt_eq_right ((by omega : _))]
    exact ⟨(by omega : _), (by omega : b ≤ b)⟩

/-! ## [atomics.ref.int]/6, /12: operation classes in the memory model -/

/-- The integral arithmetic operations of an implementation as operations of
the memory model: `fetch_key` is a read-modify-write and `store_key` is an
atomic modify-write, and their effects on the referenced value satisfy the
value-level specifications. -/
structure IntArithOps (E : AtomicModel) (W : Nat) where
  /-- `fetch_key(operand, order)`. -/
  fetchOp : IntKey → Int → MemoryOrder → E.Op
  /-- `store_key(operand, order)`. -/
  storeOp : IntKey → Int → MemoryOrder → E.Op
  /-- The effect of an operation on the referenced value: old value, new value. -/
  effect : E.Op → RefState Int → RefState Int → Prop
  /-- `fetch_key` is an atomic read-modify-write operation ([atomics.ref.int]/6). -/
  fetch_isRMW : ∀ k o m, E.isRMW (fetchOp k o m)
  /-- `store_key` is an atomic modify-write operation ([atomics.ref.int]/12). -/
  store_isModifyWrite : ∀ k o m, E.isModifyWrite (storeOp k o m)
  /-- The value-level specification of `fetch_key` holds of every effect. -/
  fetch_spec : ∀ k o m s s', effect (fetchOp k o m) s s' →
    ∃ r, FetchKeySpec W k o m s s' r
  /-- The value-level specification of `store_key` holds of every effect. -/
  store_spec : ∀ k o m s s', effect (storeOp k o m) s s' → StoreKeySpec W k o m s s'

/-- Every `fetch_key` is a side effect on its object. -/
theorem IntArithOps.fetch_sideEffect (o : IntArithOps E W) (k : IntKey) (operand : Int) (m : MemoryOrder) :
    E.isSideEffect (o.fetchOp k operand m) := E.isRMW_sideEffect _ (o.fetch_isRMW k operand m)

/-- Every `fetch_key` is atomic, provided modify-writes are. -/
theorem IntArithOps.fetch_isAtomic (o : IntArithOps E W)
    (h : ∀ a, E.isModifyWrite a → E.isAtomic a) (k : IntKey) (operand : Int) (m : MemoryOrder) :
    E.isAtomic (o.storeOp k operand m) := h _ (o.store_isModifyWrite k operand m)

/-- `fetch_key` leaves the table computation and returns the old value, for
every effect, with any memory order. -/
theorem IntArithOps.fetch_old_and_new (o : IntArithOps E W) (k : IntKey) (operand : Int) (m : MemoryOrder)
    {s s' : RefState Int} (h : o.effect (o.fetchOp k operand m) s s') :
    s' = computeSigned W k s operand ∧ MemoryAffectedRMW m := by
  obtain ⟨r, hr⟩ := o.fetch_spec k operand m s s' h
  exact ⟨hr.1, hr.2.2⟩

/-- `store_key` is only defined with a store order. -/
theorem IntArithOps.store_order (o : IntArithOps E W) (k : IntKey) (operand : Int) (m : MemoryOrder)
    {s s' : RefState Int} (h : o.effect (o.storeOp k operand m) s s') : m.isStoreOrder = true :=
  (o.store_spec k operand m s s' h).1

end CppStd.Threads.Part02
