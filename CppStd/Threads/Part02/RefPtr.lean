import CppStd.Threads.Part02.RefInt

/-!
# [atomics.ref.pointer] Specializations for pointer types

`atomic_ref<T*>` provides `fetch_key`, `store_key` and `operator op=` for
`add`, `sub`, `max`, `min` (Table [tab:atomic.types.pointer.comp]). Pointer
arithmetic is done on integer addresses with the element size; a result that is
not valid in the context is replaced by the `reinterpret_cast` round trip
through `uintptr_t`, except during constant evaluation.
-/

namespace CppStd.Threads.Part02

/-- [atomics.ref.pointer]/1: the specialization exists for every
(possibly cv-qualified) object pointer type. -/
def IsPointerToObject (t : CppType) : Bool :=
  match t with
  | .fundamental _ => false
  | .pointer pointee => pointee.ty.isObjectType
  | _ => false

/-- The members of the pointer specializations ([atomics.ref.pointer]/4). -/
def pointerRefMembers : List String :=
  ["atomic_ref", "store_key", "operator=", "load", "exchange", "compare_exchange_weak",
   "compare_exchange_strong", "wait", "notify_one", "notify_all", "address",
   "fetch_key", "operator op=", "required_alignment", "is_lock_free", "is_always_lock_free"]

/-- [atomics.ref.pointer]/5: `difference_type` is `ptrdiff_t` and
`value_type` is `remove_pointer_t<pointer-type>`. -/
def pointerDifferenceType : String := "ptrdiff_t"

/-- Table [tab:atomic.types.pointer.comp]: keys and computations. -/
def pointerCompTable : List (IntKey × String × String) :=
  [(.add, "+", "addition"), (.sub, "-", "subtraction"), (.max, "", "maximum"), (.min, "", "minimum")]

/-- A pointer representation: addresses as integers with a validity
predicate, the element size, and the `reinterpret_cast<uintptr_t>` round trip. -/
structure PointerRepr where
  /-- Size of the pointed-to object type. -/
  elemSize : Int
  /-- Addresses valid in the context ([expr.add]). -/
  valid : Int → Bool
  /-- `reinterpret_cast<uintptr_t>(p)`. -/
  toUintptr : Int → Int
  /-- `reinterpret_cast<T*>(u)`. -/
  fromUintptr : Int → Int
  /-- Whether the evaluation is a constant evaluation. -/
  constEval : Bool
  /-- The round trip of a valid address is the address. -/
  roundtrip : ∀ p, valid p = true → fromUintptr (toUintptr p) = p

/-- `p + n` for a pointer to an object of size `elemSize`. -/
def PointerRepr.add (R : PointerRepr) (p n : Int) : Int := p + n * R.elemSize

/-- `p - n`. -/
def PointerRepr.sub (R : PointerRepr) (p n : Int) : Int := p - n * R.elemSize

/-- [atomics.ref.pointer]/2: a result that is not valid in the context is
replaced by the `reinterpret_cast` round trip, except during constant
evaluation, where it is left as is (and then not a constant expression). -/
def PointerRepr.fixup (R : PointerRepr) (p : Int) : Int :=
  if R.constEval then p else if R.valid p = true then p else R.fromUintptr (R.toUintptr p)

/-- A valid result is unchanged. -/
theorem PointerRepr.fixup_of_valid (R : PointerRepr) {p : Int} (h : R.valid p = true) : R.fixup p = p := by
  simp only [fixup]
  by_cases hc : R.constEval = true
  · simp [hc]
  · rw [if_neg hc, if_pos h]

/-- During constant evaluation the result is unchanged. -/
theorem PointerRepr.fixup_constEval (R : PointerRepr) (p : Int) (hc : R.constEval = true) :
    R.fixup p = p := by
  simp only [fixup, hc, if_pos]

/-- Outside constant evaluation the result is either valid or a round trip. -/
theorem PointerRepr.fixup_cases (R : PointerRepr) (p : Int) (hc : R.constEval = false) :
    R.fixup p = p ∨ R.fixup p = R.fromUintptr (R.toUintptr p) := by
  simp only [fixup, hc, Bool.false_eq_true, ite_false]
  by_cases h : R.valid p = true
  · rw [if_pos h]; exact Or.inl rfl
  · rw [if_neg h]; exact Or.inr rfl

/-- The maximum of two addresses and the minimum, as if by `max`/`min`. -/
def PointerRepr.max (R : PointerRepr) (p q : Int) : Int := if p ≤ q then q else p
def PointerRepr.min (R : PointerRepr) (p q : Int) : Int := if p ≤ q then p else q

/-- [atomics.ref.pointer]/6: the computation of a key on pointers. -/
def PointerRepr.compute (R : PointerRepr) (k : IntKey) (p operand : Int) : Int :=
  match k with
  | .add => R.fixup (R.add p operand)
  | .sub => R.fixup (R.sub p operand)
  | .max => R.fixup (R.max p operand)
  | .min => R.fixup (R.min p operand)
  | _ => R.fixup p

/-- [atomics.ref.pointer]/8–11: `fetch_key(operand, order)`: constraints `T`
not `const`; mandates `remove_pointer_t<pointer-type>` is a complete object
type; atomically replaces the value with the computation on the old value and
`operand`; memory affected per `order`; read-modify-write; returns the old
value. -/
def FetchKeySpecP (R : PointerRepr) (complete : Prop) (k : IntKey) (operand : Int)
    (order : MemoryOrder) (s s' : RefState Int) (result : Int) : Prop :=
  complete ∧ s' = R.compute k s operand ∧ result = s ∧ MemoryAffectedRMW order

/-- [atomics.ref.pointer]/12: the result may be an invalid address but the
program is not undefined. -/
def MayBeInvalidAddress (R : PointerRepr) (k : IntKey) (p operand : Int) : Prop :=
  R.valid (R.compute k p operand) = false

/-- [atomics.ref.pointer]/13–16: `store_key` requires a store order and stores
the computation. -/
def StoreKeySpecP (R : PointerRepr) (complete : Prop) (k : IntKey) (operand : Int)
    (order : MemoryOrder) (s s' : RefState Int) : Prop :=
  complete ∧ order.isStoreOrder = true ∧ s' = R.compute k s operand ∧ MemoryAffected true order

/-- [atomics.ref.pointer]/17–18: `p op= operand` is equivalent to
`return fetch_key(operand) op operand;`. -/
def AssignKeySpecP (R : PointerRepr) (complete : Prop) (k : IntKey) (operand : Int)
    (s s' : RefState Int) (result : Int) : Prop :=
  ∃ old : Int, FetchKeySpecP R complete k operand .seqCst s s' old ∧ result = old

/-- `fetch_add` of zero is the identity on valid addresses. -/
theorem FetchKeySpecP_add_zero (R : PointerRepr) {complete : Prop} (hc : complete)
    (s : RefState Int) (h : R.valid s = true) :
    FetchKeySpecP R complete .add 0 .seqCst s s s := by
  have h0 : R.add s 0 = s := by simp [PointerRepr.add]
  have h1 : R.compute .add s 0 = s := by
    simp only [PointerRepr.compute, h0]
    exact PointerRepr.fixup_of_valid R h
  simp only [FetchKeySpecP, h1]
  refine ⟨hc, trivial, trivial, ?_⟩
  exact MemoryAffectedRMW_all _

/-! ## [atomics.ref.pointer]/7, /12, /17: mandates and operation classes -/

/-- The pointer arithmetic operations of an implementation as operations of
the memory model, with the mandate that the pointed-to type is a complete
object type. -/
structure PointerArithOps (E : AtomicModel) (R : PointerRepr) where
  /-- `remove_pointer_t<pointer-type>` is a complete object type (mandate). -/
  completeObjectType : Prop
  /-- `fetch_key(operand, order)`. -/
  fetchOp : IntKey → Int → MemoryOrder → E.Op
  /-- `store_key(operand, order)`. -/
  storeOp : IntKey → Int → MemoryOrder → E.Op
  /-- The effect of an operation on the referenced pointer value. -/
  effect : E.Op → RefState Int → RefState Int → Prop
  /-- `fetch_key` is an atomic read-modify-write operation. -/
  fetch_isRMW : ∀ k o m, E.isRMW (fetchOp k o m)
  /-- `store_key` is an atomic modify-write operation. -/
  store_isModifyWrite : ∀ k o m, E.isModifyWrite (storeOp k o m)
  /-- The value-level specification of `fetch_key` holds of every effect. -/
  fetch_spec : ∀ k o m s s', effect (fetchOp k o m) s s' →
    ∃ r, FetchKeySpecP R completeObjectType k o m s s' r
  /-- The value-level specification of `store_key` holds of every effect. -/
  store_spec : ∀ k o m s s', effect (storeOp k o m) s s' → StoreKeySpecP R completeObjectType k o m s s'

/-- Every pointer `fetch_key` is a side effect on its object. -/
theorem PointerArithOps.fetch_sideEffect (o : PointerArithOps E R) (k : IntKey) (operand : Int)
    (m : MemoryOrder) : E.isSideEffect (o.fetchOp k operand m) :=
  E.isRMW_sideEffect _ (o.fetch_isRMW k operand m)

/-- `fetch_key` leaves the pointer computation and returns the old value, for
every effect, with any memory order. -/
theorem PointerArithOps.fetch_old_and_new (o : PointerArithOps E R) (k : IntKey) (operand : Int)
    (m : MemoryOrder) {s s' : RefState Int} (h : o.effect (o.fetchOp k operand m) s s') :
    s' = R.compute k s operand ∧ MemoryAffectedRMW m := by
  obtain ⟨r, hr⟩ := o.fetch_spec k operand m s s' h
  exact ⟨hr.2.1, hr.2.2.2⟩

/-- The raw (unfixed) pointer computation. -/
def PointerRepr.raw (R : PointerRepr) (k : IntKey) (p operand : Int) : Int :=
  match k with
  | .add => R.add p operand
  | .sub => R.sub p operand
  | .max => R.max p operand
  | .min => R.min p operand
  | _ => p

/-- The computation is the fixed-up raw computation. -/
theorem PointerRepr.compute_eq_fixup (R : PointerRepr) (k : IntKey) (p operand : Int) :
    R.compute k p operand = R.fixup (R.raw k p operand) := by
  cases k <;> rfl

/-- [atomics.ref.pointer]/10: the result may be an undefined address, but the
operations otherwise have no undefined behavior: the stored result is the raw
computation or the `reinterpret_cast<uintptr_t>` round trip of it; a valid raw
result is stored unchanged. -/
theorem PointerRepr.no_undefined_behavior (R : PointerRepr) (k : IntKey) (p operand : Int) :
    R.compute k p operand = R.raw k p operand ∨
      R.compute k p operand = R.fromUintptr (R.toUintptr (R.raw k p operand)) := by
  rw [R.compute_eq_fixup]
  cases hc : R.constEval with
  | true => rw [R.fixup_constEval _ hc]; exact Or.inl rfl
  | false =>
      rcases R.fixup_cases _ hc with h | h
      · exact Or.inl h
      · exact Or.inr h

/-- A valid raw result is stored unchanged. -/
theorem PointerRepr.compute_of_valid (R : PointerRepr) (k : IntKey) (p operand : Int)
    (h : R.valid (R.raw k p operand) = true) : R.compute k p operand = R.raw k p operand := by
  rw [R.compute_eq_fixup, R.fixup_of_valid h]

/-- During constant evaluation there is no fix-up: the raw result is stored. -/
theorem PointerRepr.compute_constEval (R : PointerRepr) (k : IntKey) (p operand : Int)
    (hc : R.constEval = true) : R.compute k p operand = R.raw k p operand := by
  rw [R.compute_eq_fixup, R.fixup_constEval _ hc]

/-! ## [atomics.ref.pointer]/10, /15: `<` on pointers to different objects -/

/-- A pointer with its complete object identity: `(object, offset)`. -/
abbrev ObjectPtr := Nat × Int

/-- The built-in `<` compares offsets when the pointers point into the same
complete object (or subobjects thereof). -/
def PointerOrder (lt : ObjectPtr → ObjectPtr → Bool) : Prop :=
  ∀ o a b, lt (o, a) (o, b) = decide (a < b)

/-- Within one complete object the built-in `<` is a strict weak order. -/
theorem PointerOrder_irrefl {lt : ObjectPtr → ObjectPtr → Bool} (h : PointerOrder lt) (p : ObjectPtr) :
    lt p p = false := by
  obtain ⟨o, a⟩ := p
  rw [h]
  simp

theorem PointerOrder_trans {lt : ObjectPtr → ObjectPtr → Bool} (h : PointerOrder lt)
    {o : Nat} {a b c : Int} (h1 : lt (o, a) (o, b) = true) (h2 : lt (o, b) (o, c) = true) :
    lt (o, a) (o, c) = true := by
  rw [h] at h1 h2 ⊢
  have ha : a < b := by simpa using h1
  have hb : b < c := by simpa using h2
  simp only [decide_eq_true_eq]
  omega

/-- [atomics.ref.pointer]/10 (note): pointers to different complete objects
are not ordered by the built-in `<`: two admissible implementations agree on
every pair of pointers into the same object yet order a cross-object pair
differently, so no strict weak ordering on all pointers follows from the
within-object rule. -/
theorem noStrictWeakOrderAcrossObjects :
    ∃ ltA ltB : ObjectPtr → ObjectPtr → Bool,
      PointerOrder ltA ∧ PointerOrder ltB ∧ ltA (0, 1) (1, 0) ≠ ltB (0, 1) (1, 0) := by
  refine ⟨fun p q => if p.1 = q.1 then decide (p.2 < q.2) else decide (p.1 < q.1),
          fun p q => if p.1 = q.1 then decide (p.2 < q.2) else decide (q.1 < p.1), ?_, ?_, ?_⟩
  · intro o a b
    simp
  · intro o a b
    simp
  · decide

end CppStd.Threads.Part02
