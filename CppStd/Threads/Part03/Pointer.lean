import CppStd.Threads.Part03.Int

/-!
# [atomics.types.pointer] Specialization for pointers

Pointers to `T` are modeled as an object identity plus a byte offset; the
arithmetic (`+`, `-` by a `ptrdiff_t`, `max`, `min`) and the validity of a
pointer value "in the context of the evaluation" are parameters.
-/

namespace CppStd.Threads.Part03

/-- A pointer to `T` ([basic.compound]): the object (or subobject) it points
into and its byte offset from the beginning of that object. -/
structure Pointer where
  /-- Identity of the complete object (0 for a null pointer). -/
  obj : Nat
  /-- Byte offset within the object. -/
  off : Int
  deriving Repr, DecidableEq, Inhabited

/-- The operand of a pointer computation: a `ptrdiff_t` for `add` and `sub`, a
pointer for `max` and `min` (Table [atomic.types.pointer.comp]). -/
inductive PtrOperand where
  /-- A `ptrdiff_t` operand. -/
  | diff (n : Int)
  /-- A `T*` operand. -/
  | ptr (p : Pointer)
  deriving Repr, DecidableEq

/-- The keys of the pointer specializations ([atomics.types.pointer]). -/
inductive PtrKey where
  /-- `add`, operator `+`: addition. -/
  | add
  /-- `sub`, operator `-`: subtraction. -/
  | sub
  /-- `max`: maximum. -/
  | max
  /-- `min`: minimum. -/
  | min
  deriving Repr, DecidableEq, Inhabited

/-- The keys of the pointer specializations. -/
def PtrKey.all : List PtrKey := [.add, .sub, .max, .min]

/-- Table [atomic.types.pointer.comp]: correspondence among key, operator and
computation. -/
def tableAtomicTypesPointerComp : List (PtrKey × Option String × String) :=
  [(.add, some "+", "addition"), (.sub, some "-", "subtraction"),
   (.max, none, "maximum"), (.min, none, "minimum")]

theorem tableAtomicTypesPointerComp_complete : tableAtomicTypesPointerComp.map (·.1) = PtrKey.all := rfl

/-- The keys with an operator, hence with an `operator op=`. -/
def PtrKey.compoundKeys : List PtrKey := [.add, .sub]

/-- Spelling of the key in member names. -/
def PtrKey.name : PtrKey → String
  | .add => "add" | .sub => "sub" | .max => "max" | .min => "min"

/-- Pointer arithmetic of `T*` for a type `T` of size `size` bytes. -/
structure PointerArith where
  /-- `sizeof(T) ≥ 1`. -/
  size : Int
  size_pos : 0 < size
  /-- `p < q` for pointers ([expr.rel]); not a strict weak ordering across
  unrelated objects (see the Note of [atomics.types.pointer]). -/
  lt : Pointer → Pointer → Bool
  /-- Whether a pointer value is valid in the context of the evaluation
  ([basic.compound]). -/
  valid : Pointer → Pointer → Bool
  /-- `reinterpret_cast<T*>(reinterpret_cast<uintptr_t>(p))` for a pointer
  value `p` that is not valid in the context. -/
  roundTrip : Pointer → Pointer
  /-- The result of the round trip through `uintptr_t` is a valid pointer value. -/
  roundTrip_valid : ∀ ctx p, valid ctx (roundTrip p) = true

/-- Pointer addition `p + n` ([expr.add]). -/
def PointerArith.add (P : PointerArith) (p : Pointer) (n : Int) : Pointer :=
  ⟨p.obj, p.off + n * P.size⟩

/-- Pointer subtraction `p - n`. -/
def PointerArith.sub (P : PointerArith) (p : Pointer) (n : Int) : Pointer :=
  ⟨p.obj, p.off - n * P.size⟩

/-- `std::max(a, b)` ([alg.min.max]): returns `b` if `a < b`, otherwise `a`. -/
def ptrMax (lt : Pointer → Pointer → Bool) (a b : Pointer) : Pointer :=
  if lt a b then b else a

/-- `std::min(a, b)` ([alg.min.max]): returns `b` if `b < a`, otherwise `a`. -/
def ptrMin (lt : Pointer → Pointer → Bool) (a b : Pointer) : Pointer :=
  if lt b a then b else a

/-- The computation of a key applied to the object value and the operand, when
the operand has the type Table [atomic.types.pointer.comp] requires. -/
def PointerArith.compute (P : PointerArith) : PtrKey → Pointer → PtrOperand → Option Pointer
  | .add, p, .diff n => some (P.add p n)
  | .sub, p, .diff n => some (P.sub p n)
  | .max, p, .ptr q => some (ptrMax P.lt p q)
  | .min, p, .ptr q => some (ptrMin P.lt p q)
  | _, _, _ => none

/-- [atomics.types.pointer]/2: "Except during constant evaluation, when an
operation on an atomic pointer would otherwise result in a pointer value `p`
that is not valid in the context of the evaluation, that result instead is
`reinterpret_cast<T*>(reinterpret_cast<uintptr_t>(p))`." -/
def PointerArith.sanitize (P : PointerArith) (constEval : Bool) (ctx : Pointer) (p : Pointer) : Pointer :=
  if constEval || P.valid ctx p then p else P.roundTrip p

/-- Outside constant evaluation, the result of an operation is always a valid
pointer value. -/
theorem PointerArith.sanitize_valid (P : PointerArith) (constEval : Bool) (ctx p : Pointer)
    (h : constEval = false) : P.valid ctx (P.sanitize constEval ctx p) = true := by
  unfold PointerArith.sanitize
  rw [h, Bool.false_or]
  by_cases hv : P.valid ctx p = true
  · rw [if_pos hv]; exact hv
  · rw [if_neg hv]; exact P.roundTrip_valid ctx p

/-- [atomics.types.pointer]/1: "There is a specialization of the
`atomic` class template for pointers. Specializations of this
specialization are standard-layout structs. They each have a trivial
destructor." -/
def atomicPointerProps : ClassProps := ClassProps.standardLayoutStruct

/-! ## Synopsis -/

/-- An overload in a pair `Overload.pair` is `noexcept`. -/
theorem Overload.mem_pair_noexcept {d : Bool} {o : Overload} (ho : o ∈ Overload.pair d) :
    o.noexcept = true := by
  simp only [Overload.pair, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> rfl

/-- The operations of `atomic<T*>` listed in [atomics.types.pointer]. -/
def pointerOperations : List Member :=
  [.isLockFree, .store, .assign, .load, .conv, .exchange] ++
  [(.casWeak), .casStrong] ++
  (PtrKey.all.map (Member.fetch ·.name) ++ PtrKey.all.map (Member.fetch ·.name) ++
   PtrKey.all.map (Member.storeKey ·.name) ++ PtrKey.all.map (Member.storeKey ·.name) ++
   PtrKey.compoundKeys.map (Member.opAssign ·.name)) ++
  [.postInc, .postDec, .preInc, .preDec, .wait, .notifyOne, .notifyAll]

/-- The synopsis of `atomic<T*>`: as the primary template, with the pointer
arithmetic members; `compare_exchange` and the arithmetic members have four
overloads (`volatile`/non-`volatile`, with one or two `memory_order`
arguments). -/
def pointerSynopsis : List (Member × List Overload) :=
  [(.ctorDefault, Overload.ctor true), (.ctorValue, Overload.ctor true),
   (.copyCtor, Overload.deletedCopy), (.copyAssign, Overload.deletedCopy)] ++
  (pointerOperations.map (fun m => (m, Overload.pair false)))

/-- Every operation of the pointer specialization is declared as a
non-`volatile` `constexpr` overload and a `volatile` non-`constexpr`
overload (each `noexcept`). -/
theorem pointerSynopsis_noexcept :
    ∀ m ∈ pointerSynopsis, ∀ o ∈ m.2, o.deleted = true ∨ o.noexcept = true := by
  intro m hm o ho
  rcases List.mem_append.1 hm with hm | hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · rcases List.mem_singleton.1 ho with rfl; exact Or.inr rfl
    · rcases List.mem_singleton.1 ho with rfl; exact Or.inr rfl
    · simp only [Overload.deletedCopy, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h <;> rw [h] <;> exact Or.inl rfl
    · simp only [Overload.deletedCopy, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with h | h | h <;> rw [h] <;> exact Or.inl rfl
  · obtain ⟨m', _, rfl⟩ := List.mem_map.1 hm
    exact Or.inr (Overload.mem_pair_noexcept ho)

theorem pointerSynopsis_lookup :
    pointerOperations.all (fun m => pointerSynopsis.lookup m == some (Overload.pair false)) := by
  decide

/-- In the synopsis of `atomic<T*>`, an overload of an operation is `constexpr`
if and only if it is not the `volatile` overload. -/
theorem pointerSynopsis_constexpr_iff_not_volatile (m : Member) (o : Overload)
    (hm : m ∈ pointerOperations) (ho : o ∈ ((pointerSynopsis.lookup m).getD [])) :
    o.constexpr = !o.volatile := by
  have h := List.all_eq_true.1 pointerSynopsis_lookup m hm
  rw [beq_iff_eq] at h
  rw [h] at ho
  exact Overload.mem_pair ho

/-! ## The arithmetic members -/

/-- [atomics.types.pointer]/6, Mandates: "`T` is a complete object type", for
`fetch_key`, `store_key` and `operator op=`. Note: "Pointer arithmetic on
`void*` or function pointers is ill-formed." -/
def completeObjectTypeMandate (complete : Bool) : CppStd.Requirement :=
  ⟨complete = true, .illFormed⟩

/-- The `fetch_key`/`store_key` operations are ill-formed unless `T` is a
complete object type; `void*` and function pointers are not. -/
theorem completeObjectTypeMandate_void (complete : Bool) (h : complete = false) :
    (completeObjectTypeMandate complete).onViolation = CppStd.Conformance.illFormed ∧
      ¬ (completeObjectTypeMandate complete).holds := by
  simp [completeObjectTypeMandate, h]

/-- `atomic<T*>` with pointer arithmetic `P`: the primary operations plus the
pointer arithmetic members of [atomics.types.pointer]. -/
structure PointerAtomicOps (P : PointerArith) extends AtomicOps Pointer (ValueReprEq.ofDecidableEq Pointer) where
  /-- `fetch_key(operand, order)`: the returned value and the post-state value. -/
  fetch : MemoryOrder → PtrKey → Pointer → PtrOperand → Pointer × Pointer
  /-- Returns: "Atomically, the value pointed to by `this` immediately before
  the effects". -/
  fetch_returns : ∀ o k v op, (fetch o k v op).1 = v
  /-- Effects: "Atomically replaces the value pointed to by `this` with the
  result of the computation applied to the value pointed to by `this` and the
  given `operand`"; the result may be an undefined address, which outside
  constant evaluation is replaced by the round trip through `uintptr_t`. -/
  fetch_effect : ∀ o k v op ctx constEval, (fetch o k v op).2 =
      Option.getD (Option.map (P.sanitize constEval ctx) (P.compute k v op)) v
  /-- `store_key(operand, order)`: the post-state value. -/
  storeKey : MemoryOrder → PtrKey → Pointer → PtrOperand → Pointer
  /-- Effects: an atomic modify-write operation with the same computation. -/
  storeKey_effect : ∀ o k v op ctx constEval, storeKey o k v op =
      Option.getD (Option.map (P.sanitize constEval ctx) (P.compute k v op)) v
  /-- `operator op=(operand)`: "Equivalent to `return fetch_key(operand) op
  operand`", with the operator of Table [atomic.types.pointer.comp]. -/
  opAssign : MemoryOrder → PtrKey → Pointer → Int → Pointer × Pointer
  opAssign_spec : ∀ o k v n, k ∈ PtrKey.compoundKeys →
    opAssign o k v n =
      ((if k = .add then P.add (fetch o k v (.diff n)).2 n else P.sub (fetch o k v (.diff n)).2 n),
        (fetch o k v (.diff n)).2)

/-- The computation of `add`/`sub` never fails: the operand is a `ptrdiff_t`. -/
theorem PointerArith.compute_add_sub (P : PointerArith) (p : Pointer) (n : Int) :
    P.compute .add p (.diff n) = some (P.add p n) ∧ P.compute .sub p (.diff n) = some (P.sub p n) := ⟨rfl, rfl⟩

/-- The computation of `max`/`min` never fails when the operand is a pointer. -/
theorem PointerArith.compute_max_min (P : PointerArith) (p q : Pointer) :
    P.compute .max p (.ptr q) = some (ptrMax P.lt p q) ∧ P.compute .min p (.ptr q) = some (ptrMin P.lt p q) := ⟨rfl, rfl⟩

/-- A computation with an operand of the wrong type does not exist (the call
is ill-formed): `fetch_add` takes a `ptrdiff_t`. -/
theorem PointerArith.compute_wrong_operand (P : PointerArith) (k : PtrKey) (p : Pointer) :
    (∃ op, P.compute k p op = none) := by
  cases k with
  | add | sub => exact ⟨.ptr p, rfl⟩
  | max | min => exact ⟨.diff 0, rfl⟩

/-- The result of `fetch_add` is the result of the computation: "The result
may be an undefined address, but the operations otherwise have no undefined
behavior". -/
theorem PointerAtomicOps.fetch_add_effect {P : PointerArith} (a : PointerAtomicOps P) (o : MemoryOrder) (v : Pointer) (n : Int)
    (ctx : Pointer) : (a.fetch o .add v (.diff n)).2 =
      if P.valid ctx (P.add v n) then P.add v n else P.roundTrip (P.add v n) := by
  rw [a.fetch_effect o .add v (.diff n) ctx false, (PointerArith.compute_add_sub P v n).1]
  simp only [Option.map_some, Option.getD_some, PointerArith.sanitize, Bool.false_or]

/-- `fetch_max` computes `max(v, operand)`; for `fetch_min`, `min(v, operand)`
([atomics.types.pointer]/6, last paragraph). -/
theorem PointerAtomicOps.fetch_max_effect {P : PointerArith} (a : PointerAtomicOps P) (o : MemoryOrder) (v q : Pointer)
    (ctx : Pointer) : (a.fetch o .max v (.ptr q)).2 =
      if P.valid ctx (ptrMax P.lt v q) then ptrMax P.lt v q else P.roundTrip (ptrMax P.lt v q) := by
  rw [a.fetch_effect o .max v (.ptr q) ctx false, (PointerArith.compute_max_min P v q).1]
  simp only [Option.map_some, Option.getD_some, PointerArith.sanitize, Bool.false_or]

/-- [atomics.types.pointer]/6, Note: "`<` does not establish a strict weak
ordering if the pointers point to different complete objects": the
specification nevertheless uses it, so `fetch_max` may yield either argument
when the pointers are unrelated. Model: a pointer ordering that is not a
strict weak ordering is still an admissible parameter. -/
def unrelatedPointers (p q : Pointer) : Prop := p.obj ≠ q.obj

/-- `max(a, b)` is `b` when `a < b`. -/
theorem ptrMax_of_lt {lt : Pointer → Pointer → Bool} {a b : Pointer} (h : lt a b = true) :
    ptrMax lt a b = b := by simp [ptrMax, h]

/-- `max(a, b)` is `a` when not `a < b`. -/
theorem ptrMax_of_not_lt {lt : Pointer → Pointer → Bool} {a b : Pointer} (h : lt a b = false) :
    ptrMax lt a b = a := by simp [ptrMax, h]

/-- `min(a, b)` is `b` when `b < a`. -/
theorem ptrMin_of_lt {lt : Pointer → Pointer → Bool} {a b : Pointer} (h : lt b a = true) :
    ptrMin lt a b = b := by simp [ptrMin, h]

/-- `min(a, b)` is `a` when not `b < a`. -/
theorem ptrMin_of_not_lt {lt : Pointer → Pointer → Bool} {a b : Pointer} (h : lt b a = false) :
    ptrMin lt a b = a := by simp [ptrMin, h]

/-- When `lt` is asymmetric (as a strict weak ordering is) and `a` and `b`
are comparable, `max` and `min` of `a` and `b` are the larger and the smaller
argument, respectively. -/
theorem ptrMax_min_comparable {lt : Pointer → Pointer → Bool}
    (hasym : ∀ a b, lt a b = true → lt b a = false) {a b : Pointer}
    (h : lt a b = true ∨ lt b a = true) :
    (ptrMax lt a b = b ∧ ptrMin lt a b = a) ∨ (ptrMax lt a b = a ∧ ptrMin lt a b = b) := by
  rcases h with h | h
  · exact Or.inl ⟨ptrMax_of_lt h, ptrMin_of_not_lt (hasym _ _ h)⟩
  · exact Or.inr ⟨ptrMax_of_not_lt (hasym _ _ h), ptrMin_of_lt h⟩

/-- For equal arguments, `max` and `min` both return the argument. -/
theorem ptrMax_self (lt : Pointer → Pointer → Bool) (a : Pointer) :
    ptrMax lt a a = a ∧ ptrMin lt a a = a := by
  constructor <;> simp [ptrMax, ptrMin]

/-! ## Checks -/

/-- A simple pointer arithmetic: `T` has size 4, pointers into the same object
compare by offset, every pointer is valid. -/
def simplePointerArith : PointerArith where
  size := 4
  size_pos := by decide
  lt p q := p.obj = q.obj && p.off < q.off
  valid _ _ := true
  roundTrip p := p
  roundTrip_valid _ _ := rfl

example : simplePointerArith.add ⟨1, 8⟩ 3 = ⟨1, 20⟩ := by decide
example : simplePointerArith.sub ⟨1, 8⟩ 3 = ⟨1, -4⟩ := by decide
example : ptrMax simplePointerArith.lt ⟨1, 8⟩ ⟨1, 20⟩ = ⟨1, 20⟩ := by decide
example : ptrMin simplePointerArith.lt ⟨1, 8⟩ ⟨1, 20⟩ = ⟨1, 8⟩ := by decide
example : ptrMax simplePointerArith.lt ⟨1, 8⟩ ⟨2, 20⟩ = ⟨1, 8⟩ := by decide
example : simplePointerArith.sanitize false ⟨0, 0⟩ ⟨7, 100⟩ = ⟨7, 100⟩ := by decide

end CppStd.Threads.Part03
