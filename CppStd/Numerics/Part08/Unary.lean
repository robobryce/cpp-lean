import CppStd.Numerics.Part08.Class

/-!
# [simd.unary]: Unary operators

Effects are applied as unary element-wise operations ([simd.unary]/1). Each
operator is constrained by a `requires (const value_type a) { ... }` clause,
which is modeled as a `Bool` field recording whether the value-type operation
exists; the operation itself is a function on `α` supplied by the same record.
The constrained operators return `none` when the constraint fails.
-/

namespace CppStd.Numerics.Part08

/-- The unary operations of the `value_type` required by [simd.unary], each
paired with the `Bool` that records the `requires (const value_type a) { ... }`
clause. -/
structure UnaryOps (α : Type u) where
  /-- `++a`: the value of `a` after incrementing by one. -/
  inc : α → α
  /-- `--a`: the value of `a` after decrementing by one. -/
  dec : α → α
  /-- `!a` ([expr.unary.op]). -/
  lnot : α → α
  /-- `~a`. -/
  bnot : α → α
  /-- `+a`. -/
  uplus : α → α
  /-- `-a`. -/
  neg : α → α
  /-- `requires (value_type a) { ++a; }` -/
  hasInc : Bool
  /-- `requires (value_type a) { a++; }` -/
  hasPostInc : Bool
  /-- `requires (value_type a) { --a; }` -/
  hasDec : Bool
  /-- `requires (value_type a) { a--; }` -/
  hasPostDec : Bool
  /-- `requires (const value_type a) { !a; }` -/
  hasNot : Bool
  /-- `requires (const value_type a) { ~a; }` -/
  hasBNot : Bool
  /-- `requires (const value_type a) { +a; }` -/
  hasPlus : Bool
  /-- `requires (const value_type a) { -a; }` -/
  hasNeg : Bool

/-- The operations of the standard signed integer types. -/
def UnaryOps.int : UnaryOps Int where
  inc a := a + 1
  dec a := a - 1
  lnot a := if a = 0 then 1 else 0
  bnot a := -a - 1
  uplus a := a
  neg a := -a
  hasInc := true
  hasPostInc := true
  hasDec := true
  hasPostDec := true
  hasNot := true
  hasBNot := true
  hasPlus := true
  hasNeg := true

/-! ## `operator++` ([simd.unary]) -/

/-- [simd.unary]/2, Constraints, Effects and Returns: if `++a` is well-formed,
`++v` increments every element by one and returns `*this`; otherwise the
operator is not selected (`none`). -/
def UnaryOps.preInc? (op : UnaryOps α) {n : Nat} (v : Vec α n) : Option (Vec α n) :=
  if op.hasInc then some (v.map op.inc) else none

theorem UnaryOps.preInc?_eq_some_iff {op : UnaryOps α} {n : Nat} {v w : Vec α n} :
    op.preInc? v = some w ↔ op.hasInc = true ∧ w = v.map op.inc := by
  simp only [UnaryOps.preInc?]
  by_cases h : op.hasInc = true
  · simp [h, eq_comm]
  · simp [h]

theorem UnaryOps.preInc?_get {op : UnaryOps α} {n : Nat} {v w : Vec α n}
    (h : op.preInc? v = some w) (i : Fin n) : w.get i = op.inc (v.get i) := by
  rw [UnaryOps.preInc?_eq_some_iff] at h
  rw [h.2]; rfl

/-- [simd.unary]/4: `v++` increments every element by one and returns a copy
of `*this` *before* incrementing: the pair is the (old, new) value. -/
def UnaryOps.postInc? (op : UnaryOps α) {n : Nat} (v : Vec α n) :
    Option (Vec α n × Vec α n) :=
  if op.hasPostInc then some (v, v.map op.inc) else none

theorem UnaryOps.postInc?_eq_some_iff {op : UnaryOps α} {n : Nat} {v old new : Vec α n} :
    op.postInc? v = some (old, new) ↔ op.hasPostInc = true ∧ old = v ∧ new = v.map op.inc := by
  simp only [UnaryOps.postInc?]
  by_cases h : op.hasPostInc = true
  · simp [h, eq_comm]
  · simp [h]

/-- The result of `v++` is the value before incrementing. -/
theorem UnaryOps.postInc?_returns_copy {op : UnaryOps α} {n : Nat} {v old new : Vec α n}
    (h : op.postInc? v = some (old, new)) : old = v := (UnaryOps.postInc?_eq_some_iff.mp h).2.1

/-- After `v++` every element has been incremented by one. -/
theorem UnaryOps.postInc?_effects {op : UnaryOps α} {n : Nat} {v old new : Vec α n}
    (h : op.postInc? v = some (old, new)) (i : Fin n) : new.get i = op.inc (v.get i) := by
  rw [(UnaryOps.postInc?_eq_some_iff.mp h).2.2]; rfl

/-! ## `operator--` ([simd.unary]) -/

/-- [simd.unary]/6: if `--a` is well-formed, `--v` decrements every element by
one and returns `*this`. -/
def UnaryOps.preDec? (op : UnaryOps α) {n : Nat} (v : Vec α n) : Option (Vec α n) :=
  if op.hasDec then some (v.map op.dec) else none

theorem UnaryOps.preDec?_eq_some_iff {op : UnaryOps α} {n : Nat} {v w : Vec α n} :
    op.preDec? v = some w ↔ op.hasDec = true ∧ w = v.map op.dec := by
  simp only [UnaryOps.preDec?]
  by_cases h : op.hasDec = true
  · simp [h, eq_comm]
  · simp [h]

/-- [simd.unary]/8: `v--` decrements every element by one and returns a copy
of `*this` before decrementing. -/
def UnaryOps.postDec? (op : UnaryOps α) {n : Nat} (v : Vec α n) :
    Option (Vec α n × Vec α n) :=
  if op.hasPostDec then some (v, v.map op.dec) else none

theorem UnaryOps.postDec?_eq_some_iff {op : UnaryOps α} {n : Nat} {v old new : Vec α n} :
    op.postDec? v = some (old, new) ↔ op.hasPostDec = true ∧ old = v ∧ new = v.map op.dec := by
  simp only [UnaryOps.postDec?]
  by_cases h : op.hasPostDec = true
  · simp [h, eq_comm]
  · simp [h]

/-- The result of `v--` is the value before decrementing. -/
theorem UnaryOps.postDec?_returns_copy {op : UnaryOps α} {n : Nat} {v old new : Vec α n}
    (h : op.postDec? v = some (old, new)) : old = v := (UnaryOps.postDec?_eq_some_iff.mp h).2.1

/-- After `v--` every element has been decremented by one. -/
theorem UnaryOps.postDec?_effects {op : UnaryOps α} {n : Nat} {v old new : Vec α n}
    (h : op.postDec? v = some (old, new)) (i : Fin n) : new.get i = op.dec (v.get i) := by
  rw [(UnaryOps.postDec?_eq_some_iff.mp h).2.2]; rfl

/-- Decrementing undoes an increment when the value-type operations do. -/
theorem UnaryOps.dec_inc {op : UnaryOps α} (h : ∀ a, op.dec (op.inc a) = a) (a : α) :
    op.dec (op.inc a) = a := h a

/-! ## `operator!` ([simd.unary]) -/

/-- [simd.unary]/10: if `!a` is well-formed, `!v` is a `basic_mask` whose `i`th
element is `!v[i]` (converted to `bool`) for all `i` in `[0, size())`. -/
def UnaryOps.not? (op : UnaryOps α) (toBool : α → Bool) {n : Nat} (v : Vec α n) :
    Option (Mask n) :=
  if op.hasNot then some (Vec.generate n (fun i => toBool (op.lnot (v.get i)))) else none

theorem UnaryOps.not?_eq_some_iff {op : UnaryOps α} {toBool : α → Bool} {n : Nat} {v : Vec α n}
    {m : Mask n} : op.not? toBool v = some m ↔ op.hasNot = true ∧
      ∀ i : Fin n, m.get i = toBool (op.lnot (v.get i)) := by
  simp only [UnaryOps.not?]
  by_cases h : op.hasNot = true
  · rw [h]
    simp only [ite_true, Option.some.injEq]
    constructor
    · intro h'; refine ⟨trivial, fun i => ?_⟩; rw [← h']; rfl
    · intro h'; exact Vec.ext fun i => (h'.2 i).symm
  · simp [h]

/-! ## `operator~` ([simd.unary]) -/

/-- [simd.unary]/12: if `~a` is well-formed, `~v` has `i`th element `~v[i]`. -/
def UnaryOps.bnot? (op : UnaryOps α) {n : Nat} (v : Vec α n) : Option (Vec α n) :=
  if op.hasBNot then some (v.map op.bnot) else none

theorem UnaryOps.bnot?_eq_some_iff {op : UnaryOps α} {n : Nat} {v w : Vec α n} :
    op.bnot? v = some w ↔ op.hasBNot = true ∧ w = v.map op.bnot := by
  simp only [UnaryOps.bnot?]
  by_cases h : op.hasBNot = true
  · simp [h, eq_comm]
  · simp [h]

theorem UnaryOps.bnot?_get {op : UnaryOps α} {n : Nat} {v w : Vec α n}
    (h : op.bnot? v = some w) (i : Fin n) : w.get i = op.bnot (v.get i) := by
  rw [UnaryOps.bnot?_eq_some_iff] at h
  rw [h.2]; rfl

/-! ## `operator+` and `operator-` ([simd.unary]) -/

/-- [simd.unary]/14: if `+a` is well-formed, `+v` is `*this`. -/
def UnaryOps.uplus? (op : UnaryOps α) {n : Nat} (v : Vec α n) : Option (Vec α n) :=
  if op.hasPlus then some v else none

theorem UnaryOps.uplus?_returns_this {op : UnaryOps α} {n : Nat} (v : Vec α n)
    (h : op.hasPlus = true) : op.uplus? v = some v := by simp [UnaryOps.uplus?, h]

/-- [simd.unary]/16: if `-a` is well-formed, `-v` has `i`th element `-v[i]`. -/
def UnaryOps.neg? (op : UnaryOps α) {n : Nat} (v : Vec α n) : Option (Vec α n) :=
  if op.hasNeg then some (v.map op.neg) else none

theorem UnaryOps.neg?_eq_some_iff {op : UnaryOps α} {n : Nat} {v w : Vec α n} :
    op.neg? v = some w ↔ op.hasNeg = true ∧ w = v.map op.neg := by
  simp only [UnaryOps.neg?]
  by_cases h : op.hasNeg = true
  · simp [h, eq_comm]
  · simp [h]

theorem UnaryOps.neg?_get {op : UnaryOps α} {n : Nat} {v w : Vec α n}
    (h : op.neg? v = some w) (i : Fin n) : w.get i = op.neg (v.get i) := by
  rw [UnaryOps.neg?_eq_some_iff] at h
  rw [h.2]; rfl

/- For `int`, increment is `+ 1`, the unary `+` is the identity, and `-` is
negation ([expr.unary.op]). -/
#guard (UnaryOps.int.preInc? (Vec.generate 3 (fun i : Fin 3 => (i.val : Int)))) == some (Vec.generate 3 (fun i : Fin 3 => (i.val : Int) + 1))
#guard (UnaryOps.int.postInc? (Vec.generate 3 (fun i : Fin 3 => (i.val : Int)))) == some (Vec.generate 3 (fun i : Fin 3 => (i.val : Int)), Vec.generate 3 (fun i : Fin 3 => (i.val : Int) + 1))
#guard (UnaryOps.int.uplus? (Vec.generate 3 (fun i : Fin 3 => (i.val : Int)))) == some (Vec.generate 3 (fun i : Fin 3 => (i.val : Int)))
#guard (UnaryOps.int.neg? (Vec.generate 3 (fun i : Fin 3 => (i.val : Int)))) == some (Vec.generate 3 (fun i : Fin 3 => -(i.val : Int)))
#guard (UnaryOps.int.not? (fun a => a != 0) (Vec.generate 3 (fun i : Fin 3 => (i.val : Int)))) == some (Vec.generate 3 (fun i : Fin 3 => (i.val : Int) == 0))

/-- A value type without unary `~` does not select `operator~`. -/
def UnaryOps.noBNot : UnaryOps Int := { UnaryOps.int with hasBNot := false }

#guard (UnaryOps.noBNot.bnot? (Vec.const 3 0)) == none
#guard (UnaryOps.noBNot.uplus? (Vec.const 3 0)) == some (Vec.const 3 0)

end CppStd.Numerics.Part08
