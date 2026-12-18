import CppStd.Numerics.Part10.Mask

/-!
# [simd.mask.nonmembers] `basic_mask` non-member operations
-/

namespace CppStd.Numerics.Part10

/-! ## [simd.mask.binary] -/

/-- [simd.mask.binary]/1: *op* applied to two `bool` elements
([expr.log.and], [expr.log.or], [expr.bit.and], [expr.or], [expr.xor]). -/
def BinaryOp.apply : BinaryOp → Bool → Bool → Bool
  | .logicalAnd, a, b => a && b
  | .logicalOr, a, b => a || b
  | .bitAnd, a, b => a && b
  | .bitOr, a, b => a || b
  | .bitXor, a, b => a != b

/-- [simd.mask.binary]/2: the result of applying *op* to `lhs` and `rhs` as
a binary element-wise operation ([simd.general]): element `i` of the result
is *op* applied to element `i` of each operand. -/
def Mask.binary (op : BinaryOp) (lhs rhs : Mask n) : Mask n :=
  Vector.zipWith op.apply lhs rhs

/-- [simd.mask.binary]/2. -/
theorem Mask.binary_getElem (op : BinaryOp) (lhs rhs : Mask n) (i : Nat) (h : i < n) :
    (Mask.binary op lhs rhs)[i] = op.apply lhs[i] rhs[i] := by simp [Mask.binary]

/-- [simd.mask.binary]/2: on masks `&&` coincides with `&` and `||` with `|`
(there is no short-circuit evaluation for an element-wise operation). -/
theorem Mask.binary_logical_eq_bit (lhs rhs : Mask n) :
    Mask.binary .logicalAnd lhs rhs = Mask.binary .bitAnd lhs rhs ∧
    Mask.binary .logicalOr lhs rhs = Mask.binary .bitOr lhs rhs := ⟨rfl, rfl⟩

/-- Every binary mask operator is commutative. -/
theorem Mask.binary_comm (op : BinaryOp) (lhs rhs : Mask n) :
    Mask.binary op lhs rhs = Mask.binary op rhs lhs := by
  apply Vector.ext; intro i h
  simp only [Mask.binary_getElem]
  cases op <;> cases lhs[i] <;> cases rhs[i] <;> rfl

/-- De Morgan for masks ([simd.mask.unary]/2 with [simd.mask.binary]/2). -/
theorem Mask.not_and (lhs rhs : Mask n) :
    (Mask.binary .bitAnd lhs rhs).not = Mask.binary .bitOr lhs.not rhs.not := by
  apply Vector.ext; intro i h
  simp only [Mask.binary_getElem, Mask.not_getElem]
  cases lhs[i] <;> cases rhs[i] <;> rfl

#guard Mask.binary .bitXor (#v[true, true, false, false] : Mask 4) #v[true, false, true, false]
  = #v[false, true, true, false]
#guard Mask.binary .logicalAnd (#v[true, true, false, false] : Mask 4) #v[true, false, true, false]
  = #v[true, false, false, false]

/-! ## [simd.mask.cassign] -/

/-- [simd.mask.cassign]/1: the binary operator underlying a compound
assignment ([expr.assign]). -/
def CassignOp.toBinary : CassignOp → BinaryOp
  | .andAssign => .bitAnd
  | .orAssign => .bitOr
  | .xorAssign => .bitXor

/-- Which operand object a returned reference denotes. -/
inductive OperandRef where
  | lhs | rhs
  deriving Repr, DecidableEq

/-- Outcome of a compound assignment: the new value of the object `lhs`
denotes, and which object the returned `basic_mask&` refers to. `rhs` is
`const` and unchanged. -/
structure CassignResult (n : Nat) where
  lhs : Mask n
  returned : OperandRef
  deriving Repr, DecidableEq

/-- [simd.mask.cassign]/2–3: *Effects*: applies *op* to `lhs` and `rhs` as a
binary element-wise operation (storing into `lhs`); *Returns*: `lhs`. -/
def Mask.cassign (op : CassignOp) (lhs rhs : Mask n) : CassignResult n :=
  { lhs := Mask.binary op.toBinary lhs rhs, returned := .lhs }

/-- [simd.mask.cassign]/2: element `i` of `lhs` afterwards. -/
theorem Mask.cassign_getElem (op : CassignOp) (lhs rhs : Mask n) (i : Nat) (h : i < n) :
    (Mask.cassign op lhs rhs).lhs[i] = op.toBinary.apply lhs[i] rhs[i] := by
  simp [Mask.cassign, Mask.binary]

/-- [simd.mask.cassign]/3. -/
theorem Mask.cassign_returns_lhs (op : CassignOp) (lhs rhs : Mask n) :
    (Mask.cassign op lhs rhs).returned = .lhs := rfl

/-- `k ^= k` clears every element. -/
theorem Mask.xorAssign_self (k : Mask n) :
    (Mask.cassign .xorAssign k k).lhs = Mask.broadcast n false := by
  apply Vector.ext; intro i h
  simp [Mask.cassign, Mask.binary, Mask.broadcast, CassignOp.toBinary, BinaryOp.apply]

/-- `&=` and `|=` are idempotent. -/
theorem Mask.andAssign_self (k : Mask n) : (Mask.cassign .andAssign k k).lhs = k ∧
    (Mask.cassign .orAssign k k).lhs = k := by
  constructor
  all_goals
    apply Vector.ext
    intro i h
    simp [Mask.cassign, Mask.binary, CassignOp.toBinary, BinaryOp.apply]

/-! ## [simd.mask.comparison] -/

/-- [simd.mask.comparison]/1: *op* applied to two `bool` elements
([expr.eq], [expr.rel]; `false < true`). -/
def CmpOp.apply : CmpOp → Bool → Bool → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .ge, a, b => a || !b
  | .le, a, b => !a || b
  | .gt, a, b => a && !b
  | .lt, a, b => !a && b

/-- [simd.mask.comparison]/1: the element comparison is the comparison of
the promoted integer values 0 and 1 ([conv.prom], [expr.rel]). -/
theorem CmpOp.apply_eq_toNat (a b : Bool) :
    (CmpOp.eq.apply a b = decide (a.toNat = b.toNat)) ∧
    (CmpOp.ne.apply a b = decide (a.toNat ≠ b.toNat)) ∧
    (CmpOp.ge.apply a b = decide (a.toNat ≥ b.toNat)) ∧
    (CmpOp.le.apply a b = decide (a.toNat ≤ b.toNat)) ∧
    (CmpOp.gt.apply a b = decide (a.toNat > b.toNat)) ∧
    (CmpOp.lt.apply a b = decide (a.toNat < b.toNat)) := by
  cases a <;> cases b <;> decide

/-- [simd.mask.comparison]/2: the result of applying *op* to `lhs` and `rhs`
as a binary element-wise operation; the result is itself a `basic_mask`. -/
def Mask.compare (op : CmpOp) (lhs rhs : Mask n) : Mask n :=
  Vector.zipWith op.apply lhs rhs

/-- [simd.mask.comparison]/2. -/
theorem Mask.compare_getElem (op : CmpOp) (lhs rhs : Mask n) (i : Nat) (h : i < n) :
    (Mask.compare op lhs rhs)[i] = op.apply lhs[i] rhs[i] := by simp [Mask.compare]

/-- The negation of each comparison. -/
def CmpOp.negate : CmpOp → CmpOp
  | .eq => .ne | .ne => .eq | .ge => .lt | .lt => .ge | .le => .gt | .gt => .le

/-- `!(a op b)` is the complementary comparison, element-wise. -/
theorem Mask.compare_negate (op : CmpOp) (lhs rhs : Mask n) :
    (Mask.compare op lhs rhs).not = Mask.compare op.negate lhs rhs := by
  apply Vector.ext; intro i h
  simp only [Mask.compare_getElem, Mask.not_getElem]
  cases op <;> cases lhs[i] <;> cases rhs[i] <;> rfl

/-- `operator!=` on masks is `operator^`. -/
theorem Mask.compare_ne_eq_xor (lhs rhs : Mask n) :
    Mask.compare .ne lhs rhs = Mask.binary .bitXor lhs rhs := rfl

/-- `a < b` is `b > a` and `a <= b` is `b >= a`, element-wise. -/
theorem Mask.compare_swap (lhs rhs : Mask n) :
    Mask.compare .lt lhs rhs = Mask.compare .gt rhs lhs ∧
    Mask.compare .le lhs rhs = Mask.compare .ge rhs lhs := by
  constructor
  all_goals
    apply Vector.ext
    intro i h
    simp only [Mask.compare_getElem]
    cases lhs[i] <;> cases rhs[i] <;> rfl

#guard Mask.compare .lt (#v[true, true, false, false] : Mask 4) #v[true, false, true, false]
  = #v[false, false, true, false]
#guard Mask.compare .eq (#v[true, true, false, false] : Mask 4) #v[true, false, true, false]
  = #v[true, false, false, true]

/-! ## [simd.mask.cond] -/

/-- [simd.mask.cond]/1: `simd-select-impl(mask, a, b)` on masks: element `i`
equals `mask[i] ? a[i] : b[i]`. -/
def Mask.select (mask a b : Mask n) : Mask n :=
  Vector.ofFn fun i : Fin n => if mask[i.val] then a[i.val] else b[i.val]

/-- [simd.mask.cond]/1. -/
theorem Mask.select_getElem (mask a b : Mask n) (i : Nat) (h : i < n) :
    (Mask.select mask a b)[i] = if mask[i] then a[i] else b[i] := by simp [Mask.select]

/-- [simd.mask.cond]/2: `simd-select-impl(mask, bool a, bool b)`: element
`i` equals `mask[i] ? a : b`. -/
def Mask.selectBool (mask : Mask n) (a b : Bool) : Mask n :=
  Vector.ofFn fun i : Fin n => if mask[i.val] then a else b

/-- [simd.mask.cond]/2. -/
theorem Mask.selectBool_getElem (mask : Mask n) (a b : Bool) (i : Nat) (h : i < n) :
    (Mask.selectBool mask a b)[i] = if mask[i] then a else b := by simp [Mask.selectBool]

/-- [simd.mask.cond]/1–2: the `bool` overload is the mask overload applied
to broadcast operands. -/
theorem Mask.selectBool_eq_select (mask : Mask n) (a b : Bool) :
    Mask.selectBool mask a b = Mask.select mask (Mask.broadcast n a) (Mask.broadcast n b) := by
  apply Vector.ext; intro i h
  simp [Mask.selectBool, Mask.select, Mask.broadcast]

/-- [simd.mask.cond]/2: `select(mask, true, false)` is `mask`, and
`select(mask, false, true)` is `!mask`. -/
theorem Mask.selectBool_true_false (mask : Mask n) :
    Mask.selectBool mask true false = mask ∧ Mask.selectBool mask false true = mask.not := by
  constructor <;> (apply Vector.ext; intro i h; simp [Mask.selectBool, Mask.not])

/-- [simd.mask.cond]/3 *Constraints*: `same_as<T0, T1>`, `T0` is a
vectorizable type, and `sizeof(T0) == Bytes`. -/
def selectVecConstraint (S : SimdImpl) (bytes : Nat) (T0 T1 : Fundamental) : Prop :=
  T0 = T1 ∧ S.vectorizable T0 = true ∧ S.sizeof T0 = bytes

instance (S : SimdImpl) (bytes : Nat) (T0 T1 : Fundamental) :
    Decidable (selectVecConstraint S bytes T0 T1) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- [simd.mask.cond]/4: `simd-select-impl(mask, const T0& a, const T1& b)`:
a `vec<T0, size()>` whose element `i` equals `mask[i] ? a : b`. `α` is the
value set of `T0`. -/
def Mask.selectVec {α : Type} (mask : Mask n) (a b : α) : Vec α n :=
  Vector.ofFn fun i : Fin n => if mask[i.val] then a else b

/-- [simd.mask.cond]/4. -/
theorem Mask.selectVec_getElem {α : Type} (mask : Mask n) (a b : α) (i : Nat) (h : i < n) :
    (Mask.selectVec mask a b)[i] = if mask[i] then a else b := by simp [Mask.selectVec]

#guard Mask.select (#v[true, false, true] : Mask 3) #v[true, true, false] #v[false, false, true]
  = #v[true, false, false]
#guard Mask.selectVec (#v[true, false, true] : Mask 3) (7 : Int) 9 = #v[7, 9, 7]

/-! ## [simd.mask.reductions] -/

/-- [simd.mask.reductions]/1: `all_of(k)`: `true` if all elements of `k` are
`true`, otherwise `false`. -/
def Mask.allOf (k : Mask n) : Bool := k.all id

/-- [simd.mask.reductions]/1. -/
theorem Mask.allOf_iff (k : Mask n) : k.allOf = true ↔ ∀ i (h : i < n), k[i] = true := by
  simp [Mask.allOf, Vector.all_eq_true]

/-- [simd.mask.reductions]/2: `any_of(k)`: `true` if at least one element of
`k` is `true`, otherwise `false`. -/
def Mask.anyOf (k : Mask n) : Bool := k.any id

/-- [simd.mask.reductions]/2. -/
theorem Mask.anyOf_iff (k : Mask n) : k.anyOf = true ↔ ∃ i, ∃ h : i < n, k[i] = true := by
  simp [Mask.anyOf, Vector.any_eq_true]

/-- [simd.mask.reductions]/2 in terms of total element access. -/
theorem Mask.anyOf_iff_get (k : Mask n) : k.anyOf = true ↔ ∃ i, k.get i = true := by
  rw [Mask.anyOf_iff]
  constructor
  · rintro ⟨i, h, hk⟩; exact ⟨i, by rw [Mask.get_of_lt k h]; exact hk⟩
  · rintro ⟨i, hk⟩
    by_cases h : i < n
    · exact ⟨i, h, by rw [Mask.get_of_lt k h] at hk; exact hk⟩
    · simp [Mask.get, h] at hk

/-- [simd.mask.reductions]/3: `none_of(k)` returns `!any_of(k)`. -/
def Mask.noneOf (k : Mask n) : Bool := !k.anyOf

/-- [simd.mask.reductions]/3: no element is `true`. -/
theorem Mask.noneOf_iff (k : Mask n) : k.noneOf = true ↔ ∀ i (h : i < n), k[i] = false := by
  constructor
  · intro h i hi
    cases hk : k[i]
    · rfl
    · have := (Mask.anyOf_iff k).2 ⟨i, hi, hk⟩
      simp [Mask.noneOf, this] at h
  · intro h
    cases ha : k.anyOf
    · simp [Mask.noneOf, ha]
    · obtain ⟨i, hi, hk⟩ := (Mask.anyOf_iff k).1 ha
      rw [h i hi] at hk
      contradiction

/-- [simd.mask.reductions]/1–2: `all_of(k)` is `none_of(!k)`. -/
theorem Mask.allOf_eq_noneOf_not (k : Mask n) : k.allOf = k.not.noneOf := by
  rw [Bool.eq_iff_iff, Mask.allOf_iff, Mask.noneOf_iff]
  simp [Mask.not_getElem]

/-- [simd.mask.reductions]/4: `reduce_count(k)`: the number of elements of
`k` that are `true`. (The C++ return type is the signed `simd-size-type`;
the value is a count.) -/
def Mask.reduceCount (k : Mask n) : Nat := k.toList.count true

/-- [simd.mask.reductions]/4: the count is at most `size()`. -/
theorem Mask.reduceCount_le (k : Mask n) : k.reduceCount ≤ n := by
  have := List.count_le_length (a := true) (l := k.toList)
  simpa [Mask.reduceCount] using this

/-- [simd.mask.reductions]/2,4: `any_of(k)` iff the count is positive. -/
theorem Mask.anyOf_iff_reduceCount_pos (k : Mask n) : k.anyOf = true ↔ 0 < k.reduceCount := by
  rw [Mask.reduceCount, List.count_pos_iff, Mask.anyOf]
  simp [Vector.any_eq_true, Vector.mem_iff_getElem]

/-- [simd.mask.reductions]/1,4: `all_of(k)` iff the count is `size()`. -/
theorem Mask.allOf_iff_reduceCount (k : Mask n) : k.allOf = true ↔ k.reduceCount = n := by
  have h : k.reduceCount = n ↔ k.toList.count true = k.toList.length := by
    simp [Mask.reduceCount]
  rw [h, List.count_eq_length, Mask.allOf]
  simp [Vector.all_eq_true, Vector.mem_iff_getElem]

/-- Lowest `i` in `[s, s + fuel)` with `p i`. -/
def lowestFrom (p : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, s => if p s then some s else lowestFrom p fuel (s + 1)

theorem lowestFrom_some {p : Nat → Bool} {fuel s i : Nat} (h : lowestFrom p fuel s = some i) :
    s ≤ i ∧ i < s + fuel ∧ p i = true ∧ ∀ j, s ≤ j → j < i → p j = false := by
  induction fuel generalizing s with
  | zero => simp [lowestFrom] at h
  | succ f ih =>
    unfold lowestFrom at h
    split at h
    · next hp =>
      injection h with h; subst h
      exact ⟨Nat.le_refl _, by omega, hp, fun j h1 h2 => by omega⟩
    · next hp =>
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      refine ⟨by omega, by omega, h3, fun j hj1 hj2 => ?_⟩
      by_cases e : j = s
      · subst e; simpa using hp
      · exact h4 j (by omega) hj2

theorem lowestFrom_isSome {p : Nat → Bool} {fuel s : Nat}
    (h : ∃ j, s ≤ j ∧ j < s + fuel ∧ p j = true) : (lowestFrom p fuel s).isSome = true := by
  induction fuel generalizing s with
  | zero => obtain ⟨j, h1, h2, _⟩ := h; omega
  | succ f ih =>
    unfold lowestFrom
    split
    · rfl
    · next hp =>
      obtain ⟨j, h1, h2, h3⟩ := h
      apply ih
      refine ⟨j, ?_, by omega, h3⟩
      by_cases e : j = s
      · subst e; exact absurd h3 hp
      · omega

/-- Greatest `i` in `[0, n)` with `p i`. -/
def greatestBelow (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 => if p n then some n else greatestBelow p n

theorem greatestBelow_some {p : Nat → Bool} {n i : Nat} (h : greatestBelow p n = some i) :
    i < n ∧ p i = true ∧ ∀ j, i < j → j < n → p j = false := by
  induction n with
  | zero => simp [greatestBelow] at h
  | succ n ih =>
    unfold greatestBelow at h
    split at h
    · next hp =>
      injection h with h; subst h
      exact ⟨by omega, hp, fun j h1 h2 => by omega⟩
    · next hp =>
      obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨by omega, h2, fun j hj1 hj2 => ?_⟩
      by_cases e : j = n
      · subst e; simpa using hp
      · exact h3 j hj1 (by omega)

theorem greatestBelow_isSome {p : Nat → Bool} {n : Nat}
    (h : ∃ j, j < n ∧ p j = true) : (greatestBelow p n).isSome = true := by
  induction n with
  | zero => obtain ⟨j, h1, _⟩ := h; omega
  | succ n ih =>
    unfold greatestBelow
    split
    · rfl
    · next hp =>
      obtain ⟨j, h1, h2⟩ := h
      apply ih
      refine ⟨j, ?_, h2⟩
      by_cases e : j = n
      · subst e; exact absurd h2 hp
      · omega

/-- [simd.mask.reductions]/6: `i` is the lowest element index where `k[i]`
is `true`. -/
def Mask.IsMinIndex (k : Mask n) (i : Nat) : Prop :=
  k.get i = true ∧ ∀ j, j < i → k.get j = false

/-- [simd.mask.reductions]/8: `i` is the greatest element index where `k[i]`
is `true`. -/
def Mask.IsMaxIndex (k : Mask n) (i : Nat) : Prop :=
  k.get i = true ∧ ∀ j, i < j → k.get j = false

/-- An index where the element is `true` is in `[0, size())`. -/
theorem Mask.lt_of_get (k : Mask n) {i : Nat} (h : k.get i = true) : i < n := by
  by_cases hi : i < n
  · exact hi
  · simp [Mask.get, hi] at h

/-- [simd.mask.reductions]/6: the lowest index is unique. -/
theorem Mask.IsMinIndex.unique {k : Mask n} {i j : Nat} (hi : k.IsMinIndex i)
    (hj : k.IsMinIndex j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := hj.2 i h; rw [hi.1] at this; contradiction
  · exact h
  · have := hi.2 j h; rw [hj.1] at this; contradiction

/-- [simd.mask.reductions]/8: the greatest index is unique. -/
theorem Mask.IsMaxIndex.unique {k : Mask n} {i j : Nat} (hi : k.IsMaxIndex i)
    (hj : k.IsMaxIndex j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := hi.2 j h; rw [hj.1] at this; contradiction
  · exact h
  · have := hj.2 i h; rw [hi.1] at this; contradiction

/-- [simd.mask.reductions]/6: the lowest index with a `true` element, if
any. -/
def Mask.reduceMinIndex? (k : Mask n) : Option Nat := lowestFrom k.get n 0

/-- [simd.mask.reductions]/8: the greatest index with a `true` element, if
any. -/
def Mask.reduceMaxIndex? (k : Mask n) : Option Nat := greatestBelow k.get n

theorem Mask.reduceMinIndex?_isSome (k : Mask n) (h : k.anyOf = true) :
    k.reduceMinIndex?.isSome = true := by
  obtain ⟨i, hi⟩ := (Mask.anyOf_iff_get k).1 h
  exact lowestFrom_isSome ⟨i, Nat.zero_le _, by have := k.lt_of_get hi; omega, hi⟩

theorem Mask.reduceMaxIndex?_isSome (k : Mask n) (h : k.anyOf = true) :
    k.reduceMaxIndex?.isSome = true := by
  obtain ⟨i, hi⟩ := (Mask.anyOf_iff_get k).1 h
  exact greatestBelow_isSome ⟨i, k.lt_of_get hi, hi⟩

/-- [simd.mask.reductions]/5,7 *Preconditions* of `reduce_min_index` and
`reduce_max_index`: `any_of(k)` is `true`; otherwise the behavior is
undefined. -/
def reduceIndexBehavior (k : Mask n) : BehaviorClass :=
  if k.anyOf then .defined else .undefined

/-- [simd.mask.reductions]/5–6: `reduce_min_index(k)`, given the
precondition `any_of(k)`. -/
def Mask.reduceMinIndex (k : Mask n) (h : k.anyOf = true) : Nat :=
  k.reduceMinIndex?.get (k.reduceMinIndex?_isSome h)

/-- [simd.mask.reductions]/7–8: `reduce_max_index(k)`, given the
precondition `any_of(k)`. -/
def Mask.reduceMaxIndex (k : Mask n) (h : k.anyOf = true) : Nat :=
  k.reduceMaxIndex?.get (k.reduceMaxIndex?_isSome h)

/-- [simd.mask.reductions]/6: `reduce_min_index(k)` is the lowest index `i`
where `k[i]` is `true`. -/
theorem Mask.reduceMinIndex_spec (k : Mask n) (h : k.anyOf = true) :
    k.IsMinIndex (k.reduceMinIndex h) := by
  have e : k.reduceMinIndex? = some (k.reduceMinIndex h) := by simp [Mask.reduceMinIndex]
  obtain ⟨_, _, h3, h4⟩ := lowestFrom_some e
  exact ⟨h3, fun j hj => h4 j (Nat.zero_le _) hj⟩

/-- [simd.mask.reductions]/8: `reduce_max_index(k)` is the greatest index
`i` where `k[i]` is `true`. -/
theorem Mask.reduceMaxIndex_spec (k : Mask n) (h : k.anyOf = true) :
    k.IsMaxIndex (k.reduceMaxIndex h) := by
  have e : k.reduceMaxIndex? = some (k.reduceMaxIndex h) := by simp [Mask.reduceMaxIndex]
  obtain ⟨_, h2, h3⟩ := greatestBelow_some e
  refine ⟨h2, fun j hj => ?_⟩
  by_cases hn : j < n
  · exact h3 j hj hn
  · simp [Mask.get, hn]

/-- [simd.mask.reductions]/6,8: both indices are in `[0, size())` and
`reduce_min_index(k) <= reduce_max_index(k)`. -/
theorem Mask.reduceMinIndex_le_reduceMaxIndex (k : Mask n) (h : k.anyOf = true) :
    k.reduceMinIndex h ≤ k.reduceMaxIndex h ∧ k.reduceMaxIndex h < n := by
  have hmin := k.reduceMinIndex_spec h
  have hmax := k.reduceMaxIndex_spec h
  refine ⟨?_, k.lt_of_get hmax.1⟩
  apply Nat.le_of_not_lt
  intro hlt
  have := hmax.2 _ hlt
  rw [hmin.1] at this
  contradiction

example : Mask.reduceMinIndex? (#v[false, true, false, true, false] : Mask 5) = some 1 := by decide
example : Mask.reduceMaxIndex? (#v[false, true, false, true, false] : Mask 5) = some 3 := by decide
example : Mask.reduceMinIndex? (#v[false, false] : Mask 2) = none := by decide
#guard Mask.reduceCount (#v[false, true, false, true, false] : Mask 5) = 2
#guard Mask.allOf (#v[true, true] : Mask 2) && !Mask.allOf (#v[true, false] : Mask 2)
#guard Mask.anyOf (#v[true, false] : Mask 2) && Mask.noneOf (#v[false, false] : Mask 2)
#guard Mask.allOf (#v[] : Mask 0) && Mask.noneOf (#v[] : Mask 0)

/-- [simd.mask.reductions]/9: `all_of(bool x)` returns `x`. -/
def allOfBool (x : Bool) : Bool := x

/-- [simd.mask.reductions]/9: `any_of(bool x)` returns `x`. -/
def anyOfBool (x : Bool) : Bool := x

/-- [simd.mask.reductions]/9: `reduce_count(bool x)` returns `x` (converted
to `simd-size-type`: 0 or 1). -/
def reduceCountBool (x : Bool) : Nat := x.toNat

/-- [simd.mask.reductions]/10: `none_of(bool x)` returns `!x`. -/
def noneOfBool (x : Bool) : Bool := !x

/-- [simd.mask.reductions]/11 *Preconditions* of `reduce_min_index(bool)`
and `reduce_max_index(bool)`: `x` is `true`; otherwise undefined behavior. -/
def reduceIndexBoolBehavior (x : Bool) : BehaviorClass :=
  if x then .defined else .undefined

/-- [simd.mask.reductions]/11–12: `reduce_min_index(bool x)` returns `0`
given `x` is `true`. -/
def reduceMinIndexBool (x : Bool) (_ : x = true) : Nat := 0

/-- [simd.mask.reductions]/11–12: `reduce_max_index(bool x)` returns `0`
given `x` is `true`. -/
def reduceMaxIndexBool (x : Bool) (_ : x = true) : Nat := 0

/-- [simd.mask.reductions]/9–12: the `bool` overloads behave as the mask
overloads on a one-element mask holding `x`. -/
theorem bool_reductions_eq_mask (x : Bool) :
    allOfBool x = (Mask.broadcast 1 x).allOf ∧
    anyOfBool x = (Mask.broadcast 1 x).anyOf ∧
    noneOfBool x = (Mask.broadcast 1 x).noneOf ∧
    reduceCountBool x = (Mask.broadcast 1 x).reduceCount ∧
    (reduceIndexBoolBehavior x = reduceIndexBehavior (Mask.broadcast 1 x)) ∧
    (∀ h : x = true, (Mask.broadcast 1 x).reduceMinIndex? = some (reduceMinIndexBool x h)) ∧
    (∀ h : x = true, (Mask.broadcast 1 x).reduceMaxIndex? = some (reduceMaxIndexBool x h)) := by
  cases x <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | decide
    | simp [allOfBool, anyOfBool, noneOfBool, Mask.allOf, Mask.anyOf, Mask.noneOf,
        Mask.broadcast, reduceIndexBehavior, reduceIndexBoolBehavior]

end CppStd.Numerics.Part10
