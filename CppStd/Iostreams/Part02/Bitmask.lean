import CppStd.Core

/-!
# [bitmask.types], [enumerated.types]: the vocabulary of `ios_base`'s member types

`ios_base` defines three bitmask types (`fmtflags`, `iostate`, `openmode`) and
one enumerated type (`seekdir`). This file models a *bitmask type*
[bitmask.types] as a set of elements (stored as the bits of a natural number),
and proves the pointwise and equality laws that the iostreams clauses rely on.
-/

namespace CppStd.Iostreams.Part02

/-- [bitmask.types]/1: the elements of a bitmask type, each identified with a
distinct bit position. -/
class BitmaskElems (α : Type u) where
  /-- The bit position of an element. -/
  bit : α → Nat
  /-- Distinct elements occupy distinct bits. -/
  bit_inj {x y : α} : bit x = bit y → x = y

/-- A bitmask value: the set of elements set in it, stored as a natural number
whose set bits are exactly the bit positions of those elements (`range`). -/
structure Bitmask (α : Type u) [BitmaskElems α] where
  /-- The underlying integer value. -/
  bits : Nat
  /-- Only positions naming elements can be set. -/
  range : ∀ i, bits.testBit i = true → ∃ x : α, BitmaskElems.bit x = i

instance [BitmaskElems α] [DecidableEq α] : DecidableEq (Bitmask α) := fun a b =>
  if h : a.bits = b.bits then isTrue (by cases a; cases b; congr 1)
  else isFalse (fun e => h (by rw [e]))

/-- `a & b` and `a | b` are bitwise operations on the underlying integers. -/
theorem testBit_land (a b i : Nat) : (a &&& b).testBit i = (a.testBit i && b.testBit i) := by
  show (Nat.bitwise and a b).testBit i = _
  rw [Nat.testBit_bitwise (by decide)]
theorem testBit_lor (a b i : Nat) : (a ||| b).testBit i = (a.testBit i || b.testBit i) := by
  show (Nat.bitwise or a b).testBit i = _
  rw [Nat.testBit_bitwise (by decide)]

instance [BitmaskElems α] : Repr (Bitmask α) := ⟨fun (a : Bitmask α) _ => "Bitmask " ++ repr a.bits⟩
instance [BitmaskElems α] : Inhabited (Bitmask α) := ⟨⟨0, fun i h => absurd h (by simp)⟩⟩

namespace Bitmask

variable {α : Type u} [BitmaskElems α] [DecidableEq α]

/-- Two values with the same underlying bits are equal (the range proof is
irrelevant). -/
theorem bits_inj {a b : Bitmask α} (h : a.bits = b.bits) : a = b := by
  cases a; cases b; congr 1
theorem bits_eq {a b : Bitmask α} (h : a = b) : a.bits = b.bits := by rw [h]

/-- The value zero of a bitmask type: no element set. -/
def empty : Bitmask α := ⟨0, fun i h => absurd h (by simp)⟩

/-- A value with exactly one element set. -/
def singleton (x : α) : Bitmask α :=
  ⟨2 ^ BitmaskElems.bit x, fun i h => ⟨x, by rw [Nat.testBit_two_pow] at h; simpa using h⟩⟩

/-- Whether element `x` is set in `a` (`a & x != 0`). -/
def mem (x : α) (a : Bitmask α) : Bool := a.bits.testBit (BitmaskElems.bit x)

/-- `a | b`: bitwise inclusive OR (`operator|`). -/
def union (a b : Bitmask α) : Bitmask α :=
  ⟨a.bits ||| b.bits, fun i h => by
    rw [testBit_lor] at h
    cases ha : a.bits.testBit i with
    | true => exact a.range i ha
    | false => rw [ha] at h; simp at h; exact b.range i h⟩

/-- `a & b`: bitwise AND (`operator&`). -/
def inter (a b : Bitmask α) : Bitmask α :=
  ⟨a.bits &&& b.bits, fun i h => by
    rw [testBit_land] at h
    cases ha : a.bits.testBit i with
    | true => exact a.range i ha
    | false => rw [ha] at h; simp at h⟩

/-- `a ^ b`: bitwise exclusive OR (`operator^`). -/
def xor (a b : Bitmask α) : Bitmask α :=
  ⟨a.bits ^^^ b.bits, fun i h => by
    rw [Nat.testBit_xor] at h
    cases ha : a.bits.testBit i with
    | true => exact a.range i ha
    | false => rw [ha] at h; simp at h; exact b.range i (by simpa using h)⟩

/-- `a & ~mask`: clears the elements of `mask` in `a`. -/
def clear (a mask : Bitmask α) : Bitmask α := xor a (inter a mask)

/-- `(a & ~mask) | (fmtfl & mask)`: the effect of `ios_base::setf(fmtfl, mask)`. -/
def setMasked (a fmtfl mask : Bitmask α) : Bitmask α :=
  union (clear a mask) (inter fmtfl mask)

/-- `a == 0`: no element is set. The contextual conversion to `bool` of
[bitmask.types]/3 is `!isZero a`. -/
def isZero (a : Bitmask α) : Bool := a.bits == 0

/-- `a & b != 0`. -/
def overlaps (a b : Bitmask α) : Bool := !(inter a b).isZero

/-- `a & b == a`: every element of `a` is set in `b`. -/
def subset (a b : Bitmask α) : Bool := decide (inter a b = a)

/-- `~a` restricted to the `n` lowest bits, which must be exactly the bit
positions naming elements ([bitmask.types]/2 leaves the full set of elements of
a bitmask type to the implementation, so `n` is a parameter). -/
def complement (n : Nat) (hn : ∀ i, (∃ x : α, BitmaskElems.bit x = i) ↔ i < n)
    (a : Bitmask α) : Bitmask α :=
  ⟨(2 ^ n - 1) ^^^ a.bits, fun i h => by
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at h
    cases hi : decide (i < n) with
    | true => exact (hn i).2 (of_decide_eq_true hi) |> (fun h' => by
        obtain ⟨x, hx⟩ := h'; exact ⟨x, hx⟩)
    | false => rw [hi] at h; simp at h; exact a.range i (by simpa using h)⟩

instance [BitmaskElems α] : HOr (Bitmask α) (Bitmask α) (Bitmask α) := ⟨union⟩
instance [BitmaskElems α] : HAnd (Bitmask α) (Bitmask α) (Bitmask α) := ⟨inter⟩
instance [BitmaskElems α] : HXor (Bitmask α) (Bitmask α) (Bitmask α) := ⟨xor⟩

/-! ### Pointwise characterization -/

/-- Equality of bitmask values is pointwise equality of membership. -/
theorem eq_of_mem {a b : Bitmask α} (h : ∀ x : α, mem x a = mem x b) : a = b := by
  have key : ∀ i, a.bits.testBit i = b.bits.testBit i := by
    intro i
    by_cases hi : (∃ x : α, BitmaskElems.bit x = i)
    · obtain ⟨x, hx⟩ := hi; have := h x; simp only [mem] at this; rw [hx] at this; exact this
    · have h1 : a.bits.testBit i = false := by
        cases h1 : a.bits.testBit i with
        | true => exact absurd (a.range i h1) hi
        | false => rfl
      have h2 : b.bits.testBit i = false := by
        cases h2 : b.bits.testBit i with
        | true => exact absurd (b.range i h2) hi
        | false => rfl
      rw [h1, h2]
  exact bits_inj (Nat.eq_of_testBit_eq key)

@[simp] theorem mem_empty (x : α) : mem x empty = false := Nat.zero_testBit _
theorem mem_singleton (x y : α) : mem x (singleton y) = (decide (BitmaskElems.bit x = BitmaskElems.bit y)) := by
  unfold mem singleton; rw [Nat.testBit_two_pow]
  by_cases h : BitmaskElems.bit x = BitmaskElems.bit y
  · simp [h]
  · simp [h, Ne.symm h]
@[simp] theorem mem_singleton_true {x y : α} (h : x = y) : mem x (singleton y) = true := by
  simp [mem_singleton, h]
theorem eq_of_mem_singleton {x y : α} (h : mem x (singleton y) = true) : x = y :=
  BitmaskElems.bit_inj (by simpa [mem_singleton] using h)
@[simp] theorem mem_union (x : α) (a b : Bitmask α) :
    mem x (union a b) = (mem x a || mem x b) := testBit_lor _ _ _
@[simp] theorem mem_inter (x : α) (a b : Bitmask α) :
    mem x (inter a b) = (mem x a && mem x b) := testBit_land _ _ _
@[simp] theorem mem_xor (x : α) (a b : Bitmask α) :
    mem x (xor a b) = (mem x a != mem x b) := Nat.testBit_xor _ _ _
@[simp] theorem mem_clear (x : α) (a mask : Bitmask α) :
    mem x (clear a mask) = (mem x a && !(mem x mask)) := by
  simp only [clear, mem_xor, mem_inter]; cases mem x a <;> cases mem x mask <;> simp
theorem mem_setMasked (x : α) (a fmtfl mask : Bitmask α) :
    mem x (setMasked a fmtfl mask) =
      ((mem x a && !(mem x mask)) || (mem x fmtfl && mem x mask)) := by
  simp only [setMasked, mem_union, mem_clear, mem_inter]
theorem mem_complement {n : Nat} (hn : ∀ i, (∃ x : α, BitmaskElems.bit x = i) ↔ i < n)
    (a : Bitmask α) (x : α) : mem x (complement n hn a) = !(mem x a) := by
  unfold mem complement; rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  have hx : decide (BitmaskElems.bit x < n) = true := by
    have := (hn _).1 ⟨x, rfl⟩; simp [this]
  rw [hx]; cases a.bits.testBit _ <;> simp

/-! ### Laws of the operations -/

theorem union_comm (a b : Bitmask α) : union a b = union b a :=
  eq_of_mem fun x => by simp only [mem_union]; cases mem x a <;> cases mem x b <;> rfl
theorem inter_comm (a b : Bitmask α) : inter a b = inter b a :=
  eq_of_mem fun x => by simp only [mem_inter]; cases mem x a <;> cases mem x b <;> rfl
theorem xor_comm (a b : Bitmask α) : xor a b = xor b a :=
  eq_of_mem fun x => by simp only [mem_xor]; cases mem x a <;> cases mem x b <;> rfl
theorem union_assoc (a b c : Bitmask α) : union a (union b c) = union (union a b) c := by
  refine eq_of_mem fun x => ?_; simp only [mem_union]
  cases mem x a <;> cases mem x b <;> cases mem x c <;> decide
theorem inter_assoc (a b c : Bitmask α) : inter a (inter b c) = inter (inter a b) c := by
  refine eq_of_mem fun x => ?_; simp only [mem_inter]
  cases mem x a <;> cases mem x b <;> cases mem x c <;> decide
theorem union_empty (a : Bitmask α) : union a empty = a := eq_of_mem fun _ => by simp
theorem inter_empty (a : Bitmask α) : inter a empty = empty := eq_of_mem fun _ => by simp
theorem union_self (a : Bitmask α) : union a a = a :=
  eq_of_mem fun x => by simp only [mem_union]; cases mem x a <;> rfl
theorem inter_self (a : Bitmask α) : inter a a = a :=
  eq_of_mem fun x => by simp only [mem_inter]; cases mem x a <;> rfl
theorem xor_self (a : Bitmask α) : xor a a = empty := eq_of_mem fun _ => by simp
theorem inter_union_distrib (a b c : Bitmask α) :
    inter a (union b c) = union (inter a b) (inter a c) := by
  refine eq_of_mem fun x => ?_; simp only [mem_inter, mem_union]
  cases mem x a <;> cases mem x b <;> cases mem x c <;> decide
theorem union_inter_absorb (a b : Bitmask α) : union a (inter a b) = a := by
  refine eq_of_mem fun x => ?_; simp only [mem_union, mem_inter]
  cases mem x a <;> cases mem x b <;> decide
theorem clear_empty (a : Bitmask α) : clear a empty = a := by
  refine eq_of_mem fun x => ?_; simp only [mem_clear, mem_empty]; cases mem x a <;> rfl
theorem clear_self (a : Bitmask α) : clear a a = empty := by
  refine eq_of_mem fun x => ?_; rw [mem_clear]; cases mem x a <;> simp

/-- After `setMasked`, the elements under `mask` are exactly those of `fmtfl & mask`. -/
theorem inter_setMasked (a fmtfl mask : Bitmask α) :
    inter (setMasked a fmtfl mask) mask = inter fmtfl mask := by
  refine eq_of_mem fun x => ?_; simp only [mem_inter, mem_setMasked]
  cases mem x mask <;> simp <;> cases mem x a <;> cases mem x fmtfl <;> decide

/-- After `setMasked`, the elements outside `mask` are unchanged. -/
theorem clear_setMasked (a fmtfl mask : Bitmask α) :
    clear (setMasked a fmtfl mask) mask = clear a mask := by
  refine eq_of_mem fun x => ?_; simp only [mem_clear, mem_setMasked]
  cases mem x mask <;> simp <;> cases mem x a <;> cases mem x fmtfl <;> decide

/-- `a & mask == mask` when every element of `mask` is set in `a`. -/
theorem inter_of_subset {a mask : Bitmask α} (h : ∀ x, mem x mask = true → mem x a = true) :
    inter a mask = mask := by
  refine eq_of_mem fun x => ?_; simp only [mem_inter]; cases hm : mem x mask with
  | true => rw [h x hm]; simp
  | false => simp

/-- `subset` is reflexive, transitive and antisymmetric (an order relation). -/
theorem subset_refl (a : Bitmask α) : subset a a = true := by simp [subset, inter_self]
theorem subset_trans {a b c : Bitmask α} (h1 : subset a b = true) (h2 : subset b c = true) :
    subset a c = true := by
  have e1 : inter a b = a := by simpa [subset] using h1
  have e2 : inter b c = b := by simpa [subset] using h2
  simp only [subset, decide_eq_true_eq]
  calc a.inter c = Bitmask.inter (Bitmask.inter a b) c := by rw [e1]
    _ = a.inter (b.inter c) := (inter_assoc a b c).symm
    _ = a := by rw [e2, e1]
theorem subset_antisymm {a b : Bitmask α} (h1 : subset a b = true) (h2 : subset b a = true) : a = b := by
  have e1 : inter a b = a := by simpa [subset] using h1
  have e2 : inter b a = b := by simpa [subset] using h2
  rw [← e1, inter_comm, e2]

theorem subset_iff_mem {a b : Bitmask α} : subset a b = true ↔ ∀ x, mem x a = true → mem x b = true := by
  constructor
  · intro h x hx; have e : inter a b = a := by simpa [subset] using h
    have := congrArg (fun v : Bitmask α => mem x v) e
    simp only [mem_inter, hx] at this; simpa using this
  · intro h; simp only [subset, decide_eq_true_eq]
    rw [inter_comm]; exact inter_of_subset (a := b) (mask := a) h

theorem isZero_iff (a : Bitmask α) : isZero a = true ↔ a = empty := by
  constructor
  · intro h; simp only [isZero] at h
    exact bits_inj (Nat.eq_of_beq_eq_true h)
  · intro e; rw [e]; rfl

theorem subset_of_isZero {a b : Bitmask α} (h : isZero a = true) : subset a b = true := by
  rw [subset_iff_mem]; intro x hx; rw [(isZero_iff a).1 h] at hx; simp at hx

/-- The elements set in `a` are a subset of the union `a | b`. -/
theorem subset_union_left (a b : Bitmask α) : subset a (union a b) = true := by
  rw [subset_iff_mem]; intro x; simp only [mem_union]; cases mem x a <;> simp

theorem subset_union_right (a b : Bitmask α) : subset b (union a b) = true := by
  rw [subset_iff_mem]; intro x; simp only [mem_union]; cases mem x b <;> simp

/-- Elements set in both `a` and `b` are set in `a` and in `b`. -/
theorem subset_inter_left (a b : Bitmask α) : subset (inter a b) a = true := by
  rw [subset_iff_mem]; intro x; simp only [mem_inter]; cases mem x a <;> cases mem x b <;> simp

theorem subset_inter_right (a b : Bitmask α) : subset (inter a b) b = true := by
  rw [inter_comm]; exact subset_inter_left b a

/-- `a & mask` and `a & ~mask` are disjoint and together are `a`: the
"partition" behind `setf(fmtfl, mask)` and `unsetf(mask)`. -/
theorem union_clear_inter (a mask : Bitmask α) : union (clear a mask) (inter a mask) = a := by
  refine eq_of_mem fun x => ?_; simp only [mem_union, mem_clear, mem_inter]
  cases mem x a <;> cases mem x mask <;> decide

/-- `clear` is monotone in the mask: clearing more removes at least as much. -/
theorem subset_clear (a mask : Bitmask α) : subset (clear a mask) a = true := by
  rw [subset_iff_mem]; intro x; rw [mem_clear]; cases mem x a <;> cases mem x mask <;> simp

end Bitmask

/-! ## Enumerated types -/

/-- [enumerated.types]: an enumerated type has a fixed set of named values. -/
class Enumerated (α : Type u) where
  /-- The named values ([enumerated.types]/1). -/
  values : List α
  /-- Every value of the type is a named value. -/
  complete : ∀ x : α, x ∈ values

end CppStd.Iostreams.Part02
