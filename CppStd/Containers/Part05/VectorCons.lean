import CppStd.Containers.Part05.Vector

/-!
# [vector.cons] Range constructors: reallocation behaviour, and preconditions

The iterator-pair constructor of `vector` ([vector.cons]/9–10) makes exactly
`N` copy constructions and no reallocation for forward iterators, and order
`N` copy constructions with order `log N` reallocations for plain input
iterators. The `from_range_t` constructor ([vector.cons]/11–13) performs no
reallocation when the range is approximately sized with a sufficient
`reserve_hint`, or when it is a forward range; otherwise it behaves like the
input-iterator case. The "order log N" bounds are stated here for the doubling
growth policy, which is the canonical implementation, as inequalities between
powers of two and the number of reallocations.
-/

namespace CppStd.Containers.Part05

open List

/-! ## Preconditions of [vector.cons] -/

/-- [vector.cons]/3: `\expects T is \oldconcept{DefaultInsertable} into \tcode{vector}`. -/
def VectorC.defaultInsertable (α : Type) : Prop := Nonempty (DefaultInsertable α)

/-- [vector.cons]/6: `\expects T is \oldconcept{CopyInsertable} into \tcode{vector}`. -/
def VectorC.copyInsertable (α : Type) : Prop := Nonempty (CopyInsertable α)

/-- [vector.cons]/3: `\expects T is \oldconcept{MoveInsertable} into \tcode{vector}`
(for `reserve`, `shrink_to_fit` and `resize(sz)`). -/
def VectorC.moveInsertable (α : Type) : Prop := Nonempty (MoveInsertable α)

/-- [vector.cons]/3–5: `vector(n)` as a specification whose precondition is the
Cpp17DefaultInsertable requirement: the result holds `n` elements, each the
value produced by the required insertion operation. -/
def vectorOfCountReqSpec (α A : Type) : CtorSpec (A × Nat) (VectorC α A) where
  pre := fun _ => VectorC.defaultInsertable α
  result := fun (a, n) v => ∃ inst : DefaultInsertable α, v.elems = List.replicate n inst.default ∧ v.capacity = n
  exspec := .only [.allocate, .defaultCtor]
  complexity := .linear .inserted
  cost := fun p => { Cost.zero with ctors := p.2 }

/-- [vector.cons]/6–8: `vector(n, value)` as a specification whose precondition is
the Cpp17CopyInsertable requirement. -/
def vectorOfCountValueReqSpec (α A : Type) : CtorSpec (A × Nat × α) (VectorC α A) where
  pre := fun _ => VectorC.copyInsertable α
  result := fun (a, n, v) w => ∃ inst : CopyInsertable α, w.elems = List.replicate n (inst.copy v) ∧ w.capacity = n
  exspec := .only [.allocate, .copyCtor]
  complexity := .linear .inserted
  cost := fun p => { Cost.zero with ctors := p.2.1 }

/-- [vector.cons]/3–4: under the requirement the constructor has a result. -/
theorem vectorOfCountReqSpec_result (α A : Type) [DefaultInsertable α] (a : A) (n : Nat) :
    (vectorOfCountReqSpec α A).pre (a, n) ∧ (vectorOfCountReqSpec α A).result (a, n) (vectorOfCount (α := α) a n) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance, rfl, rfl⟩⟩

/-- [vector.cons]/6–7: under the requirement the constructor has a result. -/
theorem vectorOfCountValueReqSpec_result (α A : Type) [CopyInsertable α] (a : A) (n : Nat) (v : α) :
    (vectorOfCountValueReqSpec α A).pre (a, n, v) ∧
      (vectorOfCountValueReqSpec α A).result (a, n, v) (vectorOfCountValue (α := α) a n v) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance, rfl, rfl⟩⟩

/-- [vector.cons]/3: a call without the requirement violates the precondition (ill-formed). -/
theorem vectorOfCountReqSpec_not_pre (α A : Type) (h : ¬ VectorC.defaultInsertable α) (a : A) (n : Nat) :
    ¬ (vectorOfCountReqSpec α A).pre (a, n) := h

/-! ## [vector.cons]/10: the iterator-pair constructor -/

/-- The category of the iterators of the range: the draft distinguishes forward
iterators, whose distance is known before the elements are read, from plain
input iterators, for which the elements arrive one at a time. -/
inductive RangeCategory where
  /-- `InputIterator` meets the \oldconcept{ForwardIterator} requirements. -/
  | forwardIterator
  /-- `InputIterator` is only an input iterator. -/
  | inputIterator
  deriving Repr, DecidableEq, Inhabited

/-- [vector.cons]/10: the growth of a vector filled from an input iterator, one
element at a time: the vector is reallocated whenever it is full and the
capacity doubles (at least one). The result is the number of reallocations and
the capacity after `n` insertions into an empty vector. -/
def inputTrace : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let (k, c) := inputTrace n
    if n = c then (k + 1, max 1 (2 * c)) else (k, c)

/-- [vector.cons]/10: the number of reallocations of the input-iterator construction
of `n` elements under the doubling policy. -/
def inputReallocCount (n : Nat) : Nat := (inputTrace n).1

/-- [vector.cons]/10: the capacity after the input-iterator construction. -/
def inputCapacity (n : Nat) : Nat := (inputTrace n).2

/-- [vector.cons]/10: for forward iterators the construction performs no reallocation. -/
def forwardReallocCount (_ : Nat) : Nat := 0

/-- [vector.cons]/10: exactly `N` copy constructions of `T` in both cases. -/
def rangeCtorCopyCount (cat : RangeCategory) (n : Nat) : Nat :=
  match cat with
  | .forwardIterator => n
  | .inputIterator => n

/-- The number of reallocations of the range constructor, by iterator category. -/
def rangeCtorReallocCount (cat : RangeCategory) (n : Nat) : Nat :=
  match cat with
  | .forwardIterator => forwardReallocCount n
  | .inputIterator => inputReallocCount n

/-- One step of the input-iterator construction when the vector is full. -/
theorem inputTrace_succ_full (m : Nat) (h : m = (inputTrace m).2) :
    inputTrace (m + 1) = ((inputTrace m).1 + 1, max 1 (2 * (inputTrace m).2)) := by
  show (match inputTrace m with | (k, c) => if m = c then (k + 1, max 1 (2 * c)) else (k, c)) = _
  cases hm : inputTrace m with
  | mk k c =>
    rw [hm] at h
    dsimp only
    rw [if_pos h]

/-- One step of the input-iterator construction when the vector is not full. -/
theorem inputTrace_succ_notfull (m : Nat) (h : ¬ m = (inputTrace m).2) :
    inputTrace (m + 1) = inputTrace m := by
  show (match inputTrace m with | (k, c) => if m = c then (k + 1, max 1 (2 * c)) else (k, c)) = _
  cases hm : inputTrace m with
  | mk k c =>
    rw [hm] at h
    dsimp only
    rw [if_neg h]

/-- Before any reallocation the capacity is still zero. -/
theorem inputTrace_zero_reallocs : ∀ n : Nat, (inputTrace n).1 = 0 → (inputTrace n).2 = 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
    intro hk
    by_cases hfull : m = (inputTrace m).2
    · rw [inputTrace_succ_full m hfull] at hk
      have hk' : (inputTrace m).1 + 1 = 0 := hk
      omega
    · rw [inputTrace_succ_notfull m hfull] at hk ⊢
      exact ih hk

/-- Invariant of the input-iterator construction after `n` insertions: the
capacity is at least the size, at most twice the size, and after the first
reallocation it is `2^(k-1)` for `k` reallocations. -/
theorem inputTrace_invariant : ∀ n : Nat,
    n ≤ (inputTrace n).2 ∧ (inputTrace n).2 ≤ 2 * n ∧
      ((inputTrace n).1 ≥ 1 → (inputTrace n).2 = 2 ^ ((inputTrace n).1 - 1)) := by
  intro n
  induction n with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _, fun h => absurd h (Nat.not_succ_le_zero 0)⟩
  | succ m ih =>
    obtain ⟨hle, hle2, hpow⟩ := ih
    by_cases hfull : m = (inputTrace m).2
    · have h1 : (inputTrace m).2 = m := hfull.symm
      rcases Nat.eq_zero_or_pos m with hm0 | hpos
      · subst hm0
        rw [inputTrace_succ_full 0 hfull]
        refine ⟨by decide, by decide, fun _ => by decide⟩
      have hkpos : (inputTrace m).1 ≥ 1 := by
        refine Classical.byContradiction (fun hk => ?_)
        have hk0 : (inputTrace m).1 = 0 := Nat.le_zero.mp (Nat.not_lt.mp hk)
        have hz := inputTrace_zero_reallocs m hk0
        omega
      have hc : max 1 (2 * m) = 2 * m := Nat.max_eq_right (by omega)
      rw [inputTrace_succ_full m hfull]
      refine ⟨?_, ?_, fun _ => ?_⟩
      · show m + 1 ≤ max 1 (2 * (inputTrace m).2)
        rw [h1, hc]; omega
      · show max 1 (2 * (inputTrace m).2) ≤ 2 * (m + 1)
        rw [h1, hc]; omega
      · show max 1 (2 * (inputTrace m).2) = 2 ^ ((inputTrace m).1 + 1 - 1)
        rw [h1, hc]
        generalize hk' : (inputTrace m).1 = k at hkpos hpow
        have hm : m = 2 ^ (k - 1) := h1.symm.trans (hpow hkpos)
        rw [hm]
        have hpow2 : 2 ^ ((k - 1) + 1) = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hkp : k - 1 + 1 = k := by omega
        rw [hkp] at hpow2
        show 2 * 2 ^ (k - 1) = 2 ^ k
        rw [hpow2]
    · have hlt : m < (inputTrace m).2 := Nat.lt_of_le_of_ne hle hfull
      rw [inputTrace_succ_notfull m hfull]
      exact ⟨by omega, by omega, hpow⟩

/-- [vector.cons]/10: for input iterators the construction performs "order log N
reallocations": with `k` reallocations the capacity is `2^(k-1)`, and it is at
most `2N`, so `k - 1 ≤ log₂ (2N)`. -/
theorem inputReallocCount_order_log (n : Nat) (hn : 0 < n) :
    let k := inputReallocCount n
    1 ≤ k ∧ (inputCapacity n) = 2 ^ (k - 1) ∧ 2 ^ (k - 1) ≤ 2 * n := by
  obtain ⟨hle, hle2, hpow⟩ := inputTrace_invariant n
  have hk : (inputTrace n).1 ≥ 1 := by
    refine Classical.byContradiction (fun hk0 => ?_)
    have hk0' : (inputTrace n).1 = 0 := Nat.le_zero.mp (Nat.not_lt.mp hk0)
    have hz : (inputTrace n).2 = 0 := inputTrace_zero_reallocs n hk0'
    omega
  refine ⟨hk, hpow hk, ?_⟩
  show 2 ^ ((inputTrace n).1 - 1) ≤ 2 * n
  rw [← hpow hk]; exact hle2

/-- [vector.cons]/10: the number of reallocations of the input-iterator construction
is at most `N` (and exactly one for a single element). -/
theorem inputReallocCount_le (n : Nat) : inputReallocCount n ≤ n := by
  induction n with
  | zero => simp [inputReallocCount, inputTrace]
  | succ m ih =>
    rw [show inputReallocCount m = (inputTrace m).1 from rfl] at ih
    rw [show inputReallocCount (m + 1) = (inputTrace (m + 1)).1 from rfl]
    by_cases hfull : m = (inputTrace m).2
    · rw [inputTrace_succ_full m hfull]; omega
    · rw [inputTrace_succ_notfull m hfull]; omega

theorem inputReallocCount_one : inputReallocCount 1 = 1 := by
  decide

theorem inputReallocCount_zero : inputReallocCount 0 = 0 := rfl

/-- [vector.cons]/10: the forward-iterator construction makes no reallocation and
exactly `N` copy constructions. -/
theorem forwardReallocCount_zero (n : Nat) : rangeCtorReallocCount .forwardIterator n = 0 := rfl

theorem rangeCtorCopyCount_eq (cat : RangeCategory) (n : Nat) :
    rangeCtorCopyCount cat n = n := by cases cat <;> rfl

/-- [vector.cons]/10: the constructed vector equals the range and has capacity `N`
(the model of the construction, `vectorOfRange`, performs no reallocation, as
the standard requires for forward iterators). -/
theorem vectorOfRange_no_reallocation (a : A) (rg : Range α) :
    (vectorOfRange a rg).capacity = rg.length ∧ (vectorOfRange a rg).elems = rg := ⟨rfl, rfl⟩

/-- [vector.cons]/10: a model of the input-iterator construction: the elements are the
range and the capacity is that of the doubling policy. -/
def vectorOfRangeInput (a : A) (rg : Range α) : VectorC α A :=
  ⟨rg, inputCapacity rg.length, 0, a⟩

/-- [vector.cons]/10: the input-iterator model holds exactly the range. -/
theorem vectorOfRangeInput_elems (a : A) (rg : Range α) :
    (vectorOfRangeInput a rg).elems = rg ∧ (vectorOfRangeInput a rg).size ≤ (vectorOfRangeInput a rg).capacity := by
  obtain ⟨hle, _, _⟩ := inputTrace_invariant rg.length
  exact ⟨rfl, hle⟩

/-! ## [vector.cons]/13: the `from_range_t` constructor -/

/-- The properties of a range `R` that [vector.cons]/13 distinguishes. -/
inductive RangeKind where
  /-- `R` models `ranges::approximately_sized_range` and
  `ranges::distance(rg) <= ranges::reserve_hint(rg)`. -/
  | approximatelySized (distance reserveHint : Nat) (fits : distance ≤ reserveHint)
  /-- `R` models `ranges::forward_range` and not `approximately_sized_range`. -/
  | forwardRange
  /-- Any other range. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [vector.cons]/13: the number of reallocations of the `from_range_t` constructor,
by kind of range. -/
def fromRangeReallocCount (kind : RangeKind) (n : Nat) : Nat :=
  match kind with
  | .approximatelySized _ _ _ => 0
  | .forwardRange => 0
  | .other => inputReallocCount n

/-- [vector.cons]/12–13: the number of element initializations: exactly `N` in all cases. -/
def fromRangeInitCount (kind : RangeKind) (n : Nat) : Nat :=
  match kind with
  | .approximatelySized _ _ _ => n
  | .forwardRange => n
  | .other => n

/-- [vector.cons]/13: no reallocation for approximately sized ranges with a
sufficient `reserve_hint`, nor for forward ranges. -/
theorem fromRangeReallocCount_zero (kind : RangeKind) (n : Nat) (h : kind ≠ .other) :
    fromRangeReallocCount kind n = 0 := by
  cases kind with
  | approximatelySized d r hd => rfl
  | forwardRange => rfl
  | other => exact absurd rfl h

/-- [vector.cons]/12: exactly `N` initializations. -/
theorem fromRangeInitCount_eq (kind : RangeKind) (n : Nat) : fromRangeInitCount kind n = n := by
  cases kind <;> rfl

/-- [vector.cons]/13: otherwise, order `log N` reallocations (under the doubling policy). -/
theorem fromRangeReallocCount_order_log (n : Nat) (hn : 0 < n) :
    let k := fromRangeReallocCount .other n
    1 ≤ k ∧ 2 ^ (k - 1) ≤ 2 * n := by
  obtain ⟨h1, _, h3⟩ := inputReallocCount_order_log n hn
  exact ⟨h1, h3⟩

/-- [vector.cons]/11: the vector constructed from a range holds the range's elements in
order, whatever the kind of range. -/
theorem fromRange_elements (kind : RangeKind) (a : A) (rg : Range α) :
    (vectorOfRange a rg).elems = rg ∧ (vectorOfRange a rg).size = Range.distance rg := ⟨rfl, rfl⟩

/-! ## Deduction from the constructors ([vector.syn]) -/

/-- The element type deduced from a range by the iterator-pair and `from_range_t`
constructors: `iter-value-t<InputIterator>` / `ranges::range_value_t<R>`. -/
def vectorDeducedElemType (α : Type) (rg : Range α) : Type := α

/-- The specialization deduced for a range with allocator type `A`:
`vector<iter-value-t<InputIterator>, Allocator>`. -/
def vectorDeducedType (α A : Type) (rg : Range α) : Type := VectorC (vectorDeducedElemType α rg) A

/-- Deduction is determined by the element type and the allocator type. -/
theorem vectorDeducedType_eq (α A : Type) (rg : Range α) :
    vectorDeducedType α A rg = VectorC α A := rfl

/-- [vector.cons]/9: the iterator-pair constructor yields the deduced specialization. -/
theorem vectorOfRange_deduced (α A : Type) (a : A) (rg : Range α) :
    (vectorOfRange (α := vectorDeducedElemType α rg) a rg : VectorC α A) = vectorOfRange a rg := rfl

end CppStd.Containers.Part05
