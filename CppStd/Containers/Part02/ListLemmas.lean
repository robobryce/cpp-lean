import CppStd.Core

/-!
# List infrastructure for the container models

An associative container is modeled ([associative.reqmts.general]/7) by its
sequence of elements in iteration order; an iterator is a position (index)
into that sequence and `end()` is the length. This file provides the
list operations the model is built from, with the index lemmas the
specification proofs rely on.
-/

namespace CppStd.Containers.Part02

/-! ### Position of the first element satisfying a predicate -/

/-- Index of the first element of `l` satisfying `p`; `l.length` if none. -/
def firstIdx {V : Type} (p : V → Bool) : List V → Nat
  | [] => 0
  | v :: l => if p v then 0 else firstIdx p l + 1

namespace firstIdx

theorem le_length {V : Type} (p : V → Bool) (l : List V) : firstIdx p l ≤ l.length := by
  induction l with
  | nil => simp [firstIdx]
  | cons v l ih => simp [firstIdx]; split <;> simp [ih] <;> omega

/-- Elements before `firstIdx` do not satisfy `p`. -/
theorem firstIdx.before {V : Type} (p : V → Bool) : ∀ (l : List V) (j : Nat) (v : V),
    j < firstIdx p l → l[j]? = some v → p v = false := by
  intro l
  induction l with
  | nil => intro j v hj h; simp only [firstIdx] at hj; omega
  | cons x l ih =>
    intro j v hj h
    cases hpx : p x with
    | true =>
      simp only [firstIdx, hpx, ite_true] at hj
      cases j with
      | zero =>
        rw [List.getElem?_cons_zero] at h
        simp only [Option.some_inj] at h
        subst h
        omega
      | succ j => omega
    | false =>
      simp only [firstIdx, hpx, Bool.false_eq_true, ite_false] at hj
      cases j with
      | zero =>
        rw [List.getElem?_cons_zero] at h
        simp only [Option.some_inj] at h
        subst h
        exact hpx
      | succ j =>
        rw [List.getElem?_cons_succ] at h
        exact ih j v (by omega) h

/-- If some element satisfies `p`, the first one is found before it. -/
theorem firstIdx.of_some {V : Type} (p : V → Bool) : ∀ (l : List V) (j : Nat) (v : V),
    l[j]? = some v → p v = true → firstIdx p l ≤ j := by
  intro l
  induction l with
  | nil => intro j v h _; simp at h
  | cons x l ih =>
    intro j v h hp
    cases hpx : p x with
    | true => simp only [firstIdx, hpx, ite_true]; omega
    | false =>
      simp only [firstIdx, hpx, Bool.false_eq_true, ite_false]
      cases j with
      | zero =>
        rw [List.getElem?_cons_zero] at h
        simp only [Option.some_inj] at h
        rw [← h] at hp
        rw [hp] at hpx
        simp at hpx
      | succ j =>
        rw [List.getElem?_cons_succ] at h
        have := ih j v h hp
        omega

/-- If no element satisfies `p`, the position is `end()`. -/
theorem firstIdx.of_all_false {V : Type} (p : V → Bool) : ∀ (l : List V),
    (∀ (j : Nat) (v : V), l[j]? = some v → p v = false) → firstIdx p l = l.length := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    have hx : p x = false := h 0 x (by simp)
    have hl : firstIdx p l = l.length := ih (fun j v hj => h (j + 1) v (by simpa using hj))
    simp [firstIdx, hx, hl]

/-- The found element satisfies `p`. -/
theorem firstIdx.found {V : Type} (p : V → Bool) (l : List V) (v : V)
    (h : l[firstIdx p l]? = some v) : p v = true := by
  induction l generalizing v with
  | nil => simp only [firstIdx] at h; simp at h
  | cons x l ih =>
    cases hpx : p x with
    | true =>
      simp only [firstIdx, hpx, ite_true] at h
      rw [List.getElem?_cons_zero] at h
      simp only [Option.some_inj] at h
      simp [← h, hpx]
    | false =>
      simp only [firstIdx, hpx, Bool.false_eq_true, ite_false] at h
      rw [List.getElem?_cons_succ] at h
      exact ih v h

/-- If an element at position `firstIdx` exists, it satisfies `p`. -/
theorem firstIdx.found' {V : Type} (p : V → Bool) (l : List V) (h : firstIdx p l < l.length) :
    ∃ v, l[firstIdx p l]? = some v ∧ p v = true := by
  match hm : l[firstIdx p l]? with
  | none => rw [List.getElem?_eq_none_iff] at hm; omega
  | some v => exact ⟨v, rfl, firstIdx.found p l v hm⟩

end firstIdx

/-! ### Insertion and erasure at positions -/

/-- Insert `v` so that it becomes the element at position `i`. -/
def insertAt {V : Type} : Nat → V → List V → List V
  | 0, v, l => v :: l
  | _ + 1, v, [] => [v]
  | i + 1, v, x :: l => x :: insertAt i v l

/-- Remove the element at position `i` (if any). -/
def eraseAt {V : Type} : Nat → List V → List V
  | _, [] => []
  | 0, _ :: l => l
  | i + 1, x :: l => x :: eraseAt i l

/-- Remove the elements at positions `[q1, q2)`. -/
def eraseRange {V : Type} : Nat → Nat → List V → List V
  | 0, 0, l => l
  | 0, n + 1, l => match l with
    | [] => []
    | _ :: l' => eraseRange 0 n l'
  | _ + 1, 0, l => l
  | q1 + 1, q2 + 1, l => match l with
    | [] => []
    | x :: l' => x :: eraseRange q1 q2 l'

namespace insertAt

/-- The inserted element is at position `i`. -/
theorem at_pos {V : Type} : ∀ (i : Nat) (v : V) (l : List V), i ≤ l.length →
    (insertAt i v l)[i]? = some v := by
  intro i
  induction i with
  | zero => intro v l _; simp [insertAt]
  | succ i ih =>
    intro v l h
    cases l with
    | nil => simp at h
    | cons x l => simp only [insertAt, List.getElem?_cons_succ]; exact ih v l (by simp at h; omega)

/-- Elements before the insertion point are unchanged. -/
theorem before {V : Type} : ∀ (i : Nat) (v : V) (l : List V) (j : Nat),
    i ≤ l.length → j < i → (insertAt i v l)[j]? = l[j]? := by
  intro i
  induction i with
  | zero => intro v l j _ h; omega
  | succ i ih =>
    intro v l j hl h
    cases l with
    | nil => simp at hl
    | cons x l =>
      cases j with
      | zero => simp [insertAt]
      | succ j =>
        simp only [insertAt, List.getElem?_cons_succ]
        exact ih v l j (by simp at hl; omega) (by omega)

/-- Elements after the insertion point are shifted by one. -/
theorem after {V : Type} : ∀ (i : Nat) (v : V) (l : List V) (j : Nat),
    i < j → (insertAt i v l)[j]? = l[j - 1]? := by
  intro i
  induction i with
  | zero =>
    intro v l j _
    cases j with
    | zero => omega
    | succ j => simp [insertAt]
  | succ i ih =>
    intro v l j h
    cases j with
    | zero => omega
    | succ j =>
      match l with
      | [] => simp [insertAt]
      | x :: l =>
        simp only [insertAt, List.getElem?_cons_succ]
        rw [Nat.add_sub_cancel]
        rw [ih v l j (by omega)]
        cases j with
        | zero => omega
        | succ j => simp

theorem length {V : Type} (i : Nat) (v : V) (l : List V) :
    (insertAt i v l).length = l.length + 1 := by
  induction i generalizing l with
  | zero => simp [insertAt]
  | succ i ih =>
    cases l with
    | nil => simp [insertAt]
    | cons x l => simp [insertAt, ih l]

end insertAt

namespace eraseAt

/-- Elements before the erased position are unchanged. -/
theorem before {V : Type} : ∀ (i : Nat) (l : List V) (j : Nat),
    j < i → (eraseAt i l)[j]? = l[j]? := by
  intro i
  induction i with
  | zero => intro l j h; omega
  | succ i ih =>
    intro l j h
    cases l with
    | nil => simp [eraseAt]
    | cons x l =>
      cases j with
      | zero => simp [eraseAt]
      | succ j => simp only [eraseAt, List.getElem?_cons_succ]; exact ih l j (by omega)

/-- Elements after the erased position are shifted down by one. -/
theorem after {V : Type} : ∀ (i : Nat) (l : List V) (j : Nat),
    i ≤ j → (eraseAt i l)[j]? = l[j + 1]? := by
  intro i
  induction i with
  | zero =>
    intro l j _
    cases l with
    | nil => simp [eraseAt]
    | cons x l =>
      cases j with
      | zero => simp [eraseAt]
      | succ j => simp only [eraseAt, List.getElem?_cons_succ]
  | succ i ih =>
    intro l j h
    cases l with
    | nil => simp [eraseAt]
    | cons x l =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [eraseAt, List.getElem?_cons_succ]
        rw [ih l j (by omega)]

theorem length_lt {V : Type} : ∀ (i : Nat) (l : List V), i < l.length →
    (eraseAt i l).length = l.length - 1 := by
  intro i
  induction i with
  | zero =>
    intro l h
    cases l with
    | nil => simp at h
    | cons x l => simp [eraseAt]
  | succ i ih =>
    intro l h
    cases l with
    | nil => simp at h
    | cons x l =>
      have hl : i < l.length := by simp only [List.length_cons] at h; omega
      simp only [eraseAt, List.length_cons, ih l hl]
      omega

end eraseAt

namespace eraseRange

/-- Elements before the range are unchanged. -/
theorem before {V : Type} : ∀ (q1 q2 : Nat) (l : List V) (j : Nat),
    j < q1 → (eraseRange q1 q2 l)[j]? = l[j]? := by
  intro q1
  induction q1 with
  | zero => intro q2 l j h; omega
  | succ q1 ih =>
    intro q2 l j h
    cases q2 with
    | zero => simp [eraseRange]
    | succ q2 =>
      cases l with
      | nil => simp [eraseRange]
      | cons x l =>
        cases j with
        | zero => simp [eraseRange]
        | succ j => simp only [eraseRange, List.getElem?_cons_succ]; exact ih q2 l j (by omega)

/-- Elements at or after the range are shifted down by its length. -/
theorem after {V : Type} : ∀ (q1 q2 : Nat) (l : List V) (j : Nat),
    q1 ≤ q2 → q1 ≤ j → (eraseRange q1 q2 l)[j]? = l[j + (q2 - q1)]? := by
  intro q1
  induction q1 with
  | zero =>
    intro q2 l j _ _
    induction q2 generalizing l with
    | zero => simp [eraseRange]
    | succ n ih =>
      cases l with
      | nil => simp [eraseRange]
      | cons x l =>
        have hi : j + (n + 1 - 0) = (j + n) + 1 := by omega
        rw [hi]
        simp only [eraseRange, List.getElem?_cons_succ]
        rw [ih l (Nat.zero_le n)]; rfl
  | succ q1 ih =>
    intro q2 l j h1 h2
    cases q2 with
    | zero => omega
    | succ q2 =>
      cases l with
      | nil => simp [eraseRange]
      | cons x l =>
        cases j with
        | zero => omega
        | succ j =>
          have hi : j + 1 + (q2 + 1 - (q1 + 1)) = (j + (q2 - q1)) + 1 := by omega
          rw [hi]
          simp only [eraseRange, List.getElem?_cons_succ, ih q2 l j (by omega) (by omega)]

theorem length {V : Type} : ∀ (q1 q2 : Nat) (l : List V), q1 ≤ q2 → q2 ≤ l.length →
    (eraseRange q1 q2 l).length = l.length - (q2 - q1) := by
  intro q1
  induction q1 with
  | zero =>
    intro q2 l h1 h2
    induction q2 generalizing l with
    | zero => simp [eraseRange]
    | succ n ih =>
      cases l with
      | nil => simp at h2
      | cons x l =>
        have hl : n ≤ l.length := by simp only [List.length_cons] at h2; omega
        simp only [eraseRange, List.length_cons, ih l (Nat.zero_le n) hl]
        omega
  | succ q1 ih =>
    intro q2 l h1 h2
    cases q2 with
    | zero => omega
    | succ q2 =>
      cases l with
      | nil => simp at h2
      | cons x l =>
        have hl : q2 ≤ l.length := by simp only [List.length_cons] at h2; omega
        simp only [eraseRange, List.length_cons, ih q2 l (by omega) hl]
        omega

end eraseRange


/-! ### Counting over an interval -/

/-- If `p` holds exactly on the positions `[a, b)` of `l`, the filtered list
has `b - a` elements. -/
theorem filter_length_of_ivl {V : Type} (p : V → Bool) :
    ∀ (l : List V) (a b : Nat), b ≤ l.length →
      (∀ (j : Nat) (v : V), l[j]? = some v → (p v = true ↔ a ≤ j ∧ j < b)) →
      (l.filter p).length = b - a := by
  intro l
  induction l with
  | nil => intro a b h _; have hb : b = 0 := Nat.le_zero.mp h; subst hb; simp
  | cons x l ih =>
    intro a b h hv
    have hx : p x = true ↔ a ≤ 0 ∧ 0 < b := hv 0 x rfl
    cases a with
    | zero =>
      cases b with
      | zero =>
        have hpx : p x = false := by
          cases hp : p x with
          | false => rfl
          | true => rw [hp] at hx; simp at hx
        simp only [hpx, Bool.false_eq_true, ite_false, List.filter_cons]
        rw [ih 0 0 (Nat.zero_le _) (fun j v hj => by
          have := hv (j + 1) v hj
          simp at this ⊢
          exact this)]
      | succ b =>
        have hpx : p x = true := by
          cases hp : p x with
          | true => rfl
          | false => rw [hp] at hx; simp at hx
        simp only [hpx, List.filter_cons]
        simp only [ite_true, List.length_cons]
        rw [ih 0 b (by simp only [List.length_cons] at h; omega) (fun j v hj => by
          have := hv (j + 1) v hj
          constructor
          · intro h1; have h2 := this.mp h1; exact ⟨by omega, by omega⟩
          · intro ⟨h1, h2⟩; exact this.mpr ⟨by omega, by omega⟩)]
        simp
    | succ a =>
      have hpx : p x = false := by
        cases hp : p x with
        | false => rfl
        | true => rw [hp] at hx; simp at hx
      simp only [hpx, Bool.false_eq_true, ite_false, List.filter_cons]
      rw [ih a (b - 1) (by simp only [List.length_cons] at h; omega) (fun j v hj => by
        have := hv (j + 1) v hj
        constructor
        · intro h1; have h2 := this.mp h1; exact ⟨by omega, by omega⟩
        · intro ⟨h1, h2⟩; exact this.mpr ⟨by omega, by omega⟩)]
      omega

end CppStd.Containers.Part02
