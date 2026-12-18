import CppStd.Core

/-!
# Shared vocabulary for `flat_multimap`, `flat_set`, `flat_multiset`

The three container adaptors of this unit are modelled on the same basis:
a strict weak ordering `lt` on keys (the `key_compare`), keys held in a
`List` (the abstract state of the underlying sequence container), and the
notion "sorted with respect to the comparison object" of [associative.reqmts]
and [alg.sorting]. The algorithms the draft specifies precisely (sort,
merge, erasing all but the first of consecutive equivalent elements,
erase-if, binary search) are executable functions returning their cost (the
number of key comparisons) together with the result; their correctness and
cost bounds are proved below.

Implementation-defined items are parameters: the iterator types
(`IteratorModel`) and `max_size`.
-/

namespace CppStd.Containers.Part09

/-! ## Strict weak orders -/

/-- Two values are *equivalent* with respect to a comparison `lt`
([alg.sorting]/2, the meaning of "equal keys" in [associative.reqmts]):
neither is less than the other. -/
def Equiv (lt : α → α → Bool) (a b : α) : Prop := lt a b = false ∧ lt b a = false

namespace Equiv

theorem refl (lt : α → α → Bool) (irr : ∀ a, lt a a = false) (a : α) : Equiv lt a a :=
  ⟨irr a, irr a⟩

theorem symm {lt : α → α → Bool} {a b : α} (h : Equiv lt a b) : Equiv lt b a := ⟨h.2, h.1⟩

theorem not_lt_left {lt : α → α → Bool} {a b : α} (h : Equiv lt a b) : lt a b = false := h.1
theorem not_lt_right {lt : α → α → Bool} {a b : α} (h : Equiv lt a b) : lt b a = false := h.2

/-- Decision procedure for equivalence. -/
def decide (lt : α → α → Bool) (a b : α) : Bool := !lt a b && !lt b a

theorem decide_eq_true_iff {lt : α → α → Bool} {a b : α} :
    decide lt a b = true ↔ Equiv lt a b := by
  unfold decide Equiv
  cases h₁ : lt a b <;> cases h₂ : lt b a <;> simp [h₁, h₂]

theorem decide_eq_false_iff {lt : α → α → Bool} {a b : α} :
    decide lt a b = false ↔ ¬ Equiv lt a b := by
  constructor
  · intro h heq
    rw [decide_eq_true_iff.2 heq] at h
    exact absurd h (by simp)
  · intro h
    cases hb : decide lt a b with
    | false => rfl
    | true => exact absurd (decide_eq_true_iff.1 hb) h

end Equiv

/-- A strict weak order ([alg.sorting]/3: irreflexive, transitive, and
incomparability is transitive). `Compare` must meet this when used as a
`key_compare` in [associative.reqmts]; `less<Key>` meets it. -/
structure StrictWeakOrder {α : Type} (lt : α → α → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true
  /-- Incomparability (equivalence) is transitive. -/
  equiv_trans : ∀ {a b c}, Equiv lt a b → Equiv lt b c → Equiv lt a c

namespace StrictWeakOrder

variable {α : Type} {lt : α → α → Bool} (S : StrictWeakOrder lt)

include S

theorem equiv_refl (a : α) : Equiv lt a a := Equiv.refl lt S.irrefl a

theorem equiv_symm {a b : α} (h : Equiv lt a b) : Equiv lt b a := h.symm

theorem equiv_trans' {a b c : α} (h₁ : Equiv lt a b) (h₂ : Equiv lt b c) : Equiv lt a c :=
  S.equiv_trans h₁ h₂

/-- Asymmetry. -/
theorem asymm {a b : α} (h : lt a b = true) : lt b a = false := by
  cases hb : lt b a with
  | true =>
    have haa : lt a a = true := S.trans h hb
    rw [S.irrefl a] at haa
    exact absurd haa (by simp)
  | false => rfl

/-- If `a < b` and `b` is equivalent to `c`, then `a < c`. -/
theorem lt_of_lt_equiv {a b c : α} (hab : lt a b = true) (hbc : Equiv lt b c) :
    lt a c = true := by
  cases hac : lt a c with
  | true => rfl
  | false =>
    exfalso
    have hca : lt c a = false := by
      cases hca : lt c a with
      | true =>
        have hcb : lt c b = true := S.trans hca hab
        have h2 := hbc.2
        rw [hcb] at h2
        exact absurd h2 (by simp)
      | false => rfl
    have hac' : Equiv lt a c := ⟨hac, hca⟩
    have hab' : Equiv lt a b := S.equiv_trans hac' (Equiv.symm hbc)
    have h1 := hab'.1
    rw [hab] at h1
    exact absurd h1 (by simp)

/-- If `a` is equivalent to `b` and `b < c`, then `a < c`. -/
theorem lt_of_equiv_lt {a b c : α} (hab : Equiv lt a b) (hbc : lt b c = true) :
    lt a c = true := by
  cases hac : lt a c with
  | true => rfl
  | false =>
    exfalso
    have hca : lt c a = false := by
      cases hca : lt c a with
      | true =>
        have hcb : lt c b = true := S.lt_of_lt_equiv hca hab
        have hcc : lt c c = true := S.trans hcb hbc
        rw [S.irrefl c] at hcc
        exact absurd hcc (by simp)
      | false => rfl
    have hac' : Equiv lt a c := ⟨hac, hca⟩
    have hbc' : Equiv lt b c := S.equiv_trans (Equiv.symm hab) hac'
    have h1 := hbc'.1
    rw [hbc] at h1
    exact absurd h1 (by simp)

/-- The strict weak order "betweenness" property: if `a < b` then, for any
`c`, either `a < c` or `c < b`. -/
theorem lt_split {a b c : α} (hab : lt a b = true) :
    lt a c = true ∨ lt c b = true := by
  cases hac : lt a c with
  | true => exact Or.inl rfl
  | false =>
    cases hca : lt c a with
    | true => exact Or.inr (S.trans hca hab)
    | false =>
      cases hcb : lt c b with
      | true => exact Or.inr rfl
      | false =>
        exfalso
        have hbc : lt b c = false := by
          cases hbc : lt b c with
          | true =>
            have h4 := S.trans hab hbc
            rw [h4] at hac
            exact absurd hac (by simp)
          | false => rfl
        have h1 : Equiv lt a c := ⟨hac, hca⟩
        have h2 : Equiv lt c b := ⟨hcb, hbc⟩
        have h3 : Equiv lt a b := S.equiv_trans h1 h2
        have h1 := h3.1
        rw [hab] at h1
        exact absurd h1 (by simp)

/-- `a < b` implies `a` and `b` are not equivalent. -/
theorem not_equiv_of_lt {a b : α} (h : lt a b = true) : ¬ Equiv lt a b := fun e => by
  rw [e.1] at h; exact absurd h (by simp)

omit S in
/-- Trichotomy: less, equivalent, or greater. -/
theorem trichotomy (a b : α) : lt a b = true ∨ Equiv lt a b ∨ lt b a = true := by
  cases hab : lt a b with
  | true => exact Or.inl rfl
  | false =>
    cases hba : lt b a with
    | true => exact Or.inr (Or.inr rfl)
    | false => exact Or.inr (Or.inl ⟨hab, hba⟩)

/-- `less<Int>` is a strict weak order. -/
def intLt : StrictWeakOrder (fun a b : Int => a < b) where
  irrefl := fun a => by simp
  trans := @fun _ _ _ h₁ h₂ => by simp; exact Int.lt_trans (by simpa using h₁) (by simpa using h₂)
  equiv_trans := @fun a b c h₁ h₂ => by
      have hle1 : a ≤ b := Int.not_lt.1 (by simpa using h₁.2)
      have hle2 : c ≤ b := Int.not_lt.1 (by simpa using h₂.1)
      have hle3 : b ≤ c := Int.not_lt.1 (by simpa using h₂.2)
      have hle4 : b ≤ a := Int.not_lt.1 (by simpa using h₁.1)
      show decide (a < c) = false ∧ decide (c < a) = false
      simp only [decide_eq_false_iff_not]
      constructor <;> intro h <;> omega

/-- `less<Nat>` is a strict weak order. -/
def natLt : StrictWeakOrder (fun a b : Nat => a < b) where
  irrefl := fun a => by simp
  trans := @fun _ _ _ h₁ h₂ => by simp; exact Nat.lt_trans (by simpa using h₁) (by simpa using h₂)
  equiv_trans := @fun a b c h₁ h₂ => by
      have hle1 : a ≤ b := Nat.not_lt.1 (by simpa using h₁.2)
      have hle2 : c ≤ b := Nat.not_lt.1 (by simpa using h₂.1)
      have hle3 : b ≤ c := Nat.not_lt.1 (by simpa using h₂.2)
      have hle4 : b ≤ a := Nat.not_lt.1 (by simpa using h₁.1)
      show decide (a < c) = false ∧ decide (c < a) = false
      simp only [decide_eq_false_iff_not]
      constructor <;> intro h <;> omega

end StrictWeakOrder

/-! ## Sortedness -/

/-- The keys are sorted with respect to the comparison object: for `i < j`,
`l[j]` is not less than `l[i]` (equivalent keys may be adjacent). -/
def SortedLe (lt : α → α → Bool) (l : List α) : Prop :=
  ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → lt l[j] l[i] = false

/-- Sorted and unique: for `i < j`, `l[i]` is less than `l[j]`. -/
def SortedLt (lt : α → α → Bool) (l : List α) : Prop :=
  ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → lt l[i] l[j] = true

/-- Every element of `l` is not less than `a`. -/
def AllGe (lt : α → α → Bool) (a : α) (l : List α) : Prop := ∀ x (_ : x ∈ l), lt x a = false

/-- Every element of `l` is greater than `a`. -/
def AllGt (lt : α → α → Bool) (a : α) (l : List α) : Prop := ∀ x (_ : x ∈ l), lt a x = true

/-- Sorted and pairwise non-equivalent implies sorted and unique. -/
theorem SortedLe.to_sortedLt {lt : α → α → Bool} (S : StrictWeakOrder lt) {l : List α}
    (h : SortedLe lt l)
    (hu : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → ¬ Equiv lt l[i] l[j]) :
    SortedLt lt l := by
  intro i j hi hj hij
  match StrictWeakOrder.trichotomy (lt := lt) l[i] l[j] with
  | Or.inl hlt => exact hlt
  | Or.inr (Or.inl e) => exact absurd e (hu i j hi hj hij)
  | Or.inr (Or.inr hgt) => rw [h i j hi hj hij] at hgt; exact absurd hgt (by simp)

/-- Sorted and unique implies sorted. -/
theorem SortedLt.to_sortedLe {lt : α → α → Bool} (S : StrictWeakOrder lt) {l : List α}
    (h : SortedLt lt l) : SortedLe lt l := fun i j hi hj hij => S.asymm (h i j hi hj hij)

/-- In a sorted, unique list no two distinct positions hold equivalent values. -/
theorem SortedLt.not_equiv {lt : α → α → Bool} {l : List α} {i j : Nat} (h : SortedLt lt l)
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) : ¬ Equiv lt l[i] l[j] := by
  intro e
  rcases Nat.lt_or_ge i j with hlt | hge
  · have h1 := e.1
    rw [h i j hi hj hlt] at h1
    simp at h1
  · have h2 := e.2
    have hlt : j < i := Nat.lt_of_le_of_ne hge (fun e => hne e.symm)
    rw [h j i hj hi hlt] at h2
    simp at h2

namespace SortedLe

variable {α : Type} {lt : α → α → Bool}

theorem nil : SortedLe lt [] := fun i j hi _ _ => absurd hi (by simp)

theorem cons_iff {a : α} {l : List α} :
    SortedLe lt (a :: l) ↔ AllGe lt a l ∧ SortedLe lt l := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun i j hi hj hij =>
      h (i+1) (j+1) (by simpa using hi) (by simpa using hj) (by omega)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact h 0 (i+1) (by simp) (by simpa using hi) (by omega)
  · rintro ⟨hall, hs⟩ i j hi hj hij
    match i, j, hij with
    | 0, 0, h => exact absurd h (by omega)
    | 0, j+1, _ =>
      have : (a :: l)[j+1] ∈ l := List.getElem_mem (by simpa using hj)
      exact hall _ this
    | i+1, j+1, _ => exact hs i j (by simpa using hi) (by simpa using hj) (by omega)

theorem cons {a : α} {l : List α} (h : AllGe lt a l) (hs : SortedLe lt l) :
    SortedLe lt (a :: l) := cons_iff.2 ⟨h, hs⟩

theorem cons_inv {a : α} {l : List α} (h : SortedLe lt (a :: l)) : SortedLe lt l :=
  (cons_iff.1 h).2

theorem cons_all_inv {a : α} {l : List α} (h : SortedLe lt (a :: l)) : AllGe lt a l :=
  (cons_iff.1 h).1

/-- A singleton is sorted. -/
theorem singleton (a : α) : SortedLe lt [a] := cons (fun x hx => absurd hx (by simp)) nil

theorem append_iff {a b : List α} :
    SortedLe lt (a ++ b) ↔
      SortedLe lt a ∧ SortedLe lt b ∧ ∀ x (_ : x ∈ a) y (_ : y ∈ b), lt y x = false := by
  constructor
  · intro h
    have hb : ∀ i (hi : i < b.length), b[i] = (a ++ b)[a.length + i]'(by
        rw [List.length_append]; omega) := fun i hi => by
      rw [List.getElem_append_right (by omega)]
      congr 1 <;> omega
    refine ⟨fun i j hi hj hij => by
        rw [← List.getElem_append_left hi, ← List.getElem_append_left hj]
        exact h i j (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) hij,
      fun i j hi hj hij => by
        rw [hb i hi, hb j hj]
        exact h (a.length + i) (a.length + j) (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) (by omega),
      ?_⟩
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [hb j hj, ← List.getElem_append_left hi]
    exact h i (a.length + j) (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) (by omega)
  · rintro ⟨ha, hb, hcross⟩ i j hi hj hij
    rw [List.length_append] at hi hj
    by_cases hia : i < a.length
    · by_cases hja : j < a.length
      · rw [List.getElem_append_left hia, List.getElem_append_left hja]
        exact ha i j hia hja hij
      · rw [List.getElem_append_left hia, List.getElem_append_right (Nat.le_of_not_lt hja)]
        exact hcross _ (List.getElem_mem hia) _ (List.getElem_mem (by omega))
    · by_cases hja : j < a.length
      · exact absurd hij (by omega)
      · rw [List.getElem_append_right (Nat.le_of_not_lt hia),
          List.getElem_append_right (Nat.le_of_not_lt hja)]
        exact hb _ _ (by omega) (by omega) (by omega)

theorem append {a b : List α} (ha : SortedLe lt a) (hb : SortedLe lt b)
    (hcross : ∀ x (_ : x ∈ a) y (_ : y ∈ b), lt y x = false) : SortedLe lt (a ++ b) :=
  append_iff.2 ⟨ha, hb, hcross⟩

/-- A prefix of a sorted list is sorted. -/
theorem take (l : List α) (n : Nat) (hs : SortedLe lt l) : SortedLe lt (l.take n) := by
  intro i j hi hj hij
  rw [List.length_take] at hi hj
  rw [List.getElem_take (h := by omega), List.getElem_take (h := by omega)]
  exact hs i j (by omega) (by omega) hij

/-- A suffix of a sorted list is sorted. -/
theorem drop (l : List α) (n : Nat) (hs : SortedLe lt l) : SortedLe lt (l.drop n) := by
  intro i j hi hj hij
  rw [List.length_drop] at hi hj
  rw [List.getElem_drop, List.getElem_drop]
  exact hs (n + i) (n + j) (by omega) (by omega) (by omega)

/-- Every element at index `≥ n` is not less than `l[n]`. -/
theorem all_ge_of_ge (S : StrictWeakOrder lt) {l : List α} (hs : SortedLe lt l) {n : Nat}
    (hn : n < l.length) : AllGe lt l[n] (l.drop n) := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  clear hx
  have hj' : n + j < l.length := by
    have h1 : j + n < (l.drop n).length + n := Nat.add_lt_add_right hj n
    rw [List.length_drop, Nat.sub_add_cancel (Nat.le_of_lt hn)] at h1
    omega
  rw [List.getElem_drop]
  cases j with
  | zero => exact S.irrefl l[n]
  | succ j => exact hs n (n + j + 1) hn hj' (by omega)

/-- Every element at index `< n` is not greater than `l[n]`. -/
theorem all_le_of_lt {l : List α} (hs : SortedLe lt l) {n : Nat} (hn : n < l.length) :
    ∀ x (_ : x ∈ l.take n), lt l[n] x = false := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < n ∧ j < l.length := Nat.lt_min.1 (by rw [List.length_take] at hj; exact hj)
  rw [List.getElem_take]
  exact hs j n hj'.2 hn (by omega)

/-- In a sorted list, the elements at positions `i ≤ k ≤ j` with
`l[i] ~ l[j]` are all equivalent: the equivalence class of an element is a
contiguous block. -/
theorem equiv_between (S : StrictWeakOrder lt) {l : List α} (hs : SortedLe lt l)
    {i j k : Nat} (hi : i < l.length) (hj : j < l.length) (hk : k < l.length)
    (hik : i ≤ k) (hkj : k ≤ j) (hij : Equiv lt l[i] l[j]) : Equiv lt l[i] l[k] := by
  constructor
  · cases h1 : lt l[i] l[k] with
    | true =>
      exfalso
      rcases Nat.lt_or_ge k j with hkj' | hkj'
      · rcases @StrictWeakOrder.lt_split _ lt S l[i] l[k] l[j] h1 with h | h
        · have h2 := hij.1
          rw [h] at h2
          exact absurd h2 (by simp)
        · have hge : lt l[j] l[k] = false := hs k j hk hj hkj'
          rw [hge] at h
          exact absurd h (by simp)
      · have hke : k = j := Nat.le_antisymm hkj hkj'
        subst hke
        have h2 := hij.1
        rw [h1] at h2
        exact absurd h2 (by simp)
    | false => rfl
  · rcases Nat.lt_or_ge i k with hik' | hik'
    · exact hs i k hi hk hik'
    · have hie : i = k := Nat.le_antisymm hik hik'
      subst hie
      exact S.irrefl l[i]

end SortedLe

namespace SortedLt

variable {α : Type} {lt : α → α → Bool}

theorem nil : SortedLt lt [] := fun i j hi _ _ => absurd hi (by simp)

theorem cons_iff {a : α} {l : List α} :
    SortedLt lt (a :: l) ↔ AllGt lt a l ∧ SortedLt lt l := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun i j hi hj hij =>
      h (i+1) (j+1) (by simpa using hi) (by simpa using hj) (by omega)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact h 0 (i+1) (by simp) (by simpa using hi) (by omega)
  · rintro ⟨hall, hs⟩ i j hi hj hij
    match i, j, hij with
    | 0, 0, h => exact absurd h (by omega)
    | 0, j+1, _ =>
      have : (a :: l)[j+1] ∈ l := List.getElem_mem (by simpa using hj)
      exact hall _ this
    | i+1, j+1, _ => exact hs i j (by simpa using hi) (by simpa using hj) (by omega)

theorem cons {a : α} {l : List α} (h : AllGt lt a l) (hs : SortedLt lt l) :
    SortedLt lt (a :: l) := cons_iff.2 ⟨h, hs⟩

theorem cons_inv {a : α} {l : List α} (h : SortedLt lt (a :: l)) : SortedLt lt l :=
  (cons_iff.1 h).2

theorem cons_all_inv {a : α} {l : List α} (h : SortedLt lt (a :: l)) : AllGt lt a l :=
  (cons_iff.1 h).1

theorem singleton (a : α) : SortedLt lt [a] := cons (fun x hx => absurd hx (by simp)) nil

theorem append_iff {a b : List α} :
    SortedLt lt (a ++ b) ↔
      SortedLt lt a ∧ SortedLt lt b ∧ ∀ x (_ : x ∈ a) y (_ : y ∈ b), lt x y = true := by
  constructor
  · intro h
    have hb : ∀ i (hi : i < b.length), b[i] = (a ++ b)[a.length + i]'(by
        rw [List.length_append]; omega) := fun i hi => by
      rw [List.getElem_append_right (by omega)]
      congr 1 <;> omega
    refine ⟨fun i j hi hj hij => by
        rw [← List.getElem_append_left hi, ← List.getElem_append_left hj]
        exact h i j (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) hij,
      fun i j hi hj hij => by
        rw [hb i hi, hb j hj]
        exact h (a.length + i) (a.length + j) (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) (by omega),
      ?_⟩
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    rw [hb j hj, ← List.getElem_append_left hi]
    exact h i (a.length + j) (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) (by omega)
  · rintro ⟨ha, hb, hcross⟩ i j hi hj hij
    rw [List.length_append] at hi hj
    by_cases hia : i < a.length
    · by_cases hja : j < a.length
      · rw [List.getElem_append_left hia, List.getElem_append_left hja]
        exact ha i j hia hja hij
      · rw [List.getElem_append_left hia, List.getElem_append_right (Nat.le_of_not_lt hja)]
        exact hcross _ (List.getElem_mem hia) _ (List.getElem_mem (by omega))
    · by_cases hja : j < a.length
      · exact absurd hij (by omega)
      · rw [List.getElem_append_right (Nat.le_of_not_lt hia),
          List.getElem_append_right (Nat.le_of_not_lt hja)]
        exact hb _ _ (by omega) (by omega) (by omega)

theorem append {a b : List α} (ha : SortedLt lt a) (hb : SortedLt lt b)
    (hcross : ∀ x (_ : x ∈ a) y (_ : y ∈ b), lt x y = true) : SortedLt lt (a ++ b) :=
  append_iff.2 ⟨ha, hb, hcross⟩

theorem take (l : List α) (n : Nat) (hs : SortedLt lt l) : SortedLt lt (l.take n) := by
  intro i j hi hj hij
  rw [List.length_take] at hi hj
  rw [List.getElem_take (h := by omega), List.getElem_take (h := by omega)]
  exact hs i j (by omega) (by omega) hij

theorem drop (l : List α) (n : Nat) (hs : SortedLt lt l) : SortedLt lt (l.drop n) := by
  intro i j hi hj hij
  rw [List.length_drop] at hi hj
  rw [List.getElem_drop, List.getElem_drop]
  exact hs (n + i) (n + j) (by omega) (by omega) (by omega)

end SortedLt


end CppStd.Containers.Part09
