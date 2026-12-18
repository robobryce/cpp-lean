import CppStd.Core
import CppStd.Containers.Part09.Order

/-!
# Cost-counting algorithms for the flat container adaptors

Merge, merge sort, sortedness check, erasure of consecutive duplicates,
erase-if, insertion at an offset and binary search. Each algorithm returns its
result paired with the number of key comparisons performed (`WithCost`), and the
complexity classes of the draft ("linear", "N log N", "N + M log M", "logarithmic",
"exactly N applications") are stated relative to that count.
-/

namespace CppStd.Containers.Part09

/-! ## Complexity classes -/

/-- The draft states complexity as "constant", "linear in N", "N log N",
"N + M log M" ([complexity]). Constant factors are not part of these
statements, so each class is a big-O style bound on a cost function with
respect to a size measure on the inputs. Costs count key comparisons (or
predicate applications, where stated). -/
def Constant {ι : Type} (size : ι → Nat) (cost : ι → Nat) : Prop := ∃ c, ∀ x, cost x ≤ c

/-- Linear in the size (a constant slack covers the empty input, as the
draft's statements are asymptotic). -/
def Linear {ι : Type} (size : ι → Nat) (cost : ι → Nat) : Prop :=
  ∃ c, ∀ x, cost x ≤ c * size x + c

/-- N log N. -/
def NLogN {ι : Type} (size : ι → Nat) (cost : ι → Nat) : Prop :=
  ∃ c, ∀ x, cost x ≤ c * size x * (Nat.log2 (size x) + 1)

/-- N + M log M: an operation on a container of size `n` receiving `m` new
elements. -/
def NPlusMLogM {ι : Type} (size : ι → Nat × Nat) (cost : ι → Nat) : Prop :=
  ∃ c, ∀ x, cost x ≤ c * (size x).1 + c * (size x).2 * (Nat.log2 (size x).2 + 1)

/-- Logarithmic in the size. -/
def LogN {ι : Type} (size : ι → Nat) (cost : ι → Nat) : Prop :=
  ∃ c, ∀ x, cost x ≤ c * (Nat.log2 (size x) + 1)

theorem Constant.to_Linear {ι : Type} {size : ι → Nat} {cost : ι → Nat} (h : Constant size cost) :
    Linear size cost :=
  ⟨Classical.choose h, fun x => Nat.le_trans (Classical.choose_spec h x) (by omega)⟩

/-- Exactly `size x` cost: "exactly `c.size()` applications of the predicate". -/
def Exact {ι : Type} (size : ι → Nat) (cost : ι → Nat) : Prop := ∀ x, cost x = size x

/-! ## Algorithms, with the number of key comparisons as cost -/

/-- A result together with the number of key comparisons performed. -/
abbrev WithCost (α : Type) := α × Nat

/-- Add a cost to a result. -/
def addCost (n : Nat) {α : Type} (r : WithCost α) : WithCost α := (r.1, n + r.2)

/-- Account a comparison without emitting an element. -/
def stepCost (n : Nat) {α : Type} (r : WithCost α) : WithCost α := (r.1, n + r.2)

section Algorithms

variable {α : Type} {lt : α → α → Bool}

/-! ### Merge -/

/-- Output one element of a merge and account its comparison. -/
def mergeStep (x : α) (r : WithCost (List α)) : WithCost (List α) := (x :: r.1, r.2 + 1)

/-- Merge two sorted sequences into one sorted sequence ([alg.merge]; the
merge step performed by the container adaptors). One comparison per element
output; on equivalent keys the element of the first (earlier) sequence is
output first. -/
def merge (lt : α → α → Bool) : List α → List α → WithCost (List α)
  | [], b => (b, 0)
  | a, [] => (a, 0)
  | a :: as, b :: bs =>
    if lt b a then mergeStep b (merge lt (a :: as) bs) else mergeStep a (merge lt as (b :: bs))

theorem merge_length (a b : List α) : (merge lt a b).1.length = a.length + b.length := by
  induction a generalizing b with
  | nil => simp [merge]
  | cons a as ih =>
    induction b with
    | nil => simp [merge]
    | cons b bs ihb =>
      rw [merge]
      by_cases h : lt b a = true
      · rw [ite_eq_left h]; simp only [mergeStep, List.length_cons] at ihb ⊢; rw [ihb]; omega
      · rw [ite_eq_right h]; simp only [mergeStep, List.length_cons]; rw [ih (b :: bs)]
        simp only [List.length_cons]; omega

theorem merge_cost (a b : List α) : (merge lt a b).2 ≤ a.length + b.length := by
  induction a generalizing b with
  | nil => simp [merge]
  | cons a as ih =>
    induction b with
    | nil => simp [merge]
    | cons b bs ihb =>
      rw [merge]
      by_cases h : lt b a = true
      · rw [ite_eq_left h]; simp only [mergeStep, List.length_cons]; have := ihb
        simp only [List.length_cons] at this; omega
      · rw [ite_eq_right h]; simp only [mergeStep, List.length_cons]; have := ih (b :: bs)
        simp only [List.length_cons] at this; omega

theorem merge_mem {x : α} {a b : List α} : x ∈ (merge lt a b).1 ↔ x ∈ a ∨ x ∈ b := by
  induction a generalizing b with
  | nil => simp [merge]
  | cons a as ih =>
    induction b with
    | nil => simp [merge]
    | cons b bs ihb =>
      simp only [List.mem_cons] at ih ihb ⊢
      rw [merge]
      by_cases h : lt b a = true
      · rw [ite_eq_left h]; simp only [mergeStep, List.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact Or.inr (Or.inl rfl)
          · rcases ihb.1 hx with hx | hx
            · exact Or.inl hx
            · exact Or.inr (Or.inr hx)
        · rintro (hx | (rfl | hx))
          · exact Or.inr (ihb.2 (Or.inl hx))
          · exact Or.inl rfl
          · exact Or.inr (ihb.2 (Or.inr hx))
      · rw [ite_eq_right h]; simp only [mergeStep, List.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact Or.inl (Or.inl rfl)
          · rcases ih.1 hx with hx | hx
            · exact Or.inl (Or.inr hx)
            · rcases List.mem_cons.1 hx with rfl | hx
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr hx)
        · rintro ((rfl | hx) | (rfl | hx))
          · exact Or.inl rfl
          · exact Or.inr (ih.2 (Or.inl hx))
          · exact Or.inr (ih.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))))
          · exact Or.inr (ih.2 (Or.inr (List.mem_cons.2 (Or.inr hx))))

/-- The merge of two sorted sequences is sorted. -/
theorem merge_sorted (S : StrictWeakOrder lt) {a b : List α} (ha : SortedLe lt a)
    (hb : SortedLe lt b) : SortedLe lt (merge lt a b).1 := by
  induction a generalizing b with
  | nil => simp [merge]; exact hb
  | cons a as ih =>
    obtain ⟨hallA, hsA⟩ := SortedLe.cons_iff.1 ha
    induction b with
    | nil => simp [merge]; exact ha
    | cons b bs ihb =>
      obtain ⟨hallB, hsB⟩ := SortedLe.cons_iff.1 hb
      rw [merge]
      by_cases h : lt b a = true
      · rw [ite_eq_left h]; simp only [mergeStep]
        refine SortedLe.cons ?_ (ihb (SortedLe.cons_inv hb))
        intro x hx
        rw [merge_mem] at hx
        rcases hx with hx | hx
        · cases List.mem_cons.1 hx with
          | inl e =>
            rw [e]
            cases hxb : lt a b with
            | true => exact absurd (S.trans hxb h) (by simp [S.irrefl a])
            | false => rfl
          | inr hx =>
            cases hxb : lt x b with
            | true =>
              have : lt x a = true := S.trans hxb h
              rw [hallA x hx] at this
              exact absurd this (by simp)
            | false => rfl
        · exact hallB x hx
      · have hba : lt b a = false := by
          cases hb' : lt b a with
          | true => rw [hb'] at h; exact absurd h (by simp)
          | false => rfl
        rw [ite_eq_right h]; simp only [mergeStep]
        refine SortedLe.cons ?_ (ih hsA (SortedLe.cons hallB hsB))
        intro x hx
        rw [merge_mem] at hx
        rcases hx with hx | hx
        · exact hallA x hx
        · cases List.mem_cons.1 hx with
          | inl e => rw [e]; exact hba
          | inr hx =>
            have hxb : lt x b = false := hallB x hx
            cases hxa : lt x a with
            | false => rfl
            | true =>
              cases hbx : lt b x with
              | true =>
                have : lt b a = true := S.trans hbx hxa
                rw [hba] at this
                exact absurd this (by simp)
              | false =>
                have : lt b a = true := S.lt_of_equiv_lt (a := b) (b := x) ⟨hbx, hxb⟩ hxa
                rw [hba] at this
                exact absurd this (by simp)

/-! ### Merge sort -/

/-- Sort by merge sort; `fuel` bounds the recursion depth. This is the `sort`
of [alg.sort] as used by the container adaptors: for `l.length ≤ fuel` the
result is sorted and a permutation of `l`. -/
def mergeSort (lt : α → α → Bool) : Nat → List α → WithCost (List α)
  | 0, l => (l, 0)
  | f + 1, l =>
    if l.length ≤ 1 then (l, 0)
    else
      addCost (mergeSort lt f (l.take (l.length / 2))).2
        (addCost (mergeSort lt f (l.drop (l.length / 2))).2
          (merge lt (mergeSort lt f (l.take (l.length / 2))).1
            (mergeSort lt f (l.drop (l.length / 2))).1))

theorem sortedLe_of_length_le_one {l : List α} (h : l.length ≤ 1) : SortedLe lt l := by
  cases l with
  | nil => exact SortedLe.nil
  | cons a as =>
    cases as with
    | nil => exact SortedLe.singleton a
    | cons b bs => exact absurd h (by simp)

/-- The two halves of a list of length `≥ 2`. -/
theorem halves_length (l : List α) (h : 2 ≤ l.length) :
    (l.take (l.length / 2)).length = l.length / 2 ∧
      (l.drop (l.length / 2)).length = l.length - l.length / 2 ∧
      1 ≤ l.length / 2 ∧ l.length - l.length / 2 ≥ 1 := by
  rw [List.length_take_of_le (Nat.div_le_self _ _), List.length_drop]
  omega

theorem mergeSort_sorted (S : StrictWeakOrder lt) (f : Nat) :
    ∀ l, l.length ≤ f → SortedLe lt (mergeSort lt f l).1 := by
  induction f with
  | zero =>
    intro l h
    cases l with
    | nil => exact SortedLe.nil
    | cons a as => exact absurd h (by simp)
  | succ f ih =>
    intro l h
    rw [mergeSort]
    by_cases h1 : l.length ≤ 1
    · rw [ite_eq_left h1]; exact sortedLe_of_length_le_one h1
    · rw [ite_eq_right h1]
      have hn : 2 ≤ l.length := by omega
      obtain ⟨ht, hd, hp1, hp2⟩ := halves_length l hn
      simp only [addCost]
      exact merge_sorted S (ih _ (by rw [ht]; omega)) (ih _ (by rw [hd]; omega))

theorem mergeSort_length (f : Nat) : ∀ l, (mergeSort lt f l).1.length = l.length := by
  induction f with
  | zero => intro l; cases l with | nil => rfl | cons a as => rfl
  | succ f ih =>
    intro l
    rw [mergeSort]
    split
    · rfl
    · simp only [addCost]
      rw [merge_length, ih _, ih _]
      rw [← List.length_append, List.take_append_drop]


theorem mergeSort_mem (f : Nat) (x : α) : ∀ l, x ∈ (mergeSort lt f l).1 ↔ x ∈ l := by
  induction f with
  | zero => intro l; rfl
  | succ f ih =>
    intro l
    rw [mergeSort]
    by_cases h1 : l.length ≤ 1
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      simp only [addCost]
      rw [merge_mem, ih _, ih _]
      constructor
      · rintro (hx | hx)
        · exact List.Sublist.mem hx (List.take_sublist _ _)
        · exact List.Sublist.mem hx (List.drop_sublist _ _)
      · intro hx
        rw [← List.take_append_drop (l.length / 2) l, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Or.inl hx
        · exact Or.inr hx

/-- `a.log2 + 1 ≤ n.log2` when `1 ≤ a ≤ n / 2` and `n ≥ 2`. -/
theorem log2_le_half {a n : Nat} (ha : 1 ≤ a) (h : a ≤ n / 2) (hn : 2 ≤ n) :
    a.log2 + 1 ≤ n.log2 := by
  rw [Nat.le_log2 (by omega)]
  rw [Nat.pow_succ]
  calc
    2 ^ a.log2 * 2 ≤ a * 2 := Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))
    _ ≤ n / 2 * 2 := Nat.mul_le_mul_right _ h
    _ ≤ n := by have := Nat.div_add_mod n 2; omega

/-- `a.log2 ≤ n.log2` when `1 ≤ a ≤ n`. -/
theorem log2_le_of_le {a n : Nat} (ha : 1 ≤ a) (h : a ≤ n) : a.log2 ≤ n.log2 := by
  rw [Nat.le_log2 (by omega)]
  exact Nat.le_trans (Nat.log2_self_le (by omega)) h

/-- The comparison count of merge sort on `n` elements is at most
`4 * n * (log2 n + 1)`. -/
theorem mergeSort_cost (f : Nat) :
    ∀ l, l.length ≤ f → (mergeSort lt f l).2 ≤ 4 * l.length * (Nat.log2 l.length + 1) := by
  induction f with
  | zero => intro l; simp [mergeSort]
  | succ f ih =>
    intro l h
    rw [mergeSort]
    by_cases h1 : l.length ≤ 1
    · rw [ite_eq_left h1]; exact Nat.zero_le _
    · rw [ite_eq_right h1]
      have hn : 2 ≤ l.length := by omega
      obtain ⟨ht, hd, hp1, hp2⟩ := halves_length l hn
      have h1' : (l.take (l.length / 2)).length ≤ f := by rw [ht]; omega
      have h2' : (l.drop (l.length / 2)).length ≤ f := by rw [hd]; omega
      have c1 := ih (l.take (l.length / 2)) h1'
      have c2 := ih (l.drop (l.length / 2)) h2'
      rw [ht] at c1
      rw [hd] at c2
      have mc := merge_cost (lt := lt) (mergeSort lt f (l.take (l.length / 2))).1
        (mergeSort lt f (l.drop (l.length / 2))).1
      rw [mergeSort_length, mergeSort_length, ht, hd] at mc
      have hl1 : (l.length / 2).log2 + 1 ≤ l.length.log2 :=
        log2_le_half hp1 (Nat.le_refl _) hn
      have hl2 : (l.length - l.length / 2).log2 ≤ l.length.log2 :=
        log2_le_of_le hp2 (by have := Nat.div_le_self l.length 2; omega)
      have hsum : l.length / 2 + (l.length - l.length / 2) = l.length := by
        have := Nat.div_add_mod l.length 2
        have := Nat.div_le_self l.length 2
        omega
      have c1' : (mergeSort lt f (l.take (l.length / 2))).2 ≤
          4 * (l.length / 2) * l.length.log2 :=
        Nat.le_trans c1 (Nat.mul_le_mul_left _ hl1)
      have c2' : (mergeSort lt f (l.drop (l.length / 2))).2 ≤
          4 * (l.length - l.length / 2) * l.length.log2 + 4 * (l.length - l.length / 2) := by
        refine Nat.le_trans c2 ?_
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hl2) _
      have hprod : 4 * (l.length / 2) * l.length.log2
          + 4 * (l.length - l.length / 2) * l.length.log2 = 4 * l.length * l.length.log2 := by
        rw [← Nat.add_mul]
        congr 1
        omega
      simp only [addCost]
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- `sort`: merge sort with enough fuel for any input. -/
def sort (lt : α → α → Bool) (l : List α) : WithCost (List α) := mergeSort lt l.length l

theorem sort_sorted (S : StrictWeakOrder lt) (l : List α) : SortedLe lt (sort lt l).1 :=
  mergeSort_sorted S _ _ (Nat.le_refl _)

theorem sort_mem (x : α) (l : List α) : x ∈ (sort lt l).1 ↔ x ∈ l := mergeSort_mem l.length x l

/-- Sorting is N log N. -/
theorem sort_nlogN : NLogN (fun l : List α => l.length) (fun l => (sort lt l).2) :=
  ⟨4, fun l => mergeSort_cost _ _ (Nat.le_refl _)⟩

/-! ### Sortedness check and linear-time sorting of sorted input -/

/-- Check that every element of `l` is not less than `prev` and `l` is
sorted, comparing adjacent elements: one comparison per element. -/
def isSortedFrom (lt : α → α → Bool) (prev : α) : List α → WithCost Bool
  | [] => (true, 0)
  | b :: l => (!(lt b prev) && (isSortedFrom lt b l).1, (isSortedFrom lt b l).2 + 1)

/-- Check whether `l` is sorted with respect to `lt`: linear in `l.length`. -/
def isSorted (lt : α → α → Bool) : List α → WithCost Bool
  | [] => (true, 0)
  | a :: l => ((isSortedFrom lt a l).1, (isSortedFrom lt a l).2)

theorem isSortedFrom_cost : ∀ (l : List α) (prev : α), (isSortedFrom lt prev l).2 ≤ l.length := by
  intro l
  induction l with
  | nil => intro prev; simp [isSortedFrom]
  | cons b l ih => intro prev; simp only [isSortedFrom, List.length_cons]; have := ih b; omega

theorem isSorted_cost (l : List α) : (isSorted lt l).2 ≤ l.length := by
  cases l with
  | nil => simp [isSorted]
  | cons a l =>
    simp only [isSorted, List.length_cons]
    have := isSortedFrom_cost (lt := lt) l a
    omega

theorem isSortedFrom_eq_true_iff (S : StrictWeakOrder lt) : ∀ (l : List α) (prev : α),
    (isSortedFrom lt prev l).1 = true ↔ AllGe lt prev l ∧ SortedLe lt l := by
  intro l
  induction l with
  | nil => intro prev; simp [isSortedFrom, SortedLe.nil, AllGe]
  | cons b l ih =>
    intro prev
    simp only [isSortedFrom, Bool.and_eq_true, Bool.not_eq_true']
    rw [ih b]
    constructor
    · rintro ⟨hb, ⟨hall, hs⟩⟩
      refine ⟨fun x hx => ?_, SortedLe.cons hall hs⟩
      cases List.mem_cons.1 hx with
      | inl e => rw [e]; exact hb
      | inr hx =>
        cases hxa : lt x prev with
        | false => rfl
        | true =>
          cases hbp : lt prev b with
          | true =>
            have : lt x b = true := S.trans hxa hbp
            rw [hall x hx] at this
            exact absurd this (by simp)
          | false =>
            have : Equiv lt prev b := ⟨hbp, hb⟩
            have : lt x b = true := S.lt_of_lt_equiv hxa this
            rw [hall x hx] at this
            exact absurd this (by simp)
    · rintro ⟨hall, hs⟩
      obtain ⟨hallB, hsB⟩ := SortedLe.cons_iff.1 hs
      exact ⟨hall b (List.mem_cons_self ..), hallB, hsB⟩

theorem isSorted_eq_true_iff (S : StrictWeakOrder lt) (l : List α) :
    (isSorted lt l).1 = true ↔ SortedLe lt l := by
  cases l with
  | nil => simp [isSorted, SortedLe.nil]
  | cons a l =>
    rw [isSorted, isSortedFrom_eq_true_iff S l a, SortedLe.cons_iff]

/-- The sort performed by the container adaptors' constructors and range
inserts: linear on already sorted input (a sortedness check), otherwise the
N log N merge sort. -/
def sortChecked (lt : α → α → Bool) (l : List α) : WithCost (List α) :=
  if (isSorted lt l).1 = true then (l, (isSorted lt l).2)
  else addCost (isSorted lt l).2 (sort lt l)

theorem sortChecked_length (lt : α → α → Bool) (l : List α) :
    (sortChecked lt l).1.length = l.length := by
  unfold sortChecked
  split
  · rfl
  · rw [addCost, sort, mergeSort_length]

theorem sortChecked_sorted (S : StrictWeakOrder lt) (l : List α) :
    SortedLe lt (sortChecked lt l).1 := by
  unfold sortChecked
  split
  · next h => exact (isSorted_eq_true_iff S l).1 (by simpa using h)
  · exact sort_sorted S l

theorem sortChecked_of_sorted (S : StrictWeakOrder lt) {l : List α} (h : SortedLe lt l) :
    (sortChecked lt l).1 = l := by
  unfold sortChecked
  rw [ite_eq_left ((isSorted_eq_true_iff S l).2 h)]

/-- On sorted input the sort is linear: it costs at most `n` comparisons. -/
theorem sortChecked_cost_sorted (S : StrictWeakOrder lt) {l : List α} (h : SortedLe lt l) :
    (sortChecked lt l).2 = (isSorted lt l).2 ∧ (sortChecked lt l).2 ≤ l.length := by
  unfold sortChecked
  rw [ite_eq_left ((isSorted_eq_true_iff S l).2 h)]
  exact ⟨rfl, isSorted_cost l⟩

/-- `a + 2 * a * b ≤ 3 * a * b` when `1 ≤ b`. -/
theorem add_mul_le_succ_mul {a b : Nat} (h : 1 ≤ b) (k : Nat) : a + k * a * b ≤ (k + 1) * a * b := by
  have e : a * b + k * a * b = (k + 1) * a * b := by
    rw [Nat.mul_assoc k a b, Nat.mul_assoc (k + 1) a b]
    show a * b + k * (a * b) = Nat.succ k * (a * b)
    rw [Nat.succ_mul]
    omega
  calc a + k * a * b ≤ a * b + k * a * b := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h) _
    _ = (k + 1) * a * b := e

/-- On any input the sort costs at most `5 * n * (log2 n + 1)`: N log N. -/
theorem sortChecked_mem (lt : α → α → Bool) (l : List α) (x : α) :
    x ∈ (sortChecked lt l).1 ↔ x ∈ l := by
  unfold sortChecked
  split
  · exact Iff.rfl
  · rw [addCost]; exact mergeSort_mem _ _ _

theorem sortChecked_cost (S : StrictWeakOrder lt) (l : List α) :
    (sortChecked lt l).2 ≤ 5 * l.length * (Nat.log2 l.length + 1) := by
  unfold sortChecked
  split
  · exact Nat.le_trans (isSorted_cost l) (calc
      l.length ≤ l.length * (Nat.log2 l.length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      _ ≤ 5 * l.length * (Nat.log2 l.length + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by omega))
  · have h1 := isSorted_cost (lt := lt) l
    have h2 : (sort lt l).2 ≤ 4 * l.length * (Nat.log2 l.length + 1) :=
      mergeSort_cost _ _ (Nat.le_refl _)
    simp only [addCost]
    exact Nat.le_trans (Nat.add_le_add h1 h2)
      (add_mul_le_succ_mul (by omega : 1 ≤ Nat.log2 l.length + 1) 4)

/-- The sortedness check plus merge sort is N log N. -/
theorem sortChecked_nlogN (S : StrictWeakOrder lt) :
    NLogN (fun l : List α => l.length) (fun l => (sortChecked lt l).2) :=
  ⟨5, sortChecked_cost S⟩

/-- The sortedness check alone is linear. -/
theorem isSorted_linear : Linear (fun l : List α => l.length) (fun l => (isSorted lt l).2) := by
  refine ⟨1, fun l => ?_⟩
  show (isSorted lt l).2 ≤ 1 * l.length + 1
  exact Nat.le_trans (isSorted_cost l) (by omega)

/-! ### Erasing all but the first of consecutive equivalent elements -/

/-- Account the two comparisons of an equivalence test without emitting. -/
def dedupSkip (r : WithCost (List α)) : WithCost (List α) := (r.1, r.2 + 2)

/-- Output `a` after an equivalence test (two comparisons). -/
def dedupStep (a : α) (r : WithCost (List α)) : WithCost (List α) := (a :: r.1, r.2 + 2)

/-- Erase all but the first element from each group of consecutive
equivalent elements, keeping the candidate head `a` ([flat.set.cons]/1,
[flat.set.defn] `insert`). -/
def dedupKeep (lt : α → α → Bool) (a : α) : List α → WithCost (List α)
  | [] => ([a], 0)
  | b :: l =>
    if Equiv.decide lt a b then dedupSkip (dedupKeep lt a l) else dedupStep a (dedupKeep lt b l)

/-- Erase all but the first element from each group of consecutive
equivalent elements. -/
def dedup (lt : α → α → Bool) : List α → WithCost (List α)
  | [] => ([], 0)
  | a :: l => dedupKeep lt a l

theorem dedupKeep_sub {x : α} : ∀ (l : List α) (a : α), x ∈ (dedupKeep lt a l).1 → x = a ∨ x ∈ l := by
  intro l
  induction l with
  | nil => intro a h; exact Or.inl (List.mem_singleton.1 h)
  | cons b l ih =>
    intro a h
    rw [dedupKeep] at h
    by_cases hab : Equiv lt a b
    · rw [Equiv.decide_eq_true_iff.2 hab, ite_eq_left rfl, dedupSkip] at h
      rcases ih a h with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons.2 (Or.inr hx))
    · rw [ite_eq_right (fun e => hab (Equiv.decide_eq_true_iff.1 e)), dedupStep] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl rfl
      · rcases ih b h with rfl | hx
        · exact Or.inr (List.mem_cons.2 (Or.inl rfl))
        · exact Or.inr (List.mem_cons.2 (Or.inr hx))

theorem dedup_sub {x : α} : ∀ l, x ∈ (dedup lt l).1 → x ∈ l := by
  intro l
  induction l with
  | nil => intro h; exact absurd h (by simp [dedup])
  | cons a l ih =>
    intro h
    simp only [dedup] at h
    rcases dedupKeep_sub (lt := lt) l a h with rfl | h
    · exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inr h)

theorem dedupKeep_sorted (S : StrictWeakOrder lt) : ∀ (l : List α) (a : α), SortedLe lt (a :: l) →
    SortedLt lt (dedupKeep lt a l).1 := by
  intro l
  induction l with
  | nil => intro a _; exact SortedLt.singleton a
  | cons b l ih =>
    intro a hs
    obtain ⟨hallA, hsA⟩ := SortedLe.cons_iff.1 hs
    obtain ⟨hallB, hsB⟩ := SortedLe.cons_iff.1 hsA
    rw [dedupKeep]
    by_cases hab : Equiv lt a b
    · rw [Equiv.decide_eq_true_iff.2 hab, ite_eq_left rfl]
      exact ih a (SortedLe.cons (fun x hx => hallA x (List.mem_cons.2 (Or.inr hx))) hsB)
    · rw [ite_eq_right (fun e => hab (Equiv.decide_eq_true_iff.1 e)), dedupStep]
      have hab' : lt a b = true := by
        cases h : lt a b with
        | true => rfl
        | false => exact absurd ⟨h, hallA b (List.mem_cons_self ..)⟩ hab
      show SortedLt lt (a :: (dedupKeep lt b l).1)
      refine SortedLt.cons (fun x hx => ?_) (ih b (SortedLe.cons hallB hsB))
      rcases dedupKeep_sub (lt := lt) l b hx with rfl | hx
      · exact hab'
      · have hxb : lt x b = false := hallB x hx
        cases hbx' : lt b x with
        | true => exact S.trans hab' hbx'
        | false => exact S.lt_of_lt_equiv hab' ⟨hbx', hxb⟩

theorem dedup_sorted (S : StrictWeakOrder lt) : ∀ l, SortedLe lt l → SortedLt lt (dedup lt l).1 := by
  intro l
  induction l with
  | nil => intro _; show SortedLt lt ([] : List α); exact SortedLt.nil
  | cons a l _ => intro hs; exact dedupKeep_sorted S l a hs

/-- Every element of the input is equivalent to an element of the output:
exactly one element of each group of consecutive equivalent elements is
kept. -/
theorem dedupKeep_cover (S : StrictWeakOrder lt) : ∀ (l : List α) (a x : α), x ∈ a :: l →
    ∃ y, y ∈ (dedupKeep lt a l).1 ∧ Equiv lt x y := by
  intro l
  induction l with
  | nil =>
    intro a x hx
    cases List.mem_singleton.1 hx
    exact ⟨a, List.mem_singleton.2 rfl, S.equiv_refl a⟩
  | cons b l ih =>
    intro a x hx
    rw [dedupKeep]
    by_cases hab : Equiv lt a b
    · rw [Equiv.decide_eq_true_iff.2 hab, ite_eq_left rfl, dedupSkip]
      rcases List.mem_cons.1 hx with e1 | hx
      · rw [e1]; exact ih a a (List.mem_cons.2 (Or.inl rfl))
      · rcases List.mem_cons.1 hx with e2 | hx
        · rw [e2]
          obtain ⟨y, hy, hxy⟩ := ih a a (List.mem_cons.2 (Or.inl rfl))
          exact ⟨y, hy, S.equiv_trans (Equiv.symm hab) hxy⟩
        · exact ih a x (List.mem_cons.2 (Or.inr hx))
    · rw [ite_eq_right (fun e => hab (Equiv.decide_eq_true_iff.1 e)), dedupStep]
      rcases List.mem_cons.1 hx with e1 | hx
      · rw [e1]
        show ∃ y, y ∈ a :: (dedupKeep lt b l).1 ∧ Equiv lt a y
        exact ⟨a, List.mem_cons.2 (Or.inl rfl), S.equiv_refl a⟩
      · rcases List.mem_cons.1 hx with e2 | hx
        · rw [e2]
          obtain ⟨y, hy, hxy⟩ := ih b b (List.mem_cons.2 (Or.inl rfl))
          exact ⟨y, List.mem_cons.2 (Or.inr hy), hxy⟩
        · obtain ⟨y, hy, hxy⟩ := ih b x (List.mem_cons.2 (Or.inr hx))
          exact ⟨y, List.mem_cons.2 (Or.inr hy), hxy⟩


theorem dedup_cover (S : StrictWeakOrder lt) : ∀ l x, x ∈ l → ∃ y, y ∈ (dedup lt l).1 ∧ Equiv lt x y := by
  intro l
  induction l with
  | nil => intro x hx; exact absurd hx (by simp)
  | cons a l _ => intro x hx; exact dedupKeep_cover S l a x hx

theorem dedupKeep_cost : ∀ (l : List α) (a : α), (dedupKeep lt a l).2 ≤ 2 * l.length := by
  intro l
  induction l with
  | nil => intro a; simp [dedupKeep]
  | cons b l ih =>
    intro a
    simp only [dedupKeep, List.length_cons]
    by_cases hab : Equiv.decide lt a b
    · rw [ite_eq_left hab, dedupSkip]; have := ih a; omega
    · rw [ite_eq_right hab, dedupStep]; have := ih b; omega

/-- Deduplication never increases the length: at most one element is kept per
input element. -/
theorem dedupKeep_length : ∀ (l : List α) (a : α), (dedupKeep lt a l).1.length ≤ l.length + 1 := by
  intro l
  induction l with
  | nil => intro a; simp [dedupKeep]
  | cons b l ih =>
    intro a
    unfold dedupKeep
    split
    · rw [dedupSkip]; exact Nat.le_trans (ih a) (Nat.le_succ _)
    · rw [dedupStep]; simpa using ih b

/-- The size after `insert(sorted_unique_t, first, last)` is at most the
number of pre-existing plus new elements. -/
theorem dedup_length_le : ∀ l, (dedup lt l).1.length ≤ l.length := by
  intro l
  induction l with
  | nil => simp [dedup]
  | cons a l _ => exact Nat.le_trans (dedupKeep_length l a) (by simp)

theorem dedup_cost : ∀ l, (dedup lt l).2 ≤ 2 * l.length := by
  intro l
  induction l with
  | nil => simp [dedup]
  | cons a l _ =>
    simp only [dedup, List.length_cons]
    exact Nat.le_trans (dedupKeep_cost (lt := lt) l a) (by omega)

/-! ### Erase if -/

/-- Output `a` and account one predicate application. -/
def keepStep (a : α) (r : WithCost (List α)) : WithCost (List α) := (a :: r.1, r.2 + 1)

/-- Erase all elements `e` of `l` for which `pred e` is `true`
(`erase_if`, [flat.set.erasure]/2); exactly one application of `pred` per
element. -/
def eraseIf (pred : α → Bool) : List α → WithCost (List α)
  | [] => ([], 0)
  | a :: l => if pred a then stepCost 1 (eraseIf pred l) else keepStep a (eraseIf pred l)

theorem eraseIf_cost_exact : ∀ l, (eraseIf pred l).2 = l.length := by
  intro l
  induction l with
  | nil => simp [eraseIf]
  | cons a l ih =>
    simp only [eraseIf, List.length_cons]
    split <;> simp only [stepCost, keepStep, ih] <;> omega

theorem eraseIf_cost : Exact (fun l : List α => l.length) (fun l => (eraseIf pred l).2) :=
  eraseIf_cost_exact

theorem eraseIf_mem {x : α} : ∀ l, x ∈ (eraseIf pred l).1 ↔ x ∈ l ∧ pred x = false := by
  intro l
  induction l with
  | nil => simp [eraseIf]
  | cons a l ih =>
    rw [eraseIf]
    cases h : pred a with
    | true =>
      rw [ite_eq_left rfl, stepCost, ih]
      constructor
      · intro hx; exact ⟨List.mem_cons.2 (Or.inr hx.1), hx.2⟩
      · rintro ⟨hx, hx2⟩
        cases List.mem_cons.1 hx with
        | inl e => rw [← e] at h; rw [hx2] at h; exact absurd h (by simp)
        | inr hx => exact ⟨hx, hx2⟩
    | false =>
      rw [ite_eq_right (fun e => Bool.noConfusion e), keepStep]
      show x ∈ a :: (eraseIf pred l).1 ↔ x ∈ a :: l ∧ pred x = false
      constructor
      · intro hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨List.mem_cons.2 (Or.inl rfl), h⟩
        · exact ⟨List.mem_cons.2 (Or.inr (ih.1 hx).1), (ih.1 hx).2⟩
      · rintro ⟨hx, hx2⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons.2 (Or.inl rfl)
        · exact List.mem_cons.2 (Or.inr (ih.2 ⟨hx, hx2⟩))

/-- Erasing preserves sortedness. -/
theorem eraseIf_sortedLe : ∀ l, SortedLe lt l → SortedLe lt (eraseIf pred l).1 := by
  intro l
  induction l with
  | nil => intro _; exact SortedLe.nil
  | cons a l ih =>
    intro h
    obtain ⟨hall, hs⟩ := SortedLe.cons_iff.1 h
    rw [eraseIf]
    cases hp : pred a with
    | true => rw [ite_eq_left rfl]; exact ih hs
    | false =>
      rw [ite_eq_right (fun e => Bool.noConfusion e), keepStep]
      show SortedLe lt (a :: (eraseIf pred l).1)
      exact SortedLe.cons (fun x hx => hall x ((eraseIf_mem l).1 hx).1) (ih hs)

theorem eraseIf_sortedLt : ∀ l, SortedLt lt l → SortedLt lt (eraseIf pred l).1 := by
  intro l
  induction l with
  | nil => intro _; exact SortedLt.nil
  | cons a l ih =>
    intro h
    obtain ⟨hall, hs⟩ := SortedLt.cons_iff.1 h
    rw [eraseIf]
    cases hp : pred a with
    | true => rw [ite_eq_left rfl]; exact ih hs
    | false =>
      rw [ite_eq_right (fun e => Bool.noConfusion e), keepStep]
      show SortedLt lt (a :: (eraseIf pred l).1)
      exact SortedLt.cons (fun x hx => hall x ((eraseIf_mem l).1 hx).1) (ih hs)


/-! ### Insertion at a position -/

/-- Insert `x` at offset `k` ([flat.multiset.modifiers] `emplace`: "inserts
`t` as if by `c.insert(it, std::move(t))`"). -/
def insertAt (x : α) : Nat → List α → List α
  | 0, l => x :: l
  | _ + 1, [] => [x]
  | k + 1, a :: l => a :: insertAt x k l

/-- The inserted element is found at the insertion position. -/
theorem insertAt_getElem? (x : α) : ∀ (k : Nat) (l : List α), k ≤ l.length →
    (insertAt x k l)[k]? = some x := by
  intro k
  induction k with
  | zero => intro l _; cases l <;> simp [insertAt]
  | succ k ih =>
    intro l hk
    cases l with
    | nil => simp [insertAt] at hk ⊢
    | cons a l =>
      have : k ≤ l.length := Nat.le_of_succ_le_succ hk
      simp only [insertAt, List.getElem?_cons_succ]
      exact ih l this

theorem insertAt_length (x : α) : ∀ (k : Nat) (l : List α), (insertAt x k l).length = l.length + 1 := by
  intro k
  induction k with
  | zero => intro l; simp [insertAt]
  | succ k ih =>
    intro l
    cases l with
    | nil => simp [insertAt]
    | cons a l => simp only [insertAt, List.length_cons, ih]

theorem insertAt_mem {x y : α} : ∀ (k : Nat) (l : List α), y ∈ insertAt x k l ↔ y = x ∨ y ∈ l := by
  intro k
  induction k with
  | zero => intro l; simp [insertAt]
  | succ k ih =>
    intro l
    cases l with
    | nil => simp [insertAt]
    | cons a l =>
      simp only [insertAt, ih, List.mem_cons]
      constructor
      · rintro (e | e | h)
        · rw [← e]; exact Or.inr (Or.inl rfl)
        · rw [← e]; exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (e | e | h)
        · rw [← e]; exact Or.inr (Or.inl rfl)
        · rw [← e]; exact Or.inl rfl
        · exact Or.inr (Or.inr h)

/-- Inserting `x` at offset `k` keeps a sorted list sorted when `x` is not
less than the prefix `l[0..k)` and less than the suffix `l[k..)`. -/
theorem insertAt_sortedLe (S : StrictWeakOrder lt) {l : List α} (hs : SortedLe lt l) {k : Nat}
    (hk : k ≤ l.length) {x : α}
    (h1 : ∀ i (hi : i < k), lt x l[i] = false)
    (h2 : ∀ i (hi : k ≤ i) (hi' : i < l.length), lt x l[i] = true) :
    SortedLe lt (insertAt x k l) := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => exact SortedLe.singleton x
    | succ k => exact SortedLe.singleton x
  | cons a l ih =>
    obtain ⟨hall, hsl⟩ := SortedLe.cons_iff.1 hs
    cases k with
    | zero =>
      show SortedLe lt (x :: a :: l)
      refine SortedLe.cons (fun y hy => ?_) hs
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hy
      exact S.asymm (h2 i (Nat.zero_le _) hi')
    | succ k =>
      have hk' : k ≤ l.length := Nat.le_of_succ_le_succ hk
      refine SortedLe.cons (fun y hy => ?_) (ih hsl hk'
        (fun i hi => h1 (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi hi' => h2 (i + 1) (Nat.succ_le_succ hi) (Nat.succ_lt_succ hi')))
      rcases (insertAt_mem k l).1 hy with rfl | hy
      · exact h1 0 (Nat.succ_pos _)
      · exact hall y hy

/-- The strict variant for sorted, unique lists: every element before the
insertion point is less than `x`. -/
theorem insertAt_sortedLt {l : List α} (hs : SortedLt lt l) {k : Nat} (hk : k ≤ l.length) {x : α}
    (h1 : ∀ i (hi : i < k), lt l[i] x = true)
    (h2 : ∀ i (hi : k ≤ i) (hi' : i < l.length), lt x l[i] = true) :
    SortedLt lt (insertAt x k l) := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => exact SortedLt.singleton x
    | succ k => exact SortedLt.singleton x
  | cons a l ih =>
    obtain ⟨hall, hsl⟩ := SortedLt.cons_iff.1 hs
    cases k with
    | zero =>
      show SortedLt lt (x :: a :: l)
      refine SortedLt.cons (fun y hy => ?_) hs
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hy
      exact h2 i (Nat.zero_le _) hi'
    | succ k =>
      have hk' : k ≤ l.length := Nat.le_of_succ_le_succ hk
      refine SortedLt.cons (fun y hy => ?_) (ih hsl hk'
        (fun i hi => h1 (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi hi' => h2 (i + 1) (Nat.succ_le_succ hi) (Nat.succ_lt_succ hi')))
      rcases (insertAt_mem k l).1 hy with rfl | hy
      · exact h1 0 (Nat.succ_pos _)
      · exact hall y hy

/-! ### Binary search -/

/-- First index `i` in `[lo, hi)` for which `p i` holds (`hi` if none), by
binary search with fuel `f`. Correct when `hi - lo ≤ 2 ^ f` and `p` is
monotone on `[lo, hi)`. -/
def firstTrue (p : Nat → Bool) : Nat → Nat → Nat → WithCost Nat
  | 0, lo, hi => (lo, 0)
  | f + 1, lo, hi =>
    if lo ≥ hi then (lo, 0)
    else
      if p (lo + (hi - lo) / 2) then firstTrue p f lo (lo + (hi - lo) / 2)
      else stepCost 1 (firstTrue p f (lo + (hi - lo) / 2 + 1) hi)

/-- The result of the binary search lies in `[lo, hi]`, unconditionally. -/
theorem firstTrue_bounds (p : Nat → Bool) : ∀ f lo hi, lo ≤ hi →
    lo ≤ (firstTrue p f lo hi).1 ∧ (firstTrue p f lo hi).1 ≤ hi := by
  intro f
  induction f with
  | zero => intro lo hi hlo; exact ⟨Nat.le_refl lo, hlo⟩
  | succ f ih =>
    intro lo hi hlo
    unfold firstTrue
    split
    · exact ⟨Nat.le_refl lo, hlo⟩
    · have hlo' : lo ≤ lo + (hi - lo) / 2 := Nat.le_add_right lo _
      have hhi : lo + (hi - lo) / 2 ≤ hi := by omega
      split
      · exact ⟨(ih lo _ hlo').1, Nat.le_trans (ih lo _ hlo').2 hhi⟩
      · have h := ih (lo + (hi - lo) / 2 + 1) hi (by omega)
        rw [stepCost]
        have hlo2 : lo ≤ lo + (hi - lo) / 2 + 1 := Nat.le_succ_of_le hlo'
        exact ⟨Nat.le_trans hlo2 h.1, h.2⟩

theorem firstTrue_cost (p : Nat → Bool) (f : Nat) : ∀ lo hi, (firstTrue p f lo hi).2 ≤ f := by
  induction f with
  | zero => intro lo hi; simp [firstTrue]
  | succ f ih =>
    intro lo hi
    rw [firstTrue]
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.le_succ_of_le (ih _ _)
      · show (stepCost 1 (firstTrue p f (lo + (hi - lo) / 2 + 1) hi)).2 ≤ f + 1
        rw [Nat.add_comm f 1]
        exact Nat.add_le_add_left (ih _ _) 1

/-- Specification of binary search for the first index satisfying `p`: the
returned index `r` satisfies `lo ≤ r ≤ hi`, `p` fails on `[lo, r)` and holds
on `[r, hi)`. -/
structure SearchSpec (p : Nat → Bool) (lo hi r : Nat) : Prop where
    lo_le : lo ≤ r
    le_hi : r ≤ hi
    left : ∀ i, lo ≤ i → i < r → p i = false
    right : ∀ i, r ≤ i → i < hi → p i = true

theorem firstTrue_spec (p : Nat → Bool) (f : Nat)
    (hmono : ∀ i j, lo ≤ i → i ≤ j → j < hi → p i = true → p j = true) :
    ∀ lo' hi', hi' - lo' < 2 ^ f → lo' ≤ hi' → lo' ≥ lo → hi' ≤ hi →
      SearchSpec p lo' hi' (firstTrue p f lo' hi').1 := by
  induction f with
  | zero =>
    intro lo' hi' h hle hlo hhi
    have heq : lo' = hi' := by omega
    rw [← heq]
    show SearchSpec p lo' lo' lo'
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun i hge hlt => absurd hlt (by omega),
      fun i hi _ => absurd hi (by omega)⟩
  | succ f ih =>
    intro lo' hi' h hle hlo hhi
    have h2 : 2 ^ (f + 1) = 2 ^ f * 2 := Nat.pow_succ 2 f
    rw [h2] at h
    rw [firstTrue]
    split
    · next hge =>
      have heq : lo' = hi' := Nat.le_antisymm hle hge
      rw [← heq]
      show SearchSpec p lo' lo' lo'
      exact ⟨Nat.le_refl _, Nat.le_refl _, fun i hge hlt => absurd hlt (by omega),
        fun i hi _ => absurd hi (by omega)⟩
    · next hlt =>
      obtain ⟨d, hd⟩ : ∃ d, hi' - lo' = d := ⟨_, rfl⟩
      rw [hd] at h
      have hdm : 2 * (d / 2) + d % 2 = d := Nat.div_add_mod d 2
      have hmod : d % 2 < 2 := Nat.mod_lt _ (by omega)
      have hleft : lo' + d / 2 - lo' < 2 ^ f := by omega
      have hdiv : lo' + d - (lo' + d / 2 + 1) < 2 ^ f := by omega
      have hmid : lo' + d / 2 < lo' + d := by omega
      have e1 : (hi' - lo') / 2 = d / 2 := by rw [hd]
      have e2 : hi' = lo' + d := by omega
      rw [e1, e2]
      split
      · next hm =>
        have hspec := ih lo' (lo' + d / 2) hleft (by omega) hlo (by omega)
        refine ⟨hspec.lo_le, Nat.le_trans hspec.le_hi (by omega), hspec.left, fun i hge hlt' => ?_⟩
        rcases Nat.lt_or_ge i (lo' + d / 2) with hlt'' | hge'
        · exact hspec.right i hge hlt''
        · exact hmono (lo' + d / 2) i (Nat.le_trans hlo (by omega)) (by omega)
            (Nat.lt_of_lt_of_le hlt' (by rw [← e2]; exact hhi)) hm
      · next hm =>
        have hmf : p (lo' + d / 2) = false := by
          cases h : p (lo' + d / 2) with
          | true => exact absurd h hm
          | false => rfl
        have hspec := ih (lo' + d / 2 + 1) (lo' + d) hdiv (by omega) (by omega) (by omega)
        show SearchSpec p lo' (lo' + d) (firstTrue p f (lo' + d / 2 + 1) (lo' + d)).1
        refine ⟨Nat.le_trans (by omega) hspec.lo_le, hspec.le_hi, fun i hlo' hlt' => ?_, hspec.right⟩
        rcases Nat.lt_or_ge i (lo' + d / 2 + 1) with hlt'' | hge'
        · cases hpi : p i with
          | true =>
            have hp : p (lo' + d / 2) = true :=
              hmono i (lo' + d / 2) (Nat.le_trans hlo hlo') (by omega) (by omega) hpi
            rw [hmf] at hp
            exact absurd hp (by simp)
          | false => rfl
        · exact hspec.left i hge' hlt'

/-! ### Bounds and lookup in a sorted list -/

/-- Lower-bound probe: `l[i]` is not less than `x` (indices out of range
count as such). -/
def probeLower (lt : α → α → Bool) (l : List α) (x : α) (i : Nat) : Bool :=
  match l[i]? with
  | some a => !(lt a x)
  | none => true

/-- Upper-bound probe: `x < l[i]` (indices out of range do not count). -/
def probeUpper (lt : α → α → Bool) (l : List α) (x : α) (i : Nat) : Bool :=
  match l[i]? with
  | some a => lt x a
  | none => false

theorem probeLower_in_range {l : List α} {x : α} {i : Nat} (h : i < l.length) :
    probeLower lt l x i = !(lt l[i] x) := by
  rw [probeLower, List.getElem?_eq_some_iff.2 ⟨h, rfl⟩]

theorem probeUpper_in_range {l : List α} {x : α} {i : Nat} (h : i < l.length) :
    probeUpper lt l x i = lt x l[i] := by
  rw [probeUpper, List.getElem?_eq_some_iff.2 ⟨h, rfl⟩]

/-- Monotonicity of the lower-bound probe on a sorted list. -/
theorem probeLower_mono (S : StrictWeakOrder lt) {l : List α} (hs : SortedLe lt l) (x : α) :
    ∀ i j, i ≤ j → j < l.length → probeLower lt l x i = true → probeLower lt l x j = true := by
  intro i j hij hj hi
  by_cases hi' : i < l.length
  · rw [probeLower_in_range hi'] at hi
    rw [probeLower_in_range hj]
    rcases Nat.eq_or_lt_of_le hij with he | hlt''
    · subst he
      exact hi
    · have h1 : lt l[i] x = false := by simpa using hi
      cases hx : lt l[j] x with
      | true =>
        have hlt : lt l[j] l[i] = true := by
          cases hxi : lt x l[i] with
          | true => exact S.trans hx hxi
          | false => exact S.lt_of_lt_equiv hx ⟨hxi, h1⟩
        rw [hs i j hi' hj hlt''] at hlt
        exact absurd hlt (by simp)
      | false => simp [hx]
  · rw [probeLower, List.getElem?_eq_none_iff.2 (by omega : l.length ≤ j)]

/-- Monotonicity of the upper-bound probe on a sorted list. -/
theorem probeUpper_mono (S : StrictWeakOrder lt) {l : List α} (hs : SortedLe lt l) (x : α) :
    ∀ i j, i ≤ j → j < l.length → probeUpper lt l x i = true → probeUpper lt l x j = true := by
  intro i j hij hj hi
  by_cases hi' : i < l.length
  · rw [probeUpper_in_range hi'] at hi
    rw [probeUpper_in_range hj]
    rcases Nat.eq_or_lt_of_le hij with he | hlt''
    · subst he
      exact hi
    · cases hx : lt x l[j] with
      | true => rfl
      | false =>
        exfalso
        have hji : lt l[j] l[i] = false := hs i j hi' hj hlt''
        cases hxi : lt l[j] x with
        | true =>
          have hlt : lt l[j] l[i] = true := S.trans hxi hi
          rw [hji] at hlt
          exact absurd hlt (by simp)
        | false =>
          have hlt : lt l[j] l[i] = true := S.lt_of_equiv_lt ⟨hxi, hx⟩ hi
          rw [hji] at hlt
          exact absurd hlt (by simp)
  · have hnone : l.length ≤ i := by omega
    rw [probeUpper, List.getElem?_eq_none_iff.2 hnone] at hi
    exact absurd hi (by simp)


/-- Enough fuel for binary search over `n` elements. -/
theorem fuel_enough (n : Nat) : n - 0 < 2 ^ (Nat.log2 n + 1) :=
  Nat.lt_log2_self

/-- Lower bound: the first index `i` with `l[i]` not less than `x`
([associative.reqmts] `lower_bound`). Logarithmic number of comparisons. -/
def lowerBound (lt : α → α → Bool) (l : List α) (x : α) : WithCost Nat :=
  firstTrue (probeLower lt l x) (Nat.log2 l.length + 1) 0 l.length

/-- Upper bound: the first index `i` with `x < l[i]` ([associative.reqmts]
`upper_bound`). -/
def upperBound (lt : α → α → Bool) (l : List α) (x : α) : WithCost Nat :=
  firstTrue (probeUpper lt l x) (Nat.log2 l.length + 1) 0 l.length

/-- Specification of `lower_bound`: every element before the bound is less
than `x`, every element from the bound on is not less than `x`. -/
theorem lowerBound_spec (S : StrictWeakOrder lt) {l : List α} (hs : SortedLe lt l) (x : α) :
    (lowerBound lt l x).1 ≤ l.length ∧
      (∀ i (hi : i < (lowerBound lt l x).1) (hi' : i < l.length), lt l[i] x = true) ∧
      (∀ i (hi₁ : (lowerBound lt l x).1 ≤ i) (hi : i < l.length), lt l[i] x = false) := by
  have h := firstTrue_spec (probeLower lt l x) _ (fun i j _ hij hj hi => probeLower_mono S hs x i j hij hj hi)
    0 l.length (fuel_enough l.length) (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _)
  have hl : (lowerBound lt l x).1 ≤ l.length := h.le_hi
  refine ⟨hl, fun i hi _ => ?_, fun i hi₁ hi => ?_⟩
  · have h1 := h.left i (Nat.zero_le _) hi
    rw [probeLower_in_range (Nat.lt_of_lt_of_le hi hl)] at h1
    simpa using h1
  · have h1 := h.right i hi₁ hi
    rw [probeLower_in_range hi] at h1
    simpa using h1

/-- Specification of `upper_bound`: no element before the bound is greater
than `x`, every element from the bound on is greater than `x`. -/
theorem upperBound_spec (S : StrictWeakOrder lt) {l : List α} (hs : SortedLe lt l) (x : α) :
    (upperBound lt l x).1 ≤ l.length ∧
      (∀ i (hi : i < (upperBound lt l x).1) (hi' : i < l.length), lt x l[i] = false) ∧
      (∀ i (hi₁ : (upperBound lt l x).1 ≤ i) (hi : i < l.length), lt x l[i] = true) := by
  have h := firstTrue_spec (probeUpper lt l x) _ (fun i j _ hij hj hi => probeUpper_mono S hs x i j hij hj hi)
    0 l.length (fuel_enough l.length) (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _)
  have hu : (upperBound lt l x).1 ≤ l.length := h.le_hi
  refine ⟨hu, fun i hi _ => ?_, fun i hi₁ hi => ?_⟩
  · have h1 := h.left i (Nat.zero_le _) hi
    rw [probeUpper_in_range (Nat.lt_of_lt_of_le hi hu)] at h1
    simpa using h1
  · have h1 := h.right i hi₁ hi
    rw [probeUpper_in_range hi] at h1
    simpa using h1

theorem lowerBound_cost (l : List α) (x : α) : (lowerBound lt l x).2 ≤ Nat.log2 l.length + 1 :=
  firstTrue_cost _ _ _ _

theorem upperBound_cost (l : List α) (x : α) : (upperBound lt l x).2 ≤ Nat.log2 l.length + 1 :=
  firstTrue_cost _ _ _ _

/-- Binary search is logarithmic. -/
theorem lowerBound_logN (x : α) :
    LogN (fun l : List α => l.length) (fun l => (lowerBound lt l x).2) := by
  refine ⟨1, fun l => ?_⟩
  simpa using lowerBound_cost (lt := lt) l x

/-- Lower bound precedes upper bound on a sorted list. -/
theorem lowerBound_le_upperBound (S : StrictWeakOrder lt) {l : List α} (hs : SortedLe lt l) (x : α) :
    (lowerBound lt l x).1 ≤ (upperBound lt l x).1 := by
  obtain ⟨hl1, hl2, hl3⟩ := lowerBound_spec S hs x
  obtain ⟨hu1, hu2, hu3⟩ := upperBound_spec S hs x
  rcases Nat.lt_or_ge (upperBound lt l x).1 (lowerBound lt l x).1 with h | h
  · exfalso
    have hlen : (upperBound lt l x).1 < l.length := Nat.lt_of_lt_of_le h hl1
    have hxa : lt x l[(upperBound lt l x).1] = true := hu3 _ (Nat.le_refl _) hlen
    have hax : lt l[(upperBound lt l x).1] x = true := hl2 _ h hlen
    rw [S.asymm hxa] at hax
    exact absurd hax (by simp)
  · exact h

/-- The range `[lower_bound, upper_bound)` is nonempty exactly when some
element is equivalent to `x`. -/
theorem equiv_iff_bounds (S : StrictWeakOrder lt) {l : List α} (hs : SortedLe lt l) (x : α) :
    (lowerBound lt l x).1 < (upperBound lt l x).1 ↔ ∃ i, ∃ (_ : i < l.length), Equiv lt l[i] x := by
  obtain ⟨hl1, hl2, hl3⟩ := lowerBound_spec S hs x
  obtain ⟨hu1, hu2, hu3⟩ := upperBound_spec S hs x
  constructor
  · intro h
    have hlen : (lowerBound lt l x).1 < l.length := Nat.lt_of_lt_of_le h hu1
    exact ⟨(lowerBound lt l x).1, hlen, hl3 _ (Nat.le_refl _) hlen,
      hu2 _ h (Nat.lt_of_lt_of_le h hu1)⟩
  · rintro ⟨i, hi, hix⟩
    have hge : (lowerBound lt l x).1 ≤ i := by
      rcases Nat.lt_or_ge i (lowerBound lt l x).1 with h | h
      · exfalso
        have hlt : lt l[i] x = true := hl2 i h hi
        exact absurd (hlt.symm.trans hix.1) (by simp)
      · exact h
    have hlt : i < (upperBound lt l x).1 := by
      rcases Nat.lt_or_ge i (upperBound lt l x).1 with h | h
      · exact h
      · exfalso
        have hlx : lt x l[i] = true := hu3 i h hi
        exact absurd (hlx.symm.trans hix.2) (by simp)
    exact Nat.lt_of_le_of_lt hge hlt

/-- When an element equivalent to `x` is present, it is found at the lower
bound. -/
theorem lowerBound_elem (S : StrictWeakOrder lt) {l : List α} (hs : SortedLe lt l) {x : α}
    (h : ∃ i, ∃ (_ : i < l.length), Equiv lt l[i] x) :
    (lowerBound lt l x).1 < l.length ∧
      ∀ hi : (lowerBound lt l x).1 < l.length,
        Equiv lt (l.get ⟨(lowerBound lt l x).1, hi⟩) x := by
  obtain ⟨hl1, hl2, hl3⟩ := lowerBound_spec S hs x
  obtain ⟨hu1, hu2, hu3⟩ := upperBound_spec S hs x
  have hne : (lowerBound lt l x).1 < (upperBound lt l x).1 := (equiv_iff_bounds S hs x).2 h
  have hlen : (lowerBound lt l x).1 < l.length := Nat.lt_of_lt_of_le hne hu1
  refine ⟨hlen, fun hi => ?_⟩
  exact ⟨hl3 _ (Nat.le_refl _) hlen, hu2 _ hne (Nat.lt_of_lt_of_le hne hu1)⟩

end Algorithms



