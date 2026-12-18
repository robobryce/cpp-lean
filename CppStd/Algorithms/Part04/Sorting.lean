import CppStd.Algorithms.Part04.Common

/-!
# [alg.sorting] Sorting and [alg.sorting.general] General

The preamble of the sorting clauses: the `Compare` function object type, the
default `operator<`, strict weak orderings, and the definitions of a sequence
being sorted with respect to a comparator (and projection), or partitioned
with respect to a predicate.
-/

namespace CppStd.Algorithms.Part04

/-- [alg.sorting.general]/1: `Compare` is a function object type named
`BinaryPredicate` ([algorithms.requirements]); `comp a b` is `true` iff `a` is
less than `b`. -/
abbrev Compare (α : Type) := α → α → Bool

/-- [alg.sorting.general]/1: a projection applied before the comparison
(`identity` as a default). -/
abbrev Projection (α β : Type) := α → β

/-- [alg.sorting.general]/1 (Effects of `Compare`): the return value, when
converted to `bool`, yields `true` if the first argument is less than the
second and `false` otherwise: `comp` decides a strict relation. -/
def CompareDecides (comp : Compare α) : Prop := ∀ a b, comp a b = true ∨ comp a b = false

theorem compareDecides (comp : Compare α) : CompareDecides comp := fun a b => by
  cases h : comp a b with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

/-- [alg.sorting.general]/2: for every algorithm taking `Compare` there is a
version using `operator<` instead: `comp(*i, *j)` defaults to `*i < *j`. -/
def withCompare (lt : α → α → Bool) (comp : Option (Compare α)) : Compare α :=
  comp.getD lt

theorem withCompare_default (lt : α → α → Bool) : withCompare lt none = lt := rfl

theorem withCompare_some (lt : α → α → Bool) (c : Compare α) : withCompare lt (some c) = c := rfl

/-- `equiv(a, b)` is `!comp(a, b) && !comp(b, a)` ([alg.sorting.general]/3). -/
def equiv (comp : Compare α) (a b : α) : Bool := !comp a b && !comp b a

/-- [alg.sorting.general]/3: `comp` induces a **strict weak ordering**: the
relation is irreflexive (strict), `comp` and `equiv` are transitive. -/
structure StrictWeakOrder (comp : Compare α) : Prop where
  /-- Irreflexive: `!comp(x, x)` for all `x`. -/
  irrefl : ∀ x, comp x x = false
  /-- Transitive: `comp(a, b) && comp(b, c)` implies `comp(a, c)`. -/
  trans : ∀ a b c, comp a b = true → comp b c = true → comp a c = true
  /-- Incomparability is transitive: `equiv(a, b) && equiv(b, c)` implies
  `equiv(a, c)`. -/
  equiv_trans : ∀ a b c, equiv comp a b = true → equiv comp b c = true → equiv comp a c = true

/-- [alg.sorting.general]/3 (Mandates): for algorithms other than those in
[alg.binary.search], `comp` shall induce a strict weak ordering on the values. -/
def sortCompareMandate (comp : Compare α) : Requirement :=
  makeMandate (StrictWeakOrder comp)

theorem sortCompareMandate_holds (comp : Compare α) (h : StrictWeakOrder comp) :
    (sortCompareMandate comp).holds := h

/-! ### Consequences noted in [alg.sorting.general]/3 -/

/-- `equiv` is an equivalence relation: reflexivity follows from
irreflexivity of `comp`, symmetry is immediate from the definition, and
transitivity is part of the strict weak ordering requirement. -/
theorem equiv_refl {comp : Compare α} (h : StrictWeakOrder comp) (a : α) :
    equiv comp a a = true := by
  simp only [equiv, h.irrefl a, Bool.not_true, Bool.not_false, Bool.and_true]

theorem equiv_symm (comp : Compare α) (a b : α) : equiv comp a b = equiv comp b a := by
  simp only [equiv, Bool.and_comm]

/-- `equiv` is `true` exactly when neither direction of `comp` holds. -/
theorem equiv_eq {comp : Compare α} {a b : α} (h : equiv comp a b = true) :
    comp a b = false ∧ comp b a = false := by
  simp only [equiv, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h

theorem equiv_of {comp : Compare α} {a b : α} (h1 : comp a b = false) (h2 : comp b a = false) :
    equiv comp a b = true := by simp only [equiv, h1, h2, Bool.not_true, Bool.not_false, Bool.and_true]

/-- `comp(a, b) && equiv(b, c)` implies `comp(a, c)`: the comparison only
depends on the equivalence class of its second argument. -/
theorem comp_left {comp : Compare α} (h : StrictWeakOrder comp) (a b c : α)
    (hab : comp a b = true) (hbc : equiv comp b c = true) : comp a c = true := by
  obtain ⟨hb1, hb2⟩ := equiv_eq hbc
  cases hac : comp a c with
  | true => rfl
  | false =>
    have hca : comp c a = false := by
      cases hr : comp c a with
      | true => rw [h.trans c a b hr hab] at hb2; exact Bool.noConfusion hb2
      | false => rfl
    have heq : equiv comp a c = true := equiv_of hac hca
    have hba : equiv comp b a = true := by
      have h2 := h.equiv_trans a c b heq (equiv_symm comp b c ▸ hbc)
      exact equiv_symm comp a b ▸ h2
    rw [(equiv_eq hba).2] at hab
    exact Bool.noConfusion hab

/-- `equiv(a, b) && comp(b, c)` implies `comp(a, c)`. -/
theorem comp_right {comp : Compare α} (h : StrictWeakOrder comp) (a b c : α)
    (hab : equiv comp a b = true) (hbc : comp b c = true) : comp a c = true := by
  have hba : equiv comp b a = true := equiv_symm comp a b ▸ hab
  cases hac : comp a c with
  | true => rfl
  | false =>
    have hca : comp c a = false := by
      cases hr : comp c a with
      | true =>
        have hcb : comp c b = true := comp_left h c a b hr hab
        have hcc := h.trans c b c hcb hbc
        rw [h.irrefl c] at hcc
        exact Bool.noConfusion hcc
      | false => rfl
    have heq : equiv comp b c = true := h.equiv_trans b a c hba (equiv_of hac hca)
    rw [(equiv_eq heq).1] at hbc
    exact Bool.noConfusion hbc

/-- Exactly one of `comp(a, b)`, `comp(b, a)`, `equiv(a, b)` holds. -/
theorem trichotomy {comp : Compare α} (h : StrictWeakOrder comp) (a b : α) :
    (comp a b = true ∧ comp b a = false) ∨ (comp b a = true ∧ comp a b = false) ∨
      equiv comp a b = true := by
  cases h1 : comp a b with
  | true =>
    have h2 : comp b a = false := by
      cases hr : comp b a with
      | true =>
        have haa := h.trans a b a h1 hr
        rw [h.irrefl a] at haa
        exact Bool.noConfusion haa
      | false => rfl
    exact Or.inl ⟨rfl, h2⟩
  | false =>
    cases h2 : comp b a with
    | true => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | false => exact Or.inr (Or.inr (equiv_of h1 h2))

/-- [alg.sorting.general]/4: a sequence is **sorted with respect to a
comparator `comp` and projection `proj`** if for every iterator `i` into the
sequence and every non-negative `n` such that `i + n` is valid,
`comp(proj(*(i + n)), proj(*i))` is `false`. -/
def SortedWith (comp : Compare β) (proj : α → β) (l : List α) : Prop :=
  ∀ i j : Nat, ∀ hi : i < l.length, ∀ hj : j < l.length, i ≤ j →
    comp (proj (l[j]'hj)) (proj (l[i]'hi)) = false

/-- [alg.sorting.general]/5: sorted with respect to a comparator `comp` is
sorted with respect to `comp` and `identity`. -/
def Sorted (comp : Compare α) (l : List α) : Prop := SortedWith comp (fun x => x) l

theorem SortedWith_eq (comp : Compare α) (l : List α) : Sorted comp l = SortedWith comp id l := rfl

/-- The default comparator `operator<` yields `sorted` in the usual sense. -/
theorem sorted_default (lt : α → α → Bool) (l : List α) :
    Sorted (withCompare lt none) l ↔ SortedWith lt (fun x => x) l := Iff.rfl

/-- Any suffix and any prefix of a sorted sequence is sorted. -/
theorem SortedWith.take {comp : Compare β} {proj : α → β} {l : List α} (h : SortedWith comp proj l) (n : Nat) :
    SortedWith comp proj (l.take n) := by
  intro i j hi hj hij
  have hi' : i < l.length := Nat.lt_of_lt_of_le (List.length_take ▸ hi) (Nat.min_le_right _ _)
  have hj' : j < l.length := Nat.lt_of_lt_of_le (List.length_take ▸ hj) (Nat.min_le_right _ _)
  have e1 : (l.take n)[i]'hi = l[i]'hi' := List.getElem_take
  have e2 : (l.take n)[j]'hj = l[j]'hj' := List.getElem_take
  rw [e1, e2]
  exact h i j hi' hj' hij

theorem SortedWith.drop {comp : Compare β} {proj : α → β} {l : List α} (h : SortedWith comp proj l) (n : Nat) :
    SortedWith comp proj (l.drop n) := by
  intro i j hi hj hij
  simp only [List.length_drop] at hi hj
  have hi' : n + i < l.length := by omega
  have hj' : n + j < l.length := by omega
  simp only [List.getElem_drop, Nat.add_comm n i, Nat.add_comm n j]
  have hi' : i + n < l.length := by omega
  have hj' : j + n < l.length := by omega
  exact h (i + n) (j + n) hi' hj' (Nat.add_le_add hij (Nat.le_refl n))

/-- [alg.sorting.general]/6: a sequence is **partitioned with respect to a
predicate `pred` and projection `proj`** if there exists an `n` such that for
all `i < n`, `pred(proj(*i))` is `true`, and for all `i >= n`,
`pred(proj(*i))` is `false`. -/
def PartitionedWith (pred : β → Bool) (proj : α → β) (l : List α) : Prop :=
  ∃ n : Nat, (∀ i, i < n → ∀ hi : i < l.length, pred (proj (l[i]'hi)) = true) ∧
    (∀ i, n ≤ i → ∀ hi : i < l.length, pred (proj (l[i]'hi)) = false)

/-- Partitioned with respect to `pred` is partitioned with respect to
`pred` and `identity`. -/
def Partitioned (pred : α → Bool) (l : List α) : Prop := PartitionedWith pred (fun x => x) l

/-- The empty sequence is sorted and partitioned. -/
theorem SortedWith.nil (comp : Compare β) (proj : α → β) : SortedWith comp proj [] := by
  intro i j hi _ _; simp at hi

theorem PartitionedWith.nil (pred : β → Bool) (proj : α → β) : PartitionedWith pred proj [] :=
  ⟨0, fun i hi _ => absurd hi (Nat.not_lt_zero i), fun i _ hi => absurd hi (Nat.not_lt_zero i)⟩

end CppStd.Algorithms.Part04
