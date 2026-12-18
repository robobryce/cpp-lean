import CppStd.Core

/-!
# Vocabulary shared by the sorting, binary search, partition, merge, set and
heap algorithms ([alg.sorting], [algorithm.stable])

A range `[first, last)` of elements of type `α` is modelled as a `List α`
(read from `first` to `last`); an iterator into the range is modelled by its
offset from `first`. The comparator `comp` together with the projection `proj`
is modelled by a single strict function `lt : α → α → Bool` standing for
`bool(invoke(comp, invoke(proj, a), invoke(proj, b)))`.
-/

namespace CppStd.Algorithms.Part05

open List

/-! ## Strict weak orders -/

/-- [alg.sorting]/3: `comp` induces a strict weak ordering on values. Stated
for the composite `lt a b = comp (proj a) (proj b)`. -/
structure IsStrictWeakOrder {α : Type} (lt : α → α → Bool) : Prop where
  /-- Irreflexive. -/
  irrefl : ∀ a, lt a a = false
  /-- Transitive. -/
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  /-- Incomparability is transitive: if `a` is equivalent to `b` and `b` to
  `c`, then `a` is equivalent to `c`. -/
  equiv_trans : ∀ a b c, lt a b = false → lt b a = false → lt b c = false → lt c b = false →
    lt a c = false ∧ lt c a = false

variable {α : Type} {lt : α → α → Bool}

/-- Two values are equivalent with respect to `lt`: neither is less. -/
abbrev Equivalent (lt : α → α → Bool) (a b : α) : Prop := lt a b = false ∧ lt b a = false

theorem Equivalent.symm : ∀ {α : Type} {lt : α → α → Bool} {a b : α}, Equivalent lt a b → Equivalent lt b a :=
  fun h => ⟨h.2, h.1⟩

theorem Equivalent.refl (h : ∀ a, lt a a = false) (a : α) : Equivalent lt a a := ⟨h a, h a⟩

/-- `a ≤ b` in the order induced by `lt`: `!(b < a)`. -/
def leOf (lt : α → α → Bool) (a b : α) : Bool := !lt b a

namespace IsStrictWeakOrder

theorem asymm (h : IsStrictWeakOrder lt) {a b : α} (hab : lt a b = true) : lt b a = false := by
  cases hb : lt b a with
  | false => rfl
  | true => exact absurd (h.trans _ _ _ hab hb) (by simp [h.irrefl a])

/-- If `a` is equivalent to `b`, then `a < c` implies `b < c`. -/
theorem equiv_lt_right (h : IsStrictWeakOrder lt) {a b c : α} (hab : Equivalent lt a b)
    (hac : lt a c = true) : lt b c = true := by
  cases hbc : lt b c with
  | true => rfl
  | false =>
    cases hcb : lt c b with
    | false =>
      have := h.equiv_trans _ _ _ hab.1 hab.2 hbc hcb
      exact absurd hac (by simp [this.1])
    | true =>
      have hab' : lt a b = true := h.trans _ _ _ hac hcb
      exact absurd hab' (by simp [hab.1])

/-- The flipped relation `fun a b => lt b a` is a strict weak order too. -/
def flip (lt : α → α → Bool) : α → α → Bool := fun a b => lt b a

theorem flip_strictWeakOrder (h : IsStrictWeakOrder lt) : IsStrictWeakOrder (flip lt) :=
  ⟨fun a => h.irrefl a, fun a b c x y => h.trans _ _ _ y x,
    fun a b c p q r s => ⟨(h.equiv_trans _ _ _ q p s r).2, (h.equiv_trans _ _ _ q p s r).1⟩⟩

/-- If `a` is equivalent to `b`, then `c < a` implies `c < b`. -/
theorem equiv_lt_left (h : IsStrictWeakOrder lt) {a b c : α} (hab : Equivalent lt a b)
    (hca : lt c a = true) : lt c b = true :=
  h.flip_strictWeakOrder.equiv_lt_right (⟨hab.2, hab.1⟩ : Equivalent (flip lt) a b) hca

/-- `a < b` and `c ≤ b` (i.e. `!(b < c)`) imply `a < c`. -/
theorem lt_le_of_lt (h : IsStrictWeakOrder lt) {a b c : α} (hab : lt a b = true)
    (hcb : lt c b = false) : lt a c = true := by
  cases hac : lt a c with
  | true => rfl
  | false =>
    cases hca : lt c a with
    | true => exact absurd (h.trans _ _ _ hca hab) (by simp [hcb])
    | false =>
      have h' : lt c b = true := h.equiv_lt_right (⟨hac, hca⟩ : Equivalent lt a c) hab
      exact absurd h' (by simp [hcb])

/-- `a < b` and `b < c` imply `a < c`. -/
theorem lt_of_lt_le (h : IsStrictWeakOrder lt) {a b c : α} (hab : lt a b = true)
    (hbc : lt b c = true) : lt a c = true := h.trans _ _ _ hab hbc

/-- The induced `le` is transitive. -/
theorem le_trans (h : IsStrictWeakOrder lt) {a b c : α} (hba : lt b a = false)
    (hcb : lt c b = false) : lt c a = false := by
  cases hca : lt c a with
  | false => rfl
  | true => rw [h.lt_le_of_lt hca hba] at hcb; exact absurd hcb (by simp)

/-- The induced `le` is total. -/
theorem le_total (h : IsStrictWeakOrder lt) (a b : α) : leOf lt a b || leOf lt b a := by
  cases hba : lt b a with
  | false => simp [leOf, hba]
  | true =>
    cases hab : lt a b with
    | false => simp [leOf, hab]
    | true => exact absurd (h.trans _ _ _ hab hba) (by simp [h.irrefl a])

theorem le_refl (h : IsStrictWeakOrder lt) (a : α) : leOf lt a a = true := by simp [leOf, h.irrefl a]

/-- If `a` is equivalent to `b`, then `a ≤ c` iff `b ≤ c`. -/
theorem equiv_le_right (h : IsStrictWeakOrder lt) {a b c : α} (hab : Equivalent lt a b) :
    leOf lt a c = leOf lt b c := by
  cases hc : lt c a with
  | false =>
    cases hcb : lt c b with
    | false => simp [leOf, hc, hcb]
    | true =>
      have hab' : Equivalent lt b a := ⟨hab.2, hab.1⟩
      have : lt c a = true := h.equiv_lt_left hab' hcb
      rw [this] at hc; simp at hc
  | true =>
    have : lt c b = true := h.equiv_lt_left hab hc
    simp [leOf, this, hc]

end IsStrictWeakOrder

/-- `(<)` on `Nat` is a strict weak order; this is the `less{}` of the
examples. -/
theorem nat_lt_strictWeakOrder : IsStrictWeakOrder (α := Nat) (fun a b => decide (a < b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; simp
  · intro a b c h1 h2; simp [Nat.lt_trans (of_decide_eq_true h1) (of_decide_eq_true h2)]
  · intro a b c h1 h2 h3 h4
    have hab : a = b := Nat.le_antisymm (Nat.not_lt.mp (of_decide_eq_false h2)) (Nat.not_lt.mp (of_decide_eq_false h1))
    have hbc : b = c := Nat.le_antisymm (Nat.not_lt.mp (of_decide_eq_false h4)) (Nat.not_lt.mp (of_decide_eq_false h3))
    subst hab; subst hbc; simp

/-! ## Sortedness -/

/-- The elements of `l` are sorted with respect to `lt`: for `a` before `b`,
`!(b < a)` holds ([sort]/3 "sorted with respect to comp and proj"). -/
def Sorted (lt : α → α → Bool) (l : List α) : Prop := l.Pairwise (fun a b => lt b a = false)

theorem sorted_nil : Sorted lt [] := List.Pairwise.nil

theorem sorted_cons {a : α} {l : List α} (h : ∀ x ∈ l, lt x a = false) (hl : Sorted lt l) :
    Sorted lt (a :: l) := List.pairwise_cons.mpr ⟨h, hl⟩

theorem sorted_of_pairwise_le {l : List α} (h : l.Pairwise (fun a b => leOf lt a b = true)) :
    Sorted lt l := h.imp fun hb => by simpa [leOf] using hb

theorem pairwise_le_of_sorted {l : List α} (h : Sorted lt l) :
    l.Pairwise (fun a b => leOf lt a b = true) := h.imp fun hb => by simp [leOf, hb]

theorem sorted_of_sorted_lt (h : IsStrictWeakOrder lt) {l : List α}
    (hl : l.Pairwise (fun a b => lt a b = true)) : Sorted lt l :=
  hl.imp fun hab => by rw [h.asymm hab]

/-- Sortedness of an index-based formulation ([alg.binary.search.general]). -/
theorem sorted_iff_getElem (l : List α) :
    Sorted lt l ↔ ∀ i j (_hi : i < l.length) (_hj : j < l.length), i < j → lt l[j] l[i] = false := by
  rw [Sorted, List.pairwise_iff_getElem]

/-- Every pair of elements of a sorted list, earlier ≤ later. -/
theorem sorted_le_of_mem {l : List α} (h : Sorted lt l) {a b : α} (hab : [a, b] <+ l) :
    leOf lt a b = true := by
  have := h.forall_sublist hab
  simp [leOf, this]

/-! ## Stability -/

/-- [algorithm.stable]: the relative order of equivalent elements is
preserved: whenever equivalent elements `a` (before `b`) occur in the input,
`a` occurs before `b` (as a subsequence) in the output. -/
def Stable (lt : α → α → Bool) (input output : List α) : Prop :=
  ∀ a b, [a, b] <+ input → Equivalent lt a b → [a, b] <+ output

theorem stable_refl (lt : α → α → Bool) (l : List α) : Stable lt l l := fun _ _ h _ => h

/-! ## Overloads -/

/-- Namespace of an algorithm overload ([sort] synopsis). -/
inductive Namespace where
  | std
  | ranges
  deriving Repr, DecidableEq, Inhabited

/-- Shape of one overload of an algorithm's synopsis: which namespace, whether
it takes an execution policy (the parallel overloads), whether it takes a
range `R&& r` instead of `(first, last)`, whether it has a `Compare` parameter
and a projection. -/
structure Overload where
  ns : Namespace
  parallel : Bool
  byRange : Bool
  hasComp : Bool
  hasProj : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The defaults of `comp = less{}` and `proj = identity{}` ([sort]/1): the
comparator used by an overload is the given `comp` if it has one, else `less`. -/
def Overload.comp (o : Overload) (less lt : α → α → Bool) : α → α → Bool :=
  if o.hasComp then lt else less

/-- The projection applied by an overload. -/
def Overload.proj (o : Overload) (proj : α → α) (a : α) : α := if o.hasProj then proj a else a

/-- The composite `bool(invoke(comp, invoke(proj, a), invoke(proj, b)))` used
by an overload with projection `proj : α → α` (the identity when the overload
has no projection parameter). -/
def Overload.ltOf (o : Overload) (less lt : α → α → Bool) (proj : α → α) (a b : α) : Bool :=
  o.comp less lt (o.proj proj a) (o.proj proj b)

theorem Overload.ltOf_apply (o : Overload) (less lt : α → α → Bool) (proj : α → α) (a b : α) :
    o.ltOf less lt proj a b = (if o.hasComp then lt else less) (o.proj proj a) (o.proj proj b) := rfl

/-- Named requirements of `*first`'s type and the iterator that the overloads
in namespace `std` expect ([cpp17.moveconstructible], [cpp17.moveassignable],
[swappable.requirements]); parameters owned by those subclauses. -/
structure StdRequirements (α : Type) where
  /-- The iterator meets the ValueSwappable requirements. -/
  valueSwappable : Prop
  /-- `*first`'s type meets the MoveConstructible requirements. -/
  moveConstructible : Prop
  /-- `*first`'s type meets the MoveAssignable requirements. -/
  moveAssignable : Prop

/-! ## Complexity bounds -/

/-- `f` is O(g)`: there is a constant `c` with `f n ≤ c * g n + c` for all
`n`. -/
def BigO (f g : Nat → Nat) : Prop := ∃ c : Nat, ∀ n, f n ≤ c * g n + c

/-- Complexity of an algorithm as a function of the problem size: bounds on
the number of comparisons, projections, predicate applications and swaps;
`none` when the draft states no bound for that quantity. -/
structure Complexity where
  comparisons : Option (Nat → Nat) := none
  projections : Option (Nat → Nat) := none
  predicateApps : Option (Nat → Nat) := none
  swaps : Option (Nat → Nat) := none

/-- `f(n)` is `c * g(n) + c` for all `n`. -/
def boundBy (c : Nat) (g : Nat → Nat) : Nat → Nat := fun n => c * g n + c

/-- Auxiliary arithmetic lemma (used for the complexity bounds of [sort]
and of the heap operations): the base-2 logarithm is monotone. -/
theorem log2_mono {m n : Nat} (h : m ≤ n) (hn : n ≠ 0) : Nat.log2 m ≤ Nat.log2 n := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.le_log2 hn]
    exact Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero m)) h

end CppStd.Algorithms.Part05
