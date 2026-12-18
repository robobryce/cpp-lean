import CppStd.Algorithms.Part06.Clamp

/-!
# [alg.lex.comparison] Lexicographical comparison and [alg.three.way] three-way comparison
-/

namespace CppStd.Algorithms.Part06

variable {α : Type}

/-! ## `lexicographical_compare` -/

/-- [alg.lex.comparison]/1: `lexicographical_compare` returns `true` iff the
first sequence is lexicographically less than the second; the implementation
of the example computes exactly that relation under a strict weak order. -/
theorem lexLess_iff (_H : IsStrictWeakOrder comp) : ∀ (l1 l2 : List α),
    lexLess comp l1 l2 = true ↔ LexLess comp l1 l2 := by
  intro l1
  induction l1 with
  | nil => intro l2; cases l2 with
    | nil => exact ⟨fun h => absurd h (by simp [lexLess]), fun h => by cases h⟩
    | cons b l => exact ⟨fun _ => LexLess.prefix, fun _ => by simp [lexLess]⟩
  | cons a as ih =>
    intro l2
    cases l2 with
    | nil =>
      constructor
      · intro h; simp [lexLess] at h
      · intro h; cases h
    | cons b bs =>
      constructor
      · intro h
        unfold lexLess at h
        cases h1 : comp a b with
        | true => exact LexLess.lt a b h1
        | false =>
          rw [h1] at h
          simp only [Bool.false_eq_true, ite_false] at h
          cases h2 : comp b a with
          | true => rw [h2] at h; simp at h
          | false =>
            rw [h2] at h
            simp only [Bool.false_eq_true, ite_false] at h
            exact LexLess.equiv a b ⟨h1, h2⟩ ((ih bs).1 h)
      · intro h
        unfold lexLess
        cases h with
        | lt _ _ h1 => rw [h1]; rfl
        | equiv _ _ he hl =>
          rw [he.1]
          simp only [Bool.false_eq_true, ite_false]
          rw [he.2]
          simp only [Bool.false_eq_true, ite_false]
          exact (ih bs).2 hl

/-- [alg.lex.comparison]/2: at most `2 min(last1 - first1, last2 - first2)`
applications of the comparison (and of each projection). -/
theorem lexLessComps_bound (comp : Comparator α) : ∀ (l1 l2 : List α),
    lexLessComps comp l1 l2 ≤ 2 * min l1.length l2.length := by
  intro l1
  induction l1 with
  | nil =>
    intro l2
    cases l2 with
    | nil =>
      show lexLessComps comp [] [] ≤ 2 * min ([] : List α).length [].length
      rw [show ([] : List α).length = 0 from rfl, lexLessComps]
      exact Nat.le_refl _
    | cons b bs =>
      show lexLessComps comp [] (b :: bs) ≤ 2 * min ([] : List α).length (b :: bs).length
      rw [show ([] : List α).length = 0 from rfl, lexLessComps]
      exact Nat.le_refl _
  | cons a as ih =>
    intro l2
    cases l2 with
    | nil =>
      show lexLessComps comp (a :: as) [] ≤ 2 * min (a :: as).length ([] : List α).length
      rw [show ([] : List α).length = 0 from rfl, lexLessComps]
      exact Nat.le_refl _
    | cons b bs =>
      simp only [lexLessComps, List.length_cons]
      split
      · rename_i h; omega
      · split
        · rename_i h1 h2; omega
        · rename_i h1 h2
          have := ih bs
          omega

/-- Element-wise equivalence of two sequences of equal length. -/
def LexEquiv (comp : Comparator α) : List α → List α → Prop
  | [], [] => True
  | a :: as, b :: bs => Equiv comp a b ∧ LexEquiv comp as bs
  | _, _ => False

/-- [alg.lex.comparison]/3: if two sequences have the same number of elements and
their corresponding elements are equivalent, neither is lexicographically less
than the other. -/
theorem lexEquiv_not_less (_H : IsStrictWeakOrder comp) : ∀ {l1 l2 : List α},
    LexEquiv comp l1 l2 → ¬ LexLess comp l1 l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 he
    cases l2 with
    | nil => intro h; cases h
    | cons b l => exact absurd he id
  | cons a as ih =>
    intro l2 he h
    cases l2 with
    | nil => cases h
    | cons b bs =>
      obtain ⟨he1, he2⟩ := he
      cases h with
      | lt _ _ h1 => rw [he1.1] at h1; exact absurd h1 (by simp)
      | equiv _ _ heq hl => exact ih he2 hl

/-- [alg.lex.comparison]/3: if one sequence is a proper prefix of the other, the
shorter sequence is lexicographically less than the longer sequence. -/
theorem lex_prefix_less (H : IsStrictWeakOrder comp) : ∀ (l1 : List α) {b : α} {rest : List α},
    LexLess comp l1 (l1 ++ b :: rest) := by
  intro l1
  induction l1 with
  | nil => exact LexLess.prefix
  | cons a as ih => exact LexLess.equiv a a (H.equivRefl a) ih

/-- [alg.lex.comparison]/3: otherwise, the result is that of comparing the first
corresponding pair of elements that are not equivalent. -/
theorem lexLess_head (comp : Comparator α) {a b : α} {as bs : List α} (h : ¬ Equiv comp a b) :
    LexLess comp (a :: as) (b :: bs) ↔ comp a b = true := by
  constructor
  · intro hl
    cases hl with
    | lt _ _ h1 => exact h1
    | equiv _ _ he _ => exact absurd he h
  · intro h1; exact LexLess.lt a b h1

/-- Lexicographic order is asymmetric under a strict weak order. -/
theorem lexLess_asymm (H : IsStrictWeakOrder comp) : ∀ (l1 l2 : List α),
    ¬ (LexLess comp l1 l2 ∧ LexLess comp l2 l1) := by
  intro l1
  induction l1 with
  | nil => intro l2 h; cases h.2
  | cons a as ih =>
    intro l2 h
    cases l2 with
    | nil => cases h.1
    | cons b bs =>
      obtain ⟨h1, h2⟩ := h
      cases h1 with
      | lt _ _ hab =>
        cases h2 with
        | lt _ _ hba => rw [H.asymm hab] at hba; exact absurd hba (by simp)
        | equiv _ _ he _ => rw [he.2] at hab; exact absurd hab (by simp)
      | equiv _ _ he hl =>
        cases h2 with
        | lt _ _ hba => rw [he.2] at hba; exact absurd hba (by simp)
        | equiv _ _ _ hl2 => exact ih bs ⟨hl, hl2⟩

/-- [alg.lex.comparison]/4 (note): an empty sequence is lexicographically less
than any non-empty sequence, but not less than any empty sequence. -/
theorem lexLess_empty (comp : Comparator α) (b : α) (l : List α) :
    LexLess comp [] (b :: l) ∧ ¬ LexLess comp [] [] :=
  ⟨LexLess.prefix, fun h => by cases h⟩

/-- `ranges::lexicographical_compare` with projections. -/
def lexCompareProj (proj1 : Projection α β) (proj2 : Projection γ β) (comp : Comparator β)
    (l1 : List α) (l2 : List γ) : Bool :=
  lexLess comp (l1.map proj1) (l2.map proj2)

/-- Overloads of `lexicographical_compare` ([alg.lex.comparison]/0). -/
def lexCompareOverloads : List Overload :=
  [ { ns := .std, params := [{ name := "InputIterator1", constraint := none }, { name := "InputIterator2", constraint := none }],
      hasCompare := false },
    { ns := .std, params := [TemplateParam.execPolicy, { name := "ForwardIterator1", constraint := none },
        { name := "ForwardIterator2", constraint := none }], exec := true, isConstexpr := false, hasCompare := false },
    { ns := .std, params := [{ name := "InputIterator1", constraint := none }, { name := "InputIterator2", constraint := none },
        TemplateParam.cmp] },
    { ns := .std, params := [TemplateParam.execPolicy, { name := "ForwardIterator1", constraint := none },
        { name := "ForwardIterator2", constraint := none }, TemplateParam.cmp], exec := true, isConstexpr := false },
    { ns := .ranges, params := [TemplateParam.named "I1" .inputIterator, TemplateParam.named "S1" .sentinelFor,
        TemplateParam.named "I2" .inputIterator, TemplateParam.named "S2" .sentinelFor,
        { name := "Proj1", constraint := none }, { name := "Proj2", constraint := none }, TemplateParam.comp],
      hasProj := true },
    { ns := .ranges, params := [TemplateParam.named "R1" .inputRange, TemplateParam.named "R2" .inputRange,
        { name := "Proj1", constraint := none }, { name := "Proj2", constraint := none }, TemplateParam.comp], hasProj := true },
    { ns := .ranges, params := [TemplateParam.execPolicy, TemplateParam.named "I1" .randomAccessIterator,
        TemplateParam.named "S1" .sizedSentinelFor, TemplateParam.named "I2" .randomAccessIterator,
        TemplateParam.named "S2" .sizedSentinelFor, { name := "Proj1", constraint := none },
        { name := "Proj2", constraint := none }, TemplateParam.comp], exec := true, isConstexpr := false, hasProj := true },
    { ns := .ranges, params := [TemplateParam.execPolicy, TemplateParam.named "R1" .sizedRandomAccessRange,
        TemplateParam.named "R2" .sizedRandomAccessRange, { name := "Proj1", constraint := none },
        { name := "Proj2", constraint := none }, TemplateParam.comp], exec := true, isConstexpr := false,
      hasProj := true } ]

/-! ## `lexicographical_compare_three_way` ([alg.three.way]) -/

/-- A comparison object returning a comparison category ([cmp.categories]); the
mandate that the return type is a comparison category type is a parameter. -/
structure Comparison (α : Type) : Type where
  /-- `comp(a, b)` -/
  cmp : α → α → Ordering

/-- [alg.three.way]/2 Mandates: `decltype(comp(*b1, *b2))` is a comparison
category type; owned by [cmp.categories]. -/
def MandatesComparisonCategory (_C : Comparison α) (IsComparisonCategory : Type → Prop) : Prop :=
  IsComparisonCategory Ordering

/-- `std::lexicographical_compare_three_way(b1, e1, b2, e2, comp)` ([alg.three.way]/3). -/
def lexCmp3 (C : Comparison α) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => match C.cmp a b with | .eq => lexCmp3 C as bs | r => r

/-- Number of applications of `comp`. -/
def lexCmp3Comps (C : Comparison α) : List α → List α → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => match C.cmp a b with | .eq => 1 + lexCmp3Comps C as bs | _ => 1

variable [Inhabited α]

/-- `E(n) = comp(*(b1 + n), *(b2 + n))` for two sequences. -/
def E (C : Comparison α) (l1 l2 : List α) (i : Nat) : Ordering := C.cmp (nth l1 i) (nth l2 i)

/-- The recursive characterization of [alg.three.way]/3: compare element by
element; the first non-equal result is returned; if all `N = min(n1, n2)`
results are equal, the lengths are compared. -/
inductive LexCmp (C : Comparison α) : List α → List α → Ordering → Prop where
  | nilnil : LexCmp C [] [] Ordering.eq
  | nilCons (b : α) (l : List α) : LexCmp C [] (b :: l) Ordering.lt
  | consNil (a : α) (l : List α) : LexCmp C (a :: l) [] Ordering.gt
  | neq (a b : α) (as bs : List α) (r : Ordering) : C.cmp a b = r → r ≠ Ordering.eq →
      LexCmp C (a :: as) (b :: bs) r
  | eq (a b : α) (as bs : List α) (r : Ordering) : C.cmp a b = Ordering.eq → LexCmp C as bs r →
      LexCmp C (a :: as) (b :: bs) r

omit [Inhabited α] in
/-- [alg.three.way]/1, /3: `lexicographical_compare_three_way` returns `E(i)` for the
smallest `i` in `[0, N)` with `E(i) != 0` and `(e1 - b1) <=> (e2 - b2)` otherwise. -/
theorem lexCmp3_spec (C : Comparison α) : ∀ (l1 l2 : List α), LexCmp C l1 l2 (lexCmp3 C l1 l2) := by
  intro l1
  induction l1 with
  | nil => intro l2; cases l2 with | nil => exact LexCmp.nilnil | cons b l => exact LexCmp.nilCons b l
  | cons a as ih =>
    intro l2
    cases l2 with
    | nil => exact LexCmp.consNil a as
    | cons b bs =>
      rw [lexCmp3]
      cases hab : C.cmp a b with
      | eq => exact LexCmp.eq a b as bs _ hab (ih bs)
      | lt => exact LexCmp.neq a b as bs _ hab (by simp)
      | gt => exact LexCmp.neq a b as bs _ hab (by simp)

/-- `(e1 - b1) <=> (e2 - b2)`. -/
def lengthCmp (n1 n2 : Nat) : Ordering := if n1 < n2 then .lt else if n2 < n1 then .gt else .eq

/-- The value at the first index `i` whose comparison is not `eq`: if every `E(j)`
with `j < i` is `eq` and `E(i) ≠ eq`, the result is `E(i)`. -/
theorem lexCmp3_first (C : Comparison α) : ∀ (i : Nat) (l1 l2 : List α), i < min l1.length l2.length →
    (∀ j < i, E C l1 l2 j = Ordering.eq) → E C l1 l2 i ≠ Ordering.eq → lexCmp3 C l1 l2 = E C l1 l2 i := by
  intro i
  induction i with
  | zero =>
    intro l1 l2 hi _ hne
    cases l1 with
    | nil => exact absurd hi (by simp)
    | cons a as =>
      cases l2 with
      | nil => exact absurd hi (by simp)
      | cons b bs =>
        rw [lexCmp3]
        cases hab : C.cmp a b with
        | eq => exact absurd hab hne
        | lt =>
          simp only [E, nth]
          exact hab.symm
        | gt =>
          simp only [E, nth]
          exact hab.symm
  | succ i' ih =>
    intro l1 l2 hi hprev hne
    cases l1 with
    | nil => exact absurd hi (by simp)
    | cons a as =>
      cases l2 with
      | nil => exact absurd hi (by simp)
      | cons b bs =>
        have h0 : C.cmp a b = Ordering.eq := hprev 0 (by omega)
        rw [lexCmp3, h0]
        exact ih as bs (by simp only [List.length_cons] at hi; omega)
          (fun j hj => hprev (j + 1) (by omega)) hne

/-- If every `E(i)` with `i < N` is `eq`, the result is `(e1 - b1) <=> (e2 - b2)`. -/
theorem lexCmp3_lengths (C : Comparison α) : ∀ (l1 l2 : List α),
    (∀ i < min l1.length l2.length, E C l1 l2 i = Ordering.eq) →
    lexCmp3 C l1 l2 = lengthCmp l1.length l2.length := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _
    cases l2 with
    | nil => rfl
    | cons b bs => rfl
  | cons a as ih =>
    intro l2 hall
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have h0 : C.cmp a b = Ordering.eq := hall 0 (by simp)
      rw [lexCmp3, h0]
      change lexCmp3 C as bs = lengthCmp (a :: as).length (b :: bs).length
      rw [ih bs (fun i hi => hall (i + 1) (by simp; omega))]
      simp only [List.length_cons, lengthCmp, Nat.add_lt_add_iff_right]

omit [Inhabited α] in
/-- [alg.three.way]/4: at most `N = min(e1 - b1, e2 - b2)` applications of `comp`. -/
theorem lexCmp3Comps_bound (C : Comparison α) : ∀ (l1 l2 : List α),
    lexCmp3Comps C l1 l2 ≤ min l1.length l2.length := by
  intro l1
  induction l1 with
  | nil =>
    intro l2
    cases l2 with
    | nil => exact Nat.le_refl _
    | cons b bs => exact Nat.le_refl _
  | cons a as ih =>
    intro l2
    cases l2 with
    | nil => exact Nat.le_refl _
    | cons b bs =>
      rw [lexCmp3Comps]
      cases C.cmp a b with
      | eq =>
        show 1 + lexCmp3Comps C as bs ≤ min (a :: as).length (b :: bs).length
        have := ih bs
        simp only [List.length_cons] at this ⊢
        omega
      | lt =>
        show 1 ≤ min (a :: as).length (b :: bs).length
        simp only [List.length_cons]
        omega
      | gt =>
        show 1 ≤ min (a :: as).length (b :: bs).length
        simp only [List.length_cons]
        omega

/-- [alg.three.way]/5: the overload without a comparison object is equivalent to
the one with `compare_three_way()` ([cmp.alg]): `compare_three_way` is a
parameter here. -/
def lexicographicalCompareThreeWay (compareThreeWay : Comparison α) (l1 l2 : List α) : Ordering :=
  lexCmp3 compareThreeWay l1 l2

/-- Overloads of `lexicographical_compare_three_way` ([alg.three.way]/0). -/
def lexCmp3Overloads : List Overload :=
  [ { ns := .std, params := [{ name := "InputIterator1", constraint := none }, { name := "InputIterator2", constraint := none }],
      hasCompare := false },
    { ns := .std, params := [{ name := "InputIterator1", constraint := none }, { name := "InputIterator2", constraint := none },
        { name := "Cmp", constraint := none }] } ]

#guard lexLess lessNat [1, 2, 3] [1, 3, 0] = true
#guard lexLess lessNat [1, 2] [1, 2, 0] = true
#guard lexLess lessNat [1, 2, 3] [1, 2, 3] = false
#guard lexLess lessNat [2] [1, 9] = false
#guard lexCmp3 ⟨compare⟩ [1, 2, 4] [1, 3, 0] = Ordering.lt
#guard lexCmp3 ⟨compare⟩ [1, 2] [1, 2, 3] = Ordering.lt
#guard lexCmp3 ⟨compare⟩ [1, 2, 3] [1, 2] = Ordering.gt
#guard lexCmp3 ⟨compare⟩ [1, 2, 3] [1, 2, 3] = Ordering.eq
#guard lexCmp3Comps ⟨compare⟩ [1, 2, 4] [1, 3, 0] = 2
#guard lengthCmp 2 5 = Ordering.lt

end CppStd.Algorithms.Part06
