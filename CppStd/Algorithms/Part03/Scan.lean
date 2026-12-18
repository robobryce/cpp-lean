import CppStd.Algorithms.Part03.Common

/-!
# Generic scans shared by the algorithms of [alg.nonmodifying]

Every algorithm that returns "the first iterator `i` in a range for which
`E` holds, or `last`" is an instance of `findFrom`: the `d` positions
`i, i + 1, ..., i + d - 1` (the range `[first, last)` with `last = i + d`) are
examined in increasing order; `E k` gives the value of the condition at `k` and
the number of predicate applications needed to evaluate it. `findLastFrom`
is the "last such iterator" analogue.
-/

namespace CppStd.Algorithms.Part03

/-- A position test: the value of a condition at position `k` together with
the number of predicate and projection applications used to evaluate it. -/
abbrev PositionTest := Nat → Bool × Nat

/-- [alg.find]/2: the first position `r` in `[i, n)` at which `E` holds, or
`n` (`last`) if there is none. -/
def FirstAt (E : Nat → Bool) (n i r : Nat) : Prop :=
  i ≤ r ∧ r ≤ n ∧ (∀ k, i ≤ k → k < r → E k = false) ∧ (E r = true ∨ r = n)

/-- [alg.find.last]/2: the last position `r` in `[i, n)` at which `E` holds,
or `n` if there is none. -/
def LastAt (E : Nat → Bool) (n i r : Nat) : Prop :=
  i ≤ r ∧ r ≤ n ∧ ((E r = true ∧ r < n) ∨ (r = n ∧ ∀ k, i ≤ k → k < n → E k = false)) ∧
    (∀ k, r < k → k < n → E k = false)

/-- The number of positions a scan from `i` with result `r` in `[i, n]`
examines: up to and including `r` when it found one, all of `[i, n)` otherwise. -/
def examined (n i r : Nat) : Nat := if r < n then r - i + 1 else n - i

theorem examined_lt {n i r : Nat} (h : r < n) : examined n i r = r - i + 1 := if_pos h

theorem examined_ge {n i r : Nat} (h : ¬ r < n) : examined n i r = n - i := if_neg h

/-- The first position satisfying `E` is unique, so "the first iterator"
of [alg.find]/2 is well-defined. -/
theorem FirstAt.unique {E : Nat → Bool} {n i r r' : Nat} (h : FirstAt E n i r)
    (h' : FirstAt E n i r') : r = r' := by
  rcases Nat.lt_trichotomy r r' with hlt | heq | hgt
  · have h1 : E r = true := by
      rcases h.2.2.2 with h1 | h1
      · exact h1
      · exact absurd (Nat.lt_of_lt_of_le hlt h'.2.1) (by rw [h1]; simp)
    have h2 : E r = false := h'.2.2.1 r h.1 hlt
    rw [h1] at h2; exact absurd h2 (by simp)
  · exact heq
  · have h1 : E r' = true := by
      rcases h'.2.2.2 with h1 | h1
      · exact h1
      · exact absurd (Nat.lt_of_lt_of_le hgt h.2.1) (by rw [h1]; simp)
    have h2 : E r' = false := h.2.2.1 r' h'.1 hgt
    rw [h1] at h2; exact absurd h2 (by simp)

/-- The last position satisfying `E` is unique. -/
theorem LastAt.unique {E : Nat → Bool} {n i r r' : Nat} (h : LastAt E n i r)
    (h' : LastAt E n i r') : r = r' := by
  rcases Nat.lt_trichotomy r r' with hlt | heq | hgt
  · have hr : E r = true := by
      cases h.2.2.1 with
      | inl h1 => exact h1.1
      | inr h1 =>
        rw [h1.1] at hlt
        have := h'.2.1
        omega
    cases h'.2.2.1 with
    | inl h2 =>
      have := h.2.2.2 r' hlt h2.2
      rw [h2.1] at this; simp at this
    | inr h2 =>
      have := h2.2 r h.1 (Nat.lt_of_lt_of_le hlt h'.2.1)
      rw [hr] at this; simp at this
  · exact heq
  · have hr : E r' = true := by
      cases h'.2.2.1 with
      | inl h1 => exact h1.1
      | inr h1 =>
        rw [h1.1] at hgt
        have := h.2.1
        omega
    cases h.2.2.1 with
    | inl h2 =>
      have := h'.2.2.2 r hgt h2.2
      rw [h2.1] at this; simp at this
    | inr h2 =>
      have := h2.2 r' h'.1 (Nat.lt_of_lt_of_le hgt h.2.1)
      rw [hr] at this; simp at this

/-- Positions below `r` split at `i + 1`: used to relate the distance of a
scan result from `i` and from `i + 1`. -/
theorem sub_succ_add_one {r i : Nat} (h : i < r) : r - i = (r - (i + 1)) + 1 := by omega

/-- Scan the `d` positions `i, ..., i + d - 1` in increasing order and stop
at the first where `E` holds; returns that position (or `i + d`, which is
`last`) and the total number of applications. -/
def findFrom (E : PositionTest) (d i : Nat) : Nat × Nat :=
  match d with
  | 0 => (i, 0)
  | d + 1 =>
    if (E i).1 then (i, (E i).2)
    else ((findFrom E d (i + 1)).1, (findFrom E d (i + 1)).2 + (E i).2)

/-- The result of a scan lies in `[i, i + d]`. -/
theorem findFrom_le (E : PositionTest) (d i : Nat) :
    i ≤ (findFrom E d i).1 ∧ (findFrom E d i).1 ≤ i + d := by
  induction d generalizing i with
  | zero => simp [findFrom]
  | succ d ih =>
    rw [findFrom]
    split
    · omega
    · next he =>
      have := ih (i + 1)
      simp only at this ⊢
      omega

/-- [alg.find]/2 for the scan: the result is the first position in
`[i, i + d)` where the condition holds, or `i + d`. -/
theorem findFrom_first (E : PositionTest) (d i : Nat) :
    FirstAt (fun k => (E k).1) (i + d) i (findFrom E d i).1 := by
  induction d generalizing i with
  | zero =>
    rw [findFrom]
    exact ⟨by omega, by omega, fun k _ hk => absurd hk (by omega), Or.inr rfl⟩
  | succ d ih =>
    rw [findFrom]
    split
    · next he =>
      refine ⟨by omega, by omega, fun k hk1 hk2 => absurd hk2 (by omega), Or.inl (by simpa using he)⟩
    · next he =>
      dsimp only
      have hrec := ih (i + 1)
      rcases hrec with ⟨hrec1, hrec2, hrec3, hrec4⟩
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro k hk1 hk2
        by_cases hk : k = i
        · subst hk
          have : (E k).1 = false := by simpa using he
          exact this
        · exact hrec3 k (by omega) hk2
      · simpa only [Nat.add_assoc, Nat.add_comm 1 d] using hrec4

/-- Complexity of a scan ([alg.find]/3, [alg.search]/2): if each evaluation of
`E` costs at most `K` applications, the scan applies the predicate at most
`K * d` times, since at most `d` positions are examined. -/
theorem findFrom_cost_le (E : PositionTest) (K : Nat) (hK : ∀ k, (E k).2 ≤ K) (d i : Nat) :
    (findFrom E d i).2 ≤ K * d := by
  induction d generalizing i with
  | zero => simp [findFrom]
  | succ d ih =>
    have hK_i := hK i
    rw [findFrom]
    split
    · next he => dsimp only; rw [Nat.mul_add, Nat.mul_one]; omega
    · next he =>
      have hrec := ih (i + 1)
      dsimp only
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Exact count of a scan whose evaluations each cost one application
([alg.adjacent.find]/3): the result position is examined iff it is below
`last`; then the count is the distance from `first` plus one, otherwise it is
the length of the range. -/
theorem findFrom_cost_one (E : PositionTest) (hE : ∀ k, (E k).2 = 1) (d i : Nat) :
    (findFrom E d i).2 = (findFrom E d i).1 - i + if (findFrom E d i).1 < i + d then 1 else 0 := by
  induction d generalizing i with
  | zero => simp [findFrom]
  | succ d ih =>
    rw [findFrom]
    split
    · next he =>
      dsimp only
      rw [hE i, if_pos (by omega : i < i + (d + 1))]
      simp
    · next he =>
      dsimp only
      generalize hEq : findFrom E d (i + 1) = p
      obtain ⟨r', c'⟩ := p
      dsimp only
      have hle := findFrom_le E d (i + 1)
      rw [hEq] at hle
      obtain ⟨hle1, hle2⟩ := hle
      dsimp only at hle1 hle2
      have hrec := ih (i + 1)
      rw [hEq] at hrec
      dsimp only at hrec
      simp only [Nat.add_assoc, Nat.add_comm 1 d] at hrec
      by_cases hlt : r' < i + (d + 1)
      · rw [if_pos hlt] at hrec ⊢
        rw [sub_succ_add_one (by omega : i < r'), hE i]
        omega
      · rw [if_neg hlt] at hrec ⊢
        have hn : r' = i + (d + 1) := by omega
        rw [hn] at hrec
        rw [hE i]
        omega

/-- Scan the `d` positions `i, ..., i + d - 1` in increasing order, evaluating
`E` at each of them once, and return the last position where it holds (or
`i + d`). -/
def findLastFrom (E : PositionTest) (d i : Nat) : Nat × Nat :=
  match d with
  | 0 => (i, 0)
  | d + 1 =>
    let r := findLastFrom E d (i + 1)
    if r.1 < i + d + 1 then r
    else if (E i).1 then (i, r.2 + (E i).2) else (r.1, r.2 + (E i).2)

/-- The result of a last-position scan lies in `[i, i + d]`. -/
theorem findLastFrom_le (E : PositionTest) (d i : Nat) :
    i ≤ (findLastFrom E d i).1 ∧ (findLastFrom E d i).1 ≤ i + d := by
  induction d generalizing i with
  | zero => simp [findLastFrom]
  | succ d ih =>
    rw [findLastFrom]
    have hrec := ih (i + 1)
    split
    · omega
    · split
      · omega
      · omega

/-- [alg.find.last]/2 for the scan: the result is the last position in
`[i, i + d)` where the condition holds, or `i + d`. -/
theorem findLastFrom_last (E : PositionTest) (d i : Nat) :
    LastAt (fun k => (E k).1) (i + d) i (findLastFrom E d i).1 := by
  induction d generalizing i with
  | zero =>
    rw [findLastFrom]
    exact ⟨by omega, by omega, Or.inr ⟨rfl, fun k hk1 hk2 => absurd hk2 (by omega)⟩,
      fun k hk1 hk2 => absurd hk2 (by omega)⟩
  | succ d ih =>
    rw [findLastFrom]
    simp only [Nat.add_assoc]
    have hle := findLastFrom_le E d (i + 1)
    obtain ⟨hle1, hle2⟩ := hle
    have hrec : LastAt (fun k => (E k).1) (i + (d + 1)) (i + 1) (findLastFrom E d (i + 1)).1 := by
      have h := ih (i + 1)
      rw [← Nat.add_assoc, Nat.add_right_comm]
      exact h
    obtain ⟨hrec1, hrec2, hrec3, hrec4⟩ := hrec
    rcases Nat.lt_or_ge (findLastFrom E d (i + 1)).1 (i + (d + 1)) with hlt | hge
    · rw [if_pos hlt]
      refine ⟨by omega, by omega, ?_, hrec4⟩
      rcases hrec3 with h | h
      · exact Or.inl h
      · exact absurd h.1 (by omega)
    · rw [if_neg (by omega)]
      have hn : (findLastFrom E d (i + 1)).1 = i + (d + 1) := by omega
      rw [hn] at hrec3
      dsimp only at hrec3
      split
      · next he =>
        rcases hrec3 with h | h
        · exact absurd h.2 (by simp)
        · refine ⟨by omega, by omega, Or.inl ⟨by simpa using he, by omega⟩, fun k hk1 hk2 => ?_⟩
          dsimp only at hk1
          exact h.2 k (by omega) hk2
      · next he =>
        rcases hrec3 with h | h
        · exact absurd h.2 (by simp)
        · refine ⟨by omega, by omega, Or.inr ⟨hn, fun k hk1 hk2 => ?_⟩, fun k hk1 hk2 => ?_⟩
          · try dsimp only at hk1
            rcases Nat.eq_or_lt_of_le hk1 with heq | hlt
            · rw [← heq]
              simpa using he
            · exact h.2 k (by omega) hk2
          · try dsimp only at hk1
            rw [hn] at hk1
            exact absurd hk1 (by omega)

/-- Complexity of a last-position scan ([alg.find.last]/3): every position of
`[i, i + d)` is evaluated exactly once, so at most `K * d` applications. -/
theorem findLastFrom_cost_le (E : PositionTest) (K : Nat) (hK : ∀ k, (E k).2 ≤ K) (d i : Nat) :
    (findLastFrom E d i).2 ≤ K * d := by
  induction d generalizing i with
  | zero => simp [findLastFrom]
  | succ d ih =>
    have hK_i := hK i
    have hrec := ih (i + 1)
    rw [findLastFrom]
    rw [Nat.mul_add, Nat.mul_one]
    split
    · omega
    · split
      · omega
      · omega

end CppStd.Algorithms.Part03
