import CppStd.Algorithms.Part05.Sort

/-!
# Exact comparison bound of the merge sort ([sort] /5, [stable.sort] /5)
-/

namespace CppStd.Algorithms.Part05

open List

/-- Auxiliary lemma for [sort] `/5`: `log₂ (n / 2) + 1 ≤ log₂ n` for `n ≥ 2`. -/
theorem log2_half_le {n : Nat} (h : 2 ≤ n) : Nat.log2 (n / 2) + 1 ≤ Nat.log2 n := by
  rw [Nat.le_log2 (by omega)]
  have h1 : 2 ^ Nat.log2 (n / 2) ≤ n / 2 := Nat.log2_self_le (by omega)
  have h2 : 2 ^ (Nat.log2 (n / 2) + 1) = 2 * 2 ^ Nat.log2 (n / 2) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2]
  omega

/-- Merge with a comparison counter; it mirrors `List.merge` with the
ordering `leOf lt`. -/
def mergeCnt (lt : α → α → Bool) : List α → List α → List α × Nat
  | [], l₂ => (l₂, 0)
  | l₁, [] => (l₁, 0)
  | a :: l₁, b :: l₂ =>
    if leOf lt a b then let r := mergeCnt lt l₁ (b :: l₂); (a :: r.1, r.2 + 1)
    else let r := mergeCnt lt (a :: l₁) l₂; (b :: r.1, r.2 + 1)

/-- [sort] `/5`: the counted merge produces the merged list of `List.merge`. -/
theorem mergeCnt_fst (lt : α → α → Bool) : ∀ (l₁ l₂ : List α),
    (mergeCnt lt l₁ l₂).1 = List.merge l₁ l₂ (leOf lt) := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; cases l₂ <;> simp [mergeCnt]
  | cons a l₁ ih =>
    intro l₂
    induction l₂ with
    | nil => simp [mergeCnt]
    | cons b l₂ ih2 =>
      simp only [mergeCnt, List.merge]
      split
      · simp only [ih]
      · simp only [ih2]

/-- [sort] `/5`: the merged list has the combined length. -/
theorem mergeCnt_length (lt : α → α → Bool) : ∀ (l₁ l₂ : List α),
    (mergeCnt lt l₁ l₂).1.length = l₁.length + l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; cases l₂ <;> simp [mergeCnt]
  | cons a l₁ ih =>
    intro l₂
    induction l₂ with
    | nil => simp [mergeCnt]
    | cons b l₂ ih2 =>
      simp only [mergeCnt, List.merge]
      split
      · simp only [Prod.fst, Prod.snd, ih, List.length_cons]; omega
      · simp only [Prod.fst, Prod.snd, ih2, List.length_cons]; omega

/-- [sort] `/5`: merging two ranges takes at most `last1 - first1 + last2 -
first2` comparisons (each comparison emits one element). -/
theorem mergeCnt_le (lt : α → α → Bool) : ∀ (l₁ l₂ : List α),
    (mergeCnt lt l₁ l₂).2 ≤ l₁.length + l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro l₂; cases l₂ <;> simp [mergeCnt]
  | cons a l₁ ih =>
    intro l₂
    induction l₂ with
    | nil => simp [mergeCnt]
    | cons b l₂ ih2 =>
      simp only [mergeCnt, List.merge]
      split
      · have h := ih (b :: l₂)
        simp only [Prod.fst, Prod.snd, List.length_cons] at h ⊢
        omega
      · have h := ih2
        simp only [Prod.fst, Prod.snd, List.length_cons] at h ⊢
        omega

/-- Merge sort with a comparison counter; it mirrors `List.mergeSort` (the
model of `sort`): the range is split at `(N + 1) / 2`, both halves are
sorted recursively and merged. -/
def sortCnt (lt : α → α → Bool) : List α → List α × Nat
  | [] => ([], 0)
  | [a] => ([a], 0)
  | a :: b :: xs =>
    let k := (xs.length + 2 + 1) / 2
    let l₁ := sortCnt lt ((a :: b :: xs).take k)
    let l₂ := sortCnt lt ((a :: b :: xs).drop k)
    let m := mergeCnt lt l₁.1 l₂.1
    (m.1, l₁.2 + l₂.2 + m.2)
termination_by l => l.length
decreasing_by
  · simp [List.length_take]; omega
  · simp [List.length_drop]; omega

/-- [sort] `/5`: the counted sort produces `sort lt l`, i.e. `List.mergeSort`. -/
theorem sortCnt_fst (lt : α → α → Bool) :
    ∀ (fuel : Nat) (l : List α), l.length ≤ fuel →
      (sortCnt lt l).1 = List.mergeSort l (leOf lt) := by
  intro fuel
  induction fuel with
  | zero =>
    intro l h
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst this
    simp [sortCnt]
  | succ fuel ih =>
    intro l h
    match l with
    | [] => simp [sortCnt]
    | [a] => simp [sortCnt]
    | a :: b :: xs =>
      have hkl : (xs.length + 2 + 1) / 2 < xs.length + 2 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hq : 1 ≤ (xs.length + 2 + 1) / 2 := Nat.div_pos (by omega) (by omega)
      simp only [sortCnt]
      simp only [List.mergeSort, List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd]
      have htl : (xs.length + 2 + 1) / 2 ≤ fuel :=
        Nat.le_trans (Nat.le_of_lt_succ hkl) (Nat.le_of_succ_le_succ h)
      have hdl : xs.length + 2 - (xs.length + 2 + 1) / 2 < xs.length + 2 :=
        Nat.sub_lt (by omega) hq
      have hdl' : xs.length + 2 - (xs.length + 2 + 1) / 2 ≤ fuel :=
        Nat.le_trans (Nat.le_of_lt_succ hdl) (Nat.le_of_succ_le_succ h)
      rw [ih _ (by
          simp only [List.length_take, List.length_cons,
            Nat.min_eq_left (show (xs.length + 2 + 1) / 2 ≤ xs.length + 2 by omega)]
          exact htl),
        ih _ (by simp only [List.length_drop, List.length_cons]; exact hdl')]
      exact mergeCnt_fst _ _ _

/-- [sort] `/5`: the sorted list has the length of the range. -/
theorem sortCnt_length (lt : α → α → Bool) :
    ∀ (fuel : Nat) (l : List α), l.length ≤ fuel → (sortCnt lt l).1.length = l.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro l h
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst this
    simp [sortCnt]
  | succ fuel ih =>
    intro l h
    match l with
    | [] => simp [sortCnt]
    | [a] => simp [sortCnt]
    | a :: b :: xs =>
      have hkl : (xs.length + 2 + 1) / 2 < xs.length + 2 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hq : 1 ≤ (xs.length + 2 + 1) / 2 := Nat.div_pos (by omega) (by omega)
      simp only [sortCnt]
      have htl : (xs.length + 2 + 1) / 2 ≤ fuel :=
        Nat.le_trans (Nat.le_of_lt_succ hkl) (Nat.le_of_succ_le_succ h)
      have hdl : xs.length + 2 - (xs.length + 2 + 1) / 2 < xs.length + 2 :=
        Nat.sub_lt (by omega) hq
      have hdl' : xs.length + 2 - (xs.length + 2 + 1) / 2 ≤ fuel :=
        Nat.le_trans (Nat.le_of_lt_succ hdl) (Nat.le_of_succ_le_succ h)
      rw [mergeCnt_length,
        ih _ (by
          simp only [List.length_take, List.length_cons,
            Nat.min_eq_left (show (xs.length + 2 + 1) / 2 ≤ xs.length + 2 by omega)]
          exact htl),
        ih _ (by simp only [List.length_drop, List.length_cons]; exact hdl')]
      simp only [List.length_take, Nat.min_eq_left (show (xs.length + 2 + 1) / 2 ≤ xs.length + 2 by omega),
        List.length_drop]
      rw [show (a :: b :: xs).length = xs.length + 2 from rfl]
      omega

/-- [sort] `/5`, [stable.sort] `/5` Complexity: with enough extra memory the
merge sort of a range of length `N` performs at most `3 N log N`
comparisons (a bound of the draft's shape `N log N`). -/
theorem sortCnt_le (lt : α → α → Bool) :
    ∀ (fuel : Nat) (l : List α), l.length ≤ fuel →
      (sortCnt lt l).2 ≤ 3 * l.length * Nat.log2 l.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro l h
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst this
    simp [sortCnt]
  | succ fuel ih =>
    intro l h
    match l with
    | [] => simp [sortCnt]
    | [a] => simp [sortCnt]
    | a :: b :: xs =>
      have hn : xs.length + 2 ≤ fuel + 1 := h
      simp only [sortCnt]
      have hk : ((a :: b :: xs).take ((xs.length + 2 + 1) / 2)).length
          = (xs.length + 2 + 1) / 2 := by
        simp only [List.length_take, List.length_cons,
          Nat.min_eq_left (show (xs.length + 2 + 1) / 2 ≤ xs.length + 2 by omega)]
      have hd : ((a :: b :: xs).drop ((xs.length + 2 + 1) / 2)).length
          = xs.length + 2 - (xs.length + 2 + 1) / 2 := by
        simp only [List.length_drop, List.length_cons]
      have hkl : (xs.length + 2 + 1) / 2 < xs.length + 2 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hq : 1 ≤ (xs.length + 2 + 1) / 2 := Nat.div_pos (by omega) (by omega)
      have htl : (xs.length + 2 + 1) / 2 ≤ fuel :=
        Nat.le_trans (Nat.le_of_lt_succ hkl) (Nat.le_of_succ_le_succ h)
      have hdl : xs.length + 2 - (xs.length + 2 + 1) / 2 < xs.length + 2 :=
        Nat.sub_lt (by omega) hq
      have hdl' : xs.length + 2 - (xs.length + 2 + 1) / 2 ≤ fuel :=
        Nat.le_trans (Nat.le_of_lt_succ hdl) (Nat.le_of_succ_le_succ h)
      have h1 := ih ((a :: b :: xs).take ((xs.length + 2 + 1) / 2)) (by rw [hk]; omega)
      have h2 := ih ((a :: b :: xs).drop ((xs.length + 2 + 1) / 2)) (by rw [hd]; omega)
      rw [hk] at h1
      rw [hd] at h2
      have hm : (mergeCnt lt (sortCnt lt ((a :: b :: xs).take ((xs.length + 2 + 1) / 2))).1
          (sortCnt lt ((a :: b :: xs).drop ((xs.length + 2 + 1) / 2))).1).2
          ≤ xs.length + 2 := by
        have hlen1 := sortCnt_length lt fuel ((a :: b :: xs).take ((xs.length + 2 + 1) / 2)) (by rw [hk]; exact htl)
        have hlen2 := sortCnt_length lt fuel ((a :: b :: xs).drop ((xs.length + 2 + 1) / 2)) (by rw [hd]; exact hdl')
        have h := mergeCnt_le lt (sortCnt lt ((a :: b :: xs).take ((xs.length + 2 + 1) / 2))).1
          (sortCnt lt ((a :: b :: xs).drop ((xs.length + 2 + 1) / 2))).1
        rw [hlen1, hlen2] at h
        have hkm : (xs.length + 2 + 1) / 2 + (xs.length + 2 - (xs.length + 2 + 1) / 2)
            = xs.length + 2 := by omega
        omega
      -- abbreviations: `k` is the length of the first half, `m` of the second
      have hkm : (xs.length + 2 + 1) / 2 + (xs.length + 2 - (xs.length + 2 + 1) / 2)
          = xs.length + 2 := by omega
      have hLk : Nat.log2 ((xs.length + 2 + 1) / 2) ≤ Nat.log2 (xs.length + 2) :=
        log2_mono (by omega) (by omega)
      have hLm : Nat.log2 (xs.length + 2 - (xs.length + 2 + 1) / 2) + 1
          ≤ Nat.log2 (xs.length + 2) := by
        have he : xs.length + 2 - (xs.length + 2 + 1) / 2 = (xs.length + 2) / 2 := by
          have h1 := (Nat.div_eq_iff (by omega)).mp
            (rfl : (xs.length + 2 + 1) / 2 = (xs.length + 2 + 1) / 2)
          have h2 := (Nat.div_eq_iff (by omega)).mp
            (rfl : (xs.length + 2) / 2 = (xs.length + 2) / 2)
          omega
        rw [he]
        exact log2_half_le (by omega)
      have hLpos : 1 ≤ Nat.log2 (xs.length + 2) := by
        rw [Nat.le_log2 (by omega)]
        simp
      have h1' : 3 * ((xs.length + 2 + 1) / 2) * Nat.log2 ((xs.length + 2 + 1) / 2)
          ≤ 3 * ((xs.length + 2 + 1) / 2) * Nat.log2 (xs.length + 2) :=
        Nat.mul_le_mul_left _ hLk
      have heq2 : 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2)
            * (Nat.log2 (xs.length + 2) - 1)
          = 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2) * Nat.log2 (xs.length + 2)
            - 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2) := by
        rw [Nat.mul_sub, Nat.mul_one]
      have hLm' : Nat.log2 (xs.length + 2 - (xs.length + 2 + 1) / 2)
          ≤ Nat.log2 (xs.length + 2) - 1 := by omega
      have h2' : 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2)
            * Nat.log2 (xs.length + 2 - (xs.length + 2 + 1) / 2)
          ≤ 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2) * Nat.log2 (xs.length + 2)
            - 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2) := by
        rw [← heq2]
        exact Nat.mul_le_mul_left _ hLm'
      have hsub : 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2) * Nat.log2 (xs.length + 2)
            - 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2)
          + 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2)
          = 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2) * Nat.log2 (xs.length + 2) := by
        have hle : 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2)
            ≤ 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2) * Nat.log2 (xs.length + 2) := by
          calc 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2)
              = 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2) * 1 := (Nat.mul_one _).symm
            _ ≤ _ := Nat.mul_le_mul_left _ hLpos
        exact Nat.sub_add_cancel hle
      have hsum : 3 * ((xs.length + 2 + 1) / 2) * Nat.log2 (xs.length + 2)
          + 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2) * Nat.log2 (xs.length + 2)
          = 3 * (xs.length + 2) * Nat.log2 (xs.length + 2) := by
        calc 3 * ((xs.length + 2 + 1) / 2) * Nat.log2 (xs.length + 2)
            + 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2) * Nat.log2 (xs.length + 2)
            = (3 * ((xs.length + 2 + 1) / 2)
                + 3 * (xs.length + 2 - (xs.length + 2 + 1) / 2)) * Nat.log2 (xs.length + 2) :=
              (Nat.add_mul _ _ _).symm
          _ = 3 * ((xs.length + 2 + 1) / 2 + (xs.length + 2 - (xs.length + 2 + 1) / 2))
              * Nat.log2 (xs.length + 2) := by rw [Nat.mul_add]
          _ = 3 * (xs.length + 2) * Nat.log2 (xs.length + 2) := by rw [hkm]
      rw [show (a :: b :: xs).length = xs.length + 2 from rfl]
      omega

/-- [sort] `/5`, [stable.sort] `/5` Complexity: the merge sort of a range of
length `N` performs at most `3 N log N` comparisons. -/
theorem sortCount_le (lt : α → α → Bool) (l : List α) :
    (sortCnt lt l).2 ≤ 3 * l.length * Nat.log2 l.length :=
  sortCnt_le _ _ _ (Nat.le_refl _)

/-- [sort] `/5`: `sort` is the first component of the counted merge sort. -/
theorem sort_eq_sortCnt (lt : α → α → Bool) (l : List α) : sort lt l = (sortCnt lt l).1 :=
  (sortCnt_fst lt _ l (Nat.le_refl _)).symm

/-- [sort] `/5`, [stable.sort] `/5`: the comparison count of the model is
`O(N log N)`, the bound recorded in `sortComplexity` and
`stableSortComplexity`. -/
theorem sortComparisons_bigO :
    BigO (fun n => 3 * n * Nat.log2 n) (fun n => n * Nat.log2 n) := by
  refine ⟨3, fun n => ?_⟩
  simp only [boundBy]
  rw [Nat.mul_assoc]
  omega

end CppStd.Algorithms.Part05
