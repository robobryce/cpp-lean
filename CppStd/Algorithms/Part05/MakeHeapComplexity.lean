import CppStd.Algorithms.Part05.HeapComplexity

/-!
# Exact comparison bound of `make_heap` ([make.heap] /5)

`make_heap` uses at most `3 (last - first)` comparisons. The model sifts down
the internal nodes `n / 2, n / 2 - 1, …, 0`; the sift-down from index `j` costs
at most `2 (log₂ N − log₂ (j + 1))` comparisons, and the sum of these bounds is
evaluated with the closed form of `Σ_{k ≤ m} log₂ k`.
-/

namespace CppStd.Algorithms.Part05

open List

/-- `logSum m = Σ_{k = 1}^{m} log₂ k`. -/
def logSum : Nat → Nat
  | 0 => 0
  | m + 1 => logSum m + Nat.log2 (m + 1)

theorem log2_one : Nat.log2 1 = 0 := by decide

/-- The bounds `2^log₂(m+1) ≤ m + 1 < 2^(log₂(m+1)+1)` on the logarithm. -/
theorem log2_bounds (m : Nat) :
    2 ^ Nat.log2 (m + 1) ≤ m + 1 ∧ m + 1 < 2 ^ (Nat.log2 (m + 1) + 1) :=
  (Nat.log2_eq_iff (Nat.succ_ne_zero m)).1 rfl

/-- Closed form of `Σ_{k = 1}^{m} log₂ k`: `logSum m + 2^(D + 1) = (m + 1) · D + 2`
for `D = log₂ (m + 1)`. -/
theorem logSum_closed_form : ∀ (m : Nat),
    logSum m + 2 ^ (Nat.log2 (m + 1) + 1) = (m + 1) * Nat.log2 (m + 1) + 2 := by
  intro m
  induction m with
  | zero => exact log2_one ▸ rfl
  | succ m ih =>
    have hb := log2_bounds m
    simp only [logSum]
    by_cases hA : m + 2 = 2 ^ (Nat.log2 (m + 1) + 1)
    · -- one level deeper: `m + 2 = 2 ^ (D + 1)`
      have hlt : m + 2 < 2 ^ (Nat.log2 (m + 1) + 1 + 1) := by
        rw [hA, Nat.pow_succ]
        have hp := Nat.two_pow_pos (Nat.log2 (m + 1) + 1)
        omega
      have h : Nat.log2 (m + 1 + 1) = Nat.log2 (m + 1) + 1 :=
        (Nat.log2_eq_iff (by omega)).2 ⟨hA ▸ Nat.le_refl _, hlt⟩
      rw [h]
      have hp : 2 ^ (Nat.log2 (m + 1) + 1 + 1) = 2 * 2 ^ (Nat.log2 (m + 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp]
      have hexp : (m + 1 + 1) * (Nat.log2 (m + 1) + 1)
          = (m + 1) * Nat.log2 (m + 1) + Nat.log2 (m + 1) + (m + 2) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
      rw [hexp]
      omega
    · -- same depth: `log₂ (m + 2) = log₂ (m + 1)`
      have hlt : m + 2 < 2 ^ (Nat.log2 (m + 1) + 1) := by omega
      have h : Nat.log2 (m + 1 + 1) = Nat.log2 (m + 1) :=
        (Nat.log2_eq_iff (by omega)).2 ⟨Nat.le_trans hb.1 (Nat.le_succ _), hlt⟩
      rw [h]
      have hexp : (m + 1 + 1) * Nat.log2 (m + 1)
          = (m + 1) * Nat.log2 (m + 1) + Nat.log2 (m + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hexp]
      omega

/-- [make.heap] /5: the comparisons of the sift-downs of `makeHeapCount` from
index `i` down to `0`, counted together with twice `Σ_{k ≤ i+1} log₂ k`, are
at most `2 (i + 1) log₂ N`: the sift-down from index `j` costs at most
`2 (log₂ N − log₂ (j + 1))` comparisons. -/
theorem makeHeapCount_sum (lt : α → α → Bool) (n : Nat) : ∀ (i : Nat) (l : List α),
    i + 1 ≤ n → n ≠ 0 →
      makeHeapCount lt n i l + 2 * logSum (i + 1) ≤ 2 * (i + 1) * Nat.log2 n := by
  intro i
  induction i with
  | zero =>
    intro l _ hn
    have h0 : 0 < n := Nat.pos_of_ne_zero hn
    have hfuel : n ≤ 2 ^ n * (0 + 1) := by simpa using two_pow_ge n
    have hc := siftDownCount_log2 lt n n l 0 h0 hfuel
    have hls : logSum 1 = 0 := by decide
    simp only [Nat.zero_add, makeHeapCount, hls, log2_one, Nat.mul_one, Nat.sub_zero]
      at hc ⊢
    omega
  | succ i ih =>
    intro l h hn
    have h1 : 1 ≤ i + 1 + 1 := Nat.le_add_left 1 (i + 1)
    have hfuel : n ≤ 2 ^ n * (i + 1 + 1) :=
      Nat.le_trans (two_pow_ge n)
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_one (2 ^ n)).symm) (Nat.mul_le_mul_left _ h1))
    have hc : siftDownCount lt n l n (i + 1)
        ≤ 2 * (Nat.log2 n - Nat.log2 (i + 1 + 1)) :=
      siftDownCount_log2 lt n n _ _ (by omega) hfuel
    have hlog : Nat.log2 (i + 1 + 1) ≤ Nat.log2 n := log2_mono (by omega) hn
    have hih := ih (siftDown lt n l n (i + 1)) (by omega) hn
    have hsplit := two_succ_mul (i + 1) (Nat.log2 n)
    rw [makeHeapCount, logSum]
    have hsub : Nat.log2 n - Nat.log2 (i + 1 + 1) + Nat.log2 (i + 1 + 1) = Nat.log2 n :=
      Nat.sub_add_cancel hlog
    omega

/-- Arithmetic core of [make.heap] /5: if the comparison count `T` of the
model satisfies `T + 2 · logSum m ≤ 2 m L` (the bound above) and the closed
form of `logSum m` holds for `D = log₂ (m + 1)`, where `m = n / 2 + 1` internal
nodes are sifted, `L = log₂ n` and `n ≥ 2`, then `T ≤ 3 n`. -/
theorem makeHeap_linear_arithmetic (T n m L D : Nat) (hn : n ≠ 0)
    (hT : T + 2 * logSum m ≤ 2 * m * L)
    (hc : logSum m + 2 ^ (D + 1) = (m + 1) * D + 2)
    (hm : m = n / 2 + 1) (_hmn : m + 1 ≤ n) (hD1 : 1 ≤ D)
    (hD : D = Nat.log2 (m + 1)) (hL : L = Nat.log2 n)
    (hDL : D ≤ L) (hLD : L ≤ D + 1) : T ≤ 3 * n := by
  have hb := log2_bounds m
  rw [← hD] at hb
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hpL : 2 ^ L ≤ n := hL ▸ Nat.log2_self_le hn
  have hp1 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [Nat.pow_succ, Nat.mul_comm]
  have hp2 : 2 ^ (D + 2) = 2 * 2 ^ (D + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hmD : 2 ^ D ≤ m + 1 := hb.1
  have hmexp : 2 * m * (D + 1) = 2 * m * D + 2 * m := by rw [Nat.mul_add, Nat.mul_one]
  have hd := Nat.div_add_mod n 2
  have hcd : (m + 1) * D = m * D + D := by rw [Nat.add_mul, Nat.one_mul]
  have hmd : 2 * m * D = 2 * (m * D) := Nat.mul_assoc 2 m D
  have hmexp : 2 * m * (D + 1) = 2 * m * D + 2 * m := by rw [Nat.mul_add, Nat.mul_one]
  rcases Nat.lt_or_ge L (D + 1) with hlt | hge
  · -- `L = D`
    have hLD_eq : L = D := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hDL
    rw [hLD_eq] at hT hpL
    have key : T + 2 * ((m + 1) * D) + 4 ≤ 2 * m * D + 2 ^ (D + 2) := by omega
    rw [hcd, hmd] at key
    generalize hX : m * D = X at key
    have h4m : 4 * 2 ^ D ≤ 2 * n + 8 := by omega
    omega
  · -- `L = D + 1`
    have hLD_eq : L = D + 1 := Nat.le_antisymm hLD hge
    rw [hLD_eq] at hT
    have key : T + 2 * ((m + 1) * D) + 4 ≤ 2 * m * (D + 1) + 2 ^ (D + 2) := by omega
    rw [hmexp, hcd, hmd] at key
    generalize hX : m * D = X at key
    have hpD' : 2 ^ (D + 1) ≤ n := by rw [← hLD_eq]; exact hpL
    have hm2 : 2 * m ≤ n + 2 := by omega
    omega

/-- [make.heap] /5 Complexity: `make_heap` performs at most `3 (last - first)`
comparisons: for a range of length `n`, `makeHeapCount` is at most `3 n`. -/
theorem makeHeapCount_linear (lt : α → α → Bool) : ∀ (n : Nat) (l : List α),
    makeHeapCount lt n (n / 2) l ≤ 3 * n := by
  intro n l
  by_cases h4 : 4 ≤ n
  · -- the general case
    have hn : n ≠ 0 := by omega
    have hsum := makeHeapCount_sum lt n (n / 2) l (by omega) hn
    have hmn : n / 2 + 1 + 1 ≤ n := by omega
    have hDL : Nat.log2 (n / 2 + 1 + 1) ≤ Nat.log2 n := log2_mono hmn hn
    -- `n / 2 + 2 < 2 ^ (D + 1)` gives `n < 2 ^ (D + 2)`
    have hb := log2_bounds (n / 2 + 1)
    have hLlt : n < 2 ^ (Nat.log2 (n / 2 + 1 + 1) + 2) := by
      rw [Nat.pow_succ]
      have h1 : n / 2 + 1 + 1 < 2 ^ (Nat.log2 (n / 2 + 1 + 1) + 1) := hb.2
      have hp := Nat.two_pow_pos (Nat.log2 (n / 2 + 1 + 1) + 1)
      omega
    have hpL : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn
    -- `n < 2 ^ (D + 2)` and `2 ^ L ≤ n` give `L ≤ D + 1`
    have hLD : Nat.log2 n ≤ Nat.log2 (n / 2 + 1 + 1) + 1 := by
      rcases Nat.lt_or_ge (Nat.log2 (n / 2 + 1 + 1) + 1) (Nat.log2 n) with hlt | hge
      · have hpow : 2 ^ (Nat.log2 (n / 2 + 1 + 1) + 1 + 1) ≤ 2 ^ Nat.log2 n :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · exact hge
    have hD1 : 1 ≤ Nat.log2 (n / 2 + 1 + 1) := by
      rcases Nat.lt_or_ge (Nat.log2 (n / 2 + 1 + 1)) 1 with h0 | h1
      · have h0' : Nat.log2 (n / 2 + 1 + 1) = 0 := Nat.le_zero.mp (Nat.lt_succ_iff.mp h0)
        rw [h0'] at hb
        simp only [Nat.zero_add, Nat.pow_one] at hb
        omega
      · exact h1
    exact makeHeap_linear_arithmetic _ n (n / 2 + 1) (Nat.log2 n) (Nat.log2 (n / 2 + 1 + 1)) hn
      hsum (logSum_closed_form _) rfl (by omega) hD1 rfl rfl hDL hLD
  · -- `n < 4`
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
    · simp [makeHeapCount, siftDownCount]
    · have hc : siftDownCount lt 1 l 1 0 ≤ 2 * (Nat.log2 1 - Nat.log2 1) :=
        siftDownCount_log2 lt 1 1 l 0 (by omega) (by simp)
      simp only [log2_one, Nat.sub_self, Nat.mul_zero] at hc
      show siftDownCount lt 1 l 1 0 ≤ 3 * 1
      omega
    · -- index 1 costs nothing, index 0 at most `2 (log₂ 2 - log₂ 1)`
      have hc1 : siftDownCount lt 2 l 2 1 ≤ 2 * (Nat.log2 2 - Nat.log2 2) :=
        siftDownCount_log2 lt 2 2 _ 1 (by omega) (by simp)
      have hc0 : siftDownCount lt 2 (siftDown lt 2 l 2 1) 2 0 ≤ 2 * (Nat.log2 2 - Nat.log2 1) :=
        siftDownCount_log2 lt 2 2 _ 0 (by omega) (by simp)
      have h2 : Nat.log2 2 = 1 := by decide
      simp only [h2, log2_one, Nat.sub_self, Nat.mul_zero, Nat.sub_zero] at hc0 hc1
      show makeHeapCount lt 2 1 l ≤ 3 * 2
      simp only [makeHeapCount, Nat.zero_add]
      omega
    · -- `L = 1`, `m = 2`, `logSum 2 = log₂ 1 + log₂ 2 = 1`
      have hs2 : logSum 2 = 1 := by decide
      have hsum := makeHeapCount_sum lt 3 (3 / 2) l (by omega) (by omega)
      have h3 : Nat.log2 3 = 1 := by decide
      simp only [show 3 / 2 = 1 from rfl, hs2, h3, Nat.mul_one] at hsum
      show makeHeapCount lt 3 1 l ≤ 3 * 3
      omega
/-- [make.heap] /5 Complexity: the model of `make_heap` performs at most
`3 (last - first)` comparisons, the bound recorded in `makeHeapAlgorithm`. -/
theorem makeHeapAlgorithm_count (lt : α → α → Bool) (l : List α) :
    makeHeapCount lt l.length (l.length / 2) l ≤ 3 * l.length :=
  makeHeapCount_linear lt l.length l

/-- [make.heap] /5 Complexity: the comparison count of the model meets the
recorded complexity bound. -/
theorem makeHeapAlgorithm_meets_complexity (lt : α → α → Bool) (l : List α) :
    makeHeapCount lt l.length (l.length / 2) l
      ≤ ((makeHeapAlgorithm lt).complexity.comparisons.getD id) l.length := by
  simp only [makeHeapAlgorithm]
  exact makeHeapAlgorithm_count lt l

/-- [make.heap] /5 Complexity: `3 (last - first)` comparisons is a linear
bound, as the draft states it: `O(N)`. -/
theorem makeHeapAlgorithm_complexity_linear :
    BigO (fun n => 3 * n) (fun n => n) := ⟨3, fun n => by simp⟩

end CppStd.Algorithms.Part05
