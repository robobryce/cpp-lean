import CppStd.Numerics.Part02.Basic

/-!
# A finite probability model

The draft states distributional properties in words ("uniformly distributed",
"each value in the range of possible results has (ideally) equal probability
of being returned", [rand.req.urng]/1). Without a probability library, a
finite distribution is modelled here by a *counting measure*: a finite
sample space in which `weight v` sample points deliver the value `v`.
Probabilities are exact fractions `mass / total`.
-/

namespace CppStd.Numerics.Part02

/-- `∑_{i<n} m i`, as a recursive function so that sums split by induction. -/
def sumRange (m : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange m n + m n

/-- `∑_{j<k} m (a + j)`. -/
def sumRangeFrom (m : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumRangeFrom m a k + m (a + k)

theorem sumRange_congr (m m' : Nat → Nat) (n : Nat) (h : ∀ i < n, m i = m' i) :
    sumRange m n = sumRange m' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange, sumRange, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRangeFrom_congr (m m' : Nat → Nat) (a k : Nat)
    (h : ∀ j < k, m (a + j) = m' (a + j)) : sumRangeFrom m a k = sumRangeFrom m' a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumRangeFrom, sumRangeFrom, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h k (Nat.lt_succ_self k)]

theorem sumRange_const (c n : Nat) : sumRange (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, ih, Nat.succ_mul]

theorem sumRangeFrom_const (c a k : Nat) : sumRangeFrom (fun _ => c) a k = k * c := by
  induction k with
  | zero => simp [sumRangeFrom]
  | succ k ih => rw [sumRangeFrom, ih, Nat.succ_mul]

theorem sumRange_zero (m : Nat → Nat) (n : Nat) (h : ∀ i < n, m i = 0) : sumRange m n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRangeFrom_zero (m : Nat → Nat) (a k : Nat) (h : ∀ j < k, m (a + j) = 0) :
    sumRangeFrom m a k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumRangeFrom, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-- `∑_{i<a+k} = ∑_{i<a} + ∑_{a ≤ i < a+k}`. -/
theorem sumRange_split (m : Nat → Nat) (a k : Nat) :
    sumRange m (a + k) = sumRange m a + sumRangeFrom m a k := by
  induction k generalizing a with
  | zero => simp [sumRangeFrom]
  | succ k ih =>
    rw [Nat.add_succ, sumRange, sumRangeFrom, ih a]
    omega

/-- A function that is `c` at `v` only sums to `c` over a range containing
`v`. -/
theorem sumRange_single (v c n : Nat) (h : v < n) :
    sumRange (fun i => if i = v then c else 0) n = c := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    rw [sumRange]
    by_cases hv : v = n
    · have hz : sumRange (fun i => if i = v then c else 0) n = 0 :=
        sumRange_zero _ _ fun i hi => by
          have hne : i ≠ v := by rw [hv]; exact Nat.ne_of_lt hi
          simp [hne]
      rw [hv] at hz ⊢
      simp [hz]
    · have hv' : ¬ (n = v) := fun e => hv e.symm
      have hz : (if n = v then c else 0) = 0 := by simp [hv']
      rw [hz, ih v (by omega), Nat.add_zero]

/-- The sum of a function that is `c` on the window `[lo, hi]` and `0`
elsewhere, over `[0, n)`, when the window lies inside `[0, n)`. -/
theorem sumRange_window (lo hi c n : Nat) (h1 : lo ≤ hi) (h2 : hi < n) :
    sumRange (fun i => if lo ≤ i ∧ i ≤ hi then c else 0) n = c * (hi + 1 - lo) := by
  have hn : n = (hi + 1) + (n - (hi + 1)) := by omega
  have hmid : hi + 1 = lo + (hi + 1 - lo) := by omega
  have hB : sumRangeFrom (fun i => if lo ≤ i ∧ i ≤ hi then c else 0) (hi + 1)
      (n - (hi + 1)) = 0 :=
    sumRangeFrom_zero _ _ _ fun j _ => by
      have : ¬ (hi + 1 + j ≤ hi) := by omega
      simp [this]
  have hA : sumRange (fun i => if lo ≤ i ∧ i ≤ hi then c else 0) (hi + 1) =
      sumRange (fun i => if lo ≤ i ∧ i ≤ hi then c else 0) lo +
      sumRangeFrom (fun i => if lo ≤ i ∧ i ≤ hi then c else 0) lo (hi + 1 - lo) := by
    have h1 := sumRange_split (fun i => if lo ≤ i ∧ i ≤ hi then c else 0) lo (hi + 1 - lo)
    rw [← hmid] at h1
    exact h1
  have hA1 : sumRange (fun i => if lo ≤ i ∧ i ≤ hi then c else 0) lo = 0 :=
    sumRange_zero _ _ fun i hi => by simp [Nat.not_le.mpr hi]
  have hA2 : sumRangeFrom (fun i => if lo ≤ i ∧ i ≤ hi then c else 0) lo (hi + 1 - lo) =
      c * (hi + 1 - lo) := by
    rw [sumRangeFrom_congr (fun i => if lo ≤ i ∧ i ≤ hi then c else 0) (fun _ => c) _ _
      (fun j hj => by
        have : lo + j ≤ hi := by omega
        simp [Nat.le_add_right lo j, this])]
    rw [sumRangeFrom_const, Nat.mul_comm]
  rw [hn, sumRange_split, hB, hA, hA1, hA2]
  omega

theorem sumRange_distrib (g h : Nat → Nat) (n : Nat) :
    sumRange (fun i => g i + h i) n = sumRange g n + sumRange h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange, sumRange, sumRange, ih]; omega

/-- Finite sums commute. -/
theorem sumRange_swap (m : Nat → Nat → Nat) (a b : Nat) :
    sumRange (fun j => sumRange (m j) a) b = sumRange (fun i => sumRange (fun j => m j i) b) a := by
  induction b generalizing a with
  | zero =>
    simp only [sumRange]
    rw [sumRange_zero _ _ (fun i _ => rfl)]
  | succ b ih =>
    have hinner : ∀ i, sumRange (fun j => m j i) (b + 1) = sumRange (fun j => m j i) b + m b i :=
      fun i => by rw [sumRange]
    rw [sumRange_congr (fun i => sumRange (fun j => m j i) (b + 1))
      (fun i => sumRange (fun j => m j i) b + m b i) a (fun i _ => hinner i), sumRange_distrib]
    rw [sumRange, ih]

/-- The number of integers in `[lo, hi]` when `lo ≤ hi`. -/
def width (lo hi : Nat) : Nat := hi + 1 - lo

theorem width_pos (lo hi : Nat) (h : lo ≤ hi) : 0 < width lo hi := by
  unfold width; omega

/-- The event "the value lies in `[lo, hi]`". -/
def inRange (lo hi : Nat) : Nat → Bool := fun i => decide (lo ≤ i ∧ i ≤ hi)

/-- A finite probability distribution over values `Nat`, given by a counting
measure: `weight v` is the number of sample points delivering `v`; no sample
point delivers a value `≥ supportLen`; the sample space is nonempty. -/
structure CountDist where
  /-- Number of sample points delivering each value. -/
  weight : Nat → Nat
  /-- Values `≥ supportLen` have no sample points. -/
  supportLen : Nat
  /-- No sample point delivers a value `≥ supportLen`. -/
  zero_beyond : ∀ i, supportLen ≤ i → weight i = 0
  /-- The sample space is nonempty. -/
  total_pos : 0 < sumRange weight supportLen

/-- The total number of sample points. -/
def CountDist.total (D : CountDist) : Nat := sumRange D.weight D.supportLen

/-- The number of sample points whose value satisfies `E`. -/
def CountDist.mass (D : CountDist) (E : Nat → Bool) : Nat :=
  sumRange (fun i => if E i then D.weight i else 0) D.supportLen

theorem CountDist.total_pos' (D : CountDist) : 0 < D.total := D.total_pos

/-- The probability that a value drawn from `D` satisfies `E`, as an exact
fraction (numerator, denominator). -/
def CountDist.prob (D : CountDist) (E : Nat → Bool) : Nat × Nat := (D.mass E, D.total)

/-- At most all sample points satisfy an event. -/
theorem CountDist.mass_le_total (D : CountDist) (E : Nat → Bool) : D.mass E ≤ D.total := by
  unfold mass total
  induction D.supportLen with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange, sumRange]
    split <;> omega

/-- The whole space has probability one. -/
theorem CountDist.prob_true (D : CountDist) : D.prob (fun _ => true) = (D.total, D.total) := by
  simp [prob, mass, total]

/-- The empty event has probability zero. -/
theorem CountDist.mass_false (D : CountDist) : D.mass (fun _ => false) = 0 := by
  unfold mass; exact sumRange_zero _ _ (fun i _ => rfl)

/-- A value outside the support has no sample points. -/
theorem CountDist.weight_zero (D : CountDist) (i : Nat) (h : D.supportLen ≤ i) : D.weight i = 0 :=
  D.zero_beyond i h

/-- The mass of a single value is its weight. -/
theorem CountDist.mass_eq (D : CountDist) (v : Nat) : D.mass (fun i => i = v) = D.weight v := by
  unfold mass
  rw [sumRange_congr (fun i => if (fun i => decide (i = v)) i = true then D.weight i else 0)
    (fun i => if i = v then D.weight i else 0) _ (fun i _ => by simp)]
  by_cases hv : v < D.supportLen
  · calc sumRange (fun i => if i = v then D.weight i else 0) D.supportLen
        = sumRange (fun i => if i = v then D.weight v else 0) D.supportLen :=
          sumRange_congr _ _ _ fun i _ => by by_cases h : i = v <;> simp [h]
      _ = D.weight v := sumRange_single _ _ _ hv
  · have hz : D.weight v = 0 := D.zero_beyond v (by omega)
    rw [hz]
    exact sumRange_zero _ _ fun i hi => by
      have hne : i ≠ v := by omega
      simp [hne]

/-- Two events that agree on the support have the same mass. -/
theorem CountDist.mass_congr (D : CountDist) (E E' : Nat → Bool)
    (h : ∀ i < D.supportLen, E i = E' i) : D.mass E = D.mass E' := by
  unfold mass
  exact sumRange_congr _ _ _ fun i hi => by rw [h i hi]

/-- The mass of an event that contains every value with a sample point is
the total. -/
theorem CountDist.mass_all (D : CountDist) (E : Nat → Bool)
    (h : ∀ i < D.supportLen, 0 < D.weight i → E i = true) : D.mass E = D.total := by
  unfold mass total
  refine sumRange_congr _ _ _ fun i hi => ?_
  by_cases hE : E i = true
  · simp [hE]
  · have hz : D.weight i = 0 := by
      by_cases hp : 0 < D.weight i
      · exact absurd (h i hi hp) hE
      · omega
    simp [hE, hz]

/-- The mass of a window `[lo, hi)` under a constant weight `c` on the
support. -/
theorem CountDist.mass_window_const (D : CountDist) (c lo hi : Nat)
    (h : ∀ i < D.supportLen, D.weight i = c) (hlo : lo ≤ hi) (hhi : hi ≤ D.supportLen) :
    D.mass (fun i => decide (lo ≤ i ∧ i < hi)) = c * (hi - lo) := by
  by_cases h0 : hi = 0
  · subst h0
    have : lo = 0 := Nat.eq_zero_of_le_zero hlo
    subst this
    simp only [mass]
    exact sumRange_zero _ _ (fun i _ => rfl)
  have hi1 : 1 ≤ hi := by omega
  unfold mass
  rw [sumRange_congr
    (fun i => if decide (lo ≤ i ∧ i < hi) = true then D.weight i else 0)
    (fun i => if lo ≤ i ∧ i ≤ hi - 1 then c else 0) _ (fun i hi' => by
      rw [h i hi']
      by_cases hc : lo ≤ i ∧ i < hi
      · have hle : i ≤ hi - 1 := by omega
        simp [hc, hle]
      · have hne : ¬ (lo ≤ i ∧ i ≤ hi - 1) := by
          rintro ⟨h1, h2⟩
          exact hc ⟨h1, by omega⟩
        simp [hc, hne])]
  by_cases hlt : lo < hi
  · have hEq : hi - 1 + 1 - lo = hi - lo := by omega
    rw [sumRange_window lo (hi - 1) c D.supportLen (by omega) (by omega), hEq]
  · have : hi - lo = 0 := by omega
    rw [this, Nat.mul_zero]
    refine sumRange_zero _ _ fun i _ => ?_
    split
    · exfalso; omega
    · rfl

/-- A distribution is *uniform on `[lo, hi]`*: every value in the interval
has the same number of sample points and no sample point delivers a value
outside it ([rand.req.urng]/1: "each value in the range of possible results
has (ideally) equal probability of being returned"). -/
structure CountDist.Uniform (D : CountDist) (lo hi : Nat) : Prop where
  /-- The range is nonempty. -/
  nonempty : lo ≤ hi
  /-- Values in the range are equiprobable. -/
  equiprobable : ∀ i j, lo ≤ i → i ≤ hi → lo ≤ j → j ≤ hi → D.weight i = D.weight j
  /-- No sample point delivers a value outside the range. -/
  supported : ∀ i, 0 < D.weight i → lo ≤ i ∧ i ≤ hi

namespace CountDist.Uniform

variable {D : CountDist} {lo hi : Nat}

/-- The range lies within the support. -/
theorem hi_lt (h : D.Uniform lo hi) : hi < D.supportLen := by
  by_cases hc : hi < D.supportLen
  · exact hc
  have hne := h.nonempty
  have hw : ∀ i, D.weight i = 0 := by
    intro i
    by_cases hi' : 0 < D.weight i
    · obtain ⟨h1, h2⟩ := h.supported i hi'
      have hlt : i < D.supportLen := by
        by_cases hs : i < D.supportLen
        · exact hs
        · rw [D.zero_beyond i (by omega)] at hi'; omega
      by_cases hls : lo ≤ D.supportLen
      · have hs : D.weight D.supportLen = D.weight lo :=
          h.equiprobable D.supportLen lo hls (by omega) (Nat.le_refl lo) hne
        rw [D.zero_beyond _ (Nat.le_refl _)] at hs
        rw [h.equiprobable i lo h1 h2 (Nat.le_refl lo) hne, hs]
      · omega
    · omega
  have := D.total_pos
  unfold total at this
  rw [sumRange_zero _ _ (fun i _ => hw i)] at this
  omega

/-- Every value in the range has a sample point. -/
theorem weight_pos (h : D.Uniform lo hi) : 0 < D.weight lo := by
  by_cases hc : 0 < D.weight lo
  · exact hc
  have hw : ∀ i, D.weight i = 0 := by
    intro i
    by_cases hi' : 0 < D.weight i
    · obtain ⟨h1, h2⟩ := h.supported i hi'
      rw [h.equiprobable i lo h1 h2 (Nat.le_refl lo) h.nonempty]
      omega
    · omega
  have := D.total_pos
  unfold total at this
  rw [sumRange_zero _ _ (fun i _ => hw i)] at this
  omega

/-- All sample points deliver values in `[lo, hi]`: the range has probability
one. -/
theorem mass_range (h : D.Uniform lo hi) : D.mass (inRange lo hi) = D.total :=
  D.mass_all _ fun i _ hw => by
    obtain ⟨h1, h2⟩ := h.supported i hw
    simp [inRange, h1, h2]

/-- The total number of sample points is the common weight times the width of
the range. -/
theorem mass_window (h : D.Uniform lo hi) : D.total = D.weight lo * width lo hi := by
  unfold width total
  have hcongr := sumRange_congr D.weight (fun i => if lo ≤ i ∧ i ≤ hi then D.weight lo else 0)
    D.supportLen (fun i _ => by
      by_cases hc : lo ≤ i ∧ i ≤ hi
      · simp [hc, h.equiprobable i lo hc.1 hc.2 (Nat.le_refl lo) h.nonempty]
      · have hz : D.weight i = 0 := by
          by_cases hp : 0 < D.weight i
          · exact absurd (h.supported i hp) hc
          · omega
        simp [hc, hz])
  rw [hcongr, sumRange_window lo hi _ _ h.nonempty (hi_lt h)]

/-- Each value of the range has probability `1 / width lo hi`: its mass times
the width equals the total number of sample points. -/
theorem prob_value (h : D.Uniform lo hi) (v : Nat) (hv : lo ≤ v ∧ v ≤ hi) :
    D.mass (fun i => i = v) * width lo hi = D.total := by
  rw [D.mass_eq, h.equiprobable v lo hv.1 hv.2 (Nat.le_refl lo) h.nonempty, mass_window h]

/-- The probability of the range is one (as a fraction). -/
theorem prob_range (h : D.Uniform lo hi) : D.prob (inRange lo hi) = (D.total, D.total) := by
  rw [prob, mass_range h]

/-- Any event that is a union of `m` values of the range, each satisfying `E`,
has mass `m` times the common weight; stated for the indicator constant case:
if `E` holds exactly on a window of `m` values inside the range, the mass is
`weight lo * m`. -/
theorem mass_window_of_range (h : D.Uniform lo hi) (a b : Nat) (hab : a ≤ b) (ha : lo ≤ a)
    (hb : b ≤ hi) (E : Nat → Bool) (hE : ∀ i < D.supportLen, E i = decide (a ≤ i ∧ i ≤ b)) :
    D.mass E = D.weight lo * width a b := by
  rw [D.mass_congr E (fun i => decide (a ≤ i ∧ i ≤ b)) hE]
  unfold mass
  rw [sumRange_congr (fun i => if decide (a ≤ i ∧ i ≤ b) = true then D.weight i else 0)
    (fun i => if a ≤ i ∧ i ≤ b then D.weight lo else 0) _ (fun i _ => by
      by_cases hc : a ≤ i ∧ i ≤ b
      · simp [hc, h.equiprobable i lo (Nat.le_trans ha hc.1) (Nat.le_trans hc.2 hb)
          (Nat.le_refl lo) h.nonempty]
      · simp [hc])]
  exact sumRange_window a b _ _ hab (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hb) (hi_lt h))

end CountDist.Uniform

end CppStd.Numerics.Part02
