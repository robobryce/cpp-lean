import CppStd.Numerics.Part02.Prob
import CppStd.Numerics.Part02.Util

/-!
# [rand.device]/6: "uniformly distributed between `min()` and `max()`"

[rand.device]/6 specifies the *distribution* of `operator()`. The abstract
device of `RandomDeviceImpl` ([rand.device]/1,/2,/6,/7) records the possible
outcomes as a relation; this file adds the probability model: for each state,
a counting-measure distribution (`CountDist`) over the values, whose sample
points are exactly the possible outcomes, and which is uniform on
`[min(), max()]`.
-/

namespace CppStd.Numerics.Part02

/-! ### [rand.device]/5, footnote: the entropy of a value distribution -/

/-- [rand.device]/5, footnote: the device entropy `S = -∑ Pᵢ · log Pᵢ` of a
counting-measure distribution, as an exact fraction. With `Pᵢ = wᵢ / N`,
`-log₂ Pᵢ = log₂ (N / wᵢ)`; sample points with `wᵢ = 0` contribute nothing. -/
def CountDist.shannon (D : CountDist) : Nat × Nat :=
  (sumRange (fun i => D.weight i * (D.total / D.weight i).log2) D.supportLen, D.total)

/-- For a uniform distribution on `[lo, hi]`, every value has probability
`1 / width lo hi`, so the entropy is `log₂ (width lo hi)` bits. -/
theorem CountDist.Uniform.shannon_eq {D : CountDist} {lo hi : Nat} (h : D.Uniform lo hi) :
    (D.shannon).1 = D.total * (width lo hi).log2 := by
  have hwpos := h.weight_pos
  have htot := h.mass_window
  unfold width at htot
  unfold shannon width
  rw [sumRange_congr _ (fun i => if lo ≤ i ∧ i ≤ hi then D.weight lo * (hi + 1 - lo).log2 else 0) _
    (fun i _ => by
      by_cases hc : lo ≤ i ∧ i ≤ hi
      · have hwi : D.weight i = D.weight lo := h.equiprobable i lo hc.1 hc.2 (Nat.le_refl _) h.nonempty
        rw [hwi]
        have hdiv : D.total / D.weight lo = hi + 1 - lo := by
          rw [htot, Nat.mul_div_cancel_left _ hwpos]
        rw [hdiv]
        simp [hc]
      · have hz : D.weight i = 0 := by
          by_cases hp : 0 < D.weight i
          · exact absurd (h.supported i hp) hc
          · omega
        simp [hc, hz])]
  rw [sumRange_window lo hi _ _ h.nonempty (h.hi_lt)]
  rw [Nat.mul_assoc, Nat.mul_comm (hi + 1 - lo).log2 (hi + 1 - lo), ← Nat.mul_assoc, ← htot]

/-! ### The distribution model of `random_device` -/

/-- [rand.device]/6 with /1: the distribution of the value delivered by
`operator()`. For each abstract state, `dist s` is the distribution of the
next value: a value has a sample point exactly when it is a possible outcome
(nondeterminism: several values may be possible from one state), and the
value is "uniformly distributed between `min()` and `max()` (inclusive)". -/
structure RandomDeviceDist (I : RandomDeviceImpl) where
  /-- The distribution of the next value, per state. -/
  dist : I.Source → CountDist
  /-- The sample points of `dist s` are the possible outcomes of `operator()`
  from state `s`. -/
  possible_iff : ∀ s v, 0 < (dist s).weight v ↔ ∃ s', I.Outcome s (.ok (v, s'))
  /-- [rand.device]/6: "uniformly distributed between `min()` and `max()`
  (inclusive)". -/
  uniform : ∀ s, (dist s).Uniform I.min I.max

namespace RandomDeviceDist

variable {I : RandomDeviceImpl}

/-- The width of the range `[min(), max()]` is `2^digits` values. -/
theorem width_min_max (I : RandomDeviceImpl) : width I.min I.max = 2 ^ I.digits := by
  unfold width RandomDeviceImpl.min RandomDeviceImpl.max
  have := (Nat.one_le_two_pow : 1 ≤ 2 ^ I.digits)
  omega

/-- The bound `max() ≥ 1` for at least one digit. -/
theorem max_pos (I : RandomDeviceImpl) (hd : 1 ≤ I.digits) : 1 ≤ I.max := by
  unfold RandomDeviceImpl.max
  have := Nat.one_lt_two_pow (by omega : I.digits ≠ 0)
  omega

/-- [rand.device]/6: the value lies in `[min(), max()]` with probability one. -/
theorem prob_range (D : RandomDeviceDist I) (s : I.Source) :
    (D.dist s).prob (inRange I.min I.max) = ((D.dist s).total, (D.dist s).total) :=
  (D.uniform s).prob_range

/-- [rand.device]/6: each of the `2^digits` values has the same probability
`1 / 2^digits`: its mass times `2^digits` is the number of sample points. -/
theorem prob_value (D : RandomDeviceDist I) (s : I.Source) (v : Nat)
    (hv : I.min ≤ v ∧ v ≤ I.max) :
    (D.dist s).mass (fun i => i = v) * 2 ^ I.digits = (D.dist s).total := by
  rw [← width_min_max I]
  exact (D.uniform s).prob_value v hv

/-- [rand.device]/6: every value in the range has positive probability. -/
theorem weight_pos (D : RandomDeviceDist I) (s : I.Source) (v : Nat)
    (hv : I.min ≤ v ∧ v ≤ I.max) : 0 < (D.dist s).weight v := by
  have hwp := (D.uniform s).weight_pos
  rw [(D.uniform s).equiprobable v I.min hv.1 hv.2 (Nat.le_refl _) (D.uniform s).nonempty]
  exact hwp

/-- [rand.device]/6: every value in the range is a possible outcome (so the
relation `Outcome` is not "too narrow" for a uniform device). -/
theorem outcome_of_value (D : RandomDeviceDist I) (s : I.Source) (v : Nat)
    (hv : I.min ≤ v ∧ v ≤ I.max) : ∃ s', I.Outcome s (.ok (v, s')) :=
  (D.possible_iff s v).1 (D.weight_pos s v hv)

/-- [rand.device]/6: every outcome has positive probability and lies in the
range (the distribution is consistent with the *Returns* clause). -/
theorem outcome_in_range (D : RandomDeviceDist I) (s : I.Source) (v : Nat) (s' : I.Source)
    (h : I.Outcome s (.ok (v, s'))) : 0 < (D.dist s).weight v ∧ I.min ≤ v ∧ v ≤ I.max :=
  ⟨(D.possible_iff s v).2 ⟨s', h⟩, (D.uniform s).supported v ((D.possible_iff s v).2 ⟨s', h⟩)⟩

/-- [rand.device]/1,/6: a uniform device with at least two values is
nondeterministic: from every state, two distinct values are possible
outcomes. -/
theorem nondeterministic (D : RandomDeviceDist I) (hd : 1 ≤ I.digits) (s : I.Source) :
    ∃ v v' s' s'', v ≠ v' ∧ I.Outcome s (.ok (v, s')) ∧ I.Outcome s (.ok (v', s'')) := by
  have hmax := RandomDeviceDist.max_pos I hd
  obtain ⟨s₁, h₁⟩ := D.outcome_of_value s 0 ⟨Nat.zero_le _, Nat.le_of_lt hmax⟩
  obtain ⟨s₂, h₂⟩ := D.outcome_of_value s 1 ⟨by unfold RandomDeviceImpl.min; omega, by omega⟩
  exact ⟨0, 1, s₁, s₂, by decide, h₁, h₂⟩

/-- [rand.device]/2,/6: an implementation that employs a random number
engine is deterministic ([rand.req.eng]), so (with at least two values in the
range) its `operator()` cannot be uniformly distributed: a uniform
distribution would give every value of the range a sample point, but only one
value can be produced from a given state. -/
theorem uniform_of_engine_absurd (D : RandomDeviceDist I) (hE : I.employsEngine = true)
    (hd : 1 ≤ I.digits) (s : I.Source) : False := by
  have hmax := RandomDeviceDist.max_pos I hd
  obtain ⟨v, s', hu⟩ := I.engine_deterministic hE s
  have hzero : ∀ v', v' ≠ v → (D.dist s).weight v' = 0 := by
    intro v' hne
    by_cases hp : 0 < (D.dist s).weight v'
    · obtain ⟨s'', ho⟩ := (D.possible_iff s v').1 hp
      have heq := hu _ ho
      rw [Except.ok.injEq, Prod.mk.injEq] at heq
      obtain ⟨heq, _⟩ := heq
      exact absurd heq hne
    · omega
  have h01 : (D.dist s).weight 0 = (D.dist s).weight 1 :=
    (D.uniform s).equiprobable 0 1 (by unfold RandomDeviceImpl.min; omega) (by omega)
      (by unfold RandomDeviceImpl.min; omega) (by omega)
  have hw : (D.dist s).weight I.min = 0 := by
    unfold RandomDeviceImpl.min
    by_cases hv : v = 0
    · rw [hv] at hzero
      rw [h01, hzero 1 (by decide)]
    · exact hzero 0 (fun e => hv e.symm)
  have hwp := (D.uniform s).weight_pos
  unfold RandomDeviceImpl.min at hw hwp
  omega

/-- [rand.device]/5,/6: the entropy of a uniform device is `log₂(max() + 1)
= digits` bits, the upper end of the range of `entropy()`. -/
theorem shannon_uniform (D : RandomDeviceDist I) (s : I.Source) :
    ((D.dist s).shannon).1 = (D.dist s).total * I.digits := by
  rw [(D.uniform s).shannon_eq, width_min_max I, Nat.log2_two_pow]

/-- [rand.device]/5, footnote: the footnote defines `entropy()` as the Shannon
entropy of the distribution of the values returned by `operator()`. -/
def RandomDeviceEntropyModel (I : RandomDeviceImpl) (D : RandomDeviceDist I) : Prop :=
  ∀ s, I.entropyNum s * (D.dist s).total = I.entropyDen s * ((D.dist s).shannon).1

/-- [rand.device]/5,/6: a uniform device whose `entropy()` is its Shannon
entropy returns exactly `digits = log₂(max() + 1)`. -/
theorem RandomDeviceEntropyModel.entropy_eq_digits {I : RandomDeviceImpl}
    {D : RandomDeviceDist I} (hM : RandomDeviceEntropyModel I D) (s : I.Source) :
    I.entropyNum s = I.digits * I.entropyDen s := by
  have h := hM s
  rw [D.shannon_uniform] at h
  have ht := (D.dist s).total_pos'
  refine Nat.eq_of_mul_eq_mul_right ht ?_
  rw [h]
  simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

end RandomDeviceDist

/-! ### A canonical uniform device -/

/-- [rand.device]/6: a device whose `operator()` may deliver any value of
`result_type` (each with one sample point): a single state, and every value
below `2^digits` is a possible outcome. -/
def uniformDevice (digits : Nat) : RandomDeviceImpl where
  digits := digits
  Exn := Empty
  Source := Unit
  defaultToken := "default"
  init := fun _ => .ok ()
  employsEngine := false
  Outcome := fun _ r => ∃ v, v < 2 ^ digits ∧ r = .ok (v, ())
  outcome_total := fun s => ⟨.ok (0, ()), ⟨0, ⟨Nat.zero_lt_of_lt (Nat.two_pow_pos digits), rfl⟩⟩⟩

  outcome_range := fun s v s' h => by
    obtain ⟨v', hv', hv⟩ := h
    rw [Except.ok.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, _⟩ := hv
    omega
  engine_deterministic := fun h _ => absurd h (by decide)
  entropyNum := fun _ => digits
  entropyDen := fun _ => 1
  entropyDen_pos := fun _ => Nat.one_pos
  entropy_engine := fun h _ => absurd h (by decide)
  entropy_range := fun s => by rw [Nat.mul_one]; exact Nat.le_refl _

/-- The distribution of `uniformDevice`: one sample point per value of
`result_type`. -/
def uniformDeviceDist (digits : Nat) : CountDist where
  weight := fun v => if v < 2 ^ digits then 1 else 0
  supportLen := 2 ^ digits
  zero_beyond := fun i h => by simp [Nat.not_lt.mpr h]
  total_pos := by
    have h : sumRange (fun v => if v < 2 ^ digits then 1 else 0) (2 ^ digits) =
        sumRange (fun _ => 1) (2 ^ digits) :=
      sumRange_congr _ _ _ (fun i hi => by simp [Nat.lt_of_lt_of_le hi (Nat.le_refl _)])
    rw [h, sumRange_const]
    have := (Nat.one_le_two_pow : 1 ≤ 2 ^ digits)
    omega

theorem uniformDeviceDist_total (digits : Nat) : (uniformDeviceDist digits).total = 2 ^ digits := by
  have h : (uniformDeviceDist digits).total = sumRange (fun _ => 1) (2 ^ digits) := by
    unfold CountDist.total uniformDeviceDist
    rw [sumRange_congr _ (fun _ => 1) _ (fun i hi => by
      simp [Nat.lt_of_lt_of_le hi (Nat.le_refl _)])]
  rw [h, sumRange_const]
  omega

theorem uniformDeviceDist_weight (digits : Nat) (v : Nat) :
    (uniformDeviceDist digits).weight v = if v < 2 ^ digits then 1 else 0 := rfl

theorem uniformDeviceDist_weight_pos (digits : Nat) (v : Nat) :
    0 < (uniformDeviceDist digits).weight v ↔ v < 2 ^ digits := by
  rw [uniformDeviceDist_weight]
  by_cases hv : v < 2 ^ digits <;> simp [hv]

/-- The single state of `uniformDevice`. -/
def uniformDeviceState (digits : Nat) : (uniformDevice digits).Source := ()

/-- [rand.device]/6: a value is a possible outcome of `uniformDevice` exactly
when it is below `2^digits`. -/
theorem uniformDevice_possible (digits : Nat) (v : Nat) :
    (∃ s', (uniformDevice digits).Outcome s' (.ok (v, s'))) ↔ v < 2 ^ digits := by
  constructor
  · intro ⟨s', v', hv, he⟩
    have hs : s' = () := by cases s'; rfl
    subst hs
    have heq : (v, ()) = (v', ()) := Except.ok.inj he
    have hv' : v = v' := congrArg Prod.fst heq
    rw [hv']; exact hv
  · intro hv
    exact ⟨(), v, ⟨hv, rfl⟩⟩

/-- [rand.device]/6: `uniformDevice` with its uniform distribution: the
possible values are exactly the possible outcomes, and they are uniformly
distributed. -/
def uniformDeviceModel (digits : Nat) : RandomDeviceDist (uniformDevice digits) where
  dist := fun _ => uniformDeviceDist digits
  possible_iff := by
    intro s v
    rw [uniformDeviceDist_weight_pos]
    exact (uniformDevice_possible digits v).symm
  uniform := by
    intro s
    have hm : (uniformDevice digits).max = 2 ^ digits - 1 := rfl
    have hmin : (uniformDevice digits).min = 0 := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hm, hmin]
      have := (Nat.one_le_two_pow : 1 ≤ 2 ^ digits)
      omega
    · have hlt : ∀ i, i ≤ (uniformDevice digits).max → i < 2 ^ digits := by
        intro i hij
        have hle : i ≤ 2 ^ digits - 1 := Nat.le_trans hij (Nat.le_of_eq hm)
        have hsucc : 2 ^ digits - 1 + 1 = 2 ^ digits := by
          have := (Nat.one_le_two_pow : 1 ≤ 2 ^ digits)
          omega
        have hs : i < (2 ^ digits - 1).succ := Nat.lt_succ_of_le hle
        rw [Nat.succ_eq_add_one, hsucc] at hs
        exact hs
      intro i j _ hij _ hjj
      rw [uniformDeviceDist_weight, uniformDeviceDist_weight]
      simp [hlt i hij, hlt j hjj]
    · intro i hi
      rw [uniformDeviceDist_weight_pos] at hi
      refine ⟨by rw [hmin]; omega, ?_⟩
      rw [hm]
      omega

/-- [rand.device]/5,/6: `uniformDevice` reports `entropy() == digits`, the
entropy of its uniform distribution. -/
theorem uniformDevice_entropyModel (digits : Nat) :
    RandomDeviceDist.RandomDeviceEntropyModel (uniformDevice digits) (uniformDeviceModel digits) := by
  intro s
  have hs : ((uniformDeviceDist digits).shannon).1 = (uniformDeviceDist digits).total * digits :=
    (uniformDeviceModel digits).shannon_uniform s
  show (uniformDevice digits).entropyNum s * (uniformDeviceDist digits).total =
    (uniformDevice digits).entropyDen s * ((uniformDeviceDist digits).shannon).1
  rw [hs]
  rw [show (uniformDevice digits).entropyNum s = digits from rfl,
    show (uniformDevice digits).entropyDen s = 1 from rfl, Nat.one_mul, Nat.mul_comm]

-- [rand.device]/6: the uniform device over a small `result_type` (4 digits):
-- each of the 16 values has probability 1 / 16 and `entropy() == 4`.
#guard ((uniformDeviceModel 4).dist ()).mass (fun i => i = 5) = 1
#guard ((uniformDeviceModel 4).dist ()).mass (inRange 0 15) = 16
#guard ((uniformDeviceModel 4).dist ()).total = 16
#guard (((uniformDeviceModel 4).dist ()).shannon).1 = 64
#guard (uniformDevice 4).entropyNum () = 4
#guard ((uniformDeviceDist 4).weight 7, (uniformDeviceDist 4).weight 16) = (1, 0)

/-- [rand.device]/2: the values of `minstd_rand0` fit in 32 bits. -/
theorem minstd_rand0_call_le (x : (minstd_rand0).State) :
    ((minstd_rand0).call x).1 ≤ 2 ^ 32 - 1 := by
  have hwt : (minstd_rand0 (d32 := 32)).WellTyped := by decide
  have h := minstd_rand0.call_le_max hwt x
  unfold LcgParams.max at h
  have hd : (minstd_rand0).digits = 32 := rfl
  have hm : (minstd_rand0).m = 2147483647 := rfl
  rw [hd, hm] at h
  have hmod : (2147483647 + 2 ^ 32 - 1) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
  omega

/-- [rand.device]/2: a device employing an engine (minstd_rand0 over 32 bits)
-- employs an engine, so it is not uniform (uniform_of_engine_absurd). -/
def ofMinstd : RandomDeviceImpl :=
  RandomDeviceImpl.ofEngine (minstd_rand0).engine 32 minstd_rand0_call_le (fun _ => 1)

#guard ofMinstd.employsEngine = true
#guard (ofMinstd.init "default").toOption.map ofMinstd.entropyNum = some 0

end CppStd.Numerics.Part02
