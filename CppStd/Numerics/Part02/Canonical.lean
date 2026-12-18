import CppStd.Numerics.Part02.Prob
import CppStd.Numerics.Part02.Util

/-!
# [rand.util.canonical]/6: "results are distributed as uniformly as possible"

The note says: if the values `gᵢ` produced by `g` are uniformly distributed,
`generate_canonical`'s results are distributed as uniformly as possible.
Over the model of [rand.util.canonical]/1–5 (`CanonicalParams`,
`GenerateCanonical`) this file makes that precise with the counting-measure
probability model of `Prob`:

* an *attempt* draws `k` values; since `S` ([rand.gencanonical]) is a
  bijection between the `R^k` tuples of values and `[0, R^k)`, uniformly
  distributed (independent) values make `S` uniform on `[0, R^k)`
  (`AttemptDist`);
* the accepted values `S < x·r^d` split into exactly `x` preimages per
  result `⌊S / x⌋ ∈ [0, r^d)`, so the results are *exactly* uniform on the
  `r^d` values `m / r^d` of `[0, 1)` (`ResultDist`);
* the rejection is necessary: without it (any function of `S` alone), the
  `R^k` equally likely values cannot be split evenly among `r^d` results
  unless `r^d ∣ R^k` (`rejection_necessary`), and the rejected mass is less
  than `r^d`, i.e. a fraction below `r^d / R^k` of all attempts;
* the result `m / r^d` with `m < r^d` is exactly representable in a
  floating-point type with radix `r` and at least `d` digits (`RealTypeModel`),
  which is what `RealType` denotes.
-/

namespace CppStd.Numerics.Part02

/-! ### Packing digits is injective -/

/-- Distinct sequences of fewer than `B` digits denote distinct numbers. -/
theorem packBase_inj (B : Nat) (hB : 0 < B) : ∀ (as bs : List Nat), as.length = bs.length →
    (∀ a ∈ as, a < B) → (∀ a ∈ bs, a < B) → packBase B as = packBase B bs → as = bs := by
  intro as
  induction as with
  | nil =>
    intro bs hlen _ _ _
    cases bs with
    | nil => rfl
    | cons b bs => simp [List.length_cons] at hlen
  | cons a as ih =>
    intro bs hlen ha hb heq
    cases bs with
    | nil => simp [List.length_cons] at hlen
    | cons b bs =>
      simp only [packBase, List.length_cons, Nat.succ.injEq] at hlen heq
      have hmod : a % B = b % B := by
        have h1 : (a + B * packBase B as) % B = a % B := Nat.add_mul_mod_self_left a B (packBase B as)
        have h2 : (b + B * packBase B bs) % B = b % B := Nat.add_mul_mod_self_left b B (packBase B bs)
        rw [heq, h2] at h1
        exact h1.symm
      have hab : a = b := by
        have ha' : a % B = a := Nat.mod_eq_of_lt (ha a (List.mem_cons_self ..))
        have hb' : b % B = b := Nat.mod_eq_of_lt (hb b (List.mem_cons_self ..))
        rw [ha', hb'] at hmod
        exact hmod
      subst hab
      have hrest : B * packBase B as = B * packBase B bs := Nat.add_left_cancel heq
      have hpack : packBase B as = packBase B bs := Nat.mul_left_cancel hB hrest
      have := ih bs hlen (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hpack
      rw [this]

/-! ### The attempt sample space -/

namespace CanonicalParams

variable (P : CanonicalParams)

/-- [rand.util.canonical]/1: the `k` values drawn in an attempt, as the
digits of `S` shifted into `[g.min(), g.max()]`: the inverse of `P.S`. -/
def tupleOf (S : Nat) : List Nat := (unpackBase P.R P.k S).map (· + P.gmin)

theorem tupleOf_length (S : Nat) : (P.tupleOf S).length = P.k := by
  rw [tupleOf, List.length_map, unpackBase_length]

theorem tupleOf_mem (S : Nat) (hR : 0 < P.R) (h : P.gmin ≤ P.gmax) :
    ∀ v ∈ P.tupleOf S, P.gmin ≤ v ∧ v ≤ P.gmax := by
  intro v hv
  rw [tupleOf, List.mem_map] at hv
  obtain ⟨d, hd, rfl⟩ := hv
  have hdlt := unpackBase_lt P.R P.k S hR d hd
  refine ⟨Nat.le_add_left _ _, ?_⟩
  unfold CanonicalParams.R at hdlt
  omega

/-- [rand.gencanonical]: `S` of the tuple of `S` is `S` itself. -/
theorem S_tupleOf (s : Nat) : P.S (P.tupleOf s) = s % P.R ^ P.k := by
  have hS : P.S (P.tupleOf s) = packBase P.R ((unpackBase P.R P.k s).map (fun d => (d + P.gmin) - P.gmin)) := by
    simp only [tupleOf, CanonicalParams.S, List.map_map, Function.comp_def]
  rw [hS]
  have h : ∀ d ∈ unpackBase P.R P.k s, (d + P.gmin) - P.gmin = id d := fun d _ => by simp
  rw [List.map_congr_left h, List.map_id]
  exact packBase_unpackBase P.R P.k s

/-- For `S < R^k`, `tupleOf S` is the unique tuple with `S` as its packed
value. -/
theorem S_tupleOf_lt (s : Nat) (hS : s < P.R ^ P.k) : P.S (P.tupleOf s) = s := by
  rw [S_tupleOf, Nat.mod_eq_of_lt hS]

/-- Every tuple of `k` values in `[g.min(), g.max()]` is the tuple of its
packed value `S`: `S` is a bijection between tuples and `[0, R^k)`. -/
theorem tupleOf_S (gs : List Nat) (hlen : gs.length = P.k)
    (hgs : ∀ v ∈ gs, P.gmin ≤ v ∧ v ≤ P.gmax) : P.tupleOf (P.S gs) = gs := by
  have hR : 0 < P.R := by unfold CanonicalParams.R; omega
  have hdigits : ∀ d ∈ gs.map (· - P.gmin), d < P.R := by
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨v, hv, rfl⟩ := hd
    obtain ⟨h1, h2⟩ := hgs v hv
    unfold CanonicalParams.R
    omega
  have hS : P.S gs < P.R ^ P.k := by
    have := P.S_lt gs (fun v hv => (hgs v hv).2)
    rw [hlen] at this
    exact this
  have hp := packBase_unpackBase P.R P.k (P.S gs)
  rw [Nat.mod_eq_of_lt hS] at hp
  have hd : unpackBase P.R P.k (P.S gs) = gs.map (· - P.gmin) := by
    refine packBase_inj P.R hR _ _ ?_ (unpackBase_lt P.R P.k _ hR) hdigits ?_
    · rw [unpackBase_length, List.length_map, hlen]
    · rw [hp]; rfl
  unfold tupleOf
  rw [hd, List.map_map]
  show List.map (fun x => x - P.gmin + P.gmin) gs = gs
  have hcgr : ∀ v ∈ gs, (fun x => x - P.gmin + P.gmin) v = id v :=
    fun v hv => Nat.sub_add_cancel (hgs v hv).1
  rw [List.map_congr_left hcgr]
  exact List.map_id gs

end CanonicalParams

/-! ### [rand.util.canonical]/6: uniformly distributed `gᵢ` make `S` uniform -/

/-- `R = g.max() - g.min() + 1 ≥ 1` always holds. -/
theorem CanonicalParams.R_pos (P : CanonicalParams) : 0 < P.R := by
  unfold CanonicalParams.R; omega

/-- The distribution of `S` over an attempt when each of the `k` invocations
of `g` delivers a value with the same number `c > 0` of sample points (the
hypothesis of [rand.util.canonical]/6, "the values `gᵢ` produced by `g` are
uniformly distributed"), independently: every tuple has weight `c^k`, and by
the bijection `S` every `S < R^k` has weight `c^k`. -/
def AttemptDist (P : CanonicalParams) (c : Nat) (hc : 0 < c) : CountDist where
  weight := fun S => if S < P.R ^ P.k then c ^ P.k else 0
  supportLen := P.R ^ P.k
  zero_beyond := fun i h => by simp [Nat.not_lt.mpr h]
  total_pos := by
    have hRk : 0 < P.R ^ P.k := Nat.pow_pos P.R_pos
    have h := sumRange_congr (fun S => if S < P.R ^ P.k then c ^ P.k else 0) (fun _ => c ^ P.k)
      (P.R ^ P.k) (fun S hS => by simp [hS])
    show 0 < sumRange _ _
    rw [h, sumRange_const]
    exact Nat.mul_pos hRk (Nat.pow_pos hc)

namespace AttemptDist

variable {P : CanonicalParams} {c : Nat} (hc : 0 < c)

theorem weight_lt (S : Nat) (hS : S < P.R ^ P.k) :
    (AttemptDist P c hc).weight S = c ^ P.k := by simp [AttemptDist, hS]

theorem weight_ge (S : Nat) (hS : P.R ^ P.k ≤ S) : (AttemptDist P c hc).weight S = 0 := by
  simp [AttemptDist, Nat.not_lt.mpr hS]

/-- [rand.util.canonical]/6: with uniformly distributed `gᵢ`, `S` is uniform
on `[0, R^k)`. -/
theorem uniform (P : CanonicalParams) (hc : 0 < c) : (AttemptDist P c hc).Uniform 0 (P.R ^ P.k - 1) := by
  have hRk : 0 < P.R ^ P.k := Nat.pow_pos P.R_pos
  refine ⟨by omega, ?_, ?_⟩
  · intro i j hi _ hj _
    rw [weight_lt hc i (by omega), weight_lt hc j (by omega)]
  · intro i hi
    by_cases h : i < P.R ^ P.k
    · exact ⟨Nat.zero_le _, by omega⟩
    · rw [weight_ge hc i (by omega)] at hi; omega

/-- The total number of sample points of an attempt. -/
theorem total_eq : (AttemptDist P c hc).total = P.R ^ P.k * c ^ P.k := by
  have h := (uniform P hc).mass_window
  unfold width at h
  have hRk : 0 < P.R ^ P.k := Nat.pow_pos P.R_pos
  rw [weight_lt hc 0 (by omega)] at h
  have hw : P.R ^ P.k - 1 + 1 - 0 = P.R ^ P.k := by omega
  rw [h, hw]
  exact Nat.mul_comm (c ^ P.k) (P.R ^ P.k)

/-- [rand.util.canonical]/1,/6: every packed value `S < R^k` (i.e. every
tuple of values, by the bijection `S`) has probability `1 / R^k`. -/
theorem prob_S (P : CanonicalParams) (hc : 0 < c) (S : Nat) (hS : S < P.R ^ P.k) :
    (AttemptDist P c hc).mass (fun i => i = S) * P.R ^ P.k = (AttemptDist P c hc).total := by
  have hRk : 0 < P.R ^ P.k := Nat.pow_pos P.R_pos
  have h := (uniform P hc).prob_value S ⟨Nat.zero_le _, by omega⟩
  have hw : P.R ^ P.k - 1 + 1 - 0 = P.R ^ P.k := by omega
  unfold width at h
  rw [hw] at h
  exact h

end AttemptDist

/-- The weight of a tuple under independent draws with per-value weight `w`:
the product of the weights of its values. -/
def tupleWeight (w : Nat → Nat) (gs : List Nat) : Nat := gs.foldr (fun v acc => w v * acc) 1

/-- [rand.util.canonical]/6: when every value of `[g.min(), g.max()]` has the
same weight `c` ("the values `gᵢ` produced by `g` are uniformly distributed"),
every tuple of `k` such values has weight `c^k`. -/
theorem tupleWeight_uniform {g : CountDist} {lo hi : Nat} (h : g.Uniform lo hi) (gs : List Nat)
    (hgs : ∀ v ∈ gs, lo ≤ v ∧ v ≤ hi) : tupleWeight g.weight gs = (g.weight lo) ^ gs.length := by
  induction gs with
  | nil => rfl
  | cons a gs ih =>
    have ha : lo ≤ a ∧ a ≤ hi := hgs a (List.mem_cons_self ..)
    have hgs' : ∀ v ∈ gs, lo ≤ v ∧ v ≤ hi := fun v hv => hgs v (List.mem_cons_of_mem _ hv)
    show g.weight a * tupleWeight g.weight gs = (g.weight lo) ^ (gs.length + 1)
    rw [ih hgs', h.equiprobable a lo ha.1 ha.2 (Nat.le_refl _) h.nonempty, Nat.pow_succ]
    exact Nat.mul_comm _ _

/-- [rand.util.canonical]/6: the weight `AttemptDist` gives to `S` is the
weight of the corresponding tuple under the product of the per-value weights
of a uniform `g`. -/
theorem AttemptDist.weight_eq_tupleWeight {P : CanonicalParams} {g : CountDist}
    (h : g.Uniform P.gmin P.gmax) (hc : 0 < g.weight P.gmin) (S : Nat) (hS : S < P.R ^ P.k) :
    (AttemptDist P (g.weight P.gmin) hc).weight S = tupleWeight g.weight (P.tupleOf S) := by
  rw [weight_lt hc S hS, tupleWeight_uniform h _ (P.tupleOf_mem S P.R_pos h.nonempty),
    P.tupleOf_length]

/-! ### [rand.util.canonical]/2,/3,/6: the distribution of the results -/

namespace CanonicalParams

variable (P : CanonicalParams)

/-- Euclidean division, with the quotient first. -/
theorem div_add_mod' (a b : Nat) : a / b * b + a % b = a := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod a b

/-- `x · r^d ≤ R^k`: `x = ⌊R^k / r^d⌋`. -/
theorem mul_le (P : CanonicalParams) (_hV : P.Valid) : P.x * P.r ^ P.d ≤ P.R ^ P.k := by
  have hdm := div_add_mod' (P.R ^ P.k) (P.r ^ P.d)
  show P.R ^ P.k / P.r ^ P.d * P.r ^ P.d ≤ P.R ^ P.k
  calc P.R ^ P.k / P.r ^ P.d * P.r ^ P.d ≤ P.R ^ P.k / P.r ^ P.d * P.r ^ P.d + P.R ^ P.k % P.r ^ P.d :=
        Nat.le_add_right _ _
    _ = P.R ^ P.k := hdm

/-- The *rejected* mass of an attempt: fewer than `r^d` of the `R^k` packed
values. -/
theorem sub_mod (P : CanonicalParams) (_hV : P.Valid) :
    P.R ^ P.k - P.x * P.r ^ P.d = P.R ^ P.k % P.r ^ P.d := by
  have hdm := div_add_mod' (P.R ^ P.k) (P.r ^ P.d)
  show P.R ^ P.k - P.R ^ P.k / P.r ^ P.d * P.r ^ P.d = P.R ^ P.k % P.r ^ P.d
  refine Nat.sub_eq_of_eq_add ?_
  rw [Nat.add_comm]
  exact hdm.symm

/-- [rand.util.canonical]/2,/3: under a uniform attempt distribution, the
mass of the accepted values `S` with result `⌊S / x⌋ = j` is `c^k · x` for each
of the `r^d` possible results and `0` otherwise. -/
theorem result_mass (P : CanonicalParams) (c : Nat) (hc : 0 < c) (hV : P.Valid) (j : Nat) :
    (AttemptDist P c hc).mass (fun S => decide (S / P.x = j) ∧ decide (S < P.x * P.r ^ P.d)) =
      if j < P.r ^ P.d then c ^ P.k * P.x else 0 := by
  have hx : 0 < P.x := P.x_pos hV
  have hxrd := P.mul_le hV
  by_cases hj : j < P.r ^ P.d
  · have hmul : j * P.x + P.x ≤ P.x * P.r ^ P.d := by
      have h1 : (j + 1) * P.x ≤ P.r ^ P.d * P.x := Nat.mul_le_mul_right P.x (Nat.succ_le_of_lt hj)
      have h2 : (j + 1) * P.x = j * P.x + P.x := by rw [Nat.add_mul, Nat.one_mul]
      have h3 : P.r ^ P.d * P.x = P.x * P.r ^ P.d := Nat.mul_comm _ _
      rw [h2, h3] at h1
      exact h1
    rw [(AttemptDist P c hc).mass_congr _ (fun S => decide (j * P.x ≤ S ∧ S < j * P.x + P.x))
      (fun S _ => by
        by_cases h : S / P.x = j ∧ S < P.x * P.r ^ P.d
        · obtain ⟨hle, hge⟩ := (Nat.div_eq_iff hx).1 h.1
          have hw : j * P.x ≤ S ∧ S < j * P.x + P.x := by
            refine ⟨hle, Nat.lt_of_le_pred (by omega) ?_⟩
            rw [Nat.pred_eq_sub_one]
            exact hge
          simp [h, hw]
        · have hnw : ¬ (j * P.x ≤ S ∧ S < j * P.x + P.x) := by
            rintro ⟨hle, hlt⟩
            have hacc : S < P.x * P.r ^ P.d := Nat.lt_of_lt_of_le hlt hmul
            refine h ⟨(Nat.div_eq_iff hx).2 ⟨hle, ?_⟩, hacc⟩
            have hp := Nat.le_pred_of_lt hlt
            rw [Nat.pred_eq_sub_one] at hp
            exact hp
          simp [h, hnw])]
    rw [ite_eq_left hj]
    rw [(AttemptDist P c hc).mass_window_const (c ^ P.k) (j * P.x) (j * P.x + P.x)
      (fun S hS => AttemptDist.weight_lt hc S hS) (Nat.le_add_right _ _)
      (Nat.le_trans hmul hxrd)]
    have hEq : j * P.x + P.x - j * P.x = P.x := by omega
    rw [hEq]
  · rw [ite_eq_right hj]
    refine sumRange_zero _ _ fun S _ => ?_
    have hfalse : ¬ (S / P.x = j ∧ S < P.x * P.r ^ P.d) := by
      rintro ⟨h1, h2⟩
      have : S / P.x < P.r ^ P.d := by
        rw [Nat.div_lt_iff_lt_mul hx, Nat.mul_comm]
        exact h2
      rw [h1] at this
      omega
    simp [hfalse]

/-- [rand.util.canonical]/2,/3,/6: the distribution of the value returned by
`generate_canonical` when the values of `g` are uniformly distributed (each
has weight `c > 0`): the pushforward of `AttemptDist` under an accepted
`S ↦ ⌊S / x⌋`. -/
def ResultDist (P : CanonicalParams) (c : Nat) (hc : 0 < c) (hV : P.Valid) : CountDist where
  weight := fun j =>
    (AttemptDist P c hc).mass (fun S => decide (S / P.x = j) ∧ decide (S < P.x * P.r ^ P.d))
  supportLen := P.r ^ P.d
  zero_beyond := by
    intro j hj
    rw [P.result_mass c hc hV j, ite_eq_right (Nat.not_lt.mpr hj)]
  total_pos := by
    have hr : 0 < P.r ^ P.d := Nat.pow_pos (by have := hV.radix; omega)
    have hx : 0 < P.x := P.x_pos hV
    show 0 < sumRange _ _
    rw [sumRange_congr (fun j => (AttemptDist P c hc).mass
        (fun S => decide (S / P.x = j) ∧ decide (S < P.x * P.r ^ P.d))) (fun _ => c ^ P.k * P.x)
      (P.r ^ P.d) (fun j hj => by rw [P.result_mass c hc hV j, ite_eq_left hj]), sumRange_const]
    exact Nat.mul_pos hr (Nat.mul_pos (Nat.pow_pos hc) hx)

/-- [rand.util.canonical]/3,/6: each of the `r^d` results `m / r^d`,
`m < r^d`, has mass `c^k · x`. -/
theorem ResultDist.weight_eq (P : CanonicalParams) (c : Nat) (hc : 0 < c) (hV : P.Valid) (j : Nat) :
    (ResultDist P c hc hV).weight j = if j < P.r ^ P.d then c ^ P.k * P.x else 0 :=
  P.result_mass c hc hV j

/-- [rand.util.canonical]/6: the results are uniformly distributed on the
`r^d` values `0, …, r^d - 1` (i.e. on the fractions `m / r^d` of `[0, 1)`). -/
theorem ResultDist.uniform (P : CanonicalParams) (c : Nat) (hc : 0 < c) (hV : P.Valid) :
    (ResultDist P c hc hV).Uniform 0 (P.r ^ P.d - 1) := by
  have hr : 0 < P.r ^ P.d := Nat.pow_pos (by have := hV.radix; omega)
  refine ⟨by omega, ?_, ?_⟩
  · intro i j _ hi _ hj
    rw [weight_eq P c hc hV i, weight_eq P c hc hV j, ite_eq_left (by omega), ite_eq_left (by omega)]
  · intro i hi
    by_cases h : i < P.r ^ P.d
    · exact ⟨Nat.zero_le _, by omega⟩
    · rw [weight_eq P c hc hV i, ite_eq_right h] at hi
      omega

/-- The total mass of the results: `r^d` results with mass `c^k · x` each. -/
theorem ResultDist.total_eq (P : CanonicalParams) (c : Nat) (hc : 0 < c) (hV : P.Valid) :
    (ResultDist P c hc hV).total = c ^ P.k * P.x * P.r ^ P.d := by
  have h := (ResultDist.uniform P c hc hV).mass_window
  have hr : 0 < P.r ^ P.d := Nat.pow_pos (by have := hV.radix; omega)
  rw [weight_eq P c hc hV 0, ite_eq_left hr] at h
  unfold width at h
  have hw : P.r ^ P.d - 1 + 1 - 0 = P.r ^ P.d := by omega
  rw [h, hw]

/-- [rand.util.canonical]/2: the mass of rejected attempts, `S ≥ x · r^d`,
under a uniform attempt distribution. -/
theorem result_rejection_mass (P : CanonicalParams) (c : Nat) (hc : 0 < c) (hV : P.Valid) :
    (AttemptDist P c hc).mass (fun S => decide (¬ S < P.x * P.r ^ P.d)) =
      c ^ P.k * (P.R ^ P.k - P.x * P.r ^ P.d) := by
  have hRk : 0 < P.R ^ P.k := Nat.pow_pos P.R_pos
  have hxrd := P.mul_le hV
  rw [(AttemptDist P c hc).mass_congr _ (fun S => decide (P.x * P.r ^ P.d ≤ S ∧ S < P.R ^ P.k))
    (fun S hS => by
      by_cases h : ¬ S < P.x * P.r ^ P.d
      · have hw : P.x * P.r ^ P.d ≤ S ∧ S < P.R ^ P.k := ⟨by omega, hS⟩
        simp [h, hw]
      · have hnw : ¬ (P.x * P.r ^ P.d ≤ S ∧ S < P.R ^ P.k) := by
          rintro ⟨h1, _⟩
          exact h (by omega)
        simp [h, hnw])]
  rw [(AttemptDist P c hc).mass_window_const (c ^ P.k) (P.x * P.r ^ P.d) (P.R ^ P.k)
    (fun S hS => AttemptDist.weight_lt hc S hS) hxrd (Nat.le_refl _)]

/-- [rand.util.canonical]/2,/6: the rejected mass is `c^k` times `R^k mod r^d`,
which is less than `r^d`: fewer than `r^d` of the `R^k` equally likely values
are ever rejected, i.e. the acceptance probability exceeds `1 - r^d / R^k`. -/
theorem result_rejection_lt (P : CanonicalParams) (hV : P.Valid) :
    P.R ^ P.k - P.x * P.r ^ P.d < P.r ^ P.d := by
  have hr : 0 < P.r ^ P.d := Nat.pow_pos (by have := hV.radix; omega)
  rw [P.sub_mod hV]
  exact Nat.mod_lt _ hr

/-- [rand.util.canonical]/2, note: "When `R` is a power of `r`, precisely one
attempt is made": then nothing is rejected. -/
theorem result_rejection_zero (P : CanonicalParams) (hV : P.Valid) (j : Nat)
    (hR : P.R = P.r ^ j) : P.R ^ P.k - P.x * P.r ^ P.d = 0 := by
  have hd := P.dvd_of_pow hV j hR
  rw [P.sub_mod hV, Nat.mod_eq_zero_of_dvd hd]

/-! ### [rand.util.canonical]/6: rejection is necessary for uniform results -/

/-- The number of packed values `S < n` that a function `f` maps to `j`. -/
def countsOf (f : Nat → Nat) (n j : Nat) : Nat := sumRange (fun S => if f S = j then 1 else 0) n

/-- The counts of a function into `[0, m)` sum to the number of values. -/
theorem countsOf_sum (f : Nat → Nat) (n m : Nat) (hf : ∀ S < n, f S < m) :
    sumRange (countsOf f n) m = n := by
  unfold countsOf
  rw [sumRange_swap]
  rw [sumRange_congr (fun S => sumRange (fun j => if f S = j then 1 else 0) m) (fun _ => 1) n
    (fun S hS => by
      rw [sumRange_congr (fun j => if f S = j then 1 else 0) (fun j => if j = f S then 1 else 0) m
        (fun j _ => by
          by_cases h : f S = j
          · rw [ite_eq_left h, ite_eq_left (by rw [h])]
          · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)])]
      exact sumRange_single (f S) 1 m (hf S hS))]
  rw [sumRange_const, Nat.mul_one]

/-- Pigeonhole principle: if a function from `n` points to `m` results gives
every result the same count `c`, then `n = c · m`. -/
theorem pigeonhole (f : Nat → Nat) (n m c : Nat) (hf : ∀ S < n, f S < m)
    (hc : ∀ j < m, countsOf f n j = c) : n = c * m := by
  have h := countsOf_sum f n m hf
  rw [sumRange_congr (countsOf f n) (fun _ => c) m (fun j hj => by rw [hc j hj]), sumRange_const] at h
  calc n = m * c := h.symm
    _ = c * m := Nat.mul_comm _ _

/-- [rand.util.canonical]/6: the rejection of [rand.util.canonical]/2 is what
makes the results "as uniformly as possible". Any rejection-free
transformation of the `R^k` equally likely packed values into the `r^d`
results (a function `f`) that gave every result the same probability would
require `r^d ∣ R^k`; unless `r^d` divides `R^k`, some result is strictly more
likely than another under any such `f`, whereas `ResultDist` is exactly
uniform. -/
theorem rejection_necessary (P : CanonicalParams) (hV : P.Valid)
    (hnd : ¬ P.r ^ P.d ∣ P.R ^ P.k) (f : Nat → Nat) (hf : ∀ S < P.R ^ P.k, f S < P.r ^ P.d) :
    ∃ j j', j < P.r ^ P.d ∧ j' < P.r ^ P.d ∧ countsOf f (P.R ^ P.k) j ≠ countsOf f (P.R ^ P.k) j' := by
  by_cases hall : ∃ j, j < P.r ^ P.d ∧ ∀ j', j' < P.r ^ P.d → countsOf f (P.R ^ P.k) j' = countsOf f (P.R ^ P.k) j
  · obtain ⟨j, hj, hall⟩ := hall
    have hspl := pigeonhole f (P.R ^ P.k) (P.r ^ P.d) (countsOf f (P.R ^ P.k) j) hf
      (fun j' hj' => hall j' hj')
    refine absurd ⟨countsOf f (P.R ^ P.k) j, hspl.trans (Nat.mul_comm _ _)⟩ hnd
  · have hr : 0 < P.r ^ P.d := Nat.pow_pos (by have := hV.radix; omega)
    have hne : ∀ j, j < P.r ^ P.d → ∃ j', j' < P.r ^ P.d ∧ countsOf f (P.R ^ P.k) j' ≠ countsOf f (P.R ^ P.k) j := by
      intro j hj
      by_cases hc : ∃ j', j' < P.r ^ P.d ∧ countsOf f (P.R ^ P.k) j' ≠ countsOf f (P.R ^ P.k) j
      · exact hc
      · refine absurd ⟨j, hj, ?_⟩ hall
        intro j' hj'
        by_cases hne' : countsOf f (P.R ^ P.k) j' ≠ countsOf f (P.R ^ P.k) j
        · exact absurd ⟨j', hj', hne'⟩ hc
        · exact Classical.not_not.mp hne'
    obtain ⟨j', hj', hne⟩ := hne 0 hr
    exact ⟨j', 0, hj', hr, hne⟩

end CanonicalParams

/-! ### [rand.util.canonical]/3: the result as a `RealType` value -/

/-- [basic.fundamental], [numeric.limits.members] (owned by those subclauses):
a floating-point type with radix `radix` and `digits` radix digits: its
values are `m · radix^e` for an integer significand `m` with fewer than
`radix^digits` digits (here for nonnegative values, as exact fractions). -/
structure RealTypeModel where
  /-- `numeric_limits<RealType>::radix`. -/
  radix : Nat
  /-- `numeric_limits<RealType>::digits`. -/
  digits : Nat
  radix_ge_two : 2 ≤ radix
  digits_pos : 0 < digits

/-- The nonnegative values of the type: `(m, 1)` for `m` with fewer than
`digits` digits, or `(m, radix^e)` for such `m` and `e ≤ digits`. -/
def RealTypeModel.representable (T : RealTypeModel) (v : Nat × Nat) : Prop :=
  ∃ m e : Nat, m < T.radix ^ T.digits ∧ e ≤ T.digits ∧
    (v = (m * T.radix ^ e, 1) ∨ v = (m, T.radix ^ e))

/-- [rand.util.canonical]/3: the returned value `⌊S / x⌋ / r^d` of an accepted
attempt is exactly representable in `RealType` (radix `r`, at least `d`
digits): no rounding occurs, and the result is `m / r^d` with `m < r^d`, so
it is one of the `r^d` `d`-digit fractions in `[0, 1)`. -/
theorem CanonicalParams.result_representable (P : CanonicalParams) (T : RealTypeModel)
    (hT : T.radix = P.r ∧ P.d ≤ T.digits) (S : Nat) (hS : P.Accept S) :
    T.representable (P.result S) := by
  refine ⟨S / P.x, P.d, ?_, hT.2, Or.inr (by simp only [CanonicalParams.result, hT.1])⟩
  rw [hT.1]
  calc S / P.x < P.r ^ P.d := P.result_lt_one S hS
    _ ≤ P.r ^ T.digits :=
        Nat.pow_le_pow_right (Nat.le_of_lt (hT.1 ▸ T.radix_ge_two)) hT.2

/-- [rand.util.canonical]/3: the outcome of `generate_canonical` is a value of
`RealType` (radix `r`, at least `d` digits): exactly the fraction
`⌊S / x⌋ / r^d` of an accepted attempt, lying in `[0, 1)`. -/
theorem GenerateCanonical.realType {ε : Type} {g : Urbg ε} {P : CanonicalParams} {s : g.State}
    {a : Nat} {c : Nat × Nat} {s' : g.State} (T : RealTypeModel)
    (hT : T.radix = P.r ∧ P.d ≤ T.digits)
    (h : GenerateCanonical g P s a (.ok (c, s'))) : T.representable c ∧ c.1 < c.2 := by
  generalize hres : (Except.ok (c, s') : Except ε ((Nat × Nat) × g.State)) = res at h
  induction h with
  | throws _ => cases hres
  | accept _ hacc =>
    injection hres with hres
    injection hres with h1 _
    subst h1
    exact ⟨CanonicalParams.result_representable P T hT _ hacc, P.result_lt_one _ hacc⟩
  | retry _ _ _ ih => exact ih hres

/-- [rand.util.canonical]/6, worked example: R = 10 (values 1..10), r = 2,
d = 3, so r^d = 8, k = 1, x = 1. -/
def CanonicalParams.ex10 : CanonicalParams := ⟨2, 3, 3, 1, 10⟩

/-- [rand.util.canonical], worked example: R = 4 (values 0..3), r = 2, d = 3,
so R^k = 16, x = 2 (nothing is rejected since R is a power of r). -/
def CanonicalParams.ex4 : CanonicalParams := ⟨2, 3, 3, 0, 3⟩

/-- The mass of result `j` under the attempt distribution (one digit per
value, `c = 1`). -/
def CanonicalParams.exMass (P : CanonicalParams) (j : Nat) : Nat :=
  (AttemptDist P 1 (by decide)).mass fun S => decide (S / P.x = j ∧ S < P.x * P.r ^ P.d)

/-- `RealType` = binary, 53 digits (as in the `#guard` of Util.lean). -/
def RealTypeModel.binary53 : RealTypeModel := ⟨2, 53, by decide, by decide⟩

-- [rand.util.canonical]/6: each of the 8 results has mass 1 (out of 10 packed
-- values); the results are exactly uniform.
example : CanonicalParams.exMass CanonicalParams.ex10 0 = 1 := by decide
example : CanonicalParams.exMass CanonicalParams.ex10 5 = 1 := by decide
example : CanonicalParams.exMass CanonicalParams.ex10 7 = 1 := by decide
example : CanonicalParams.exMass CanonicalParams.ex10 8 = 0 := by decide
-- ... and 2 of the 10 packed values are rejected (S = 8, 9).
example :
    ((AttemptDist CanonicalParams.ex10 1 (by decide)).mass
      fun S => decide ¬S < CanonicalParams.ex10.x * CanonicalParams.ex10.r ^ CanonicalParams.ex10.d) = 2 := by decide
-- R = 4, r = 2, d = 3: each result has mass 2 and nothing is rejected.
example : CanonicalParams.exMass CanonicalParams.ex4 0 = 2 := by decide
example : CanonicalParams.exMass CanonicalParams.ex4 7 = 2 := by decide
example :
    ((AttemptDist CanonicalParams.ex4 1 (by decide)).mass
      fun S => decide ¬S < CanonicalParams.ex4.x * CanonicalParams.ex4.r ^ CanonicalParams.ex4.d) = 0 := by decide
-- The bijection between tuples of digits and [0, R^k).
example : CanonicalParams.ex4.tupleOf 11 = [3, 2] := by decide
example : CanonicalParams.ex4.S [3, 2] = 11 := by decide
example : CanonicalParams.ex4.tupleOf (CanonicalParams.ex4.S [1, 0]) = [1, 0] := by decide
-- The returned fraction 5 / 8 of [rand.util.canonical]/3 (attempt S = 5) is
-- representable in a binary type with at least 3 digits.
example : CanonicalParams.ex10.result 5 = (5, 8) := by decide
example : RealTypeModel.binary53.representable (CanonicalParams.ex10.result 5) :=
  CanonicalParams.ex10.result_representable _ ⟨rfl, by decide⟩ 5 (by decide)
example : CanonicalParams.ex10.R ^ CanonicalParams.ex10.k - CanonicalParams.ex10.x * CanonicalParams.ex10.r ^ CanonicalParams.ex10.d <
    CanonicalParams.ex10.r ^ CanonicalParams.ex10.d := by decide


end CppStd.Numerics.Part02
