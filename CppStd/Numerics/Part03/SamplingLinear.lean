/-
Copyright 2025

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Authors: ...
-/
/-
This file is part of the formalization of the C++ working draft in Lean.

We follow the conventions of
<https://github.com/theostationaryjensen/CxxStd>,
and we use the following terminology:

* The "core language" refers to clauses [lex] through [i18n] of the
  working draft, plus [extensions].
* The "library" refers to clauses [libraries] through [exec].
* A "unit" is a top-level section of the library (e.g., [strings]) that is
  not a subclause of the "core language".

This file formalizes unit `numerics-03` of the C++ working draft:
`numerics.tex` lines 4482 to 6972, covering [rand.dist] through
[c.math.rand].

See `CppStd/Numerics/Part03.lean` for an overview.

This module covers [rand.dist.samp.plinear], class template
`piecewise_linear_distribution`: the parameters `b_0, …, b_n` and
`ρ_0, …, ρ_n`, the probability density function, the constructors and the
`intervals()`/`densities()` accessors. See `CppStd.Numerics.Part03.Sampling`
for the discrete and piecewise-constant sampling distributions and the
shared helpers (`weightSum`, `sumNat`, `outside`).
-/

import CppStd.Numerics.Part03.Sampling

set_option linter.unusedSectionVars false

namespace CppStd.Numerics.Part03

open Lean Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedAdd R]
  [OrderedRing R]

/-! ## [rand.dist.samp.plinear]: `piecewise_linear_distribution` -/

section PiecewiseLinear

variable {G : Type}

/-- The parameter set of `piecewise_linear_distribution`
([rand.dist.samp.plinear]/2): `n + 1` weights at boundaries `w_k` and
`n + 1` interval boundaries `b_k`. -/
structure LinearParam (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- The weights at boundaries `w_k`, `k = 0, …, n`. -/
  weights : List R
  /-- The interval boundaries `b_k`, `k = 0, …, n`. -/
  bounds : List R
  deriving Repr

noncomputable scoped instance decEqLinearParam {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] : DecidableEq (LinearParam R) :=
  fun a b => Classical.propDecidable (a = b)

/-- The number of intervals `n` (there are `n + 1` weights and `n + 1`
boundaries). -/
def LinearParam.n (q : LinearParam R) : Nat := q.weights.length - 1

/-- The weight at boundary `k`: `w_k` (`0` for `k > n`). -/
def LinearParam.w (q : LinearParam R) (k : Nat) : R := q.weights.getD k 0

/-- The `k`-th interval boundary `b_k` (`0` for `k > n`). -/
def LinearParam.b (q : LinearParam R) (k : Nat) : R := q.bounds.getD k 0

/-- The width `b_{k+1} - b_k` of the `k`-th interval. -/
def LinearParam.width (q : LinearParam R) (k : Nat) : R := q.b (k + 1) - q.b k

/-- The area under the piecewise linear density of /1:
`Σ_{k=0}^{n-1} (w_k + w_{k+1}) (b_{k+1} - b_k)`. -/
def LinearParam.area (q : LinearParam R) : R :=
  sumNat (fun k => (q.w k + q.w (k + 1)) * q.width k) q.n

/-- The normalisation `S` of [rand.dist.samp.plinear]/2:
`S = (1/2) Σ_{k=0}^{n-1} (w_k + w_{k+1}) (b_{k+1} - b_k)`. -/
def LinearParam.S (q : LinearParam R) : R := q.area / (2 : R)

/-- The preconditions of [rand.dist.samp.plinear]/2: `n ≥ 1`, the weights are
non-negative with `0 < S`, there are `n + 1` weights and `n + 1`
boundaries and the boundaries strictly increase. -/
def LinearParam.Valid (q : LinearParam R) : Prop :=
  0 < q.n ∧ (∀ w ∈ q.weights, (0 : R) ≤ w) ∧ 0 < q.S
    ∧ q.bounds.length = q.weights.length
    ∧ ∀ k, (k + 1 : Nat) < q.bounds.length → q.b k < q.b (k + 1)

/-- The default parameter set: `n = 1`, `ρ_0 = ρ_1 = 1` (so `w_0 = w_1 = S`),
`b_0 = 0`, `b_1 = 1` ([rand.dist.samp.plinear]/3). -/
def LinearParam.default : LinearParam R := ⟨[1, 1], [0, 1]⟩

theorem LinearParam.two_ne_zero : (2 : R) ≠ 0 := Preorder.ne_of_gt (two_pos (R := R))

/-- `2 S` is the area under the density. -/
theorem LinearParam.two_mul_S (q : LinearParam R) : (2 : R) * q.S = q.area := by
  unfold LinearParam.S
  rw [Field.div_eq_mul_inv]
  have h2 : (2 : R) * (2 : R)⁻¹ = 1 := Field.mul_inv_cancel LinearParam.two_ne_zero
  have h2' : (2 : R)⁻¹ * (2 : R) = 1 := Field.inv_mul_cancel LinearParam.two_ne_zero
  grind

/-- `S` is positive exactly when the area is. -/
theorem LinearParam.area_pos {q : LinearParam R} (h : 0 < q.S) : 0 < q.area := by
  rw [← LinearParam.two_mul_S q]
  exact OrderedRing.mul_pos (two_pos (R := R)) h

/-- The default parameter set is valid. -/
theorem LinearParam.default_valid : (LinearParam.default (R := R)).Valid := by
  refine ⟨Nat.succ_pos 0, ?_, ?_, rfl, ?_⟩
  · intro w hw
    simp only [LinearParam.default, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact OrderedRing.zero_le_one
  · show 0 < (LinearParam.default (R := R)).area / (2 : R)
    apply div_pos _ (two_pos (R := R))
    show 0 < (0 : R) + ((LinearParam.default (R := R)).w 0
        + (LinearParam.default (R := R)).w (0 + 1)) * (LinearParam.default (R := R)).width 0
    rw [AddCommMonoid.zero_add]
    have hw0 : (LinearParam.default (R := R)).w 0 = (1 : R) := rfl
    have hw1 : (LinearParam.default (R := R)).w 1 = (1 : R) := rfl
    have hwd : (LinearParam.default (R := R)).width 0 = (1 : R) := by
      simp only [LinearParam.width, LinearParam.b, LinearParam.default, List.getD_cons_zero,
        List.getD_cons_succ, AddCommMonoid.zero_add]
      grind
    rw [hw0, hw1, hwd]
    exact OrderedRing.mul_pos (by grind) (OrderedRing.zero_lt_one (R := R))
  · intro k hk
    simp only [LinearParam.default, List.length_cons, List.length_nil] at hk
    have : k = 0 := by omega
    subst this
    simp only [LinearParam.b, LinearParam.default, List.getD_cons_zero, List.getD_cons_succ]
    exact OrderedRing.zero_lt_one

/-- The density parameter `ρ_k = w_k / S` of [rand.dist.samp.plinear]/2. -/
def LinearParam.rho (q : LinearParam R) (k : Nat) : R := q.w k / q.S

/-- [rand.dist.samp.plinear]/3: the default object has `ρ_0 = ρ_1 = 1`. -/
theorem LinearParam.default_rho {k : Nat} (hk : k < 2) :
    (LinearParam.default (R := R)).rho k = 1 := by
  have hS : (LinearParam.default (R := R)).S = (1 : R) := by
    unfold LinearParam.S
    have ha : (LinearParam.default (R := R)).area = (2 : R) := by
      unfold LinearParam.area
      show (0 : R) + ((LinearParam.default (R := R)).w 0
          + (LinearParam.default (R := R)).w (0 + 1)) * (LinearParam.default (R := R)).width 0 = 2
      rw [AddCommMonoid.zero_add]
      have hw0 : (LinearParam.default (R := R)).w 0 = (1 : R) := rfl
      have hw1 : (LinearParam.default (R := R)).w 1 = (1 : R) := rfl
      have hwd : (LinearParam.default (R := R)).width 0 = (1 : R) := by
        simp only [LinearParam.width, LinearParam.b, LinearParam.default, List.getD_cons_zero,
          List.getD_cons_succ, AddCommMonoid.zero_add]
        grind
      rw [hw0, hw1, hwd]
      show ((1 : R) + 1) * (1 : R) = 2
      grind
    rw [ha, Field.div_eq_mul_inv, Field.mul_inv_cancel LinearParam.two_ne_zero]
  unfold LinearParam.rho
  have hw : (LinearParam.default (R := R)).w k = (1 : R) := by
    cases k with
    | zero => rfl
    | succ m =>
      have : m = 0 := by omega
      subst this
      exact rfl
  rw [hw, hS, Field.div_eq_mul_inv, Semiring.one_mul, Field.inv_one]

/-- The boundary sequence has `n + 1` entries. -/
theorem LinearParam.bounds_length {q : LinearParam R} (h : q.Valid) : q.bounds.length = q.n + 1 := by
  rw [h.2.2.2.1]
  unfold LinearParam.n
  have h1 : 0 < q.weights.length - 1 := h.1
  omega

/-- The widths are positive for valid parameters. -/
theorem LinearParam.width_pos {q : LinearParam R} (h : q.Valid) {k : Nat} (hk : k < q.n) :
    0 < q.width k := by
  have hk' : k + 1 < q.bounds.length := by rw [LinearParam.bounds_length h]; omega
  have := h.2.2.2.2 k hk'
  exact OrderedAdd.sub_pos_iff.mpr this

/-- The boundaries increase: `b_i ≤ b_j` whenever `i ≤ j < n + 1`. -/
theorem LinearParam.b_mono' {q : LinearParam R} (h : q.Valid) :
    ∀ j i, i ≤ j → j < q.bounds.length → q.b i ≤ q.b j := by
  intro j
  induction j with
  | zero => intro i hi _; have : i = 0 := Nat.le_zero.mp hi; subst this; exact le_refl _
  | succ m ih =>
    intro i hi hj
    by_cases hie : i = m + 1
    · subst hie; exact le_refl _
    · have him : i ≤ m := by omega
      exact le_trans (ih i him (Nat.lt_of_succ_lt hj)) (Preorder.le_of_lt (h.2.2.2.2 m hj))

/-- The density parameter `ρ_k` is non-negative for valid parameters. -/
theorem LinearParam.rho_nonneg {q : LinearParam R} (h : q.Valid) (k : Nat) :
    (0 : R) ≤ q.rho k :=
  CppStd.Numerics.Part03.div_nonneg (getD_nonneg h.2.1 k) h.2.2.1

/-- The `k`-th summand of the density of `piecewise_linear_distribution`
([rand.dist.samp.plinear]/1): the linear interpolation between `ρ_k` and
`ρ_{k+1}` on `[b_k, b_{k+1})`, and `0` elsewhere. -/
noncomputable def piecewiseLinearTerm (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (q : LinearParam R) (k : Nat) (x : R) : R :=
  outside (fun x => q.b k ≤ x ∧ x < q.b (k + 1))
    (fun x => q.w k / q.S * ((q.b (k + 1) - x) / q.width k)
      + q.w (k + 1) / q.S * ((x - q.b k) / q.width k)) x

/-- The probability density function of `piecewise_linear_distribution`
([rand.dist.samp.plinear]/1):
`p(x | b, ρ) = ρ_i (b_{i+1} - x)/(b_{i+1} - b_i) + ρ_{i+1} (x - b_i)/(b_{i+1} - b_i)`
for `b_i ≤ x < b_{i+1}`; `0` outside `[b_0, b_n)`. -/
noncomputable def piecewiseLinearDensity (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (q : LinearParam R) (x : R) : R :=
  sumNat (fun k => piecewiseLinearTerm R q k x) q.n

/-- Each summand of the density with `k < n` is non-negative. -/
theorem piecewiseLinearTerm_nonneg {q : LinearParam R} (h : q.Valid) {k : Nat} (hk : k < q.n)
    (x : R) : (0 : R) ≤ piecewiseLinearTerm R q k x := by
  unfold piecewiseLinearTerm
  by_cases hx : q.b k ≤ x ∧ x < q.b (k + 1)
  · rw [outside_eq_self (R := R) hx]
    have hw1 := OrderedRing.mul_nonneg (CppStd.Numerics.Part03.div_nonneg (getD_nonneg h.2.1 k) h.2.2.1)
      (CppStd.Numerics.Part03.div_nonneg (OrderedAdd.sub_nonneg_iff.mpr (Preorder.le_of_lt hx.2))
        (LinearParam.width_pos h hk))
    have hw2 := OrderedRing.mul_nonneg
      (CppStd.Numerics.Part03.div_nonneg (getD_nonneg h.2.1 (k + 1)) h.2.2.1)
      (CppStd.Numerics.Part03.div_nonneg (OrderedAdd.sub_nonneg_iff.mpr hx.1) (LinearParam.width_pos h hk))
    have hadd := OrderedAdd.add_le_add (c := (0 : R)) hw1 hw2
    rw [AddCommMonoid.zero_add] at hadd
    exact hadd
  · rw [outside_eq_zero (R := R) hx]; exact le_refl 0

/-- The density only sums the intervals `k < n`. -/
theorem piecewiseLinearDensity_eq_truncated (q : LinearParam R) (x : R) :
    piecewiseLinearDensity R q x
      = sumNat (fun j => if j < q.n then piecewiseLinearTerm R q j x else 0) q.n :=
  sumNat_congr_lt (fun j hj => by rw [if_pos hj])

/-- The density of `piecewise_linear_distribution` is non-negative. -/
theorem piecewiseLinearDensity_nonneg {q : LinearParam R} (h : q.Valid) (x : R) :
    (0 : R) ≤ piecewiseLinearDensity R q x := by
  rw [piecewiseLinearDensity_eq_truncated]
  exact sumNat_nonneg (fun j => by
    by_cases hj : j < q.n
    · rw [if_pos hj]; exact piecewiseLinearTerm_nonneg h hj x
    · rw [if_neg hj]; exact le_refl 0) q.n

/-- The density of `piecewise_linear_distribution` is positive on an interval
whose left weight is positive. -/
theorem piecewiseLinearDensity_pos {q : LinearParam R} (h : q.Valid) {k : Nat} (hk : k < q.n)
    (hw : 0 < q.w k) {x : R} (hx : q.b k ≤ x ∧ x < q.b (k + 1)) :
    0 < piecewiseLinearDensity R q x := by
  rw [piecewiseLinearDensity_eq_truncated]
  apply sumNat_pos_of_exists (f := fun j => if j < q.n then piecewiseLinearTerm R q j x else 0)
    (n := q.n) (h := fun j => by
      by_cases hj : j < q.n
      · rw [if_pos hj]; exact piecewiseLinearTerm_nonneg h hj x
      · rw [if_neg hj]; exact le_refl 0)
  refine ⟨k, hk, ?_⟩
  rw [if_pos hk]
  unfold piecewiseLinearTerm
  rw [outside_eq_self (R := R) hx]
  have h1 : 0 < q.w k / q.S * ((q.b (k + 1) - x) / q.width k) :=
    OrderedRing.mul_pos (CppStd.Numerics.Part03.div_pos hw h.2.2.1)
      (CppStd.Numerics.Part03.div_pos (OrderedAdd.sub_pos_iff.mpr hx.2) (LinearParam.width_pos h hk))
  have h2 : (0 : R) ≤ q.w (k + 1) / q.S * ((x - q.b k) / q.width k) :=
    OrderedRing.mul_nonneg (CppStd.Numerics.Part03.div_nonneg (getD_nonneg h.2.1 (k + 1)) h.2.2.1)
      (CppStd.Numerics.Part03.div_nonneg (OrderedAdd.sub_nonneg_iff.mpr hx.1) (LinearParam.width_pos h hk))
  have hle := OrderedAdd.add_le_add (a := q.w k / q.S * ((q.b (k + 1) - x) / q.width k))
    (c := (0 : R)) (le_refl _) h2
  rw [AddCommMonoid.add_zero] at hle
  exact Preorder.lt_of_lt_of_le h1 hle

/-- Finite sums that vanish below the bound. -/
theorem sumNat_eq_zero_of_forall_lt (f : Nat → R) {n : Nat} (hf : ∀ j, j < n → f j = 0) :
    sumNat f n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumNat_succ, ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)), hf m (Nat.lt_succ_self m),
      Semiring.add_zero]

/-- The density of `piecewise_linear_distribution` is `0` below `b_0`
([rand.dist.general]/4: `x` lies in no interval). -/
theorem piecewiseLinearDensity_of_lt {q : LinearParam R} (h : q.Valid) {x : R} (hx : x < q.b 0) :
    piecewiseLinearDensity R q x = 0 := by
  unfold piecewiseLinearDensity
  apply sumNat_eq_zero_of_forall_lt
  intro k hk
  unfold piecewiseLinearTerm
  apply outside_eq_zero (R := R)
  intro hmem
  have hb := LinearParam.b_mono' h k 0 (Nat.zero_le k) (by rw [LinearParam.bounds_length h]; omega)
  exact Preorder.lt_irrefl (q.b 0) (Preorder.lt_of_le_of_lt (le_trans hb hmem.1) hx)

/-- The density at a boundary `b_k` (`k < n`) equals `ρ_k`: the density is the
linear interpolation between the `ρ_k` of [rand.dist.samp.plinear]/2. -/
theorem piecewiseLinearTerm_at_left {q : LinearParam R} (h : q.Valid) {k : Nat} (hk : k < q.n) :
    piecewiseLinearTerm R q k (q.b k) = q.rho k := by
  unfold piecewiseLinearTerm
  have hmem : q.b k ≤ q.b k ∧ q.b k < q.b (k + 1) :=
    ⟨le_refl _, h.2.2.2.2 k (by
      have hlen := h.2.2.2.1
      unfold LinearParam.n at hk
      omega)⟩
  rw [outside_eq_self (R := R) hmem]
  have hw : q.width k ≠ 0 := Preorder.ne_of_gt (LinearParam.width_pos h hk)
  have e1 : (q.b (k + 1) - q.b k) / q.width k = 1 := by
    rw [show q.b (k + 1) - q.b k = q.width k from rfl, Field.div_eq_mul_inv]
    exact Field.mul_inv_cancel hw
  have e2 : (q.b k - q.b k) / q.width k = 0 := by
    rw [show q.b k - q.b k = 0 from by grind, Field.div_eq_mul_inv, Semiring.zero_mul]
  rw [e1, e2, Semiring.mul_zero, Semiring.add_zero, Semiring.mul_one]
  rfl

/-- Only the interval `[b_k, b_{k+1})` contains its left boundary `b_k`. -/
theorem piecewiseLinearTerm_eq_zero_of_ne {q : LinearParam R} (h : q.Valid) {j k : Nat}
    (hj : j < q.n) (hk : k < q.n) (hne : j ≠ k) : piecewiseLinearTerm R q j (q.b k) = 0 := by
  unfold piecewiseLinearTerm
  apply outside_eq_zero (R := R)
  intro hmem
  have hkb : k < q.bounds.length := by rw [LinearParam.bounds_length h]; omega
  by_cases hjk : j < k
  · have hb := LinearParam.b_mono' h k (j + 1) (by omega) hkb
    exact Preorder.lt_irrefl (q.b k) (Preorder.lt_of_lt_of_le hmem.2 hb)
  · have hjk' : k < j := by omega
    have hb := LinearParam.b_mono' h j (k + 1) (by omega) (by rw [LinearParam.bounds_length h]; omega)
    have hlt : q.b k < q.b (k + 1) := h.2.2.2.2 k (by rw [LinearParam.bounds_length h]; omega)
    exact Preorder.lt_irrefl (q.b k) (Preorder.lt_of_lt_of_le hlt (le_trans hb hmem.1))

/-- Finite sums whose tail vanishes. -/
theorem sumNat_eq_of_tail_zero (f : Nat → R) {k : Nat} (hf : ∀ j, k ≤ j → f j = 0) :
    ∀ m, k ≤ m → sumNat f m = sumNat f k := by
  intro m
  induction m with
  | zero => intro hm; have : k = 0 := Nat.le_zero.mp hm; subst this; rfl
  | succ n ih =>
    intro hm
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · have hkn' : k ≤ n := by omega
      rw [sumNat_succ, ih hkn', hf n (by omega), Semiring.add_zero]

/-- The density of `piecewise_linear_distribution` at the boundary `b_k`
(`k < n`) is `ρ_k`, the value of the interpolation at `b_k` ([rand.dist.samp.plinear]/1,
/15). -/
theorem piecewiseLinearDensity_at_left {q : LinearParam R} (h : q.Valid) {k : Nat} (hk : k < q.n) :
    piecewiseLinearDensity R q (q.b k) = q.rho k := by
  unfold piecewiseLinearDensity
  rw [sumNat_congr_lt (f := fun j => piecewiseLinearTerm R q j (q.b k))
    (g := fun j => if j = k then piecewiseLinearTerm R q k (q.b k) else 0)
    (h := fun j hj => by
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [piecewiseLinearTerm_eq_zero_of_ne h hj hk hjk, if_neg hjk])]
  rw [sumNat_eq_of_tail_zero _ (k := k + 1) (fun j hj => if_neg (by omega)) q.n (by omega)]
  rw [sumNat_succ, sumNat_eq_zero_of_forall_lt _ (fun j hj => if_neg (by omega)),
    AddCommMonoid.zero_add]
  simp only [if_pos rfl]
  exact piecewiseLinearTerm_at_left h hk

/-- The data of `piecewise_linear_distribution`: density of
[rand.dist.samp.plinear]/1, `min() = b_0`, `max() = b_n`, the default parameter
set and the algorithm `step`. -/
noncomputable def piecewiseLinearSpec (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (step : LinearParam R → G → R × G) :
    RealDistSpec R (LinearParam R) G where
  prob := piecewiseLinearDensity R
  glb q := q.b 0
  lub q := q.b q.n
  defaultParam := LinearParam.default
  valid q := q.Valid
  default_valid := LinearParam.default_valid
  step := step

/-- The operations of `piecewise_linear_distribution`. -/
noncomputable def piecewiseLinearDist (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (step : LinearParam R → G → R × G) :
    DistributionReq R R (LinearParam R) Unit G := realDist (piecewiseLinearSpec R step)

/-- `piecewise_linear_distribution`: `param()` returns the parameter set the
object was constructed with, `min()` returns `b_0` and `max()` returns `b_n`. -/
theorem piecewiseLinearDist_min_max (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (step : LinearParam R → G → R × G)
    (q : LinearParam R) :
    DistributionReq.param (piecewiseLinearDist R step)
        (DistributionReq.fromParam (piecewiseLinearDist R step) q) = q
      ∧ DistributionReq.min (piecewiseLinearDist R step) (q, ()) = q.b 0
      ∧ DistributionReq.max (piecewiseLinearDist R step) (q, ()) = q.b q.n :=
  realDist_min_max (piecewiseLinearSpec R step) q

/-- Every variate produced from valid parameters lies in `[b_0, b_n]`. -/
theorem piecewiseLinearDist_call_within (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (step : LinearParam R → G → R × G)
    (within : ∀ q g, q.Valid → q.b 0 ≤ (step q g).1 ∧ (step q g).1 ≤ q.b q.n)
    (q : LinearParam R) (g : G) (h : q.Valid) :
    q.b 0 ≤ (DistributionReq.call (piecewiseLinearDist R step) (q, ()) g).1
      ∧ (DistributionReq.call (piecewiseLinearDist R step) (q, ()) g).1 ≤ q.b q.n :=
  realDist_call_within (piecewiseLinearSpec R step) within q g h

/-- [rand.dist]/1 for `piecewise_linear_distribution`. -/
noncomputable def piecewiseLinearClassReq (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R]
    [LawfulOrderLT R] [OrderedAdd R] [OrderedRing R] (step : LinearParam R → G → R × G)
    (within : ∀ q g, q.Valid → q.b 0 ≤ (step q g).1 ∧ (step q g).1 ≤ q.b q.n) (rnd : Randomness R R)
    (seq_random : ∀ (q : LinearParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (piecewiseLinearDensity R q)
        (DistributionReq.sequence (piecewiseLinearDist R step) (q, ()) g n))
    (seqWith_random : ∀ (q : LinearParam R) (g : G) (n : Nat), q.Valid →
      rnd.Distributed (piecewiseLinearDensity R q)
        (DistributionReq.sequenceWith (piecewiseLinearDist R step) q g n)) :
    MeetsClassReq (T := R) (P := LinearParam R) (H := Unit) (G := G) rnd :=
  realClassReq (piecewiseLinearSpec R step) within rnd seq_random seqWith_random []

/-! ### Constructors -/

/-- [rand.dist.samp.plinear]/4 to /6, the iterator constructor: if the boundary
sequence has fewer than two entries the default object is constructed;
otherwise the boundaries `b` of length `n + 1` are taken as given and the
first `n + 1` weights of `w` are used (`w_k` for `k > n` are ignored). -/
def plinearOfBounds (b w : List R) : LinearParam R :=
  if b.length < 2 then LinearParam.default else ⟨w.take b.length, b⟩

/-- The iterator constructor yields the default object when the boundary
sequence is too short. -/
theorem plinearOfBounds_of_short {b w : List R} (h : b.length < 2) :
    plinearOfBounds b w = LinearParam.default := if_pos h

/-- The iterator constructor uses the first `n + 1` weights and all `n + 1`
boundaries. -/
theorem plinearOfBounds_of_long {b w : List R} (h : ¬ b.length < 2) :
    (plinearOfBounds b w).weights = w.take b.length ∧ (plinearOfBounds b w).bounds = b := by
  rw [plinearOfBounds, if_neg h]; exact ⟨rfl, rfl⟩

/-- [rand.dist.samp.plinear]/5 to /6: the iterator constructor yields a valid
parameter set when the boundaries strictly increase, the weights are
non-negative and the normalisation `S` of the result is positive. -/
theorem plinearOfBounds_valid (b w : List R) (hb : 2 ≤ b.length) (hw : b.length ≤ w.length)
    (hinc : ∀ k, k + 1 < b.length → b.getD k 0 < b.getD (k + 1) 0)
    (hnn : ∀ v ∈ w, (0 : R) ≤ v) (hS : 0 < (plinearOfBounds b w).S) :
    (plinearOfBounds b w).Valid := by
  have hn : (w.take b.length).length = b.length := by
    rw [List.length_take, Nat.min_eq_left hw]
  refine ⟨?_, ?_, hS, ?_, ?_⟩
  · rw [plinearOfBounds, if_neg (by omega)]
    show 0 < (w.take b.length).length - 1
    rw [hn]; omega
  · rw [plinearOfBounds, if_neg (by omega)]
    intro v hv
    exact hnn v (List.mem_of_mem_take hv)
  · rw [plinearOfBounds, if_neg (by omega), hn]
  · rw [plinearOfBounds, if_neg (by omega)]
    intro k hk; exact hinc k hk

/-- [rand.dist.samp.plinear]/7 to /9, the `initializer_list` constructor: for
fewer than two boundaries the default object; otherwise the weights are
`w_k = fw(b_k)`, the values at the boundaries. -/
def plinearOfList (bl : List R) (fw : R → R) : LinearParam R :=
  if bl.length < 2 then LinearParam.default else ⟨bl.map fw, bl⟩

/-- The `initializer_list` constructor yields the default object for fewer
than two boundaries. -/
theorem plinearOfList_of_short {bl : List R} (fw : R → R) (h : bl.length < 2) :
    plinearOfList bl fw = LinearParam.default := if_pos h

/-- [rand.dist.samp.plinear]/8 to /9: with at least two boundaries the weights
are the values of `fw` at the boundaries. -/
theorem plinearOfList_weight {bl : List R} (fw : R → R) (h : ¬ bl.length < 2) {k : Nat}
    (hk : k < bl.length) : (plinearOfList bl fw).w k = fw (bl.getD k 0) := by
  rw [plinearOfList, if_neg h]
  show (bl.map fw).getD k 0 = _
  rw [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos (by rw [List.length_map]; exact hk)]
  rw [List.getElem_map, ← List.getElem_eq_getD (0 : R)]

/-- The boundaries of the `initializer_list` constructor. -/
theorem plinearOfList_bounds {bl : List R} (fw : R → R) (h : ¬ bl.length < 2) :
    (plinearOfList bl fw).bounds = bl := by
  rw [plinearOfList, if_neg h]

/-- [rand.dist.samp.plinear]/9: `fw` is invoked exactly `n + 1` times, where
`n + 1 = bl.length`. -/
theorem plinearOfList_length {bl : List R} (fw : R → R) (h : ¬ bl.length < 2) :
    (plinearOfList bl fw).weights.length = bl.length := by
  rw [plinearOfList, if_neg h, List.length_map]

/-- [rand.dist.samp.plinear]/7 to /9: the `initializer_list` constructor yields
a valid parameter set when the boundaries strictly increase, `fw` is
non-negative on the boundaries and `S` is positive. -/
theorem plinearOfList_valid {bl : List R} (fw : R → R) (h : ¬ bl.length < 2)
    (hinc : ∀ k, k + 1 < bl.length → bl.getD k 0 < bl.getD (k + 1) 0)
    (hf : ∀ v, (0 : R) ≤ fw v) (hS : 0 < (plinearOfList bl fw).S) :
    (plinearOfList bl fw).Valid := by
  have hl : (bl.map fw).length = bl.length := List.length_map _
  refine ⟨?_, ?_, hS, ?_, ?_⟩
  · rw [plinearOfList, if_neg h]
    show 0 < (bl.map fw).length - 1
    rw [hl]
    have : 2 ≤ bl.length := by omega
    omega
  · rw [plinearOfList, if_neg h]
    intro v hv
    have := List.mem_map.mp hv
    obtain ⟨b, _, hb⟩ := this
    rw [← hb]; exact hf b
  · rw [plinearOfList, if_neg h, hl]
  · rw [plinearOfList, if_neg h]
    intro k hk; exact hinc k hk

/-- The step `δ = (xmax - xmin) / n` of the `UnaryOperation` constructor
([rand.dist.samp.plinear]/10 to /13). -/
def plinearDelta (xmin xmax : R) (n : Nat) : R := (xmax - xmin) / natR n

/-- [rand.dist.samp.plinear]/10 to /13, the `UnaryOperation` constructor: for
`nw = 0` the default object; otherwise `n = nw`, `b_k = xmin + k δ` with
`δ = (xmax - xmin) / n` and `w_k = fw(b_k)` for `k = 0, …, n`. -/
def plinearOfUniform (nw : Nat) (xmin xmax : R) (fw : R → R) : LinearParam R :=
  if nw = 0 then LinearParam.default
  else ⟨(List.range (nw + 1)).map (fun k => fw (xmin + natR k * plinearDelta xmin xmax nw)),
    (List.range (nw + 1)).map (fun k => xmin + natR k * plinearDelta xmin xmax nw)⟩

/-- [rand.dist.samp.plinear]/11: the `UnaryOperation` constructor yields the
default object for `nw = 0`. -/
theorem plinearOfUniform_zero (xmin xmax : R) (fw : R → R) :
    plinearOfUniform 0 xmin xmax fw = LinearParam.default := if_pos rfl

/-- [rand.dist.samp.plinear]/12: `b_k = xmin + k δ` for `k ≤ n`. -/
theorem plinearOfUniform_bounds {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0) {k : Nat}
    (hk : k < nw + 1) :
    (plinearOfUniform nw xmin xmax fw).b k = xmin + natR k * plinearDelta xmin xmax nw := by
  rw [plinearOfUniform, if_neg hn]
  show ((List.range (nw + 1)).map _).getD k 0 = _
  rw [List.getD_eq_getElem?_getD, List.getD_getElem?,
    dif_pos ((List.length_map _).trans List.length_range ▸ hk)]
  rw [List.getElem_map, List.getElem_range (n := nw + 1) (by rw [List.length_range]; exact hk)]

/-- [rand.dist.samp.plinear]/12: `w_k = fw(b_k)` for `k ≤ n`. -/
theorem plinearOfUniform_weight {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0) {k : Nat}
    (hk : k < nw + 1) :
    (plinearOfUniform nw xmin xmax fw).w k = fw (xmin + natR k * plinearDelta xmin xmax nw) := by
  rw [plinearOfUniform, if_neg hn]
  show ((List.range (nw + 1)).map _).getD k 0 = _
  rw [List.getD_eq_getElem?_getD, List.getD_getElem?,
    dif_pos ((List.length_map _).trans List.length_range ▸ hk)]
  rw [List.getElem_map, List.getElem_range (n := nw + 1) (by rw [List.length_range]; exact hk)]

/-- [rand.dist.samp.plinear]/13: `fw` is invoked exactly `n + 1` times. -/
theorem plinearOfUniform_length {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0) :
    (plinearOfUniform nw xmin xmax fw).weights.length = nw + 1 := by
  rw [plinearOfUniform, if_neg hn]
  show ((List.range (nw + 1)).map _).length = _
  exact (List.length_map _).trans List.length_range

/-- [rand.dist.samp.plinear]/11 to /13: when `0 < δ` and `fw` is non-negative,
the `UnaryOperation` constructor yields a parameter set satisfying every
precondition of /2 except possibly `0 < S`, which is assumed. -/
theorem plinearOfUniform_valid {nw : Nat} (xmin xmax : R) (fw : R → R) (hn : nw ≠ 0)
    (hd : 0 < plinearDelta xmin xmax nw) (hf : ∀ y, (0 : R) ≤ fw y)
    (hS : 0 < (plinearOfUniform nw xmin xmax fw).S) :
    (plinearOfUniform nw xmin xmax fw).Valid := by
  have hb (k : Nat) (hk : k < nw + 1) :
      ((List.range (nw + 1)).map (fun k => xmin + natR k * plinearDelta xmin xmax nw)).getD k 0
        = xmin + natR k * plinearDelta xmin xmax nw := by
    rw [List.getD_eq_getElem?_getD, List.getD_getElem?,
      dif_pos ((List.length_map _).trans List.length_range ▸ hk)]
    rw [List.getElem_map, List.getElem_range (n := nw + 1) (by rw [List.length_range]; exact hk)]
  have hlen : ((List.range (nw + 1)).map (fun k => xmin + natR k * plinearDelta xmin xmax nw)).length
      = ((List.range (nw + 1)).map (fun k => fw (xmin + natR k * plinearDelta xmin xmax nw))).length := by
    simp only [List.length_map, List.length_range]
  refine ⟨?_, ?_, hS, ?_, ?_⟩
  · rw [plinearOfUniform, if_neg hn]
    show 0 < ((List.range (nw + 1)).map (fun k => fw (xmin + natR k * plinearDelta xmin xmax nw))).length - 1
    rw [List.length_map _, List.length_range]
    omega
  · rw [plinearOfUniform, if_neg hn]
    intro v hv
    obtain ⟨k, _, hk''⟩ := List.mem_map.mp hv
    rw [← hk'']
    exact hf _
  · rw [plinearOfUniform, if_neg hn]
    exact hlen
  · intro k hk
    rw [plinearOfUniform, if_neg hn] at hk
    rw [plinearOfUniform, if_neg hn]
    simp only [LinearParam.b]
    rw [List.length_map _, List.length_range] at hk
    rw [hb k (by omega), hb (k + 1) (by omega)]
    have hdist : natR (k + 1) * plinearDelta xmin xmax nw
        = natR k * plinearDelta xmin xmax nw + (1 : R) * plinearDelta xmin xmax nw := by
      have h1 : natR 1 = (1 : R) := Semiring.natCast_one (α := R)
      rw [natR_add (R := R), h1]
      generalize hN : natR (R := R) k = x
      grind
    rw [hdist, Semiring.one_mul]
    have hz : natR k * plinearDelta xmin xmax nw + (0 : R)
        < natR k * plinearDelta xmin xmax nw + plinearDelta xmin xmax nw :=
      OrderedAdd.add_lt_right _ hd
    have hza : natR k * plinearDelta xmin xmax nw + (0 : R) = natR k * plinearDelta xmin xmax nw :=
      AddCommMonoid.add_zero _
    rw [hza] at hz
    exact OrderedAdd.add_lt_right xmin hz

/-! ### Accessors -/

/-- [rand.dist.samp.plinear]/14: `intervals()` returns a vector of size `n + 1`
whose `k`-th element is `b_k`. -/
def LinearParam.intervals (q : LinearParam R) : List R := q.bounds

theorem LinearParam.intervals_length {q : LinearParam R} (h : q.Valid) :
  q.intervals.length = q.n + 1 := by
  rw [LinearParam.intervals]
  exact LinearParam.bounds_length h

theorem LinearParam.intervals_getElem {q : LinearParam R} {k : Nat} (hk : k < q.bounds.length) :
    q.intervals[k]'(by exact hk) = q.b k := by
  show q.bounds[k]'(by exact hk) = q.bounds.getD k 0
  exact List.getElem_eq_getD (0 : R)

/-- [rand.dist.samp.plinear]/15: `densities()` returns a vector of size `n + 1`
whose `k`-th element is `ρ_k`. -/
def LinearParam.densities (q : LinearParam R) : List R :=
  (List.range q.bounds.length).map q.rho

theorem LinearParam.densities_length (q : LinearParam R) : q.densities.length = q.bounds.length := by
  show ((List.range q.bounds.length).map q.rho).length = q.bounds.length
  rw [List.length_map _, List.length_range]

theorem LinearParam.densities_length' {q : LinearParam R} (h : q.Valid) :
    q.densities.length = q.n + 1 := by
  rw [LinearParam.densities_length]
  exact LinearParam.bounds_length h

theorem LinearParam.densities_getElem {q : LinearParam R} {k : Nat} (hk : k < q.bounds.length) :
    q.densities[k]'(by rw [LinearParam.densities_length q]; exact hk) = q.rho k := by
  simp only [LinearParam.densities, List.getElem_map, List.length_map, List.length_range]
  rw [List.getElem_range (n := q.bounds.length) (List.length_range ▸ hk)]

/-- `densities()[k]` is `w_k / S` of /2. -/
theorem LinearParam.densities_getElem' {q : LinearParam R} {k : Nat} (hk : k < q.bounds.length) :
    q.densities[k]'(by rw [LinearParam.densities_length q]; exact hk) = q.w k / q.S :=
  LinearParam.densities_getElem hk

end PiecewiseLinear

end CppStd.Numerics.Part03
