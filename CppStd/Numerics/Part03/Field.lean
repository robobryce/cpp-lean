import CppStd.Core

/-!
# Mathematical background for [rand.dist]

The formulas of [rand.dist] are written in the mathematical real numbers. Lean
core has no real numbers, so every distribution in this unit is parametric in an
ordered field `R`, given by the algebra classes that ship with Lean's `grind`
tactic. The transcendental functions (`exp`, `ln`, `Γ`, `π`) and the square
root are a further structure `RealFuncs R`, since their properties are beyond
what an ordered field provides.

This file collects the generic lemmas used throughout the unit: powers, finite
sums over an initial segment of the naturals, binomial coefficients together
with the binomial theorem, real exponentiation, and the models of
`numeric_limits<IntType>::max()` / `numeric_limits<RealType>::max()`
([limits.numeric]) that default arguments of [rand.dist] refer to.
-/

set_option linter.unusedSectionVars false

namespace CppStd.Numerics.Part03

open Lean Grind Std

/-! ## The ordered field of the formulas -/

section Field
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R]

/-- A natural number as an element of `R` (the `Semiring.natCast` of the field,
which is not a global instance). -/
def natR (n : Nat) : R := @Nat.cast R Semiring.natCast n

/-- An integer as an element of `R` (the `Ring.intCast` of the field). -/
def intR (a : Int) : R := @Int.cast R Ring.intCast a

theorem natR_zero : natR 0 = (0 : R) := Semiring.natCast_zero

theorem natR_succ (n : Nat) : natR (n + 1) = natR n + (1 : R) := Semiring.natCast_succ n

theorem pow_nonneg {p : R} (h : 0 ≤ p) (n : Nat) : 0 ≤ p ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | succ n ih =>
    rw [Semiring.pow_succ]
    have := OrderedRing.mul_nonneg ih h
    exact this

theorem zero_pow_of_pos (n : Nat) (h : 0 < n) : (0 : R) ^ n = 0 := by
  induction n with
  | zero => exact (Nat.not_lt_zero 0 h).elim
  | succ n _ =>
    show (0 : R) ^ (n + 1) = 0
    rw [Semiring.pow_succ (0 : R) n]
    exact Semiring.mul_zero ((0 : R) ^ n)

theorem pow_pos {p : R} (h : 0 < p) (n : Nat) : 0 < p ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih h

theorem inv_pos {a : R} (h : 0 < a) : 0 < a⁻¹ := by
  have h₁ : a ≠ 0 := Preorder.ne_of_gt h
  have hmul : a⁻¹ * a = 1 := Field.inv_mul_cancel h₁
  rcases LinearOrder.trichotomy a⁻¹ 0 with h2 | h2 | h2
  · exfalso
    have hlt : a⁻¹ * a < 0 * a := OrderedRing.mul_lt_mul_of_pos_right h2 h
    rw [Semiring.zero_mul, hmul] at hlt
    exact Preorder.lt_irrefl 0 (Preorder.lt_trans OrderedRing.zero_lt_one hlt)
  · rw [h2, Semiring.zero_mul] at hmul
    exact absurd hmul Field.zero_ne_one
  · exact h2

theorem one_div_pos {a : R} (h : 0 < a) : 0 < 1 / a := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos OrderedRing.zero_lt_one (inv_pos h)

theorem one_div_nonneg {a : R} (h : 0 < a) : 0 ≤ 1 / a := Preorder.le_of_lt (one_div_pos h)

theorem intR_pos {a : Int} (h : 0 < a) : (0 : R) < intR a := OrderedRing.pos_intCast_of_pos a h

theorem intR_ne_zero_of_pos {a : Int} (h : 0 < a) : intR a ≠ (0 : R) := Preorder.ne_of_gt (intR_pos h)

theorem natR_pos {n : Nat} (h : 0 < n) : (0 : R) < natR n := OrderedRing.pos_natCast_of_pos n h

/-- `x²` as a product; used where a real-power instance would make a numeral
exponent ambiguous. -/
def sq (x : R) : R := x * x

theorem two_pos : (0 : R) < 2 := by
  rw [Semiring.ofNat_succ 1]
  grind


theorem one_lt_two : (1 : R) < 2 := by
  rw [Semiring.ofNat_succ 1]
  grind


theorem sq_pos {x : R} (h : x ≠ 0) : 0 < sq x := by
  unfold sq
  rw [← Semiring.pow_two]
  exact OrderedRing.sq_pos h

theorem sq_nonneg (x : R) : 0 ≤ sq x := by
  by_cases h : x = 0
  · subst h
    rw [sq, Semiring.mul_zero]
    exact le_refl 0
  · exact Preorder.le_of_lt (sq_pos h)

/-! ### Finite sums over an initial segment of the naturals -/

/-- Factorial as an element of `R`. -/
def factR (n : Nat) : R :=
  match n with
  | 0 => 1
  | n + 1 => factR n * natR (R := R) (n + 1)

theorem factR_pos (n : Nat) : 0 < factR (R := R) n := by
  induction n with
  | zero => exact OrderedRing.zero_lt_one
  | succ n ih => exact OrderedRing.mul_pos ih (natR_pos (Nat.succ_pos n))

/-- `x / y > 0` for positive `x`, `y`. -/
theorem div_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x / y := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos hx (inv_pos hy)

/-- `x / y ≥ 0` for non-negative `x`, positive `y`. -/
theorem div_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg hx (Preorder.le_of_lt (inv_pos hy))

/-- `Σ_{k<n} f k`, defined by recursion on `n`. -/
def sumNat (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumNat f n + f n

theorem sumNat_succ (f : Nat → R) (n : Nat) : sumNat f (n + 1) = sumNat f n + f n := rfl

theorem sumNat_add (f g : Nat → R) (n : Nat) :
    sumNat (fun k => f k + g k) n = sumNat f n + sumNat g n := by
  induction n with
  | zero => simp only [sumNat]; grind
  | succ n ih => rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]; grind

theorem sumNat_mul_left (c : R) (f : Nat → R) (n : Nat) :
    sumNat (fun k => c * f k) n = c * sumNat f n := by
  induction n with
  | zero => simp only [sumNat]; grind
  | succ n ih => rw [sumNat_succ, sumNat_succ, ih]; grind

theorem sumNat_congr {f g : Nat → R} (h : ∀ k, f k = g k) (n : Nat) :
    sumNat f n = sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumNat_succ, sumNat_succ, ih, h n]

/-- Sums agree when the summands agree below the bound. -/
theorem sumNat_congr_lt {f g : Nat → R} (h : ∀ k : Nat, k < n → f k = g k) : sumNat f n = sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_succ, sumNat_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    rw [h n (Nat.lt_succ_self n)]

theorem sumNat_nonneg {f : Nat → R} (h : ∀ k, 0 ≤ f k) (n : Nat) : 0 ≤ sumNat f n := by
  induction n with
  | zero => simp only [sumNat]; exact le_refl (0 : R)
  | succ n ih =>
    rw [sumNat_succ]
    have := OrderedAdd.add_le_add ih (h n)
    grind

theorem sumNat_const (c : R) (n : Nat) : sumNat (fun _ => c) n = natR n * c := by
  induction n with
  | zero => simp only [sumNat, natR_zero]; grind
  | succ n ih => rw [sumNat_succ, ih, natR_succ]; grind

/-- Re-indexing: `Σ_{k<n} f (k+1) = Σ_{k<n+1} f k - f 0`. -/
theorem sumNat_shift (f : Nat → R) (n : Nat) :
    sumNat (fun k => f (k + 1)) n = sumNat f (n + 1) - f 0 := by
  induction n with
  | zero => simp only [sumNat]; grind
  | succ n ih =>
    rw [sumNat_succ, sumNat_succ f (n + 1), sumNat_succ f n]
    rw [sumNat_succ f n] at ih
    rw [ih]; grind

/-- Splitting off the first term: `Σ_{k<n+2} f k = f 0 + Σ_{k<n+1} f (k+1)`. -/
theorem sumNat_succ_shift (f : Nat → R) (n : Nat) :
    sumNat f (n + 1 + 1) = f 0 + sumNat (fun k => f (k + 1)) (n + 1) := by
  rw [sumNat_shift f (n + 1)]; grind

/-! ### Binomial coefficients and the binomial theorem -/

/-- The binomial coefficient `binom n k = (n choose k)` as an element of `R`,
defined by Pascal's rule. -/
def binom (n k : Nat) : R :=
  match n, k with
  | 0, 0 => (1 : R)
  | 0, _ + 1 => (0 : R)
  | _ + 1, 0 => (1 : R)
  | n + 1, k + 1 => binom n (k + 1) + binom n k

/-- Pascal's rule. -/
theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = (binom n (k + 1) + binom n k : R) := rfl

theorem binom_zero_right (n : Nat) : binom n 0 = (1 : R) := by cases n <;> rfl

/-- `binom n k = 0` for `k > n`. -/
theorem binom_lt {n k : Nat} (h : n < k) : binom n k = (0 : R) := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [binom_succ_succ]
      have hk : n < k := by omega
      have h1 : n < k + 1 := by omega
      rw [ih h1, ih hk]
      grind

/-- Binomial coefficients are positive below the diagonal. -/
theorem binom_pos_of_le : ∀ {n k : Nat}, k ≤ n → (0 : R) < binom (R := R) n k := by
  intro n
  induction n with
  | zero => intro k hk; have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0; rw [binom_zero_right]; exact OrderedRing.zero_lt_one
  | succ n ih =>
    intro k hk
    cases k with
    | zero => rw [binom_zero_right]; exact OrderedRing.zero_lt_one
    | succ k =>
      rw [binom_succ_succ]
      have h1 : k ≤ n := Nat.le_of_succ_le_succ hk
      have hb : (0 : R) < binom n k := ih h1
      rcases Nat.lt_or_ge (k + 1) (n + 1) with hlt | hge
      · have ha : (0 : R) < binom n (k + 1) := ih (Nat.le_of_lt_succ hlt)
        grind
      · rw [binom_lt (n := n) (k := k + 1) (by omega)]; grind

theorem binom_self (n : Nat) : @Eq R (binom n n) 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_succ_succ, ih, binom_lt (Nat.lt_succ_self n)]
    grind

theorem binom_nonneg (n k : Nat) : (0 : R) ≤ binom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom] <;> exact OrderedRing.zero_le_one
  | succ n ih => cases k with
    | zero => rw [binom_zero_right]; exact OrderedRing.zero_le_one
    | succ k =>
      rw [binom_succ_succ]
      have := OrderedAdd.add_le_add (ih (k + 1)) (ih k)
      grind

/-- The polynomial `Σ_{k≤n} binom n k · x^k · y^(n-k)`. -/
def binomialSum (x y : R) (n : Nat) : R :=
  sumNat (fun k => binom n k * x ^ k * y ^ (n - k)) (n + 1)

/-- The binomial theorem: `(x + y)^n = Σ_{k≤n} binom n k · x^k · y^(n-k)` in any
commutative ring (here an ordered field). -/
theorem pow_add_binomialSum (x y : R) (n : Nat) : (x + y) ^ n = binomialSum x y n := by
  induction n with
  | zero =>
    rw [binomialSum, sumNat_succ, sumNat, Semiring.pow_zero, binom_zero_right, Semiring.pow_zero]
    grind
  | succ n ih =>
    have key : ∀ k : Nat,
        binom (n + 1) (k + 1) * x ^ (k + 1) * y ^ (n + 1 - (k + 1))
          = y * (binom n (k + 1) * x ^ (k + 1) * y ^ (n - (k + 1)))
            + x * (binom n k * x ^ k * y ^ (n - k)) := by
      intro k
      rw [binom_succ_succ]
      rw [show n + 1 - (k + 1) = n - k by omega]
      rcases Nat.lt_trichotomy k n with h | h | h
      · rw [Semiring.pow_succ x k, show n - k = (n - (k + 1)) + 1 from by omega,
          Semiring.pow_succ y (n - (k + 1))]
        grind
      · subst h
        rw [binom_lt (Nat.lt_succ_self k), Semiring.pow_succ x k]
        rw [show k - k = 0 from by omega, Semiring.pow_zero]
        rw [show k - (k + 1) = 0 from by omega, Semiring.pow_zero]
        rw [binom_self]
        grind
      · have hk1 : n < k + 1 := by omega
        have h1 : binom n (k + 1) = (0 : R) := binom_lt hk1
        have h2 : binom n k = (0 : R) := binom_lt h
        rw [h1, h2]; grind
    have hlast : binom n (n + 1) * x ^ (n + 1) * y ^ (n - (n + 1)) = (0 : R) := by
      rw [binom_lt (Nat.lt_succ_self n)]; grind
    have hshift : sumNat (fun k => binom n (k + 1) * x ^ (k + 1) * y ^ (n - (k + 1))) (n + 1)
        = binomialSum x y n - y ^ n := by
      rw [sumNat_shift (fun k => binom n k * x ^ k * y ^ (n - k)) (n + 1)]
      rw [sumNat_succ, hlast]
      rw [show binom n 0 * x ^ 0 * y ^ (n - 0) = y ^ n from by
        rw [binom_zero_right, Semiring.pow_zero, Nat.sub_zero]; grind]
      rw [Semiring.add_zero]
      rfl
    rw [Semiring.pow_succ, ih]
    show (binomialSum x y n) * (x + y) = _
    unfold binomialSum
    rw [sumNat_succ_shift (fun k => binom (n + 1) k * x ^ k * y ^ (n + 1 - k)) n]
    rw [show binom (n + 1) 0 * x ^ 0 * y ^ (n + 1 - 0) = y ^ (n + 1) from by
      rw [binom_zero_right, Semiring.pow_zero, Nat.sub_zero]; grind]
    rw [sumNat_congr key]
    rw [sumNat_add, sumNat_mul_left, sumNat_mul_left]
    rw [hshift]
    rw [show y ^ (n + 1) = y ^ n * y from Semiring.pow_succ y n]
    rw [show sumNat (fun k => binom n k * x ^ k * y ^ (n - k)) (n + 1) = binomialSum x y n from rfl]
    grind

/-- The total probability of [rand.dist.bern.bin]: the closed-form
probabilities `P(i | t, p)` for `i = 0, …, t` sum to `1`. -/
theorem binomialSum_prob (t : Nat) (p : R) :
    sumNat (fun i => binom t i * p ^ i * (1 - p) ^ (t - i)) (t + 1) = 1 := by
  change binomialSum p (1 - p) t = 1
  rw [← pow_add_binomialSum]
  rw [show p + (1 - p) = 1 from by grind, Semiring.one_pow]

end Field

/-! ## Real exponentiation and transcendental functions -/

section RealFuncs
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedAdd R] [OrderedRing R]

/-- The transcendental part of the real numbers used by the probability density
functions of [rand.dist]: the exponential, natural logarithm, square root, the
Gamma function and π, with the properties the densities rely on. The draft
takes these for granted; they are parameters of the formalization. -/
class RealFuncs (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
    [OrderedAdd R] [OrderedRing R] where
  /-- `exp`. -/
  exp : R → R
  /-- `ln`. -/
  ln : R → R
  /-- Square root. -/
  sqrt : R → R
  /-- `Γ`. -/
  gamma : R → R
  /-- `π`. -/
  pi : R
  /-- `exp x > 0`. -/
  exp_pos : ∀ x, 0 < exp x
  /-- `exp (x + y) = exp x · exp y`. -/
  exp_add : ∀ x y, exp (x + y) = exp x * exp y
  /-- `exp 0 = 1`. -/
  exp_zero : exp 0 = 1
  /-- `exp (ln x) = x` for `x > 0`. -/
  exp_ln : ∀ x, 0 < x → exp (ln x) = x
  /-- `sqrt x > 0` for `x > 0`. -/
  sqrt_pos : ∀ x, 0 < x → 0 < sqrt x
  /-- `Γ(x) > 0` for `x > 0`. -/
  gamma_pos : ∀ x, 0 < x → 0 < gamma x
  /-- `π > 0`. -/
  pi_pos : 0 < pi

variable [RealFuncs R]

/-- Real exponentiation `x ^ y = exp (y · ln x)`. Every base of a real power in
[rand.dist] is positive (`x`, `b`, `x/b`, `1 + m·x/n`, `2`, `m/n`), where this
is the mathematical power. -/
def rpow (x y : R) : R := RealFuncs.exp (y * RealFuncs.ln x)

theorem rpow_pos {x : R} (y : R) : (0 : R) < rpow x y := RealFuncs.exp_pos _

theorem rpow_zero (x : R) : rpow x 0 = 1 := by
  unfold rpow
  rw [Semiring.zero_mul, RealFuncs.exp_zero]

/-- `x ^ 1 = x` for positive `x`. -/
theorem rpow_one {x : R} (h : 0 < x) : rpow x 1 = x := by
  unfold rpow
  rw [Semiring.one_mul, RealFuncs.exp_ln x h]

/-- `exp (-x) = (exp x)⁻¹`. -/
theorem exp_neg (x : R) : RealFuncs.exp (-x) = (RealFuncs.exp x)⁻¹ := by
  apply Field.eq_inv_of_mul_eq_one
  rw [← RealFuncs.exp_add, Ring.neg_add_cancel]
  exact RealFuncs.exp_zero

/-- `exp (x - y) = exp x / exp y`. -/
theorem exp_sub (x y : R) : RealFuncs.exp (x - y) = RealFuncs.exp x / RealFuncs.exp y := by
  rw [Ring.sub_eq_add_neg, RealFuncs.exp_add, exp_neg, Field.div_eq_mul_inv]

end RealFuncs

/-! ## `numeric_limits` values used as default arguments -/

section Limits

/-- Model of the `IntType` of an integer distribution's `result_type`
([rand.req.dist]/3: `T` is an arithmetic type): its values are the mathematical
integers, and `numeric_limits<IntType>::max()` ([limits.numeric]) is
non-negative because `IntType` is a signed or unsigned integer type. -/
structure IntResult where
  /-- `numeric_limits<IntType>::max()`. -/
  max : Int
  max_nonneg : 0 ≤ max

/-- Model of the `RealType` of a real distribution's `result_type`: its values
are the ordered field `R`, and `numeric_limits<RealType>::max()`
([limits.floating]) is positive. -/
structure RealResult (R : Type) [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] where
  /-- `numeric_limits<RealType>::max()`. -/
  max : R
  max_pos : 0 < max
  /-- The largest finite value is at least `1` (every floating format in
  [basic.fundamental] represents `1`). -/
  one_le_max : 1 ≤ max

end Limits

end CppStd.Numerics.Part03
