import CppStd.Numerics.Part05.Cmath

/-!
# [c.math.abs]/4, [c.math.hypot3], [c.math.lerp], [c.math.fpclass]

The floating-point `abs`, three-dimensional `hypot`, `lerp`, and the
classification / comparison functions, over an abstract model of real
arithmetic (`RealAnalysis`) and of a floating-point type (`FpFormat`).
-/

namespace CppStd.Numerics.Part05

/-! ## Mathematical vocabulary delegated to mathematics -/

/-- [c.math], [sf.cmath]: the real numbers and the operations of analysis that
the draft's formulas use (`$\sqrt{x^2+y^2+z^2}$`, `$\Gamma$`, `$\int$`,
`$\sum_{k=0}^\infty$`, `$\lim$`, `$\mathsf{d}/\mathsf{d}x$`, ...). The draft
delegates their meaning to conventional mathematics (cf. ISO 80000-2), so they
are an explicit parameter; the project has no real-number library. -/
class RealAnalysis (R : Type) extends Add R, Sub R, Mul R, Div R, Neg R, LT R, LE R where
  /-- Embedding of the rationals. -/
  ofRat : Rat → R
  /-- Deciding `<`. -/
  decLt : ∀ a b : R, Decidable (a < b)
  /-- Deciding `≤`. -/
  decLe : ∀ a b : R, Decidable (a ≤ b)
  /-- Absolute value `|x|`. -/
  abs : R → R
  /-- Non-negative square root. -/
  sqrt : R → R
  /-- `e^x`. -/
  exp : R → R
  /-- Natural logarithm. -/
  log : R → R
  /-- Sine. -/
  sin : R → R
  /-- Cosine. -/
  cos : R → R
  /-- The gamma function `Γ`. -/
  gamma : R → R
  /-- `π`. -/
  pi : R
  /-- Real power `x^y`. -/
  rpow : R → R → R
  /-- Derivative of a function at a point. -/
  deriv : (R → R) → R → R
  /-- Definite integral `∫_a^b f`. -/
  integral : (R → R) → R → R → R
  /-- Improper integral `∫_a^∞ f`. -/
  integralToInf : (R → R) → R → R
  /-- Sum of a series `Σ_{k=0}^∞ f k`. -/
  tsum : (Nat → R) → R
  /-- Limit `lim_{μ→ν} f μ`. -/
  lim : (R → R) → R → R
  /-- Whether a real is an integer. -/
  isInteger : R → Bool
  /-- The embedding respects addition. -/
  ofRat_add : ∀ p q, ofRat (p + q) = ofRat p + ofRat q
  /-- The embedding respects multiplication. -/
  ofRat_mul : ∀ p q, ofRat (p * q) = ofRat p * ofRat q
  /-- The embedding respects the order. -/
  ofRat_lt : ∀ p q, ofRat p < ofRat q ↔ p < q
  /-- `≤` is `<` or `=`. -/
  le_iff : ∀ a b : R, a ≤ b ↔ a < b ∨ a = b
  /-- `|x|` is `x` or `-x`, whichever is non-negative. -/
  abs_def : ∀ x, abs x = if x < ofRat 0 then -x else x
  /-- The square root of a non-negative number squares to it. -/
  sqrt_sq : ∀ x, ofRat 0 ≤ x → sqrt x * sqrt x = x
  /-- The square root is non-negative. -/
  sqrt_nonneg : ∀ x, ofRat 0 ≤ sqrt x

/-- [c.math]: decidability of `<` on the model reals. -/
instance instDecidableLtReal {R : Type} [RealAnalysis R] (a b : R) : Decidable (a < b) :=
  RealAnalysis.decLt a b

/-- [c.math]: decidability of `≤` on the model reals. -/
instance instDecidableLeReal {R : Type} [RealAnalysis R] (a b : R) : Decidable (a ≤ b) :=
  RealAnalysis.decLe a b

/-- [c.math]: a rational constant as a real. -/
def rc {R : Type} [RealAnalysis R] (q : Rat) : R := RealAnalysis.ofRat q

/-- [c.math], [sf.cmath.general]/2: an abstract floating-point type
([basic.fundamental]/12; representation per ISO/IEC 60559 when
`numeric_limits::is_iec559`): its values, their classification
([c.math.fpclass]), sign bit, the real value of finite values, the quiet
comparison (`none` when unordered), subtraction, and the unspecified accuracy
relation "is an acceptable result for this exact mathematical value". -/
structure FpFormat (R : Type) [RealAnalysis R] where
  /-- The values of the type. -/
  F : Type
  /-- Category of a value. -/
  classify : F → FpClass
  /-- Sign bit. -/
  signbit : F → Bool
  /-- Real value of a finite value. -/
  toReal : F → R
  /-- Quiet comparison; `none` means unordered. -/
  cmp : F → F → Option Ordering
  /-- Floating-point subtraction `x - y`. -/
  sub : F → F → F
  /-- Accuracy relation between an exact real result and a returned value;
  the draft does not specify accuracy. -/
  approx : R → F → Prop
  /-- Two values are unordered exactly when one is a NaN (C 7.12.18). -/
  cmp_unordered : ∀ x y, cmp x y = none ↔ classify x = .nan ∨ classify y = .nan
  /-- A zero has real value 0. -/
  zero_toReal : ∀ x, classify x = .zero → toReal x = rc 0
  /-- Finite values compare as their real values. -/
  cmp_finite : ∀ x y, classify x ≠ .nan → classify x ≠ .infinite →
    classify y ≠ .nan → classify y ≠ .infinite →
    (cmp x y = some .lt ↔ toReal x < toReal y) ∧ (cmp x y = some .gt ↔ toReal y < toReal x)

/-! ## [c.math.fpclass]: classification / comparison functions -/

section fpclass
variable {R : Type} [RealAnalysis R] (fmt : FpFormat R)

/-- [c.math.fpclass]/1, C 7.12.4.1: `fpclassify(x)` returns the value of the
number classification macro appropriate to the value of its argument. -/
def FpFormat.fpclassify {I : Implementation} (C : CMathImpl I) (x : fmt.F) : Int :=
  C.fpClassValue (fmt.classify x)

/-- [c.math.fpclass]/1, C 7.12.4.3: `isfinite(x)`: zero, subnormal or normal,
not infinite or NaN. -/
def FpFormat.isfinite (x : fmt.F) : Bool :=
  match fmt.classify x with
  | .infinite | .nan => false
  | _ => true

/-- [c.math.fpclass]/1, C 7.12.4.4: `isinf(x)`. -/
def FpFormat.isinf (x : fmt.F) : Bool := fmt.classify x == .infinite

/-- [c.math.fpclass]/1, C 7.12.4.5: `isnan(x)`. -/
def FpFormat.isnan (x : fmt.F) : Bool := fmt.classify x == .nan

/-- [c.math.fpclass]/1, C 7.12.4.6: `isnormal(x)`: neither zero, subnormal,
infinite, nor NaN. -/
def FpFormat.isnormal (x : fmt.F) : Bool := fmt.classify x == .normal

/-- [c.math.fpclass]/1, C 7.12.18.1: `isgreater(x, y)` is `(x) > (y)` without
raising the invalid exception on unordered arguments. -/
def FpFormat.isgreater (x y : fmt.F) : Bool := fmt.cmp x y == some .gt

/-- [c.math.fpclass]/1, C 7.12.18.2: `isgreaterequal(x, y)`. -/
def FpFormat.isgreaterequal (x y : fmt.F) : Bool :=
  fmt.cmp x y == some .gt || fmt.cmp x y == some .eq

/-- [c.math.fpclass]/1, C 7.12.18.3: `isless(x, y)`. -/
def FpFormat.isless (x y : fmt.F) : Bool := fmt.cmp x y == some .lt

/-- [c.math.fpclass]/1, C 7.12.18.4: `islessequal(x, y)`. -/
def FpFormat.islessequal (x y : fmt.F) : Bool :=
  fmt.cmp x y == some .lt || fmt.cmp x y == some .eq

/-- [c.math.fpclass]/1, C 7.12.18.5: `islessgreater(x, y)` is
`(x) < (y) || (x) > (y)`. -/
def FpFormat.islessgreater (x y : fmt.F) : Bool :=
  fmt.cmp x y == some .lt || fmt.cmp x y == some .gt

/-- [c.math.fpclass]/1, C 7.12.18.6: `isunordered(x, y)`. -/
def FpFormat.isunordered (x y : fmt.F) : Bool := fmt.cmp x y == none

/-- [c.math.fpclass]/1: the built-in `==` on floating-point values, used by
the remarks of [c.math.lerp]. -/
def FpFormat.eq (x y : fmt.F) : Bool := fmt.cmp x y == some .eq

/-- [c.math.fpclass]/1: `fpclassify` determines the category: distinct
categories give distinct results. -/
theorem FpFormat.fpclassify_inj {I : Implementation} (C : CMathImpl I) (x y : fmt.F)
    (h : fmt.fpclassify C x = fmt.fpclassify C y) : fmt.classify x = fmt.classify y :=
  C.fpClassValue_inj _ _ h

/-- [c.math.fpclass]/1: a value is finite iff it is neither infinite nor NaN. -/
theorem FpFormat.isfinite_iff (x : fmt.F) :
    fmt.isfinite x = (!fmt.isinf x && !fmt.isnan x) := by
  unfold FpFormat.isfinite FpFormat.isinf FpFormat.isnan
  cases fmt.classify x <;> rfl

/-- [c.math.fpclass]/1: a normal value is finite. -/
theorem FpFormat.isnormal_isfinite (x : fmt.F) (h : fmt.isnormal x = true) :
    fmt.isfinite x = true := by
  unfold FpFormat.isnormal at h
  unfold FpFormat.isfinite
  cases hc : fmt.classify x <;> simp_all

/-- [c.math.fpclass]/1: `isunordered` holds exactly when an argument is a NaN. -/
theorem FpFormat.isunordered_iff (x y : fmt.F) :
    fmt.isunordered x y = true ↔ fmt.isnan x = true ∨ fmt.isnan y = true := by
  simp [FpFormat.isunordered, FpFormat.isnan, fmt.cmp_unordered]

/-- [c.math.fpclass]/1: exactly one of unordered, less, equal, greater holds. -/
theorem FpFormat.comparison_exclusive (x y : fmt.F) :
    (if fmt.isunordered x y then 1 else 0) + (if fmt.isless x y then 1 else 0) +
    (if fmt.eq x y then 1 else 0) + (if fmt.isgreater x y then 1 else 0) = 1 := by
  unfold FpFormat.isunordered FpFormat.isless FpFormat.eq FpFormat.isgreater
  cases fmt.cmp x y with
  | none => rfl
  | some o => cases o <;> rfl

/-- [c.math.fpclass]/1: `islessgreater(x, y)` is `isless(x, y) || isgreater(x, y)`,
and the `…equal` forms add equality. -/
theorem FpFormat.comparison_compose (x y : fmt.F) :
    fmt.islessgreater x y = (fmt.isless x y || fmt.isgreater x y) ∧
    fmt.islessequal x y = (fmt.isless x y || fmt.eq x y) ∧
    fmt.isgreaterequal x y = (fmt.isgreater x y || fmt.eq x y) :=
  ⟨rfl, rfl, rfl⟩

end fpclass

/-- [c.math.fpclass]/1: the twelve classification / comparison functions,
with the number of arguments of the C macro of the same name (C 7.12.4,
7.12.18) each behaves as. -/
def fpclassFunctions : List (String × Nat) := [
  ("fpclassify", 1), ("isfinite", 1), ("isinf", 1), ("isnan", 1), ("isnormal", 1),
  ("signbit", 1), ("isgreater", 2), ("isgreaterequal", 2), ("isless", 2),
  ("islessequal", 2), ("islessgreater", 2), ("isunordered", 2)]

-- every listed function is declared in the synopsis with a reference to
-- [c.math.fpclass], with that many placeholder parameters, and conversely
#guard fpclassFunctions.all fun (n, k) =>
  synopsis.any fun d => d.name == n && d.ref == "c.math.fpclass" &&
    d.params == List.replicate k .fp &&
    d.ret == (if n == "fpclassify" then .fixed .int else .fixed .bool)
#guard (synopsis.filter (·.ref == "c.math.fpclass")).map (·.name) =
  fpclassFunctions.map (·.1)

/-! ## [c.math.abs]/4: floating-point `abs` -/

/-- [c.math.abs]/4: "*Returns*: The absolute value of `x`" for
`constexpr floating-point-type abs(floating-point-type x)`: the category is
kept, the sign bit of a non-NaN result is clear, and a finite result has real
value `|x|`. -/
structure FabsSpec {R : Type} [RealAnalysis R] (fmt : FpFormat R) (abs : fmt.F → fmt.F) :
    Prop where
  /-- The category is unchanged (infinities stay infinite, NaNs stay NaN). -/
  classify_eq : ∀ x, fmt.classify (abs x) = fmt.classify x
  /-- The result is not negative. -/
  signbit_clear : ∀ x, fmt.classify x ≠ .nan → fmt.signbit (abs x) = false
  /-- The magnitude is that of the argument. -/
  value : ∀ x, fmt.isfinite x = true → fmt.toReal (abs x) = RealAnalysis.abs (fmt.toReal x)

/-- [c.math.abs]/4: `abs` is idempotent on categories and on finite values'
sign. -/
theorem FabsSpec.idem_classify {R : Type} [RealAnalysis R] {fmt : FpFormat R}
    {abs : fmt.F → fmt.F} (h : FabsSpec fmt abs) (x : fmt.F) :
    fmt.classify (abs (abs x)) = fmt.classify x := by
  rw [h.classify_eq, h.classify_eq]

/-! ## [c.math.hypot3] -/

/-- [c.math.hypot3]/1: the exact value `$\sqrt{x^2+y^2+z^2}$`. -/
def hypot3Exact {R : Type} [RealAnalysis R] (x y z : R) : R :=
  RealAnalysis.sqrt (x * x + y * y + z * z)

/-- [c.math.hypot3]/1: "*Returns*: `$\sqrt{x^2+y^2+z^2}$`" for the
three-argument `hypot`: for finite arguments the returned value is an
acceptable result for the exact value. -/
def Hypot3Spec {R : Type} [RealAnalysis R] (fmt : FpFormat R)
    (hypot : fmt.F → fmt.F → fmt.F → fmt.F) : Prop :=
  ∀ x y z, fmt.isfinite x = true → fmt.isfinite y = true → fmt.isfinite z = true →
    fmt.approx (hypot3Exact (fmt.toReal x) (fmt.toReal y) (fmt.toReal z)) (hypot x y z)

/-- [c.math.hypot3]/1: the exact value is non-negative. -/
theorem hypot3Exact_nonneg {R : Type} [RealAnalysis R] (x y z : R) :
    rc 0 ≤ hypot3Exact x y z := RealAnalysis.sqrt_nonneg _

/-- [c.math.hypot3]/1: the square of the exact value is `x²+y²+z²` when that
sum is non-negative (as it is for reals). -/
theorem hypot3Exact_sq {R : Type} [RealAnalysis R] (x y z : R)
    (h : rc 0 ≤ x * x + y * y + z * z) :
    hypot3Exact x y z * hypot3Exact x y z = x * x + y * y + z * z :=
  RealAnalysis.sqrt_sq _ h

/-- [c.math.hypot3]/1: integer squared three-dimensional hypotenuse, for
checking exact cases. -/
def hypot3Sq (x y z : Int) : Int := x * x + y * y + z * z

#guard hypot3Sq 2 3 6 = 7 * 7
#guard hypot3Sq 1 2 2 = 3 * 3
#guard hypot3Sq 0 3 4 = 5 * 5

/-! ## [c.math.lerp] -/

/-- [c.math.lerp]/1: the exact value `$a+t(b-a)$`. -/
def lerpExact {R : Type} [RealAnalysis R] (a b t : R) : R := a + t * (b - a)

/-- [c.math.lerp]/2: `CMP(x,y)` is `1` if `x > y`, `-1` if `x < y`, and `0`
otherwise (in particular when unordered). -/
def cmpSign : Option Ordering → Int
  | some .gt => 1
  | some .lt => -1
  | _ => 0

section lerp
variable {R : Type} [RealAnalysis R] (fmt : FpFormat R)

/-- [c.math.lerp]/2: `CMP(x,y)` on floating-point values. -/
def FpFormat.CMP (x y : fmt.F) : Int := cmpSign (fmt.cmp x y)

/-- [c.math.lerp]/1-2: specification of
`constexpr floating-point-type lerp(a, b, t) noexcept`. -/
structure LerpSpec (lerp : fmt.F → fmt.F → fmt.F → fmt.F) : Prop where
  /-- /1 *Returns*: `a+t(b-a)`. -/
  returns : ∀ a b t, fmt.isfinite a = true → fmt.isfinite b = true → fmt.isfinite t = true →
    fmt.approx (lerpExact (fmt.toReal a) (fmt.toReal b) (fmt.toReal t)) (lerp a b t)
  /-- /2: if `isfinite(a) && isfinite(b)` and `t == 0`, then `r == a`. -/
  at_zero : ∀ a b t, fmt.isfinite a = true → fmt.isfinite b = true →
    fmt.classify t = .zero → fmt.eq (lerp a b t) a = true
  /-- /2: ... if `t == 1`, then `r == b`. -/
  at_one : ∀ a b t, fmt.isfinite a = true → fmt.isfinite b = true →
    fmt.isfinite t = true → fmt.toReal t = rc 1 → fmt.eq (lerp a b t) b = true
  /-- /2: ... if `t >= 0 && t <= 1`, then `isfinite(r)`. -/
  finite_inside : ∀ a b t, fmt.isfinite a = true → fmt.isfinite b = true →
    fmt.isfinite t = true → rc 0 ≤ fmt.toReal t → fmt.toReal t ≤ rc 1 →
    fmt.isfinite (lerp a b t) = true
  /-- /2: ... if `isfinite(t) && a == b`, then `r == a`. -/
  degenerate : ∀ a b t, fmt.isfinite a = true → fmt.isfinite b = true →
    fmt.isfinite t = true → fmt.eq a b = true → fmt.eq (lerp a b t) a = true
  /-- /2: ... if `isfinite(t) || !isnan(t) && b - a != 0`, then `!isnan(r)`. -/
  not_nan : ∀ a b t, fmt.isfinite a = true → fmt.isfinite b = true →
    (fmt.isfinite t = true ∨
      (fmt.isnan t = false ∧ fmt.classify (fmt.sub b a) ≠ .zero)) →
    fmt.isnan (lerp a b t) = false
  /-- /2: for any `t1` and `t2`, the product of `CMP(lerp(a,b,t2), lerp(a,b,t1))`,
  `CMP(t2,t1)` and `CMP(b,a)` is non-negative. -/
  monotone : ∀ a b t1 t2,
    0 ≤ fmt.CMP (lerp a b t2) (lerp a b t1) * fmt.CMP t2 t1 * fmt.CMP b a

/-- [c.math.lerp]/2: at `t == 0` (a finite `t`) the result is not a NaN. -/
theorem LerpSpec.at_zero_value {lerp : fmt.F → fmt.F → fmt.F → fmt.F} (h : LerpSpec fmt lerp)
    (a b t : fmt.F) (ha : fmt.isfinite a = true) (hb : fmt.isfinite b = true)
    (ht : fmt.classify t = .zero) : fmt.isnan (lerp a b t) = false := by
  apply h.not_nan a b t ha hb
  left
  unfold FpFormat.isfinite
  rw [ht]

end lerp

/-! ### The exact formula satisfies the remarks -/

/-- [c.math.lerp]/1: `a+t(b-a)` in exact rational arithmetic. -/
def lerpQ (a b t : Rat) : Rat := a + t * (b - a)

/-- [c.math.lerp]/2: `CMP` on rationals. -/
def cmpQ (x y : Rat) : Int := if y < x then 1 else if x < y then -1 else 0

/-- [c.math.lerp]/2: exact `lerp` at `t = 0` is `a`. -/
theorem lerpQ_zero (a b : Rat) : lerpQ a b 0 = a := by unfold lerpQ; grind

/-- [c.math.lerp]/2: exact `lerp` at `t = 1` is `b`. -/
theorem lerpQ_one (a b : Rat) : lerpQ a b 1 = b := by unfold lerpQ; grind

/-- [c.math.lerp]/2: exact `lerp` with `a = b` is `a`. -/
theorem lerpQ_same (a t : Rat) : lerpQ a a t = a := by unfold lerpQ; grind

/-- [c.math.lerp]/2: difference of two exact interpolants. -/
theorem lerpQ_sub (a b t1 t2 : Rat) :
    lerpQ a b t2 - lerpQ a b t1 = (t2 - t1) * (b - a) := by unfold lerpQ; grind

/-- [c.math.lerp]/2: the monotonicity remark holds for the exact formula: the
product of `CMP(lerp(a,b,t2), lerp(a,b,t1))`, `CMP(t2,t1)`, `CMP(b,a)` is
non-negative. -/
theorem lerpQ_monotone (a b t1 t2 : Rat) :
    0 ≤ cmpQ (lerpQ a b t2) (lerpQ a b t1) * cmpQ t2 t1 * cmpQ b a := by
  have k := lerpQ_sub a b t1 t2
  unfold cmpQ
  by_cases h1 : t1 < t2 <;> by_cases h2 : t2 < t1 <;>
    by_cases g1 : a < b <;> by_cases g2 : b < a <;> simp only [h1, h2, g1, g2, ite_true, ite_false]
  all_goals first
    | (exfalso; grind)
    | (simp; done)
    | skip
  · have p := @Rat.mul_pos (t2 - t1) (b - a) (by grind) (by grind)
    have : lerpQ a b t1 < lerpQ a b t2 := by grind
    simp [this]
  · have p := @Rat.mul_pos (t2 - t1) (a - b) (by grind) (by grind)
    have : lerpQ a b t2 < lerpQ a b t1 := by grind
    have n : ¬ lerpQ a b t1 < lerpQ a b t2 := by grind
    simp [this, n]
  · have p := @Rat.mul_pos (t1 - t2) (b - a) (by grind) (by grind)
    have : lerpQ a b t2 < lerpQ a b t1 := by grind
    have n : ¬ lerpQ a b t1 < lerpQ a b t2 := by grind
    simp [this, n]
  · have p := @Rat.mul_pos (t1 - t2) (a - b) (by grind) (by grind)
    have : lerpQ a b t1 < lerpQ a b t2 := by grind
    simp [this]

#guard lerpQ 1 3 (1/2) = 2
#guard lerpQ 10 20 (3/10) = 13
#guard lerpQ 0 8 (-1/4) = -2
#guard lerpQ 5 5 100 = 5

end CppStd.Numerics.Part05
