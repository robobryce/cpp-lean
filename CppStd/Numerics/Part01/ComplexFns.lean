import CppStd.Numerics.Part01.Complex

/-!
# [complex.value.ops], [complex.transcendentals], [complex.tuple], [cmplx.over], [complex.literals]

The real elementary functions belong to [c.math] (and through it to ISO C);
they are a parameter (`RealMath`). The complex functions are given by their
mathematical definitions in terms of them. The functions that the draft
defines by reference to ISO C (`cproj`, `cacos`, …) are taken from the C
library as parameters, with the range constraints ISO C 7.3 states.
-/

set_option linter.unusedSectionVars false

namespace CppStd.Numerics.Part01

/-- The real functions of [c.math] / ISO C 7.12 that the complex functions
are defined with, for a floating-point type `T`. -/
structure RealMath (T : Type) where
  sqrt : T → T
  exp : T → T
  log : T → T
  sin : T → T
  cos : T → T
  sinh : T → T
  cosh : T → T
  atan2 : T → T → T
  hypot : T → T → T
  copysign : T → T → T
  /-- `x / 2`. -/
  half : T → T
  /-- `x <= y`. -/
  le : T → T → Bool
  isNaN : T → Bool
  isInf : T → Bool
  /-- The macro `INFINITY`. -/
  infinity : T
  /-- π. -/
  pi : T

/-- `isfinite`: neither infinite nor NaN ([c.math.fpclass]). -/
def RealMath.isFinite {T : Type} (M : RealMath T) (x : T) : Bool := !M.isNaN x && !M.isInf x

/-- Properties of the real functions (ISO C 7.12.4.4, 7.12.7.10) that the
range statements of [complex.transcendentals] rest on. -/
structure RealMath.Lawful {T : Type} [Neg T] [OfNat T 0] (M : RealMath T) : Prop where
  /-- `atan2` returns values in [−π, π]. -/
  atan2_range : ∀ y x, M.isNaN (M.atan2 y x) = false →
    M.le (-M.pi) (M.atan2 y x) = true ∧ M.le (M.atan2 y x) M.pi = true
  /-- `sqrt` returns nonnegative values. -/
  sqrt_nonneg : ∀ x, M.isNaN (M.sqrt x) = false → M.le 0 (M.sqrt x) = true

/-- `RealMath` for IEEE binary64, used for the checks in this file. -/
def floatMath : RealMath Float where
  sqrt := Float.sqrt
  exp := Float.exp
  log := Float.log
  sin := Float.sin
  cos := Float.cos
  sinh := Float.sinh
  cosh := Float.cosh
  atan2 := Float.atan2
  hypot := fun x y => Float.sqrt (x * x + y * y)
  copysign := fun x y => if y < 0 || (y == 0 && 1 / y < 0) then -x.abs else x.abs
  half := (· / 2)
  le := fun x y => x ≤ y
  isNaN := Float.isNaN
  isInf := Float.isInf
  infinity := 1 / 0
  pi := 3.141592653589793

namespace Complex

section
variable {T : Type} [Add T] [Sub T] [Mul T] [Div T] [Neg T] [BEq T] [OfNat T 0]

/-! ## [complex.value.ops] -/

/-- [complex.value.ops]/1: `real(const complex<T>& x)` returns `x.real()`. -/
def valReal (x : Complex T) : T := x.real

/-- [complex.value.ops]/2: `imag(const complex<T>& x)` returns `x.imag()`. -/
def valImag (x : Complex T) : T := x.imag

/-- [complex.value.ops]/3: `abs(x)` returns the magnitude of `x`. -/
def abs (M : RealMath T) (x : Complex T) : T := M.hypot x.re x.im

/-- [complex.value.ops]/4: `arg(x)` returns the phase angle of `x`, or
`atan2(imag(x), real(x))`. -/
def arg (M : RealMath T) (x : Complex T) : T := M.atan2 (valImag x) (valReal x)

/-- [complex.value.ops]/5: `norm(x)` returns the squared magnitude of `x`. -/
def norm (x : Complex T) : T := x.re * x.re + x.im * x.im

/-- [complex.value.ops]/6: `conj(x)` returns the complex conjugate of `x`. -/
def conj (x : Complex T) : Complex T := ⟨x.re, -x.im⟩

/-- [complex.value.ops]/7–8: `proj(x)` returns the projection of `x` onto the
Riemann sphere; it "behaves the same as the C function `cproj`" (ISO C
7.3.9.5): `z` projects to `z`, except that every complex infinity — a value
with an infinite part, even if the other part is a NaN — projects to positive
infinity on the real axis, `INFINITY + I * copysign(0.0, cimag(z))`. -/
def proj (M : RealMath T) (x : Complex T) : Complex T :=
  if M.isInf x.re || M.isInf x.im then ⟨M.infinity, M.copysign 0 x.im⟩ else x

/-- [complex.value.ops]/8: `proj` is the identity on values without an
infinite part. -/
theorem proj_of_finite (M : RealMath T) (x : Complex T) (hr : M.isInf x.re = false)
    (hi : M.isInf x.im = false) : proj M x = x := by simp [proj, hr, hi]

/-- [complex.value.ops]/8: all complex infinities project to the same real
part, `INFINITY`. -/
theorem proj_of_inf (M : RealMath T) (x : Complex T) (h : M.isInf x.re = true ∨ M.isInf x.im = true) :
    (proj M x).re = M.infinity := by
  rcases h with h | h <;> simp [proj, h]

/-- [complex.value.ops]/9: *Preconditions* of `polar(rho, theta)`: "`rho` is
non-negative and non-NaN. `theta` is finite." -/
def polarPre (M : RealMath T) (rho theta : T) : Bool :=
  M.le 0 rho && !M.isNaN rho && M.isFinite theta

/-- [complex.value.ops]/10: `polar(const T& rho, const T& theta = T())`
returns the complex value whose magnitude is `rho` and whose phase angle is
`theta`. -/
def polar (M : RealMath T) (rho : T) (theta : T := 0) : Complex T :=
  ⟨rho * M.cos theta, rho * M.sin theta⟩

/-- [complex.value.ops]/9: a call that violates the precondition has undefined
behavior ([structure.specifications]). -/
def polarBehavior (M : RealMath T) (rho theta : T) : BehaviorClass :=
  if polarPre M rho theta then .defined else .undefined

/-! ## [complex.transcendentals]

Writing `x = a + bi`. -/

/-- [complex.transcendentals]/13: `cos(x)`, the complex cosine:
`cos a cosh b − i sin a sinh b`. -/
def cos (M : RealMath T) (x : Complex T) : Complex T :=
  ⟨M.cos x.re * M.cosh x.im, -(M.sin x.re * M.sinh x.im)⟩

/-- [complex.transcendentals]/14: `cosh(x)`, the complex hyperbolic cosine:
`cosh a cos b + i sinh a sin b`. -/
def cosh (M : RealMath T) (x : Complex T) : Complex T :=
  ⟨M.cosh x.re * M.cos x.im, M.sinh x.re * M.sin x.im⟩

/-- [complex.transcendentals]/15: `exp(x)`, the complex base-e exponential:
`eᵃ (cos b + i sin b)`. -/
def exp (M : RealMath T) (x : Complex T) : Complex T :=
  ⟨M.exp x.re * M.cos x.im, M.exp x.re * M.sin x.im⟩

/-- [complex.transcendentals]/16: `log(x)`, the complex natural logarithm:
`ln |x| + i arg x` (the principal value). -/
def log (M : RealMath T) (x : Complex T) : Complex T := ⟨M.log (abs M x), arg M x⟩

/-- [complex.transcendentals]/16: "For all `x`, `imag(log(x))` lies in the
interval [−π, π]." -/
theorem log_imag_range (M : RealMath T) (L : M.Lawful) (x : Complex T)
    (h : M.isNaN (valImag (log M x)) = false) :
    M.le (-M.pi) (valImag (log M x)) = true ∧ M.le (valImag (log M x)) M.pi = true :=
  L.atan2_range _ _ h

/-- [complex.transcendentals]/16 with [complex.numbers.general]/3: the
logarithm of zero is not mathematically defined, so `log(0)` is undefined
behavior as far as this document is concerned. -/
def logBehavior (x : Complex T) (representable : Bool) : BehaviorClass :=
  resultBehavior (!(x.re == 0 && x.im == 0)) representable

/-- [complex.transcendentals]/18: `log10(x)`, the complex common logarithm,
"defined as `log(x) / log(10)`". -/
def log10 [OfNat T 10] (M : RealMath T) (x : Complex T) : Complex T :=
  (log M x).divAssignScalar (M.log 10)

/-- [complex.transcendentals]/20: the value of `pow(0, 0)` is
implementation-defined. -/
structure PowImpl (T : Type) where
  pow00 : Complex T

/-- [complex.transcendentals]/20: the behavior class of `pow(0, 0)`. -/
def pow00Class : BehaviorClass := .implementationDefined

/-- [complex.transcendentals]/20: `pow(x, y)`, the complex power of base `x`
raised to the `y`-th power, "defined as `exp(y * log(x))`"; `pow(0, 0)` is
implementation-defined. The three overloads `(complex, complex)`,
`(complex, T)` and `(T, complex)` are covered by `Operand`. -/
def pow (M : RealMath T) (I : PowImpl T) (x y : Operand T) : Complex T :=
  let xc := x.toComplex
  let yc := y.toComplex
  if xc.eqScalar 0 && yc.eqScalar 0 then I.pow00
  else exp M (mul (.cplx yc) (.cplx (log M xc)))

/-- [complex.transcendentals]/22: `sin(x)`, the complex sine:
`sin a cosh b + i cos a sinh b`. -/
def sin (M : RealMath T) (x : Complex T) : Complex T :=
  ⟨M.sin x.re * M.cosh x.im, M.cos x.re * M.sinh x.im⟩

/-- [complex.transcendentals]/23: `sinh(x)`, the complex hyperbolic sine:
`sinh a cos b + i cosh a sin b`. -/
def sinh (M : RealMath T) (x : Complex T) : Complex T :=
  ⟨M.sinh x.re * M.cos x.im, M.cosh x.re * M.sin x.im⟩

/-- [complex.transcendentals]/24: `sqrt(x)`, the complex square root "in the
range of the right half-plane": with `m = |x|`,
`√((m + a)/2) + i sgn(b) √((m − a)/2)`, the sign taken from the imaginary
part (including a signed zero, which selects the side of the branch cut). -/
def sqrt (M : RealMath T) (x : Complex T) : Complex T :=
  let m := abs M x
  ⟨M.sqrt (M.half (m + x.re)), M.copysign (M.sqrt (M.half (m - x.re))) x.im⟩

/-- [complex.transcendentals]/24: the result of `sqrt` is in the right
half-plane: its real part is nonnegative. -/
theorem sqrt_right_half_plane (M : RealMath T) (L : M.Lawful) (x : Complex T)
    (h : M.isNaN (valReal (sqrt M x)) = false) : M.le 0 (valReal (sqrt M x)) = true :=
  L.sqrt_nonneg _ h

/-- [complex.transcendentals]/26: `tan(x)`, the complex tangent
`sin x / cos x`. -/
def tan (M : RealMath T) (x : Complex T) : Complex T := (sin M x).divAssign (cos M x)

/-- [complex.transcendentals]/27: `tanh(x)`, the complex hyperbolic tangent
`sinh x / cosh x`. -/
def tanh (M : RealMath T) (x : Complex T) : Complex T := (sinh M x).divAssign (cosh M x)

/-- [complex.transcendentals]/1–12: the inverse functions "behave the same as"
the C functions `cacos`, `casin`, `catan`, `cacosh`, `casinh`, `catanh` (ISO C
7.3.5.1–7.3.5.3, 7.3.6.1–7.3.6.3), which are a parameter. The constraints are
the ranges ISO C states for their results. -/
structure CComplexLib (T : Type) [Neg T] [OfNat T 0] (M : RealMath T) where
  cacos : Complex T → Complex T
  casin : Complex T → Complex T
  catan : Complex T → Complex T
  cacosh : Complex T → Complex T
  casinh : Complex T → Complex T
  catanh : Complex T → Complex T
  /-- 7.3.5.1: `cacos` values lie in a strip with real part in [0, π]. -/
  cacos_range : ∀ z, M.isNaN (cacos z).re = false →
    M.le 0 (cacos z).re = true ∧ M.le (cacos z).re M.pi = true
  /-- 7.3.5.2: `casin` values have real part in [−π/2, π/2]. -/
  casin_range : ∀ z, M.isNaN (casin z).re = false →
    M.le (-M.half M.pi) (casin z).re = true ∧ M.le (casin z).re (M.half M.pi) = true
  /-- 7.3.5.3: `catan` values have real part in [−π/2, π/2]. -/
  catan_range : ∀ z, M.isNaN (catan z).re = false →
    M.le (-M.half M.pi) (catan z).re = true ∧ M.le (catan z).re (M.half M.pi) = true
  /-- 7.3.6.1: `cacosh` values have nonnegative real part and imaginary part
  in [−π, π]. -/
  cacosh_range : ∀ z, M.isNaN (cacosh z).re = false → M.isNaN (cacosh z).im = false →
    M.le 0 (cacosh z).re = true ∧
    M.le (-M.pi) (cacosh z).im = true ∧ M.le (cacosh z).im M.pi = true
  /-- 7.3.6.2: `casinh` values have imaginary part in [−π/2, π/2]. -/
  casinh_range : ∀ z, M.isNaN (casinh z).im = false →
    M.le (-M.half M.pi) (casinh z).im = true ∧ M.le (casinh z).im (M.half M.pi) = true
  /-- 7.3.6.3: `catanh` values have imaginary part in [−π/2, π/2]. -/
  catanh_range : ∀ z, M.isNaN (catanh z).im = false →
    M.le (-M.half M.pi) (catanh z).im = true ∧ M.le (catanh z).im (M.half M.pi) = true

variable {M : RealMath T}

/-- [complex.transcendentals]/1–2: `acos(x)`, the complex arc cosine; behaves
the same as `cacos`. -/
def acos (C : CComplexLib T M) (x : Complex T) : Complex T := C.cacos x

/-- [complex.transcendentals]/3–4: `asin(x)`, the complex arc sine; behaves
the same as `casin`. -/
def asin (C : CComplexLib T M) (x : Complex T) : Complex T := C.casin x

/-- [complex.transcendentals]/5–6: `atan(x)`, the complex arc tangent; behaves
the same as `catan`. -/
def atan (C : CComplexLib T M) (x : Complex T) : Complex T := C.catan x

/-- [complex.transcendentals]/7–8: `acosh(x)`, the complex arc hyperbolic
cosine; behaves the same as `cacosh`. -/
def acosh (C : CComplexLib T M) (x : Complex T) : Complex T := C.cacosh x

/-- [complex.transcendentals]/9–10: `asinh(x)`, the complex arc hyperbolic
sine; behaves the same as `casinh`. -/
def asinh (C : CComplexLib T M) (x : Complex T) : Complex T := C.casinh x

/-- [complex.transcendentals]/11–12: `atanh(x)`, the complex arc hyperbolic
tangent; behaves the same as `catanh`. -/
def atanh (C : CComplexLib T M) (x : Complex T) : Complex T := C.catanh x

end

/-- The function templates of [complex.transcendentals], in the order of the
subclause. -/
inductive Transcendental where
  | acos | asin | atan | acosh | asinh | atanh | cos | cosh | exp | log | log10 | pow
  | sin | sinh | sqrt | tan | tanh
  deriving Repr, DecidableEq

/-- The C function a transcendental "behaves the same as"
([complex.transcendentals]/2,4,6,8,10,12), with its ISO C subclause. -/
def Transcendental.cFunction : Transcendental → Option (String × String)
  | .acos => some ("cacos", "7.3.5.1")
  | .asin => some ("casin", "7.3.5.2")
  | .atan => some ("catan", "7.3.5.3")
  | .acosh => some ("cacosh", "7.3.6.1")
  | .asinh => some ("casinh", "7.3.6.2")
  | .atanh => some ("catanh", "7.3.6.3")
  | _ => none

/-- [complex.transcendentals]/17,19,21,25: *Remarks*: "The branch cuts are
along the negative real axis" — the functions for which this document states
the branch cut. -/
def Transcendental.cutAlongNegativeRealAxis : Transcendental → Bool
  | .log | .log10 | .pow | .sqrt => true
  | _ => false

/-- [complex.transcendentals]/17,19,21,25: the negative real axis: the points
`a + 0i` with `a < 0`. -/
def onNegativeRealAxis {T : Type} [BEq T] [OfNat T 0] (M : RealMath T) (x : Complex T) : Bool :=
  x.im == 0 && M.le x.re 0 && !(x.re == 0)

#guard (List.filter Transcendental.cutAlongNegativeRealAxis
  [.acos, .asin, .atan, .acosh, .asinh, .atanh, .cos, .cosh, .exp, .log, .log10, .pow,
   .sin, .sinh, .sqrt, .tan, .tanh]) == [.log, .log10, .pow, .sqrt]

/-! ### Checks with IEEE doubles -/

/-- Approximate equality of doubles for the [complex.transcendentals] checks. -/
private def close (a b : Float) : Bool := (a - b).abs < 1e-12
/-- Approximate equality of a `complex<double>` with `a + bi` for the [complex.transcendentals] checks. -/
private def closeC (z : Complex Float) (a b : Float) : Bool := close z.re a && close z.im b
/-- The real functions used in the [complex.transcendentals] checks. -/
private def fm := floatMath
/-- π as a double, for the [complex.transcendentals] checks. -/
private def π : Float := floatMath.pi

#guard abs fm ⟨3, 4⟩ == 5
#guard norm (⟨3, 4⟩ : Complex Float) == 25
#guard close (arg fm ⟨0, 1⟩) (π / 2) && close (arg fm ⟨-1, 0⟩) π
#guard conj (⟨3, 4⟩ : Complex Int) == ⟨3, -4⟩
#guard closeC (polar fm 2 (π / 2)) 0 2 && closeC (polar fm 2) 2 0
#guard polarPre fm 2 1 && !polarPre fm (-1) 0 && !polarPre fm (0 / 0) 0 && !polarPre fm 1 (1 / 0)
#guard polarBehavior fm (-1) 0 == .undefined
-- [complex.value.ops]/8: cproj.
#guard (proj fm ⟨1, 2⟩).re == 1 && (proj fm ⟨1, 2⟩).im == 2
#guard (proj fm ⟨-1 / 0, -3⟩).re == 1 / 0 && 1 / (proj fm ⟨-1 / 0, -3⟩).im == -1 / 0
#guard (proj fm ⟨0 / 0, 1 / 0⟩).re == 1 / 0 && (proj fm ⟨0 / 0, 1 / 0⟩).im == 0
#guard closeC (exp fm ⟨0, 0⟩) 1 0 && closeC (exp fm ⟨0, π⟩) (-1) 0     -- e^{iπ} = −1
#guard closeC (log fm ⟨1, 0⟩) 0 0 && closeC (log fm ⟨0, 1⟩) 0 (π / 2)
#guard closeC (log10 fm ⟨100, 0⟩) 2 0
-- [complex.transcendentals]/17: the branch cut of log: the two sides differ by 2πi.
#guard closeC (log fm ⟨-1, 0.0⟩) 0 π && closeC (log fm ⟨-1, -0.0⟩) 0 (-π)
#guard onNegativeRealAxis fm ⟨-1, 0⟩ && !onNegativeRealAxis fm ⟨1, 0⟩ &&
  !onNegativeRealAxis fm ⟨-1, 1⟩
-- [complex.transcendentals]/24–25: sqrt, right half-plane, and its branch cut.
#guard closeC (sqrt fm ⟨-4, 0.0⟩) 0 2 && closeC (sqrt fm ⟨-4, -0.0⟩) 0 (-2)
#guard closeC (sqrt fm ⟨3, 4⟩) 2 1 && closeC (sqrt fm ⟨3, -4⟩) 2 (-1)
#guard closeC (pow fm ⟨⟨7, 7⟩⟩ (.cplx ⟨0, 1⟩) (.scalar 2)) (-1) 0       -- i² = −1
#guard closeC (pow fm ⟨⟨7, 7⟩⟩ (.scalar 2) (.cplx ⟨3, 0⟩)) 8 0
#guard closeC (pow fm ⟨⟨7, 7⟩⟩ (.scalar 0) (.scalar 0)) 7 7             -- pow(0, 0)
#guard closeC (cos fm ⟨0, 0⟩) 1 0 && closeC (sin fm ⟨π / 2, 0⟩) 1 0
#guard closeC (cosh fm ⟨0, π⟩) (-1) 0 && closeC (sinh fm ⟨0, π / 2⟩) 0 1
#guard closeC (tan fm ⟨π / 4, 0⟩) 1 0 && closeC (tanh fm ⟨0, π / 4⟩) 0 1
-- sin² + cos² = 1 at a complex point.
#guard closeC (add (.cplx (mul (.cplx (sin fm ⟨1, 2⟩)) (.cplx (sin fm ⟨1, 2⟩))))
  (.cplx (mul (.cplx (cos fm ⟨1, 2⟩)) (.cplx (cos fm ⟨1, 2⟩))))) 1 0
#guard logBehavior (⟨0, 0⟩ : Complex Float) true == .undefined
#guard logBehavior (⟨0, 1⟩ : Complex Float) true == .defined

/-! ### Algebraic consequences (exact scalars) -/

/-- [complex.value.ops]/6: conjugation is an involution. -/
theorem conj_conj (z : Complex Int) : conj (conj z) = z := by
  cases z; simp [conj]

/-- [complex.value.ops]/5,6: `x * conj(x)` is the real number `norm(x)`. -/
theorem mul_conj (z : Complex Int) : z.mulAssign (conj z) = ctor (norm z) := by
  simp only [mulAssign, conj, ctor, norm, Complex.mk.injEq]
  constructor <;> grind

/-- [complex.value.ops]/5: the squared magnitude is multiplicative. -/
theorem norm_mul (z w : Complex Int) : norm (z.mulAssign w) = norm z * norm w := by
  simp only [mulAssign, norm]
  grind

/-- [complex.value.ops]/6: conjugation distributes over multiplication. -/
theorem conj_mul (z w : Complex Int) : conj (z.mulAssign w) = (conj z).mulAssign (conj w) := by
  simp only [mulAssign, conj, Complex.mk.injEq]
  constructor <;> grind

/-- [complex.value.ops]/5: the squared magnitude is nonnegative. -/
theorem norm_nonneg (z : Complex Int) : 0 ≤ norm z := by
  simp only [norm]
  have sq : ∀ a : Int, 0 ≤ a * a := fun a => by
    rcases Int.le_total 0 a with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have h1 := sq z.re
  have h2 := sq z.im
  omega

/-! ## [complex.tuple] -/

/-- [complex.tuple]: `tuple_size<complex<T>>` is `integral_constant<size_t, 2>`. -/
abbrev tupleSize : Nat := 2

/-- [complex.tuple]/1,2: *Mandates*: `I < 2` is `true`, for
`tuple_element<I, complex<T>>` and for `get<I>`; otherwise the program is
ill-formed. -/
def tupleIndexConformance (I : Nat) : Conformance :=
  if I < tupleSize then .wellFormed else .illFormed

/-- [complex.tuple]: `tuple_element<I, complex<T>>::type` is `T`, for the
indices allowed by the *Mandates*. -/
abbrev TupleElement (T : Type) (_I : Fin tupleSize) : Type := T

/-- [complex.tuple]/3: `get<I>(z)` returns a reference to the real part of `z`
if `I == 0` is `true`, otherwise a reference to the imaginary part of `z`.
This is the value the reference designates. -/
def get {T : Type} (I : Fin tupleSize) (z : Complex T) : TupleElement T I :=
  if I = 0 then z.re else z.im

/-- [complex.tuple]/3: the result is a reference *to the part of `z`*: storing
through the reference returned by `get<I>(z)` (for the `complex<T>&`
overload). -/
def setThroughGet {T : Type} (I : Fin tupleSize) (z : Complex T) (v : T) : Complex T :=
  if I = 0 then { z with re := v } else { z with im := v }

/-- [complex.tuple]/3: a store through `get<I>(z)` is seen by `get<I>(z)` and
does not affect the other part. -/
theorem get_setThroughGet {T : Type} (I J : Fin tupleSize) (z : Complex T) (v : T) :
    get J (setThroughGet I z v) = if J = I then v else get J z := by
  match I, J with
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 1, 0 => rfl
  | 1, 1 => rfl

/-- [complex.tuple]/3 and [complex.numbers.general]/4: `get<I>(z)` designates
the same object as element `I` of the array view. -/
theorem get_eq_asArray {T : Type} (I : Fin tupleSize) (z : Complex T) : get I z = z.asArray I := by
  match I with
  | 0 => rfl
  | 1 => rfl

/-- [complex.tuple]: one of the four overloads of `get`: the parameter type
`cv complex<T>&`/`&&` and the return type `cv T&`/`&&`. -/
structure GetOverload where
  paramConst : Bool
  paramRef : RefKind
  resultConst : Bool
  resultRef : RefKind
  isNoexcept : Bool
  deriving Repr, DecidableEq

/-- [complex.tuple]: the overloads of `get`, in the order of the
declaration. -/
def getOverloads : List GetOverload := [
  ⟨false, .lvalue, false, .lvalue, true⟩,
  ⟨false, .rvalue, false, .rvalue, true⟩,
  ⟨true, .lvalue, true, .lvalue, true⟩,
  ⟨true, .rvalue, true, .rvalue, true⟩]

/-- [complex.tuple]: each overload of `get` returns a reference with the
constness and value category of its parameter, and is `noexcept`. -/
theorem getOverloads_spec : ∀ o ∈ getOverloads,
    o.resultConst = o.paramConst ∧ o.resultRef = o.paramRef ∧ o.isNoexcept = true := by decide

#guard tupleIndexConformance 0 == .wellFormed && tupleIndexConformance 1 == .wellFormed
#guard tupleIndexConformance 2 == .illFormed
#guard get 0 (⟨3, 4⟩ : Complex Int) == (3 : Int) && get 1 (⟨3, 4⟩ : Complex Int) == (4 : Int)

/-! ## [cmplx.over] -/

/-- [cmplx.over]/1: the function templates that have additional constexpr
overloads. -/
def additionalOverloadFunctions : List String := ["arg", "conj", "imag", "norm", "proj", "real"]

/-- [cmplx.over]/2: the additional overloads are sufficient to ensure: "If the
argument has a floating-point type `T`, then it is effectively cast to
`complex<T>`. Otherwise, if the argument has integer type, then it is
effectively cast to `complex<double>`." The result is the `T` of the
`complex<T>` the argument is cast to; `none` when no additional overload
applies. -/
def effectiveCast (arg : Fundamental) : Option Fundamental :=
  if arg.isFloatingPoint then some arg
  else if arg.isIntegral then some .double
  else none

/-- [cmplx.over]/2: the value an additional overload computes: the function
applied to the argument converted to a complex number with zero imaginary
part. -/
def viaEffectiveCast {A T R : Type} [OfNat T 0] (conv : A → T) (f : Complex T → R) (a : A) : R :=
  f (ctor (conv a))

/-- [cmplx.over]/3: `T3` "is `double` if `T2` is an integer type and `T2`
otherwise". -/
def powT3 (T2 : Fundamental) : Fundamental := if T2.isIntegral then .double else T2

/-- [cmplx.over]/3: for a call of `pow` with one argument of type
`complex<T1>` and the other of type `T2` or `complex<T2>`, both arguments are
effectively cast to `complex<common_type_t<T1, T3>>`. `commonType` is
`common_type_t` ([meta.trans.other]), `none` when it is not well-formed. -/
def powEffectiveType (commonType : Fundamental → Fundamental → Option Fundamental)
    (T1 T2 : Fundamental) : Option Fundamental :=
  commonType T1 (powT3 T2)

/-- [cmplx.over]/3: "If `common_type_t<T1, T3>` is not well-formed, then the
program is ill-formed." -/
def powConformance (commonType : Fundamental → Fundamental → Option Fundamental)
    (T1 T2 : Fundamental) : Conformance :=
  if (powEffectiveType commonType T1 T2).isSome then .wellFormed else .illFormed

/-- `common_type_t` restricted to the standard floating-point types (the
usual arithmetic conversions, [expr.arith.conv]); used for the checks. -/
def standardFpCommonType (a b : Fundamental) : Option Fundamental :=
  let rank : Fundamental → Option Nat
    | .float => some 1 | .double => some 2 | .longDouble => some 3 | _ => none
  match rank a, rank b with
  | some x, some y => some (if x ≥ y then a else b)
  | _, _ => none

#guard effectiveCast .float == some .float && effectiveCast .longDouble == some .longDouble
#guard effectiveCast .int == some .double && effectiveCast .unsignedLongLong == some .double
#guard effectiveCast .nullptrT == none
#guard viaEffectiveCast Float.ofInt (norm (T := Float)) (3 : Int) == 9
#guard viaEffectiveCast Float.ofInt (valImag (T := Float)) (3 : Int) == 0
-- pow(complex<float>, int) is computed in complex<double>.
#guard powEffectiveType standardFpCommonType .float .int == some .double
#guard powEffectiveType standardFpCommonType .float .float == some .float
#guard powEffectiveType standardFpCommonType .double .longDouble == some .longDouble
#guard powConformance standardFpCommonType .float (.extFloat 16) == .illFormed

/-! ## [complex.literals] -/

/-- [complex.literals]/1: the literal suffixes `i`, `il` and `if`. -/
inductive ComplexSuffix where
  | i | il | if_
  deriving Repr, DecidableEq

/-- [complex.literals]/1: spelling of the suffix. -/
def ComplexSuffix.spelling : ComplexSuffix → String
  | .i => "i" | .il => "il" | .if_ => "if"

/-- [complex.literals]/1: "The suffixes `i`, `il`, and `if` create complex
numbers of the types `complex<double>`, `complex<long double>`, and
`complex<float>` respectively": the `T` of the result. -/
def ComplexSuffix.valueType : ComplexSuffix → Fundamental
  | .i => .double | .il => .longDouble | .if_ => .float

/-- [complex.syn], [complex.literals]: the parameter types of the two literal
operators declared for every suffix ([over.literal]): floating-point literals
arrive as `long double`, integer literals as `unsigned long long`. -/
def literalOperatorParams : List Fundamental := [.longDouble, .unsignedLongLong]

/-- [complex.syn]: the six literal operators, as (suffix, parameter type,
`T` of the result), in the order of [complex.literals]/2–4. -/
def literalOperators : List (ComplexSuffix × Fundamental × Fundamental) :=
  [ComplexSuffix.il, .i, .if_].flatMap fun s => literalOperatorParams.map fun p => (s, p, s.valueType)

/-- [complex.literals]/2–4: `operator""il(d)` returns
`complex<long double>{0.0L, static_cast<long double>(d)}`, `operator""i(d)`
returns `complex<double>{0.0, static_cast<double>(d)}` and `operator""if(d)`
returns `complex<float>{0.0f, static_cast<float>(d)}`; `cast` is the
`static_cast` to the value type of the suffix. -/
def literalOperator {S T : Type} [OfNat T 0] (cast : S → T) (d : S) : Complex T := ⟨0, cast d⟩

/-- [complex.literals]/1: the imaginary part is denoted by the given literal
number and the real part is zero. -/
theorem literalOperator_spec {S T : Type} [OfNat T 0] (cast : S → T) (d : S) :
    (literalOperator cast d).real = 0 ∧ (literalOperator cast d).imag = cast d := ⟨rfl, rfl⟩

#guard literalOperators.length == 6
#guard literalOperators.head? == some (.il, .longDouble, .longDouble)
#guard literalOperators.getLast? == some (.if_, .unsignedLongLong, .float)
#guard (literalOperator Float.ofNat 3 : Complex Float).im == 3
-- (2i)² = −4
#guard let z : Complex Float := literalOperator id 2.0; (z.mulAssign z).re == -4

end Complex

/-! ## [complex.syn] -/

/-- [complex.syn]: the entities the header `<complex>` declares in namespace
`std` (overload sets by name), each with the subclause that specifies it and
the number of declarations of that name in the synopsis. -/
def complexSynopsis : List (String × String × Nat) := [
  ("complex", "complex", 1),
  ("operator+", "complex.ops", 4), ("operator-", "complex.ops", 4),
  ("operator*", "complex.ops", 3), ("operator/", "complex.ops", 3),
  ("operator==", "complex.ops", 2), ("operator>>", "complex.ops", 1),
  ("operator<<", "complex.ops", 1),
  ("real", "complex.value.ops", 1), ("imag", "complex.value.ops", 1),
  ("abs", "complex.value.ops", 1), ("arg", "complex.value.ops", 1),
  ("norm", "complex.value.ops", 1), ("conj", "complex.value.ops", 1),
  ("proj", "complex.value.ops", 1), ("polar", "complex.value.ops", 1),
  ("acos", "complex.transcendentals", 1), ("asin", "complex.transcendentals", 1),
  ("atan", "complex.transcendentals", 1), ("acosh", "complex.transcendentals", 1),
  ("asinh", "complex.transcendentals", 1), ("atanh", "complex.transcendentals", 1),
  ("cos", "complex.transcendentals", 1), ("cosh", "complex.transcendentals", 1),
  ("exp", "complex.transcendentals", 1), ("log", "complex.transcendentals", 1),
  ("log10", "complex.transcendentals", 1), ("pow", "complex.transcendentals", 3),
  ("sin", "complex.transcendentals", 1), ("sinh", "complex.transcendentals", 1),
  ("sqrt", "complex.transcendentals", 1), ("tan", "complex.transcendentals", 1),
  ("tanh", "complex.transcendentals", 1),
  ("tuple_size", "complex.tuple", 1), ("tuple_element", "complex.tuple", 1),
  ("get", "complex.tuple", 4),
  ("operator\"\"il", "complex.literals", 2), ("operator\"\"i", "complex.literals", 2),
  ("operator\"\"if", "complex.literals", 2)]

#guard (complexSynopsis.filter (·.2.1 == "complex.transcendentals")).length == 17
#guard (complexSynopsis.filter (·.2.1 == "complex.value.ops")).length == 8
#guard (complexSynopsis.filter (·.2.1 == "complex.literals")).foldl (· + ·.2.2) 0
  == Complex.literalOperators.length
#guard (complexSynopsis.lookup "get").map (·.2) == some Complex.getOverloads.length

end CppStd.Numerics.Part01
