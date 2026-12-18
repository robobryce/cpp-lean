import CppStd.Numerics.Part09.Math

/-!
# [simd.complex.math] Complex math

The `simd-complex` exposition concept requires `V::value_type` to be a specialization of
`std::complex`; the functions from `<complex>` are applied element-wise.  A complex
element type `C` with value type `F` is modelled abstractly by a bundle of the scalar
`<complex>` functions, which are not defined in this working draft.
-/

namespace CppStd.Numerics.Part09

open SimdVec SimdMask

/-- Model of the exposition concept `simd-complex`: the element type `C` is a complex
number type with value type `F`, and the scalar functions from `<complex>` are given. -/
structure ComplexScalars (C F : Type) : Type where
  /-- `simd-complex-value-type<V>`: the value type of the complex element type. -/
  real : C → F
  imag : C → F
  abs : C → F
  arg : C → F
  norm : C → F
  conj : C → C
  proj : C → C
  exp : C → C
  log : C → C
  log10 : C → C
  sqrt : C → C
  sin : C → C
  asin : C → C
  cos : C → C
  acos : C → C
  tan : C → C
  atan : C → C
  sinh : C → C
  asinh : C → C
  cosh : C → C
  acosh : C → C
  tanh : C → C
  atanh : C → C
  /-- `std::polar(x, y)`. -/
  polar : F → F → C
  /-- `std::pow(x, y)`. -/
  pow : C → C → C
  /-- A scalar call that would raise a domain, pole or range error. -/
  errors : C → Bool

/-- `rebind_t<simd-complex-value-type<V>, V>`: a vector of the complex value type. -/
abbrev ComplexRebind (F : Type) := SimdVec F

/-! ## [simd.complex.math]/1: unary complex functions -/

/-- The real-valued unary overloads: element-wise application of a scalar function. -/
def realVec {C F : Type} (f : C → F) (v : SimdVec C) : SimdVec F := v.map f

/-- `imag(v)`. -/
def imagVec {C F : Type} (f : C → F) (v : SimdVec C) : SimdVec F := realVec f v

/-- `abs(v)`. -/
def absVec {C F : Type} (f : C → F) (v : SimdVec C) : SimdVec F := realVec f v

/-- `arg(v)`. -/
def argVec {C F : Type} (f : C → F) (v : SimdVec C) : SimdVec F := realVec f v

/-- `norm(v)`. -/
def normVec {C F : Type} (f : C → F) (v : SimdVec C) : SimdVec F := realVec f v

/-- `conj(v)`, `proj(v)` and the element-wise complex elementary functions. -/
def conjVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := v.map f

def projVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def cexpVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def clogVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def clog10Vec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def csqrtVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def csinVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def casinVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def ccosVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def cacosVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def ctanVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def catanVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def csinhVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def casinhVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def ccoshVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def cacoshVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def ctanhVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

def catanhVec {C : Type} (f : C → C) (v : SimdVec C) : SimdVec C := conjVec f v

/-- [simd.complex.math]/1 (Returns): `ret[i]` is the result of the scalar function on
`v[i]`, unless the scalar call would raise a domain, pole or range error, in which case
`ret[i]` is unspecified. -/
structure ComplexReturns (C : Type) (cs : ComplexScalars C F) (v : SimdVec C) (f : C → F)
    (ret : SimdVec F) : Prop where
  /-- The result has the size of the argument. -/
  size_eq : ret.size = v.size
  /-- Element-wise specification. -/
  nth : ∀ i (h : i < v.size), cs.errors (v[i]'h) = true ∨ ret[i]'(by rw [size_eq]; exact h) = f (v[i]'h)

/-- [simd.complex.math]/1: the unary real-valued overloads satisfy `ComplexReturns`. -/
theorem realVec_returns {C F : Type} (cs : ComplexScalars C F) (f : C → F) (v : SimdVec C) :
    ComplexReturns C cs v f (realVec f v) := by
  refine ⟨by simp [realVec], fun i h => Or.inr ?_⟩
  show (v.map f).nth i _ = _
  rw [map_nth f h]
  rfl

/-- Element access for the real-valued unary overloads. -/
theorem realVec_nth {C F : Type} (f : C → F) {v : SimdVec C} {i : Nat} (h : i < v.size) :
    (realVec f v)[i]'(by simp only [realVec, size_map]; exact h) = f (v[i]'h) := map_nth f h

theorem conjVec_nth {C : Type} (f : C → C) {v : SimdVec C} {i : Nat} (h : i < v.size) :
    (conjVec f v)[i]'(by simp only [conjVec, size_map]; exact h) = f (v[i]'h) := map_nth f h

/-! ## [simd.complex.math]/2: `polar` and `pow` -/

/-- [simd.complex.math]/2: `polar(x, y = {})`: element-wise `std::polar(x[i], y[i])`.
The default argument `y = {}` is an all-zero vector. -/
def polarVec {C F : Type} (polar : F → F → C) (x y : SimdVec F) : SimdVec C :=
  x.map2 polar y

/-- `polar(x)` with the default second argument `{}`. -/
def polarVecDefault {C F : Type} [OfNat F 0] (polar : F → F → C) (x : SimdVec F) : SimdVec C :=
  polarVec polar x (SimdVec.ofFn x.size (fun _ => 0))

/-- [simd.complex.math]/2: `pow(x, y)`: element-wise `std::pow(x[i], y[i])`. -/
def cpowVec {C : Type} (pow : C → C → C) (x y : SimdVec C) : SimdVec C := x.map2 pow y

/-- [simd.complex.math]/2 (Returns). -/
structure ComplexReturns2 (C F : Type) (cs : ComplexScalars C F) (x y : SimdVec C) (f : C → C → C)
    (ret : SimdVec C) : Prop where
  /-- The result has the common size of the arguments. -/
  size_eq : ret.size = min x.size y.size
  /-- Element-wise specification. -/
  nth : ∀ i (hx : i < x.size) (hy : i < y.size), cs.errors (x[i]'hx) = true ∨ cs.errors (y[i]'hy) = true ∨
    ret[i]'(by rw [size_eq]; omega) = f (x[i]'hx) (y[i]'hy)

/-- [simd.complex.math]/2: `pow` satisfies `ComplexReturns2`. -/
theorem cpowVec_returns {C F : Type} (cs : ComplexScalars C F) (x y : SimdVec C) :
    ComplexReturns2 C F cs x y cs.pow (cpowVec cs.pow x y) := by
  refine ⟨by simp [cpowVec], fun i hx hy => Or.inr (Or.inr ?_)⟩
  show (x.map2 cs.pow y).nth i _ = _
  rw [map2_nth cs.pow hx hy]
  rfl

theorem polarVec_nth {C F : Type} (polar : F → F → C) {x y : SimdVec F} {i : Nat} (hx : i < x.size)
    (hy : i < y.size) :
    (polarVec polar x y)[i]'(by simp only [polarVec, size_map2]; omega) = polar (x[i]'hx) (y[i]'hy) :=
  map2_nth polar hx hy

/-- With the default argument, `polar(x)[i] = polar(x[i], 0)`. -/
theorem polarVecDefault_nth {C F : Type} [OfNat F 0] (polar : F → F → C) {x : SimdVec F} {i : Nat}
    (hx : i < x.size) :
    (polarVecDefault polar x)[i]'(by simp only [polarVecDefault, polarVec, size_map2, size_ofFn]; omega) =
      polar (x[i]'hx) 0 := by
  have hy : i < (SimdVec.ofFn x.size (fun _ => (0 : F))).size := by
    rw [SimdVec.size_ofFn]; exact hx
  show (x.map2 polar (SimdVec.ofFn x.size (fun _ => (0 : F)))).nth i _ = _
  rw [map2_nth polar hx hy]
  have e : (SimdVec.ofFn x.size (fun _ => (0 : F))).nth i hy = 0 := SimdVec.getElem_ofFn x.size _ i hx
  rw [e]
  rfl

theorem cpowVec_nth {C : Type} (pow : C → C → C) {x y : SimdVec C} {i : Nat} (hx : i < x.size)
    (hy : i < y.size) :
    (cpowVec pow x y)[i]'(by simp only [cpowVec, size_map2]; omega) = pow (x[i]'hx) (y[i]'hy) :=
  map2_nth pow hx hy

/-! ## Remarks: errors and `errno` ([simd.complex.math]/2, /4) -/

/-- [simd.complex.math]/2 (Remarks): `abs(v)` is equivalent to the application of `hypot` to the
real and imaginary components: `abs(v)[i] = hypot(real(v[i]), imag(v[i]))`. -/
theorem absVec_eq_hypot {C F : Type} (cs : ComplexScalars C F) (hypot : F → F → F)
    (h : ∀ z, cs.abs z = hypot (cs.real z) (cs.imag z)) {v : SimdVec C} {i : Nat}
    (hi : i < v.size) : (absVec cs.abs v)[i]'(by simp only [absVec, realVec, size_map]; exact hi) =
      hypot (cs.real (v[i]'hi)) (cs.imag (v[i]'hi)) := by
  rw [← h]
  exact map_nth cs.abs hi

/-- A domain error occurs for `proj(v)` when some `v[i]` is an infinity ([simd.complex.math]/4). -/
def ProjDomainError {C : Type} (isInf : C → Bool) (v : SimdVec C) : Prop :=
  ∃ i, ∃ (h : i < v.size), isInf (v[i]'h) = true

/-- A scalar `proj` together with its `errno` effect: on an infinity it raises a domain error
(sets `errno` to a positive value, [errno]/2, and may raise the invalid floating-point
exception); otherwise `errno` is unchanged. -/
structure ProjErrnoCall (C : Type) (isInf : C → Bool) where
  /-- The scalar `proj`. -/
  call : C → C
  /-- The value of `errno` after a scalar call. -/
  errno : C → Errno → Errno
  /-- On an infinity the scalar call sets a domain error. -/
  errno_pos_of_inf : ∀ a e, isInf a = true → 0 < errno a e
  /-- Otherwise `errno` is unchanged. -/
  errno_const : ∀ a e, isInf a = false → errno a e = e

/-- The `MathFloatingPoint` instance induced by a `ProjErrnoCall`: the scalar call "errors" exactly
on infinities and is reflexively approximate. -/
def projMathFloatingPoint {C : Type} {isInf : C → Bool} (_c : ProjErrnoCall C isInf) : MathFloatingPoint C :=
  { approx := fun _ _ => True, errors := isInf, refl := fun _ => trivial }

/-- The `ProjErrnoCall` viewed as a `ScalarErrnoCall`. -/
def projScalarErrnoCall {C : Type} {isInf : C → Bool} (c : ProjErrnoCall C isInf) : ScalarErrnoCall C :=
  { projMathFloatingPoint c with
    call := c.call, errno := c.errno, errno_pos := c.errno_pos_of_inf, errno_const := c.errno_const }

/-- [simd.complex.math]/4: if `errno` is accessed, an infinite `v[i]` makes the final `errno`
positive (domain error). -/
theorem projVecErrno_pos_of_domainError {C : Type} {isInf : C → Bool} (c : ProjErrnoCall C isInf) {v : SimdVec C}
    (h : ProjDomainError isInf v) (e : Errno) :
    0 < vecErrno (projScalarErrnoCall c) true v e := by
  obtain ⟨i, hi, hinf⟩ := h
  exact vecErrno_true_pos_of_error (projScalarErrnoCall c) hi hinf e

/-- [simd.complex.math]/4 (Remarks): it is unspecified whether `errno` is accessed; the observed
`errno` is `vecErrno` for some implementation choice of `access`. -/
theorem proj_errno_unspecified {C : Type} {isInf : C → Bool} (c : ProjErrnoCall C isInf) (v : SimdVec C) (e : Errno) :
    ErrnoUnspecified (projScalarErrnoCall c) v e (vecErrno (projScalarErrnoCall c) true v e) :=
  ⟨true, rfl⟩

end CppStd.Numerics.Part09
