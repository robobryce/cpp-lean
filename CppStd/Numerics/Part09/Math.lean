import CppStd.Numerics.Part09.Bit

/-!
# [simd.math] Math functions

The scalar functions from `<cmath>` are not defined in this working draft, so each
SIMD overload is parameterised by the scalar function it applies element-wise
(the `math-func-vec` exposition of [simd.math]/1).  Floating-point types are modelled
abstractly: a type `F` together with an "approximately equal" relation.
-/

namespace CppStd.Numerics.Part09

open SimdVec SimdMask

/-! ## The `math-floating-point` exposition concept -/

/-- Model of the exposition-only concept `math-floating-point`: a type with a
notion of approximate equality used by the "Returns" elements of `<cmath>`. -/
structure MathFloatingPoint (F : Type) : Type where
  /-- `approx x y`: `x` is approximately equal to `y`. -/
  approx : F → F → Prop
  /-- A scalar call that would raise a domain, pole or range error. -/
  errors : F → Bool
  /-- Approximate equality is reflexive (exact results are approximately equal). -/
  refl : ∀ a, approx a a

/-- `deduced-vec-t<V>` for a `basic_vec<T, Abi>`: the vector of the same element type. -/
abbrev DeducedVec (F : Type) := SimdVec F

/-- `rebind_t<T, V>`: a vector of element type `T` with the size of `V`. -/
abbrev Rebind (T _F : Type) := SimdVec T

/-! ## [simd.math]/1-3: element-wise math functions -/

/-- [simd.math]/1: `math-func-vec` for a unary function. -/

def mathUnary {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := x.map f

/-- [simd.math]/1: `math-func-vec` for a binary function. -/

def mathBinary {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := x.map2 f y

/-- [simd.math]/1: `math-func-vec` for a ternary function. -/

def mathTernary {F : Type} (f : F → F → F → F) (x y z : SimdVec F) : SimdVec F :=
  (x.map2 (fun a b => (a, b)) y).map2 (fun p c => f p.1 p.2 c) z

/-- The "mixed" overloads (e.g. `assoc_legendre(n, m, x)`) with integer-vector arguments
`rebind_t<unsigned, deduced-vec-t<V>>`. -/

def mathTernaryMixed {F : Type} (f : Nat → Nat → F → F) (n m : SimdVec Nat) (x : SimdVec F) : SimdVec F :=
  ((n.map2 (fun a b => (a, b)) m).map2 (fun p c => (p.1, p.2, c)) x).map (fun t => f t.1 t.2.1 t.2.2)

/-- The mixed overloads with one integer-vector argument (e.g. `hermite(n, x)`). -/

def mathBinaryMixed {F : Type} (f : Nat → F → F) (n : SimdVec Nat) (x : SimdVec F) : SimdVec F :=
  (n.map2 (fun a b => (a, b)) x).map (fun p => f p.1 p.2)

theorem mathUnary_size {F : Type} (f : F → F) (x : SimdVec F) : (mathUnary f x).size = x.size := by
  simp [mathUnary]

theorem mathBinary_size {F : Type} (f : F → F → F) (x y : SimdVec F) :
    (mathBinary f x y).size = min x.size y.size := by simp [mathBinary]

theorem mathTernary_size {F : Type} (f : F → F → F → F) (x y z : SimdVec F) :
    (mathTernary f x y z).size = min (min x.size y.size) z.size := by simp [mathTernary]

/-- [simd.math]/1 (Returns) element access for the unary overloads. -/
theorem mathUnary_nth {F : Type} (f : F → F) {x : SimdVec F} {i : Nat} (h : i < x.size) :
    (mathUnary f x)[i]'(by rw [mathUnary_size]; exact h) = f (x[i]'h) := map_nth f h

/-- Element access for the binary overloads. -/
theorem mathBinary_nth {F : Type} (f : F → F → F) {x y : SimdVec F} {i : Nat} (hx : i < x.size)
    (hy : i < y.size) : (mathBinary f x y)[i]'(by rw [mathBinary_size]; omega) = f (x[i]'hx) (y[i]'hy) :=
  map2_nth f hx hy

/-- Element access for the ternary overloads. -/
theorem mathTernary_nth {F : Type} (f : F → F → F → F) {x y z : SimdVec F} {i : Nat}
    (hx : i < x.size) (hy : i < y.size) (hz : i < z.size) :
    (mathTernary f x y z)[i]'(by rw [mathTernary_size]; omega) = f (x[i]'hx) (y[i]'hy) (z[i]'hz) := by
  have h1 : i < (x.map2 (fun a b => (a, b)) y).size := by simp only [size_map2]; omega
  show SimdVec.nth ((x.map2 (fun a b => (a, b)) y).map2 (fun p c => f p.1 p.2 c) z) i _ = _
  rw [map2_nth (fun (p : F × F) c => f p.1 p.2 c) h1 hz, map2_nth (fun (a b : F) => (a, b)) hx hy]
  rfl

/-- Element access for the mixed integer overloads. -/
theorem mathTernaryMixed_nth {F : Type} (f : Nat → Nat → F → F) {n m : SimdVec Nat} {x : SimdVec F}
    {i : Nat} (hn : i < n.size) (hm : i < m.size) (hx : i < x.size) :
    (mathTernaryMixed f n m x)[i]'(by
      simp only [mathTernaryMixed, size_map, size_map2]; omega) = f (n[i]'hn) (m[i]'hm) (x[i]'hx) := by
  have h1 : i < (n.map2 (fun a b => (a, b)) m).size := by simp only [size_map2]; omega
  have h2 : i < ((n.map2 (fun a b => (a, b)) m).map2 (fun p c => (p.1, p.2, c)) x).size := by
    simp only [size_map2]; omega
  simp only [mathTernaryMixed]
  show SimdVec.nth (((n.map2 (fun a b => (a, b)) m).map2 (fun p c => (p.1, p.2, c)) x).map
      (fun (t : Nat × Nat × F) => f t.1 t.2.1 t.2.2)) i (by simp only [size_map, size_map2]; omega) = _
  rw [map_nth (fun t => f t.1 t.2.1 t.2.2) h2,
    map2_nth (fun (p : Nat × Nat) (c : F) => (p.1, p.2, c)) h1 hx,
    map2_nth (fun (a b : Nat) => (a, b)) hn hm]
  rfl

/-- Element access for the one-integer-vector overloads. -/
theorem mathBinaryMixed_nth {F : Type} (f : Nat → F → F) {n : SimdVec Nat} {x : SimdVec F} {i : Nat}
    (hn : i < n.size) (hx : i < x.size) :
    (mathBinaryMixed f n x)[i]'(by simp only [mathBinaryMixed, size_map, size_map2]; omega) =
      f (n[i]'hn) (x[i]'hx) := by
  have h1 : i < (n.map2 (fun a b => (a, b)) x).size := by simp only [size_map2]; omega
  simp only [mathBinaryMixed]
  show SimdVec.nth (((n.map2 (fun a b => (a, b)) x).map (fun p => f p.1 p.2))) i
      (by simp only [size_map, size_map2]; omega) = _
  rw [map_nth (fun (p : Nat × F) => f p.1 p.2) h1, map2_nth (fun (a : Nat) (b : F) => (a, b)) hn hx]
  rfl

/-- [simd.math]/2 (Returns): the result is element-wise approximately equal to the
scalar application, except where the scalar call would error (then unspecified). -/
structure MathReturns (F : Type) (m : MathFloatingPoint F) (args : SimdVec F) (f : F → F)
    (ret : SimdVec F) : Prop where
  /-- The result has the size of the argument vector. -/
  size_eq : ret.size = args.size
  /-- Element-wise: either a domain/pole/range error would occur, or `ret[i] ≈ f(args[i])`. -/
  nth : ∀ i (h : i < args.size), m.errors (args[i]'h) = true ∨
    m.approx (ret[i]'(by rw [size_eq]; exact h)) (f (args[i]'h))

/-- [simd.math]/2 (Returns) for the unary overloads: the result is element-wise
approximately equal to the scalar application, except where the scalar call would
raise a domain, pole or range error (then the value is unspecified). -/
theorem mathUnary_returns {F : Type} (m : MathFloatingPoint F) (f : F → F) (x : SimdVec F) :
    MathReturns F m x f (mathUnary f x) := by
  refine ⟨mathUnary_size f x, fun i h => Or.inr ?_⟩
  show m.approx ((x.map f).nth i _) _
  rw [map_nth f h]
  exact m.refl _

/-- Binary counterpart of `MathReturns`. -/
structure MathReturns2 (F : Type) (m : MathFloatingPoint F) (x y : SimdVec F) (f : F → F → F)
    (ret : SimdVec F) : Prop where
  /-- The result has the common size of the argument vectors. -/
  size_eq : ret.size = min x.size y.size
  /-- Element-wise specification. -/
  nth : ∀ i (hx : i < x.size) (hy : i < y.size),
    m.errors (x[i]'hx) = true ∨ m.errors (y[i]'hy) = true ∨
      m.approx (ret[i]'(by rw [size_eq]; omega)) (f (x[i]'hx) (y[i]'hy))

/-- [simd.math]/2 (Returns) for the binary overloads. -/
theorem mathBinary_returns {F : Type} (m : MathFloatingPoint F) (f : F → F → F) (x y : SimdVec F) :
    MathReturns2 F m x y f (mathBinary f x y) := by
  refine ⟨mathBinary_size f x y, fun i hx hy => Or.inr (Or.inr ?_)⟩
  show m.approx ((x.map2 f y).nth i _) _
  rw [map2_nth f hx hy]
  exact m.refl _

/-! ## Element-wise *exact* results, predicates and integer-valued results ([simd.math]/1) -/

/-- [simd.math]/1 (Returns) for the element-wise functions whose result is element-wise *equal*
(not approximately) to the scalar call: `ilogb`, `fabs`, `fpclassify`, `nextafter`, `fma`,
`fmin`, `fmax`, `copysign`, `fdim`, `fmod`, `remainder`, `trunc`, `floor`, `ceil`, `round`,
`lround`, `llround`, `nearbyint`, `rint`, `lrint`, `llrint`, `roundeven`. -/
structure MathReturnsExact (F : Type) (m : MathFloatingPoint F) (args : SimdVec F) (f : F → F)
    (ret : SimdVec F) : Prop where
  /-- The result has the size of the argument vector. -/
  size_eq : ret.size = args.size
  /-- Element-wise equality, except where the scalar call would raise an error. -/
  nth : ∀ i (h : i < args.size), m.errors (args[i]'h) = true ∨
    ret[i]'(by rw [size_eq]; exact h) = f (args[i]'h)

/-- `math-func-vec` for an exact unary function is `mathUnary`. -/
theorem mathUnary_returns_exact {F : Type} (_m : MathFloatingPoint F) (f : F → F) (x : SimdVec F) :
    MathReturnsExact F _m x f (mathUnary f x) := by
  refine ⟨mathUnary_size f x, fun i h => Or.inr ?_⟩
  show (x.map f).nth i _ = _
  rw [map_nth f h]
  rfl

/-- [simd.math]/1 for a binary exact function (`fmod`, `remainder`, `nextafter`, `fmin`, ...). -/
structure MathReturnsExact2 (F : Type) (m : MathFloatingPoint F) (x y : SimdVec F) (f : F → F → F)
    (ret : SimdVec F) : Prop where
  /-- The result has the common size of the arguments. -/
  size_eq : ret.size = min x.size y.size
  /-- Element-wise equality, except where the scalar call would raise an error. -/
  nth : ∀ i (hx : i < x.size) (hy : i < y.size), m.errors (x[i]'hx) = true ∨ m.errors (y[i]'hy) = true ∨
    ret[i]'(by rw [size_eq]; omega) = f (x[i]'hx) (y[i]'hy)

theorem mathBinary_returns_exact {F : Type} (m : MathFloatingPoint F) (f : F → F → F) (x y : SimdVec F) :
    MathReturnsExact2 F m x y f (mathBinary f x y) := by
  refine ⟨mathBinary_size f x y, fun i hx hy => Or.inr (Or.inr ?_)⟩
  show (x.map2 f y).nth i _ = _
  rw [map2_nth f hx hy]
  rfl

/-- [simd.math]/1 for a ternary exact function (`fma`). -/
structure MathReturnsExact3 (F : Type) (m : MathFloatingPoint F) (x y z : SimdVec F) (f : F → F → F → F)
    (ret : SimdVec F) : Prop where
  /-- The result has the common size of the arguments. -/
  size_eq : ret.size = min (min x.size y.size) z.size
  /-- Element-wise equality, except where the scalar call would raise an error. -/
  nth : ∀ i (hx : i < x.size) (hy : i < y.size) (hz : i < z.size),
    m.errors (x[i]'hx) = true ∨ m.errors (y[i]'hy) = true ∨ m.errors (z[i]'hz) = true ∨
      ret[i]'(by rw [size_eq]; omega) = f (x[i]'hx) (y[i]'hy) (z[i]'hz)

theorem mathTernary_returns_exact {F : Type} (m : MathFloatingPoint F) (f : F → F → F → F) (x y z : SimdVec F) :
    MathReturnsExact3 F m x y z f (mathTernary f x y z) :=
  ⟨mathTernary_size f x y z, fun _i hx hy hz => Or.inr (Or.inr (Or.inr (mathTernary_nth f hx hy hz)))⟩

/-- Classification predicates (`isfinite`, `isinf`, `isnan`, `isnormal`, `signbit`) return
`deduced-vec-t<V>::mask_type`; the result is element-wise the scalar predicate. -/

def mathPredicate {F : Type} (f : F → Bool) (x : SimdVec F) : SimdMask := ⟨x.elems.map f⟩

/-- Comparison predicates (`isgreater`, `isgreaterequal`, `isless`, `islessequal`, `islessgreater`,
`isunordered`) return `deduced-vec-t<V>::mask_type`. -/

def mathPredicate2 {F : Type} (f : F → F → Bool) (x y : SimdVec F) : SimdMask :=
  mathPredicate (fun p => p) (x.map2 (fun a b => f a b) y)

theorem mathPredicate_size {F : Type} (f : F → Bool) (x : SimdVec F) : (mathPredicate f x).size = x.size := by
  simp [mathPredicate, size_eq]

theorem mathPredicate2_size {F : Type} (f : F → F → Bool) (x y : SimdVec F) :
    (mathPredicate2 f x y).size = min x.size y.size := by
  rw [mathPredicate2, mathPredicate_size, size_map2]

theorem mathPredicate_nth {F : Type} (f : F → Bool) {x : SimdVec F} {i : Nat} (h : i < x.size) :
    (mathPredicate f x)[i]'(by rw [mathPredicate_size]; exact h) = f (x[i]'h) := by
  show (x.elems.map f)[i]'(by rw [List.length_map]; exact h) = _
  rw [List.getElem_map]
  rfl

theorem mathPredicate2_nth {F : Type} (f : F → F → Bool) {x y : SimdVec F} {i : Nat} (hx : i < x.size)
    (hy : i < y.size) : (mathPredicate2 f x y)[i]'(by rw [mathPredicate2_size]; omega) = f (x[i]'hx) (y[i]'hy) := by
  show (mathPredicate (fun p => p) (x.map2 (fun a b => f a b) y))[i]'(by rw [mathPredicate_size, size_map2]; omega) = _
  rw [mathPredicate_nth (fun p => p) (by rw [size_map2]; omega)]
  exact map2_nth (fun a b => f a b) hx hy

/-- Integer-valued unary functions (`ilogb` returns `rebind_t<int, deduced-vec-t<V>>`;
`lround`/`llround`/`lrint`/`llrint` return `rebind_t<long int|long long int, ...>`). -/

def mathUnaryInt {F : Type} (f : F → Int) (x : SimdVec F) : SimdVec Int := x.map f

theorem mathUnaryInt_nth {F : Type} (f : F → Int) {x : SimdVec F} {i : Nat} (h : i < x.size) :
    (mathUnaryInt f x)[i]'(by simp only [mathUnaryInt]; exact (size_map f x) ▸ h) =
      f (x[i]'h) := map_nth f h

/-- Named exact overloads: unary (`fabs`, `trunc`, `floor`, `ceil`, `round`, `nearbyint`, `rint`,
`roundeven`, `nextafter`, `fmin`, `fmax`, `copysign`, `fdim`, `fmod`, `remainder`). -/
def fabsVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def truncVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def floorVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def ceilVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def roundVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def nearbyintVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def rintVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def roundevenVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def nextafterVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def fminVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def fmaxVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def copysignVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def fdimVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def fmodVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def remainderVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

/-- Named exact overloads: binary (`nextafter`, `fmin`, `fmax`, `copysign`, `fdim`, `fmod`,
`remainder`). -/
def nextafter2Vec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def fmin2Vec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def fmax2Vec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def copysign2Vec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def fdim2Vec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def fmod2Vec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def remainder2Vec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

/-- `fma(x, y, z)`. -/
def fmaVec {F : Type} (f : F → F → F → F) (x y z : SimdVec F) : SimdVec F := mathTernary f x y z

/-- `fpclassify(v)`. -/
def fpclassifyVec {F : Type} (f : F → Int) (x : SimdVec F) : SimdVec Int := mathUnaryInt f x

/-- `ilogb(v)`. -/
def ilogbVec {F : Type} (f : F → Int) (x : SimdVec F) : SimdVec Int := mathUnaryInt f x

/-- `lround` (modelled on `Int` for the long integer types). -/
def lroundVec {F : Type} (f : F → Int) (x : SimdVec F) : SimdVec Int := mathUnaryInt f x

/-- `llround` (modelled on `Int`). -/
def llroundVec {F : Type} (f : F → Int) (x : SimdVec F) : SimdVec Int := mathUnaryInt f x

/-- `lrint` (modelled on `Int`). -/
def lrintVec {F : Type} (f : F → Int) (x : SimdVec F) : SimdVec Int := mathUnaryInt f x

/-- `llrint` (modelled on `Int`). -/
def llrintVec {F : Type} (f : F → Int) (x : SimdVec F) : SimdVec Int := mathUnaryInt f x

/-- `isfinite(v)`. -/
def isfiniteVec {F : Type} (f : F → Bool) (x : SimdVec F) : SimdMask := mathPredicate f x

/-- `isinf(v)`. -/
def isinfVec {F : Type} (f : F → Bool) (x : SimdVec F) : SimdMask := mathPredicate f x

/-- `isnan(v)`. -/
def isnanVec {F : Type} (f : F → Bool) (x : SimdVec F) : SimdMask := mathPredicate f x

/-- `isnormal(v)`. -/
def isnormalVec {F : Type} (f : F → Bool) (x : SimdVec F) : SimdMask := mathPredicate f x

/-- `signbit(v)`. -/
def signbitVec {F : Type} (f : F → Bool) (x : SimdVec F) : SimdMask := mathPredicate f x

/-- Comparison predicates (`isgreater`, `isgreaterequal`, `isless`, `islessequal`,
`islessgreater`, `isunordered`). -/
def isgreaterVec {F : Type} (f : F → F → Bool) (x y : SimdVec F) : SimdMask := mathPredicate2 f x y

def isgreaterequalVec {F : Type} (f : F → F → Bool) (x y : SimdVec F) : SimdMask := mathPredicate2 f x y

def islessVec {F : Type} (f : F → F → Bool) (x y : SimdVec F) : SimdMask := mathPredicate2 f x y

def islessequalVec {F : Type} (f : F → F → Bool) (x y : SimdVec F) : SimdMask := mathPredicate2 f x y

def islessgreaterVec {F : Type} (f : F → F → Bool) (x y : SimdVec F) : SimdMask := mathPredicate2 f x y

def isunorderedVec {F : Type} (f : F → F → Bool) (x y : SimdVec F) : SimdMask := mathPredicate2 f x y

/-! ## `ldexp`, `scalbn`, `scalbln` ([simd.math]/2) -/

/-- [simd.math]/2: the scalar function takes an integer exponent; the second argument is
`rebind_t<int, deduced-vec-t<V>>` (`long int` for `scalbln`). -/
def mathBinaryInt {F : Type} (f : F → Int → F) (x : SimdVec F) (n : SimdVec Int) : SimdVec F :=
  x.map2 f n

theorem mathBinaryInt_size {F : Type} (f : F → Int → F) (x : SimdVec F) (n : SimdVec Int) :
    (mathBinaryInt f x n).size = min x.size n.size := size_map2 f x n

theorem mathBinaryInt_nth {F : Type} (f : F → Int → F) {x : SimdVec F} {n : SimdVec Int} {i : Nat}
    (hx : i < x.size) (hn : i < n.size) :
    (mathBinaryInt f x n)[i]'(by rw [mathBinaryInt_size]; omega) = f (x[i]'hx) (n[i]'hn) :=
  map2_nth f hx hn

/-- `ldexp(x, n)`. -/
def ldexpVec {F : Type} (f : F → Int → F) (x : SimdVec F) (n : SimdVec Int) : SimdVec F :=
  mathBinaryInt f x n

/-- `scalbn(x, n)`. -/
def scalbnVec {F : Type} (f : F → Int → F) (x : SimdVec F) (n : SimdVec Int) : SimdVec F :=
  mathBinaryInt f x n

/-- `scalbln(x, n)`. -/
def scalblnVec {F : Type} (f : F → Int → F) (x : SimdVec F) (n : SimdVec Int) : SimdVec F :=
  mathBinaryInt f x n

/-- [simd.math]/2 (Returns): element-wise *equal* to `math-func-vec(a, b)`, where
`math-func-vec` maps `math-func(a[i], b[i])`. -/
structure MathReturnsInt (F : Type) (m : MathFloatingPoint F) (x : SimdVec F) (n : SimdVec Int)
    (f : F → Int → F) (ret : SimdVec F) : Prop where
  /-- The result has the common size of the arguments. -/
  size_eq : ret.size = min x.size n.size
  /-- Element-wise equality, except where the scalar call would raise an error. -/
  nth : ∀ i (hx : i < x.size) (hn : i < n.size), m.errors (x[i]'hx) = true ∨
    ret[i]'(by rw [size_eq]; omega) = f (x[i]'hx) (n[i]'hn)

theorem ldexp_returns {F : Type} (m : MathFloatingPoint F) (f : F → Int → F) (x : SimdVec F) (n : SimdVec Int) :
    MathReturnsInt F m x n f (ldexpVec f x n) := by
  refine ⟨mathBinaryInt_size f x n, fun i hx hn => Or.inr ?_⟩
  exact mathBinaryInt_nth f hx hn

/-! ## `abs` for signed integral element types ([simd.math]/3) -/

/-- [simd.math]/3: `abs(j)` for a `basic_simd<T>` with signed integral `T`, modelled on `Int`
(`numeric_limits<T>::max()` is `maxValue`). -/
def intAbsVec (x : SimdVec Int) : SimdVec Int := x.map (fun a => (Int.natAbs a : Int))

theorem absVec_size (x : SimdVec Int) : (intAbsVec x).size = x.size := size_map _ x

/-- [simd.math]/3 (Expects): `all_of(j >= -numeric_limits<T>::max())` is `true`. -/
def IntAbsPrecondition (maxValue : Int) (x : SimdVec Int) : Prop := ∀ i (h : i < x.size), -maxValue ≤ x[i]'h

/-- The mask of the element-wise comparison `j >= -max` appearing in the Expects element. -/
def intAbsGeMask (maxValue : Int) (x : SimdVec Int) : SimdMask :=
  ⟨x.elems.map (fun a => decide (a >= -maxValue))⟩

theorem intAbsGeMask_nth {maxValue : Int} {x : SimdVec Int} {i : Nat} (h : i < x.size) :
    (intAbsGeMask maxValue x)[i]'(by simp only [intAbsGeMask]; exact (size_map _ x) ▸ h) =
      decide (x[i]'h >= -maxValue) := by
  show (x.elems.map (fun a => decide (a ≥ -maxValue)))[i]'(by rw [List.length_map]; exact h) = _
  rw [List.getElem_map, getElem_eq_elems (by rw [size_eq]; exact h)]
  rfl

/-- `all_of(j >= -numeric_limits<T>::max())` holds iff every element satisfies the inequality. -/
theorem intIntAbsPrecondition_iff_allOf {maxValue : Int} {x : SimdVec Int} :
    IntAbsPrecondition maxValue x ↔ (intAbsGeMask maxValue x).allOf = true := by
  simp only [SimdMask.allOf, List.all_eq_true, intAbsGeMask]
  constructor
  · intro h a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    simp only [id_eq, decide_eq_true_iff]
    exact h i (by rw [size_eq]; exact hi)
  · intro h i hi
    have h2 := h _ (List.mem_map_of_mem (f := fun a => decide (a ≥ -maxValue))
      (List.getElem_mem (l := x.elems) (n := i) (by rw [← size_eq]; exact hi)))
    simp only [id_eq, decide_eq_true_iff, ge_iff_le] at h2
    exact h2

theorem absVec_nth {x : SimdVec Int} {i : Nat} (h : i < x.size) :
    (intAbsVec x)[i]'(by rw [absVec_size]; exact h) = Int.ofNat (Int.natAbs (x[i]'h)) :=
  map_nth (fun a => (Int.natAbs a : Int)) h

/-- [simd.math]/3 (Returns): `|j[i]|`, which is at most `numeric_limits<T>::max()` when `j[i]` is
in range and the precondition holds. -/
theorem absVec_le_of_precondition {maxValue : Int} (hmax : 0 ≤ maxValue) {x : SimdVec Int}
    (hp : IntAbsPrecondition maxValue x) {i : Nat} (h : i < x.size) (hx : x[i]'h ≤ maxValue) :
    (Int.natAbs (x[i]'h) : Int) ≤ maxValue := by
  rw [← Int.toNat_of_nonneg hmax]
  rcases Int.le_total 0 (x[i]'h) with hnonneg | hneg
  · rw [Int.natAbs_of_nonneg hnonneg, ← Int.toNat_of_nonneg hnonneg]
    exact Int.ofNat_le.2 (Int.toNat_le_toNat hx)
  · rw [← Int.natAbs_neg (x[i]'h), Int.natAbs_of_nonneg (Int.neg_nonneg.2 hneg)]
    rw [← Int.toNat_of_nonneg (Int.neg_nonneg.2 hneg)]
    refine Int.ofNat_le.2 (Int.toNat_le_toNat ?_)
    have hle := Int.neg_le_neg (hp i h)
    rw [Int.neg_neg] at hle
    exact hle

/-! ## `errno` ([errno], [cerrno.syn]) and the Remarks paragraphs -/

/-- [errno]/1: `errno` is a modifiable lvalue of type `int`; its value is `0` or a positive
error number. -/
abbrev Errno := Int

/-- Error codes from [cerrno.syn]: each macro expands to a distinct positive `int` constant
expression (the values are implementation-defined; any positive numbers model them). -/
inductive ErrnoCode where
  /-- `EDOM`: domain error. -/
  | EDOM
  /-- `ERANGE`: range error. -/
  | ERANGE
  deriving Repr, DecidableEq

/-- The positive value of an error code. -/
def ErrnoCode.toErrno : ErrnoCode → Errno
  | EDOM => 1
  | ERANGE => 2

theorem ErrnoCode.toErrno_pos (c : ErrnoCode) : 0 < c.toErrno := by cases c <;> decide

/-- A scalar `<cmath>` function together with its effect on `errno`: on a domain, pole or range
error it sets `errno` to a positive value ([errno]/2); otherwise `errno` is unchanged. -/
structure ScalarErrnoCall (F : Type) extends MathFloatingPoint F where
  /-- The scalar function. -/
  call : F → F
  /-- The value of `errno` after the call, given the incoming value. -/
  errno : F → Errno → Errno
  /-- A domain, pole or range error makes `errno` positive. -/
  errno_pos : ∀ a e, errors a = true → 0 < errno a e
  /-- Without an error `errno` is not modified. -/
  errno_const : ∀ a e, errors a = false → errno a e = e

/-- The `errno` effect of an element-wise call: either every element's scalar call updates `errno`
in order, or `errno` is never touched. -/
def vecErrno {F : Type} (c : ScalarErrnoCall F) (access : Bool) (x : SimdVec F) : Errno → Errno :=
  fun e => if access then x.elems.foldl (fun e a => c.errno a e) e else e

theorem vecErrno_false {F : Type} (c : ScalarErrnoCall F) (x : SimdVec F) (e : Errno) :
    vecErrno c false x e = e := by simp [vecErrno]

theorem vecErrno_true {F : Type} (c : ScalarErrnoCall F) (x : SimdVec F) (e : Errno) :
    vecErrno c true x e = x.elems.foldl (fun e a => c.errno a e) e := by simp [vecErrno]

/-- Once `errno` is positive, further scalar calls keep it positive. -/
theorem errnoFoldl_pos {F : Type} (c : ScalarErrnoCall F) : ∀ (l : List F) (e : Errno), 0 < e →
    0 < l.foldl (fun e a => c.errno a e) e := by
  intro l
  induction l with
  | nil => intro e he; exact he
  | cons a l ih =>
    intro e he
    rw [List.foldl_cons]
    by_cases herr : c.errors a = true
    · exact ih (c.errno a e) (c.errno_pos a e herr)
    · rw [c.errno_const a e (by simpa using herr)]; exact ih e he

/-- With `errno` accessed, an element that raises an error makes the final `errno` positive. -/
theorem vecErrno_true_pos_of_error {F : Type} (c : ScalarErrnoCall F) {x : SimdVec F} {i : Nat}
    (h : i < x.size) (herr : c.errors (x[i]'h) = true) (e : Errno) : 0 < vecErrno c true x e := by
  rw [vecErrno_true]
  have hsplit : ∃ p q, x.elems = p ++ x.elems[i]'(by rw [← size_eq]; exact h) :: q :=
    ⟨x.elems.take i, x.elems.drop (i + 1), by simp⟩
  obtain ⟨p, q, hsplit⟩ := hsplit
  have heq := getElem_eq_elems (x := x) (i := i) h
  have herr' : c.errors (x.elems[i]'(by rw [← size_eq]; exact h)) = true := by
    exact heq ▸ herr
  rw [hsplit, List.foldl_append, List.foldl_cons]
  refine errnoFoldl_pos c q _ ?_
  exact c.errno_pos _ _ herr'

/-- [simd.math]/3 (Remarks): it is unspecified whether `errno` is accessed. Modelled as: the
implementation chooses `access`, and the value of `errno` after the call is `vecErrno c access x e`. -/
structure ErrnoUnspecified {F : Type} (c : ScalarErrnoCall F) (x : SimdVec F) (e errnoAfter : Errno) : Prop where
  /-- Some implementation choice of `access` produces the observed `errno`. -/
  some_access : ∃ access, vecErrno c access x e = errnoAfter

/-- If `errno` is unchanged for every implementation choice, the observed value is the incoming one. -/
theorem errnoAfter_eq_of_not_accessed {F : Type} (c : ScalarErrnoCall F) {x : SimdVec F} {e e' : Errno}
    (_h : ErrnoUnspecified c x e e') (hacc : ∀ access, vecErrno c access x e = e') : e' = e := by
  rw [← hacc false, vecErrno_false]

/-! ## The named overloads of the synopsis -/

/-- Unary overloads of the synopsis: each is `mathUnary` of the scalar function. -/

def sinVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def cosVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def tanVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def asinVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def acosVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def atanVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def sinhVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def coshVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def tanhVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def asinhVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def acoshVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def atanhVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def expVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def exp2Vec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def expm1Vec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def logVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def log10Vec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def log1pVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def log2Vec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def logbVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def cbrtVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def sqrtVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def erfVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def erfcVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def lgammaVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def tgammaVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def expintVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def riemannZetaVec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def compEllint1Vec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

def compEllint2Vec {F : Type} (f : F → F) (x : SimdVec F) : SimdVec F := mathUnary f x

/-- Binary overloads: each is `mathBinary` of the scalar function. -/

def atan2Vec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def hypotVec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def powVec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def betaVec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def compEllint3Vec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def cylBesselIVec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def cylBesselJVec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def cylBesselKVec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def cylNeumannVec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def ellint1Vec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

def ellint2Vec {F : Type} (f : F → F → F) (x y : SimdVec F) : SimdVec F := mathBinary f x y

/-- Ternary overloads: `lerp`, `ellint_3`. -/

def lerpVec {F : Type} (f : F → F → F → F) (x y z : SimdVec F) : SimdVec F :=
  mathTernary f x y z


def ellint3Vec {F : Type} (f : F → F → F → F) (x y z : SimdVec F) : SimdVec F :=
  mathTernary f x y z

/-- Mixed integer overloads: `assoc_laguerre(n, m, x)`, `assoc_legendre(l, m, x)`,
`sph_legendre(l, m, theta)`. -/

def assocLaguerreVec {F : Type} (f : Nat → Nat → F → F) (n m : SimdVec Nat) (x : SimdVec F) :
    SimdVec F := mathTernaryMixed f n m x


def assocLegendreVec {F : Type} (f : Nat → Nat → F → F) (n m : SimdVec Nat) (x : SimdVec F) :
    SimdVec F := mathTernaryMixed f n m x


def sphLegendreVec {F : Type} (f : Nat → Nat → F → F) (n m : SimdVec Nat) (x : SimdVec F) :
    SimdVec F := mathTernaryMixed f n m x

/-- Mixed integer overloads with one integer vector: `hermite`, `laguerre`, `legendre`,
`sph_bessel`, `sph_neumann`. -/

def hermiteVec {F : Type} (f : Nat → F → F) (n : SimdVec Nat) (x : SimdVec F) : SimdVec F :=
  mathBinaryMixed f n x


def laguerreVec {F : Type} (f : Nat → F → F) (n : SimdVec Nat) (x : SimdVec F) : SimdVec F :=
  mathBinaryMixed f n x


def legendreVec {F : Type} (f : Nat → F → F) (n : SimdVec Nat) (x : SimdVec F) : SimdVec F :=
  mathBinaryMixed f n x


def sphBesselVec {F : Type} (f : Nat → F → F) (n : SimdVec Nat) (x : SimdVec F) : SimdVec F :=
  mathBinaryMixed f n x


def sphNeumannVec {F : Type} (f : Nat → F → F) (n : SimdVec Nat) (x : SimdVec F) : SimdVec F :=
  mathBinaryMixed f n x

theorem sinVec_eq {F : Type} (f : F → F) (x : SimdVec F) : sinVec f x = mathUnary f x := rfl

theorem atan2Vec_eq {F : Type} (f : F → F → F) (x y : SimdVec F) : atan2Vec f x y = mathBinary f x y := rfl

theorem lerpVec_eq {F : Type} (f : F → F → F → F) (x y z : SimdVec F) :
    lerpVec f x y z = mathTernary f x y z := rfl

theorem assocLegendreVec_eq {F : Type} (f : Nat → Nat → F → F) (n m : SimdVec Nat) (x : SimdVec F) :
    assocLegendreVec f n m x = mathTernaryMixed f n m x := rfl

theorem hermiteVec_eq {F : Type} (f : Nat → F → F) (n : SimdVec Nat) (x : SimdVec F) :
    hermiteVec f n x = mathBinaryMixed f n x := rfl

/-! ## [simd.math]/4-5: `frexp`, `remquo`, `modf` -/

/-- The scalar `frexp` returning both results as a pair. -/
def FrexpScalar (F : Type) := F → F × Int

/-- [simd.math]/4: `frexp-vec(x)` returns the pair `(r0, r1)` where `r0[i] = frexp(x[i]).1`
and `r1[i] = frexp(x[i]).2`. -/

def frexpVec {F : Type} (frexp : FrexpScalar F) (x : SimdVec F) : SimdVec F × Rebind Int F :=
  (x.map (fun v => (frexp v).1), x.map (fun v => (frexp v).2))

/-- [simd.math]/4 (Effects/Returns): `frexp(value, exp)` returns `ret.first` and sets
`*exp` to `ret.second`. -/
def FrexpSpec (F : Type) (frexp : FrexpScalar F) (value : SimdVec F) (ret : SimdVec F) (_exp : Rebind Int F)
    (writeExp : Rebind Int F → Unit) : Prop :=
  ∃ r0 r1, frexpVec frexp value = (r0, r1) ∧ ret = r0 ∧ writeExp r1 = ()

/-- [simd.math]/5: `remquo-vec(x, y)`. -/

def remquoVec {F : Type} (remquo : F → F → F × Int) (x y : SimdVec F) : SimdVec F × Rebind Int F :=
  (x.map2 (fun a b => (remquo a b).1) y, x.map2 (fun a b => (remquo a b).2) y)

/-- [simd.math]/5 (Effects/Returns). -/
def RemquoSpec (F : Type) (remquo : F → F → F × Int) (x y : SimdVec F) (ret : SimdVec F) (_quo : Rebind Int F)
    (writeQuo : Rebind Int F → Unit) : Prop :=
  ∃ r0 r1, remquoVec remquo x y = (r0, r1) ∧ ret = r0 ∧ writeQuo r1 = ()

/-- [simd.math]/6: `modf-vec(x)`: both results have the element type of `x`. -/

def modfVec {F : Type} (modf : F → F × F) (x : SimdVec F) : SimdVec F × SimdVec F :=
  (x.map (fun v => (modf v).1), x.map (fun v => (modf v).2))

/-- [simd.math]/6 (Effects/Returns). -/
def ModfSpec (F : Type) (modf : F → F × F) (value : SimdVec F) (ret : SimdVec F) (_iptr : SimdVec F)
    (writeIptr : SimdVec F → Unit) : Prop :=
  ∃ r0 r1, modfVec modf value = (r0, r1) ∧ ret = r0 ∧ writeIptr r1 = ()

theorem frexpVec_fst {F : Type} (frexp : FrexpScalar F) (x : SimdVec F) :
    (frexpVec frexp x).1 = x.map (fun v => (frexp v).1) := rfl

theorem frexpVec_snd {F : Type} (frexp : FrexpScalar F) (x : SimdVec F) :
    (frexpVec frexp x).2 = x.map (fun v => (frexp v).2) := rfl

/-- [simd.math]/4: element-wise characterization of `frexp`. -/
theorem frexpVec_nth {F : Type} (frexp : FrexpScalar F) {x : SimdVec F} {i : Nat} (h : i < x.size) :
    ((frexpVec frexp x).1[i]'(by rw [frexpVec_fst, size_map]; exact h),
      (frexpVec frexp x).2[i]'(by rw [frexpVec_snd, size_map]; exact h)) = frexp (x[i]'h) := by
  show (SimdVec.nth (x.map (fun v => (frexp v).1)) i _, SimdVec.nth (x.map (fun v => (frexp v).2)) i _) = _
  rw [map_nth _ h, map_nth _ h]
  rfl

theorem remquoVec_nth {F : Type} (remquo : F → F → F × Int) {x y : SimdVec F} {i : Nat}
    (hx : i < x.size) (hy : i < y.size) :
    ((remquoVec remquo x y).1[i]'(by simp only [remquoVec, size_map2]; omega),
      (remquoVec remquo x y).2[i]'(by simp only [remquoVec, size_map2]; omega)) =
      remquo (x[i]'hx) (y[i]'hy) := by
  simp only [remquoVec]
  show (SimdVec.nth (x.map2 (fun a b => (remquo a b).1) y) i _, SimdVec.nth (x.map2 (fun a b => (remquo a b).2) y) i _) = _
  rw [map2_nth (fun a b => (remquo a b).1) hx hy, map2_nth (fun a b => (remquo a b).2) hx hy]
  rfl

theorem modfVec_nth {F : Type} (modf : F → F × F) {x : SimdVec F} {i : Nat} (h : i < x.size) :
    ((modfVec modf x).1[i]'(by simp only [modfVec, size_map]; exact h),
      (modfVec modf x).2[i]'(by simp only [modfVec, size_map]; exact h)) = modf (x[i]'h) := by
  simp only [modfVec]
  show (SimdVec.nth (x.map (fun v => (modf v).1)) i _, SimdVec.nth (x.map (fun v => (modf v).2)) i _) = _
  rw [map_nth (fun v => (modf v).1) h, map_nth (fun v => (modf v).2) h]
  rfl

end CppStd.Numerics.Part09
