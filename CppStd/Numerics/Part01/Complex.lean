import CppStd.Core

/-!
# [complex.numbers.general], [complex], [complex.members], [complex.member.ops], [complex.ops]

The class template `complex<T>` is modelled by a structure over an arbitrary
scalar type `T` with the arithmetic operators of a floating-point type. The
draft specifies the arithmetic only as "adds", "multiplies", "divides" on
complex values; the definitions below are the usual Cartesian formulas,
computed with `T`'s own operators (so with whatever rounding `T` has).
-/

set_option linter.unusedSectionVars false

namespace CppStd.Numerics.Part01

/-! ## [complex.numbers.general] -/

/-- [complex.numbers.general]/2: "The effect of instantiating the primary
template of `complex` for any type that is not a cv-unqualified floating-point
type is unspecified." -/
def complexInstantiationBehavior (t : QualType) : BehaviorClass :=
  if t.cv == CV.none && t.ty.isFloatingPoint then .defined else .unspecified

/-- Properties of a type that [complex.numbers.general]/2 guarantees
([basic.types.general], [term.literal.type]). -/
structure SpecializationProperties where
  triviallyCopyable : Bool
  literalType : Bool
  deriving Repr, DecidableEq

/-- [complex.numbers.general]/2: "Specializations of `complex` for
cv-unqualified floating-point types are trivially copyable literal types."
For other arguments nothing is specified (`none`). -/
def complexSpecializationProperties (t : QualType) : Option SpecializationProperties :=
  if t.cv == CV.none && t.ty.isFloatingPoint then some ⟨true, true⟩ else none

example : complexInstantiationBehavior (.unqual (.fundamental .double)) = .defined := by decide
example : complexInstantiationBehavior (.unqual (.fundamental .int)) = .unspecified := by decide
example : complexInstantiationBehavior (.mk CV.c (.fundamental .double)) = .unspecified := by
  decide
example : complexSpecializationProperties (.unqual (.fundamental (.extFloat 32))) =
    some ⟨true, true⟩ := by decide

/-- [complex.numbers.general]/3: "If the result of a function is not
mathematically defined or not in the range of representable values for its
type, the behavior is undefined." -/
def resultBehavior (mathematicallyDefined representable : Bool) : BehaviorClass :=
  if mathematicallyDefined && representable then .defined else .undefined

/-- [complex.numbers.general]/3: a function of this subclause, as a
mathematical function that may be undefined on some arguments (modelled with
`Option`) with a representability test: its behavior on an
argument. -/
def functionBehavior {α β : Type} (mathResult : α → Option β) (representable : β → Bool)
    (x : α) : BehaviorClass :=
  match mathResult x with
  | none => resultBehavior false false
  | some y => resultBehavior true (representable y)

/-- [complex.numbers.general]/3: the behavior is defined exactly when the
mathematical result exists and is representable. -/
theorem functionBehavior_defined_iff {α β : Type} (f : α → Option β) (rep : β → Bool) (x : α) :
    functionBehavior f rep x = .defined ↔ ∃ y, f x = some y ∧ rep y = true := by
  unfold functionBehavior resultBehavior
  cases h : f x with
  | none => simp
  | some y => cases hr : rep y <;> simp [hr]

/-- [complex]/1: "The class `complex` describes an object that can store the
Cartesian components, `real()` and `imag()`, of a complex number." -/
structure Complex (T : Type) where
  re : T
  im : T
  deriving Repr, DecidableEq

namespace Complex

/-! ### [complex.numbers.general]/4: array-oriented access -/

/-- [complex.numbers.general]/4: `reinterpret_cast<cv T(&)[2]>(z)`: the
object `z` viewed as an array of two `T`; the cast is well-formed for every
`z` (the function is total). -/
def asArray {T : Type} (z : Complex T) : Fin 2 → T
  | 0 => z.re
  | 1 => z.im

/-- [complex.numbers.general]/4: `reinterpret_cast<cv T(&)[2]>(z)[0]`
designates the real part of `z`. -/
theorem asArray_zero {T : Type} (z : Complex T) : z.asArray 0 = z.re := rfl

/-- [complex.numbers.general]/4: `reinterpret_cast<cv T(&)[2]>(z)[1]`
designates the imaginary part of `z`. -/
theorem asArray_one {T : Type} (z : Complex T) : z.asArray 1 = z.im := rfl

/-- [complex.numbers.general]/4: the array view designates the parts (it is an
lvalue): storing through element `i` of the view. -/
def setArray {T : Type} (z : Complex T) (i : Fin 2) (v : T) : Complex T :=
  match i with
  | 0 => { z with re := v }
  | 1 => { z with im := v }

/-- [complex.numbers.general]/4: reading back through the array view what was
stored through it, and not disturbing the other element. -/
theorem asArray_setArray {T : Type} (z : Complex T) (i j : Fin 2) (v : T) :
    (z.setArray i v).asArray j = if j = i then v else z.asArray j := by
  match i, j with
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 1, 0 => rfl
  | 1, 1 => rfl

/-- [complex.numbers.general]/4: `reinterpret_cast<cv T*>(a)`: an array of
`complex<T>` viewed as an array of `T`. -/
def flatten {T : Type} : List (Complex T) → List T
  | [] => []
  | z :: zs => z.re :: z.im :: flatten zs

/-- [complex.numbers.general]/4: the view of an array of `n` complex numbers
has `2 * n` elements. -/
theorem length_flatten {T : Type} (a : List (Complex T)) : (flatten a).length = 2 * a.length := by
  induction a with
  | nil => rfl
  | cons z zs ih => simp [flatten, ih]; omega

/-- [complex.numbers.general]/4: if `a[i]` is well-defined,
`reinterpret_cast<cv T*>(a)[2 * i]` designates the real part of `a[i]`. -/
theorem flatten_even {T : Type} (a : List (Complex T)) (i : Nat) :
    (flatten a)[2 * i]? = a[i]?.map (·.re) := by
  induction a generalizing i with
  | nil => simp [flatten]
  | cons z zs ih =>
    cases i with
    | zero => simp [flatten]
    | succ i =>
      have : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      simp [flatten, this, ih]

/-- [complex.numbers.general]/4: if `a[i]` is well-defined,
`reinterpret_cast<cv T*>(a)[2 * i + 1]` designates the imaginary part of
`a[i]`. -/
theorem flatten_odd {T : Type} (a : List (Complex T)) (i : Nat) :
    (flatten a)[2 * i + 1]? = a[i]?.map (·.im) := by
  induction a generalizing i with
  | nil => simp [flatten]
  | cons z zs ih =>
    cases i with
    | zero => simp [flatten]
    | succ i =>
      have : 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 := by omega
      simp [flatten, this, ih]

#guard flatten [(⟨1, 2⟩ : Complex Int), ⟨3, 4⟩] == [1, 2, 3, 4]

/-! ## [complex.members] -/

section Members
variable {T : Type} [Add T] [Sub T] [Mul T] [Div T] [Neg T] [BEq T] [OfNat T 0]

/-- [complex.members]/1: `constexpr complex(const T& re = T(), const T& im = T());`
The default arguments are `T()`, the value-initialized (zero) scalar. -/
def ctor (re : T := 0) (im : T := 0) : Complex T := ⟨re, im⟩

/-- [complex.members]/4 and [complex]: `constexpr T real() const;` returns the
value of the real component. -/
def real (z : Complex T) : T := z.re

/-- [complex.members]/6: `constexpr T imag() const;` returns the value of the
imaginary component. -/
def imag (z : Complex T) : T := z.im

/-- [complex.members]/1: *Postconditions*: `real() == re && imag() == im` is
`true`. -/
theorem ctor_post (re im : T) : (ctor re im).real = re ∧ (ctor re im).imag = im := ⟨rfl, rfl⟩

/-- [complex.members]/1: with the default arguments both parts are `T()`. -/
theorem ctor_default : (ctor : Complex T) = ⟨0, 0⟩ ∧ ∀ re : T, ctor re = ⟨re, 0⟩ :=
  ⟨rfl, fun _ => rfl⟩

/-- [complex.members]/2: `template<class X> complex(const complex<X>& other);`
*Effects*: initializes the real part with `other.real()` and the imaginary
part with `other.imag()`; `conv` is the conversion from `X` to `T`
([conv.double]). -/
def convert {X : Type} (conv : X → T) (other : Complex X) : Complex T :=
  ⟨conv other.re, conv other.im⟩

/-- [complex] `complex(const complex&) = default;`: the copy constructor is
the converting constructor with the identity conversion. -/
theorem convert_id (z : Complex T) : convert id z = z := rfl

/-- [complex.members]/5: `constexpr void real(T val);` *Effects*: assigns
`val` to the real component. -/
def setReal (z : Complex T) (val : T) : Complex T := { z with re := val }

/-- [complex.members]/7: `constexpr void imag(T val);` *Effects*: assigns
`val` to the imaginary component. -/
def setImag (z : Complex T) (val : T) : Complex T := { z with im := val }

/-- [complex.members]/5,7: the setters change exactly the named component. -/
theorem setReal_spec (z : Complex T) (v : T) :
    (z.setReal v).real = v ∧ (z.setReal v).imag = z.imag := ⟨rfl, rfl⟩
/-- [complex.members]/7: `imag(val)` changes exactly the imaginary component. -/
theorem setImag_spec (z : Complex T) (v : T) :
    (z.setImag v).imag = v ∧ (z.setImag v).real = z.real := ⟨rfl, rfl⟩

/-! ## [complex.member.ops]

Each member operator returns `*this`; the functions below return the new value
of `*this`, which is also the value the returned reference designates
(paragraphs 2, 4, 6, 8, 10, 12, 14, 16, 18). -/

/-- [complex.member.ops]/1–2: `operator+=(const T& rhs)`: adds the scalar
`rhs` to the real part of `*this` and stores the result in the real part,
leaving the imaginary part unchanged. -/
def addAssignScalar (z : Complex T) (rhs : T) : Complex T := ⟨z.re + rhs, z.im⟩

/-- [complex.member.ops]/3–4: `operator-=(const T& rhs)`: subtracts the scalar
`rhs` from the real part of `*this`, leaving the imaginary part unchanged. -/
def subAssignScalar (z : Complex T) (rhs : T) : Complex T := ⟨z.re - rhs, z.im⟩

/-- [complex.member.ops]/5–6: `operator*=(const T& rhs)`: multiplies the
scalar `rhs` by the complex value `*this` and stores the result in `*this`. -/
def mulAssignScalar (z : Complex T) (rhs : T) : Complex T := ⟨z.re * rhs, z.im * rhs⟩

/-- [complex.member.ops]/7–8: `operator/=(const T& rhs)`: divides the scalar
`rhs` into the complex value `*this` and stores the result in `*this`. -/
def divAssignScalar (z : Complex T) (rhs : T) : Complex T := ⟨z.re / rhs, z.im / rhs⟩

/-- [complex.member.ops]/1,3: the imaginary part is left unchanged. -/
theorem addAssignScalar_imag (z : Complex T) (r : T) : (z.addAssignScalar r).imag = z.imag := rfl
/-- [complex.member.ops]/3: `operator-=(const T&)` leaves the imaginary part unchanged. -/
theorem subAssignScalar_imag (z : Complex T) (r : T) : (z.subAssignScalar r).imag = z.imag := rfl

/-- [complex.member.ops]/9–10 and [complex] `operator=(const T&)`,
`operator=(const complex&)`: `template<class X> operator=(const complex<X>& rhs)`
assigns `rhs.real()` to the real part and `rhs.imag()` to the imaginary part
of `*this`. -/
def assign {X : Type} (conv : X → T) (_z : Complex T) (rhs : Complex X) : Complex T :=
  ⟨conv rhs.re, conv rhs.im⟩

/-- [complex.member.ops]/9: after assignment the parts are those of `rhs`
(converted to `T`), whatever `*this` held before. -/
theorem assign_spec {X : Type} (conv : X → T) (z : Complex T) (rhs : Complex X) :
    (assign conv z rhs).real = conv rhs.re ∧ (assign conv z rhs).imag = conv rhs.im := ⟨rfl, rfl⟩

/-- [complex] `constexpr complex& operator=(const T&);`: assignment from a
scalar; the scalar is converted with `complex(const T& re, const T& im = T())`
([complex.members]/1). -/
def assignScalar (_z : Complex T) (rhs : T) : Complex T := ctor rhs

/-- [complex.member.ops]/11–12: `operator+=(const complex<X>& rhs)` with
`X = T`: adds the complex value `rhs` to `*this` and stores the sum. -/
def addAssign (z rhs : Complex T) : Complex T := ⟨z.re + rhs.re, z.im + rhs.im⟩

/-- [complex.member.ops]/13–14: `operator-=(const complex<X>& rhs)` with
`X = T`: subtracts `rhs` from `*this` and stores the difference. -/
def subAssign (z rhs : Complex T) : Complex T := ⟨z.re - rhs.re, z.im - rhs.im⟩

/-- [complex.member.ops]/15–16: `operator*=(const complex<X>& rhs)` with
`X = T`: multiplies `rhs` by `*this` and stores the product:
`(a + bi)(c + di) = (ac − bd) + (ad + bc)i`. -/
def mulAssign (z rhs : Complex T) : Complex T :=
  ⟨z.re * rhs.re - z.im * rhs.im, z.re * rhs.im + z.im * rhs.re⟩

/-- [complex.member.ops]/17–18: `operator/=(const complex<X>& rhs)` with
`X = T`: divides `rhs` into `*this` and stores the quotient:
`(a + bi)/(c + di) = ((ac + bd) + (bc − ad)i)/(c² + d²)`. -/
def divAssign (z rhs : Complex T) : Complex T :=
  let d := rhs.re * rhs.re + rhs.im * rhs.im
  ⟨(z.re * rhs.re + z.im * rhs.im) / d, (z.im * rhs.re - z.re * rhs.im) / d⟩

/-- The compound assignment operators that take `const complex<X>&`
([complex.member.ops]/11–18). -/
inductive CompoundOp where
  | add | sub | mul | div
  deriving Repr, DecidableEq

/-- [complex.member.ops]/11–18: the four operators on `complex<T>`
operands. -/
def CompoundOp.apply : CompoundOp → Complex T → Complex T → Complex T
  | .add => addAssign
  | .sub => subAssign
  | .mul => mulAssign
  | .div => divAssign

/-- [complex.member.ops]/11–18: `template<class X> operator@=(const complex<X>& rhs)`
for an arbitrary `X`: the complex value `rhs` (converted to `complex<T>` by
`conv`) is combined with `*this`. The draft does not say in which type the
intermediate arithmetic of a mixed operation is carried out. -/
def compoundAssign {X : Type} (op : CompoundOp) (conv : X → T) (z : Complex T)
    (rhs : Complex X) : Complex T :=
  op.apply z (convert conv rhs)

/-- [complex.member.ops]/11–18: for `X = T` the template is the plain
operator. -/
theorem compoundAssign_id (op : CompoundOp) (z rhs : Complex T) :
    compoundAssign op id z rhs = op.apply z rhs := rfl

/-! ## [complex.ops] -/

/-- [complex.ops]/1: unary `operator+(const complex<T>& lhs)` returns
`complex<T>(lhs)`. -/
def pos (lhs : Complex T) : Complex T := convert id lhs

/-- [complex.ops]/1: unary plus returns a copy of its operand. -/
theorem pos_eq (z : Complex T) : pos z = z := rfl

/-- [complex.ops]/3: unary `operator-(const complex<T>& lhs)` returns
`complex<T>(-lhs.real(), -lhs.imag())`. -/
def neg (lhs : Complex T) : Complex T := ctor (-lhs.real) (-lhs.imag)

/-- An operand of a binary non-member operator of [complex.ops]: each operator
has the overloads `(complex, complex)`, `(complex, T)` and `(T, complex)`. -/
inductive Operand (T : Type) where
  | cplx (z : Complex T)
  | scalar (t : T)

/-- [complex.ops]/2,4,5,6: `complex<T>(lhs)`: a `T` left operand is converted
by the constructor `complex(const T& re, const T& im = T())`. -/
def Operand.toComplex : Operand T → Complex T
  | .cplx z => z
  | .scalar t => ctor t

/-- [complex.ops]/2: `operator+` returns `complex<T>(lhs) += rhs`, for the
three overloads; `+=` is the member taking `complex` or `T` according to the
type of `rhs`. -/
def add (lhs rhs : Operand T) : Complex T :=
  match rhs with
  | .cplx r => lhs.toComplex.addAssign r
  | .scalar r => lhs.toComplex.addAssignScalar r

/-- [complex.ops]/4: `operator-` returns `complex<T>(lhs) -= rhs`. -/
def sub (lhs rhs : Operand T) : Complex T :=
  match rhs with
  | .cplx r => lhs.toComplex.subAssign r
  | .scalar r => lhs.toComplex.subAssignScalar r

/-- [complex.ops]/5: `operator*` returns `complex<T>(lhs) *= rhs`. -/
def mul (lhs rhs : Operand T) : Complex T :=
  match rhs with
  | .cplx r => lhs.toComplex.mulAssign r
  | .scalar r => lhs.toComplex.mulAssignScalar r

/-- [complex.ops]/6: `operator/` returns `complex<T>(lhs) /= rhs`. -/
def div (lhs rhs : Operand T) : Complex T :=
  match rhs with
  | .cplx r => lhs.toComplex.divAssign r
  | .scalar r => lhs.toComplex.divAssignScalar r

/-- [complex.syn]: the overload sets of the binary arithmetic operators: the
synopsis declares `(complex, complex)`, `(complex, T)` and `(T, complex)` but
no `(T, T)` overload. -/
def binaryOverloadDeclared : Operand T → Operand T → Bool
  | .scalar _, .scalar _ => false
  | _, _ => true

/-- [complex.ops]/7: `operator==(const complex<T>& lhs, const complex<T>& rhs)`
returns `lhs.real() == rhs.real() && lhs.imag() == rhs.imag()`. -/
def eq (lhs rhs : Complex T) : Bool := lhs.real == rhs.real && lhs.imag == rhs.imag

/-- [complex.ops]/7–8: `operator==(const complex<T>& lhs, const T& rhs)`:
"The imaginary part is assumed to be `T()`, or 0.0, for the `T` arguments." -/
def eqScalar (lhs : Complex T) (rhs : T) : Bool := lhs.real == rhs && lhs.imag == (0 : T)

/-- [complex.ops]/8: comparing with a scalar is comparing with the complex
number whose imaginary part is `T()`. -/
theorem eqScalar_eq (lhs : Complex T) (rhs : T) : eqScalar lhs rhs = eq lhs (ctor rhs) := rfl

end Members

/-! ### Checks and algebraic consequences

With an exact scalar type (here `Int`; its `/` truncates) the operations are
those of the Gaussian integers. -/

/-- [complex.ops]: shorthand for a `complex` over an exact scalar type in the checks. -/
private def c (a b : Int) : Complex Int := ⟨a, b⟩

#guard (ctor : Complex Int) == c 0 0
#guard (ctor 5 : Complex Int) == c 5 0
#guard (c 1 2).addAssignScalar 3 == c 4 2
#guard (c 1 2).subAssignScalar 3 == c (-2) 2
#guard (c 1 2).mulAssignScalar 3 == c 3 6
#guard (c 6 9).divAssignScalar 3 == c 2 3
#guard (c 1 2).addAssign (c 3 4) == c 4 6
#guard (c 1 2).subAssign (c 3 4) == c (-2) (-2)
#guard (c 1 2).mulAssign (c 3 4) == c (-5) 10
#guard (c (-5) 10).divAssign (c 3 4) == c 1 2
#guard (c 0 1).mulAssign (c 0 1) == c (-1) 0          -- i² = −1
#guard add (.scalar 1) (.cplx (c 2 3)) == c 3 3
#guard sub (.scalar 1) (.cplx (c 2 3)) == c (-1) (-3)
#guard mul (.scalar 2) (.cplx (c 2 3)) == c 4 6
#guard div (.scalar 10) (.cplx (c 1 2)) == c 2 (-4)
#guard neg (c 1 (-2)) == c (-1) 2
#guard eq (c 1 2) (c 1 2) && !eq (c 1 2) (c 1 3) && eqScalar (c 4 0) 4 && !eqScalar (c 4 1) 4
#guard compoundAssign .add Int.ofNat (c 1 2) (⟨3, 4⟩ : Complex Nat) == c 4 6
-- With IEEE doubles: a NaN part makes a value unequal to itself ([complex.ops]/7).
#guard !eq (⟨0.0 / 0.0, 1.0⟩ : Complex Float) ⟨0.0 / 0.0, 1.0⟩
#guard (mul (.cplx (⟨1.5, 2.0⟩ : Complex Float)) (.scalar 2.0)).re == 3.0

/-- [complex.ops]/2: for `complex` operands, `lhs + rhs` and `rhs + lhs`
agree (exact scalars). -/
theorem add_comm (z w : Complex Int) : add (.cplx z) (.cplx w) = add (.cplx w) (.cplx z) := by
  simp [add, Operand.toComplex, addAssign, Int.add_comm]

/-- [complex.ops]/2: the `(T, complex)` and `(complex, T)` overloads of
`operator+` agree (exact scalars). -/
theorem add_scalar_comm (z : Complex Int) (t : Int) :
    add (.scalar t) (.cplx z) = add (.cplx z) (.scalar t) := by
  simp [add, Operand.toComplex, addAssign, addAssignScalar, ctor, Int.add_comm]

/-- [complex.ops]/5: multiplication of complex values is commutative (exact
scalars). -/
theorem mul_comm (z w : Complex Int) : mul (.cplx z) (.cplx w) = mul (.cplx w) (.cplx z) := by
  simp only [mul, Operand.toComplex, mulAssign, Complex.mk.injEq]
  constructor <;> grind

/-- [complex.ops]/5: multiplication of complex values is associative (exact
scalars). -/
theorem mul_assoc (x y z : Complex Int) : (x.mulAssign y).mulAssign z = x.mulAssign (y.mulAssign z) := by
  simp only [mulAssign, Complex.mk.injEq]
  constructor <;> grind

/-- [complex.ops]/5: the `(T, complex)` and `(complex, T)` overloads of
`operator*` both multiply by the complex number `(t, 0)` (exact scalars). -/
theorem mul_scalar (z : Complex Int) (t : Int) :
    mul (.scalar t) (.cplx z) = mul (.cplx z) (.scalar t) ∧
    mul (.cplx z) (.scalar t) = mul (.cplx z) (.cplx (ctor t)) := by
  simp only [mul, Operand.toComplex, mulAssign, mulAssignScalar, ctor, Complex.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind

/-- [complex.ops]/3,4: subtracting is adding the negation (exact scalars). -/
theorem sub_eq_add_neg (z w : Complex Int) : z.subAssign w = z.addAssign (neg w) := by
  simp only [subAssign, addAssign, neg, ctor, real, imag, Complex.mk.injEq]
  constructor <;> omega

/-- [complex.ops]/7: on a scalar type whose `==` is lawful, `operator==` is
equality of both parts. -/
theorem eq_iff (z w : Complex Int) : eq z w = true ↔ z = w := by
  cases z; cases w; simp [eq, real, imag]

end Complex

/-! ### [complex.members]/3: `explicit` -/

/-- Floating-point conversion rank ([conv.rank]/2), as a comparison "the rank
of `a` is greater than or equal to the rank of `b`". Ranks of extended
floating-point types are implementation-dependent. -/
structure FpRank where
  ge : Fundamental → Fundamental → Bool
  refl : ∀ t, ge t t = true
  /-- [conv.rank]/2: `long double` ≥ `double` ≥ `float`. -/
  longDouble_double : ge .longDouble .double = true
  double_float : ge .double .float = true
  float_double : ge .float .double = false
  trans : ∀ a b c, ge a b = true → ge b c = true → ge a c = true

/-- [complex.members]/3: *Remarks*: "The expression inside `explicit`
evaluates to `false` if and only if the floating-point conversion rank of `T`
is greater than or equal to the floating-point conversion rank of `X`." -/
def convertingCtorExplicit (R : FpRank) (T X : Fundamental) : Bool := !R.ge T X

/-- [complex.members]/3: the converting constructor from the same type is
implicit. -/
theorem convertingCtor_same (R : FpRank) (T : Fundamental) :
    convertingCtorExplicit R T T = false := by simp [convertingCtorExplicit, R.refl]

/-- [complex.members]/3: `complex<double>` converts implicitly from
`complex<float>`, and `complex<float>` only explicitly from
`complex<double>`; `complex<long double>` converts implicitly from both. -/
theorem convertingCtor_standard (R : FpRank) :
    convertingCtorExplicit R .double .float = false ∧
    convertingCtorExplicit R .float .double = true ∧
    convertingCtorExplicit R .longDouble .double = false ∧
    convertingCtorExplicit R .longDouble .float = false := by
  simp [convertingCtorExplicit, R.double_float, R.float_double, R.longDouble_double,
    R.trans _ _ _ R.longDouble_double R.double_float]

end CppStd.Numerics.Part01
