import CppStd.Numerics.Part06.Mdspan

/-!
# [linalg.helpers] Exposition-only helpers

* [linalg.helpers.abs], [linalg.helpers.conj], [linalg.helpers.real],
  [linalg.helpers.imag]: `abs-if-needed`, `conj-if-needed`, `real-if-needed` and
  `imag-if-needed`, as functions of the value type's kind and of the overloads
  found by unqualified lookup (with the poisoned deleted template excluded).
* [linalg.helpers.concepts]: the argument concepts as predicates on what a type
  reveals about itself, plus the "reads do not modify" and "no overlap" rules.
* [linalg.helpers.mandates]: `compatible-static-extents`, `possibly-addable`
  and `possibly-multipliable`.
* [linalg.helpers.precond]: `addable` and `multipliable`.

`std::complex<T>` ([complex.numbers.general]) is not in `CppStd.Core`; a
minimal local model `Complex α` is given here for the examples.
-/

namespace CppStd.Numerics.Part06

/-! ### A minimal `std::complex<T>` ([complex.numbers.general]) -/

/-- `std::complex<T>` ([complex.numbers.general]): a real and an imaginary
part. -/
structure Complex (α : Type) where
  /-- `real()` -/
  re : α
  /-- `imag()` -/
  im : α
  deriving Repr, DecidableEq, Inhabited

/-- Types in which negation is involutive, `-(-x) == x`; true of every
arithmetic type ([expr.unary.op]). -/
class NegInv (α : Type) [Neg α] where
  neg_neg : ∀ x : α, - -x = x

instance : NegInv Int := ⟨Int.neg_neg⟩

instance [Neg α] : Neg (Complex α) := ⟨fun z => ⟨-z.re, -z.im⟩⟩

namespace Complex

/-- Unary minus. -/
def neg [Neg α] (z : Complex α) : Complex α := ⟨-z.re, -z.im⟩

end Complex
instance [Add α] : Add (Complex α) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance [Add α] [Sub α] [Mul α] : Mul (Complex α) := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
instance [Sub α] : Sub (Complex α) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance [Zero α] : Zero (Complex α) := ⟨⟨0, 0⟩⟩

instance [Neg α] [NegInv α] : NegInv (Complex α) where
  neg_neg := fun z => by
    cases z; simp only [Complex.neg, Complex.mk.injEq, Neg.neg]
    exact ⟨NegInv.neg_neg (α := α) _, NegInv.neg_neg (α := α) _⟩

namespace Complex

/-- `std::conj(z)` ([complex.ops]). -/
def conj [Neg α] (z : Complex α) : Complex α := ⟨z.re, -z.im⟩

/-- `real(z)`. -/
def real (z : Complex α) : α := z.re

/-- `imag(z)`. -/
def imag (z : Complex α) : α := z.im

/-- `conj(conj(z)) == z` ([complex.ops]). -/
theorem conj_conj [Neg α] [NegInv α] (z : Complex α) : z.conj.conj = z := by
  cases z; simp only [Complex.conj, Complex.mk.injEq]
  exact ⟨trivial, NegInv.neg_neg (α := α) _⟩

variable [Add α] [Sub α] [Mul α] [Neg α]

/-- `operator+`. -/
def add (z w : Complex α) : Complex α := ⟨z.re + w.re, z.im + w.im⟩

/-- `operator*`. -/
def mul (z w : Complex α) : Complex α :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- The square of the absolute value, `norm()` ([complex.ops]): the value whose
square root is `abs(z)`. -/
def absSq (z : Complex α) : α := z.re * z.re + z.im * z.im

end Complex

/-! ### The absolute value, conjugate, real and imaginary parts as designated operations -/

/-- The absolute value function of a type ([complex.ops] `abs`, [c.math.abs]):
what the `-if-needed` helpers must produce when the draft says "absolute
value". -/
class Abs (α : Type) where
  abs : α → α
  /-- Idempotence: `abs(abs(x)) == abs(x)`. -/
  abs_abs : ∀ x : α, abs (abs x) = abs x

/-- A complex conjugation ([complex.ops] `conj`): an involution on the type.
The round trips of [linalg.conj] only need that `conj` is its own inverse. -/
class Conj (α : Type) where
  conj : α → α
  conj_conj : ∀ x : α, conj (conj x) = x

/-- Real and imaginary parts ([complex.ops] `real`, `imag`) of a value of type
`α`, as values of the scalar type `β`. -/
class RealImag (α β : Type) where
  real : α → β
  imag : α → β

instance [Neg α] [NegInv α] : Conj (Complex α) where
  conj := Complex.conj
  conj_conj := Complex.conj_conj

instance [Add α] [Sub α] [Mul α] [Neg α] [NegInv α] : RealImag (Complex α) α where
  real := Complex.real
  imag := Complex.imag

/-- Absolute value on the integers, for examples ([c.math.abs] `abs`). -/
def intAbs : Int → Int := fun x => if x < 0 then -x else x

instance : Abs Int where
  abs := intAbs
  abs_abs := by
    intro x
    unfold intAbs
    by_cases h1 : x < 0
    · by_cases h2 : -x < 0 <;> simp [h1, h2] <;> omega
    · by_cases h2 : x < 0 <;> simp [h1, h2] <;> omega

instance : Abs Nat where
  abs := fun x => x
  abs_abs := fun _ => rfl

instance : Conj Int where
  conj := fun x => x
  conj_conj := fun _ => rfl

instance : RealImag Int Int where
  real := fun x => x
  imag := fun _ => 0

/-! ### [linalg.helpers.abs] `abs-if-needed` -/

/-- What the `-if-needed` helpers need to know about the type `T` of their
argument ([linalg.helpers.abs]–[linalg.helpers.imag]). -/
inductive ValueKind where
  /-- `T` is an unsigned integer type. -/
  | unsignedInteger
  /-- `T` is an arithmetic type other than an unsigned integer. -/
  | arithmetic
  /-- `T` is not an arithmetic type. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- The overloads of `abs`, `conj`, `real` and `imag` that unqualified lookup
finds for a non-arithmetic type `T`, in a context that includes the poisoned
declaration `template<class U> U abs(U) = delete;` etc. ([linalg.helpers.abs]).
The scalar type `β` is the type of `real(E)` and `imag(E)`. -/
structure AdlOps (α β : Type) where
  abs : α → α
  conj : α → α
  real : α → β
  imag : α → β

/-- The overloads for a type whose `abs` and `conj` are given and whose real and
imaginary parts are converted to the scalar type. -/
def AdlOps.mk' (abs : α → α) (conj : α → α) (real : α → β) (imag : α → β) : AdlOps α β :=
  ⟨abs, conj, real, imag⟩

/-- [linalg.helpers.abs]/1: `abs-if-needed(E)` is `E` for an unsigned integer
type, `std::abs(E)` for an arithmetic type, and `abs(E)` (found by the
restricted overload resolution) otherwise. `stdAbs` is `std::abs` on `α`. -/
def absIfNeeded (stdAbs : α → α) (ops : AdlOps α β) (k : ValueKind) (x : α) : α :=
  match k with
  | .unsignedInteger => x
  | .arithmetic => stdAbs x
  | .other => ops.abs x

/-- [linalg.helpers.abs]/1: if the function selected by overload resolution does
not return the absolute value of its input, the program is ill-formed, no
diagnostic required. -/
def absIfNeededRequirement [Abs α] (k : ValueKind) (ops : AdlOps α β) : CppStd.Requirement where
  holds := k ≠ .other ∨ ∀ x : α, ops.abs x = Abs.abs x
  onViolation := .illFormedNDR

/-- [linalg.helpers.abs]/1: under the mandate that the selected `abs` returns
the absolute value, that `std::abs` is the absolute value of arithmetic types
and that an unsigned integer is its own absolute value, `abs-if-needed(E)` is
`abs(E)` in every case. -/
theorem absIfNeeded_eq_abs [Abs α] {k : ValueKind} {ops : AdlOps α β}
    (h : (absIfNeededRequirement k ops).holds)
    (hstd : ∀ x : α, stdAbs x = Abs.abs x) (hunsigned : k = .unsignedInteger → ∀ x : α, Abs.abs x = x)
    (x : α) :
    absIfNeeded stdAbs ops k x = Abs.abs x := by
  cases k with
  | unsignedInteger => simp [absIfNeeded, hunsigned rfl _]
  | arithmetic => simp [absIfNeeded, hstd]
  | other => simp only [absIfNeeded]; exact h.elim (fun hc => absurd rfl hc) (fun h' => h' x)

/-- For an unsigned integer type, `abs-if-needed(E)` is `E`. -/
theorem absIfNeeded_unsigned (stdAbs : α → α) {ops : AdlOps α β} (x : α) :
    absIfNeeded stdAbs ops .unsignedInteger x = x := rfl

/-- For an arithmetic type, `abs-if-needed(E)` is `std::abs(E)`. -/
theorem absIfNeeded_arithmetic (stdAbs : α → α) {ops : AdlOps α β} (x : α) :
    absIfNeeded stdAbs ops .arithmetic x = stdAbs x := rfl

#guard absIfNeeded intAbs ⟨fun x => x, fun x => x, fun x => x, fun _ => 0⟩ (.unsignedInteger) (7 : Int) = 7
#guard absIfNeeded intAbs ⟨fun x => x, fun x => x, fun x => x, fun _ => 0⟩ (.arithmetic) (-7 : Int) = 7
#guard absIfNeeded (fun z : Complex Int => ⟨intAbs z.re, intAbs z.im⟩)
    ⟨fun z => z, Complex.conj, Complex.real, Complex.imag⟩ (.other) (⟨3, 4⟩ : Complex Int)
    = ⟨3, 4⟩

/-! ### [linalg.helpers.conj] `conj-if-needed` -/

/-- [linalg.helpers.conj]/1: `conj-if-needed(E)` is `conj(E)` (found by the
restricted overload resolution) if `T` is not an arithmetic type and the
expression is valid; otherwise it is `E`. -/
def conjIfNeeded (ops : AdlOps α β) (k : ValueKind) (x : α) : α :=
  match k with
  | .other => ops.conj x
  | _ => x

/-- [linalg.helpers.conj]/1: if the selected `conj` does not return the complex
conjugate of its input, the program is ill-formed, no diagnostic required. -/
def conjIfNeededRequirement [Conj α] (k : ValueKind) (ops : AdlOps α β) :
    CppStd.Requirement where
  holds := k ≠ .other ∨ ∀ x : α, ops.conj x = Conj.conj x
  onViolation := .illFormedNDR

theorem ValueKind.ne_other {k : ValueKind} (h : k = .unsignedInteger ∨ k = .arithmetic) :
    k ≠ .other := by intro hc; rcases h with rfl | rfl <;> exact ValueKind.noConfusion hc

/-- [linalg.helpers.conj]/1: under the mandate, and when conjugation fixes the
arithmetic values, `conj-if-needed(E)` is `conj(E)`. -/
theorem conjIfNeeded_eq_conj [Conj α] {k : ValueKind} {ops : AdlOps α β}
    (h : (conjIfNeededRequirement k ops).holds)
    (harith : k ≠ .other → ∀ x : α, Conj.conj x = x) (x : α) :
    conjIfNeeded ops k x = Conj.conj x := by
  cases k with
  | unsignedInteger => simp [conjIfNeeded, harith (by decide) _]
  | arithmetic => simp [conjIfNeeded, harith (by decide) _]
  | other => simp only [conjIfNeeded]; exact h.elim (fun hc => absurd rfl hc) (fun h' => h' x)

/-- Applying `conj-if-needed` twice gives back the value, for every kind. -/
theorem conjIfNeeded_conjIfNeeded [Conj α] {k : ValueKind} {ops : AdlOps α β}
    (h : (conjIfNeededRequirement k ops).holds)
    (harith : k ≠ .other → ∀ x : α, Conj.conj x = x) (x : α) :
    conjIfNeeded ops k (conjIfNeeded ops k x) = x := by
  rw [conjIfNeeded_eq_conj h harith, conjIfNeeded_eq_conj h harith, Conj.conj_conj]

/-- For an arithmetic type, `conj-if-needed(E)` is `E`. -/
theorem conjIfNeeded_arithmetic {ops : AdlOps α β} {k : ValueKind}
    (hk : k = .unsignedInteger ∨ k = .arithmetic) (x : α) : conjIfNeeded ops k x = x := by
  cases hk <;> simp [conjIfNeeded, *]

/-- For a non-arithmetic type, `conj-if-needed(E)` is `conj(E)`. -/
theorem conjIfNeeded_other (ops : AdlOps α β) (x : α) :
    conjIfNeeded ops .other x = ops.conj x := rfl

#guard conjIfNeeded (⟨fun z => z, Complex.conj, Complex.real, Complex.imag⟩ : AdlOps (Complex Int) Int)
    (.other) (⟨3, 4⟩ : Complex Int) = ⟨3, -4⟩
#guard conjIfNeeded ⟨fun x => x, fun x => x, fun x => x, fun _ => 0⟩ (.arithmetic) (-7 : Int) = -7

/-! ### [linalg.helpers.real] `real-if-needed` -/

/-- [linalg.helpers.real]/1: `real-if-needed(E)` is `real(E)` for a non-arithmetic
`T` when valid; otherwise `E`. `toScalar` converts `E` (of the arithmetic type
`α`) to the type `β` of `real(E)`; for an arithmetic `T` the draft's expression
has type `T` and the surrounding expression converts it. -/
def realIfNeeded (toScalar : α → β) (ops : AdlOps α β) (k : ValueKind) (x : α) : β :=
  match k with
  | .other => ops.real x
  | _ => toScalar x

/-- [linalg.helpers.real]/1: if the selected `real` does not return the real part
of its input, the program is ill-formed, no diagnostic required. -/
def realIfNeededRequirement [RealImag α β] (k : ValueKind) (ops : AdlOps α β) : CppStd.Requirement where
  holds := k ≠ .other ∨ ∀ x : α, ops.real x = RealImag.real x
  onViolation := .illFormedNDR

/-- [linalg.helpers.real]/1: under the mandate, and when an arithmetic value is
its own real part, `real-if-needed(E)` is `real(E)`. -/
theorem realIfNeeded_eq_real [RealImag α β] {k : ValueKind} {ops : AdlOps α β}
    (h : (realIfNeededRequirement k ops).holds)
    (harith : k ≠ .other → ∀ x : α, RealImag.real x = toScalar x) (x : α) :
    realIfNeeded toScalar ops k x = RealImag.real x := by
  cases k with
  | unsignedInteger => simp [realIfNeeded, harith (by decide) _]
  | arithmetic => simp [realIfNeeded, harith (by decide) _]
  | other => simp only [realIfNeeded]; exact h.elim (fun hc => absurd rfl hc) (fun h' => h' x)

/-- For an arithmetic type, `real-if-needed(E)` is `E`. -/
theorem realIfNeeded_arithmetic (toScalar : α → β) {ops : AdlOps α β} {k : ValueKind}
    (hk : k = .unsignedInteger ∨ k = .arithmetic) (x : α) : realIfNeeded toScalar ops k x = toScalar x := by
  cases hk <;> simp [realIfNeeded, *]

/-- For a non-arithmetic type, `real-if-needed(E)` is `real(E)`. -/
theorem realIfNeeded_other (toScalar : α → β) (ops : AdlOps α β) (x : α) :
    realIfNeeded toScalar ops .other x = ops.real x := rfl

#guard realIfNeeded (fun _ : Complex Int => 0) (⟨fun z => z, Complex.conj, Complex.real, Complex.imag⟩ :
    AdlOps (Complex Int) Int) (.other) (⟨3, 4⟩ : Complex Int) = 3

/-! ### [linalg.helpers.imag] `imag-if-needed` -/

/-- [linalg.helpers.imag]/1: `imag-if-needed(E)` is `imag(E)` for a non-arithmetic
`T` when valid; otherwise `((void)E, T{})`, the value-initialized `T`
(converted to `β`). -/
def imagIfNeeded [Zero α] (toScalar : α → β) (ops : AdlOps α β) (k : ValueKind) (x : α) : β :=
  match k with
  | .other => ops.imag x
  | _ => toScalar 0

/-- [linalg.helpers.imag]/1: if the selected `imag` does not return the imaginary
part of its input, the program is ill-formed, no diagnostic required. -/
def imagIfNeededRequirement [RealImag α β] (k : ValueKind) (ops : AdlOps α β) : CppStd.Requirement where
  holds := k ≠ .other ∨ ∀ x : α, ops.imag x = RealImag.imag x
  onViolation := .illFormedNDR

/-- [linalg.helpers.imag]/1: under the mandate, and when an arithmetic value has
zero imaginary part, `imag-if-needed(E)` is `imag(E)`. -/
theorem imagIfNeeded_eq_imag [RealImag α β] [Zero α] {k : ValueKind} {ops : AdlOps α β}
    (h : (imagIfNeededRequirement k ops).holds)
    (harith : k ≠ .other → ∀ x : α, RealImag.imag x = toScalar 0) (x : α) :
    imagIfNeeded toScalar ops k x = RealImag.imag x := by
  cases k with
  | unsignedInteger => simp [imagIfNeeded, harith (by decide) _]
  | arithmetic => simp [imagIfNeeded, harith (by decide) _]
  | other => simp only [imagIfNeeded]; exact h.elim (fun hc => absurd rfl hc) (fun h' => h' x)

/-- For an arithmetic type `imag-if-needed(E)` is the value-initialized `T`. -/
theorem imagIfNeeded_arithmetic [Zero α] (toScalar : α → β) {ops : AdlOps α β} {k : ValueKind}
    (hk : k = .unsignedInteger ∨ k = .arithmetic) (x : α) :
    imagIfNeeded toScalar ops k x = toScalar 0 := by
  cases hk <;> simp [imagIfNeeded, *]

/-- For a non-arithmetic type, `imag-if-needed(E)` is `imag(E)`. -/
theorem imagIfNeeded_other [Zero α] (toScalar : α → β) (ops : AdlOps α β) (x : α) :
    imagIfNeeded toScalar ops .other x = ops.imag x := rfl

#guard imagIfNeeded (fun _ : Complex Int => 0) (⟨fun z => z, Complex.conj, Complex.real, Complex.imag⟩ :
    AdlOps (Complex Int) Int) (.other) (⟨3, 4⟩ : Complex Int) = 4
#guard imagIfNeeded (fun x : Int => x) ⟨fun x => x, fun x => x, fun x => x, fun _ => 0⟩ (.arithmetic) (-7 : Int) = 0

/-! ### [linalg.helpers.concepts] Argument concepts -/

/-- What the argument concepts need to know about a type `T`
([linalg.helpers.concepts]/1). -/
structure TypeDesc where
  /-- `is-mdspan<T>` ([linalg.helpers.concepts]). -/
  is_mdspan : Bool
  /-- `T::rank()`, meaningful when `T` is an `mdspan`. -/
  rank : Nat
  /-- `T::is_always_unique()`. -/
  is_always_unique : Bool
  /-- `is_assignable_v<typename T::reference, typename T::element_type>`. -/
  reference_assignable : Bool
  /-- `is-layout-blas-packed<typename T::layout_type>`. -/
  layout_is_blas_packed : Bool
  /-- `is_execution_policy_v<T>` ([execpol.type]). -/
  is_execution_policy : Bool
  /-- `T` models `semiregular` ([concept.semiregular]). -/
  semiregular : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The descriptor of an `mdspan` type with the given static properties. -/
def TypeDesc.ofMdspan (rank : Nat) (p : MdspanProps) : TypeDesc where
  is_mdspan := true
  rank := rank
  is_always_unique := p.is_always_unique
  reference_assignable := p.reference_assignable
  layout_is_blas_packed := p.layout_is_blas_packed
  is_execution_policy := false
  semiregular := true

namespace TypeDesc

/-- `in-vector<T>` ([linalg.helpers.concepts]). -/
def inVector (t : TypeDesc) : Bool := t.is_mdspan && t.rank == 1
/-- `out-vector<T>`: `in-vector` whose elements are assignable, with a unique layout. -/
def outVector (t : TypeDesc) : Bool :=
  t.is_mdspan && t.rank == 1 && t.reference_assignable && t.is_always_unique
/-- `inout-vector<T>`. -/
def inoutVector (t : TypeDesc) : Bool :=
  t.is_mdspan && t.rank == 1 && t.reference_assignable && t.is_always_unique
/-- `in-matrix<T>`. -/
def inMatrix (t : TypeDesc) : Bool := t.is_mdspan && t.rank == 2
/-- `out-matrix<T>`. -/
def outMatrix (t : TypeDesc) : Bool :=
  t.is_mdspan && t.rank == 2 && t.reference_assignable && t.is_always_unique
/-- `inout-matrix<T>`. -/
def inoutMatrix (t : TypeDesc) : Bool :=
  t.is_mdspan && t.rank == 2 && t.reference_assignable && t.is_always_unique
/-- `possibly-packed-out-matrix<T>`: `out-matrix`, or a `layout_blas_packed`
layout instead of uniqueness. -/
def possiblyPackedOutMatrix (t : TypeDesc) : Bool :=
  t.is_mdspan && t.rank == 2 && t.reference_assignable &&
  (t.is_always_unique || t.layout_is_blas_packed)
/-- `in-object<T>`: rank 1 or 2. -/
def inObject (t : TypeDesc) : Bool := t.is_mdspan && (t.rank == 1 || t.rank == 2)
/-- `out-object<T>`. -/
def outObject (t : TypeDesc) : Bool :=
  t.is_mdspan && (t.rank == 1 || t.rank == 2) && t.reference_assignable && t.is_always_unique
/-- `inout-object<T>`. -/
def inoutObject (t : TypeDesc) : Bool :=
  t.is_mdspan && (t.rank == 1 || t.rank == 2) && t.reference_assignable && t.is_always_unique
/-- `scalar<T>`: semiregular, not an `mdspan`, not an execution policy. -/
def scalar (t : TypeDesc) : Bool := t.semiregular && !t.is_mdspan && !t.is_execution_policy

/-- [linalg.helpers.concepts]: `inout-vector` and `out-vector` are the same
concept. -/
theorem inoutVector_eq_outVector (t : TypeDesc) : t.inoutVector = t.outVector := rfl
/-- `inout-matrix` is `out-matrix`. -/
theorem inoutMatrix_eq_outMatrix (t : TypeDesc) : t.inoutMatrix = t.outMatrix := rfl
/-- `inout-object` is `out-object`. -/
theorem inoutObject_eq_outObject (t : TypeDesc) : t.inoutObject = t.outObject := rfl

/-- Every output vector is an input vector. -/
theorem outVector_inVector {t : TypeDesc} (h : t.outVector) : t.inVector := by
  simp only [outVector, inVector, Bool.and_eq_true, beq_iff_eq] at h ⊢
  simp_all
/-- Every output matrix is an input matrix. -/
theorem outMatrix_inMatrix {t : TypeDesc} (h : t.outMatrix) : t.inMatrix := by
  simp only [outMatrix, inMatrix, Bool.and_eq_true, beq_iff_eq] at h ⊢
  simp_all
/-- Every possibly packed output matrix is an input matrix. -/
theorem possiblyPackedOutMatrix_inMatrix {t : TypeDesc} (h : t.possiblyPackedOutMatrix) :
    t.inMatrix := by
  simp only [possiblyPackedOutMatrix, inMatrix, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h ⊢
  simp_all
/-- An output matrix is a possibly packed output matrix. -/
theorem outMatrix_possiblyPacked {t : TypeDesc} (h : t.outMatrix) : t.possiblyPackedOutMatrix := by
  simp only [outMatrix, possiblyPackedOutMatrix, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h ⊢
  simp_all
/-- An object is a vector or a matrix. -/
theorem inObject_iff {t : TypeDesc} : t.inObject ↔ t.inVector ∨ t.inMatrix := by
  simp only [inObject, inVector, inMatrix, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr h2⟩
/-- An output object is an output vector or an output matrix. -/
theorem outObject_iff {t : TypeDesc} : t.outObject ↔ t.outVector ∨ t.outMatrix := by
  simp only [outObject, outVector, outMatrix, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2 | h2⟩, h3⟩, h4⟩
    · exact Or.inl ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact Or.inr ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · rintro (⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
    · exact ⟨⟨⟨h1, Or.inl h2⟩, h3⟩, h4⟩
    · exact ⟨⟨⟨h1, Or.inr h2⟩, h3⟩, h4⟩
/-- A vector is an object. -/
theorem inVector_inObject {t : TypeDesc} (h : t.inVector) : t.inObject := by
  simp only [inObject, inVector, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h ⊢
  simp_all
/-- A matrix is an object. -/
theorem inMatrix_inObject {t : TypeDesc} (h : t.inMatrix) : t.inObject := by
  simp only [inObject, inMatrix, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h ⊢
  simp_all
/-- A scalar is not an `mdspan`. -/
theorem scalar_not_mdspan {t : TypeDesc} (h : t.scalar) : ¬ t.is_mdspan := by
  simp only [scalar, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp_all
/-- The `scalar` concept and every argument concept are mutually exclusive. -/
theorem scalar_not_inObject {t : TypeDesc} (h : t.scalar) : ¬ t.inObject := by
  simp only [scalar, inObject, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h ⊢
  simp_all
/-- A scalar is not an execution policy. -/
theorem scalar_not_execution_policy {t : TypeDesc} (h : t.scalar) : ¬ t.is_execution_policy := by
  simp only [scalar, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp_all

end TypeDesc

/-- [linalg.helpers.concepts]/2: a transformation `f` of the store does not
modify the elements of the view `v` if every element of `v` is unchanged. -/
def DoesNotModify (f : Store α → Store α) (v : View α) : Prop :=
  ∀ σ idx, v.InDomain idx → f σ (v.offset idx) = σ (v.offset idx)

/-- [linalg.helpers.concepts]/3: two `mdspan` parameters overlap if some element
of one is some element of the other. -/
def Overlap (v w : View α) : Prop :=
  ∃ i j, v.InDomain i ∧ w.InDomain j ∧ v.offset i = w.offset j

theorem Overlap.symm {v w : View α} (h : Overlap v w) : Overlap w v :=
  let ⟨i, j, hi, hj, h⟩ := h
  ⟨j, i, hj, hi, h.symm⟩

/-- A view whose first extent is empty has an empty domain and overlaps nothing. -/
theorem not_overlap_of_extent_zero {v : View α} (hrank : 0 < v.rank) (h : v.extent 0 = 0)
    (w : View α) : ¬ Overlap v w := by
  rintro ⟨i, j, hi, -, -⟩
  have hi' := (Extents.inDomain_iff v.extents i).1 hi
  have h0 : nth i 0 < v.extent 0 := hi'.2 0 hrank
  rw [h] at h0
  exact absurd h0 (Nat.not_lt_zero _)

/-- [linalg.helpers.concepts]/3: unless explicitly permitted, every `out`/`inout`
parameter of a function must not overlap any other `mdspan` parameter. -/
def NonOverlapRule (outputs others : List (View α)) : Prop :=
  ∀ o ∈ outputs, ∀ p ∈ others, ¬ Overlap o p

/-- The identity transformation modifies nothing ([linalg.helpers.concepts]/2). -/
theorem id_doesNotModify (v : View α) : DoesNotModify (fun σ : Store α => σ) v := fun _ _ _ => rfl

/-! ### [linalg.helpers.mandates] Mandates -/

/-- `compatible-static-extents<MDS1, MDS2>(r1, r2)` ([linalg.helpers.mandates]):
true if either static extent is `dynamic_extent` (`none`) or they are equal. -/
def compatibleStaticExtents (s1 s2 : Option Nat) : Bool :=
  s1.isNone || s2.isNone || s1 == s2

theorem compatibleStaticExtents_symm (s1 s2 : Option Nat) :
    compatibleStaticExtents s1 s2 = compatibleStaticExtents s2 s1 := by
  unfold compatibleStaticExtents
  cases s1 <;> cases s2 <;> simp [Bool.beq_comm]

theorem compatibleStaticExtents_eq_false_iff (s1 s2 : Option Nat) :
    compatibleStaticExtents s1 s2 = false ↔ ∃ a b, s1 = some a ∧ s2 = some b ∧ a ≠ b := by
  unfold compatibleStaticExtents
  cases s1 <;> cases s2 <;> simp

/-- `compatible-static-extents<InOutObj1, InOutObj2>(r, r)` for two views. -/
def View.compatible (v w : View α) (r1 r2 : Nat) : Bool :=
  compatibleStaticExtents (v.staticExtent r1) (w.staticExtent r2)

/-- The runtime extents of `v` agree with its static extents ([mdspan.extents]:
a static extent is also the runtime extent). -/
def View.StaticConsistent (v : View α) : Prop :=
  ∀ r (n : Nat), v.staticExtent r = some n → v.extent r = n

namespace View

/-- `possibly-addable<In1, In2, Out>()` for three vectors
([linalg.helpers.mandates]). -/
def possiblyAddableVec (x y z : View α) : Bool :=
  z.compatible x 0 0 && z.compatible y 0 0 && x.compatible y 0 0

/-- `possibly-addable<In1, In2, Out>()` for three matrices. -/
def possiblyAddableMat (x y z : View α) : Bool :=
  z.compatible x 0 0 && z.compatible x 1 1 && z.compatible y 0 0 && z.compatible y 1 1 &&
    x.compatible y 0 0 && x.compatible y 1 1

/-- `possibly-multipliable<InMat, InVec, OutVec>()`. -/
def possiblyMultipliableMatVec (A x y : View α) : Bool :=
  y.compatible A 0 0 && A.compatible x 1 0

/-- `possibly-multipliable<InVec, InMat, OutVec>()`. -/
def possiblyMultipliableVecMat (x A y : View α) : Bool :=
  y.compatible A 0 1 && A.compatible x 0 0

/-- `possibly-multipliable<InMat1, InMat2, OutMat>()`. -/
def possiblyMultipliableMatMat (A B C : View α) : Bool :=
  C.compatible A 0 0 && C.compatible B 1 1 && A.compatible B 1 0

end View

/-- Two booleans are equal if each implies the other. -/
theorem Bool.eq_of_imp_imp {a b : Bool} (h1 : a = true → b = true) (h2 : b = true → a = true) :
    a = b := by
  cases a <;> cases b <;> simp_all

/-! ### [linalg.helpers.precond] Preconditions -/

namespace View

/-- `addable(in1, in2, out)` for vectors ([linalg.helpers.precond]). -/
def addableVec (x y z : View α) : Bool :=
  (z.extent 0 == x.extent 0) && (z.extent 0 == y.extent 0)

/-- `addable(in1, in2, out)` for matrices. -/
def addableMat (x y z : View α) : Bool :=
  (z.extent 0 == x.extent 0) && (z.extent 1 == x.extent 1) &&
    (z.extent 0 == y.extent 0) && (z.extent 1 == y.extent 1)

/-- `multipliable(in_mat, in_vec, out_vec)`. -/
def multipliableMatVec (A x y : View α) : Bool :=
  (y.extent 0 == A.extent 0) && (A.extent 1 == x.extent 0)

/-- `multipliable(in_vec, in_mat, out_vec)`. -/
def multipliableVecMat (x A y : View α) : Bool :=
  (y.extent 0 == A.extent 1) && (A.extent 0 == x.extent 0)

/-- `multipliable(in_mat1, in_mat2, out_mat)`. -/
def multipliableMatMat (A B C : View α) : Bool :=
  (C.extent 0 == A.extent 0) && (C.extent 1 == B.extent 1) && (A.extent 1 == B.extent 0)

/-- The runtime precondition `addable` is symmetric in the two inputs. -/
theorem addableVec_comm (x y z : View α) : View.addableVec x y z = View.addableVec y x z := by
  unfold addableVec
  exact Bool.and_comm _ _

theorem addableMat_comm (x y z : View α) : View.addableMat x y z = View.addableMat y x z := by
  apply Bool.eq_of_imp_imp
  · intro h
    simp only [addableMat, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨⟨⟨h3, h4⟩, h1⟩, h2⟩
  · intro h
    simp only [addableMat, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact ⟨⟨⟨h3, h4⟩, h1⟩, h2⟩

/-- If the three extents agree, the vectors are addable. -/
theorem addableVec_of_eq {x y z : View α} (h1 : z.extent 0 = x.extent 0)
    (h2 : z.extent 0 = y.extent 0) : View.addableVec x y z := by
  simp only [addableVec, beq_iff_eq, Bool.and_eq_true]
  exact ⟨h1, h2⟩

/-- If the mandate `possibly-addable` fails, no runtime extents consistent with
the static extents can make the vectors addable: the mandate catches a
certain mismatch ([linalg.helpers.mandates]). -/
theorem not_addableVec_of_not_possiblyAddable {x y z : View α}
    (hz : z.StaticConsistent) (hx : x.StaticConsistent) (hy : y.StaticConsistent)
    (h : ¬ View.possiblyAddableVec x y z) : ¬ View.addableVec x y z := by
  have mk (v w : View α) (hv : v.StaticConsistent) (hw : w.StaticConsistent)
      (hc : v.compatible w 0 0 = false) : v.extent 0 ≠ w.extent 0 := by
    simp only [View.compatible] at hc
    obtain ⟨a, b, ha, hb, hab⟩ := (compatibleStaticExtents_eq_false_iff _ _).1 hc
    have h1' := hv 0 a ha
    have h2' := hw 0 b hb
    simp only [h1', h2']
    exact hab
  simp only [possiblyAddableVec, Bool.and_eq_true] at h
  by_cases h1 : z.compatible x 0 0 = true
  · by_cases h2 : z.compatible y 0 0 = true
    · by_cases h3 : x.compatible y 0 0 = true
      · simp only [h1, h2, h3, Bool.and_true, Bool.true_and, true_and] at h; exact absurd trivial h
      · intro hadd
        have hne := mk x y hx hy (by simpa using h3)
        simp only [addableVec, beq_iff_eq, Bool.and_eq_true] at hadd
        omega
    · intro hadd
      have hne := mk z y hz hy (by simpa using h2)
      simp only [addableVec, beq_iff_eq, Bool.and_eq_true] at hadd
      omega
  · intro hadd
    have hne := mk z x hz hx (by simpa using h1)
    simp only [addableVec, beq_iff_eq, Bool.and_eq_true] at hadd
    omega

end View

end CppStd.Numerics.Part06
