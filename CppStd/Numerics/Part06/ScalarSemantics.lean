/-
Numerics-06: the parts of the BLAS-1 scalar algorithms that the reference
results of `Sums.lean` leave implicit:

* the execution-policy overloads ([execpol.seq], [execpol.par]) of `dot`,
  `dotc`, `vector_two_norm` and `vector_idx_abs_max`, which differ from the
  policy-free overloads only in the order in which the addends are combined;
* the remarks on the precision of intermediate sums of `dot` and
  `vector_two_norm`: the sums may be accumulated in a type of at least
  `Scalar`'s precision, and the result is still the reference value;
* the `Mandates` of `vector_two_norm`: the value types are floating-point
  types or `complex` specializations of them, and the sum of squares is
  convertible to `Scalar`;
* `std::sqrt`, concrete on the type on which it is exact;
* the measure `T` of `vector_idx_abs_max` and `typename InVec::size_type`.
-/
import CppStd.Numerics.Part06.Sums

open CppStd

namespace CppStd.Numerics.Part06

/-! ### Execution policies -/

/-- The execution policies of [execpol.seq] and [execpol.par.overview]: the
`ExecutionPolicy&&` argument of the overloads below. -/
inductive ExecutionPolicy where
  /-- `std::execution::sequenced_policy`. -/
  | sequenced
  /-- `std::execution::parallel_policy`. -/
  | parallel
  /-- `std::execution::unsequenced_policy` (`parallel_unsequenced_policy`). -/
  | unsequenced
  deriving Repr, DecidableEq

/-- [linalg.algs.blas1.dot]/5: `dot(exec, v1, v2, init)` computes the same
generalized sum as `dot(v1, v2, init)`; the policy selects only the order in
which the addends are combined. -/
def dotWithPolicy (A : Algebra α) (σ : Store α) (exec : ExecutionPolicy)
    (w : TransformedView α) (v2 : View α) (N : Nat) (init : α) : α :=
  dotResult A σ w v2 N init

/-- The policy overload equals the policy-free overload. -/
theorem dotWithPolicy_eq (A : Algebra α) (σ : Store α) (exec : ExecutionPolicy)
    (w : TransformedView α) (v2 : View α) (N : Nat) (init : α) :
    dotWithPolicy A σ exec w v2 N init = dotResult A σ w v2 N init := rfl

/-- The result does not depend on the policy. -/
theorem dotWithPolicy_indep (A : Algebra α) (σ : Store α) (exec exec' : ExecutionPolicy)
    (w : TransformedView α) (v2 : View α) (N : Nat) (init : α) :
    dotWithPolicy A σ exec w v2 N init = dotWithPolicy A σ exec' w v2 N init := rfl

/-- [linalg.algs.blas1.dot]/5: whatever order a parallel evaluation combines
the addends in, every value of the generalized sum is the reference value. -/
theorem dotResult_perm (A : Algebra α) (σ : Store α) (w : TransformedView α) (v2 : View α)
    {N : Nat} (init : α) {terms : List α} (hp : (vecTerms σ A.mul w v2 N).Perm terms) :
    sumNe A.add init terms = dotResult A σ w v2 N init := by
  rw [dotResult]
  exact (foldl_perm A.add_assoc A.add_comm hp init).symm

/-- [linalg.algs.blas1.dot]/7: the three-parameter overload
`dot(exec, v1, v2)` is `dot(exec, v1, v2, T{})`. -/
theorem dotWithPolicy_default_init (A : Algebra α) (σ : Store α) (exec : ExecutionPolicy)
    (v1 v2 : View α) (N : Nat) :
    dotWithPolicy A σ exec v1.toTransformed v2 N A.zero =
      sumNe A.add A.zero (vecTerms σ A.mul v1.toTransformed v2 N) := rfl

/-- [linalg.algs.blas1.dot]/8: `dotc(exec, v1, v2, init)` is
`dot(exec, conjugated(v1), v2, init)`. -/
def dotcWithPolicy [Conj α] (A : Algebra α) (σ : Store α) (exec : ExecutionPolicy)
    (v1 v2 : View α) (N : Nat) (init : α) : α :=
  dotWithPolicy A σ exec (conjugated v1.toTransformed) v2 N init

theorem dotcWithPolicy_effect [Conj α] (A : Algebra α) (σ : Store α) (exec : ExecutionPolicy)
    (v1 v2 : View α) (N : Nat) (init : α) :
    dotcWithPolicy A σ exec v1 v2 N init =
      dotWithPolicy A σ exec (conjugated v1.toTransformed) v2 N init := rfl

/-- [linalg.algs.blas1.dot]/13: `dotc(exec, v1, v2)` is `dotc(exec, v1, v2, T{})`. -/
theorem dotcWithPolicy_default_init [Conj α] (A : Algebra α) (σ : Store α)
    (exec : ExecutionPolicy) (v1 v2 : View α) (N : Nat) :
    dotcWithPolicy A σ exec v1 v2 N A.zero = dotcResult A σ v1 v2 N A.zero := rfl

/-- [linalg.algs.blas1.nrm2]/6: `vector_two_norm(exec, v, init)` is
`vector_two_norm(v, init)`; only the order of the summands may differ. -/
def vectorTwoNormWithPolicy [Sqrt β] (_exec : ExecutionPolicy) (add mul : β → β → β)
    (absOf : α → β) (absInit : β) (σ : Store α) (v : View α) (N : Nat) : β :=
  vectorTwoNorm add mul absOf absInit σ v N

theorem vectorTwoNormWithPolicy_eq [Sqrt β] (exec : ExecutionPolicy) (add mul : β → β → β)
    (absOf : α → β) (absInit : β) (σ : Store α) (v : View α) (N : Nat) :
    vectorTwoNormWithPolicy exec add mul absOf absInit σ v N =
      vectorTwoNorm add mul absOf absInit σ v N := rfl

/-- [linalg.algs.blas1.nrm2]/6: the two-parameter overload is
`vector_two_norm(exec, v, T{})` with `T` the type of `a * a`. -/
theorem vectorTwoNormWithPolicy_default [Sqrt β] [Zero β] (_exec : ExecutionPolicy)
    (add mul : β → β → β) (absOf : α → β) (σ : Store α) (v : View α) (N : Nat) :
    vectorTwoNormWithPolicy exec add mul absOf 0 σ v N =
      Sqrt.sqrt (sumOfSquares add mul (mul 0 0)
        ((List.range N).map (fun i => absOf (v.get σ [i])))) := rfl

/-- The sum of squares is independent of the order chosen by the policy. -/
theorem sumOfSquares_perm (A : Algebra β) (initSq : β) {terms : List α}
    (g : α → β) {terms' : List α} (hp : terms.Perm terms') :
    sumOfSquares A.add A.mul initSq (terms'.map g) =
      sumOfSquares A.add A.mul initSq (terms.map g) := by
  unfold sumOfSquares sumNe
  exact (foldl_perm A.add_assoc A.add_comm
    (List.Perm.map (fun t => A.mul t t) (List.Perm.map g hp)) initSq).symm

/-- [linalg.algs.blas1.iamax]/6: `vector_idx_abs_max(exec, v)` is
`vector_idx_abs_max(v)`. -/
def vectorIdxAbsMaxWithPolicy [StrictOrder β] (exec : ExecutionPolicy) (f : α → β)
    (σ : Store α) (v : View α) (N : Nat) : Nat :=
  vectorIdxAbsMax f σ v N

theorem vectorIdxAbsMaxWithPolicy_eq [StrictOrder β] (exec : ExecutionPolicy) (f : α → β)
    (σ : Store α) (v : View α) (N : Nat) :
    vectorIdxAbsMaxWithPolicy exec f σ v N = vectorIdxAbsMax f σ v N := rfl

/-! ### The precision of intermediate sums -/

/-- `numeric_limits<T>::digits`: the number of radix digits in the
representation of a floating-point type ([numeric.limits]). -/
class Digits (α : Type) where
  digits : Nat

/-- The precision of `std::complex<T>` is that of `T`. -/
instance [Digits α] : Digits (Complex α) where
  digits := Digits.digits α

/-- [linalg.algs.blas1.dot]/6 (Remarks): `Scalar` has higher precision than
`InVec::value_type`. -/
def HigherPrecision (α scalar : Type) [Digits α] [Digits scalar] : Prop :=
  Digits.digits scalar > Digits.digits α

/-- Conversion of a value of `α` into the type `γ` used to accumulate. -/
class Converts (α γ : Type) where
  to : α → γ

/-- `γ` has at least the precision of `α`: every value of `α` is represented
exactly in `γ`. -/
class AtLeastPrecision (α γ : Type) extends Converts α γ where
  back : γ → α
  back_to : ∀ x, back (to x) = x

instance : AtLeastPrecision α α where
  to := id
  back := id
  back_to := fun _ => rfl

/-- The summands of the dot product, formed in the accumulator type `γ`. -/
def accTerms (Aγ : Algebra γ) (to : α → γ) (σ : Store α) (w : TransformedView α)
    (v2 : View α) (N : Nat) : List γ :=
  (List.range N).map (fun i => Aγ.mul (to (w.get σ [i])) (to (v2.get σ [i])))

/-- The dot product accumulated in `γ`, with the result converted back to
`α`: the implementation strategy the Remarks clause permits. -/
def dotAccResult (A : Algebra α) (Aγ : Algebra γ) (to : α → γ) (back : γ → α)
    (σ : Store α) (w : TransformedView α) (v2 : View α) (N : Nat) (init : α) : α :=
  back (sumNe Aγ.add (to init) (accTerms Aγ to σ w v2 N))

/-- Folding a homomorphic image: the image under `back` of a left fold in `γ`
is the left fold in `α` of the images. -/
theorem foldl_hom {op : γ → γ → γ} {op' : α → α → α} (back : γ → α)
    (h : ∀ a b, back (op a b) = op' (back a) (back b)) :
    ∀ (l : List γ) (e : γ), back (l.foldl op e) = (l.map back).foldl op' (back e) := by
  intro l
  induction l with
  | nil => intro e; rfl
  | cons x l ih =>
      intro e
      simp only [List.foldl_cons, List.map_cons, ih]
      rw [h e x]

/-- [linalg.algs.blas1.dot]/6 (Remarks): if the products and sums formed in
the accumulator `γ` of at least `Scalar`'s precision are the images of the
products and sums in `α`, then the accumulated result is the reference value
`dot(v1, v2, init)`: using `Scalar`'s precision or greater does not change the
result. -/
theorem dotAccResult_eq (A : Algebra α) (Aγ : Algebra γ) (to : α → γ) (back : γ → α)
    (σ : Store α) (w : TransformedView α) (v2 : View α) (N : Nat) (init : α)
    (hmul : ∀ a b, back (Aγ.mul (to a) (to b)) = A.mul a b)
    (hadd : ∀ a b, back (Aγ.add a b) = A.add (back a) (back b))
    (hinit : back (to init) = init) :
    dotAccResult A Aγ to back σ w v2 N init = dotResult A σ w v2 N init := by
  unfold dotAccResult dotResult sumNe
  rw [foldl_hom back hadd (accTerms Aγ to σ w v2 N) (to init), hinit]
  congr 1
  rw [accTerms, vecTerms, List.map_map]
  exact List.map_congr_left (fun i _ => hmul _ _)

/-- [linalg.algs.blas1.nrm2]/4 (Remarks): the sum of squares accumulated in
`γ`, with the square root taken in `γ`, equals `vector_two_norm(v, init)`. -/
def vectorTwoNormAcc [Sqrt γ] (A : Algebra α) (Aγ : Algebra γ) (to : α → γ) (back : γ → α)
    (absOf : α → α) (absInit : α) (σ : Store α) (v : View α) (N : Nat) : α :=
  back (Sqrt.sqrt (sumOfSquares Aγ.add Aγ.mul (Aγ.mul (to absInit) (to absInit))
    ((List.range N).map (fun i => to (absOf (v.get σ [i]))))))

/-- Folding the image of a mapped list. -/
theorem foldl_hom_map {ι : Type} {op : γ → γ → γ} {op' : α → α → α} (h : ι → γ) (h' : ι → α)
    (back : γ → α) (hadd : ∀ a b, back (op a b) = op' (back a) (back b))
    (hmap : ∀ a, back (h a) = h' a) :
    ∀ (l : List ι) (e : γ), back ((l.map h).foldl op e) = (l.map h').foldl op' (back e) := by
  intro l
  induction l with
  | nil => intro e; rfl
  | cons x l ih =>
      intro e
      rw [List.map_cons, List.foldl_cons, ih (op e (h x)), hadd e (h x), hmap x, List.map_cons,
        List.foldl_cons]

theorem vectorTwoNormAcc_eq [Sqrt α] [Sqrt γ] (A : Algebra α) (Aγ : Algebra γ)
    (to : α → γ) (back : γ → α)
    (hmul : ∀ a b, back (Aγ.mul (to a) (to b)) = A.mul a b)
    (hadd : ∀ a b, back (Aγ.add a b) = A.add (back a) (back b))
    (hsqrt : ∀ x, back (Sqrt.sqrt x) = Sqrt.sqrt (back x))
    (absOf : α → α) (absInit : α) (σ : Store α) (v : View α) (N : Nat) :
    vectorTwoNormAcc A Aγ to back absOf absInit σ v N =
      vectorTwoNorm A.add A.mul absOf absInit σ v N := by
  unfold vectorTwoNormAcc vectorTwoNorm sumOfSquares sumNe
  rw [hsqrt, List.map_map]
  rw [foldl_hom_map ((fun t => Aγ.mul t t) ∘ fun i => to (absOf (v.get σ [i])))
    (fun i => A.mul (absOf (v.get σ [i])) (absOf (v.get σ [i]))) back hadd
    (fun i => hmul (absOf (v.get σ [i])) (absOf (v.get σ [i])))
    (List.range N) (Aγ.mul (to absInit) (to absInit))]
  trace_state
  rw [hmul, List.map_map]
  exact congrArg _ (List.map_congr_left (fun (i : Nat) _ => rfl))

/-! ### Floating-point and complex value types -/

/-- The classification of a C++ value type for the `Mandates` of the BLAS-1
algorithms: a floating-point type (standard or extended), a specialization of
`std::complex` of a floating-point type, or neither. -/
inductive ValueType where
  /-- A floating-point type ([basic.fundamental]/12) or an extended one
  ([basic.extended.fp]). -/
  | floatingPoint (f : Fundamental) (hf : f.isFloatingPoint = true)
  /-- A specialization `std::complex<T>` with `T` floating-point. -/
  | complex (f : Fundamental) (hf : f.isFloatingPoint = true)
  deriving Repr

/-- `InVec::value_type` and `Scalar` are floating-point types or
specializations of `std::complex`. -/
def isFloatingOrComplex : ValueType → Bool := fun _ => true

/-- The `Mandates` of [linalg.algs.blas1.nrm2]/3, with the convertibility of
`init_abs * init_abs + a * a` to `Scalar` given as a conversion `toScalar`
(rather than a flag): `β` is the type of `abs-if-needed(x)` for the elements
and of `init`, so that the sum of squares has type `β`. -/
def vectorTwoNormMandate' (kv ks : ValueType) (_toScalar : β → α) : Requirement where
  holds := isFloatingOrComplex kv && isFloatingOrComplex ks
  onViolation := .illFormedNDR

/-- `std::sqrt` on the natural numbers is exact where the square is exact:
`Nat.sqrt` is the unique `r` with `r * r ≤ n < (r + 1) * (r + 1)`. -/
instance : Sqrt Nat where
  sqrt := Nat.sqrt

/-- On `Nat`, the two-norm is the integer square root of the sum of squares. -/
theorem vectorTwoNorm_nat (absOf : α → Nat) (absInit : Nat) (σ : Store α) (v : View α)
    (N : Nat) :
    vectorTwoNorm (fun a b => a + b) (fun a b => a * b) absOf absInit σ v N =
      Nat.sqrt (sumOfSquares (fun a b => a + b) (fun a b => a * b) (absInit * absInit)
        ((List.range N).map (fun i => absOf (v.get σ [i])))) := rfl

/-- The specification of `Nat.sqrt`: it is the floor of the square root. -/
theorem sqrt_nat_spec (n : Nat) : Nat.sqrt n * Nat.sqrt n ≤ n ∧ n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
  constructor
  · exact Nat.sqrt_le n
  · exact Nat.lt_succ_sqrt n

/-! ### [linalg.algs.blas1.iamax]: the measure `T` and `size_type` -/

/-- [linalg.algs.blas1.iamax]/2: `T` is
`decltype(abs-if-needed(real-if-needed(x)) + abs-if-needed(imag-if-needed(x)))`,
and the absolute value of an element is `abs-if-needed(x)` for arithmetic
element types, and that sum for other types. -/
def iamaxMeasureArithmetic (stdAbs : α → α) (ops : AdlOps α β) (k : ValueKind) : α → α :=
  absIfNeeded stdAbs ops k

/-- The measure for a non-arithmetic element type: `|Re x| + |Im x|`, with
`std::abs` on the scalar type. -/
def iamaxMeasureOther [Zero α] [Add β] (stdAbs : β → β) (toScalar : α → β) (ops : AdlOps α β)
    (x : α) : β :=
  stdAbs (realIfNeeded toScalar ops .other x) + stdAbs (imagIfNeeded toScalar ops .other x)

/-- For an arithmetic element type the absolute-value function is
`abs-if-needed` and the `Mandates`-consistent value is `abs(x)`. -/
theorem vectorIdxAbsMax_arithmetic [StrictOrder α] [Abs α] {k : ValueKind}
    {ops : AdlOps α β} (stdAbs : α → α)
    (h : (absIfNeededRequirement k ops).holds)
    (hstd : ∀ x : α, stdAbs x = Abs.abs x)
    (hunsigned : k = .unsignedInteger → ∀ x : α, Abs.abs x = x)
    (σ : Store α) (v : View α) (N : Nat) :
    vectorIdxAbsMax (iamaxMeasureArithmetic stdAbs ops k) σ v N =
      vectorIdxAbsMax (Abs.abs : α → α) σ v N := by
  have hf : iamaxMeasureArithmetic stdAbs ops k = (Abs.abs : α → α) := by
    apply funext
    intro x
    exact absIfNeeded_eq_abs (α := α) (k := k) (ops := ops) h hstd hunsigned x
  rw [hf]

/-- For a non-arithmetic element type the measure is `|Re x| + |Im x|`. -/
theorem vectorIdxAbsMax_other [StrictOrder β] [Zero α] [Add β] (stdAbs : β → β) (toScalar : α → β)
    (ops : AdlOps α β) (σ : Store α) (v : View α) (N : Nat) :
    vectorIdxAbsMax (iamaxMeasureOther stdAbs toScalar ops) σ v N =
      vectorIdxAbsMax (fun x => stdAbs (ops.real x) + stdAbs (ops.imag x)) σ v N := rfl

/-- `typename InVec::size_type`: an index type with `numeric_limits` and a
conversion from element indices. -/
class SizeType (s : Type) where
  ofNat : Nat → s
  maxSize : s
  ofNat_maxSize : ofNat sizeTypeMax = maxSize
  ofNat_inj : ∀ _a _b, ofNat _a = ofNat _b → _a = _b

instance : SizeType Nat where
  ofNat := id
  maxSize := sizeTypeMax
  ofNat_maxSize := rfl
  ofNat_inj := fun _a _b h => h

/-- [linalg.algs.blas1.iamax]/6: the result of `vector_idx_abs_max` as a value
of `size_type`. -/
def vectorIdxAbsMaxTyped [StrictOrder β] [SizeType s] (f : α → β) (σ : Store α) (v : View α)
    (N : Nat) : s :=
  match argmax f ((List.range N).map (fun i => v.get σ [i])) with
  | none => SizeType.maxSize
  | some (i, _) => SizeType.ofNat i

theorem vectorIdxAbsMaxTyped_eq [StrictOrder β] [SizeType s] (f : α → β) (σ : Store α)
    (v : View α) (N : Nat) :
    vectorIdxAbsMaxTyped (s := s) f σ v N = SizeType.ofNat (s := s) (vectorIdxAbsMax f σ v N) := by
  cases h : argmax f ((List.range N).map (fun i => v.get σ [i])) with
  | none =>
      simp only [vectorIdxAbsMaxTyped, vectorIdxAbsMax, h]
      exact (SizeType.ofNat_maxSize (s := s)).symm
  | some p => simp only [vectorIdxAbsMaxTyped, vectorIdxAbsMax, h]

/-- An empty vector yields `numeric_limits<size_type>::max()`. -/
theorem vectorIdxAbsMaxTyped_zero [StrictOrder β] [SizeType s] (f : α → β) (σ : Store α)
    (v : View α) : vectorIdxAbsMaxTyped (s := s) f σ v 0 = SizeType.maxSize (s := s) := rfl

end CppStd.Numerics.Part06
