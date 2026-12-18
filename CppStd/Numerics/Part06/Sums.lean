/-
Numerics-06: the BLAS 1 algorithms that compute a scalar from the elements
([linalg.algs.blas1.dot], [linalg.algs.blas1.nrm2], [linalg.algs.blas1.asum],
[linalg.algs.blas1.iamax] and the matrix norms).  Results are described with
the generalized sums of `Reqs.lean`.
-/
import CppStd.Numerics.Part06.Algs
import CppStd.Numerics.Part06.Reqs

open CppStd

namespace CppStd.Numerics.Part06

/-! ### A strict order for `argmax` -/

/-- A strict linear order, as needed for "the index of the first element of
largest value". -/
class StrictOrder (β : Type) extends LT β where
  de : (x y : β) → Decidable (x < y)
  irrefl : ∀ x : β, ¬ x < x
  trans : ∀ x y z : β, x < y → y < z → x < z
  trichotomy : ∀ x y : β, x < y ∨ x = y ∨ y < x

instance : StrictOrder Nat where
  de := fun x y => Nat.decLt x y
  irrefl := Nat.lt_irrefl
  trans := fun _ _ _ h1 h2 => Nat.lt_trans h1 h2
  trichotomy := Nat.lt_trichotomy

instance : StrictOrder Int where
  de := fun x y => Int.decLt x y
  irrefl := Int.lt_irrefl
  trans := fun _ _ _ h1 h2 => Int.lt_trans h1 h2
  trichotomy := Int.lt_trichotomy

instance (priority := default) [StrictOrder β] : DecidableLT β := fun _ _ => StrictOrder.de _ _

/-- The index and the element of the first maximum of `l` under `f`; `none`
for `[]`. -/
def argmax (f : α → β) [StrictOrder β] : List α → Option (Nat × α)
  | [] => none
  | a :: l =>
    match argmax f l with
    | none => some (0, a)
    | some (i, b) => if f a < f b then some (i + 1, b) else some (0, a)

theorem argmax_cons_ne_none (f : α → β) [StrictOrder β] (a : α) (l : List α) :
    argmax f (a :: l) ≠ none := by
  simp only [argmax]
  split
  · simp
  · split <;> simp

theorem eq_nil_of_argmax_eq_none (f : α → β) [StrictOrder β] {l : List α} (h : argmax f l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => exact absurd h (argmax_cons_ne_none f a l)

/-- [linalg.algs.blas1.iamax]/4: `argmax f l = some (i, b)` means `i` is an
index of `l`, `b` is the element at `i`, no element of `l` has a larger value
than `b`, and every element before `i` has a strictly smaller value. -/
theorem argmax_spec [StrictOrder β] (f : α → β) :
    ∀ (l : List α) (i : Nat) (b : α), argmax f l = some (i, b) →
      i < l.length ∧ l[i]? = some b ∧
      (∀ (j : Nat) (x : α), l[j]? = some x → ¬ f b < f x) ∧
      (∀ (j : Nat) (x : α), j < i → l[j]? = some x → f x < f b) := by
  intro l
  induction l with
  | nil => intro i b h; simp [argmax] at h
  | cons a l ih =>
    intro i b h
    rw [argmax] at h
    cases h' : argmax f l with
    | none =>
      have hl : l = [] := eq_nil_of_argmax_eq_none f h'
      subst hl
      rw [h'] at h
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      refine ⟨Nat.succ_pos _, List.getElem?_cons_zero, ?_, ?_⟩
      · intro j x hj
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          obtain ⟨rfl⟩ := hj.symm; exact StrictOrder.irrefl _
        | succ j => simp at hj
      · intro j x hj _; exact absurd hj (Nat.not_lt_zero _)
    | some p =>
      obtain ⟨i', b'⟩ := p
      obtain ⟨hlen, hget, hmax, hfirst⟩ := ih i' b' h'
      rw [h'] at h
      dsimp only at h
      by_cases hlt : f a < f b'
      · rw [if_pos hlt] at h
        obtain ⟨rfl, rfl⟩ := Option.some.inj h
        have hb : (a :: l)[i' + 1]? = some b := by
          rw [List.getElem?_cons_succ]; exact hget
        refine ⟨Nat.succ_lt_succ hlen, hb, ?_, ?_⟩
        · intro j x hj
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
            obtain ⟨rfl⟩ := hj.symm
            exact fun hcon => StrictOrder.irrefl _ (StrictOrder.trans _ _ _ hlt hcon)
          | succ j => rw [List.getElem?_cons_succ] at hj; exact hmax j x hj
        · intro j x hj hx
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
            obtain ⟨rfl⟩ := hx.symm; exact hlt
          | succ j =>
            rw [List.getElem?_cons_succ] at hx
            exact hfirst j x (Nat.lt_of_succ_lt_succ hj) hx
      · rw [if_neg hlt] at h
        obtain ⟨rfl, rfl⟩ := Option.some.inj h
        refine ⟨Nat.succ_pos _, List.getElem?_cons_zero, ?_, ?_⟩
        · intro j x hj
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
            obtain ⟨rfl⟩ := hj.symm; exact StrictOrder.irrefl _
          | succ j =>
            rw [List.getElem?_cons_succ] at hj
            intro hcon
            rcases StrictOrder.trichotomy (f a) (f b') with h1 | h1 | h1
            · exact absurd h1 hlt
            · exact hmax j x hj (h1 ▸ hcon)
            · exact hmax j x hj (StrictOrder.trans _ _ _ h1 hcon)
        · intro j x hj _; exact absurd hj (Nat.not_lt_zero _)

/-! ### [linalg.algs.blas1.dot] Dot product of two vectors -/

/-- [linalg.algs.blas1.dot]/3 (`Mandates`):
`compatible-static-extents<InVec1, InVec2>(0, 0)` is `true`. -/
def dotMandate (v1 v2 : View α) : Requirement where
  holds := v1.compatible v2 0 0
  onViolation := .illFormed

/-- [linalg.algs.blas1.dot]/4 (`Expects`): `v1.extent(0)` equals `v2.extent(0)`. -/
def dotPrecondition (v1 v2 : View α) : Expectation where
  holds := v1.extent 0 = v2.extent 0

/-- The products `w[i] * v2[i]` for `i < N`, where `w` is the (possibly
conjugated) first vector. -/
def vecTerms (σ : Store α) (mul : α → α → α) (w : TransformedView α) (v2 : View α) (N : Nat) :
    List α :=
  (List.range N).map (fun i => mul (w.get σ [i]) (v2.get σ [i]))

/-- [linalg.algs.blas1.dot]/6 (`Returns`): `init` if `N` is zero, otherwise
`GENERALIZED_SUM(plus<>(), init, v1[0]*v2[0], …, v1[N-1]*v2[N-1])`; the
reference value is the left fold of the addends. -/
def dotResult (A : Algebra α) (σ : Store α) (w : TransformedView α) (v2 : View α) (N : Nat)
    (init : α) : α :=
  sumNe A.add init (vecTerms σ A.mul w v2 N)

/-- [linalg.algs.blas1.dot]/2 (Remarks): the precision of `Scalar`; not
formalized beyond the result type. -/

theorem dot_terms_nil (σ : Store α) (mul : α → α → α) (w : TransformedView α) (v2 : View α) :
    vecTerms σ mul w v2 0 = [] := rfl

/-- The result is a value of the generalized sum. -/
theorem dotResult_GSum (A : Algebra α) (σ : Store α) (w : TransformedView α) (v2 : View α)
    (N : Nat) (init : α) :
    GSum A.add init (vecTerms σ A.mul w v2 N) (dotResult A σ w v2 N init) :=
  sumNe_GNC A.add_assoc init _

/-- `N` zero: the result is `init`. -/
theorem dotResult_zero (A : Algebra α) (σ : Store α) (w : TransformedView α) (v2 : View α)
    (init : α) : dotResult A σ w v2 0 init = init := rfl

/-- Any value of the generalized sum equals the reference value. -/
theorem dotResult_unique (A : Algebra α) (σ : Store α) (w : TransformedView α) (v2 : View α)
    {N : Nat} {init r : α} (h : GSum A.add init (vecTerms σ A.mul w v2 N) r) :
    r = dotResult A σ w v2 N init :=
  GNC_eq_sumNe A h init _ rfl

/-- The two-parameter `dot(v1, v2)` computes `dot(v1, v2, T{})`. -/
theorem dot_default_init (A : Algebra α) (σ : Store α) (v1 v2 : View α) (N : Nat) :
    dotResult A σ v1.toTransformed v2 N A.zero = sumNe A.add A.zero (vecTerms σ A.mul v1.toTransformed v2 N) :=
  rfl

/-- [linalg.algs.blas1.dot]/8 (`Effects`): `dotc(v1, v2, init)` is
`dot(conjugated(v1), v2, init)`: the products are `conj(v1[i]) * v2[i]`. -/
theorem dotc_terms [Conj α] (σ : Store α) (mul : α → α → α) (v1 v2 : View α) (N : Nat) :
    vecTerms σ mul (conjugated v1.toTransformed) v2 N =
      (List.range N).map (fun i => mul (Conj.conj (v1.get σ [i])) (v2.get σ [i])) := by
  rw [vecTerms]
  exact List.map_congr_left (fun i _ => congrArg (mul · _) (conjugated_get σ _ _))

/-- The conjugated dot product with explicit result type. -/
def dotcResult [Conj α] (A : Algebra α) (σ : Store α) (v1 v2 : View α) (N : Nat) (init : α) : α :=
  dotResult A σ (conjugated v1.toTransformed) v2 N init

theorem dotcResult_GSum [Conj α] (A : Algebra α) (σ : Store α) (v1 v2 : View α) (N : Nat) (init : α) :
    GSum A.add init ((List.range N).map (fun i => A.mul (Conj.conj (v1.get σ [i])) (v2.get σ [i])))
      (dotcResult A σ v1 v2 N init) := by
  have h := dotResult_GSum A σ (conjugated v1.toTransformed) v2 N init
  rw [dotc_terms, dotResult] at h
  exact h

/-- [linalg.algs.blas1.dot]/9 (Remarks): `dotc` is `dot` applied to
`conjugated(v1)`; its `Mandates`, `Expects` and `Returns` are those of `dot`. -/
theorem dotc_effect [Conj α] (A : Algebra α) (σ : Store α) (v1 v2 : View α) (N : Nat) (init : α) :
    dotcResult A σ v1 v2 N init = dotResult A σ (conjugated v1.toTransformed) v2 N init := rfl

/-- [linalg.algs.blas1.dot]/10 (`Mandates` of the conjugated overloads):
`compatible-static-extents<InVec1, InVec2>(0, 0)` is `true`. -/
def dotcMandate (v1 v2 : View α) : Requirement := dotMandate v1 v2

/-- [linalg.algs.blas1.dot]/11 (`Expects`): `v1.extent(0)` equals `v2.extent(0)`. -/
def dotcPrecondition (v1 v2 : View α) : Expectation := dotPrecondition v1 v2

/-- [linalg.algs.blas1.dot]/13 (`Effects`): the two-parameter `dotc(v1, v2)`
uses `T{}` as `init`, like the two-parameter `dot`. -/
theorem dotc_default_init [Conj α] (A : Algebra α) (σ : Store α) (v1 v2 : View α) (N : Nat) :
    dotcResult A σ v1 v2 N A.zero =
      sumNe A.add A.zero ((List.range N).map (fun i => A.mul (Conj.conj (v1.get σ [i])) (v2.get σ [i]))) := by
  rw [dotcResult, dotResult, dotc_terms]

/-! ### [linalg.algs.blas1.nrm2] Euclidean norm of a vector -/

/-- `std::sqrt` on the result type. -/
class Sqrt (β : Type) where
  sqrt : β → β

/-- [linalg.algs.blas1.nrm2]/3 (`Mandates`): `InVec::value_type` and `Scalar`
are floating-point or `complex`, and `init_abs * init_abs + a * a` is
convertible to `Scalar`. -/
def vectorTwoNormMandate (k : ValueKind) (convertible : Bool) : Requirement where
  holds := (k = .arithmetic ∨ k = .other) ∧ convertible
  onViolation := .illFormedNDR

/-- `init² + Σ terms[i]²` as a generalized sum of squares. -/
def sumOfSquares (add mul : β → β → β) (initSq : β) (terms : List β) : β :=
  sumNe add initSq (terms.map (fun t => mul t t))

theorem sumOfSquares_GSum (add : β → β → β) (mul : β → β → β)
    (h : ∀ a b c, add (add a b) c = add a (add b c)) (initSq : β) (terms : List β) :
    GSum add initSq (terms.map (fun t => mul t t)) (sumOfSquares add mul initSq terms) :=
  sumNe_GNC h initSq _

/-- [linalg.algs.blas1.nrm2]/4 (`Returns`): the square root of the sum whose
terms are the square of `|init|` and the squares of `|v[i]|`. -/
def vectorTwoNorm [Sqrt β] (add mul : β → β → β) (absOf : α → β) (absInit : β) (σ : Store α)
    (v : View α) (N : Nat) : β :=
  Sqrt.sqrt (sumOfSquares add mul (mul absInit absInit)
    ((List.range N).map (fun i => absOf (v.get σ [i]))))

/-- The sum inside the norm is a generalized sum of the squares. -/
theorem vectorTwoNorm_sum [Sqrt β] (add mul : β → β → β)
    (h : ∀ a b c, add (add a b) c = add a (add b c)) (absOf : α → β) (absInit : β) (σ : Store α)
    (v : View α) (N : Nat) :
    GSum add (mul absInit absInit)
      ((List.range N).map (fun i => absOf (v.get σ [i])) |>.map (fun t => mul t t))
      (sumOfSquares add mul (mul absInit absInit)
        ((List.range N).map (fun i => absOf (v.get σ [i])))) :=
  sumOfSquares_GSum add mul h _ _

/-- [linalg.algs.blas1.nrm2]/5 (`Effects`): `vector_two_norm(v)` uses
`T = decltype(a * a)` and `init` equal to zero. -/
theorem vectorTwoNorm_zero_init [Sqrt β] (add mul : β → β → β) [Zero β] (absOf : α → β)
    (σ : Store α) (v : View α) (N : Nat) :
    vectorTwoNorm add mul absOf 0 σ v N =
      Sqrt.sqrt (sumOfSquares add mul (mul 0 0)
        ((List.range N).map (fun i => absOf (v.get σ [i])))) := rfl

/-! ### [linalg.algs.blas1.asum] Sum of absolute values of vector elements -/

/-- One addend of `vector_abs_sum`: for an arithmetic element type,
`abs-if-needed(v[i])` converted to `Scalar`; otherwise
`abs-if-needed(real-if-needed(v[i])) + abs-if-needed(imag-if-needed(v[i]))`. -/
def asumTerm [Add β] [Zero α] (k kβ : ValueKind) (conv : α → β) (stdAbsα : α → α) (opsα : AdlOps α β)
    (stdAbsβ : β → β) (opsβ : AdlOps β β) (toScalar : α → β) (x : α) : β :=
  if k = .arithmetic then conv (absIfNeeded stdAbsα opsα k x)
  else absIfNeeded stdAbsβ opsβ kβ (realIfNeeded toScalar opsα k x) +
    absIfNeeded stdAbsβ opsβ kβ (imagIfNeeded toScalar opsα k x)

/-- [linalg.algs.blas1.asum]/4 (`Mandates`): the type of
`init + abs-if-needed(real-if-needed(v)) + abs-if-needed(imag-if-needed(v))`
is convertible to `Scalar`. -/
def vectorAbsSumMandate (convertible : Bool) : Requirement where
  holds := convertible
  onViolation := .illFormedNDR

theorem asumTerm_arithmetic [Add β] [Zero α] (k kβ : ValueKind) (h : k = .arithmetic) (conv : α → β)
    (stdAbsα : α → α) (opsα : AdlOps α β) (stdAbsβ : β → β) (opsβ : AdlOps β β) (toScalar : α → β)
    (x : α) : asumTerm k kβ conv stdAbsα opsα stdAbsβ opsβ toScalar x =
      conv (absIfNeeded stdAbsα opsα .arithmetic x) := by
  subst h; simp [asumTerm]

theorem asumTerm_other [Add β] [Zero α] (k kβ : ValueKind) (h : k ≠ .arithmetic) (conv : α → β)
    (stdAbsα : α → α) (opsα : AdlOps α β) (stdAbsβ : β → β) (opsβ : AdlOps β β) (toScalar : α → β)
    (x : α) : asumTerm k kβ conv stdAbsα opsα stdAbsβ opsβ toScalar x =
      absIfNeeded stdAbsβ opsβ kβ (realIfNeeded toScalar opsα k x) +
        absIfNeeded stdAbsβ opsβ kβ (imagIfNeeded toScalar opsα k x) := by
  simp [asumTerm, h]

/-- [linalg.algs.blas1.asum]/5 (`Returns`): `init` if `N` is zero, otherwise
the generalized sum of `init` and the addends. -/
def vectorAbsSum [Add β] [Zero α] (add : β → β → β) (init : β) (k kβ : ValueKind) (conv : α → β)
    (stdAbsα : α → α) (opsα : AdlOps α β) (stdAbsβ : β → β) (opsβ : AdlOps β β) (toScalar : α → β)
    (σ : Store α) (v : View α) (N : Nat) : β :=
  sumNe add init ((List.range N).map (fun i =>
    asumTerm k kβ conv stdAbsα opsα stdAbsβ opsβ toScalar (v.get σ [i])))

theorem vectorAbsSum_GSum [Add β] [Zero α] (add : β → β → β)
    (h : ∀ a b c, add (add a b) c = add a (add b c)) (init : β) (k kβ : ValueKind) (conv : α → β)
    (stdAbsα : α → α) (opsα : AdlOps α β) (stdAbsβ : β → β) (opsβ : AdlOps β β) (toScalar : α → β)
    (σ : Store α) (v : View α) (N : Nat) :
    GSum add init ((List.range N).map (fun i =>
      asumTerm k kβ conv stdAbsα opsα stdAbsβ opsβ toScalar (v.get σ [i])))
      (vectorAbsSum add init k kβ conv stdAbsα opsα stdAbsβ opsβ toScalar σ v N) :=
  sumNe_GNC h init _

theorem vectorAbsSum_zero [Add β] [Zero α] (add : β → β → β) (init : β) (k kβ : ValueKind) (conv : α → β)
    (stdAbsα : α → α) (opsα : AdlOps α β) (stdAbsβ : β → β) (opsβ : AdlOps β β) (toScalar : α → β)
    (σ : Store α) (v : View α) : vectorAbsSum add init k kβ conv stdAbsα opsα stdAbsβ opsβ toScalar σ v 0 = init :=
  rfl

/-- [linalg.algs.blas1.asum]/6 (`Effects`): `vector_abs_sum(v)` uses
`T = typename InVec::value_type`. -/
theorem vectorAbsSum_default [Add β] [Zero α] (add : β → β → β) (k kβ : ValueKind) (conv : α → β)
    (stdAbsα : α → α) (opsα : AdlOps α β) (stdAbsβ : β → β) (opsβ : AdlOps β β) (toScalar : α → β)
    (σ : Store α) (v : View α) (N : Nat) (init : α) :
    vectorAbsSum add (conv init) k kβ conv stdAbsα opsα stdAbsβ opsβ toScalar σ v N =
      sumNe add (conv init) ((List.range N).map (fun i =>
        asumTerm k kβ conv stdAbsα opsα stdAbsβ opsβ toScalar (v.get σ [i]))) := rfl

/-! ### [linalg.algs.blas1.iamax] Index of maximum absolute value of vector elements -/

/-- `numeric_limits<size_type>::max()` for the 64-bit `size_type`. -/
def sizeTypeMax : Nat := 2 ^ 64 - 1

/-- [linalg.algs.blas1.iamax]/4 (`Returns`): `numeric_limits<size_type>::max()`
if `v` has zero elements; otherwise the index of the first element of largest
absolute value, measured by `f` (`abs-if-needed` for arithmetic element types,
`abs-if-needed(real-if-needed(x)) + abs-if-needed(imag-if-needed(x))`
otherwise). -/
def vectorIdxAbsMax [StrictOrder β] (f : α → β) (σ : Store α) (v : View α) (N : Nat) : Nat :=
  match argmax f ((List.range N).map (fun i => v.get σ [i])) with
  | none => sizeTypeMax
  | some (i, _) => i

theorem vectorIdxAbsMax_zero [StrictOrder β] (f : α → β) (σ : Store α) (v : View α) :
    vectorIdxAbsMax f σ v 0 = sizeTypeMax := by
  simp [vectorIdxAbsMax, argmax]

theorem getElem_map_range (g : Nat → α) (N : Nat) (j : Nat) (hj : j < N) :
    (((List.range N).map g)[j]?) = some (g j) := by
  have hr : (List.range N)[j]? = some j :=
    List.getElem?_eq_some_iff.2 ⟨by rw [List.length_range]; exact hj,
      List.getElem_range (by rw [List.length_range]; exact hj)⟩
  rw [List.getElem?_map, hr]; rfl

/-- The properties of the returned index when `N > 0`. -/
theorem vectorIdxAbsMax_spec [StrictOrder β] (f : α → β) (σ : Store α) (v : View α) (N : Nat)
    (hN : 0 < N) :
    vectorIdxAbsMax f σ v N < N ∧
      (∀ j (hj : j < N), ¬ f (v.get σ [vectorIdxAbsMax f σ v N]) < f (v.get σ [j])) ∧
      (∀ j (hj : j < vectorIdxAbsMax f σ v N),
        f (v.get σ [j]) < f (v.get σ [vectorIdxAbsMax f σ v N])) := by
  have hl : (List.range N).map (fun i => v.get σ [i]) ≠ [] := by
    intro h
    have h0 : List.length ((List.range N).map (fun i => v.get σ [i])) = 0 := by rw [h]; rfl
    rw [List.length_map, List.length_range] at h0
    omega
  simp only [vectorIdxAbsMax]
  split
  · rename_i hnone
    exact absurd (eq_nil_of_argmax_eq_none f hnone) hl
  · rename_i i b hsome
    obtain ⟨hlen, hget, hmax, hfirst⟩ :=
      argmax_spec f ((List.range N).map (fun i => v.get σ [i])) i b hsome
    have hlen' : N = List.length ((List.range N).map (fun i => v.get σ [i])) := by
      rw [List.length_map, List.length_range]
    rw [← hlen'] at hlen
    have hgetj : ∀ j (hj : j < N),
        ((List.range N).map (fun i => v.get σ [i]))[j]? = some (v.get σ [j]) :=
      fun j hj => getElem_map_range _ _ _ hj
    have hb : b = v.get σ [i] := Option.some.inj (hget.symm.trans (hgetj i hlen))
    subst hb
    exact ⟨hlen, fun j hj => hmax j _ (hgetj j hj),
      fun j hj => hfirst j _ hj (hgetj j (Nat.lt_trans hj hlen))⟩

/-! ### [linalg.algs.blas1.matfrobnorm] Frobenius norm of a matrix -/

/-- [linalg.algs.blas1.matfrobnorm]/3 (`Mandates`): as for
`vector_two_norm`, with `InMat::value_type`. -/
def matrixFrobNormMandate (k : ValueKind) (convertible : Bool) : Requirement where
  holds := (k = .arithmetic ∨ k = .other) ∧ convertible
  onViolation := .illFormedNDR

/-- [linalg.algs.blas1.matfrobnorm]/4 (`Returns`): the square root of the sum
whose terms are the square of `|init|` and the squares of `|A[i, j]|` over
all indices of `A`. -/
def matrixFrobNorm [Sqrt β] (add mul : β → β → β) (absOf : α → β) (absInit : β) (σ : Store α)
    (A : View α) : β :=
  Sqrt.sqrt (sumOfSquares add mul (mul absInit absInit)
    ((indices2 (A.extent 0) (A.extent 1)).map (fun idx => absOf (A.get σ idx))))

theorem indices2_zero_left (N₁ : Nat) : indices2 0 N₁ = [] := by
  simp [indices2]

theorem indices2_zero_right (N₀ : Nat) : indices2 N₀ 0 = [] := by
  induction N₀ with
  | zero => rfl
  | succ n ih => simp [indices2, List.range_succ, List.flatMap_append]

theorem matrixFrobNorm_sum [Sqrt β] (add mul : β → β → β)
    (h : ∀ a b c, add (add a b) c = add a (add b c)) (absOf : α → β) (absInit : β) (σ : Store α)
    (A : View α) :
    GSum add (mul absInit absInit)
      (((indices2 (A.extent 0) (A.extent 1)).map (fun idx => absOf (A.get σ idx))).map
        (fun t => mul t t))
      (sumOfSquares add mul (mul absInit absInit)
        ((indices2 (A.extent 0) (A.extent 1)).map (fun idx => absOf (A.get σ idx)))) :=
  sumOfSquares_GSum add mul h _ _

/-- A matrix with an empty extent has no elements: the norm is `sqrt(init²)`. -/
theorem matrixFrobNorm_empty [Sqrt β] (add mul : β → β → β) (absOf : α → β) (absInit : β) (σ : Store α)
    {A : View α} (h : A.extent 0 = 0 ∨ A.extent 1 = 0) :
    matrixFrobNorm add mul absOf absInit σ A = Sqrt.sqrt (mul absInit absInit) := by
  rw [matrixFrobNorm]
  rcases h with h | h
  · rw [h, indices2_zero_left]; rfl
  · rw [h, indices2_zero_right]; rfl

/-! ### [linalg.algs.blas1.matonenorm] One norm of a matrix -/

/-- [linalg.algs.blas1.matonenorm]/3 (`Mandates`): `decltype(abs-if-needed(...))`
is convertible to `Scalar`. -/
def matrixOneNormMandate (convertible : Bool) : Requirement where
  holds := convertible
  onViolation := .illFormedNDR

/-- The absolute-value sums of the columns of `A`. -/
def columnAbsSums (add : β → β → β) (zero : β) (absOf : α → β) (σ : Store α) (A : View α) :
    List β :=
  (List.range (A.extent 1)).map (fun j =>
    (List.range (A.extent 0)).foldl (fun s i => add s (absOf (A.get σ [i, j]))) zero)

/-- One step of the running maximum. -/
def maxOfStep [StrictOrder β] (m : Option β) (x : β) : Option β :=
  match m with
  | none => some x
  | some b => if b < x then some x else m

/-- The maximum of a nonempty list; `none` for `[]`. -/
def maxOf [StrictOrder β] (l : List β) : Option β := l.foldl maxOfStep none

theorem maxOfStep_ge [StrictOrder β] {m : Option β} {x b : β} (h : maxOfStep m x = some b) :
    b = x ∨ m = some b := by
  cases m with
  | none => rw [maxOfStep] at h; exact Or.inl (Option.some.inj h).symm
  | some b0 =>
    simp only [maxOfStep] at h
    split at h
    · exact Or.inl (Option.some.inj h).symm
    · exact Or.inr (congrArg some (Option.some.inj h))

theorem maxOfStep_le [StrictOrder β] {m : Option β} {x a' : β} (h : maxOfStep m x = some a') :
    ¬ a' < x := by
  cases m with
  | none => rw [maxOfStep] at h; rw [Option.some.inj h]; exact StrictOrder.irrefl _
  | some b0 =>
    simp only [maxOfStep] at h
    split at h
    · rw [Option.some.inj h]; exact StrictOrder.irrefl _
    · rename_i hlt; rw [← Option.some.inj h]; exact hlt

theorem maxOf_fold [StrictOrder β] : ∀ (l : List β) (m : Option β) (b : β),
    List.foldl maxOfStep m l = some b →
      (∀ x, x ∈ l → ¬ b < x) ∧ (∀ b0, m = some b0 → ¬ b < b0) ∧ (b ∈ l ∨ m = some b) := by
  intro l
  induction l with
  | nil =>
    intro m b h
    rw [List.foldl_nil] at h
    refine ⟨fun x hx => absurd hx List.not_mem_nil, ?_, ?_⟩
    · intro b0 hm
      rw [hm] at h
      rw [← Option.some.inj h]
      exact StrictOrder.irrefl _
    · exact Or.inr h
  | cons a l ih =>
    intro m b h
    rw [List.foldl_cons] at h
    obtain ⟨hge, hacc, hmem⟩ := ih (maxOfStep m a) b h
    have hma : ∃ a', maxOfStep m a = some a' := by
      cases m with
      | none => exact ⟨a, rfl⟩
      | some b0 => simp only [maxOfStep]; split <;> exact ⟨_, rfl⟩
    obtain ⟨a', hma'⟩ := hma
    have hle := maxOfStep_le hma'
    have hge' := maxOfStep_ge hma'
    refine ⟨fun x hx => ?_, fun b0 hm => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with hxa | hx'
      · rw [hxa]
        intro hcon
        have h1 : ¬ b < a' := hacc a' hma'
        rcases StrictOrder.trichotomy a a' with h2 | h2 | h2
        · exact h1 (StrictOrder.trans _ _ _ hcon h2)
        · rw [← h2] at h1; exact h1 hcon
        · exact hle h2
      · exact hge x hx'
    · intro hcon
      subst hm
      rcases hge' with h' | hge'
      · rw [h'] at hma'
        have h1 : ¬ b < a := hacc a hma'
        simp only [maxOfStep] at hma'
        by_cases hlt0 : b0 < a
        · rw [if_pos hlt0] at hma'
          exact h1 (StrictOrder.trans _ _ _ hcon hlt0)
        · rw [if_neg hlt0] at hma'
          exact h1 (Option.some.inj hma' ▸ hcon)
      · have ha : b0 = a' := Option.some.inj hge'
        exact hacc a' hma' (ha ▸ hcon)
    · rcases hmem with hmem | hmem
      · exact Or.inl (List.mem_cons_of_mem _ hmem)
      · rcases maxOfStep_ge hmem with rfl | hmem'
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hmem'

theorem foldl_maxOfStep_ne_none [StrictOrder β] :
    ∀ (l : List β) (c : β), List.foldl maxOfStep (some c) l ≠ none := by
  intro l
  induction l with
  | nil => intro c; simp
  | cons a l ih =>
    intro c
    rw [List.foldl_cons]
    have h : ∃ c', maxOfStep (some c) a = some c' := by
      simp only [maxOfStep]; split <;> exact ⟨_, rfl⟩
    obtain ⟨c', hc'⟩ := h
    rw [hc']; exact ih c'

theorem maxOf_ne_none_of_cons [StrictOrder β] (c : β) (l : List β) : maxOf (c :: l) ≠ none := by
  simp only [maxOf, List.foldl_cons]
  rw [maxOfStep]
  exact foldl_maxOfStep_ne_none l _

theorem maxOf_mem [StrictOrder β] {l : List β} {b : β} (h : maxOf l = some b) : b ∈ l := by
  unfold maxOf at h
  exact ((maxOf_fold l none b h).2.2).resolve_right (fun hm => nomatch hm)

theorem maxOf_ge [StrictOrder β] {l : List β} {x b : β} (hx : x ∈ l) (h : maxOf l = some b) :
    ¬ b < x := by
  unfold maxOf at h
  exact (maxOf_fold l none b h).1 x hx

/-- [linalg.algs.blas1.matonenorm]/4 (`Returns`): `init` if `A.extent(1)` is
zero; otherwise the sum of `init` and the maximum over the columns of `A` of
the sum of the absolute values of the elements of the column. -/
def matrixOneNorm [StrictOrder β] (add : β → β → β) (init zero : β) (absOf : α → β) (σ : Store α) (A : View α) : β :=
  if A.extent 1 = 0 then init
  else add init ((maxOf (columnAbsSums add zero absOf σ A)).getD zero)

theorem matrixOneNorm_zero [StrictOrder β] (add : β → β → β) (init zero : β) (absOf : α → β) (σ : Store α)
    {A : View α} (h : A.extent 1 = 0) : matrixOneNorm add init zero absOf σ A = init := by
  rw [matrixOneNorm, if_pos h]

/-- The one norm is attained by a column sum, which is at least every column sum. -/
theorem matrixOneNorm_spec [StrictOrder β] (add : β → β → β) (init zero : β) (absOf : α → β) (σ : Store α)
    {A : View α} (h : A.extent 1 ≠ 0) :
    ∃ m, m ∈ columnAbsSums add zero absOf σ A ∧ matrixOneNorm add init zero absOf σ A = add init m ∧
      ∀ c ∈ columnAbsSums add zero absOf σ A, ¬ m < c := by
  rw [matrixOneNorm, if_neg h]
  have hne : columnAbsSums add zero absOf σ A ≠ [] := by
    intro hcol
    have h0 := List.eq_nil_of_length_eq_zero (l := columnAbsSums add zero absOf σ A) (by
      rw [hcol]; rfl)
    simp [columnAbsSums, List.length_map, List.length_range] at h0
    exact h h0
  cases hcol : columnAbsSums add zero absOf σ A with
  | nil => exact absurd hcol hne
  | cons c l =>
    cases hm : maxOf (c :: l) with
    | none => exact absurd hm (maxOf_ne_none_of_cons c l)
    | some m =>
      have hmem : m ∈ c :: l := maxOf_mem hm
      refine ⟨m, hcol ▸ hmem, ?_, fun r hr => maxOf_ge hr hm⟩
      rw [Option.getD_some]

/-! ### [linalg.algs.blas1.matinfnorm] Infinity norm of a matrix -/

/-- [linalg.algs.blas1.matinfnorm]/3 (`Mandates`): `decltype(abs-if-needed(...))`
is convertible to `Scalar`. -/
def matrixInfNormMandate (convertible : Bool) : Requirement where
  holds := convertible
  onViolation := .illFormedNDR

/-- The absolute-value sums of the rows of `A`. -/
def rowAbsSums (add : β → β → β) (zero : β) (absOf : α → β) (σ : Store α) (A : View α) :
    List β :=
  (List.range (A.extent 0)).map (fun i =>
    (List.range (A.extent 1)).foldl (fun s j => add s (absOf (A.get σ [i, j]))) zero)

/-- [linalg.algs.blas1.matinfnorm]/4 (`Returns`): `init` if `A.extent(0)` is
zero; otherwise the sum of `init` and the maximum over the rows of `A` of the
sum of the absolute values of the elements of the row. -/
def matrixInfNorm [StrictOrder β] (add : β → β → β) (init zero : β) (absOf : α → β) (σ : Store α)
    (A : View α) : β :=
  if A.extent 0 = 0 then init
  else add init ((maxOf (rowAbsSums add zero absOf σ A)).getD zero)

theorem matrixInfNorm_zero [StrictOrder β] (add : β → β → β) (init zero : β) (absOf : α → β) (σ : Store α)
    {A : View α} (h : A.extent 0 = 0) : matrixInfNorm add init zero absOf σ A = init := by
  rw [matrixInfNorm, if_pos h]

theorem matrixInfNorm_spec [StrictOrder β] (add : β → β → β) (init zero : β) (absOf : α → β) (σ : Store α)
    {A : View α} (h : A.extent 0 ≠ 0) :
    ∃ m, m ∈ rowAbsSums add zero absOf σ A ∧ matrixInfNorm add init zero absOf σ A = add init m ∧
      ∀ r ∈ rowAbsSums add zero absOf σ A, ¬ m < r := by
  rw [matrixInfNorm, if_neg h]
  have hne : rowAbsSums add zero absOf σ A ≠ [] := by
    intro hrow
    have h0 := List.eq_nil_of_length_eq_zero (l := rowAbsSums add zero absOf σ A) (by
      rw [hrow]; rfl)
    simp [rowAbsSums, List.length_map, List.length_range] at h0
    exact h h0
  cases hrow : rowAbsSums add zero absOf σ A with
  | nil => exact absurd hrow hne
  | cons c l =>
    cases hm : maxOf (c :: l) with
    | none => exact absurd hm (maxOf_ne_none_of_cons c l)
    | some m =>
      have hmem : m ∈ c :: l := maxOf_mem hm
      refine ⟨m, hrow ▸ hmem, ?_, fun r hr => maxOf_ge hr hm⟩
      rw [Option.getD_some]

end CppStd.Numerics.Part06
