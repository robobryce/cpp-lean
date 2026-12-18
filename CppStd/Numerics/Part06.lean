/-
Numerics-06: [linalg] — BLAS support (working draft `numerics.tex`,
lines 11661–14060).

This module assembles the formalization of the unit.  The content lives in
the helper modules under `CppStd/Numerics/Part06/`:

* `Mdspan`   — the exposition-only `mdspan` model (extents, layouts, accessors,
               mappings, `Store`, `View`) used throughout [linalg].
* `Helpers`  — [linalg.helpers]: `abs-if-needed`, `conj-if-needed`, `real-if-needed`,
               `imag-if-needed`, the exposition-only concepts, `possibly-packable`,
               and the `in-vector` / `in-matrix` / `out-vector` / `out-matrix`
               object descriptions.
* `Reqs`     — [linalg.reqs]: linear algebra value types, algorithms and classes
               that use only the BLAS-1 operations, `GENERALIZED_SUM`.
* `Tags`     — [linalg.tags]: `StorageOrder`, `Triangle`, `Diagonal`, `AccessPattern`.
* `Packed`   — [linalg.layout.packed]: `layout_blas_packed` and its observers.
* `Transforms` — [linalg.scaled], [linalg.conj], [linalg.transp],
               [linalg.conjtransposed]: the in-place transformations.
* `Algs`     — [linalg.algs.reqs], [linalg.algs.blas1.complexity] and the
               in-place BLAS-1 algorithms (Givens rotations, `swap`, `scal`,
               `copy`, `add`).
* `Sums`     — the BLAS-1 algorithms that reduce to a scalar (`dot`, `dotc`,
               `vector_two_norm`, `vector_abs_sum`, `vector_idx_abs_max`,
               `matrix_frob_norm`, `matrix_one_norm`, `matrix_inf_norm`).
-/
import CppStd.Numerics.Part06.Mdspan
import CppStd.Numerics.Part06.Helpers
import CppStd.Numerics.Part06.Reqs
import CppStd.Numerics.Part06.Tags
import CppStd.Numerics.Part06.Packed
import CppStd.Numerics.Part06.PackedOrder
import CppStd.Numerics.Part06.Transforms
import CppStd.Numerics.Part06.Algs
import CppStd.Numerics.Part06.Sums
import CppStd.Numerics.Part06.PackedOrder

open CppStd

namespace CppStd.Numerics.Part06

/-! ### Overview: the in-place BLAS-1 algorithms -/

/-- An in-place algorithm of [linalg.algs.blas1]: a translation-time mandate,
a runtime precondition, the transformation of the store, and the effect
theorem that characterizes the transformation on the elements it writes. -/
structure InPlaceAlgorithm (α : Type) where
  /-- The subclause label of the algorithm. -/
  label : String
  /-- The `Constraints`/`Mandates` clause, checked at translation time. -/
  mandate : Requirement
  /-- The `Expects`/`Preconditions` clause, checked at run time. -/
  precondition : Expectation
  /-- The function applied to the store. -/
  run : Store α → Store α
  /-- `Effects`: after `run σ`, every output element in the index list `l`
  reads as the specified function of the inputs in `σ`, provided the output
  view is unique on its domain, all indices are in the domains, the index list
  has no duplicates and the output does not overlap an input. -/
  effect : Prop

/-- [linalg.algs.blas1.swap]: `swap(x, y)` exchanges the corresponding
elements of `x` and `y`. -/
def swapAlgorithm (x y : View α) (l : List (List Nat)) : InPlaceAlgorithm α where
  label := "linalg.algs.blas1.swap"
  mandate := swapElementsMandate x y
  precondition := swapElementsPrecondition x y
  run := swapStore x y l
  effect := ∀ (σ : Store α) (idx : List Nat), idx ∈ l → x.UniqueOn → y.UniqueOn →
    ¬ Overlap x y → (∀ j ∈ l, x.InDomain j ∧ y.InDomain j) → l.Pairwise (· ≠ ·) →
    swapStore x y l σ (x.offset idx) = σ (y.offset idx) ∧
      swapStore x y l σ (y.offset idx) = σ (x.offset idx)

/-- [linalg.algs.blas1.scal]: `scale(alpha, x)` overwrites `x` with `alpha * x[i]`. -/
def scaleAlgorithm [Mul α] (alpha : α) (x : View α) (l : List (List Nat)) : InPlaceAlgorithm α where
  label := "linalg.algs.blas1.scal"
  mandate := ⟨TypeDesc.inoutObject (TypeDesc.ofMdspan x.rank x.props), .illFormed⟩
  precondition := ⟨TypeDesc.inoutObject (TypeDesc.ofMdspan x.rank x.props), .undefined⟩
  run := scaleStore alpha x l
  effect := ∀ (σ : Store α) (idx : List Nat), idx ∈ l → x.UniqueOn →
    (∀ j ∈ l, x.InDomain j) → l.Pairwise (· ≠ ·) →
    scaleStore alpha x l σ (x.offset idx) = alpha * σ (x.offset idx)

/-- [linalg.algs.blas1.copy]: `copy(x, y)` copies the elements of `x` into `y`. -/
def copyAlgorithm (x y : View α) (l : List (List Nat)) : InPlaceAlgorithm α where
  label := "linalg.algs.blas1.copy"
  mandate := copyMandate x y
  precondition := copyPrecondition x y
  run := copyStore x y l
  effect := ∀ (σ : Store α) (idx : List Nat), idx ∈ l → y.UniqueOn →
    (∀ j ∈ l, x.InDomain j) → (∀ j ∈ l, y.InDomain j) → ¬ Overlap x y →
    l.Pairwise (· ≠ ·) → copyStore x y l σ (y.offset idx) = σ (x.offset idx)

/-- [linalg.algs.blas1.add]: `add(x, y, z)` overwrites `z` with `x[i] + y[i]`. -/
def addAlgorithm [Add α] (x y z : View α) (l : List (List Nat)) : InPlaceAlgorithm α where
  label := "linalg.algs.blas1.add"
  mandate := addMandateVec x y z
  precondition := addPreconditionVec x y z
  run := addStore x y z l
  effect := ∀ (σ : Store α) (idx : List Nat), idx ∈ l → z.UniqueOn →
    (∀ j ∈ l, x.InDomain j) → (∀ j ∈ l, y.InDomain j) → (∀ j ∈ l, z.InDomain j) →
    ¬ Overlap z x → ¬ Overlap z y → l.Pairwise (· ≠ ·) →
    addStore x y z l σ (z.offset idx) = σ (x.offset idx) + σ (y.offset idx)

/-- The `Effects` clause of `swapAlgorithm` holds: it is `swapStore_effect`. -/
theorem swapAlgorithm_effect_holds (x y : View α) (l : List (List Nat)) :
    (swapAlgorithm x y l).effect := fun _ _ hl hxU hyU hno hIn hnd =>
  swapStore_effect x y l _ _ hl hxU hyU hno hIn hnd

/-- The `Effects` clause of `scaleAlgorithm` holds: it is `scaleStore_effect`. -/
theorem scaleAlgorithm_effect_holds [Mul α] (alpha : α) (x : View α) (l : List (List Nat)) :
    (scaleAlgorithm alpha x l).effect := fun _ _ hl hU hIn hnd =>
  scaleStore_effect alpha x l _ _ hl hU hIn hnd

/-- The `Effects` clause of `copyAlgorithm` holds: it is `copyStore_effect`. -/
theorem copyAlgorithm_effect_holds (x y : View α) (l : List (List Nat)) :
    (copyAlgorithm x y l).effect := fun _ _ hl hyU hxIn hyIn hno hnd =>
  copyStore_effect x y l _ _ hl hyU hxIn hyIn hno hnd

/-- The `Effects` clause of `addAlgorithm` holds: it is `addStore_effect`. -/
theorem addAlgorithm_effect_holds [Add α] (x y z : View α) (l : List (List Nat)) :
    (addAlgorithm x y z l).effect := fun _ _ hl hzU hxIn hyIn hzIn hnox hnoy hnd =>
  addStore_effect x y z l _ _ hl hzU hxIn hyIn hzIn hnox hnoy hnd

end CppStd.Numerics.Part06
