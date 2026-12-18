import CppStd.Numerics.Part07.Basic

/-!
# [linalg.algs.blas2] BLAS 2 algorithms

Each `FnSpec` below covers a pair of overloads (without and with an
`ExecutionPolicy`), which the draft specifies together.
-/

namespace CppStd.Numerics.Part07

variable {α : Type} [Scalar α]

/-! ## Argument records -/

/-- Arguments `(A, x, y)` of an overwriting matrix-vector product; `y` is the
output object before the call. -/
structure MVArgs (α : Type) where
  A : Mat α
  x : Vec α
  y : Vec α

/-- Arguments `(A, x, y, z)` of an updating matrix-vector product; `z` is the
output object before the call. -/
structure MVUpdArgs (α : Type) where
  A : Mat α
  x : Vec α
  y : Vec α
  z : Vec α

/-- Arguments `(A, y)` of an in-place matrix-vector operation. -/
structure MVInPlaceArgs (α : Type) where
  A : Mat α
  y : Vec α

/-! ## [linalg.algs.blas2.gemv], [linalg.algs.blas2.symv], [linalg.algs.blas2.hemv]

The three subclauses share their structure; they differ in the access rule
applied to `A` and in the additional Mandates/Preconditions on `A`. -/

/-- How the matrix-vector products of [linalg.algs.blas2.gemv],
[linalg.algs.blas2.symv] and [linalg.algs.blas2.hemv] read `A`. -/
inductive MVKind where
  /-- `matrix_vector_product`. -/
  | general
  /-- `symmetric_matrix_vector_product(A, t, ...)`. -/
  | symmetric (t : Triangle)
  /-- `hermitian_matrix_vector_product(A, t, ...)`. -/
  | hermitian (t : Triangle)
  deriving Repr, DecidableEq

namespace MVKind

/-- The function name. -/
def fn : MVKind → Fn
  | .general => .matrixVectorProduct
  | .symmetric _ => .symmetricMatrixVectorProduct
  | .hermitian _ => .hermitianMatrixVectorProduct

/-- The mathematical matrix denoted by the argument `A`
([linalg.algs.blas2.symv]/7,9 and [linalg.algs.blas2.hemv]/7,9: "taking into
account the `Triangle` parameter that applies to the symmetric (Hermitian)
matrix `A`", [linalg.general]/4). -/
def view (k : MVKind) (a : Nat → Nat → α) : Nat → Nat → α :=
  match k with
  | .general => a
  | .symmetric t => symView t a
  | .hermitian t => hermView t a

/-- The first two Mandates items of [linalg.algs.blas2.symv]/3 and
[linalg.algs.blas2.hemv]/3 (absent from [linalg.algs.blas2.gemv]/3): a packed
layout has the function's `Triangle`, and
*compatible-static-extents*`<decltype(A), decltype(A)>(0, 1)`. -/
def structMandates (k : MVKind) (A : Mat α) : Prop :=
  match k with
  | .general => True
  | .symmetric t | .hermitian t => packedTriangleMatches A t = true ∧ compat A.d0 A.d1 = true

/-- The first Preconditions item of [linalg.algs.blas2.symv]/4 and
[linalg.algs.blas2.hemv]/4: `A.extent(0)` equals `A.extent(1)`. -/
def structExpects (k : MVKind) (A : Mat α) : Prop :=
  match k with
  | .general => True
  | .symmetric _ | .hermitian _ => A.extent0 = A.extent1

end MVKind

/-- [linalg.algs.blas2.gemv]/2–7, [linalg.algs.blas2.symv]/2–7,
[linalg.algs.blas2.hemv]/2–7: the overwriting matrix-vector product
`matrix_vector_product(A, x, y)`,
`symmetric_matrix_vector_product(A, t, x, y)`,
`hermitian_matrix_vector_product(A, t, x, y)`.
* Mandates (/3): *possibly-multipliable*`<decltype(A), decltype(x), decltype(y)>()`
  (plus the structure-specific items).
* Preconditions (/4): *multipliable*`(A, x, y)` (plus squareness).
* Effects (/7): computes `y = A x`.
* Complexity (/5): `𝒪(A.extent(0) × x.extent(0))`. -/
def matrixVectorProduct (k : MVKind) : FnSpec (MVArgs α) (Vec α) where
  fn := k.fn
  mandates a := k.structMandates a.A ∧ possiblyMultipliableMV a.A a.x a.y = true
  expects a := k.structExpects a.A ∧ multipliableMV a.A a.x a.y = true
  effects a y' := y'.Assigned a.y (mulVec a.A.extent1 (k.view a.A.elem) a.x.elem)
  complexity a := a.A.extent0 * a.x.extent

/-- [linalg.algs.blas2.gemv]/2–5,8–10, [linalg.algs.blas2.symv]/2–5,8–10,
[linalg.algs.blas2.hemv]/2–5,8–10: the updating matrix-vector product
`matrix_vector_product(A, x, y, z)` and its symmetric and Hermitian forms.
* Mandates (/3): additionally *possibly-addable*`<decltype(y), decltype(y), decltype(z)>()`.
* Preconditions (/4): additionally *addable*`(y, y, z)`.
* Effects (/9): computes `z = y + A x`.
* Remarks (/10): `z` may alias `y`. -/
def matrixVectorProductUpdating (k : MVKind) : FnSpec (MVUpdArgs α) (Vec α) where
  fn := k.fn
  mandates a := k.structMandates a.A ∧ possiblyMultipliableMV a.A a.x a.y = true ∧
    possiblyAddableV a.y a.y a.z = true
  expects a := k.structExpects a.A ∧ multipliableMV a.A a.x a.y = true ∧
    addableV a.y a.y a.z = true
  effects a z' := z'.Assigned a.z fun i =>
    a.y.elem i + mulVec a.A.extent1 (k.view a.A.elem) a.x.elem i
  complexity a := a.A.extent0 * a.x.extent
  mayAlias := [(.z, .y)]

/-- [linalg.algs.blas2.gemv]: `matrix_vector_product(A, x, y)`. -/
abbrev gemv : FnSpec (MVArgs α) (Vec α) := matrixVectorProduct .general
/-- [linalg.algs.blas2.gemv]: `matrix_vector_product(A, x, y, z)`. -/
abbrev gemvUpdating : FnSpec (MVUpdArgs α) (Vec α) := matrixVectorProductUpdating .general
/-- [linalg.algs.blas2.symv]: `symmetric_matrix_vector_product(A, t, x, y)`. -/
abbrev symv (t : Triangle) : FnSpec (MVArgs α) (Vec α) := matrixVectorProduct (.symmetric t)
/-- [linalg.algs.blas2.symv]: `symmetric_matrix_vector_product(A, t, x, y, z)`. -/
abbrev symvUpdating (t : Triangle) : FnSpec (MVUpdArgs α) (Vec α) :=
  matrixVectorProductUpdating (.symmetric t)
/-- [linalg.algs.blas2.hemv]: `hermitian_matrix_vector_product(A, t, x, y)`. -/
abbrev hemv (t : Triangle) : FnSpec (MVArgs α) (Vec α) := matrixVectorProduct (.hermitian t)
/-- [linalg.algs.blas2.hemv]: `hermitian_matrix_vector_product(A, t, x, y, z)`. -/
abbrev hemvUpdating (t : Triangle) : FnSpec (MVUpdArgs α) (Vec α) :=
  matrixVectorProductUpdating (.hermitian t)

/-- A reference implementation of the overwriting matrix-vector products:
evaluate the sums of the definition; one multiplication per term. -/
def matrixVectorProductImpl (k : MVKind) : Impl (MVArgs α) (Vec α) where
  run a := a.y.assign (mulVec a.A.extent1 (k.view a.A.elem) a.x.elem)
  cost a := mulVecCost a.A.extent0 a.A.extent1

/-- The reference implementation satisfies *Effects* and *Complexity* of
[linalg.algs.blas2.gemv]/5,7 (and of the symmetric and Hermitian forms): the
preconditions make `A.extent(1)` equal to `x.extent(0)`. The cost of an
implementation is only constrained for calls that satisfy the preconditions,
so the bound is stated for those. -/
theorem matrixVectorProductImpl_effects (k : MVKind) (a : MVArgs α)
    (h : (matrixVectorProduct k).expects a) :
    (matrixVectorProduct k).effects a ((matrixVectorProductImpl k).run a) ∧
    (matrixVectorProductImpl k).cost a ≤ 1 * (matrixVectorProduct k).complexity a := by
  refine ⟨Vec.assigned_assign _ _, ?_⟩
  have h2 := h.2
  simp only [multipliableMV, Bool.and_eq_true, beq_iff_eq] at h2
  simp [matrixVectorProductImpl, matrixVectorProduct, mulVecCost_eq, h2.2]

/-- A reference implementation of the updating matrix-vector products. -/
def matrixVectorProductUpdatingImpl (k : MVKind) : Impl (MVUpdArgs α) (Vec α) where
  run a := a.z.assign fun i => a.y.elem i + mulVec a.A.extent1 (k.view a.A.elem) a.x.elem i
  cost a := mulVecCost a.A.extent0 a.A.extent1

theorem matrixVectorProductUpdatingImpl_effects (k : MVKind) (a : MVUpdArgs α) :
    (matrixVectorProductUpdating k).effects a ((matrixVectorProductUpdatingImpl k).run a) :=
  Vec.assigned_assign _ _

/-- [linalg.algs.blas2.gemv]/3–4: for well-formed arguments, the
Preconditions imply the Mandates (the Mandates are the compile-time
checkable part of the Preconditions). -/
theorem gemv_mandates_of_expects (a : MVArgs α) (hA : a.A.WF) (hx : a.x.WF) (hy : a.y.WF)
    (h : (gemv (α := α)).expects a) : (gemv (α := α)).mandates a :=
  ⟨trivial, possiblyMultipliableMV_of_multipliable hA hx hy h.2⟩

/-- [linalg.algs.blas2.symv]/3–4, [linalg.algs.blas2.hemv]/3–4: for
well-formed arguments whose packed layout (if any) matches `t`, the
Preconditions imply the Mandates. -/
theorem matrixVectorProduct_mandates_of_expects (k : MVKind) (a : MVArgs α) (hA : a.A.WF)
    (hx : a.x.WF) (hy : a.y.WF)
    (hl : ∀ t, k = .symmetric t ∨ k = .hermitian t → packedTriangleMatches a.A t = true)
    (h : (matrixVectorProduct k).expects a) : (matrixVectorProduct k).mandates a := by
  refine ⟨?_, possiblyMultipliableMV_of_multipliable hA hx hy h.2⟩
  cases k with
  | general => trivial
  | symmetric t => exact ⟨hl t (.inl rfl), compat_of_extent_eq hA.1 hA.2 h.1⟩
  | hermitian t => exact ⟨hl t (.inr rfl), compat_of_extent_eq hA.1 hA.2 h.1⟩

/-- [linalg.algs.blas2.symv]/6–7 with [linalg.general]/4: the result of the
symmetric and Hermitian products depends only on the triangle of `A`
specified by `t`. -/
theorem matrixVectorProduct_only_triangle (k : MVKind) (t : Triangle)
    (hk : k = .symmetric t ∨ k = .hermitian t) (a : MVArgs α) (e' : Nat → Nat → α)
    (h : AgreeOnTriangle t a.A.elem e') (y' : Vec α) :
    (matrixVectorProduct k).effects a y' ↔
    (matrixVectorProduct k).effects { a with A := { a.A with elem := e' } } y' := by
  rcases hk with rfl | rfl
  · simp [matrixVectorProduct, MVKind.view, symView_congr t _ _ h]
  · simp [matrixVectorProduct, MVKind.view, hermView_congr t _ _ h]

/-! ### Examples ([linalg.algs.blas2.gemv]) -/

/-- `scaled(alpha, A)` ([linalg.scaled.scaled]), used by the examples of
[linalg.algs.blas2.gemv]. -/
def Mat.scaled (alpha : α) (A : Mat α) : Mat α :=
  { A with elem := fun i j => alpha * A.elem i j }

/-- `scaled(alpha, v)` ([linalg.scaled.scaled]) on a vector. -/
def Vec.scaled (alpha : α) (v : Vec α) : Vec α :=
  { v with elem := fun i => alpha * v.elem i }

section Examples

private def exA : Mat Int := .ofRows [[1, 2, 3], [4, 5, 6]]
private def exX : Vec Int := .ofList [1, 0, 2]
private def exY : Vec Int := .ofList [10, 20]

-- Example 1, `scaled_matvec_1`: `y = 3.0 * A * x`.
#guard ((matrixVectorProductImpl .general).run ⟨exA.scaled 3, exX, exY⟩).toList = [21, 48]
-- Example 1, `scaled_transposed_matvec`: `z = 7.0` times the transpose of `A`, times `y`.
#guard ((matrixVectorProductImpl .general).run
  ⟨(exA.transposed).scaled 7, exY, .ofList [0, 0, 0]⟩).toList = [630, 840, 1050]
-- Example 2, `scaled_matvec_2`: `y = 3.0 * A * x + 2.0 * y` (with `z` aliasing `y`).
#guard ((matrixVectorProductUpdatingImpl .general).run
  ⟨exA.scaled 3, exX, exY.scaled 2, exY⟩).toList = [41, 88]
-- Symmetric product: only the named triangle of `A` is read.
#guard ((matrixVectorProductImpl (.symmetric .upper)).run
  ⟨.ofRows [[1, 2], [99, 3]], .ofList [1, 1], .ofList [0, 0]⟩).toList = [(3 : Int), 5]
#guard ((matrixVectorProductImpl (.symmetric .lower)).run
  ⟨.ofRows [[1, 2], [99, 3]], .ofList [1, 1], .ofList [0, 0]⟩).toList = [(100 : Int), 102]
-- Hermitian product: off-triangle elements are conjugated, the diagonal is made real.
#guard ((matrixVectorProductImpl (.hermitian .upper)).run
  ⟨.ofRows [[⟨1, 5⟩, ⟨0, 1⟩], [⟨7, 7⟩, ⟨2, 0⟩]], .ofList [⟨1, 0⟩, ⟨1, 0⟩],
   .ofList [⟨0, 0⟩, ⟨0, 0⟩]⟩).toList = [(⟨1, 1⟩ : GaussInt), ⟨2, -1⟩]

end Examples

/-! ## [linalg.algs.blas2.trmv] -/

/-- [linalg.algs.blas2.trmv]/3: the Mandates common to all overloads; `x` and
`z` are given when the overload takes them. -/
def trmvMandates (t : Triangle) (A : Mat α) (y : Vec α) (x z : Option (Vec α)) : Prop :=
  packedTriangleMatches A t = true ∧ compat A.d0 A.d1 = true ∧ compat A.d0 y.dim = true ∧
  (∀ x', x = some x' → compat A.d0 x'.dim = true) ∧
  (∀ z', z = some z' → compat A.d0 z'.dim = true)

/-- [linalg.algs.blas2.trmv]/4: the Preconditions common to all overloads. -/
def trmvExpects (A : Mat α) (y : Vec α) (x z : Option (Vec α)) : Prop :=
  A.extent0 = A.extent1 ∧ A.extent0 = y.extent ∧
  (∀ x', x = some x' → A.extent0 = x'.extent) ∧
  (∀ z', z = some z' → A.extent0 = z'.extent)

/-- [linalg.algs.blas2.trmv]/2–7:
`triangular_matrix_vector_product(A, t, d, x, y)`, the overwriting triangular
matrix-vector product. Effects (/6): computes `y = A x`. Complexity (/7):
`𝒪(A.extent(0) × x.extent(0))`. -/
def trmv (t : Triangle) (d : DiagonalStorage) : FnSpec (MVArgs α) (Vec α) where
  fn := .triangularMatrixVectorProduct
  mandates a := trmvMandates t a.A a.y (some a.x) none
  expects a := trmvExpects a.A a.y (some a.x) none
  effects a y' := y'.Assigned a.y (mulVec a.A.extent1 (triView t d a.A.elem) a.x.elem)
  complexity a := a.A.extent0 * a.x.extent

/-- [linalg.algs.blas2.trmv]/2–4,8–10:
`triangular_matrix_vector_product(A, t, d, y)`, the in-place triangular
matrix-vector product. Effects (/9): computes a vector `y'` such that
`y' = A y`, and assigns each element of `y'` to the corresponding element of
`y`. Complexity (/10): `𝒪(A.extent(0) × y.extent(0))`. -/
def trmvInPlace (t : Triangle) (d : DiagonalStorage) : FnSpec (MVInPlaceArgs α) (Vec α) where
  fn := .triangularMatrixVectorProduct
  mandates a := trmvMandates t a.A a.y none none
  expects a := trmvExpects a.A a.y none none
  effects a y' := y'.Assigned a.y (mulVec a.A.extent1 (triView t d a.A.elem) a.y.elem)
  complexity a := a.A.extent0 * a.y.extent

/-- [linalg.algs.blas2.trmv]/2–4,11–14:
`triangular_matrix_vector_product(A, t, d, x, y, z)`, the updating triangular
matrix-vector product. Effects (/12): computes `z = y + A x`. Complexity
(/13): `𝒪(A.extent(0) × x.extent(0))`. Remarks (/14): `z` may alias `y`. -/
def trmvUpdating (t : Triangle) (d : DiagonalStorage) : FnSpec (MVUpdArgs α) (Vec α) where
  fn := .triangularMatrixVectorProduct
  mandates a := trmvMandates t a.A a.y (some a.x) (some a.z)
  expects a := trmvExpects a.A a.y (some a.x) (some a.z)
  effects a z' := z'.Assigned a.z fun i =>
    a.y.elem i + mulVec a.A.extent1 (triView t d a.A.elem) a.x.elem i
  complexity a := a.A.extent0 * a.x.extent
  mayAlias := [(.z, .y)]

/-- Reference implementation of [linalg.algs.blas2.trmv]/9. The in-place
product is computed into a fresh vector `y'` first and then assigned, as the
Effects element describes. -/
def trmvInPlaceImpl (t : Triangle) (d : DiagonalStorage) : Impl (MVInPlaceArgs α) (Vec α) where
  run a := a.y.assign (mulVec a.A.extent1 (triView t d a.A.elem) a.y.elem)
  cost a := mulVecCost a.A.extent0 a.A.extent1

theorem trmvInPlaceImpl_conforms (t : Triangle) (d : DiagonalStorage) (a : MVInPlaceArgs α)
    (h : (trmvInPlace t d).expects a) :
    (trmvInPlace t d).effects a ((trmvInPlaceImpl t d).run a) ∧
    (trmvInPlaceImpl t d).cost a ≤ 1 * (trmvInPlace t d).complexity a := by
  refine ⟨Vec.assigned_assign _ _, ?_⟩
  obtain ⟨h1, h2, -⟩ := h
  simp only [trmvInPlaceImpl, trmvInPlace, mulVecCost_eq, Nat.one_mul]
  rw [← h1, h2]
  exact Nat.le_refl _

/-- [linalg.algs.blas2.trmv]/3–4: Preconditions imply Mandates for
well-formed arguments (given a matching packed layout). -/
theorem trmv_mandates_of_expects (t : Triangle) (d : DiagonalStorage) (a : MVArgs α)
    (hA : a.A.WF) (hx : a.x.WF) (hy : a.y.WF) (hl : packedTriangleMatches a.A t = true)
    (h : (trmv t d).expects a) : (trmv t d).mandates a := by
  obtain ⟨h1, h2, h3, -⟩ := h
  refine ⟨hl, compat_of_extent_eq hA.1 hA.2 h1, compat_of_extent_eq hA.1 hy h2, ?_, ?_⟩
  · intro x' hx'; cases hx'; exact compat_of_extent_eq hA.1 hx (h3 _ rfl)
  · intro z' hz'; cases hz'

/-- [linalg.algs.blas2.trmv]/5 with [linalg.general]/4: the product only
depends on the triangle of `A` specified by `t`. -/
theorem trmv_only_triangle (t : Triangle) (d : DiagonalStorage) (a : MVArgs α)
    (e' : Nat → Nat → α) (h : AgreeOnTriangle t a.A.elem e') (y' : Vec α) :
    (trmv t d).effects a y' ↔ (trmv t d).effects { a with A := { a.A with elem := e' } } y' := by
  simp [trmv, triView_congr t d _ _ h]

section Examples

/-- [linalg.general]/4 example, `triangular_matrix_vector_2x2_product`: the
hand-written 2×2 product. -/
private def tri2x2 (m : Mat Int) (t : Triangle) (x : Vec Int) : List Int :=
  match t with
  | .lower => [m.elem 0 0 * x.elem 0, m.elem 1 0 * x.elem 0 + m.elem 1 1 * x.elem 1]
  | .upper => [m.elem 0 0 * x.elem 0 + m.elem 0 1 * x.elem 1, m.elem 1 1 * x.elem 1]

private def exM : Mat Int := .ofRows [[2, 3], [5, 7]]
private def exV : Vec Int := .ofList [11, 13]

-- "It would not be a precondition violation for the non-accessed matrix
-- element to be non-zero."
#guard (mulVec 2 (triView .lower .explicit exM.elem) exV.elem <$> [0, 1]) = tri2x2 exM .lower exV
#guard (mulVec 2 (triView .upper .explicit exM.elem) exV.elem <$> [0, 1]) = tri2x2 exM .upper exV
#guard ((trmvInPlaceImpl .upper .implicitUnit).run ⟨exM, exV⟩).toList = [50, 13]

end Examples

/-! ## [linalg.algs.blas2.trsv] -/

/-- `x'` solves `b = A x'` for the `n × n` matrix `a`. -/
def SolvesMV (n : Nat) (a : Nat → Nat → α) (x' b : Nat → α) : Prop :=
  ∀ i, i < n → mulVec n a x' i = b i

/-- Arguments `(A, b, x, divide)` of the out-of-place triangular solve; `x`
is the output object before the call. -/
structure TrsvArgs (α : Type) where
  A : Mat α
  b : Vec α
  x : Vec α
  divide : α → α → α

/-- Arguments `(A, b, divide)` of the in-place triangular solve. -/
structure TrsvInPlaceArgs (α : Type) where
  A : Mat α
  b : Vec α
  divide : α → α → α

/-- [linalg.algs.blas2.trsv]/3: Mandates common to all overloads; `x` is
given for the overloads that take an `x` parameter. -/
def trsvMandates (t : Triangle) (A : Mat α) (b : Vec α) (x : Option (Vec α)) : Prop :=
  packedTriangleMatches A t = true ∧ compat A.d0 A.d1 = true ∧ compat A.d0 b.dim = true ∧
  (∀ x', x = some x' → compat A.d0 x'.dim = true)

/-- [linalg.algs.blas2.trsv]/4: Preconditions common to all overloads. -/
def trsvExpects (A : Mat α) (b : Vec α) (x : Option (Vec α)) : Prop :=
  A.extent0 = A.extent1 ∧ A.extent0 = b.extent ∧ (∀ x', x = some x' → A.extent0 = x'.extent)

/-- [linalg.algs.blas2.trsv]/2–7:
`triangular_matrix_vector_solve(A, t, d, b, x, divide)`.
Effects (/6): computes a vector `x'` such that `b = A x'`, and assigns each
element of `x'` to the corresponding element of `x`; if no such `x'` exists,
the elements of `x` are valid but unspecified (no constraint beyond `x`
keeping its shape). Complexity (/7): `𝒪(A.extent(1) × b.extent(0))`. -/
def trsv (t : Triangle) (d : DiagonalStorage) : FnSpec (TrsvArgs α) (Vec α) where
  fn := .triangularMatrixVectorSolve
  mandates a := trsvMandates t a.A a.b (some a.x)
  expects a := trsvExpects a.A a.b (some a.x)
  effects a x' := x'.dim = a.x.dim ∧
    ((∃ s, SolvesMV a.A.extent0 (triView t d a.A.elem) s a.b.elem) →
      SolvesMV a.A.extent0 (triView t d a.A.elem) x'.elem a.b.elem)
  complexity a := a.A.extent1 * a.b.extent

/-- [linalg.algs.blas2.trsv]/8–9:
`triangular_matrix_vector_solve(A, t, d, b, x)` (without and with an
execution policy): "Effects: Equivalent to
`triangular_matrix_vector_solve(A, t, d, b, x, divides<void>{})`". -/
def trsvDefault [Div α] (t : Triangle) (d : DiagonalStorage) :
    FnSpec (Mat α × Vec α × Vec α) (Vec α) :=
  (trsv t d).comap fun (A, b, x) => ⟨A, b, x, fun u v => u / v⟩

/-- [linalg.algs.blas2.trsv]/10–12:
`triangular_matrix_vector_solve(A, t, d, b, divide)`, the in-place triangular
solve. Effects (/11): computes a vector `x'` such that `b = A x'`, and
assigns each element of `x'` to the corresponding element of `b`; if no such
`x'` exists, the elements of `b` are valid but unspecified. Complexity (/12):
`𝒪(A.extent(1) × b.extent(0))`. -/
def trsvInPlace (t : Triangle) (d : DiagonalStorage) : FnSpec (TrsvInPlaceArgs α) (Vec α) where
  fn := .triangularMatrixVectorSolve
  mandates a := trsvMandates t a.A a.b none
  expects a := trsvExpects a.A a.b none
  effects a b' := b'.dim = a.b.dim ∧
    ((∃ s, SolvesMV a.A.extent0 (triView t d a.A.elem) s a.b.elem) →
      SolvesMV a.A.extent0 (triView t d a.A.elem) b'.elem a.b.elem)
  complexity a := a.A.extent1 * a.b.extent

/-- [linalg.algs.blas2.trsv]/13–14:
`triangular_matrix_vector_solve(A, t, d, b)` (without and with an execution
policy): "Effects: Equivalent to
`triangular_matrix_vector_solve(A, t, d, b, divides<void>{})`". -/
def trsvInPlaceDefault [Div α] (t : Triangle) (d : DiagonalStorage) :
    FnSpec (Mat α × Vec α) (Vec α) :=
  (trsvInPlace t d).comap fun (A, b) => ⟨A, b, fun u v => u / v⟩

/-- Forward substitution for a lower triangular system: the list
`[x'₀, …, x'ₙ₋₁]` with `x'ᵢ = divide (bᵢ − Σ_{k<i} a[i,k]·x'ₖ) a[i,i]` (no
division when the diagonal is an implicit unit diagonal). -/
def forwardSubst [Sub α] (unit : Bool) (a : Nat → Nat → α) (b : Nat → α)
    (divide : α → α → α) : Nat → List α
  | 0 => []
  | i + 1 =>
    let xs := forwardSubst unit a b divide i
    let s := b i - sum i fun k => a i k * xs.getD k 0
    xs ++ [if unit then s else divide s (a i i)]

/-- Back substitution for an upper triangular system of size `n`:
`backSubst … m` is the list `[x'ₙ₋ₘ, …, x'ₙ₋₁]`. -/
def backSubst [Sub α] (unit : Bool) (n : Nat) (a : Nat → Nat → α) (b : Nat → α)
    (divide : α → α → α) : Nat → List α
  | 0 => []
  | m + 1 =>
    let xs := backSubst unit n a b divide m
    let i := n - m - 1
    let s := b i - sum m fun j => a i (i + 1 + j) * xs.getD j 0
    (if unit then s else divide s (a i i)) :: xs

/-- The triangular solve algorithm that the `divide` parameter of
[linalg.algs.blas2.trsv] is for: substitution in the order determined by
`t`, reading only the triangle `t` of `a` and, for
`implicit_unit_diagonal`, not the diagonal. -/
def triSolve [Sub α] (t : Triangle) (d : DiagonalStorage) (n : Nat) (a : Nat → Nat → α)
    (b : Nat → α) (divide : α → α → α) : Nat → α :=
  let unit := d == .implicitUnit
  let xs := match t with
    | .lower => forwardSubst unit a b divide n
    | .upper => backSubst unit n a b divide n
  fun i => xs.getD i 0

/-- Reference implementation of
`triangular_matrix_vector_solve(A, t, d, b, x, divide)`. -/
def trsvRun [Sub α] (t : Triangle) (d : DiagonalStorage) (a : TrsvArgs α) : Vec α :=
  a.x.assign (triSolve t d a.A.extent0 a.A.elem a.b.elem a.divide)

/-- Decidable check that `x'` solves the system (for `#guard`). -/
def solvesMVb [DecidableEq α] (n : Nat) (a : Nat → Nat → α) (x' b : Nat → α) : Bool :=
  (List.range n).all fun i => mulVec n a x' i == b i

theorem solvesMV_of_solvesMVb [DecidableEq α] (n : Nat) (a : Nat → Nat → α) (x' b : Nat → α)
    (h : solvesMVb n a x' b = true) : SolvesMV n a x' b := by
  intro i hi
  simp only [solvesMVb, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h i hi

section Examples

private def exL : Mat Rat := .ofRows [[2, 99, 99], [1, 4, 99], [3, 5, 8]]
private def exB : Vec Rat := .ofList [2, 9, 21]
private def out3 : Vec Rat := .ofList [0, 0, 0]

-- lower, explicit diagonal: only the lower triangle is read.
#guard (trsvRun .lower .explicit ⟨exL, exB, out3, (· / ·)⟩).toList = [1, 2, 1]
#guard solvesMVb 3 (triView .lower .explicit exL.elem)
  (trsvRun .lower .explicit ⟨exL, exB, out3, (· / ·)⟩).elem exB.elem
-- lower, implicit unit diagonal: the diagonal is not read either.
#guard solvesMVb 3 (triView .lower .implicitUnit exL.elem)
  (trsvRun .lower .implicitUnit ⟨exL, exB, out3, (· / ·)⟩).elem exB.elem
-- upper triangle of the transposed matrix.
#guard solvesMVb 3 (triView .upper .explicit exL.transposed.elem)
  (trsvRun .upper .explicit ⟨exL.transposed, exB, out3, (· / ·)⟩).elem exB.elem
#guard solvesMVb 3 (triView .upper .implicitUnit exL.transposed.elem)
  (trsvRun .upper .implicitUnit ⟨exL.transposed, exB, out3, (· / ·)⟩).elem exB.elem

end Examples

/-! ## [linalg.algs.blas2.rank1] -/

/-- Arguments `(x, y, A)` of `matrix_rank_1_update`; `A` is the output object
before the call. -/
structure Rank1Args (α : Type) where
  x : Vec α
  y : Vec α
  A : Mat α

/-- Arguments `(x, y, E, A)` of the updating `matrix_rank_1_update`. -/
structure Rank1UpdArgs (α : Type) where
  x : Vec α
  y : Vec α
  E : Mat α
  A : Mat α

/-- [linalg.algs.blas2.rank1]/1–6: `matrix_rank_1_update(x, y, A)`, the
overwriting nonsymmetric nonconjugated rank-1 update.
* Mandates (/2): *possibly-multipliable*`<OutMat, InVec2, InVec1>()`.
* Preconditions (/3): *multipliable*`(A, y, x)`.
* Complexity (/4): `𝒪(x.extent(0) × y.extent(0))`.
* Effects (/6): computes `A = x yᵀ`. -/
def matrixRank1Update : FnSpec (Rank1Args α) (Mat α) where
  fn := .matrixRank1Update
  mandates a := possiblyMultipliableMV a.A a.y a.x = true
  expects a := multipliableMV a.A a.y a.x = true
  effects a A' := A'.Assigned a.A (outer a.x.elem a.y.elem)
  complexity a := a.x.extent * a.y.extent

/-- [linalg.algs.blas2.rank1]/1–4,7–9: `matrix_rank_1_update(x, y, E, A)`,
the updating nonsymmetric nonconjugated rank-1 update.
* Mandates (/2): additionally *possibly-addable*`<OutMat, InMat, OutMat>()`.
* Preconditions (/3): additionally *addable*`(A, E, A)`.
* Effects (/8): computes `A = E + x yᵀ`.
* Remarks (/9): `A` may alias `E`. -/
def matrixRank1UpdateUpdating : FnSpec (Rank1UpdArgs α) (Mat α) where
  fn := .matrixRank1Update
  mandates a := possiblyMultipliableMV a.A a.y a.x = true ∧ possiblyAddableM a.A a.E a.A = true
  expects a := multipliableMV a.A a.y a.x = true ∧ addableM a.A a.E a.A = true
  effects a A' := A'.Assigned a.A fun i j => a.E.elem i j + outer a.x.elem a.y.elem i j
  complexity a := a.x.extent * a.y.extent
  mayAlias := [(.A, .E)]

/-- [linalg.algs.blas2.rank1]/10–11: `matrix_rank_1_update_c(x, y, A)`, the
overwriting nonsymmetric conjugated rank-1 update: "Effects: equivalent to
`matrix_rank_1_update(x, conjugated(y), A)`" (with the execution policy
forwarded for the other overload). -/
def matrixRank1UpdateC : FnSpec (Rank1Args α) (Mat α) :=
  { (matrixRank1Update (α := α)).comap fun a => { a with y := a.y.conjugated } with
    fn := .matrixRank1UpdateC }

/-- [linalg.algs.blas2.rank1]/12–13: `matrix_rank_1_update_c(x, y, E, A)`,
the updating nonsymmetric conjugated rank-1 update: "Effects: equivalent to
`matrix_rank_1_update(x, conjugated(y), E, A)`". -/
def matrixRank1UpdateCUpdating : FnSpec (Rank1UpdArgs α) (Mat α) :=
  { (matrixRank1UpdateUpdating (α := α)).comap fun a => { a with y := a.y.conjugated } with
    fn := .matrixRank1UpdateC }

/-- [linalg.algs.blas2.rank1]/11: unfolding the equivalence, the conjugated
update computes `A = x y^H`. -/
theorem matrixRank1UpdateC_effects (a : Rank1Args α) (A' : Mat α) :
    (matrixRank1UpdateC (α := α)).effects a A' ↔
    A'.Assigned a.A fun i j => a.x.elem i * conjIfNeeded (a.y.elem j) := Iff.rfl

/-- [linalg.algs.blas2.rank1]/2–3: Preconditions imply Mandates for
well-formed arguments. -/
theorem matrixRank1Update_mandates_of_expects (a : Rank1Args α) (hA : a.A.WF) (hx : a.x.WF)
    (hy : a.y.WF) (h : (matrixRank1Update (α := α)).expects a) :
    (matrixRank1Update (α := α)).mandates a :=
  possiblyMultipliableMV_of_multipliable hA hy hx h

/-- Reference implementation of `matrix_rank_1_update(x, y, A)`: one
multiplication per element. -/
def matrixRank1UpdateImpl : Impl (Rank1Args α) (Mat α) where
  run a := a.A.assign (outer a.x.elem a.y.elem)
  cost a := mulVecCost a.A.extent0 a.A.extent1

theorem matrixRank1UpdateImpl_conforms (a : Rank1Args α)
    (h : (matrixRank1Update (α := α)).expects a) :
    (matrixRank1Update (α := α)).effects a (matrixRank1UpdateImpl.run a) ∧
    (matrixRank1UpdateImpl (α := α)).cost a ≤ 1 * (matrixRank1Update (α := α)).complexity a := by
  refine ⟨Mat.assigned_assign _ _, ?_⟩
  simp only [matrixRank1Update, multipliableMV, Bool.and_eq_true, beq_iff_eq] at h
  simp [matrixRank1UpdateImpl, matrixRank1Update, mulVecCost_eq, h.1, h.2]

#guard (matrixRank1UpdateImpl.run
  ⟨.ofList [1, 2], .ofList [3, 4, 5], .ofRows [[0, 0, 0], [0, 0, 0]]⟩).toRows
  = [[(3 : Int), 4, 5], [6, 8, 10]]

/-! ## [linalg.algs.blas2.symherrank1] -/

/-- Whether a rank update is the `symmetric_…` or the `hermitian_…`
function. -/
inductive SymHerm where
  | symmetric | hermitian
  deriving Repr, DecidableEq, Inhabited

namespace SymHerm

/-- [linalg.algs.blas2.symherrank1]/3, [linalg.algs.blas2.rank2]/3,
[linalg.algs.blas3.rankk]/3, [linalg.algs.blas3.rank2k]/3: `t` applies to
accesses done through the parameter `E`. `F` only accesses the triangle of
`E` specified by `t`; diagonal elements are used as
*real-if-needed*`(E[i, i])` and off-triangle elements as
*conj-if-needed*`(E[j, i])` if the name of `F` starts with `hermitian`;
off-triangle elements are used as `E[j, i]` if it starts with `symmetric`. -/
def view (k : SymHerm) (t : Triangle) (e : Nat → Nat → α) : Nat → Nat → α :=
  match k with
  | .symmetric => symView t e
  | .hermitian => hermView t e

/-- Paragraph 3 of the rank-update subclauses: "`F` only accesses the
triangle of `E` specified by `t`". -/
theorem view_congr (k : SymHerm) (t : Triangle) (e e' : Nat → Nat → α)
    (h : AgreeOnTriangle t e e') : k.view t e = k.view t e' := by
  cases k
  · exact symView_congr t e e' h
  · exact hermView_congr t e e' h

/-- The scalar actually used for `alpha`: `alpha` for the symmetric
functions, *real-if-needed*`(alpha)` for the Hermitian ones
([linalg.algs.blas2.symherrank1]/8,10,13,15, [linalg.algs.blas3.rankk]/8–11). -/
def alpha (k : SymHerm) (a : α) : α :=
  match k with
  | .symmetric => a
  | .hermitian => realIfNeeded a

/-- `yᵀ` for the symmetric functions, `y^H` for the Hermitian ones: the
element that multiplies on the right. -/
def right (k : SymHerm) (a : α) : α :=
  match k with
  | .symmetric => a
  | .hermitian => conjIfNeeded a

end SymHerm

/-- Arguments `(alpha, x, A)` of the overwriting symmetric/Hermitian rank-1
update. -/
structure SymRank1Args (α : Type) where
  alpha : α
  x : Vec α
  A : Mat α

/-- Arguments `(alpha, x, E, A)` of the updating symmetric/Hermitian rank-1
update. -/
structure SymRank1UpdArgs (α : Type) where
  alpha : α
  x : Vec α
  E : Mat α
  A : Mat α

/-- [linalg.algs.blas2.symherrank1]/4: Mandates common to all functions; `E`
is given for the overloads with an `E` parameter. -/
def symRank1Mandates (t : Triangle) (A : Mat α) (x : Vec α) (E : Option (Mat α)) : Prop :=
  packedTriangleMatches A t = true ∧ compat A.d0 A.d1 = true ∧ compat A.d0 x.dim = true ∧
  (∀ E', E = some E' → possiblyAddableM A E' A = true)

/-- [linalg.algs.blas2.symherrank1]/5: Preconditions common to all
functions. -/
def symRank1Expects (A : Mat α) (x : Vec α) (E : Option (Mat α)) : Prop :=
  A.extent0 = A.extent1 ∧ A.extent0 = x.extent ∧ (∀ E', E = some E' → addableM A E' A = true)

/-- `α x xᵀ` (symmetric) or `α x x^H` with `α` made real (Hermitian). -/
def symRank1Value (k : SymHerm) (alpha : α) (x : Nat → α) (i j : Nat) : α :=
  k.alpha alpha * x i * k.right (x j)

/-- [linalg.algs.blas2.symherrank1]/2,4–8 (symmetric) and /2,4–6,12–13
(Hermitian): `symmetric_matrix_rank_1_update(alpha, x, A, t)` and
`hermitian_matrix_rank_1_update(alpha, x, A, t)`, the overwriting rank-1
update of the symmetric (Hermitian) matrix `A`, taking into account the
`Triangle` parameter that applies to `A`.
Effects (/8): computes `A = α x xᵀ` where `α` is `alpha`; (/13):
`A = α x x^H` where `α` is *real-if-needed*`(alpha)`.
Complexity (/6): `𝒪(x.extent(0) × x.extent(0))`. -/
def symmetricRank1Update (k : SymHerm) (t : Triangle) : FnSpec (SymRank1Args α) (Mat α) where
  fn := match k with
    | .symmetric => .symmetricMatrixRank1Update
    | .hermitian => .hermitianMatrixRank1Update
  mandates a := symRank1Mandates t a.A a.x none
  expects a := symRank1Expects a.A a.x none
  effects a A' := A'.AssignedTri t a.A (symRank1Value k a.alpha a.x.elem)
  complexity a := a.x.extent * a.x.extent

/-- [linalg.algs.blas2.symherrank1]/2–6,9–11 (symmetric) and /2–6,14–16
(Hermitian): `symmetric_matrix_rank_1_update(alpha, x, E, A, t)` and
`hermitian_matrix_rank_1_update(alpha, x, E, A, t)`, the updating rank-1
update using the symmetric (Hermitian) matrix `E`, taking into account the
`Triangle` parameter that applies to `A` and `E`.
Effects (/10): computes `A = E + α x xᵀ`; (/15): `A = E + α x x^H` with `α`
*real-if-needed*`(alpha)`. Remarks (/11, /16): `A` may alias `E`. -/
def symmetricRank1UpdateUpdating (k : SymHerm) (t : Triangle) :
    FnSpec (SymRank1UpdArgs α) (Mat α) where
  fn := match k with
    | .symmetric => .symmetricMatrixRank1Update
    | .hermitian => .hermitianMatrixRank1Update
  mandates a := symRank1Mandates t a.A a.x (some a.E)
  expects a := symRank1Expects a.A a.x (some a.E)
  effects a A' := A'.AssignedTri t a.A fun i j =>
    k.view t a.E.elem i j + symRank1Value k a.alpha a.x.elem i j
  complexity a := a.x.extent * a.x.extent
  mayAlias := [(.A, .E)]

/-- [linalg.algs.blas2.symherrank1]/3: the updating functions only access
the triangle of `E` specified by `t`. -/
theorem symmetricRank1UpdateUpdating_only_triangle (k : SymHerm) (t : Triangle)
    (a : SymRank1UpdArgs α) (e' : Nat → Nat → α) (h : AgreeOnTriangle t a.E.elem e')
    (A' : Mat α) :
    (symmetricRank1UpdateUpdating k t).effects a A' ↔
    (symmetricRank1UpdateUpdating k t).effects { a with E := { a.E with elem := e' } } A' := by
  simp [symmetricRank1UpdateUpdating, SymHerm.view_congr k t _ _ h]

/-- The name prefix of each function agrees with the access rule it is given
([linalg.algs.blas2.symherrank1]/3). -/
theorem symmetricRank1Update_prefix (k : SymHerm) (t : Triangle) :
    (symmetricRank1Update (α := α) k t).fn.namePrefix =
      (match k with | .symmetric => .symmetric | .hermitian => .hermitian) := by
  cases k <;> rfl

/-- Reference implementation of the updating symmetric/Hermitian rank-1
update. -/
def symmetricRank1UpdateUpdatingRun (k : SymHerm) (t : Triangle) (a : SymRank1UpdArgs α) :
    Mat α :=
  a.A.assignTri t fun i j => k.view t a.E.elem i j + symRank1Value k a.alpha a.x.elem i j

theorem symmetricRank1UpdateUpdatingRun_effects (k : SymHerm) (t : Triangle)
    (a : SymRank1UpdArgs α) :
    (symmetricRank1UpdateUpdating k t).effects a (symmetricRank1UpdateUpdatingRun k t a) :=
  Mat.assignedTri_assignTri _ _ _

section Examples

private def exE : Mat Int := .ofRows [[1, 2], [50, 3]]

-- The note of [linalg.algs.blas2.symherrank1]/1: with a scaling factor,
-- `A = A - x xᵀ` is expressible (here with `A` aliasing `E`); only the upper
-- triangle is written.
#guard (symmetricRank1UpdateUpdatingRun .symmetric .upper ⟨-1, .ofList [1, 2], exE, exE⟩).toRows
  = [[0, 0], [50, -1]]
#guard (symmetricRank1UpdateUpdatingRun .hermitian .lower
  ⟨⟨2, 9⟩, .ofList [⟨1, 0⟩, ⟨0, 1⟩], .ofRows [[⟨0, 0⟩, ⟨7, 7⟩], [⟨0, 0⟩, ⟨0, 0⟩]],
   .ofRows [[⟨0, 0⟩, ⟨7, 7⟩], [⟨0, 0⟩, ⟨0, 0⟩]]⟩).toRows
  = [[(⟨2, 0⟩ : GaussInt), ⟨7, 7⟩], [⟨0, 2⟩, ⟨2, 0⟩]]

end Examples

/-! ## [linalg.algs.blas2.rank2] -/

/-- [linalg.algs.blas2.rank2]/4: Mandates common to all functions; `E` is
given for the overloads with an `E` parameter (the function then has an
`InMat` template parameter). -/
def rank2Mandates (t : Triangle) (A : Mat α) (x y : Vec α) (E : Option (Mat α)) : Prop :=
  packedTriangleMatches A t = true ∧
  (∀ E', E = some E' → packedTriangleMatches E' t = true) ∧
  compat A.d0 A.d1 = true ∧
  possiblyMultipliableMV A x y = true ∧
  (∀ E', E = some E' → possiblyAddableM A E' A = true)

/-- [linalg.algs.blas2.rank2]/5: Preconditions common to all functions. -/
def rank2Expects (A : Mat α) (x y : Vec α) (E : Option (Mat α)) : Prop :=
  A.extent0 = A.extent1 ∧ multipliableMV A x y = true ∧
  (∀ E', E = some E' → addableM A E' A = true)

/-- `x yᵀ + y xᵀ` (symmetric) or `x y^H + y x^H` (Hermitian). -/
def rank2Value (k : SymHerm) (x y : Nat → α) (i j : Nat) : α :=
  x i * k.right (y j) + y i * k.right (x j)

/-- [linalg.algs.blas2.rank2]/2,4–8 (symmetric) and /2,4–6,12–13
(Hermitian): `symmetric_matrix_rank_2_update(x, y, A, t)` and
`hermitian_matrix_rank_2_update(x, y, A, t)`, the overwriting rank-2 update
of the symmetric (Hermitian) matrix `A`, taking into account the `Triangle`
parameter that applies to `A`.
Effects (/8): computes `A = x yᵀ + y xᵀ`; (/13): `A = x y^H + y x^H`.
Complexity (/6): `𝒪(x.extent(0) × y.extent(0))`. -/
def symmetricRank2Update (k : SymHerm) (t : Triangle) : FnSpec (Rank1Args α) (Mat α) where
  fn := match k with
    | .symmetric => .symmetricMatrixRank2Update
    | .hermitian => .hermitianMatrixRank2Update
  mandates a := rank2Mandates t a.A a.x a.y none
  expects a := rank2Expects a.A a.x a.y none
  effects a A' := A'.AssignedTri t a.A (rank2Value k a.x.elem a.y.elem)
  complexity a := a.x.extent * a.y.extent

/-- [linalg.algs.blas2.rank2]/2–6,9–11 (symmetric) and /2–6,14–16
(Hermitian): `symmetric_matrix_rank_2_update(x, y, E, A, t)` and
`hermitian_matrix_rank_2_update(x, y, E, A, t)`, the updating rank-2 update
using the symmetric (Hermitian) matrix `E`.
Effects (/10): computes `A = E + x yᵀ + y xᵀ`; (/15):
`A = E + x y^H + y x^H`. Remarks (/11, /16): `A` may alias `E`. -/
def symmetricRank2UpdateUpdating (k : SymHerm) (t : Triangle) :
    FnSpec (Rank1UpdArgs α) (Mat α) where
  fn := match k with
    | .symmetric => .symmetricMatrixRank2Update
    | .hermitian => .hermitianMatrixRank2Update
  mandates a := rank2Mandates t a.A a.x a.y (some a.E)
  expects a := rank2Expects a.A a.x a.y (some a.E)
  effects a A' := A'.AssignedTri t a.A fun i j =>
    k.view t a.E.elem i j + rank2Value k a.x.elem a.y.elem i j
  complexity a := a.x.extent * a.y.extent
  mayAlias := [(.A, .E)]

/-- [linalg.algs.blas2.rank2]/3: the updating functions only access the
triangle of `E` specified by `t`. -/
theorem symmetricRank2UpdateUpdating_only_triangle (k : SymHerm) (t : Triangle)
    (a : Rank1UpdArgs α) (e' : Nat → Nat → α) (h : AgreeOnTriangle t a.E.elem e')
    (A' : Mat α) :
    (symmetricRank2UpdateUpdating k t).effects a A' ↔
    (symmetricRank2UpdateUpdating k t).effects { a with E := { a.E with elem := e' } } A' := by
  simp [symmetricRank2UpdateUpdating, SymHerm.view_congr k t _ _ h]

omit [Scalar α] in
/-- [linalg.algs.blas2.rank2]/5: the Preconditions force `x`, `y` and both
extents of `A` to have the same size. -/
theorem rank2Expects_extents (A : Mat α) (x y : Vec α) (E : Option (Mat α))
    (h : rank2Expects A x y E) : x.extent = A.extent0 ∧ y.extent = A.extent0 := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [multipliableMV, Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨by rw [h1]; exact h2.2.symm, h2.1⟩

/-- Reference implementation of the overwriting rank-2 update. -/
def symmetricRank2UpdateRun (k : SymHerm) (t : Triangle) (a : Rank1Args α) : Mat α :=
  a.A.assignTri t (rank2Value k a.x.elem a.y.elem)

theorem symmetricRank2UpdateRun_effects (k : SymHerm) (t : Triangle) (a : Rank1Args α) :
    (symmetricRank2Update k t).effects a (symmetricRank2UpdateRun k t a) :=
  Mat.assignedTri_assignTri _ _ _

#guard (symmetricRank2UpdateRun .symmetric .lower
  ⟨.ofList [1, 2], .ofList [3, 4], .ofRows [[0, 77], [0, 0]]⟩).toRows
  = [[(6 : Int), 77], [10, 16]]

end CppStd.Numerics.Part07
