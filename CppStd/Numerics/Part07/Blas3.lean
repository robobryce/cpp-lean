import CppStd.Numerics.Part07.Blas2

/-!
# [linalg.algs.blas3] BLAS 3 algorithms

Each `FnSpec` below covers a pair of overloads (without and with an
`ExecutionPolicy`), which the draft specifies together.
-/

namespace CppStd.Numerics.Part07

variable {α : Type} [Scalar α]

/-! ## Argument records -/

/-- Arguments `(A, B, C)` of a matrix-matrix product; `C` is the output
object before the call. -/
structure MMArgs (α : Type) where
  A : Mat α
  B : Mat α
  C : Mat α

/-- Arguments `(A, B, E, C)` of an updating matrix-matrix product. -/
structure MMUpdArgs (α : Type) where
  A : Mat α
  B : Mat α
  E : Mat α
  C : Mat α

/-- Arguments `(A, C)` of an in-place matrix-matrix operation. -/
structure MMInPlaceArgs (α : Type) where
  A : Mat α
  C : Mat α

/-! ## [linalg.algs.blas3.gemm] -/

/-- [linalg.algs.blas3.gemm]/1–6: `matrix_product(A, B, C)`.
* Mandates (/3): *possibly-multipliable*`<decltype(A), decltype(B), decltype(C)>()`.
* Preconditions (/4): *multipliable*`(A, B, C)`.
* Complexity (/5): `𝒪(A.extent(0) × A.extent(1) × B.extent(1))`.
* Effects (/6): computes `C = A B`. -/
def matrixProduct : FnSpec (MMArgs α) (Mat α) where
  fn := .matrixProduct
  mandates a := possiblyMultipliableMM a.A a.B a.C = true
  expects a := multipliableMM a.A a.B a.C = true
  effects a C' := C'.Assigned a.C (matMul a.A.extent1 a.A.elem a.B.elem)
  complexity a := a.A.extent0 * a.A.extent1 * a.B.extent1

/-- [linalg.algs.blas3.gemm]/2–5,7–10: `matrix_product(A, B, E, C)`.
* Mandates (/7): additionally *possibly-addable*`<InMat3, InMat3, OutMat>()`.
* Preconditions (/8): additionally *addable*`(E, E, C)`.
* Effects (/9): computes `C = E + A B`.
* Remarks (/10): `C` may alias `E`. -/
def matrixProductUpdating : FnSpec (MMUpdArgs α) (Mat α) where
  fn := .matrixProduct
  mandates a := possiblyMultipliableMM a.A a.B a.C = true ∧ possiblyAddableM a.E a.E a.C = true
  expects a := multipliableMM a.A a.B a.C = true ∧ addableM a.E a.E a.C = true
  effects a C' := C'.Assigned a.C fun i j =>
    a.E.elem i j + matMul a.A.extent1 a.A.elem a.B.elem i j
  complexity a := a.A.extent0 * a.A.extent1 * a.B.extent1
  mayAlias := [(.C, .E)]

/-- Reference implementation of `matrix_product(A, B, C)`: evaluate the
defining sums; one multiplication per term. -/
def matrixProductImpl : Impl (MMArgs α) (Mat α) where
  run a := a.C.assign (matMul a.A.extent1 a.A.elem a.B.elem)
  cost a := matMulCost a.C.extent0 a.A.extent1 a.C.extent1

/-- The reference implementation satisfies *Effects* and *Complexity* of
[linalg.algs.blas3.gemm]/5–6 on calls that satisfy the Preconditions. -/
theorem matrixProductImpl_conforms (a : MMArgs α) (h : (matrixProduct (α := α)).expects a) :
    (matrixProduct (α := α)).effects a (matrixProductImpl.run a) ∧
    (matrixProductImpl (α := α)).cost a ≤ 1 * (matrixProduct (α := α)).complexity a := by
  refine ⟨Mat.assigned_assign _ _, ?_⟩
  simp only [matrixProduct, multipliableMM, Bool.and_eq_true, beq_iff_eq] at h
  simp [matrixProductImpl, matrixProduct, matMulCost_eq, h.1.1, h.1.2]

/-- [linalg.algs.blas3.gemm]/3–4: Preconditions imply Mandates for
well-formed arguments. -/
theorem matrixProduct_mandates_of_expects (a : MMArgs α) (hA : a.A.WF) (hB : a.B.WF)
    (hC : a.C.WF) (h : (matrixProduct (α := α)).expects a) :
    (matrixProduct (α := α)).mandates a :=
  possiblyMultipliableMM_of_multipliable hA hB hC h

/-- [linalg.algs.blas3.gemm]/7–8: likewise for the updating overloads. -/
theorem matrixProductUpdating_mandates_of_expects (a : MMUpdArgs α) (hA : a.A.WF)
    (hB : a.B.WF) (hC : a.C.WF) (hE : a.E.WF) (h : (matrixProductUpdating (α := α)).expects a) :
    (matrixProductUpdating (α := α)).mandates a :=
  ⟨possiblyMultipliableMM_of_multipliable hA hB hC h.1,
   possiblyAddableM_of_addable hE hE hC h.2⟩

#guard (matrixProductImpl.run
  ⟨.ofRows [[1, 2], [3, 4]], .ofRows [[5, 6], [7, 8]], .ofRows [[0, 0], [0, 0]]⟩).toRows
  = [[(19 : Int), 22], [43, 50]]

/-! ## [linalg.algs.blas3.xxmm] -/

/-- The three function families of [linalg.algs.blas3.xxmm] with their tag
parameters: `symmetric_matrix_product(…, t, …)`,
`hermitian_matrix_product(…, t, …)`, `triangular_matrix_product(…, t, d, …)`. -/
inductive StructKind where
  | symmetric (t : Triangle)
  | hermitian (t : Triangle)
  | triangular (t : Triangle) (d : DiagonalStorage)
  deriving Repr, DecidableEq

namespace StructKind

/-- The function name. -/
def fn : StructKind → Fn
  | .symmetric _ => .symmetricMatrixProduct
  | .hermitian _ => .hermitianMatrixProduct
  | .triangular .. => .triangularMatrixProduct

/-- The `Triangle` argument. -/
def triangle : StructKind → Triangle
  | .symmetric t | .hermitian t | .triangular t _ => t

/-- [linalg.algs.blas3.xxmm]/6,10,14,19 with [linalg.general]/4: the
`Triangle` and `DiagonalStorage` (if applicable) parameters apply to the
symmetric, Hermitian, or triangular (respectively) matrix. -/
def view (k : StructKind) (m : Nat → Nat → α) : Nat → Nat → α :=
  match k with
  | .symmetric t => symView t m
  | .hermitian t => hermView t m
  | .triangular t d => triView t d m

theorem view_congr (k : StructKind) (m m' : Nat → Nat → α)
    (h : AgreeOnTriangle k.triangle m m') : k.view m = k.view m' := by
  cases k with
  | symmetric t => exact symView_congr t m m' h
  | hermitian t => exact hermView_congr t m m' h
  | triangular t d => exact triView_congr t d m m' h

/-- The name prefix of the function agrees with the access rule. -/
theorem fn_namePrefix (k : StructKind) :
    k.fn.namePrefix = (match k with
      | .symmetric _ => .symmetric | .hermitian _ => .hermitian | .triangular .. => .triangular) := by
  cases k <;> rfl

end StructKind

/-- Which operand of the product the `Triangle` (and `DiagonalStorage`)
parameters apply to: `A` for the overloads `f(A, t, [d,] B, …)`
([linalg.algs.blas3.xxmm]/6–9, 14–18), `B` for the overloads
`f(A, B, t, [d,] …)` (/10–13, 19–23). -/
inductive Side where
  | left | right
  deriving Repr, DecidableEq, Inhabited

/-- The operand that the tags apply to. -/
def Side.pick (s : Side) (A B : Mat α) : Mat α :=
  match s with
  | .left => A
  | .right => B

/-- The product `A B` with the structured operand read through its view. -/
def structuredProduct (k : StructKind) (s : Side) (A B : Mat α) : Nat → Nat → α :=
  match s with
  | .left => matMul A.extent1 (k.view A.elem) B.elem
  | .right => matMul A.extent1 A.elem (k.view B.elem)

/-- [linalg.algs.blas3.xxmm]/1–13: `symmetric_matrix_product`,
`hermitian_matrix_product`, `triangular_matrix_product` with output `C` and
the structured matrix `A` (`side = .left`, /6–9) or `B` (`side = .right`,
/10–13).
* Mandates: (/3) *possibly-multipliable*`<decltype(A), decltype(B), decltype(C)>()`;
  (/7, /11) a packed structured operand has the function's `Triangle`, and
  *compatible-static-extents* of its two extents.
* Preconditions: (/4) *multipliable*`(A, B, C)`; (/8, /12) the structured
  operand is square.
* Effects (/9, /13): computes `C = A B`.
* Complexity (/5): `𝒪(A.extent(0) × A.extent(1) × B.extent(1))`. -/
def structuredMatrixProduct (k : StructKind) (s : Side) : FnSpec (MMArgs α) (Mat α) where
  fn := k.fn
  mandates a := possiblyMultipliableMM a.A a.B a.C = true ∧
    packedTriangleMatches (s.pick a.A a.B) k.triangle = true ∧
    compat (s.pick a.A a.B).d0 (s.pick a.A a.B).d1 = true
  expects a := multipliableMM a.A a.B a.C = true ∧
    (s.pick a.A a.B).extent0 = (s.pick a.A a.B).extent1
  effects a C' := C'.Assigned a.C (structuredProduct k s a.A a.B)
  complexity a := a.A.extent0 * a.A.extent1 * a.B.extent1

/-- [linalg.algs.blas3.xxmm]/1–5,14–23: the "potentially overwriting
matrix-matrix multiply-add" overloads with an `E` parameter, with the
structured matrix `A` (`side = .left`, /14–18) or `B` (`side = .right`,
/19–23).
* Mandates: (/3) additionally *possibly-addable*`<decltype(E), decltype(E), decltype(C)>()`;
  (/15, /20) as for the overwriting overloads.
* Preconditions: (/4) additionally *addable*`(E, E, C)`; (/16, /21) squareness.
* Effects (/17, /22): computes `C = E + A B`.
* Remarks (/18, /23): `C` may alias `E`. -/
def structuredMatrixProductUpdating (k : StructKind) (s : Side) :
    FnSpec (MMUpdArgs α) (Mat α) where
  fn := k.fn
  mandates a := possiblyMultipliableMM a.A a.B a.C = true ∧
    possiblyAddableM a.E a.E a.C = true ∧
    packedTriangleMatches (s.pick a.A a.B) k.triangle = true ∧
    compat (s.pick a.A a.B).d0 (s.pick a.A a.B).d1 = true
  expects a := multipliableMM a.A a.B a.C = true ∧ addableM a.E a.E a.C = true ∧
    (s.pick a.A a.B).extent0 = (s.pick a.A a.B).extent1
  effects a C' := C'.Assigned a.C fun i j =>
    a.E.elem i j + structuredProduct k s a.A a.B i j
  complexity a := a.A.extent0 * a.A.extent1 * a.B.extent1
  mayAlias := [(.C, .E)]

/-- [linalg.algs.blas3.xxmm]/6,10 with [linalg.general]/4: the product only
depends on the triangle of the structured operand that `t` specifies. -/
theorem structuredProduct_only_triangle (k : StructKind) (A B : Mat α) (e' : Nat → Nat → α)
    (h : AgreeOnTriangle k.triangle A.elem e') :
    structuredProduct k .left A B = structuredProduct k .left { A with elem := e' } B := by
  simp [structuredProduct, k.view_congr _ _ h]

/-- [linalg.algs.blas3.xxmm]/3–4,7–8: Preconditions imply Mandates for
well-formed arguments with a matching packed layout. -/
theorem structuredMatrixProduct_mandates_of_expects (k : StructKind) (s : Side)
    (a : MMArgs α) (hA : a.A.WF) (hB : a.B.WF) (hC : a.C.WF)
    (hl : packedTriangleMatches (s.pick a.A a.B) k.triangle = true)
    (h : (structuredMatrixProduct k s).expects a) : (structuredMatrixProduct k s).mandates a := by
  refine ⟨possiblyMultipliableMM_of_multipliable hA hB hC h.1, hl, ?_⟩
  cases s
  · exact compat_of_extent_eq hA.1 hA.2 h.2
  · exact compat_of_extent_eq hB.1 hB.2 h.2

/-- Reference implementation of the overwriting structured products. -/
def structuredMatrixProductRun (k : StructKind) (s : Side) (a : MMArgs α) : Mat α :=
  a.C.assign (structuredProduct k s a.A a.B)

theorem structuredMatrixProductRun_effects (k : StructKind) (s : Side) (a : MMArgs α) :
    (structuredMatrixProduct k s).effects a (structuredMatrixProductRun k s a) :=
  Mat.assigned_assign _ _

section Examples

private def z22 : Mat Int := .ofRows [[0, 0], [0, 0]]
private def sA : Mat Int := .ofRows [[1, 2], [99, 3]]
private def gB : Mat Int := .ofRows [[1, 0], [0, 1]]

#guard (structuredMatrixProductRun (.symmetric .upper) .left ⟨sA, gB, z22⟩).toRows
  = [[1, 2], [2, 3]]
#guard (structuredMatrixProductRun (.triangular .upper .explicit) .left ⟨sA, gB, z22⟩).toRows
  = [[1, 2], [0, 3]]
#guard (structuredMatrixProductRun (.triangular .lower .implicitUnit) .right ⟨gB, sA, z22⟩).toRows
  = [[1, 0], [99, 1]]

end Examples

/-! ## [linalg.algs.blas3.trmm] -/

/-- [linalg.algs.blas3.trmm]/1–5:
`triangular_matrix_left_product(A, t, d, C)`, the in-place matrix-matrix
multiply with the triangular matrix `A` on the left (/1: taking into account
the `Triangle` and `DiagonalStorage` parameters that apply to `A`).
* Mandates (/2): packed `InMat` has the function's `Triangle`;
  *possibly-multipliable*`<InMat, InOutMat, InOutMat>()`;
  *compatible-static-extents*`<InMat, InMat>(0, 1)`.
* Preconditions (/3): *multipliable*`(A, C, C)`; `A.extent(0) == A.extent(1)`.
* Effects (/4): computes a matrix `C'` such that `C' = A C` and assigns each
  element of `C'` to the corresponding element of `C`.
* Complexity (/5): `𝒪(A.extent(0) × A.extent(1) × C.extent(0))`. -/
def triangularMatrixLeftProduct (t : Triangle) (d : DiagonalStorage) :
    FnSpec (MMInPlaceArgs α) (Mat α) where
  fn := .triangularMatrixLeftProduct
  mandates a := packedTriangleMatches a.A t = true ∧
    possiblyMultipliableMM a.A a.C a.C = true ∧ compat a.A.d0 a.A.d1 = true
  expects a := multipliableMM a.A a.C a.C = true ∧ a.A.extent0 = a.A.extent1
  effects a C' := C'.Assigned a.C (matMul a.A.extent1 (triView t d a.A.elem) a.C.elem)
  complexity a := a.A.extent0 * a.A.extent1 * a.C.extent0

/-- [linalg.algs.blas3.trmm]/1,6–9:
`triangular_matrix_right_product(A, t, d, C)`, the in-place matrix-matrix
multiply with the triangular matrix `A` on the right.
* Mandates (/6): packed `InMat` has the function's `Triangle`;
  *possibly-multipliable*`<InOutMat, InMat, InOutMat>()`;
  *compatible-static-extents*`<InMat, InMat>(0, 1)`.
* Preconditions (/7): *multipliable*`(C, A, C)`; `A.extent(0) == A.extent(1)`.
* Effects (/8): computes a matrix `C'` such that `C' = C A` and assigns each
  element of `C'` to the corresponding element of `C`.
* Complexity (/9): `𝒪(A.extent(0) × A.extent(1) × C.extent(0))`. -/
def triangularMatrixRightProduct (t : Triangle) (d : DiagonalStorage) :
    FnSpec (MMInPlaceArgs α) (Mat α) where
  fn := .triangularMatrixRightProduct
  mandates a := packedTriangleMatches a.A t = true ∧
    possiblyMultipliableMM a.C a.A a.C = true ∧ compat a.A.d0 a.A.d1 = true
  expects a := multipliableMM a.C a.A a.C = true ∧ a.A.extent0 = a.A.extent1
  effects a C' := C'.Assigned a.C (matMul a.C.extent1 a.C.elem (triView t d a.A.elem))
  complexity a := a.A.extent0 * a.A.extent1 * a.C.extent0

/-- Reference implementation of [linalg.algs.blas3.trmm]/4: `C' = A C` is
computed from the value of `C` before the call and then assigned. -/
def triangularMatrixLeftProductImpl (t : Triangle) (d : DiagonalStorage) :
    Impl (MMInPlaceArgs α) (Mat α) where
  run a := a.C.assign (matMul a.A.extent1 (triView t d a.A.elem) a.C.elem)
  cost a := matMulCost a.C.extent0 a.A.extent1 a.C.extent1

/-- Reference implementation of [linalg.algs.blas3.trmm]/8. -/
def triangularMatrixRightProductRun (t : Triangle) (d : DiagonalStorage)
    (a : MMInPlaceArgs α) : Mat α :=
  a.C.assign (matMul a.C.extent1 a.C.elem (triView t d a.A.elem))

theorem triangularMatrixLeftProductImpl_effects (t : Triangle) (d : DiagonalStorage)
    (a : MMInPlaceArgs α) :
    (triangularMatrixLeftProduct t d).effects a ((triangularMatrixLeftProductImpl t d).run a) :=
  Mat.assigned_assign _ _

theorem triangularMatrixRightProductRun_effects (t : Triangle) (d : DiagonalStorage)
    (a : MMInPlaceArgs α) :
    (triangularMatrixRightProduct t d).effects a (triangularMatrixRightProductRun t d a) :=
  Mat.assigned_assign _ _

/-- [linalg.algs.blas3.trmm]/3: the Preconditions of the left product make
`C` have as many rows as `A`. -/
theorem triangularMatrixLeftProduct_rows (t : Triangle) (d : DiagonalStorage)
    (a : MMInPlaceArgs α) (h : (triangularMatrixLeftProduct t d).expects a) :
    a.C.extent0 = a.A.extent0 := by
  obtain ⟨h1, h2⟩ := h
  simp only [multipliableMM, Bool.and_eq_true, beq_iff_eq] at h1
  rw [h2]; exact h1.2.symm

#guard ((triangularMatrixLeftProductImpl .lower .explicit).run
  ⟨.ofRows [[1, 9], [2, 3]], .ofRows [[1, 1], [1, 1]]⟩).toRows = [[(1 : Int), 1], [5, 5]]
#guard (triangularMatrixRightProductRun .lower .explicit
  ⟨.ofRows [[1, 9], [2, 3]], .ofRows [[1, 1], [1, 1]]⟩).toRows = [[(3 : Int), 3], [3, 3]]

/-! ## [linalg.algs.blas3.rankk] -/

/-- Arguments `(alpha, A, C)` of the overwriting rank-k update. -/
structure RankKArgs (α : Type) where
  alpha : α
  A : Mat α
  C : Mat α

/-- Arguments `(alpha, A, E, C)` of the updating rank-k update. -/
structure RankKUpdArgs (α : Type) where
  alpha : α
  A : Mat α
  E : Mat α
  C : Mat α

/-- [linalg.algs.blas3.rankk]/4: Mandates; `E` is given for the overloads
with an `E` parameter (which have an `InMat2` template parameter). -/
def rankKMandates (t : Triangle) (A C : Mat α) (E : Option (Mat α)) : Prop :=
  packedTriangleMatches C t = true ∧
  (∀ E', E = some E' → packedTriangleMatches E' t = true) ∧
  possiblyMultipliableMM A A.transposed C = true ∧
  (∀ E', E = some E' → possiblyAddableM C E' C = true)

/-- [linalg.algs.blas3.rankk]/5: Preconditions. -/
def rankKExpects (A C : Mat α) (E : Option (Mat α)) : Prop :=
  multipliableMM A A.transposed C = true ∧ (∀ E', E = some E' → addableM C E' C = true)

omit [Scalar α] in
/-- [linalg.algs.blas3.rankk]/5, note: "This implies that `C` is square." -/
theorem rankKExpects_square (A C : Mat α) (E : Option (Mat α)) (h : rankKExpects A C E) :
    C.extent0 = C.extent1 := by
  have h1 := h.1
  simp only [multipliableMM, Mat.transposed, Bool.and_eq_true, beq_iff_eq] at h1
  exact h1.1.1.trans h1.1.2.symm

/-- `α A Aᵀ` (symmetric) or `α A A^H` with `α` made real (Hermitian), for
`A` with `n` columns. -/
def rankKValue (k : SymHerm) (alpha : α) (n : Nat) (a : Nat → Nat → α) (i j : Nat) : α :=
  k.alpha alpha * sum n fun l => a i l * k.right (a j l)

/-- [linalg.algs.blas3.rankk]/1–2,4–9: `symmetric_matrix_rank_k_update(alpha, A, C, t)`
and `hermitian_matrix_rank_k_update(alpha, A, C, t)`.
Effects: (/8) computes `C = α A Aᵀ` where `α` is `alpha`; (/9)
`C = α A A^H` where `α` is *real-if-needed*`(alpha)`.
Complexity (/6): `𝒪(A.extent(0) × A.extent(1) × A.extent(0))`. -/
def symmetricRankKUpdate (k : SymHerm) (t : Triangle) : FnSpec (RankKArgs α) (Mat α) where
  fn := match k with
    | .symmetric => .symmetricMatrixRankKUpdate
    | .hermitian => .hermitianMatrixRankKUpdate
  mandates a := rankKMandates t a.A a.C none
  expects a := rankKExpects a.A a.C none
  effects a C' := C'.AssignedTri t a.C (rankKValue k a.alpha a.A.extent1 a.A.elem)
  complexity a := a.A.extent0 * a.A.extent1 * a.A.extent0

/-- [linalg.algs.blas3.rankk]/1–7,10–11:
`symmetric_matrix_rank_k_update(alpha, A, E, C, t)` and
`hermitian_matrix_rank_k_update(alpha, A, E, C, t)`.
Effects: (/10) computes `C = E + α A Aᵀ`; (/11) `C = E + α A A^H` with `α`
*real-if-needed*`(alpha)`. Remarks (/7): `C` may alias `E`. -/
def symmetricRankKUpdateUpdating (k : SymHerm) (t : Triangle) :
    FnSpec (RankKUpdArgs α) (Mat α) where
  fn := match k with
    | .symmetric => .symmetricMatrixRankKUpdate
    | .hermitian => .hermitianMatrixRankKUpdate
  mandates a := rankKMandates t a.A a.C (some a.E)
  expects a := rankKExpects a.A a.C (some a.E)
  effects a C' := C'.AssignedTri t a.C fun i j =>
    k.view t a.E.elem i j + rankKValue k a.alpha a.A.extent1 a.A.elem i j
  complexity a := a.A.extent0 * a.A.extent1 * a.A.extent0
  mayAlias := [(.C, .E)]

/-- [linalg.algs.blas3.rankk]/3: the updating functions only access the
triangle of `E` specified by `t`. -/
theorem symmetricRankKUpdateUpdating_only_triangle (k : SymHerm) (t : Triangle)
    (a : RankKUpdArgs α) (e' : Nat → Nat → α) (h : AgreeOnTriangle t a.E.elem e')
    (C' : Mat α) :
    (symmetricRankKUpdateUpdating k t).effects a C' ↔
    (symmetricRankKUpdateUpdating k t).effects { a with E := { a.E with elem := e' } } C' := by
  simp [symmetricRankKUpdateUpdating, SymHerm.view_congr k t _ _ h]

/-- Reference implementation of the updating rank-k update. -/
def symmetricRankKUpdateUpdatingRun (k : SymHerm) (t : Triangle) (a : RankKUpdArgs α) : Mat α :=
  a.C.assignTri t fun i j =>
    k.view t a.E.elem i j + rankKValue k a.alpha a.A.extent1 a.A.elem i j

theorem symmetricRankKUpdateUpdatingRun_effects (k : SymHerm) (t : Triangle)
    (a : RankKUpdArgs α) :
    (symmetricRankKUpdateUpdating k t).effects a (symmetricRankKUpdateUpdatingRun k t a) :=
  Mat.assignedTri_assignTri _ _ _

#guard (symmetricRankKUpdateUpdatingRun .symmetric .upper
  ⟨2, .ofRows [[1, 2, 3], [4, 5, 6]], .ofRows [[1, 1], [5, 1]], .ofRows [[0, 0], [7, 0]]⟩).toRows
  = [[(29 : Int), 65], [7, 155]]

/-! ## [linalg.algs.blas3.rank2k] -/

/-- [linalg.algs.blas3.rank2k]/4: Mandates; `E` is given for the overloads
with an `E` parameter (which have an `InMat3` template parameter). -/
def rank2kMandates (t : Triangle) (A B C : Mat α) (E : Option (Mat α)) : Prop :=
  packedTriangleMatches C t = true ∧
  (∀ E', E = some E' → packedTriangleMatches E' t = true) ∧
  possiblyMultipliableMM A B.transposed C = true ∧
  possiblyMultipliableMM B A.transposed C = true ∧
  (∀ E', E = some E' → possiblyAddableM C E' C = true)

/-- [linalg.algs.blas3.rank2k]/5: Preconditions. -/
def rank2kExpects (A B C : Mat α) (E : Option (Mat α)) : Prop :=
  multipliableMM A B.transposed C = true ∧ multipliableMM B A.transposed C = true ∧
  (∀ E', E = some E' → addableM C E' C = true)

omit [Scalar α] in
/-- [linalg.algs.blas3.rank2k]/5, note: "This and the previous imply that `C`
is square." -/
theorem rank2kExpects_square (A B C : Mat α) (E : Option (Mat α))
    (h : rank2kExpects A B C E) : C.extent0 = C.extent1 := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [multipliableMM, Mat.transposed, Bool.and_eq_true, beq_iff_eq] at h1 h2
  exact h1.1.1.trans h2.1.2.symm

/-- `A Bᵀ + B Aᵀ` (symmetric) or `A B^H + B A^H` (Hermitian), for `A`, `B`
with `n` columns. -/
def rank2kValue (k : SymHerm) (n : Nat) (a b : Nat → Nat → α) (i j : Nat) : α :=
  (sum n fun l => a i l * k.right (b j l)) + sum n fun l => b i l * k.right (a j l)

/-- [linalg.algs.blas3.rank2k]/1–2,4–9: `symmetric_matrix_rank_2k_update(A, B, C, t)`
and `hermitian_matrix_rank_2k_update(A, B, C, t)`.
Effects: (/8) computes `C = A Bᵀ + B Aᵀ`; (/9) `C = A B^H + B A^H`.
Complexity (/6): `𝒪(A.extent(0) × A.extent(1) × B.extent(0))`. -/
def symmetricRank2kUpdate (k : SymHerm) (t : Triangle) : FnSpec (MMArgs α) (Mat α) where
  fn := match k with
    | .symmetric => .symmetricMatrixRank2kUpdate
    | .hermitian => .hermitianMatrixRank2kUpdate
  mandates a := rank2kMandates t a.A a.B a.C none
  expects a := rank2kExpects a.A a.B a.C none
  effects a C' := C'.AssignedTri t a.C (rank2kValue k a.A.extent1 a.A.elem a.B.elem)
  complexity a := a.A.extent0 * a.A.extent1 * a.B.extent0

/-- [linalg.algs.blas3.rank2k]/1–7,10–11:
`symmetric_matrix_rank_2k_update(A, B, E, C, t)` and
`hermitian_matrix_rank_2k_update(A, B, E, C, t)`.
Effects: (/10) computes `C = E + A Bᵀ + B Aᵀ`; (/11)
`C = E + A B^H + B A^H`. Remarks (/7): `C` may alias `E`. -/
def symmetricRank2kUpdateUpdating (k : SymHerm) (t : Triangle) :
    FnSpec (MMUpdArgs α) (Mat α) where
  fn := match k with
    | .symmetric => .symmetricMatrixRank2kUpdate
    | .hermitian => .hermitianMatrixRank2kUpdate
  mandates a := rank2kMandates t a.A a.B a.C (some a.E)
  expects a := rank2kExpects a.A a.B a.C (some a.E)
  effects a C' := C'.AssignedTri t a.C fun i j =>
    k.view t a.E.elem i j + rank2kValue k a.A.extent1 a.A.elem a.B.elem i j
  complexity a := a.A.extent0 * a.A.extent1 * a.B.extent0
  mayAlias := [(.C, .E)]

/-- [linalg.algs.blas3.rank2k]/3: the updating functions only access the
triangle of `E` specified by `t`. -/
theorem symmetricRank2kUpdateUpdating_only_triangle (k : SymHerm) (t : Triangle)
    (a : MMUpdArgs α) (e' : Nat → Nat → α) (h : AgreeOnTriangle t a.E.elem e') (C' : Mat α) :
    (symmetricRank2kUpdateUpdating k t).effects a C' ↔
    (symmetricRank2kUpdateUpdating k t).effects { a with E := { a.E with elem := e' } } C' := by
  simp [symmetricRank2kUpdateUpdating, SymHerm.view_congr k t _ _ h]

/-- Reference implementation of the overwriting rank-2k update. -/
def symmetricRank2kUpdateRun (k : SymHerm) (t : Triangle) (a : MMArgs α) : Mat α :=
  a.C.assignTri t (rank2kValue k a.A.extent1 a.A.elem a.B.elem)

theorem symmetricRank2kUpdateRun_effects (k : SymHerm) (t : Triangle) (a : MMArgs α) :
    (symmetricRank2kUpdate k t).effects a (symmetricRank2kUpdateRun k t a) :=
  Mat.assignedTri_assignTri _ _ _

#guard (symmetricRank2kUpdateRun .symmetric .lower
  ⟨.ofRows [[1], [2]], .ofRows [[3], [4]], .ofRows [[0, 77], [0, 0]]⟩).toRows
  = [[(6 : Int), 77], [10, 16]]
#guard (symmetricRank2kUpdateRun .hermitian .upper
  ⟨.ofRows [[⟨0, 1⟩], [⟨1, 0⟩]], .ofRows [[⟨1, 0⟩], [⟨0, 1⟩]], .ofRows [[⟨0, 0⟩, ⟨0, 0⟩],
   [⟨5, 5⟩, ⟨0, 0⟩]]⟩).toRows
  = [[(⟨0, 0⟩ : GaussInt), ⟨2, 0⟩], [⟨5, 5⟩, ⟨0, 0⟩]]

/-! ## [linalg.algs.blas3.trsm] and [linalg.algs.blas3.inplacetrsm] -/

/-- `X'` solves `A X' = B` (`side = .left`) or `X' A = B` (`side = .right`)
for the `n × n` matrix `a`, where `B` has `r` rows and `c` columns. -/
def SolvesMM (s : Side) (n r c : Nat) (a x' b : Nat → Nat → α) : Prop :=
  ∀ i j, i < r → j < c →
    (match s with
     | .left => matMul n a x' i j
     | .right => matMul n x' a i j) = b i j

/-- Arguments `(A, B, X, divide)` of the out-of-place solves; `X` is the
output object before the call. -/
structure TrsmArgs (α : Type) where
  A : Mat α
  B : Mat α
  X : Mat α
  divide : α → α → α

/-- Arguments `(A, B, divide)` of the in-place solves. -/
structure TrsmInPlaceArgs (α : Type) where
  A : Mat α
  B : Mat α
  divide : α → α → α

/-- [linalg.algs.blas3.trsm]/7 (note) and /13 (note): the desired `divide`
implementation, in the case of noncommutative multiplication, is
mathematically equivalent to `y⁻¹ x` when the triangular matrix is on the
left and to `x y⁻¹` when it is on the right, where `x` is the first argument,
`y` the second, and `inv y` the multiplicative inverse of `y`. -/
def DesiredDivide (s : Side) (inv : α → α) (divide : α → α → α) : Prop :=
  ∀ x y, divide x y = match s with
    | .left => inv y * x
    | .right => x * inv y

/-- With the desired `divide`, dividing a product by its triangular-side
factor recovers the other factor, provided `inv y` is the inverse of `y` on
the relevant side and multiplication is associative: `divide (y * x) y = x`
on the left, `divide (x * y) y = x` on the right. -/
theorem desiredDivide_cancel (s : Side) (inv : α → α) (divide : α → α → α)
    (h : DesiredDivide s inv divide) (assoc : ∀ a b c : α, a * b * c = a * (b * c))
    (x y : α) (one_mul : Scalar.one * x = x) (mul_one : x * Scalar.one = x)
    (hl : inv y * y = Scalar.one) (hr : y * inv y = Scalar.one) :
    divide (match s with | .left => y * x | .right => x * y) y = x := by
  cases s
  · simp only [h (y * x) y]; rw [← assoc, hl, one_mul]
  · simp only [h (x * y) y]; rw [assoc, hr, mul_one]

/-- The mandates of the four solve families: (trsm /3, /9; inplacetrsm /3,
/9) a packed `A` has the function's `Triangle`; *possibly-multipliable* of
the operands in the order of the product; and
*compatible-static-extents*`<InMat1, InMat1>(0, 1)`. -/
def trsmMandates (s : Side) (t : Triangle) (A B X : Mat α) : Prop :=
  packedTriangleMatches A t = true ∧
  (match s with
   | .left => possiblyMultipliableMM A X B
   | .right => possiblyMultipliableMM X A B) = true ∧
  compat A.d0 A.d1 = true

/-- The preconditions of the four solve families (trsm /4, /10; inplacetrsm
/4, /10): *multipliable* of the operands in the order of the product, and
`A.extent(0) == A.extent(1)`. -/
def trsmExpects (s : Side) (A B X : Mat α) : Prop :=
  (match s with
   | .left => multipliableMM A X B
   | .right => multipliableMM X A B) = true ∧
  A.extent0 = A.extent1

/-- [linalg.algs.blas3.trsm]/2–6 (`side = .left`):
`triangular_matrix_matrix_left_solve(A, t, d, B, X, divide)`; and /8–12
(`side = .right`): `triangular_matrix_matrix_right_solve(A, t, d, B, X, divide)`.
These perform multiple matrix solves, taking into account the `Triangle` and
`DiagonalStorage` parameters that apply to the triangular matrix `A`.
* Mandates (/3, /9) and Preconditions (/4, /10): `trsmMandates`, `trsmExpects`
  with *multipliable*`(A, X, B)` resp. *multipliable*`(X, A, B)`.
* Effects (/5, /11): computes `X'` such that `A X' = B` (resp. `X' A = B`),
  and assigns each element of `X'` to the corresponding element of `X`. If
  no such `X'` exists, then the elements of `X` are valid but unspecified.
* Complexity: (/6) `𝒪(A.extent(0) × B.extent(1) × B.extent(1))` on the left,
  (/12) `𝒪(B.extent(0) · B.extent(1) · A.extent(1))` on the right. -/
def triangularMatrixMatrixSolve (s : Side) (t : Triangle) (d : DiagonalStorage) :
    FnSpec (TrsmArgs α) (Mat α) where
  fn := match s with
    | .left => .triangularMatrixMatrixLeftSolve
    | .right => .triangularMatrixMatrixRightSolve
  mandates a := trsmMandates s t a.A a.B a.X
  expects a := trsmExpects s a.A a.B a.X
  effects a X' := X'.d0 = a.X.d0 ∧ X'.d1 = a.X.d1 ∧ X'.layout = a.X.layout ∧
    ((∃ x, SolvesMM s a.A.extent0 a.B.extent0 a.B.extent1 (triView t d a.A.elem) x a.B.elem) →
      SolvesMM s a.A.extent0 a.B.extent0 a.B.extent1 (triView t d a.A.elem) X'.elem a.B.elem)
  complexity a := match s with
    | .left => a.A.extent0 * a.B.extent1 * a.B.extent1
    | .right => a.B.extent0 * a.B.extent1 * a.A.extent1

/-- [linalg.algs.blas3.trsm]/14–15 (left, without and with an execution
policy) and /16–17 (right): the overloads without `divide`: "Effects:
Equivalent to `triangular_matrix_matrix_left_solve(A, t, d, B, X, divides<void>{})`"
(resp. `…_right_solve`). -/
def triangularMatrixMatrixSolveDefault [Div α] (s : Side) (t : Triangle)
    (d : DiagonalStorage) : FnSpec (Mat α × Mat α × Mat α) (Mat α) :=
  (triangularMatrixMatrixSolve s t d).comap fun (A, B, X) => ⟨A, B, X, fun u v => u / v⟩

/-- [linalg.algs.blas3.inplacetrsm]/2–6 (`side = .left`):
`triangular_matrix_matrix_left_solve(A, t, d, B, divide)`; and /9–13
(`side = .right`): `triangular_matrix_matrix_right_solve(A, t, d, B, divide)`.
These perform multiple in-place matrix solves, taking into account the
`Triangle` and `DiagonalStorage` parameters that apply to `A`.
* Mandates (/3, /10): `trsmMandates` with `B` in the role of `X`
  (*possibly-multipliable*`<InMat, InOutMat, InOutMat>()` resp.
  `<InOutMat, InMat, InOutMat>()`).
* Preconditions (/4, /11): *multipliable*`(A, B, B)` resp.
  *multipliable*`(B, A, B)`; `A.extent(0) == A.extent(1)`.
* Effects (/5, /12): computes `X'` such that `A X' = B` (resp. `X' A = B`),
  and assigns each element of `X'` to the corresponding element of `B`. If
  no such `X'` exists, then the elements of `B` are valid but unspecified.
* Complexity: (/6) `𝒪(B.extent(0) × A.extent(0) × A.extent(1))` on the left,
  (/13) `𝒪(A.extent(0) × A.extent(1) × B.extent(1))` on the right. -/
def triangularMatrixMatrixSolveInPlace (s : Side) (t : Triangle) (d : DiagonalStorage) :
    FnSpec (TrsmInPlaceArgs α) (Mat α) where
  fn := match s with
    | .left => .triangularMatrixMatrixLeftSolve
    | .right => .triangularMatrixMatrixRightSolve
  mandates a := trsmMandates s t a.A a.B a.B
  expects a := trsmExpects s a.A a.B a.B
  effects a B' := B'.d0 = a.B.d0 ∧ B'.d1 = a.B.d1 ∧ B'.layout = a.B.layout ∧
    ((∃ x, SolvesMM s a.A.extent0 a.B.extent0 a.B.extent1 (triView t d a.A.elem) x a.B.elem) →
      SolvesMM s a.A.extent0 a.B.extent0 a.B.extent1 (triView t d a.A.elem) B'.elem a.B.elem)
  complexity a := match s with
    | .left => a.B.extent0 * a.A.extent0 * a.A.extent1
    | .right => a.A.extent0 * a.A.extent1 * a.B.extent1

/-- [linalg.algs.blas3.inplacetrsm]/7–8 (left, without and with an execution
policy) and /14–15 (right): "Effects: Equivalent to
`triangular_matrix_matrix_left_solve(A, t, d, B, divides<void>{})`" (resp.
`…_right_solve`). -/
def triangularMatrixMatrixSolveInPlaceDefault [Div α] (s : Side) (t : Triangle)
    (d : DiagonalStorage) : FnSpec (Mat α × Mat α) (Mat α) :=
  (triangularMatrixMatrixSolveInPlace s t d).comap fun (A, B) => ⟨A, B, fun u v => u / v⟩

/-- The in-place solve has the same Mandates, Preconditions and Effects as
the out-of-place solve called with `X` being (a copy of) `B`; only the
stated complexity bound differs ([linalg.algs.blas3.inplacetrsm]/3–5 versus
[linalg.algs.blas3.trsm]/3–5). -/
theorem triangularMatrixMatrixSolveInPlace_eq (s : Side) (t : Triangle) (d : DiagonalStorage)
    (a : TrsmInPlaceArgs α) (B' : Mat α) :
    ((triangularMatrixMatrixSolveInPlace s t d).mandates a ↔
      (triangularMatrixMatrixSolve s t d).mandates ⟨a.A, a.B, a.B, a.divide⟩) ∧
    ((triangularMatrixMatrixSolveInPlace s t d).expects a ↔
      (triangularMatrixMatrixSolve s t d).expects ⟨a.A, a.B, a.B, a.divide⟩) ∧
    ((triangularMatrixMatrixSolveInPlace s t d).effects a B' ↔
      (triangularMatrixMatrixSolve s t d).effects ⟨a.A, a.B, a.B, a.divide⟩ B') :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

omit [Scalar α] in
/-- [linalg.algs.blas3.trsm]/4: for the left solve the Preconditions make
`X` have `A.extent(0)` rows and as many columns as `B`. -/
theorem trsmExpects_left_shape (A B X : Mat α) (h : trsmExpects .left A B X) :
    X.extent0 = A.extent0 ∧ X.extent1 = B.extent1 ∧ B.extent0 = A.extent0 := by
  obtain ⟨h1, h2⟩ := h
  simp only [multipliableMM, Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨by rw [h2]; exact h1.2.symm, h1.1.2.symm, h1.1.1⟩

/-- Reference algorithm for the solves: column-by-column substitution for a
left solve; row-by-row substitution with the transposed triangle for a right
solve (`X' A = B` iff `Aᵀ X'ᵀ = Bᵀ`; this reading of a right solve as a left
solve assumes commutative multiplication). -/
def triSolveMM [Sub α] (s : Side) (t : Triangle) (d : DiagonalStorage) (n : Nat)
    (a b : Nat → Nat → α) (divide : α → α → α) (i j : Nat) : α :=
  match s with
  | .left => triSolve t d n a (fun r => b r j) divide i
  | .right => triSolve t.flip d n (transp a) (fun c => b i c) divide j

/-- Reference implementation of the in-place solves. -/
def triangularMatrixMatrixSolveInPlaceRun [Sub α] (s : Side) (t : Triangle)
    (d : DiagonalStorage) (a : TrsmInPlaceArgs α) : Mat α :=
  a.B.assign (triSolveMM s t d a.A.extent0 a.A.elem a.B.elem a.divide)

/-- Decidable check of `SolvesMM` (for `#guard`). -/
def solvesMMb [DecidableEq α] (s : Side) (n r c : Nat) (a x' b : Nat → Nat → α) : Bool :=
  (List.range r).all fun i => (List.range c).all fun j =>
    (match s with
     | .left => matMul n a x' i j
     | .right => matMul n x' a i j) == b i j

theorem solvesMM_of_solvesMMb [DecidableEq α] (s : Side) (n r c : Nat)
    (a x' b : Nat → Nat → α) (h : solvesMMb s n r c a x' b = true) : SolvesMM s n r c a x' b := by
  intro i j hi hj
  simp only [solvesMMb, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h i hi j hj

section Examples

private def tA : Mat Rat := .ofRows [[2, 1, 3], [99, 4, 5], [99, 99, 8]]
private def tB : Mat Rat := .ofRows [[1, 2, 3], [4, 5, 6], [7, 8, 9]]

private def check (s : Side) (t : Triangle) (d : DiagonalStorage) (A B : Mat Rat) : Bool :=
  solvesMMb s 3 3 3 (triView t d A.elem)
    (triangularMatrixMatrixSolveInPlaceRun s t d ⟨A, B, (· / ·)⟩).elem B.elem

#guard check .left .upper .explicit tA tB
#guard check .left .upper .implicitUnit tA tB
#guard check .right .upper .explicit tA tB
#guard check .right .upper .implicitUnit tA tB
#guard check .left .lower .explicit tA.transposed tB
#guard check .right .lower .explicit tA.transposed tB
#guard check .right .lower .implicitUnit tA.transposed tB

private def iA : Mat Int := .ofRows [[1, 2], [99, 1]]
private def iB : Mat Int := .ofRows [[5, 6], [7, 8]]

/-- The reference run on an integer example satisfies the Effects element of
[linalg.algs.blas3.inplacetrsm]/5. -/
example : (triangularMatrixMatrixSolveInPlace .left .upper .implicitUnit).effects
    ⟨iA, iB, (· / ·)⟩
    (triangularMatrixMatrixSolveInPlaceRun .left .upper .implicitUnit ⟨iA, iB, (· / ·)⟩) :=
  ⟨rfl, rfl, rfl, fun _ => solvesMM_of_solvesMMb _ _ _ _ _ _ _ (by decide)⟩

end Examples

end CppStd.Numerics.Part07
