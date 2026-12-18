import CppStd.Core

/-!
# Shared model for [linalg.algs.blas2] and [linalg.algs.blas3]

The BLAS 2 and BLAS 3 algorithms of [linalg] are specified in the draft by
*Mandates*, *Preconditions*, *Effects* ("computes `R = E`"), *Complexity* and
*Remarks* elements.  This file provides the vocabulary in which those
elements are stated: scalars, `mdspan`-like vector and matrix objects with
static and dynamic extents, the triangle/diagonal access rules of
[linalg.general]/4, the exposition-only helpers of [linalg.helpers.mandates]
and [linalg.helpers.precond], and the shape of a function specification.

Entities owned by subclauses outside this unit are given minimal local
definitions; their docstrings name the owning subclause.
-/

namespace CppStd.Numerics.Part07

/-! ## Scalars -/

/-- The operations on element types that the algorithms of
[linalg.algs.blas2] and [linalg.algs.blas3] use: the additive identity,
addition and multiplication ([linalg.reqs.val]), the multiplicative identity
used for `implicit_unit_diagonal` ([linalg.tags.diagonal]), and the
exposition-only helpers *conj-if-needed* ([linalg.helpers.conj]) and
*real-if-needed* ([linalg.helpers.real]). -/
class Scalar (α : Type) extends Zero α, Add α, Mul α where
  /-- Multiplicative identity. -/
  one : α
  /-- *conj-if-needed* ([linalg.helpers.conj]). -/
  conjIfNeeded : α → α
  /-- *real-if-needed* ([linalg.helpers.real]). -/
  realIfNeeded : α → α

export Scalar (conjIfNeeded realIfNeeded)

/-- A noncomplex arithmetic type: *conj-if-needed* and *real-if-needed* are
the identity ([linalg.helpers.conj]/1, [linalg.helpers.real]/1). -/
instance : Scalar Int where
  one := 1
  conjIfNeeded := id
  realIfNeeded := id

/-- Rational numbers as a noncomplex scalar type (used for the checks of the
triangular solves). -/
instance : Scalar Rat where
  one := 1
  conjIfNeeded := id
  realIfNeeded := id

/-- Gaussian integers: a small complex scalar type used to check the
Hermitian algorithms. -/
structure GaussInt where
  re : Int
  im : Int
  deriving Repr, DecidableEq, Inhabited

instance : Scalar GaussInt where
  zero := ⟨0, 0⟩
  add a b := ⟨a.re + b.re, a.im + b.im⟩
  mul a b := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
  one := ⟨1, 0⟩
  conjIfNeeded a := ⟨a.re, -a.im⟩
  realIfNeeded a := ⟨a.re, 0⟩

/-- `Σ_{k < n} f k`, the "conventional mathematical meaning" ([linalg.general]/1)
of the sums in the matrix expressions of this unit. -/
def sum {α : Type} [Zero α] [Add α] : Nat → (Nat → α) → α
  | 0, _ => 0
  | n + 1, f => sum n f + f n

/-- A sum depends only on the terms below its bound. -/
theorem sum_congr {α : Type} [Zero α] [Add α] (n : Nat) (f g : Nat → α)
    (h : ∀ k, k < n → f k = g k) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

/-- Summing a constant natural number. -/
theorem sum_const (n c : Nat) : sum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp [sum, ih, Nat.succ_mul]

/-! ## Extents and objects -/

/-- A static extent of an `mdspan` specialization: `none` is
`dynamic_extent` ([mdspan.extents]). -/
abbrev StaticExtent := Option Nat

/-- One dimension of an `mdspan`: the static extent of its type
(`static_extent(r)`) and the extent of the object (`extent(r)`). -/
structure Dim where
  static : StaticExtent
  extent : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [mdspan.extents]: a static extent that is not `dynamic_extent` equals the
extent. -/
def Dim.WF (d : Dim) : Prop := d.static = none ∨ d.static = some d.extent

instance (d : Dim) : Decidable d.WF := inferInstanceAs (Decidable (_ ∨ _))

/-- A dimension with dynamic extent. -/
def Dim.dyn (n : Nat) : Dim := ⟨none, n⟩

/-- A dimension with static extent. -/
def Dim.fixed (n : Nat) : Dim := ⟨some n, n⟩

/-- `upper_triangle_t` / `lower_triangle_t` ([linalg.tags.triangle]). -/
inductive Triangle where
  | upper | lower
  deriving Repr, DecidableEq, Inhabited

/-- `implicit_unit_diagonal_t` / `explicit_diagonal_t`
([linalg.tags.diagonal]). -/
inductive DiagonalStorage where
  | implicitUnit | explicit
  deriving Repr, DecidableEq, Inhabited

/-- The layout of a matrix argument, as far as the Mandates of this unit
inspect it: whether it is a `layout_blas_packed<Triangle, StorageOrder>`
([linalg.layout.packed]) and, if so, its `Triangle` template argument. -/
inductive Layout where
  | general
  | blasPacked (t : Triangle)
  deriving Repr, DecidableEq, Inhabited

/-- A rank-1 `mdspan` (*in-vector*, *out-vector*, *inout-vector* of
[linalg.helpers.concepts]): its dimension and its elements `v[i]`. Elements
at indices `≥ extent` are not part of the object. -/
structure Vec (α : Type) where
  dim : Dim
  elem : Nat → α

/-- A rank-2 `mdspan` (*in-matrix*, *out-matrix*, *inout-matrix*,
*possibly-packed-out-matrix* of [linalg.helpers.concepts]): its dimensions,
its layout and its elements `A[i, j]`. -/
structure Mat (α : Type) where
  d0 : Dim
  d1 : Dim
  layout : Layout := .general
  elem : Nat → Nat → α

namespace Vec
variable {α : Type}

/-- `v.extent(0)`. -/
abbrev extent (v : Vec α) : Nat := v.dim.extent

/-- A vector with dynamic extent holding the elements of a list. -/
def ofList [Inhabited α] (l : List α) : Vec α := ⟨.dyn l.length, fun i => l.getD i default⟩

/-- The elements of the vector, in index order. -/
def toList (v : Vec α) : List α := (List.range v.extent).map v.elem

/-- The effect "assigns each element of `val` to the corresponding element
of `old`" (and "computes `old = val`" for an `Out` parameter,
[linalg.general]/1): `new` is the object after the call. -/
def Assigned (new old : Vec α) (val : Nat → α) : Prop :=
  new.dim = old.dim ∧ ∀ i, i < old.extent → new.elem i = val i

/-- The object that results from writing `val` to the elements of `old`. -/
def assign (old : Vec α) (val : Nat → α) : Vec α := { old with elem := val }

theorem assigned_assign (old : Vec α) (val : Nat → α) : Assigned (old.assign val) old val :=
  ⟨rfl, fun _ _ => rfl⟩

end Vec

namespace Mat
variable {α : Type}

/-- `A.extent(0)`. -/
abbrev extent0 (A : Mat α) : Nat := A.d0.extent
/-- `A.extent(1)`. -/
abbrev extent1 (A : Mat α) : Nat := A.d1.extent

/-- A matrix with dynamic extents holding the given rows. -/
def ofRows [Inhabited α] (rows : List (List α)) : Mat α :=
  { d0 := .dyn rows.length, d1 := .dyn (rows.headD []).length,
    elem := fun i j => (rows.getD i []).getD j default }

/-- The rows of the matrix ([linalg.general]/2). -/
def toRows (A : Mat α) : List (List α) :=
  (List.range A.extent0).map fun i => (List.range A.extent1).map (A.elem i)

/-- `transposed(A)` ([linalg.transp.transposed]): extents and indices
swapped. -/
def transposed (A : Mat α) : Mat α :=
  { d0 := A.d1, d1 := A.d0, layout := .general, elem := fun i j => A.elem j i }

/-- "Computes `old = val`" / "assigns each element of `val` to the
corresponding element of `old`" for a whole matrix. -/
def Assigned (new old : Mat α) (val : Nat → Nat → α) : Prop :=
  new.d0 = old.d0 ∧ new.d1 = old.d1 ∧ new.layout = old.layout ∧
  ∀ i j, i < old.extent0 → j < old.extent1 → new.elem i j = val i j

/-- The object that results from writing `val` to the elements of `old`. -/
def assign (old : Mat α) (val : Nat → Nat → α) : Mat α := { old with elem := val }

theorem assigned_assign (old : Mat α) (val : Nat → Nat → α) :
    Assigned (old.assign val) old val := ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

end Mat

/-! ## Triangles and access modification ([linalg.general]/3–4) -/

/-- [linalg.general]/3: `A[i, j]` is in the upper triangle iff `i ≤ j`, in
the lower triangle iff `i ≥ j`; both include the diagonal. -/
def inTriangle : Triangle → Nat → Nat → Bool
  | .upper, i, j => i ≤ j
  | .lower, i, j => j ≤ i

/-- [linalg.general]/3: both triangles include the diagonal. -/
theorem inTriangle_diag (t : Triangle) (i : Nat) : inTriangle t i i = true := by
  cases t <;> simp [inTriangle]

/-- The other triangle. -/
def Triangle.flip : Triangle → Triangle
  | .upper => .lower
  | .lower => .upper

theorem inTriangle_flip (t : Triangle) (i j : Nat) : inTriangle t.flip i j = inTriangle t j i := by
  cases t <;> rfl

/-- Every element is in the triangle or its mirror image is. -/
theorem inTriangle_or (t : Triangle) (i j : Nat) :
    inTriangle t i j = true ∨ inTriangle t j i = true := by
  cases t <;> simp [inTriangle] <;> omega

section Views
variable {α : Type} [Scalar α]

/-- [linalg.general]/4, functions whose name starts with `symmetric`: only the
triangle `t` of `m` is accessed; for `m[i, j]` outside it, the value
`m[j, i]` is used. -/
def symView (t : Triangle) (m : Nat → Nat → α) (i j : Nat) : α :=
  if inTriangle t i j then m i j else m j i

/-- [linalg.general]/4, functions whose name starts with `hermitian`: only the
triangle `t` of `m` is accessed; diagonal elements are used as
*real-if-needed*`(m[i, i])` and for `m[i, j]` outside the triangle the value
*conj-if-needed*`(m[j, i])` is used. -/
def hermView (t : Triangle) (m : Nat → Nat → α) (i j : Nat) : α :=
  if i = j then realIfNeeded (m i i)
  else if inTriangle t i j then m i j else conjIfNeeded (m j i)

/-- [linalg.general]/4, functions whose name starts with `triangular`: only the
triangle `t` of `m` is accessed; outside it the additive identity is used.
With `implicit_unit_diagonal` the diagonal is not accessed and is taken to be
the multiplicative identity ([linalg.tags.diagonal]). -/
def triView (t : Triangle) (d : DiagonalStorage) (m : Nat → Nat → α) (i j : Nat) : α :=
  if i = j then (match d with | .implicitUnit => Scalar.one | .explicit => m i i)
  else if inTriangle t i j then m i j else 0

/-- Two element accessors agree on the triangle `t`. -/
def AgreeOnTriangle (t : Triangle) (m m' : Nat → Nat → α) : Prop :=
  ∀ i j, inTriangle t i j = true → m i j = m' i j

omit [Scalar α] in
/-- [linalg.general]/4: a `symmetric` function "will only access the triangle
of `m` specified by `t`" — the values it uses are determined by that
triangle. -/
theorem symView_congr (t : Triangle) (m m' : Nat → Nat → α) (h : AgreeOnTriangle t m m') :
    symView t m = symView t m' := by
  funext i j
  unfold symView
  by_cases hij : inTriangle t i j = true
  · simp [hij, h i j hij]
  · have := (inTriangle_or t i j).resolve_left hij
    simp [hij, h j i this]

/-- [linalg.general]/4: likewise for `hermitian` functions. -/
theorem hermView_congr (t : Triangle) (m m' : Nat → Nat → α) (h : AgreeOnTriangle t m m') :
    hermView t m = hermView t m' := by
  funext i j
  unfold hermView
  by_cases hd : i = j
  · subst hd; simp [h i i (inTriangle_diag t i)]
  · by_cases hij : inTriangle t i j = true
    · simp [hd, hij, h i j hij]
    · have := (inTriangle_or t i j).resolve_left hij
      simp [hd, hij, h j i this]

/-- [linalg.general]/4: likewise for `triangular` functions. -/
theorem triView_congr (t : Triangle) (d : DiagonalStorage) (m m' : Nat → Nat → α)
    (h : AgreeOnTriangle t m m') : triView t d m = triView t d m' := by
  funext i j
  unfold triView
  by_cases hd : i = j
  · subst hd; cases d <;> simp [h i i (inTriangle_diag t i)]
  · by_cases hij : inTriangle t i j = true
    · simp [hd, hij, h i j hij]
    · simp [hd, hij]

/-- With `implicit_unit_diagonal` the diagonal of `m` is not accessed
([linalg.tags.diagonal]). -/
theorem triView_implicitUnit_congr (t : Triangle) (m m' : Nat → Nat → α)
    (h : ∀ i j, i ≠ j → inTriangle t i j = true → m i j = m' i j) :
    triView t .implicitUnit m = triView t .implicitUnit m' := by
  funext i j
  unfold triView
  by_cases hd : i = j
  · simp [hd]
  · by_cases hij : inTriangle t i j = true
    · simp [hd, hij, h i j hd hij]
    · simp [hd, hij]

omit [Scalar α] in
/-- The symmetric view is symmetric. -/
theorem symView_symm (t : Triangle) (m : Nat → Nat → α) (i j : Nat) :
    symView t m i j = symView t m j i := by
  unfold symView
  by_cases hij : inTriangle t i j = true <;> by_cases hji : inTriangle t j i = true
  · have : i = j := by cases t <;> simp [inTriangle] at hij hji <;> omega
    subst this; rfl
  · simp [hij, hji]
  · simp [hij, hji]
  · exact absurd ((inTriangle_or t i j).resolve_left hij) hji

/-! ## Matrix expressions ([linalg.general]/1) -/

/-- `(A x)_i = Σ_{k < n} A[i, k] · x[k]`, with `n` the number of columns. -/
def mulVec (n : Nat) (a : Nat → Nat → α) (x : Nat → α) (i : Nat) : α :=
  sum n fun k => a i k * x k

/-- `(A B)_{ij} = Σ_{k < n} A[i, k] · B[k, j]`. -/
def matMul (n : Nat) (a b : Nat → Nat → α) (i j : Nat) : α :=
  sum n fun k => a i k * b k j

/-- `(x yᵀ)_{ij} = x[i] · y[j]`. -/
def outer (x y : Nat → α) (i j : Nat) : α := x i * y j

/-- `xᵀ` / `Aᵀ`: "the transpose" ([linalg.general]/1). -/
def transp (a : Nat → Nat → α) (i j : Nat) : α := a j i

/-- `A^H`: "the conjugate transpose" ([linalg.general]/1). -/
def conjTransp (a : Nat → Nat → α) (i j : Nat) : α := conjIfNeeded (a j i)

/-- `conjugated(v)` ([linalg.conj.conjugated]) on a vector. -/
def Vec.conjugated (v : Vec α) : Vec α := { v with elem := fun i => conjIfNeeded (v.elem i) }

/-- Number of scalar multiplications performed by `mulVec` for a matrix with
`m` rows and `n` columns: one per term of each of the `m` sums. -/
def mulVecCost (m n : Nat) : Nat := sum m fun _ => sum n fun _ => 1

theorem mulVecCost_eq (m n : Nat) : mulVecCost m n = m * n := by
  simp [mulVecCost, sum_const]

/-- Number of scalar multiplications performed by `matMul` for an `m × n`
times `n × p` product. -/
def matMulCost (m n p : Nat) : Nat := sum m fun _ => sum p fun _ => sum n fun _ => 1

theorem matMulCost_eq (m n p : Nat) : matMulCost m n p = m * n * p := by
  simp [matMulCost, sum_const, Nat.mul_assoc, Nat.mul_comm p n]

end Views

/-- "Assignment through a triangle": the algorithms that take a
*possibly-packed-out-matrix* with a `Triangle` parameter only access the
triangle `t` of the output ([linalg.general]/4), so elements in the triangle
receive `val` and the others keep their value. -/
def Mat.AssignedTri {α : Type} (new : Mat α) (t : Triangle) (old : Mat α) (val : Nat → Nat → α) : Prop :=
  new.d0 = old.d0 ∧ new.d1 = old.d1 ∧ new.layout = old.layout ∧
  ∀ i j, i < old.extent0 → j < old.extent1 →
    new.elem i j = if inTriangle t i j then val i j else old.elem i j

/-- The object that results from writing `val` to the triangle `t` of `old`. -/
def Mat.assignTri {α : Type} (old : Mat α) (t : Triangle) (val : Nat → Nat → α) : Mat α :=
  { old with elem := fun i j => if inTriangle t i j then val i j else old.elem i j }

theorem Mat.assignedTri_assignTri {α : Type} (old : Mat α) (t : Triangle)
    (val : Nat → Nat → α) : Mat.AssignedTri (old.assignTri t val) t old val :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

/-! ## Exposition-only helpers ([linalg.helpers.mandates], [linalg.helpers.precond]) -/

/-- *compatible-static-extents* ([linalg.helpers.mandates]): either static
extent is `dynamic_extent`, or they are equal. -/
def compat (a b : Dim) : Bool :=
  a.static.isNone || b.static.isNone || a.static == b.static

/-- Equal extents of well-formed dimensions have compatible static extents:
a call that satisfies an extent precondition cannot violate the corresponding
Mandates element. -/
theorem compat_of_extent_eq {a b : Dim} (ha : a.WF) (hb : b.WF) (h : a.extent = b.extent) :
    compat a b = true := by
  unfold compat
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, h]

/-- If both static extents are known and differ, the extents differ: a
Mandates violation is a precondition violation detected at compile time. -/
theorem extent_ne_of_not_compat {a b : Dim} (ha : a.WF) (hb : b.WF) (h : compat a b = false) :
    a.extent ≠ b.extent := fun he => by
  rw [compat_of_extent_eq ha hb he] at h; cases h

theorem compat_self (a : Dim) : compat a a = true := by simp [compat]

section Helpers
variable {α : Type}

/-- *possibly-addable* for vectors ([linalg.helpers.mandates]). -/
def possiblyAddableV (in1 in2 out : Vec α) : Bool :=
  compat out.dim in1.dim && compat out.dim in2.dim && compat in1.dim in2.dim

/-- *possibly-addable* for matrices ([linalg.helpers.mandates]). -/
def possiblyAddableM (in1 in2 out : Mat α) : Bool :=
  compat out.d0 in1.d0 && compat out.d1 in1.d1 && compat out.d0 in2.d0 &&
  compat out.d1 in2.d1 && compat in1.d0 in2.d0 && compat in1.d1 in2.d1

/-- *possibly-multipliable*`<InMat, InVec, OutVec>` ([linalg.helpers.mandates]). -/
def possiblyMultipliableMV (A : Mat α) (x y : Vec α) : Bool :=
  compat y.dim A.d0 && compat A.d1 x.dim

/-- *possibly-multipliable*`<InMat1, InMat2, OutMat>` ([linalg.helpers.mandates]). -/
def possiblyMultipliableMM (A B C : Mat α) : Bool :=
  compat C.d0 A.d0 && compat C.d1 B.d1 && compat A.d1 B.d0

/-- *addable* for vectors ([linalg.helpers.precond]). -/
def addableV (in1 in2 out : Vec α) : Bool :=
  out.extent == in1.extent && out.extent == in2.extent

/-- *addable* for matrices ([linalg.helpers.precond]). -/
def addableM (in1 in2 out : Mat α) : Bool :=
  out.extent0 == in1.extent0 && out.extent1 == in1.extent1 &&
  out.extent0 == in2.extent0 && out.extent1 == in2.extent1

/-- *multipliable*`(in_mat, in_vec, out_vec)` ([linalg.helpers.precond]). -/
def multipliableMV (A : Mat α) (x y : Vec α) : Bool :=
  y.extent == A.extent0 && A.extent1 == x.extent

/-- *multipliable*`(in_mat1, in_mat2, out_mat)` ([linalg.helpers.precond]). -/
def multipliableMM (A B C : Mat α) : Bool :=
  C.extent0 == A.extent0 && C.extent1 == B.extent1 && A.extent1 == B.extent0

/-- A vector whose static extent agrees with its extent. -/
def Vec.WF (v : Vec α) : Prop := v.dim.WF

/-- A matrix whose static extents agree with its extents. -/
def Mat.WF (A : Mat α) : Prop := A.d0.WF ∧ A.d1.WF

theorem possiblyAddableV_of_addable {a b c : Vec α} (ha : a.WF) (hb : b.WF) (hc : c.WF)
    (h : addableV a b c = true) : possiblyAddableV a b c = true := by
  simp only [addableV, Bool.and_eq_true, beq_iff_eq] at h
  simp only [possiblyAddableV, Bool.and_eq_true]
  exact ⟨⟨compat_of_extent_eq hc ha h.1, compat_of_extent_eq hc hb h.2⟩,
    compat_of_extent_eq ha hb (h.1.symm.trans h.2)⟩

theorem possiblyAddableM_of_addable {a b c : Mat α} (ha : a.WF) (hb : b.WF) (hc : c.WF)
    (h : addableM a b c = true) : possiblyAddableM a b c = true := by
  simp only [addableM, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp only [possiblyAddableM, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨compat_of_extent_eq hc.1 ha.1 h1, compat_of_extent_eq hc.2 ha.2 h2⟩,
    compat_of_extent_eq hc.1 hb.1 h3⟩, compat_of_extent_eq hc.2 hb.2 h4⟩,
    compat_of_extent_eq ha.1 hb.1 (h1.symm.trans h3)⟩,
    compat_of_extent_eq ha.2 hb.2 (h2.symm.trans h4)⟩

theorem possiblyMultipliableMV_of_multipliable {A : Mat α} {x y : Vec α} (hA : A.WF)
    (hx : x.WF) (hy : y.WF) (h : multipliableMV A x y = true) :
    possiblyMultipliableMV A x y = true := by
  simp only [multipliableMV, Bool.and_eq_true, beq_iff_eq] at h
  simp only [possiblyMultipliableMV, Bool.and_eq_true]
  exact ⟨compat_of_extent_eq hy hA.1 h.1, compat_of_extent_eq hA.2 hx h.2⟩

theorem possiblyMultipliableMM_of_multipliable {A B C : Mat α} (hA : A.WF) (hB : B.WF)
    (hC : C.WF) (h : multipliableMM A B C = true) : possiblyMultipliableMM A B C = true := by
  simp only [multipliableMM, Bool.and_eq_true, beq_iff_eq] at h
  simp only [possiblyMultipliableMM, Bool.and_eq_true]
  exact ⟨⟨compat_of_extent_eq hC.1 hA.1 h.1.1, compat_of_extent_eq hC.2 hB.2 h.1.2⟩,
    compat_of_extent_eq hA.2 hB.1 h.2⟩

/-- The recurring Mandates element "if the matrix has `layout_blas_packed`
layout, then the layout's `Triangle` template argument has the same type as
the function's `Triangle` template argument". -/
def packedTriangleMatches (A : Mat α) (t : Triangle) : Bool :=
  match A.layout with
  | .blasPacked t' => t' == t
  | .general => true

end Helpers

/-! ## The functions of this unit and their specifications -/

/-- The function names declared in [linalg.algs.blas2] and
[linalg.algs.blas3]. -/
inductive Fn where
  | matrixVectorProduct
  | symmetricMatrixVectorProduct
  | hermitianMatrixVectorProduct
  | triangularMatrixVectorProduct
  | triangularMatrixVectorSolve
  | matrixRank1Update
  | matrixRank1UpdateC
  | symmetricMatrixRank1Update
  | hermitianMatrixRank1Update
  | symmetricMatrixRank2Update
  | hermitianMatrixRank2Update
  | matrixProduct
  | symmetricMatrixProduct
  | hermitianMatrixProduct
  | triangularMatrixProduct
  | triangularMatrixLeftProduct
  | triangularMatrixRightProduct
  | symmetricMatrixRankKUpdate
  | hermitianMatrixRankKUpdate
  | symmetricMatrixRank2kUpdate
  | hermitianMatrixRank2kUpdate
  | triangularMatrixMatrixLeftSolve
  | triangularMatrixMatrixRightSolve
  deriving Repr, DecidableEq, Inhabited

/-- How a function's name starts, which selects the access rule of
[linalg.general]/4 (and of paragraph 3 of [linalg.algs.blas2.symherrank1],
[linalg.algs.blas2.rank2], [linalg.algs.blas3.rankk],
[linalg.algs.blas3.rank2k]). -/
inductive NamePrefix where
  | symmetric | hermitian | triangular | other
  deriving Repr, DecidableEq, Inhabited

/-- The prefix of each function name. -/
def Fn.namePrefix : Fn → NamePrefix
  | .symmetricMatrixVectorProduct | .symmetricMatrixRank1Update | .symmetricMatrixRank2Update
  | .symmetricMatrixProduct | .symmetricMatrixRankKUpdate | .symmetricMatrixRank2kUpdate =>
    .symmetric
  | .hermitianMatrixVectorProduct | .hermitianMatrixRank1Update | .hermitianMatrixRank2Update
  | .hermitianMatrixProduct | .hermitianMatrixRankKUpdate | .hermitianMatrixRank2kUpdate =>
    .hermitian
  | .triangularMatrixVectorProduct | .triangularMatrixVectorSolve | .triangularMatrixProduct
  | .triangularMatrixLeftProduct | .triangularMatrixRightProduct
  | .triangularMatrixMatrixLeftSolve | .triangularMatrixMatrixRightSolve => .triangular
  | .matrixVectorProduct | .matrixRank1Update | .matrixRank1UpdateC | .matrixProduct => .other

/-- The BLAS routines that the notes of this unit name (with the leading
type letter `x` dropped). -/
inductive BlasRoutine where
  | GEMV | SYMV | SPMV | HEMV | HPMV | TRMV | TPMV | TRSV | TPSV
  | GER | GERU | GERC | SYR | SPR | HER | HPR | SYR2 | SPR2 | HER2 | HPR2
  | GEMM | SYMM | HEMM | TRMM | SYRK | HERK | SYR2K | HER2K | TRSM
  deriving Repr, DecidableEq, Inhabited

/-- The correspondence to BLAS functions recorded by the first-paragraph
notes of the subclauses of this unit (and the notes in
[linalg.algs.blas2.rank1]/5–11, [linalg.algs.blas3.trmm]/1). Where a note
names the routines of a whole subclause, each function is given the routines
for its own matrix structure. -/
def Fn.blas : Fn → List BlasRoutine
  | .matrixVectorProduct => [.GEMV]
  | .symmetricMatrixVectorProduct => [.SYMV, .SPMV]
  | .hermitianMatrixVectorProduct => [.HEMV, .HPMV]
  | .triangularMatrixVectorProduct => [.TRMV, .TPMV]
  | .triangularMatrixVectorSolve => [.TRSV, .TPSV]
  | .matrixRank1Update => [.GER, .GERU]
  | .matrixRank1UpdateC => [.GER, .GERC]
  | .symmetricMatrixRank1Update => [.SYR, .SPR]
  | .hermitianMatrixRank1Update => [.HER, .HPR]
  | .symmetricMatrixRank2Update => [.SYR2, .SPR2]
  | .hermitianMatrixRank2Update => [.HER2, .HPR2]
  | .matrixProduct => [.GEMM]
  | .symmetricMatrixProduct => [.SYMM]
  | .hermitianMatrixProduct => [.HEMM]
  | .triangularMatrixProduct => [.TRMM]
  | .triangularMatrixLeftProduct | .triangularMatrixRightProduct => [.TRMM]
  | .symmetricMatrixRankKUpdate => [.SYRK]
  | .hermitianMatrixRankKUpdate => [.HERK]
  | .symmetricMatrixRank2kUpdate => [.SYR2K]
  | .hermitianMatrixRank2kUpdate => [.HER2K]
  | .triangularMatrixMatrixLeftSolve | .triangularMatrixMatrixRightSolve => [.TRSM]

/-- Function parameter names used in the *Remarks* elements on aliasing. -/
inductive Param where
  | A | B | C | E | X | b | x | y | z
  deriving Repr, DecidableEq, Inhabited

/-- Each function is declared as a pair of overloads: one without and one
with a leading `ExecutionPolicy&& exec` parameter ([algorithms.parallel]).
The draft specifies both members of each pair together. -/
inductive Overload where
  | plain | executionPolicy
  deriving Repr, DecidableEq, Inhabited

/-- The specification of one group of overloads: the elements of
[structure.specifications] that the draft gives for it. `In` holds the
values of the arguments before the call (for output parameters: the object
before the call) and `Out` the value of the output object after the call. -/
structure FnSpec (In Out : Type) where
  /-- The function name. -/
  fn : Fn
  /-- The overloads covered. -/
  overloads : List Overload := [.plain, .executionPolicy]
  /-- *Mandates*: if violated, the program is ill-formed. -/
  mandates : In → Prop
  /-- *Preconditions*: if violated, the behavior is undefined. -/
  expects : In → Prop
  /-- *Effects*, as a relation between the arguments and the output object
  after the call. -/
  effects : In → Out → Prop
  /-- *Complexity*: the quantity `f` in the draft's `𝒪(f)`. -/
  complexity : In → Nat
  /-- *Remarks*: pairs `(out, in)` such that the output parameter may alias
  the input parameter. -/
  mayAlias : List (Param × Param) := []

namespace FnSpec
variable {In Out In' : Type}

/-- The *Mandates* element as a translation-time requirement
([structure.specifications]/3.2). -/
def mandatesRequirement (s : FnSpec In Out) (i : In) : Requirement :=
  { holds := s.mandates i, onViolation := .illFormed }

/-- The behavior of a call whose arguments do or do not satisfy the
*Preconditions* element ([structure.specifications]/3.3). -/
def callBehavior (s : FnSpec In Out) (i : In) [Decidable (s.expects i)] : BehaviorClass :=
  if s.expects i then .defined else .undefined

/-- "Effects: Equivalent to: `f(g(args))`": the specification of an overload
that forwards to another one after transforming its arguments. -/
def comap (s : FnSpec In Out) (f : In' → In) : FnSpec In' Out :=
  { fn := s.fn, overloads := s.overloads, mandates := fun i => s.mandates (f i),
    expects := fun i => s.expects (f i), effects := fun i o => s.effects (f i) o,
    complexity := fun i => s.complexity (f i), mayAlias := s.mayAlias }

end FnSpec

/-- `cost` is `𝒪(bound)`: bounded by a constant multiple, uniformly in the
arguments. -/
def BigO {σ : Type} (cost bound : σ → Nat) : Prop := ∃ c, ∀ s, cost s ≤ c * bound s

/-- An implementation of a function: the output it produces and the number
of scalar operations it performs. -/
structure Impl (In Out : Type) where
  run : In → Out
  cost : In → Nat

/-- An implementation conforms to a specification if, whenever the
preconditions hold, its output satisfies the *Effects* element, and its cost
meets the *Complexity* element. -/
def Impl.Conforms {In Out : Type} (impl : Impl In Out) (s : FnSpec In Out) : Prop :=
  (∀ i, s.expects i → s.effects i (impl.run i)) ∧ BigO impl.cost s.complexity

end CppStd.Numerics.Part07
