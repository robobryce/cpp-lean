import CppStd.Numerics.Part05.LinalgSyn

/-!
# [linalg.general] General
-/

namespace CppStd.Numerics.Part05

/-! ## Matrices and [linalg.general]/1-3 -/

/-- [linalg.general]/2: a matrix `A` as seen through a rank-2 `mdspan`:
`A.extent(0)`, `A.extent(1)` and the element `A[i, j]`. -/
structure Matrix (α : Type) where
  /-- `A.extent(0)`. -/
  rows : Nat
  /-- `A.extent(1)`. -/
  cols : Nat
  /-- `A[i, j]`. -/
  get : Nat → Nat → α

section matrix
variable {α : Type}

/-- [linalg.general]/2: "a multidimensional index `i, j` in `A.extents()`". -/
def Matrix.inExtents (A : Matrix α) (i j : Nat) : Bool := i < A.rows && j < A.cols

/-- [linalg.general]/2: all multidimensional indices in `A.extents()`. -/
def Matrix.indices (A : Matrix α) : List (Nat × Nat) :=
  (List.range A.rows).flatMap fun i => (List.range A.cols).map fun j => (i, j)

/-- [linalg.general]/2: *row* `i` of `A`: "the set of elements `A[i, k1]` for
all `k1` such that `i, k1` is in `A.extents()`" (as the indices of those
elements). -/
def Matrix.row (A : Matrix α) (i : Nat) : List (Nat × Nat) :=
  A.indices.filter fun p => p.1 == i

/-- [linalg.general]/2: *column* `j` of `A`: "the set of elements `A[k0, j]`
for all `k0` such that `k0, j` is in `A.extents()`". -/
def Matrix.column (A : Matrix α) (j : Nat) : List (Nat × Nat) :=
  A.indices.filter fun p => p.2 == j

/-- [linalg.general]/3: the *diagonal*: "the set of all elements of `A`
accessed by `A[i,i]` for `0 ≤ i < min(A.extent(0), A.extent(1))`". -/
def Matrix.diagonal (A : Matrix α) : List (Nat × Nat) :=
  (List.range (min A.rows A.cols)).map fun i => (i, i)

/-- [linalg.general]/3: whether index `i, j` is in the triangle a tag names:
`i ≤ j` for the upper triangle, `i ≥ j` for the lower triangle. -/
def Triangle.contains : Triangle → Nat → Nat → Bool
  | .upper, i, j => i ≤ j
  | .lower, i, j => j ≤ i

/-- [linalg.general]/3: the *upper triangle* ("the set of all elements of `A`
accessed by `A[i,j]` with `i ≤ j`") or *lower triangle* (`i ≥ j`) of `A`. -/
def Matrix.triangle (A : Matrix α) (t : Triangle) : List (Nat × Nat) :=
  A.indices.filter fun p => t.contains p.1 p.2

/-- [linalg.general]/2: membership in the index set. -/
theorem Matrix.mem_indices (A : Matrix α) (i j : Nat) :
    (i, j) ∈ A.indices ↔ i < A.rows ∧ j < A.cols := by
  simp [Matrix.indices, List.mem_flatMap, List.mem_map, List.mem_range]

/-- [linalg.general]/2: row `i` consists of exactly the indices `i, k1` in
the extents. -/
theorem Matrix.mem_row (A : Matrix α) (i a b : Nat) :
    (a, b) ∈ A.row i ↔ a = i ∧ i < A.rows ∧ b < A.cols := by
  simp only [Matrix.row, List.mem_filter, Matrix.mem_indices, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨⟨h1, h2⟩, rfl⟩

/-- [linalg.general]/2: column `j` consists of exactly the indices `k0, j` in
the extents. -/
theorem Matrix.mem_column (A : Matrix α) (j a b : Nat) :
    (a, b) ∈ A.column j ↔ b = j ∧ a < A.rows ∧ j < A.cols := by
  simp only [Matrix.column, List.mem_filter, Matrix.mem_indices, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨⟨h1, h2⟩, rfl⟩

/-- [linalg.general]/3: the diagonal consists of exactly the indices `i, i`
in the extents. -/
theorem Matrix.mem_diagonal (A : Matrix α) (a b : Nat) :
    (a, b) ∈ A.diagonal ↔ a = b ∧ a < A.rows ∧ a < A.cols := by
  simp only [Matrix.diagonal, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨a, by omega, rfl, rfl⟩

/-- [linalg.general]/3: membership in a triangle. -/
theorem Matrix.mem_triangle (A : Matrix α) (t : Triangle) (a b : Nat) :
    (a, b) ∈ A.triangle t ↔ (a < A.rows ∧ b < A.cols) ∧ t.contains a b = true := by
  simp [Matrix.triangle, List.mem_filter, Matrix.mem_indices]

/-- [linalg.general]/3: the upper and the lower triangle each "include the
diagonal". -/
theorem Matrix.diagonal_subset_triangle (A : Matrix α) (t : Triangle) (p : Nat × Nat)
    (h : p ∈ A.diagonal) : p ∈ A.triangle t := by
  obtain ⟨a, b⟩ := p
  rw [Matrix.mem_diagonal] at h
  obtain ⟨rfl, h1, h2⟩ := h
  rw [Matrix.mem_triangle]
  exact ⟨⟨h1, h2⟩, by cases t <;> simp [Triangle.contains]⟩

/-- [linalg.general]/3: the elements common to both triangles are exactly the
diagonal. -/
theorem Matrix.triangle_inter (A : Matrix α) (p : Nat × Nat)
    (hu : p ∈ A.triangle .upper) (hl : p ∈ A.triangle .lower) : p ∈ A.diagonal := by
  obtain ⟨a, b⟩ := p
  rw [Matrix.mem_triangle] at hu hl
  rw [Matrix.mem_diagonal]
  simp only [Triangle.contains, decide_eq_true_eq] at hu hl
  have : a = b := by omega
  subst this
  exact ⟨rfl, hu.1.1, hu.1.2⟩

/-- [linalg.general]/3: every element is in the upper or the lower
triangle. -/
theorem Matrix.triangle_cover (A : Matrix α) (p : Nat × Nat) (h : p ∈ A.indices) :
    p ∈ A.triangle .upper ∨ p ∈ A.triangle .lower := by
  obtain ⟨a, b⟩ := p
  rw [Matrix.mem_indices] at h
  simp only [Matrix.mem_triangle, Triangle.contains, decide_eq_true_eq]
  by_cases hab : a ≤ b
  · exact Or.inl ⟨h, hab⟩
  · exact Or.inr ⟨h, by omega⟩

/-- [linalg.general]/1: "The pattern `x^T` should be read as 'the transpose of
`x`.'" -/
def Matrix.transpose (A : Matrix α) : Matrix α := ⟨A.cols, A.rows, fun i j => A.get j i⟩

/-- [linalg.general]/1: "The pattern `x^H` should be read as 'the conjugate
transpose of `x`.'", for a conjugation `conj` on the element type. -/
def Matrix.conjTranspose (conj : α → α) (A : Matrix α) : Matrix α :=
  ⟨A.cols, A.rows, fun i j => conj (A.get j i)⟩

/-- [linalg.general]/1: conventional meaning: transposing twice gives the
matrix back. -/
theorem Matrix.transpose_transpose (A : Matrix α) : A.transpose.transpose = A := rfl

/-- [linalg.general]/1: conventional meaning: the conjugate transpose is an
involution when conjugation is. -/
theorem Matrix.conjTranspose_conjTranspose (conj : α → α) (hc : ∀ a, conj (conj a) = a)
    (A : Matrix α) : (A.conjTranspose conj).conjTranspose conj = A := by
  cases A
  simp [Matrix.conjTranspose, hc]

/-- [linalg.general]/1: the conjugate transpose is the transpose when
conjugation is the identity (non-complex element types). -/
theorem Matrix.conjTranspose_id (A : Matrix α) : A.conjTranspose id = A.transpose := rfl

/-- [linalg.general]/2: transposition exchanges rows and columns. -/
theorem Matrix.transpose_row (A : Matrix α) (i a b : Nat) :
    (a, b) ∈ A.transpose.row i ↔ (b, a) ∈ A.column i := by
  rw [Matrix.mem_row, Matrix.mem_column]
  simp only [Matrix.transpose]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨h, h2, h1⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h, h2, h1⟩

/-- [linalg.general]/1: "computes `R = E`" where `R` names an output
parameter: "the result of the computation is written to the elements of the
function parameter `R`": after the call, the elements viewed by `R` are those
of the mathematical value `E` (which has `R`'s extents). -/
def Matrix.Computes (Rpost E : Matrix α) : Prop :=
  Rpost.rows = E.rows ∧ Rpost.cols = E.cols ∧
  ∀ i j, i < E.rows → j < E.cols → Rpost.get i j = E.get i j

end matrix

/-- [linalg.general]/1: "a function parameter whose type is a template
parameter with `Out` in its name". -/
def nameHasOut (templateParamName : String) : Bool :=
  (templateParamName.splitOn "Out").length > 1

/-- [linalg.general]/1: the parameters of a function the result of a
"computes `R = E`" effect can be written to. -/
def LFn.outParams (f : LFn) : List LParam :=
  f.params.filter fun p =>
    match p.type with
    | .tparam n => nameHasOut n
    | _ => false

#guard nameHasOut "OutVec" && nameHasOut "InOutMat" && !nameHasOut "InVec1"
-- the `Out` naming convention agrees with the output concepts of the synopsis
#guard linalgFunctions.all fun f => f.params.all fun p =>
  (f.outParams.contains p) == ((f.constraintOf p).any TConstraint.isOutput)
-- every function returning `void` has a parameter the result is written to
#guard linalgFunctions.all fun f => f.ret != .void || !f.outParams.isEmpty

/-! ## [linalg.general]/4-5: the `t` and `d` parameters -/

/-- [linalg.general]/4: the classes of function distinguished by how their
name starts. -/
inductive MatrixKind where
  | hermitian | symmetric | triangular
  deriving Repr, DecidableEq

/-- [linalg.general]/4: "if the name of `F` starts with `hermitian`" /
`symmetric` / `triangular`. -/
def MatrixKind.ofName (name : String) : Option MatrixKind :=
  if name.startsWith "hermitian" then some .hermitian
  else if name.startsWith "symmetric" then some .symmetric
  else if name.startsWith "triangular" then some .triangular
  else none

/-- [linalg.general]/4: position of the parameter named `t`, if any. -/
def LFn.tIndex (f : LFn) : Option Nat := f.params.findIdx? (·.name == "t")

/-- [linalg.general]/5: position of the parameter named `d`, if any. -/
def LFn.dIndex (f : LFn) : Option Nat := f.params.findIdx? (·.name == "d")

/-- [linalg.general]/4: "`t` applies to accesses done through the parameter
preceding `t` in the parameter list of `F`": the access-modified parameter
`m`. -/
def LFn.triangleModified (f : LFn) : Option LParam :=
  match f.tIndex with
  | some (k + 1) => f.params[k]?
  | _ => none

/-- [linalg.general]/5: "`d` applies to accesses done through the
previous-of-the-previous parameter of `d`". -/
def LFn.diagonalModified (f : LFn) : Option LParam :=
  match f.dIndex with
  | some (k + 2) => f.params[k]?
  | _ => none

-- /4: every `t` is a `Triangle` and modifies a matrix parameter, and every
-- function taking `t` is hermitian, symmetric or triangular
#guard linalgFunctions.all fun f =>
  match f.tIndex with
  | none => true
  | some k =>
    (f.params[k]?.map (·.type)) == some (.tparam "Triangle") &&
    (f.triangleModified.bind f.constraintOf).any TConstraint.isMatrix &&
    (MatrixKind.ofName f.name).isSome
-- /5: every `d` is a `DiagonalStorage` directly after `t`, so it modifies
-- the same matrix parameter as `t`; only triangular functions take `d`
#guard linalgFunctions.all fun f =>
  match f.dIndex with
  | none => true
  | some k =>
    (f.params[k]?.map (·.type)) == some (.tparam "DiagonalStorage") &&
    f.tIndex == some (k - 1) && f.diagonalModified == f.triangleModified &&
    f.diagonalModified.isSome && MatrixKind.ofName f.name == some .triangular
-- conversely every hermitian/symmetric/triangular function takes `t`, and
-- every triangular one takes `d`
#guard linalgFunctions.all fun f =>
  match MatrixKind.ofName f.name with
  | none => f.tIndex.isNone && f.dIndex.isNone
  | some .triangular => f.tIndex.isSome && f.dIndex.isSome
  | some _ => f.tIndex.isSome && f.dIndex.isNone

/-- [linalg.general]/4: the element operations the paragraph uses, owned by
[linalg.helpers.conj] (*conj-if-needed*), [linalg.helpers.real]
(*real-if-needed*), and the element type (its additive identity). -/
structure ElementOps (α : Type) where
  /-- "the additive identity". -/
  zero : α
  /-- *conj-if-needed*. -/
  conjIfNeeded : α → α
  /-- *real-if-needed*. -/
  realIfNeeded : α → α

/-- [linalg.general]/5: the value the algorithm uses for an element of an
access-modified matrix: an actual value, or the implicit unit — "a diagonal
each of whose elements behaves as a two-sided multiplicative identity (even
if `m`'s value type does not have a two-sided multiplicative identity)". -/
inductive Entry (α : Type) where
  | unit
  | val (a : α)
  deriving Repr, DecidableEq

/-- [linalg.general]/5: the entry as a left factor: the unit is a left
identity. -/
def Entry.mulLeft {α : Type} (mul : α → α → α) : Entry α → α → α
  | .unit, x => x
  | .val a, x => mul a x

/-- [linalg.general]/5: the entry as a right factor: the unit is a right
identity. -/
def Entry.mulRight {α : Type} (mul : α → α → α) (x : α) : Entry α → α
  | .unit => x
  | .val a => mul x a

/-- [linalg.general]/5: the unit is a two-sided multiplicative identity,
whatever the multiplication. -/
theorem Entry.unit_two_sided {α : Type} (mul : α → α → α) (x : α) :
    Entry.mulLeft mul .unit x = x ∧ Entry.mulRight mul x .unit = x := ⟨rfl, rfl⟩

section access
variable {α : Type}

/-- [linalg.general]/4-5: whether `F` accesses `m[i, j]`: "`F` will only
access the triangle of `m` specified by `t`", and with an implicit unit
diagonal "`F` will not access the diagonal of `m`"; with an explicit diagonal
"`F` will access the diagonal of `m`". -/
def accessed (t : Triangle) (d : DiagonalStorage) (i j : Nat) : Bool :=
  t.contains i j && !(d == .implicitUnit && i == j)

/-- [linalg.general]/4-5: the value `F` uses for element `i, j` of the
access-modified parameter `m`:
* on the diagonal with an implicit unit diagonal: the unit (/5);
* on the diagonal otherwise: `real-if-needed(m[i, i])` for `hermitian`
  functions, else `m[i, i]`;
* inside the triangle specified by `t`: `m[i, j]`;
* outside it: `conj-if-needed(m[j, i])` (`hermitian`), `m[j, i]`
  (`symmetric`), or the additive identity (`triangular`).
Functions without a `d` parameter use `explicit`. -/
def effectiveEntry (ops : ElementOps α) (kind : MatrixKind) (t : Triangle)
    (d : DiagonalStorage) (m : Matrix α) (i j : Nat) : Entry α :=
  if i = j then
    match d with
    | .implicitUnit => .unit
    | .explicit => .val (if kind = .hermitian then ops.realIfNeeded (m.get i i) else m.get i i)
  else if t.contains i j then .val (m.get i j)
  else .val (match kind with
    | .hermitian => ops.conjIfNeeded (m.get j i)
    | .symmetric => m.get j i
    | .triangular => ops.zero)

/-- [linalg.general]/4-5: the diagonal is accessed exactly with an explicit
diagonal. -/
theorem accessed_diagonal (t : Triangle) (d : DiagonalStorage) (i : Nat) :
    accessed t d i i = true ↔ d = .explicit := by
  cases t <;> cases d <;> simp [accessed, Triangle.contains]

/-- [linalg.general]/4: nothing outside the specified triangle is accessed. -/
theorem accessed_in_triangle (t : Triangle) (d : DiagonalStorage) (i j : Nat)
    (h : accessed t d i j = true) : t.contains i j = true := by
  simp only [accessed, Bool.and_eq_true] at h
  exact h.1

/-- [linalg.general]/4-5: the values the algorithm uses depend only on the
accessed elements: two matrices that agree on every accessed element are
interchangeable. (Example of /4: "It would not be a precondition violation
for the non-accessed matrix element to be non-zero.") -/
theorem effectiveEntry_congr (ops : ElementOps α) (kind : MatrixKind) (t : Triangle)
    (d : DiagonalStorage) (m m' : Matrix α)
    (h : ∀ i j, accessed t d i j = true → m.get i j = m'.get i j) (i j : Nat) :
    effectiveEntry ops kind t d m i j = effectiveEntry ops kind t d m' i j := by
  unfold effectiveEntry
  by_cases hij : i = j
  · subst hij
    cases d
    · simp
    · have := h i i ((accessed_diagonal t .explicit i).mpr rfl)
      simp [this]
  · simp only [hij, ite_false]
    by_cases hc : t.contains i j = true
    · have := h i j (by simp [accessed, hc, hij])
      simp [hc, this]
    · have hji : t.contains j i = true := by
        cases t <;> simp [Triangle.contains] at hc ⊢ <;> omega
      have := h j i (by
        simp only [accessed, hji, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff]
        right
        simp; omega)
      simp [hc, this]

/-- [linalg.general]/4: for a `symmetric` function with an explicit diagonal
the matrix used is symmetric. -/
theorem effectiveEntry_symmetric (ops : ElementOps α) (t : Triangle) (m : Matrix α)
    (i j : Nat) :
    effectiveEntry ops .symmetric t .explicit m i j =
      effectiveEntry ops .symmetric t .explicit m j i := by
  unfold effectiveEntry
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : ¬ j = i := fun h => hij h.symm
    simp only [hij, hji, ite_false]
    cases t <;> simp only [Triangle.contains, decide_eq_true_eq] <;>
      by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i <;> simp [h1, h2] <;> omega

end access

/-! ### [linalg.general]/4 example -/

/-- [linalg.general]/4 example: `triangular_matrix_vector_2x2_product`,
transcribed: the branch for `lower_triangle_t` reads `m[0,0]`, `m[1,0]`,
`m[1,1]`; the branch for `upper_triangle_t` reads `m[0,0]`, `m[0,1]`,
`m[1,1]`. Returns `(y[0], y[1])`. -/
def triangularMatrixVector2x2Product (m : Matrix Int) (t : Triangle) (x : Nat → Int) :
    Int × Int :=
  match t with
  | .lower => (m.get 0 0 * x 0, m.get 1 0 * x 0 + m.get 1 1 * x 1)
  | .upper => (m.get 0 0 * x 0 + m.get 0 1 * x 1, m.get 1 1 * x 1)

/-- [linalg.general]/4: integer element operations (conjugation and real part
are the identity). -/
def intOps : ElementOps Int := ⟨0, id, id⟩

/-- [linalg.general]/4-5: the general rule for a matrix-vector product
`y = A x`: each `y[i]` is the sum over `j` of the effective entry times
`x[j]`. -/
def effectiveMatVec (kind : MatrixKind) (t : Triangle) (d : DiagonalStorage) (m : Matrix Int)
    (x : Nat → Int) (i : Nat) : Int :=
  (List.range m.cols).foldl
    (fun acc j => acc + (effectiveEntry intOps kind t d m i j).mulLeft (· * ·) (x j)) 0

/-- [linalg.general]/4 example: a 2×2 matrix `[[a, b], [c, e]]`. -/
def mat2 (a b c e : Int) : Matrix Int :=
  ⟨2, 2, fun i j => match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | _, _ => e⟩

/-- [linalg.general]/4 example: the example function implements the general
rule for `triangular` functions with an explicit diagonal, for every 2×2
matrix and vector. -/
theorem triangular2x2_spec (a b c e : Int) (t : Triangle) (x : Nat → Int) :
    triangularMatrixVector2x2Product (mat2 a b c e) t x =
      (effectiveMatVec .triangular t .explicit (mat2 a b c e) x 0,
       effectiveMatVec .triangular t .explicit (mat2 a b c e) x 1) := by
  cases t <;>
    simp [triangularMatrixVector2x2Product, effectiveMatVec, effectiveEntry, mat2,
      Entry.mulLeft, Triangle.contains, intOps, List.range, List.range.loop]

-- "It would not be a precondition violation for the non-accessed matrix
-- element to be non-zero": the non-accessed element does not affect the result
#guard triangularMatrixVector2x2Product (mat2 1 99 3 4) .lower (fun i => [5, 6].getD i 0) =
  triangularMatrixVector2x2Product (mat2 1 0 3 4) .lower (fun i => [5, 6].getD i 0)
#guard triangularMatrixVector2x2Product (mat2 1 2 99 4) .upper (fun i => [5, 6].getD i 0) = (17, 24)
#guard triangularMatrixVector2x2Product (mat2 1 2 3 4) .lower (fun i => [5, 6].getD i 0) = (5, 39)
-- symmetric: the other triangle is mirrored; implicit unit diagonal: the
-- diagonal is not read
#guard effectiveMatVec .symmetric .upper .explicit (mat2 1 2 99 4) (fun i => [5, 6].getD i 0) 1 = 34
#guard effectiveMatVec .triangular .lower .implicitUnit (mat2 77 0 3 88)
  (fun i => [5, 6].getD i 0) 1 = 21

/-! ## [linalg.general]/6 -/

/-- [linalg.general]/6: the functions that are called unqualified "within all
the functions in [linalg]". -/
def unqualifiedCallNames : List String := ["abs", "conj", "imag", "real"]

/-- [linalg.general]/6: how a call names its callee: by an unqualified name
(so that argument-dependent lookup applies, [basic.lookup.argdep]) or by a
qualified name. -/
inductive CallForm where
  | unqualified | qualified
  deriving Repr, DecidableEq

/-- [linalg.general]/6: a call made inside the implementation of a [linalg]
function. -/
structure LibCall where
  callee : String
  form : CallForm
  deriving Repr, DecidableEq

/-- [linalg.general]/6: "any calls to `abs`, `conj`, `imag`, and `real` are
unqualified": the requirement on the calls an implementation makes. -/
def unqualifiedCallsRule (calls : List LibCall) : Bool :=
  calls.all fun c => !unqualifiedCallNames.contains c.callee || c.form == .unqualified

#guard unqualifiedCallsRule [⟨"abs", .unqualified⟩, ⟨"sqrt", .qualified⟩]
#guard !unqualifiedCallsRule [⟨"conj", .qualified⟩]

/-- [linalg.general]/6: the rule holds of a list of calls iff it holds of
each call. -/
theorem unqualifiedCallsRule_append (a b : List LibCall) :
    unqualifiedCallsRule (a ++ b) = (unqualifiedCallsRule a && unqualifiedCallsRule b) := by
  simp [unqualifiedCallsRule, List.all_append]

/-! ## [linalg.general]/7-8: alias and overlap -/

/-- [linalg.overview]/1, [linalg.general]/7-8: an `mdspan` ([views.multidim])
as a view: its extents and, for each multidimensional index, the element
(object) that `x[i...]` refers to. `Elem` is the type of element
identities. -/
structure MdspanView (Elem : Type) where
  /-- `x.extents()`. -/
  extents : List Nat
  /-- The element `x[i...]` refers to. -/
  ref : List Nat → Elem

/-- [linalg.general]/7-8, [mdspan.overview]: "a pack of integers `i` which is
a multidimensional index in `e`": same rank and `0 ≤ i_k < e_k`. -/
def isIndexIn : List Nat → List Nat → Bool
  | [], [] => true
  | e :: es, i :: is => decide (i < e) && isIndexIn es is
  | _, _ => false

section alias
variable {Elem : Type}

/-- [linalg.general]/7: "Two `mdspan` objects `x` and `y` *alias* each other,
if they have the same extents `e`, and for every pack of integers `i` which is
a multidimensional index in `e`, `x[i...]` and `y[i...]` refer to the same
element." -/
def Alias (x y : MdspanView Elem) : Prop :=
  x.extents = y.extents ∧ ∀ i, isIndexIn x.extents i = true → x.ref i = y.ref i

/-- [linalg.general]/8: "Two `mdspan` objects `x` and `y` *overlap* each
other, if for some pack of integers `i` that is a multidimensional index in
`x.extents()`, there exists a pack of integers `j` that is a multidimensional
index in `y.extents()`, such that `x[i...]` and `y[j...]` refer to the same
element." -/
def Overlap (x y : MdspanView Elem) : Prop :=
  ∃ i, isIndexIn x.extents i = true ∧ ∃ j, isIndexIn y.extents j = true ∧ x.ref i = y.ref j

/-- [linalg.general]/7: every `mdspan` aliases itself. -/
theorem Alias.refl (x : MdspanView Elem) : Alias x x := ⟨rfl, fun _ _ => rfl⟩

/-- [linalg.general]/7: aliasing is symmetric ("alias each other"). -/
theorem Alias.symm {x y : MdspanView Elem} (h : Alias x y) : Alias y x :=
  ⟨h.1.symm, fun i hi => (h.2 i (h.1 ▸ hi)).symm⟩

/-- [linalg.general]/7: aliasing is transitive. -/
theorem Alias.trans {x y z : MdspanView Elem} (h₁ : Alias x y) (h₂ : Alias y z) :
    Alias x z :=
  ⟨h₁.1.trans h₂.1, fun i hi => (h₁.2 i hi).trans (h₂.2 i (h₁.1 ▸ hi))⟩

/-- [linalg.general]/8: overlapping is symmetric ("overlap each other"). -/
theorem Overlap.symm {x y : MdspanView Elem} (h : Overlap x y) : Overlap y x := by
  obtain ⟨i, hi, j, hj, e⟩ := h
  exact ⟨j, hj, i, hi, e.symm⟩

/-- [linalg.general]/7: the all-zero index is in extents whose every extent
is positive. -/
theorem zero_isIndexIn (e : List Nat) (h : ∀ n ∈ e, 0 < n) :
    isIndexIn e (e.map fun _ => 0) = true := by
  induction e with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map, isIndexIn, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h a (by simp), ih fun n hn => h n (by simp [hn])⟩

/-- [linalg.general]/8 (note): "Aliasing is a special case of overlapping",
for views that have at least one element (every extent positive); two empty
views alias vacuously but share no element. -/
theorem Alias.overlap {x y : MdspanView Elem} (h : Alias x y) (hne : ∀ n ∈ x.extents, 0 < n) :
    Overlap x y := by
  have hz := zero_isIndexIn x.extents hne
  exact ⟨_, hz, _, h.1 ▸ hz, h.2 _ hz⟩

/-- [linalg.general]/8 (note): "If `x` and `y` do not overlap, then they also
do not alias each other" (for non-empty views). -/
theorem not_alias_of_not_overlap {x y : MdspanView Elem} (hne : ∀ n ∈ x.extents, 0 < n)
    (h : ¬ Overlap x y) : ¬ Alias x y := fun ha => h (ha.overlap hne)

end alias

/-- [linalg.general]/7-8 example: a rank-1 view of `n` consecutive elements of
an array starting at element `start`. -/
def spanView (start n : Nat) : MdspanView Nat := ⟨[n], fun i => start + i.headD 0⟩

/-- [linalg.general]/8: `[0,4)` and `[3,5)` overlap (element 3). -/
example : Overlap (spanView 0 4) (spanView 3 2) := ⟨[3], by decide, [0], by decide, rfl⟩

/-- [linalg.general]/7: but they do not alias: their extents differ. -/
example : ¬ Alias (spanView 0 4) (spanView 3 2) := fun h => by
  have := h.1
  simp [spanView] at this

/-- [linalg.general]/7: same extents but shifted elements do not alias. -/
example : ¬ Alias (spanView 0 4) (spanView 1 4) := fun h => by
  have := h.2 [0] (by decide)
  simp [spanView] at this

/-- [linalg.general]/8: disjoint ranges do not overlap. -/
example : ¬ Overlap (spanView 0 2) (spanView 2 2) := by
  rintro ⟨i, hi, j, hj, e⟩
  match i, j with
  | [a], [b] =>
    simp [spanView, isIndexIn] at hi hj e
    omega
  | [], _ => simp [spanView, isIndexIn] at hi
  | _ :: _ :: _, _ => simp [spanView, isIndexIn] at hi
  | [_], [] => simp [spanView, isIndexIn] at hj
  | [_], _ :: _ :: _ => simp [spanView, isIndexIn] at hj

end CppStd.Numerics.Part05
