import CppStd.Numerics.Part06.Mdspan

/-!
# [linalg.tags] Tag classes

The tag classes of [linalg.tags.order], [linalg.tags.triangle] and
[linalg.tags.diagonal], and the properties they express: which entries of a
matrix a triangle gives access to, and whether the diagonal is accessed.
-/

namespace CppStd.Numerics.Part06

/-! ### Triangular numbers -/

/-- The number of entries of the upper triangle of an `n × n` matrix:
`n × (n + 1) / 2`, the `required_span_size()` of a packed layout. -/
def tri (n : Nat) : Nat := n * (n + 1) / 2

/-- `n × (n + 1)` is even. -/
theorem two_dvd_mul_succ (n : Nat) : 2 ∣ n * (n + 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h2 : n = 2 * (n / 2) := by omega
    exact Nat.dvd_mul_right_of_dvd (⟨_, h2⟩ : 2 ∣ n) (n + 1)
  · have h2 : n + 1 = 2 * (n / 2 + 1) := by omega
    rw [Nat.mul_comm]
    exact Nat.dvd_mul_right_of_dvd (⟨_, h2⟩ : 2 ∣ n + 1) n

theorem tri_two_mul (n : Nat) : 2 * tri n = n * (n + 1) := by
  unfold tri
  exact Nat.mul_div_cancel_left' (two_dvd_mul_succ n)

/-- The recurrence of the triangular numbers. -/
theorem tri_succ (n : Nat) : tri (n + 1) = tri n + n + 1 := by
  have h1 := tri_two_mul n
  have h2 := tri_two_mul (n + 1)
  have h3 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
    simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm]
  generalize hp : (n + 1) * (n + 2) = p at h2 h3
  generalize hn : n * (n + 1) = t at h1 h3
  omega

theorem tri_zero : tri 0 = 0 := rfl

/-- Triangular numbers are monotone. -/
theorem tri_mono {m n : Nat} (h : m ≤ n) : tri m ≤ tri n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri_succ]; omega

/-- Triangular numbers are strictly monotone. -/
theorem tri_strict_mono {m n : Nat} (h : m < n) : tri m < tri n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [tri_succ]
  have := tri_mono (Nat.le_add_right m k)
  omega

/- [linalg.layout.packed.obs]/1, note: a 5 x 5 packed matrix stores 15
elements. -/
#guard tri 5 = 15
#guard tri 0 = 0
#guard tri 1 = 1
#guard tri 3 = 6

/-! ### [linalg.tags.order] Storage order tags -/

/-- The storage order tags `column_major_t` and `row_major_t`
([linalg.tags.order]/1): they describe the order of elements in an `mdspan`
with `layout_blas_packed` layout. -/
inductive StorageOrder where
  /-- `column_major_t`: column-major order. -/
  | columnMajor
  /-- `row_major_t`: row-major order. -/
  | rowMajor
  deriving Repr, DecidableEq, Inhabited

/-- `column_major`. -/
def columnMajor : StorageOrder := .columnMajor

/-- `row_major`. -/
def rowMajor : StorageOrder := .rowMajor

/-- The opposite storage order ([linalg.transp.transposed]/2, `OppositeStorageOrder`). -/
def StorageOrder.swap : StorageOrder → StorageOrder
  | .columnMajor => .rowMajor
  | .rowMajor => .columnMajor

theorem StorageOrder.swap_swap (so : StorageOrder) : so.swap.swap = so := by
  cases so <;> rfl

/-! ### [linalg.tags.triangle] Triangle tags -/

/-- The triangle tags `upper_triangle_t` and `lower_triangle_t`
([linalg.tags.triangle]/1): whether algorithms access the upper or the lower
triangle of a matrix. -/
inductive Triangle where
  /-- `upper_triangle_t`: the upper triangle. -/
  | upper
  /-- `lower_triangle_t`: the lower triangle. -/
  | lower
  deriving Repr, DecidableEq, Inhabited

/-- `upper_triangle`. -/
def upperTriangle : Triangle := .upper

/-- `lower_triangle`. -/
def lowerTriangle : Triangle := .lower

/-- The opposite triangle. -/
def Triangle.swap : Triangle → Triangle
  | .upper => .lower
  | .lower => .upper

theorem Triangle.swap_swap (t : Triangle) : t.swap.swap = t := by
  cases t <;> rfl

/-- The entries `(i, j)` of a matrix that a triangle tag gives access to:
row `i`, column `j` (`true` if the entry is in the triangle). -/
def Triangle.contains (t : Triangle) (i j : Nat) : Bool :=
  match t with
  | .upper => i <= j
  | .lower => j <= i

theorem Triangle.contains_comm (t : Triangle) (i j : Nat) :
    t.contains i j = t.swap.contains j i := by
  cases t <;> simp [Triangle.contains, Triangle.swap]

theorem Triangle.contains_refl (t : Triangle) (i : Nat) : t.contains i i = true := by
  cases t <;> simp [Triangle.contains]

/-- The diagonal belongs to both triangles. -/
theorem Triangle.contains_diagonal (_t t' : Triangle) (i : Nat) : t'.contains i i = true :=
  t'.contains_refl i

/-- Only the diagonal is in both triangles. -/
theorem Triangle.contains_both_iff (i j : Nat) :
    Triangle.upper.contains i j = true ∧ Triangle.lower.contains i j = true ↔ i = j := by
  simp [Triangle.contains]
  omega

/-- The upper triangle of the transpose is the lower triangle. -/
theorem Triangle.upper_lower_comm (i j : Nat) :
    Triangle.upper.contains i j = Triangle.lower.contains j i := by
  simp [Triangle.contains]

/-- The entries of a triangle of an `N × N` matrix, row by row, as a list. -/
def Triangle.entries (t : Triangle) (N : Nat) : List (Nat × Nat) :=
  (List.range N).flatMap fun i =>
    ((List.range N).filter fun j => t.contains i j).map fun j => (i, j)

theorem Triangle.mem_entries_iff {t : Triangle} {N i j : Nat} (hi : i < N) (hj : j < N) :
    (i, j) ∈ t.entries N ↔ t.contains i j = true := by
  simp [Triangle.entries, hi, hj]

/-- The number of columns `j < N` with `i ≤ j`. -/
theorem countP_range_le (i N : Nat) : List.countP (fun j => i <= j) (List.range N) = N - i := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_singleton]
    by_cases h : i <= n <;> simp [h] <;> omega

/-- The number of columns `j < N` with `j ≤ i`. -/
theorem countP_range_ge (i N : Nat) : List.countP (fun j => j <= i) (List.range N) =
    if i < N then i + 1 else N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_singleton]
    by_cases h : n <= i <;> by_cases h' : i < n <;> simp [h, h'] <;> omega

/-- The sum of `g i + 1` over a list is the sum of `g` plus the length. -/
private theorem sum_map_add_one {α : Type} (g : α → Nat) : ∀ l : List α,
    (l.map fun a => g a + 1).sum = (l.map g).sum + l.length := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih => simp [List.sum_cons, ih]; omega

/-- The sum of `N - i` over `i < N` is `tri N` times two minus ... computed
recursively: it satisfies the triangular recurrence. -/
private theorem sum_sub_range (N : Nat) : ((List.range N).map fun i => N - i).sum = tri N := by
  induction N with
  | zero => simp [tri]
  | succ n ih =>
    have hmap : (List.range (n + 1)).map (fun i => n + 1 - i) =
        ((List.range n).map fun i => n - i + 1) ++ [n + 1 - n] := by
      rw [List.range_succ, List.map_append]
      simp
      intro a ha
      omega
    rw [hmap, List.sum_append, sum_map_add_one, ih, List.length_range]
    simp only [List.sum_singleton, Nat.add_sub_cancel_left]
    exact (tri_succ n).symm

/-- The sum of `i + 1` over `i < N` is `tri N`. -/
private theorem sum_add_one_range (N : Nat) : ((List.range N).map fun i => i + 1).sum = tri N := by
  induction N with
  | zero => simp [tri]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton]
    simp only [List.sum_singleton]
    exact (tri_succ n).symm

/-- The number of entries of the triangle of an `N × N` matrix is `tri N =
N × (N + 1) / 2`: the same count as `required_span_size()` of a packed layout
([linalg.layout.packed.obs]/1). -/
theorem Triangle.length_entries (t : Triangle) (N : Nat) :
    (t.entries N).length = N * (N + 1) / 2 := by
  rw [Triangle.entries, List.length_flatMap]
  cases t with
  | upper =>
    have hrow : ∀ i ∈ List.range N,
        (((List.range N).filter fun j => Triangle.upper.contains i j).map fun j => (i, j)).length
          = N - i := by
      intro i hi
      have hiN : i < N := List.mem_range.1 hi
      simp only [List.length_map, ← List.countP_eq_length_filter, Triangle.contains]
      exact countP_range_le i N
    rw [List.map_congr_left hrow]
    exact sum_sub_range N
  | lower =>
    have hrow : ∀ i ∈ List.range N,
        (((List.range N).filter fun j => Triangle.lower.contains i j).map fun j => (i, j)).length
          = i + 1 := by
      intro i hi
      have hiN : i < N := List.mem_range.1 hi
      simp only [List.length_map, ← List.countP_eq_length_filter, Triangle.contains]
      rw [countP_range_ge i N]
      simp only [hiN, ite_true]
    rw [List.map_congr_left hrow]
    exact sum_add_one_range N

/-! ### [linalg.tags.diagonal] Diagonal tags -/

/-- The diagonal tags `implicit_unit_diagonal_t` and `explicit_diagonal_t`
([linalg.tags.diagonal]/1): whether algorithms access the diagonal entries and,
if not, how they interpret the implicit diagonal values. -/
inductive Diagonal where
  /-- `implicit_unit_diagonal_t`: an implicit unit diagonal is assumed. -/
  | implicitUnit
  /-- `explicit_diagonal_t`: an explicit diagonal is used. -/
  | explicit
  deriving Repr, DecidableEq, Inhabited

/-- `implicit_unit_diagonal`. -/
def implicitUnitDiagonal : Diagonal := .implicitUnit

/-- `explicit_diagonal`. -/
def explicitDiagonal : Diagonal := .explicit

/-- Whether algorithms access the matrix's diagonal entries
([linalg.tags.diagonal]/1). -/
def Diagonal.accessesDiagonal (d : Diagonal) : Bool :=
  match d with
  | .implicitUnit => false
  | .explicit => true

theorem Diagonal.accessesDiagonal_explicit : Diagonal.accessesDiagonal .explicit = true := rfl

/-- [linalg.tags.diagonal]/2: with `implicit_unit_diagonal_t`, the diagonal is
not accessed; its values are assumed to be the multiplicative unit. -/
theorem Diagonal.not_accessesDiagonal_implicitUnit :
    Diagonal.accessesDiagonal .implicitUnit = false := rfl

/-- The value an algorithm assumes for the entry `(i, i)` of the diagonal: the
stored value for `explicit_diagonal_t`, the unit for `implicit_unit_diagonal_t`
([linalg.tags.diagonal]/2–3). -/
def Diagonal.diagonalValue (d : Diagonal) (one : α) (stored : α) : α :=
  match d with
  | .implicitUnit => one
  | .explicit => stored

theorem Diagonal.diagonalValue_explicit (stored : α) (one : α) :
    Diagonal.diagonalValue .explicit one stored = stored := rfl

theorem Diagonal.diagonalValue_implicitUnit (stored : α) (one : α) :
    Diagonal.diagonalValue .implicitUnit one stored = one := rfl

/-- [linalg.tags.triangle]/1: the triangle restriction is also subject to the
implicit unit diagonal: an algorithm with `implicit_unit_diagonal_t` accesses
exactly the entries of the triangle off the diagonal. -/
def AccessPattern (t : Triangle) (d : Diagonal) (i j : Nat) : Prop :=
  t.contains i j ∧ (d.accessesDiagonal ∨ i ≠ j)

theorem AccessPattern.explicit_iff (t : Triangle) (i j : Nat) :
    AccessPattern t .explicit i j ↔ t.contains i j := by
  simp [AccessPattern, Diagonal.accessesDiagonal]

theorem AccessPattern.implicitUnit_iff (t : Triangle) (i j : Nat) :
    AccessPattern t .implicitUnit i j ↔ t.contains i j ∧ i ≠ j := by
  simp [AccessPattern, Diagonal.accessesDiagonal]

theorem AccessPattern.not_diagonal_implicitUnit (t : Triangle) (i : Nat) :
    ¬ AccessPattern t .implicitUnit i i := by
  simp [AccessPattern, Diagonal.accessesDiagonal]

/-- The access pattern is the triangle's entries restricted to the off-diagonal
ones for an implicit unit diagonal. -/
theorem AccessPattern.subset (t : Triangle) (d : Diagonal) (i j : Nat)
    (h : AccessPattern t d i j) : t.contains i j := h.1

end CppStd.Numerics.Part06
