import CppStd.Numerics.Part06.Packed

/-!
# [linalg.layout.packed.overview] The storage scheme of `layout_blas_packed`

The prose of [linalg.layout.packed.overview]/1–3 describes a *storage scheme*:
a square matrix stores only the entries of one triangle, packed contiguously
line by line (column by column from the top entry for `column_major_t`, row by
row from the leftmost entry for `row_major_t`).  This module makes that scheme a
datum: `packedOrder N t so` is the list of the stored `(row, column)` pairs in
the order in which they occupy the `required_span_size()` storage locations.
The main theorem `packedOrder_idxOf` identifies the position of an entry in
that list with the exposition-only index function `packedIndex` of
[linalg.layout.packed.obs], so the figure of the overview becomes a theorem:
the `k`-th storage location holds the `k`-th entry of the triangle in storage
order (`packedOrder_getElem`).

* [linalg.layout.packed.overview]/1: `Triangle` selects the stored triangle
  (`packedOrder_mem`), `StorageOrder` selects the packing order
  (`packedOrder_pairwise`, `packedOrder_columnMajor_eq_swapped`).
* [linalg.layout.packed.overview]/2–3: the column-major and row-major orders.
* [linalg.layout.packed.overview]/4 (note): the BLAS packed types.
-/

namespace CppStd.Numerics.Part06

/-! ### Positions in lists -/

/-- The position of `g x` in `map g l` is the position of `x` in `l` when `g`
is injective. -/
theorem idxOf_map_of_inj {α β : Type} [DecidableEq α] [DecidableEq β] {g : α → β}
    (hg : ∀ a b, g a = g b → a = b) : ∀ (l : List α) (x : α), x ∈ l →
    (l.map g).idxOf (g x) = l.idxOf x := by
  intro l
  induction l with
  | nil => intro x h; cases h
  | cons a l ih =>
    intro x h
    rw [List.map_cons]
    by_cases hax : a = x
    · subst hax
      simp [List.idxOf_cons]
    · have hx : x ∈ l := (List.mem_cons.1 h).resolve_left (fun e => hax e.symm)
      have hga : g a ≠ g x := fun e => hax (hg _ _ e)
      simp [List.idxOf_cons, hax, hga, ih x hx]

/-- The position of `k` in `range n` is `k`. -/
theorem idxOf_range {k n : Nat} (h : k < n) : (List.range n).idxOf k = k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.idxOf_append]
    by_cases h' : k ∈ List.range m
    · rw [ite_eq_left h']; exact ih (List.mem_range.1 h')
    · have hk' : ¬ k < m := fun hlt => h' (List.mem_range.2 hlt)
      have hk : k = m := by omega
      subst hk
      rw [ite_eq_right (by simp)]
      simp

/-! ### One line of the packing -/

/-- [linalg.layout.packed.overview]/2–3: a *line* of the packing is a column
(`column_major_t`) or a row (`row_major_t`) of the matrix.  The number of
entries stored in line `l` of an `N × N` matrix: in the "short" case of
[linalg.layout.packed.obs]/5 (`column_major_t` with `upper_triangle_t`, or
`row_major_t` with `lower_triangle_t`) line `l` holds the entries `0, …, l`; in
the other ("long") case it holds the entries `l, …, N - 1`. -/
def packedLineLen (N : Nat) (cA : Bool) (l : Nat) : Nat :=
  if l < N then (if cA then l + 1 else N - l) else 0

/-- The index (row in a column, column in a row) of the `k`-th stored entry of
line `l`: `k` itself in the short case, `l + k` in the long case. -/
def packedLineK (cA : Bool) (l k : Nat) : Nat :=
  if cA then k else l + k

/-- The `(row, column)` pair stored for line `l` and index `k`: a column-major
line is a column, so the index is the row. -/
def packedPair (so : StorageOrder) (l k : Nat) : Nat × Nat :=
  if so == .columnMajor then (k, l) else (l, k)

/-- The entries of line `l` in storage order. -/
def packedLine (N : Nat) (t : Triangle) (so : StorageOrder) (l : Nat) : List (Nat × Nat) :=
  (List.range (packedLineLen N (packedCaseA t so) l)).map
    (fun k => packedPair so l (packedLineK (packedCaseA t so) l k))

/-- The line index of the canonical entry `(i, j)` with `i ≤ j` (the form in
which `packedIndex` of [linalg.layout.packed.obs]/5 computes an offset): the
column `j` in the short case, the row `i` in the long case. -/
def packedLineOf (cA : Bool) (i j : Nat) : Nat :=
  if cA then j else i

/-- The index of the canonical entry `(i, j)` with `i ≤ j` within its line. -/
def packedWithin (cA : Bool) (i j : Nat) : Nat :=
  if cA then i else j - i

/-- The key identifying the line of a stored pair: its column for column-major
storage, its row for row-major storage. -/
def packedKey (so : StorageOrder) (p : Nat × Nat) : Nat :=
  if so == .columnMajor then p.2 else p.1

/-- The index of a stored pair within its line. -/
def packedInnerKey (so : StorageOrder) (p : Nat × Nat) : Nat :=
  if so == .columnMajor then p.1 else p.2

/-- The `(row, column)` pair stored for the canonical entry `(i, j)`, `i ≤ j`. -/
def packedEntry (so : StorageOrder) (cA : Bool) (i j : Nat) : Nat × Nat :=
  packedPair so (packedLineOf cA i j) (packedLineK cA (packedLineOf cA i j) (packedWithin cA i j))

theorem packedLine_length (N : Nat) (t : Triangle) (so : StorageOrder) (l : Nat) :
    (packedLine N t so l).length = packedLineLen N (packedCaseA t so) l := by
  simp [packedLine]

/-- Every entry of a line has that line's key. -/
theorem packedLine_key (N : Nat) (t : Triangle) (so : StorageOrder) {l : Nat} {p : Nat × Nat}
    (h : p ∈ packedLine N t so l) : packedKey so p = l := by
  rcases List.mem_map.1 h with ⟨k, _, rfl⟩
  cases so with
  | columnMajor => simp [packedPair, packedKey]
  | rowMajor => simp [packedPair, packedKey]

theorem packedLine_innerKey (so : StorageOrder) (l k : Nat) :
    packedInnerKey so (packedPair so l k) = k := by
  cases so with
  | columnMajor => simp [packedPair, packedInnerKey]
  | rowMajor => simp [packedPair, packedInnerKey]

/-- Membership in a line: the pair lies in the stored triangle, within bounds,
and its line key is `l`. -/
theorem packedLine_mem (N : Nat) (t : Triangle) (so : StorageOrder) (l : Nat) (r c : Nat) :
    (r, c) ∈ packedLine N t so l ↔
      l < N ∧ r < N ∧ c < N ∧ t.contains r c ∧ packedKey so (r, c) = l := by
  by_cases hlN : l < N
  · cases so with
    | columnMajor =>
        cases t with
        | upper =>
          simp [packedLine, packedPair, packedLineK, packedLineLen, hlN, packedCaseA,
            packedKey, List.mem_map, Triangle.contains]
          constructor
          · rintro ⟨k, hk, rfl, rfl⟩
            exact ⟨by omega, by omega, by omega, rfl⟩
          · rintro ⟨_, hr, _, hle, heq⟩
            refine ⟨r, ?_, ?_, ?_⟩ <;> omega
        | lower =>
          simp [packedLine, packedPair, packedLineK, packedLineLen, hlN, packedCaseA,
            packedKey, List.mem_map, Triangle.contains]
          constructor
          · rintro ⟨k, hk, rfl, rfl⟩
            exact ⟨by omega, by omega, by omega, rfl⟩
          · rintro ⟨_, hr, hc, hle, heq⟩
            refine ⟨r - l, ?_, ?_, ?_⟩
            · omega
            · omega
            · omega
    | rowMajor =>
        cases t with
        | upper =>
          simp [packedLine, packedPair, packedLineK, packedLineLen, hlN, packedCaseA,
            packedKey, List.mem_map, Triangle.contains]
          constructor
          · rintro ⟨k, hk, rfl, rfl⟩
            exact ⟨by omega, by omega, by omega, rfl⟩
          · rintro ⟨_, hr, hc, hle, heq⟩
            refine ⟨c - l, ?_, ?_, ?_⟩
            · omega
            · omega
            · omega
        | lower =>
          simp [packedLine, packedPair, packedLineK, packedLineLen, hlN, packedCaseA,
            packedKey, List.mem_map, Triangle.contains]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨by omega, by omega, by omega, by omega⟩
          · intro h
            obtain ⟨_, hc, hle, heq⟩ := h
            exact ⟨by omega, by omega⟩
  · simp [packedLine, packedLineLen, hlN]

/-- The entries of a line are ordered by their index in the line. -/
theorem packedLine_pairwise (N : Nat) (t : Triangle) (so : StorageOrder) (l : Nat) :
    (packedLine N t so l).Pairwise (fun a b => packedInnerKey so a < packedInnerKey so b) := by
  have hp : (List.range (packedLineLen N (packedCaseA t so) l)).Pairwise (· < ·) :=
    List.pairwise_lt_range
  rw [packedLine]
  refine List.Pairwise.map (fun k => packedPair so l (packedLineK (packedCaseA t so) l k)) ?_ hp
  intro a b h
  rw [packedLine_innerKey, packedLine_innerKey]
  by_cases hA : packedCaseA t so = true
  · simp only [packedLineK, ite_eq_left hA]
    exact h
  · simp only [packedLineK, ite_eq_right hA]
    omega

/-- The entries of a line are distinct. -/
theorem packedLine_nodup (N : Nat) (t : Triangle) (so : StorageOrder) (l : Nat) :
    (packedLine N t so l).Nodup := by
  have hp : (List.range (packedLineLen N (packedCaseA t so) l)).Nodup := List.nodup_range
  rw [packedLine]
  refine List.Pairwise.map (fun k => packedPair so l (packedLineK (packedCaseA t so) l k)) ?_ hp
  intro a b h heq
  apply h
  have h' := congrArg (packedInnerKey so) heq
  rw [packedLine_innerKey, packedLine_innerKey] at h'
  by_cases hA : packedCaseA t so = true
  · simp only [packedLineK, ite_eq_left hA] at h'
    exact h'
  · simp only [packedLineK, ite_eq_right hA] at h'
    omega

/-- The pair stored for the canonical entry `(i, j)`, `i ≤ j`: `(i, j)` when the
storage order and the packing case agree (column-major short case, row-major
long case), the mirror `(j, i)` otherwise. -/
theorem packedEntry_spec (t : Triangle) (so : StorageOrder) {i j : Nat} (hij : i ≤ j) :
    packedEntry so (packedCaseA t so) i j =
      (if (so == .columnMajor) == packedCaseA t so then (i, j) else (j, i)) ∧
      packedKey so (packedEntry so (packedCaseA t so) i j) = packedLineOf (packedCaseA t so) i j ∧
      t.contains (packedEntry so (packedCaseA t so) i j).1 (packedEntry so (packedCaseA t so) i j).2 = true := by
  cases so with
  | columnMajor =>
      cases t with
      | upper =>
        simp [packedEntry, packedPair, packedLineK, packedLineOf, packedWithin, packedCaseA,
          packedKey, Triangle.contains, hij]
      | lower =>
        simp [packedEntry, packedPair, packedLineK, packedLineOf, packedWithin, packedCaseA,
          packedKey, Triangle.contains]
        omega
  | rowMajor =>
      cases t with
      | upper =>
        simp [packedEntry, packedPair, packedLineK, packedLineOf, packedWithin, packedCaseA,
          packedKey, Triangle.contains]
        omega
      | lower =>
        simp [packedEntry, packedPair, packedLineK, packedLineOf, packedWithin, packedCaseA,
          packedKey, Triangle.contains, hij]

/-- The canonical entry `(i, j)`, `i ≤ j`, `i, j < N`, is stored in its line. -/
theorem packedEntry_mem (N : Nat) (t : Triangle) (so : StorageOrder) {i j : Nat}
    (hij : i ≤ j) (hi : i < N) (hj : j < N) :
    packedEntry so (packedCaseA t so) i j ∈
      packedLine N t so (packedLineOf (packedCaseA t so) i j) := by
  obtain ⟨hpair, hkey, hcont⟩ := packedEntry_spec t so hij
  rw [packedLine_mem]
  have hline : packedLineOf (packedCaseA t so) i j < N := by
    by_cases hA : packedCaseA t so = true
    · rw [packedLineOf, ite_eq_left hA]; exact hj
    · rw [packedLineOf, ite_eq_right hA]; exact hi
  refine ⟨hline, ?_, ?_, hcont, hkey⟩
  · rw [hpair]
    by_cases h : (so == .columnMajor) == packedCaseA t so
    · rw [ite_eq_left h]; exact hi
    · rw [ite_eq_right h]; exact hj
  · rw [hpair]
    by_cases h : (so == .columnMajor) == packedCaseA t so
    · rw [ite_eq_left h]; exact hj
    · rw [ite_eq_right h]; exact hi

/-- The position of the canonical entry within its line. -/
theorem packedLine_idxOf (N : Nat) (t : Triangle) (so : StorageOrder) {i j : Nat}
    (hij : i ≤ j) (hi : i < N) (hj : j < N) :
    (packedLine N t so (packedLineOf (packedCaseA t so) i j)).idxOf
        (packedEntry so (packedCaseA t so) i j) = packedWithin (packedCaseA t so) i j := by
  rw [packedLine, packedEntry]
  have hmem : packedWithin (packedCaseA t so) i j ∈
      List.range (packedLineLen N (packedCaseA t so) (packedLineOf (packedCaseA t so) i j)) := by
    apply List.mem_range.2
    by_cases hA : packedCaseA t so = true
    · simp only [packedLineLen, packedLineOf, ite_eq_left hA, packedWithin, ite_eq_left hA, ite_eq_left hj]
      exact Nat.lt_succ_of_le hij
    · simp only [packedLineLen, packedLineOf, ite_eq_right hA, packedWithin, ite_eq_right hA]
      rw [ite_eq_left hi]
      omega
  rw [idxOf_map_of_inj (g := fun k => packedPair so (packedLineOf (packedCaseA t so) i j)
      (packedLineK (packedCaseA t so) (packedLineOf (packedCaseA t so) i j) k))
      (fun a b h => by
        have h' := congrArg (packedInnerKey so) h
        rw [packedLine_innerKey, packedLine_innerKey] at h'
        by_cases hA : packedCaseA t so = true
        · simp only [packedLineK, ite_eq_left hA] at h'
          exact h'
        · simp only [packedLineK, ite_eq_right hA] at h'
          omega) _ _ hmem,
    idxOf_range (List.mem_range.1 hmem)]


/-- The number of entries of the sub-triangle `i × i` at the end of the `m + i`
triangle, minus the `m × m` triangle in front of it, is `m i + tri i`. -/
theorem tri_le_sq (i : Nat) : tri i ≤ i * i := by
  cases i with
  | zero => simp [tri_zero]
  | succ n =>
    have h := tri_two_mul (n + 1)
    have h2 : (n + 1) * (n + 1 + 1) = (n + 1) * (n + 1) + (n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have hq : n + 1 ≤ (n + 1) * (n + 1) := by
      have := Nat.mul_le_mul_left (n + 1) (by omega : 1 ≤ n + 1)
      simpa using this
    generalize hn : (n + 1) * (n + 1) = q at h2 hq
    omega

theorem tri_sub_tri' (m i : Nat) : tri (m + i) - tri m = (m + i) * i - tri i + i := by
  have h1 := tri_two_mul m
  have h2 := tri_two_mul (m + i)
  have h3 := tri_two_mul i
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm i m] at h1 h2 h3
  have h4 : (m + i) * i = m * i + i * i := by simp only [Nat.add_mul]
  have hle : tri m ≤ tri (m + i) := tri_mono (Nat.le_add_right m i)
  have hX : tri i ≤ (m + i) * i :=
    Nat.le_trans (tri_le_sq i) (Nat.mul_le_mul_right i (Nat.le_add_left i m))
  generalize hmi : m * i = mi at h2 h4
  generalize hii : i * i = ii at h2 h3 h4
  generalize hmm : m * m = mm at h1 h2
  have hEq : tri (m + i) + tri i = tri m + (m + i) * i + i := by omega
  omega

/-- The number of entries of a triangle `i × i` inside the `N × N` triangle:
`tri N - tri (N - i) = N i - tri i + i` for `i ≤ N`. -/
theorem tri_sub_tri {N i : Nat} (h : i ≤ N) : tri N - tri (N - i) = N * i - tri i + i := by
  have hN : N - i + i = N := by omega
  have h := tri_sub_tri' (N - i) i
  rw [hN] at h
  exact h

/-! ### The storage order of the whole triangle -/

/-- The entries of lines `l, …, N - 1` of an `N × N` packed matrix, in storage
order: [linalg.layout.packed.overview]/2–3's "column by column" or "row by row". -/
def packedOrderFrom (N : Nat) (t : Triangle) (so : StorageOrder) (l : Nat) : List (Nat × Nat) :=
  if l < N then packedLine N t so l ++ packedOrderFrom N t so (l + 1) else []
termination_by N - l
decreasing_by omega

/-- [linalg.layout.packed.overview]/1: the storage scheme of a packed `N × N`
matrix with triangle `t` and storage order `so`: the stored `(row, column)`
pairs, in the order of the storage locations `0, …, required_span_size() - 1`. -/
def packedOrder (N : Nat) (t : Triangle) (so : StorageOrder) : List (Nat × Nat) :=
  packedOrderFrom N t so 0

theorem packedOrderFrom_cons (N : Nat) (t : Triangle) (so : StorageOrder) {l : Nat} (h : l < N) :
    packedOrderFrom N t so l = packedLine N t so l ++ packedOrderFrom N t so (l + 1) := by
  rw [packedOrderFrom, ite_eq_left h]

theorem packedOrderFrom_eq_nil (N : Nat) (t : Triangle) (so : StorageOrder) {l : Nat} (h : ¬ l < N) :
    packedOrderFrom N t so l = [] := by
  rw [packedOrderFrom, ite_eq_right h]

/-- The number of entries in lines `l, …, N - 1`: the short case stores
`tri N - tri l` entries (lines of lengths `l + 1, …, N`), the long case
`tri (N - l)` entries (lines of lengths `N - l, …, 1`). -/
theorem packedOrderFrom_length (N : Nat) (t : Triangle) (so : StorageOrder) :
    ∀ (d l : Nat), l + d = N →
      (packedOrderFrom N t so l).length =
        if packedCaseA t so then tri N - tri l else tri (N - l) := by
  intro d
  induction d with
  | zero =>
      intro l h
      have hnil := packedOrderFrom_eq_nil (N := N) (t := t) (so := so) (l := l) (by omega)
      rw [hnil]
      have hl : l = N := by omega
      subst hl
      simp [tri_zero]
  | succ d ih =>
      intro l h
      have hl : l < N := by omega
      rw [packedOrderFrom_cons N t so hl, List.length_append, packedLine_length, ih (l + 1) (by omega)]
      simp only [packedLineLen, ite_eq_left hl]
      by_cases hA : packedCaseA t so = true
      · rw [ite_eq_left hA, ite_eq_left hA, ite_eq_left hA]
        have h1 := tri_succ l
        have h2 : tri (l + 1) ≤ tri N := tri_mono (by omega)
        omega
      · rw [ite_eq_right hA, ite_eq_right hA, ite_eq_right hA]
        have h1 : N - l = (N - (l + 1)) + 1 := by omega
        rw [h1, tri_succ]
        omega

/-- Every pair stored in lines `l, …, N - 1` has a line key of at least `l`. -/
theorem packedOrderFrom_key_ge (N : Nat) (t : Triangle) (so : StorageOrder) :
    ∀ (d l : Nat), l + d = N → ∀ p ∈ packedOrderFrom N t so l, l ≤ packedKey so p := by
  intro d
  induction d with
  | zero =>
      intro l h p hp
      have hnil := packedOrderFrom_eq_nil (N := N) (t := t) (so := so) (l := l) (by omega)
      rw [hnil] at hp; cases hp
  | succ d ih =>
      intro l h p hp
      have hl : l < N := by omega
      rw [packedOrderFrom_cons N t so hl, List.mem_append] at hp
      rcases hp with hp | hp
      · rw [packedLine_key N t so hp]; exact Nat.le_refl _
      · exact Nat.le_of_succ_le (ih (l + 1) (by omega) p hp)

/-- Membership in the storage order: exactly the entries of the stored
triangle, within bounds. -/
theorem packedOrder_mem (N : Nat) (t : Triangle) (so : StorageOrder) (r c : Nat) :
    (r, c) ∈ packedOrder N t so ↔ r < N ∧ c < N ∧ t.contains r c := by
  constructor
  · intro h
    have : ∀ (d l : Nat), l + d = N → (r, c) ∈ packedOrderFrom N t so l →
        r < N ∧ c < N ∧ t.contains r c := by
      intro d
      induction d with
      | zero =>
          intro l h hm
          have hnil := packedOrderFrom_eq_nil (N := N) (t := t) (so := so) (l := l) (by omega)
          rw [hnil] at hm; cases hm
      | succ d ih =>
          intro l h hm
          have hl : l < N := by omega
          rw [packedOrderFrom_cons N t so hl, List.mem_append] at hm
          rcases hm with hm | hm
          · obtain ⟨_, hr, hc, hcont, _⟩ := (packedLine_mem N t so l r c).1 hm
            exact ⟨hr, hc, hcont⟩
          · exact ih (l + 1) (by omega) hm
    exact this N 0 (Nat.zero_add N) h
  · intro ⟨hr, hc, hcont⟩
    have hkey : packedKey so (r, c) < N := by
      cases so with
      | columnMajor => simp only [packedKey, ite_eq_left rfl]; exact hc
      | rowMajor =>
          rw [packedKey, ite_eq_right (by decide)]
          exact hr
    have hmem : ∀ (d l : Nat), l + d = N → l ≤ packedKey so (r, c) → (r, c) ∈ packedOrderFrom N t so l := by
      intro d
      induction d with
      | zero =>
          intro l h hl
          have : l = N := by omega
          omega
      | succ d ih =>
          intro l h hl
          have hlt : l < N := by omega
          rw [packedOrderFrom_cons N t so hlt, List.mem_append]
          by_cases hk : packedKey so (r, c) = l
          · left
            exact (packedLine_mem N t so l r c).2 ⟨hlt, hr, hc, hcont, hk⟩
          · right
            exact ih (l + 1) (by omega) (by omega)
    exact hmem N 0 (Nat.zero_add N) (Nat.zero_le _)

/-- [linalg.layout.packed.overview]/1: the storage scheme stores exactly the
`required_span_size() = N × (N + 1) / 2` entries of one triangle. -/
theorem packedOrder_length (N : Nat) (t : Triangle) (so : StorageOrder) :
    (packedOrder N t so).length = tri N := by
  have h := packedOrderFrom_length N t so N 0 (Nat.zero_add N)
  unfold packedOrder
  by_cases hA : packedCaseA t so = true
  · rw [ite_eq_left hA] at h
    simpa [tri_zero] using h
  · rw [ite_eq_right hA] at h
    simpa using h

theorem packedOrder_length_eq_required_span_size (N : Nat) (t : Triangle) (so : StorageOrder) :
    (packedOrder N t so).length = packedRequiredSpanSize N := by
  rw [packedOrder_length]; rfl

/-- The storage order has no duplicates: lines are disjoint and each line
lists distinct entries. -/
theorem packedOrder_nodup (N : Nat) (t : Triangle) (so : StorageOrder) :
    ∀ (d l : Nat), l + d = N → (packedOrderFrom N t so l).Nodup := by
  intro d
  induction d with
  | zero =>
      intro l h
      have hnil := packedOrderFrom_eq_nil (N := N) (t := t) (so := so) (l := l) (by omega)
      rw [hnil]
      exact List.nodup_nil
  | succ d ih =>
      intro l h
      have hl : l < N := by omega
      rw [packedOrderFrom_cons N t so hl, List.nodup_append]
      refine ⟨packedLine_nodup N t so l, ih (l + 1) (by omega), ?_⟩
      intro a ha b hb hbe
      have hka : packedKey so a = l := packedLine_key N t so ha
      have hkb : l + 1 ≤ packedKey so b := packedOrderFrom_key_ge N t so d (l + 1) (by omega) b hb
      rw [← hbe, hka] at hkb
      omega

theorem packedOrder_nodup' (N : Nat) (t : Triangle) (so : StorageOrder) :
    (packedOrder N t so).Nodup := packedOrder_nodup N t so N 0 (Nat.zero_add N)

/-! ### Storage positions -/

/-- The position of the canonical entry `(i, j)` (`i ≤ j`) in lines `l, …`
is the number of entries before its line, plus its index within the line. -/
theorem packedOrderFrom_idxOf (N : Nat) (t : Triangle) (so : StorageOrder) :
    ∀ (d l : Nat), l + d = N → ∀ (i j : Nat), i ≤ j → i < N → j < N →
      l ≤ packedLineOf (packedCaseA t so) i j →
      (packedOrderFrom N t so l).idxOf (packedEntry so (packedCaseA t so) i j) =
        (packedOrderFrom N t so l).length -
          (packedOrderFrom N t so (packedLineOf (packedCaseA t so) i j)).length +
          packedWithin (packedCaseA t so) i j := by
  intro d
  induction d with
  | zero =>
      intro l h i j _ hi _ hl
      have hlN : l = N := by omega
      rw [hlN] at hl
      have hL : packedLineOf (packedCaseA t so) i j < N := by
        by_cases hA : packedCaseA t so = true
        · rw [packedLineOf, ite_eq_left hA]; omega
        · rw [packedLineOf, ite_eq_right hA]; omega
      omega
  | succ d ih =>
      intro l h i j hij hi hj hl
      have hlt : l < N := by omega
      have hL : packedLineOf (packedCaseA t so) i j < N := by
        by_cases hA : packedCaseA t so = true
        · rw [packedLineOf, ite_eq_left hA]; omega
        · rw [packedLineOf, ite_eq_right hA]; omega
      rw [packedOrderFrom_cons N t so hlt, List.idxOf_append]
      obtain ⟨hform, hkey, hcont⟩ := packedEntry_spec t so hij
      by_cases hline : packedLineOf (packedCaseA t so) i j = l
      · have hmem : packedEntry so (packedCaseA t so) i j ∈ packedLine N t so l := by
          rw [← hline]
          exact packedEntry_mem N t so hij hi hj
        rw [ite_eq_left hmem, ← hline, packedLine_idxOf N t so hij hi hj, List.length_append]
        have hcons : (packedOrderFrom N t so (packedLineOf (packedCaseA t so) i j)).length =
            (packedLine N t so (packedLineOf (packedCaseA t so) i j)).length +
              (packedOrderFrom N t so (packedLineOf (packedCaseA t so) i j + 1)).length := by
          rw [packedOrderFrom_cons N t so hL, List.length_append]
        omega
      · have hnotmem : packedEntry so (packedCaseA t so) i j ∉ packedLine N t so l := by
          intro hm
          obtain ⟨_, _, _, _, hkeyl⟩ := (packedLine_mem N t so l _ _).1 hm
          exact hline (hkey.symm.trans hkeyl)
        rw [ite_eq_right hnotmem, List.length_append, packedLine_length,
          ih (l + 1) (by omega) i j hij hi hj (by omega),
          packedOrderFrom_length N t so d (l + 1) (by omega),
          packedOrderFrom_length N t so (N - packedLineOf (packedCaseA t so) i j)
            (packedLineOf (packedCaseA t so) i j) (by omega)]
        simp only [packedLineLen, ite_eq_left hlt]
        by_cases hA : packedCaseA t so = true
        · simp only [ite_eq_left hA, packedLineOf, ite_eq_left hA, packedWithin, ite_eq_left hA]
          rw [packedLineOf, ite_eq_left hA] at hl hline
          have h1 : tri (l + 1) ≤ tri j := tri_mono (by omega)
          have h2 : tri (l + 1) ≤ tri N := tri_mono (by omega)
          have hlen : tri N - tri l = (l + 1) + (tri N - tri (l + 1)) := by
            have := tri_succ l
            omega
          have h3 : tri N - tri j ≤ tri N - tri (l + 1) := by omega
          clear hform hcont hkey hnotmem ih h hl hline hlt hL hij hi hj hA
          omega
        · simp only [ite_eq_right hA, packedLineOf, ite_eq_right hA, packedWithin, ite_eq_right hA]
          rw [packedLineOf, ite_eq_right hA] at hl hline
          have h1 : tri (N - i) ≤ tri (N - (l + 1)) := tri_mono (by omega)
          have hlen : tri (N - l) = (N - l) + tri (N - (l + 1)) := by
            have h2 : N - (l + 1) + 1 = N - l := by omega
            have := tri_succ (N - (l + 1))
            rw [h2] at this
            omega
          have h3 : tri (N - i) ≤ tri (N - (l + 1)) := h1
          clear hform hcont hkey hnotmem ih h hl hline hlt hL hij hi hj hA
          omega

/-- The storage position of the canonical entry `(i, j)`, `i ≤ j`, is the
offset `(*this)(i, j)` of [linalg.layout.packed.obs]/5: the figure of
[linalg.layout.packed.overview] is a theorem. -/
theorem packedOrder_idxOf (N : Nat) (t : Triangle) (so : StorageOrder) {i j : Nat}
    (hij : i ≤ j) (hi : i < N) (hj : j < N) :
    (packedOrder N t so).idxOf (packedEntry so (packedCaseA t so) i j) = packedIndex N t so i j := by
  have hL : packedLineOf (packedCaseA t so) i j < N := by
    by_cases hA : packedCaseA t so = true
    · rw [packedLineOf, ite_eq_left hA]; exact hj
    · rw [packedLineOf, ite_eq_right hA]; exact hi
  have h := packedOrderFrom_idxOf N t so N 0 (Nat.zero_add N) i j hij hi hj (Nat.zero_le _)
  rw [packedOrderFrom_length N t so N 0 (Nat.zero_add N),
    packedOrderFrom_length N t so (N - packedLineOf (packedCaseA t so) i j)
      (packedLineOf (packedCaseA t so) i j) (by omega)] at h
  simp only [Nat.sub_zero] at h
  unfold packedOrder
  rw [h]
  by_cases hA : packedCaseA t so = true
  · simp only [ite_eq_left hA, packedLineOf, ite_eq_left hA, packedWithin, ite_eq_left hA] at h ⊢
    rw [packedIndex_of_le N t so (by omega : ¬ i > j), ite_eq_left hA]
    have h2 : tri j ≤ tri N := tri_mono (by omega)
    have h0 := tri_zero
    omega
  · simp only [ite_eq_right hA, packedLineOf, ite_eq_right hA, packedWithin, ite_eq_right hA] at h ⊢
    rw [packedIndex_of_le N t so (by omega : ¬ i > j), ite_eq_right hA]
    have hsub := tri_sub_tri (N := N) (i := i) (by omega)
    have hsq := tri_le_sq i
    have hmul : i * i ≤ N * i := Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
    rw [hsub]
    omega

/-- The storage position of any entry `(r, c)` of the matrix, in or out of the
stored triangle, is the position of the canonical entry `(min r c, max r c)`:
entries `(r, c)` and `(c, r)` share a storage location. -/
theorem packedIndex_eq_idxOf_entry (N : Nat) (t : Triangle) (so : StorageOrder) {r c : Nat}
    (hr : r < N) (hc : c < N) :
    packedIndex N t so r c =
      (packedOrder N t so).idxOf (packedEntry so (packedCaseA t so) (min r c) (max r c)) := by
  by_cases hrc : r ≤ c
  · rw [Nat.min_eq_left hrc, Nat.max_eq_right hrc]
    exact (packedOrder_idxOf N t so hrc hr hc).symm
  · have hcr : c ≤ r := Nat.le_of_lt (Nat.lt_of_not_ge hrc)
    rw [Nat.min_eq_right hcr, Nat.max_eq_left hcr, packedIndex_symm]
    exact (packedOrder_idxOf N t so hcr hc hr).symm

/-- Every pair of the storage order is the canonical entry of its own sorted
coordinates: `(min r c, max r c)` is in the stored triangle, whatever `r`, `c` are. -/
theorem packedEntry_of_mem (N : Nat) (t : Triangle) (so : StorageOrder) {p : Nat × Nat}
    (hp : p ∈ packedOrder N t so) :
    packedEntry so (packedCaseA t so) (min p.1 p.2) (max p.1 p.2) = p := by
  obtain ⟨hr, hc, hcont⟩ := (packedOrder_mem N t so p.1 p.2).1 hp
  simp only [packedEntry, packedPair, packedLineOf, packedLineK, packedWithin]
  revert hcont
  cases t with
  | upper =>
      intro hcont
      simp only [Triangle.contains, decide_eq_true_eq] at hcont
      have hle : p.1 ≤ p.2 := hcont
      cases so <;>
        simp [packedCaseA, Nat.min_eq_left hle, Nat.max_eq_right hle, Nat.min_eq_right hle,
          Nat.max_eq_left hle, Prod.mk.injEq] <;> rw [Prod.ext_iff] <;> omega
  | lower =>
      intro hcont
      simp only [Triangle.contains, decide_eq_true_eq] at hcont
      have hle : p.2 ≤ p.1 := hcont
      cases so <;>
        simp [packedCaseA, Nat.min_eq_left hle, Nat.max_eq_right hle, Nat.min_eq_right hle,
          Nat.max_eq_left hle, Prod.mk.injEq] <;> rw [Prod.ext_iff] <;> omega

/-- `packedIndex` depends on the unordered pair only: it is symmetric and
already canonical on `i ≤ j`. -/
theorem packedIndex_min_max (N : Nat) (t : Triangle) (so : StorageOrder) (r c : Nat) :
    packedIndex N t so r c = packedIndex N t so (min r c) (max r c) := by
  rcases Nat.le_total r c with h | h
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
  · rw [Nat.min_eq_right h, Nat.max_eq_left h, packedIndex_symm]

/-- The bound needed to index the storage order. -/
theorem packedOrder_length_lt (N : Nat) (t : Triangle) (so : StorageOrder) {k : Nat}
    (hk : k < tri N) : k < (packedOrder N t so).length := by
  rw [packedOrder_length N t so]; exact hk

/-- [linalg.layout.packed.overview]/1–3 (the figure): the `k`-th storage
location of a packed `N × N` matrix holds the `k`-th stored pair of the
triangle in storage order, and its offset is `k`. -/
theorem packedOrder_getElem (N : Nat) (t : Triangle) (so : StorageOrder) {k : Nat}
    (hk : k < tri N) (q : Nat × Nat)
    (hq : q = (packedOrder N t so)[k]'(packedOrder_length_lt N t so hk)) :
    packedIndex N t so q.1 q.2 = k := by
  have hk' := packedOrder_length_lt N t so hk
  subst hq
  show packedIndex N t so ((packedOrder N t so).get ⟨k, hk'⟩).1
      ((packedOrder N t so).get ⟨k, hk'⟩).2 = k
  have hmem : (packedOrder N t so).get ⟨k, hk'⟩ ∈ packedOrder N t so := List.getElem_mem hk'
  obtain ⟨hr, hc, -⟩ := (packedOrder_mem N t so _ _).1 hmem
  rw [packedIndex_eq_idxOf_entry N t so hr hc, packedEntry_of_mem N t so hmem]
  exact List.Nodup.idxOf_getElem (packedOrder_nodup' N t so) k hk'

/-- Conversely, every storage location `k < tri N` holds an entry whose offset
is `k`: the layout is exhaustive on the stored triangle. -/
theorem packedOrder_exhaustive (N : Nat) (t : Triangle) (so : StorageOrder) {k : Nat}
    (hk : k < tri N) :
    ∃ r c, r < N ∧ c < N ∧ t.contains r c ∧ packedIndex N t so r c = k ∧
      ∃ h, (r, c) = (packedOrder N t so)[k]'h := by
  have hk' := packedOrder_length_lt N t so hk
  obtain ⟨hr, hc, hcont⟩ := (packedOrder_mem N t so _ _).1 (List.getElem_mem hk')
  exact ⟨_, _, hr, hc, hcont, packedOrder_getElem N t so hk _ rfl, _, rfl⟩

/-! ### The column-major and row-major orders -/

/-- `List.Pairwise.imp` with membership hypotheses available, so that facts
about members (such as their key) can be used. -/
theorem List.Pairwise.imp_mem_of_mem {α : Type} (R S : α → α → Prop) (l : List α)
    (h : l.Pairwise R) (f : ∀ (a b : α), a ∈ l → b ∈ l → R a b → S a b) :
    l.Pairwise S := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
      rw [List.pairwise_cons] at h ⊢
      refine ⟨?_, ih h.2 (fun a b ha hb hr => f a b (@List.mem_cons_of_mem _ _ _ _ ha)
        (@List.mem_cons_of_mem _ _ _ _ hb) hr)⟩
      intro b hb
      exact f x b (@List.mem_cons_self _ _ _) (@List.mem_cons_of_mem _ _ _ _ hb) (h.1 b hb)

/-- Within a line the inner index increases, and later lines have larger keys. -/
theorem packedOrder_pairwise (N : Nat) (t : Triangle) (so : StorageOrder) :
    ∀ (d l : Nat), l + d = N →
      (packedOrderFrom N t so l).Pairwise (fun a b =>
        packedKey so a < packedKey so b ∨ (packedKey so a = packedKey so b ∧
          packedInnerKey so a < packedInnerKey so b)) := by
  intro d
  induction d with
  | zero =>
      intro l h
      have hnil := packedOrderFrom_eq_nil (N := N) (t := t) (so := so) (l := l) (by omega)
      rw [hnil]
      exact List.Pairwise.nil
  | succ d ih =>
      intro l h
      have hl : l < N := by omega
      rw [packedOrderFrom_cons N t so hl, List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · exact List.Pairwise.imp_mem_of_mem _ _ _ (packedLine_pairwise N t so l) fun a b ha hb hab =>
          Or.inr ⟨(@packedLine_key N t so l a ha).trans (@packedLine_key N t so l b hb).symm, hab⟩
      · exact List.Pairwise.imp_mem_of_mem _ _ _ (ih (l + 1) (by omega)) fun a b ha hb h => h
      · intro a ha b hb
        have hka := packedLine_key N t so ha
        have hkb := packedOrderFrom_key_ge N t so d (l + 1) (by omega) b hb
        rw [hka]
        exact Or.inl (Nat.lt_of_lt_of_le (Nat.lt_succ_self l) hkb)

/-- [linalg.layout.packed.overview]/2: column-major order packs the elements
column by column from the top: along the storage order the column index
increases, and within a column the row index increases. -/
theorem packedOrder_columnMajor_pairwise (N : Nat) (t : Triangle) :
    (packedOrder N t .columnMajor).Pairwise (fun a b =>
      a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 < b.1)) := by
  have h := packedOrder_pairwise N t .columnMajor N 0 (Nat.zero_add N)
  simpa [packedKey, packedInnerKey, packedOrder] using h

/-- [linalg.layout.packed.overview]/3: row-major order packs the elements row
by row from the leftmost entry: along the storage order the row index
increases, and within a row the column index increases. -/
theorem packedOrder_rowMajor_pairwise (N : Nat) (t : Triangle) :
    (packedOrder N t .rowMajor).Pairwise (fun a b =>
      a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := by
  have h := packedOrder_pairwise N t .rowMajor N 0 (Nat.zero_add N)
  simpa [packedKey, packedInnerKey, packedOrder] using h

/-- Column-major storage of the upper triangle is row-major storage of the
lower triangle with the coordinates exchanged. -/
theorem packedOrder_columnMajor_eq_swapped (N : Nat) :
    ∀ (d l : Nat), l + d = N →
      packedOrderFrom N .upper .columnMajor l =
        (packedOrderFrom N .lower .rowMajor l).map (fun p => (p.2, p.1)) := by
  intro d
  induction d with
  | zero =>
      intro l h
      have hnil := packedOrderFrom_eq_nil (N := N) (t := .upper) (so := .columnMajor) (l := l) (by omega)
      have hnil' := packedOrderFrom_eq_nil (N := N) (t := .lower) (so := .rowMajor) (l := l) (by omega)
      rw [hnil, hnil']
      rfl
  | succ d ih =>
      intro l h
      have hl : l < N := by omega
      rw [packedOrderFrom_cons N .upper .columnMajor hl, packedOrderFrom_cons N .lower .rowMajor hl,
        ih (l + 1) (by omega), List.map_append]
      congr 1
      rw [packedLine, packedLine, List.map_map]
      simp only [packedCaseA, packedLineLen, packedLineK, ite_eq_left hl, if_true, Bool.true_and,
        Bool.false_and, Bool.or_false]
      refine List.map_congr_left (fun k _ => ?_)
      simp [packedPair]

/-- Dually, row-major storage of the upper triangle is column-major storage of
the lower triangle with the coordinates exchanged. -/
theorem packedOrder_rowMajor_eq_swapped (N : Nat) :
    ∀ (d l : Nat), l + d = N →
      packedOrderFrom N .upper .rowMajor l =
        (packedOrderFrom N .lower .columnMajor l).map (fun p => (p.2, p.1)) := by
  intro d
  induction d with
  | zero =>
      intro l h
      have hnil := packedOrderFrom_eq_nil (N := N) (t := .upper) (so := .rowMajor) (l := l) (by omega)
      have hnil' := packedOrderFrom_eq_nil (N := N) (t := .lower) (so := .columnMajor) (l := l) (by omega)
      rw [hnil, hnil']
      rfl
  | succ d ih =>
      intro l h
      have hl : l < N := by omega
      rw [packedOrderFrom_cons N .upper .rowMajor hl, packedOrderFrom_cons N .lower .columnMajor hl,
        ih (l + 1) (by omega), List.map_append]
      congr 1
      rw [packedLine, packedLine, List.map_map]
      simp only [packedCaseA, packedLineLen, packedLineK, ite_eq_left hl, if_true, Bool.true_and,
        Bool.false_and, Bool.or_false, Bool.and_false]
      refine List.map_congr_left (fun k _ => ?_)
      simp [packedPair]

/-! ### [linalg.layout.packed.overview]/4: the BLAS packed matrix types -/

/-- The BLAS matrix types whose data layout `layout_blas_packed` describes
([linalg.layout.packed.overview]/4, note). -/
inductive BlasPackedKind where
  /-- Symmetric Packed (`SP`): `a_{ij}` and `a_{ji}` are the same value. -/
  | symmetric
  /-- Hermitian Packed (`HP`): `a_{ij}` and `a_{ji}` are complex conjugates. -/
  | hermitian
  /-- Triangular Packed (`TP`): entries outside the triangle are not stored. -/
  | triangular
  deriving Repr, DecidableEq

/-- The three BLAS packed types. -/
def blasPackedTypes : List (String × BlasPackedKind) :=
  [("SP", .symmetric), ("HP", .hermitian), ("TP", .triangular)]

/-- The data layout a BLAS packed type uses: a contiguous block of
`N × (N + 1) / 2` elements holding exactly the entries of one triangle. -/
def DescribesBlasPackedLayout (N : Nat) (t : Triangle) (so : StorageOrder) : Prop :=
  (packedOrder N t so).length = packedRequiredSpanSize N ∧
    ∀ r c, r < N → c < N → ((r, c) ∈ packedOrder N t so ↔ t.contains r c)

/-- `layout_blas_packed` describes the data layout of every BLAS packed type. -/
theorem describesBlasPackedLayout (N : Nat) (t : Triangle) (so : StorageOrder) :
    DescribesBlasPackedLayout N t so := by
  refine ⟨packedOrder_length_eq_required_span_size N t so, fun r c hr hc => ?_⟩
  rw [packedOrder_mem N t so r c]
  exact ⟨fun h => h.2.2, fun h => ⟨hr, hc, h⟩⟩

/-- The storage location from which a BLAS packed matrix of kind `k` reads the
element `(r, c)`: an entry of the stored triangle is at its offset; a
symmetric or Hermitian type reads the mirrored entry `(c, r)` for the other
triangle (the same storage location, [linalg.layout.packed.obs]/5); a
triangular type does not store it. -/
def blasPackedOffset (k : BlasPackedKind) (N : Nat) (t : Triangle) (so : StorageOrder)
    (r c : Nat) : Option Nat :=
  if t.contains r c then some (packedIndex N t so r c)
  else match k with
    | .triangular => none
    | .symmetric => some (packedIndex N t so r c)
    | .hermitian => some (packedIndex N t so r c)

theorem blasPackedOffset_lt (k : BlasPackedKind) (N : Nat) (t : Triangle) (so : StorageOrder)
    {r c : Nat} (hr : r < N) (hc : c < N) {o : Nat} (ho : o ∈ blasPackedOffset k N t so r c) :
    o < packedRequiredSpanSize N := by
  unfold blasPackedOffset at ho
  split at ho
  · rw [Option.mem_some] at ho
    exact ho ▸ packedIndex_lt_required_span_size t so hr hc
  · split at ho
    · exact absurd ho (by simp)
    · rw [Option.mem_some] at ho
      exact ho ▸ packedIndex_lt_required_span_size t so hr hc
    · rw [Option.mem_some] at ho
      exact ho ▸ packedIndex_lt_required_span_size t so hr hc

/-- For a symmetric or Hermitian type, every element of the matrix is stored,
and `(r, c)` and `(c, r)` share a storage location. -/
theorem blasPackedOffset_symmetric (k : BlasPackedKind) (hk : k ≠ .triangular)
    (N : Nat) (t : Triangle) (so : StorageOrder) (r c : Nat) :
    blasPackedOffset k N t so r c = some (packedIndex N t so r c) ∧
      blasPackedOffset k N t so r c = blasPackedOffset k N t so c r := by
  cases k with
  | triangular => exact absurd rfl hk
  | symmetric =>
      by_cases h1 : t.contains r c = true <;> by_cases h2 : t.contains c r = true <;>
        simp [blasPackedOffset, h1, h2, packedIndex_symm]
  | hermitian =>
      by_cases h1 : t.contains r c = true <;> by_cases h2 : t.contains c r = true <;>
        simp [blasPackedOffset, h1, h2, packedIndex_symm]

/-- A triangular type stores exactly the entries of one triangle. -/
theorem blasPackedOffset_triangular (N : Nat) (t : Triangle) (so : StorageOrder) (r c : Nat) :
    blasPackedOffset .triangular N t so r c = if t.contains r c then some (packedIndex N t so r c)
      else none := by
  unfold blasPackedOffset
  split
  · rfl
  · rfl


-- The figure of [linalg.layout.packed.overview] for a `3 × 3` matrix: the
-- upper triangle in column-major order.
#guard packedOrder 3 .upper .columnMajor = [(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)]

-- The upper triangle in row-major order.
#guard packedOrder 3 .upper .rowMajor = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

-- The lower triangle in column-major order.
#guard packedOrder 3 .lower .columnMajor = [(0, 0), (1, 0), (2, 0), (1, 1), (2, 1), (2, 2)]

-- The lower triangle in row-major order.
#guard packedOrder 3 .lower .rowMajor = [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)]

-- A `4 × 4` packed matrix stores ten elements, each at its own offset.
#guard (packedOrder 4 .upper .rowMajor).map (fun p => packedIndex 4 .upper .rowMajor p.1 p.2)
    = List.range 10

#guard blasPackedTypes.map Prod.fst = ["SP", "HP", "TP"]

end CppStd.Numerics.Part06
