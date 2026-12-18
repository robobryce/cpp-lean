import CppStd.Numerics.Part06.Tags

/-!
# [linalg.layout.packed] Layouts for packed matrix types

`layout_blas_packed<Triangle, StorageOrder>` ([linalg.layout.packed.overview]):
an `mdspan` layout mapping policy for a square matrix that stores only the
entries of one triangle in a packed contiguous format. Its `mapping<Extents>`
is modelled as a `LayoutMapping` whose `operator()` is `packedIndex`.

* [linalg.layout.packed.cons]: the constructor's precondition (`N × (N + 1)`
  representable, square extents).
* [linalg.layout.packed.obs]: `required_span_size()`, `operator()`, `stride()`
  and `operator==`, with the proofs that `operator()` is well defined
  (in bounds), symmetric (`(*this)(i, j) == (*this)(j, i)`) and injective on
  the stored triangle, so the mapping is unique and exhaustive on it.
-/

namespace CppStd.Numerics.Part06

/-! ### [linalg.layout.packed.overview] The mapping -/

/-- [linalg.layout.packed.overview]/2–3: column-major order packs elements
starting with the leftmost column, from the top entry; row-major order starts
with the topmost row, from the leftmost entry. -/
def StorageOrder.isColumnMajor (so : StorageOrder) : Bool :=
  so == .columnMajor

/-- [linalg.layout.packed.overview]/1: the number of stored entries of a packed
`N × N` matrix: `extents_.extent(0) * (extents_.extent(0) + 1) / 2`
([linalg.layout.packed.obs]/1). -/
def packedRequiredSpanSize (N : Nat) : Nat := tri N

/-- `layout_blas_packed<T, SO>::mapping<E>::operator()(i, j)`
([linalg.layout.packed.obs]/2–5). Let `N` be the extent. Returns `(*this)(j, i)`
if `i > j`; otherwise `i + j * (j + 1) / 2` for column-major upper or
row-major lower storage; otherwise `j + N * i - i * (i + 1) / 2`. -/
def packedIndex (N : Nat) (t : Triangle) (so : StorageOrder) (i j : Nat) : Nat :=
  if i > j then packedIndex N t so j i
  else if (so == .columnMajor && t == .upper) || (so == .rowMajor && t == .lower) then
    i + tri j
  else j + N * i - tri i
termination_by i
decreasing_by omega

/-- Case A: the entry is stored in the "short" formula `i + j (j + 1) / 2`. -/
def packedCaseA (t : Triangle) (so : StorageOrder) : Bool :=
  (so == .columnMajor && t == .upper) || (so == .rowMajor && t == .lower)

theorem packedIndex_of_le (N : Nat) (t : Triangle) (so : StorageOrder) {i j : Nat}
    (h : ¬ i > j) : packedIndex N t so i j =
      if packedCaseA t so then i + tri j else j + N * i - tri i := by
  rw [packedIndex, if_neg h]
  rfl

theorem packedIndex_of_gt (N : Nat) (t : Triangle) (so : StorageOrder) {i j : Nat}
    (h : i > j) : packedIndex N t so i j = packedIndex N t so j i := by
  rw [packedIndex, if_pos h]

/-- `operator()` is symmetric: entries `(i, j)` and `(j, i)` share a storage
location, as a packed triangle represents a symmetric matrix. -/
theorem packedIndex_symm (N : Nat) (t : Triangle) (so : StorageOrder) (i j : Nat) :
    packedIndex N t so i j = packedIndex N t so j i := by
  by_cases h : i > j
  · rw [packedIndex_of_gt N t so h, packedIndex_of_le N t so (by omega)]
  · by_cases h' : j > i
    · rw [packedIndex_of_le N t so h, packedIndex_of_gt N t so h', packedIndex_of_le N t so h]
    · rw [packedIndex_of_le N t so h, packedIndex_of_le N t so h']
      have : i = j := by omega
      subst this
      rfl

/-! ### Well-definedness of `operator()` -/

/-- The "long" formula `j + N * i - i (i + 1) / 2` does not truncate:
`tri i ≤ N * i` whenever `i < N` (so the row `i` of the packing starts at
`N * i - tri i`). -/
theorem tri_le_of_lt {N i : Nat} (h : i < N) : tri i ≤ N * i := by
  have h1 := tri_two_mul i
  have h2 : i * (i + 1) ≤ i * (2 * N) :=
    Nat.mul_le_mul_left i (by omega : i + 1 ≤ 2 * N)
  have h3 : i * (2 * N) = 2 * (N * i) := by
    simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  omega

/-- The start of row `i` in the long formula, `N * i - tri i`, is monotone in
`i` and grows by `N - i - 1`. -/
theorem rowStart_succ (N i : Nat) (h : i + 1 ≤ N) (hi : tri i ≤ N * i) :
    N * (i + 1) - tri (i + 1) = (N * i - tri i) + (N - i - 1) := by
  rw [Nat.mul_succ, tri_succ]
  omega

theorem rowStart_mono (N : Nat) : ∀ (k i : Nat), i ≤ k → k ≤ N → tri i ≤ N * i →
    N * i - tri i ≤ N * k - tri k := by
  intro k
  induction k with
  | zero =>
    intro i hi _ _
    have : i = 0 := by omega
    subst this
    simp
  | succ m ih =>
    intro i hi hk htri
    by_cases h' : i = m + 1
    · subst h'; exact Nat.le_refl _
    · have him : i ≤ m := by omega
      have hm : tri m ≤ N * m := tri_le_of_lt (by omega)
      rw [rowStart_succ N m (by omega) hm]
      have := ih i him (by omega) htri
      omega

/-- The row `i` of the long formula spans `[N * i - tri i + i, N * i - tri i + N)`
for `i ≤ j < N`: the entry is in bounds. -/
theorem packedIndex_long_lt {N i j : Nat} (hij : i ≤ j) (hj : j < N) :
    j + N * i - tri i < tri N := by
  have htri : tri i ≤ N * i := tri_le_of_lt (by omega : i < N)
  have hmono := rowStart_mono N j i hij (Nat.le_of_lt hj) htri
  have hNj : N * j ≤ N * (N - 1) := Nat.mul_le_mul_left N (by omega)
  have hM : N * (N - 1) - tri (N - 1) = tri (N - 1) := by
    have h1 := tri_two_mul (N - 1)
    have h2 : N * (N - 1) = (N - 1) * ((N - 1) + 1) := by
      have : N - 1 + 1 = N := by omega
      rw [this]
      simp [Nat.mul_comm]
    rw [h2, ← h1]
    omega
  have hsucc := tri_succ (N - 1)
  have hN : N - 1 + 1 = N := by omega
  have hmono2 := rowStart_mono N (N - 1) j (by omega) (by omega) (tri_le_of_lt hj)
  have hs : tri (N - 1 + 1) = tri N := by rw [hN]
  omega

/-- The short formula `i + j (j + 1) / 2` with `i ≤ j < N` is in bounds:
`2 (i + tri j) ≤ 2 j + j (j + 1) = j (j + 3) ≤ (N-1) (N + 2) < N (N + 1)`. -/
theorem packedIndex_short_lt {N i j : Nat} (hij : i ≤ j) (hj : j < N) :
    i + tri j < tri N := by
  have hN : N - 1 + 1 = N := by omega
  have hjM : j ≤ N - 1 := by omega
  have h1 := tri_two_mul j
  have h3 := tri_two_mul N
  have hA : j * (j + 3) = j * (j + 1) + 2 * j := by
    simp [Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      show (3 : Nat) = 2 + 1 from rfl, Nat.mul_succ]
  have hB : (N - 1) * ((N - 1) + 3) = (N - 1) * ((N - 1) + 1) + 2 * (N - 1) := by
    simp [Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      show (3 : Nat) = 2 + 1 from rfl, Nat.mul_succ]
  have hC : (N - 1 + 1) * ((N - 1) + 2) = (N - 1) * ((N - 1) + 1) + 2 * (N - 1) + 2 := by
    simp [Nat.mul_add, Nat.add_mul, Nat.mul_one,
      Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hD : j * (j + 3) ≤ (N - 1) * ((N - 1) + 3) :=
    Nat.mul_le_mul hjM (by omega)
  rw [← hN] at h3
  rw [hC] at h3
  generalize hjj : j * (j + 1) = jj at h1 hA
  generalize hmm : (N - 1) * ((N - 1) + 1) = mm at hB h3
  have hgoal : i + tri j < tri (N - 1 + 1) := by omega
  rw [hN] at hgoal
  exact hgoal

/-- [linalg.layout.packed.obs]/2: `operator()(i, j)` is a valid offset into the
span of size `required_span_size()` for every multidimensional index in the
extents. -/
theorem packedIndex_lt_required_span_size {N : Nat} (t : Triangle) (so : StorageOrder)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    packedIndex N t so i j < packedRequiredSpanSize N := by
  unfold packedRequiredSpanSize
  by_cases h : i > j
  · rw [packedIndex_of_gt N t so h]
    by_cases h' : j > i
    · omega
    · by_cases hA : packedCaseA t so
      · rw [packedIndex_of_le N t so h']
        rw [if_pos hA]
        exact packedIndex_short_lt (by omega) hi
      · rw [packedIndex_of_le N t so h']
        rw [if_neg hA]
        exact packedIndex_long_lt (by omega) hi
  · by_cases hA : packedCaseA t so
    · rw [packedIndex_of_le N t so h]
      rw [if_pos hA]
      exact packedIndex_short_lt (by omega) hj
    · rw [packedIndex_of_le N t so h]
      rw [if_neg hA]
      exact packedIndex_long_lt (by omega) hj

/-! ### Injectivity of `operator()` on the stored triangle -/

/-- In the long formula, row `i` spans `[N * i - tri i + i, N * i - tri i + N)`. -/
theorem packedIndex_long_band {N i j : Nat} (hij : i ≤ j) (hj : j < N) :
    N * i - tri i + i ≤ j + N * i - tri i ∧ j + N * i - tri i < N * i - tri i + N := by
  have htri : tri i ≤ N * i := tri_le_of_lt (by omega : i < N)
  omega

/-- The long formula is injective on the triangle `i ≤ j < N`: row `i`
occupies the band `[N i - tri i + i, N i - tri i + N)` and the bands are
disjoint. -/
theorem packedIndex_long_inj {N i j i' j' : Nat} (hij : i ≤ j) (hi'j' : i' ≤ j')
    (hi : i < N) (hi' : i' < N) (hj : j < N) (hj' : j' < N)
    (h : j + N * i - tri i = j' + N * i' - tri i') : i = i' := by
  have htri : tri i ≤ N * i := tri_le_of_lt hi
  have htri' : tri i' ≤ N * i' := tri_le_of_lt hi'
  have b1 := packedIndex_long_band (N := N) hij hj
  have b2 := packedIndex_long_band (N := N) hi'j' hj'
  by_cases hne : i = i'
  · exact hne
  exfalso
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · -- i < i': the band of i ends where the band of i' begins or before
    have hsucc := rowStart_succ N i (by omega) htri
    have hm2 : N * (i + 1) - tri (i + 1) ≤ N * i' - tri i' :=
      rowStart_mono N i' (i + 1) (by omega) (by omega) (by omega)
    omega
  · have hsucc := rowStart_succ N i' (by omega) htri'
    have hm2 : N * (i' + 1) - tri (i' + 1) ≤ N * i - tri i :=
      rowStart_mono N i (i' + 1) (by omega) (by omega) (by omega)
    omega

/-- The short formula is injective on the triangle `i ≤ j < N`. -/
theorem packedIndex_short_inj {N i j i' j' : Nat} (hij : i ≤ j) (hi'j' : i' ≤ j')
    (hj : j < N) (hj' : j' < N) (h : i + tri j = i' + tri j') : j = j' := by
  by_cases hne : j = j'
  · exact hne
  exfalso
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hm := tri_mono (show j + 1 ≤ j' by omega)
    have hsucc := tri_succ j
    omega
  · have hm := tri_mono (show j' + 1 ≤ j by omega)
    have hsucc := tri_succ j'
    omega

/-- [linalg.layout.packed.overview]/1: `operator()` is injective on the stored
triangle, so a packed mapping is unique (`is_always_unique()`) and exhaustive
on the triangle. -/
theorem packedIndex_inj {N : Nat} (t : Triangle) (so : StorageOrder)
    {i j i' j' : Nat} (hij : i ≤ j) (hi'j' : i' ≤ j') (hi : i < N) (hj : j < N)
    (hi' : i' < N) (hj' : j' < N) (h : packedIndex N t so i j = packedIndex N t so i' j') :
    i = i' ∧ j = j' := by
  rw [packedIndex_of_le N t so (by omega), packedIndex_of_le N t so (by omega)] at h
  by_cases hA : packedCaseA t so
  · rw [if_pos hA, if_pos hA] at h
    have hjj := packedIndex_short_inj (N := N) hij hi'j' hj hj' h
    rw [hjj] at h
    exact ⟨by omega, hjj⟩
  · rw [if_neg hA, if_neg hA] at h
    have hii := packedIndex_long_inj (N := N) hij hi'j' hi hi' hj hj' h
    rw [hii] at h
    have htri : tri i' ≤ N * i' := tri_le_of_lt hi'
    exact ⟨hii, by omega⟩

/-! ### The `LayoutMapping` -/

/-- [linalg.layout.packed.cons]/1, [linalg.layout.packed.overview]/5 (mandates):
`Extents` is a rank-2 square extents type, and `N × (N + 1)` is representable
as an `index_type`. -/
def PackedMandates (e : Extents) : Prop :=
  e.rank = 2 ∧ e.extent 0 = e.extent 1

/-- `is_always_unique()`: a static extent of less than 2 (the layout is
unique only for empty or 1 x 1 matrices, since `(i, j)` and `(j, i)` share a
storage location). -/
def staticLtTwo (o : Option Nat) : Bool :=
  match o with
  | some n => n < 2
  | none => false

/-- `is_always_unique()`: a static extent of less than 2. -/
def packedIsAlwaysUnique (e : Extents) : Bool :=
  staticLtTwo (e.staticExtent 0) || staticLtTwo (e.staticExtent 1)

theorem staticLtTwo_some (n : Nat) : staticLtTwo (some n) = decide (n < 2) := by
  simp [staticLtTwo]

theorem staticLtTwo_none : staticLtTwo none = false := rfl

/-- The `LayoutMapping` of `layout_blas_packed<T, SO>::mapping<E>`
([linalg.layout.packed.overview]/4). -/
def packedMapping (t : Triangle) (so : StorageOrder) (e : Extents) : LayoutMapping where
  extents := e
  index := fun idx =>
    match idx with
    | [i, j] => packedIndex (e.extent 0) t so i j
    | _ => 0
  required_span_size := packedRequiredSpanSize (e.extent 0)
  is_unique := e.extent 0 < 2
  is_exhaustive := true
  is_strided := e.extent 0 < 2
  stride := fun _ => 1
  traits := { is_always_unique := packedIsAlwaysUnique e, is_always_exhaustive := true,
              is_always_strided := packedIsAlwaysUnique e }

/-- [linalg.layout.packed.cons]/3: `extents()`. -/
theorem packedMapping_extents (t : Triangle) (so : StorageOrder) (e : Extents) :
    (packedMapping t so e).extents = e := rfl

/-- [linalg.layout.packed.obs]/1: `extents_.extent(0) * (extents_.extent(0) + 1) / 2`. -/
theorem packedMapping_required_span_size (t : Triangle) (so : StorageOrder) (e : Extents) :
    (packedMapping t so e).required_span_size = e.extent 0 * (e.extent 0 + 1) / 2 := by
  unfold packedMapping packedRequiredSpanSize tri
  simp [Nat.mul_comm]

/-- [linalg.layout.packed.obs]/6: `stride(r)` is `1` ([linalg.layout.packed.overview]/4:
`is_strided()` is `extent(0) < 2`). -/
theorem packedMapping_stride (t : Triangle) (so : StorageOrder) (e : Extents) (r : Nat) :
    (packedMapping t so e).stride r = 1 := rfl

theorem packedMapping_is_strided_iff (t : Triangle) (so : StorageOrder) (e : Extents) :
    (packedMapping t so e).is_strided = true ↔ e.extent 0 < 2 := by
  simp [packedMapping]

/-- `is_unique()` is `extent(0) < 2`. -/
theorem packedMapping_is_unique_iff (t : Triangle) (so : StorageOrder) (e : Extents) :
    (packedMapping t so e).is_unique = true ↔ e.extent 0 < 2 := by
  simp [packedMapping]

/-- `is_exhaustive()` is `true`. -/
theorem packedMapping_is_exhaustive (t : Triangle) (so : StorageOrder) (e : Extents) :
    (packedMapping t so e).is_exhaustive = true := rfl

/-- `is_always_strided()` is `is_always_unique()`. -/
theorem packedMapping_always_strided_eq_always_unique (t : Triangle) (so : StorageOrder)
    (e : Extents) :
    (packedMapping t so e).traits.is_always_strided =
      (packedMapping t so e).traits.is_always_unique := rfl

/-- `operator()` is symmetric. -/
theorem packedMapping_index_symm (t : Triangle) (so : StorageOrder) (e : Extents) (i j : Nat) :
    (packedMapping t so e).index [i, j] = (packedMapping t so e).index [j, i] :=
  packedIndex_symm _ _ _ _ _

/-- Every index of the extents maps into the required span
([linalg.layout.packed.obs]/4–5: the precondition of `operator()` is a
multidimensional index in `extents_`). -/
theorem packedMapping_index_lt (t : Triangle) (so : StorageOrder) (e : Extents)
    {i j : Nat} (hi : i < e.extent 0) (hj : j < e.extent 1) (hsq : e.extent 0 = e.extent 1) :
    (packedMapping t so e).index [i, j] < (packedMapping t so e).required_span_size := by
  rw [← hsq] at hj
  exact packedIndex_lt_required_span_size t so hi hj

/-- `operator()` is injective on the stored triangle. -/
theorem packedMapping_index_inj (t : Triangle) (so : StorageOrder) (e : Extents)
    {i j i' j' : Nat} (hij' : ¬ i > j) (hi'j'' : ¬ i' > j') (hi : i < e.extent 0)
    (hj : j < e.extent 1) (hi' : i' < e.extent 0) (hj' : j' < e.extent 1)
    (hsq : e.extent 0 = e.extent 1)
    (h : (packedMapping t so e).index [i, j] = (packedMapping t so e).index [i', j']) :
    [i, j] = [i', j'] := by
  rw [← hsq] at hj hj'
  have := packedIndex_inj (N := e.extent 0) t so (Nat.le_of_not_gt hij') (Nat.le_of_not_gt hi'j'')
    hi hj hi' hj' h
  rw [this.1, this.2]

/-- Membership in the domain of a square rank-2 extents type. -/
theorem inDomain_square (N : Nat) (i j : Nat) :
    Extents.InDomain [.static N, .static N] [i, j] ↔ i < N ∧ j < N := by
  rw [Extents.inDomain_iff]
  simp only [Extents.rank, Extents.extent, nth, List.length_cons, List.length_nil,
    Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
    Extent.value]
  constructor
  · intro h
    exact ⟨by have := h.2 0 (by decide); simpa using this,
      by have := h.2 1 (by decide); simpa using this⟩
  · intro ⟨h1, h2⟩
    refine ⟨by decide, fun r hr => ?_⟩
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl <;> simp [h1, h2, nth]

/-- A list of length two is determined by its two elements. -/
theorem List.eq_of_length_two : ∀ l : List Nat, l.length = 2 → l = [nth l 0, nth l 1]
  | [], h => absurd h (by simp)
  | [a], h => absurd h (by simp)
  | a :: b :: l', h => by
    have : l' = [] := by
      match l' with
      | [] => rfl
      | c :: l'' => simp at h
    subst this
    rfl

/-- [linalg.layout.packed.overview]/4: `is_unique()` is `extent(0) < 2`, and
the mapping is indeed unique on the domain when the extent is less than two
(the domain then has at most one index). -/
theorem packedMapping_unique_of_lt_two (t : Triangle) (so : StorageOrder) (N : Nat)
    (h : N < 2) : Mdspan.UniqueOn (packedMapping t so [.static N, .static N]) [.static N, .static N] := by
  intro idx idy hidx hidy heq
  have h1 := (Extents.inDomain_iff _ _).1 hidx
  have h2 := (Extents.inDomain_iff _ _).1 hidy
  rw [List.eq_of_length_two idx h1.1, List.eq_of_length_two idy h2.1]
  have hz : nth idx 0 = 0 ∧ nth idx 1 = 0 ∧ nth idy 0 = 0 ∧ nth idy 1 = 0 := by
    have a := h1.2 0 (by simp [Extents.rank])
    have b := h1.2 1 (by simp [Extents.rank])
    have c := h2.2 0 (by simp [Extents.rank])
    have d := h2.2 1 (by simp [Extents.rank])
    simp only [Extents.extent, List.getElem?_cons_zero, List.getElem?_cons_succ, Extent.value] at a b c d
    omega
  rw [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]

/-- For an extent of at least two, the mapping is not unique on the domain:
`(0, 1)` and `(1, 0)` are distinct indices with the same offset. -/
theorem packedMapping_not_unique_of_two_le (t : Triangle) (so : StorageOrder) (N : Nat)
    (h : 2 ≤ N) :
    ¬ Mdspan.UniqueOn (packedMapping t so [.static N, .static N]) [.static N, .static N] := by
  intro huniq
  have hi : Extents.InDomain [.static N, .static N] [0, 1] := (inDomain_square N 0 1).2 (by omega)
  have hj : Extents.InDomain [.static N, .static N] [1, 0] := (inDomain_square N 1 0).2 (by omega)
  have heq : (packedMapping t so [.static N, .static N]).index [0, 1] =
      (packedMapping t so [.static N, .static N]).index [1, 0] :=
    packedMapping_index_symm t so _ 0 1
  have := huniq [0, 1] [1, 0] hi hj heq
  simp at this

/-- `is_always_unique()`: true when a static extent is less than 2. -/
theorem packedIsAlwaysUnique_of_static_lt_two (e : Extents) {n : Nat} (r : Nat) (hr : r < 2)
    (hs : e.staticExtent r = some n) (hn : n < 2) : packedIsAlwaysUnique e = true := by
  have : r = 0 ∨ r = 1 := by omega
  rcases this with rfl | rfl <;> simp [packedIsAlwaysUnique, hs, staticLtTwo_some, hn]

/-- `is_always_unique()` for dynamic extents is false: the extent is unknown. -/
theorem packedIsAlwaysUnique_dynamic (e : Extents) (h0 : e.staticExtent 0 = none)
    (h1 : e.staticExtent 1 = none) : packedIsAlwaysUnique e = false := by
  simp [packedIsAlwaysUnique, h0, h1, staticLtTwo]

/-- [linalg.layout.packed.obs]/7: `operator==` compares extents. -/
theorem packedMapping_eq_iff (t : Triangle) (so : StorageOrder) (e e' : Extents) :
    (packedMapping t so e).extents = (packedMapping t so e').extents ↔ e = e' := by
  simp [packedMapping]

/- The upper triangle of a 3 x 3 column-major upper packed matrix, laid out
column by column from the top: `(0,0), (0,1), (1,1), (0,2), (1,2), (2,2)`. -/
#guard packedIndex 3 .upper .columnMajor 0 0 = 0
#guard packedIndex 3 .upper .columnMajor 0 1 = 1
#guard packedIndex 3 .upper .columnMajor 1 1 = 2
#guard packedIndex 3 .upper .columnMajor 0 2 = 3
#guard packedIndex 3 .upper .columnMajor 1 2 = 4
#guard packedIndex 3 .upper .columnMajor 2 2 = 5
#guard packedIndex 3 .upper .columnMajor 2 1 = 4

/- The lower triangle of a 3 x 3 column-major lower packed matrix, laid out
column by column from the top: `(1,0), (2,0), (2,1)`. -/
#guard packedIndex 3 .lower .columnMajor 1 0 = 1
#guard packedIndex 3 .lower .columnMajor 2 0 = 2
#guard packedIndex 3 .lower .columnMajor 2 1 = 4
#guard packedIndex 3 .lower .columnMajor 1 1 = 3
#guard packedIndex 3 .lower .columnMajor 2 2 = 5
#guard packedIndex 3 .lower .columnMajor 0 0 = 0

/- Row-major upper 3 x 3: row by row from the left. -/
#guard packedIndex 3 .upper .rowMajor 0 0 = 0
#guard packedIndex 3 .upper .rowMajor 0 1 = 1
#guard packedIndex 3 .upper .rowMajor 0 2 = 2
#guard packedIndex 3 .upper .rowMajor 1 1 = 3
#guard packedIndex 3 .upper .rowMajor 1 2 = 4
#guard packedIndex 3 .upper .rowMajor 2 2 = 5

/- Every entry of a 4 x 4 packed matrix is in bounds. -/
#guard ((List.range 4).flatMap (fun i => (List.range 4).map (fun j =>
    packedIndex 4 .upper .rowMajor i j))).all (fun k => k < tri 4) = true

end CppStd.Numerics.Part06
