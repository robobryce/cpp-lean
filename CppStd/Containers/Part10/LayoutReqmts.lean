/-
The layout mapping requirements ([mdspan.layout.reqmts]) beyond the `LayoutMapping`
record of `Containers.Part10.LayoutGeneral`:

- /1: `copyable`, `equality_comparable`, nothrow-move-constructible,
  nothrow-move-assignable and `swappable` are modelled by `LayoutMappingOps`, a
  record of the copy, move, move-assignment, swap and `==` operations whose
  fields state their semantics: equal mappings are indistinguishable by every
  operation of the mapping, and copy, move, assignment and swap preserve the
  observable behaviour. The operations are total functions, which models the
  `nothrow` requirements ([except.spec]: an operation that cannot throw is a
  total function on the abstract states). Instances for `layout_left::mapping`
  and `layout_right::mapping` are given.
- `m(i...)` is below `numeric_limits<index_type>::max()`: derived from the
  mandate of [mdspan.layout.left.overview]/2 (the size of the index space of an
  all-static `extents` is representable) and from the precondition of the
  `extents` constructors, for both layouts.
- The note of the `is_strided()` row: a strided mapping is affine,
  `m(i...) = m(0,...,0) + Σ i_r * m.stride(r)`, proved from `isStrided_spec`.
- The `is_always_*` rows are constant expressions: they do not depend on the
  object; the two layouts of this unit satisfy them.
-/
import CppStd.Containers.Part10.Mdspan

namespace CppStd.Containers.Part10

/-! ## Copy, move, assignment, swap and equality ([mdspan.layout.reqmts]/1) -/

/-- [mdspan.layout.reqmts]/1: `M` models `copyable` and `equality_comparable`,
`is_nothrow_move_constructible_v<M>`, `is_nothrow_move_assignable_v<M>` and
`is_nothrow_swappable_v<M>` are `true`. The operations are total functions on
the abstract states (which is what "cannot throw" means here); their fields
state the semantics of the concepts: `==` is an equivalence relation under
which equal objects are indistinguishable by every operation of the mapping
([concept.equalitycomparable]), and copy, move, move-assignment and swap are
behaviour-preserving ([concept.copyable], [concept.swappable]). -/
structure LayoutMappingOps (M : Type) (inst : LayoutMapping M) where
  /-- Copy construction. -/
  copy : M → M
  /-- Move construction. -/
  move : M → M
  /-- Move assignment `m = other`: the state of `m` afterwards. -/
  moveAssign : M → M → M
  /-- `swap(a, b)`: the states of `a` and `b` afterwards. -/
  swap : M → M → M × M
  /-- `operator==`. -/
  eq : M → M → Bool
  /-- Reflexive. -/
  eq_refl : ∀ a, eq a a = true
  /-- Symmetric. -/
  eq_symm : ∀ a b, eq a b = true → eq b a = true
  /-- Transitive. -/
  eq_trans : ∀ a b c, eq a b = true → eq b c = true → eq a c = true
  /-- Equal mappings are indistinguishable: they have the same `extents()`, the
  same `operator()` on every index, the same `required_span_size()`,
  `is_unique()`, `is_exhaustive()`, `is_strided()` and `stride(r)`. -/
  eq_ext : ∀ a b, eq a b = true →
    inst.extents a = inst.extents b ∧ (∀ i, inst.call a i = inst.call b i) ∧
      inst.requiredSpanSize a = inst.requiredSpanSize b ∧ inst.isUnique a = inst.isUnique b ∧
      inst.isExhaustive a = inst.isExhaustive b ∧ inst.isStrided a = inst.isStrided b ∧
      ∀ r, inst.stride a r = inst.stride b r
  /-- A copy is equal to the original and has the same observable state. -/
  copy_spec : ∀ m, eq (copy m) m = true ∧ inst.extents (copy m) = inst.extents m ∧
    ∀ i, inst.call (copy m) i = inst.call m i ∧ inst.requiredSpanSize (copy m) = inst.requiredSpanSize m
  /-- A move is equal to the original and has the same observable state. -/
  move_spec : ∀ m, eq (move m) m = true ∧ inst.extents (move m) = inst.extents m ∧
    ∀ i, inst.call (move m) i = inst.call m i ∧ inst.requiredSpanSize (move m) = inst.requiredSpanSize m
  /-- After move assignment `m = other`, `m` is equal to `other` and has its
  observable state. -/
  moveAssign_spec : ∀ m other, eq (moveAssign m other) other = true ∧
    inst.extents (moveAssign m other) = inst.extents other ∧
    ∀ i, inst.call (moveAssign m other) i = inst.call other i ∧
    inst.requiredSpanSize (moveAssign m other) = inst.requiredSpanSize other
  /-- After `swap(a, b)`, the first object is equal to `b` and the second to
  `a`. -/
  swap_spec : ∀ a b, eq (swap a b).1 b = true ∧ eq (swap a b).2 a = true ∧
    inst.extents (swap a b).1 = inst.extents b ∧ inst.extents (swap a b).2 = inst.extents a

/-! ### Instances for the two layouts of this unit -/

/-- `layout_left::mapping<E>` has a single abstract state: `extents_` is fixed
by `E`. -/
theorem LayoutLeftMapping.ext (a b : LayoutLeftMapping E) : a = b := by
  cases a with | mk ea ha => cases b with | mk eb hb =>
    have he : ea = eb := ha.trans hb.symm
    subst he
    rfl

/-- `layout_right::mapping<E>` has a single abstract state. -/
theorem LayoutRightMapping.ext (a b : LayoutRightMapping E) : a = b := by
  cases a with | mk ea ha => cases b with | mk eb hb =>
    have he : ea = eb := ha.trans hb.symm
    subst he
    rfl

/-- [mdspan.layout.reqmts]/1: the operations of `layout_left::mapping<E>`. The
type is a singleton state (`extents_` is fixed by `E`), so all operations are
the identity on states up to the invariant proof and `==` is `operator==`. -/
def LayoutLeftMapping.ops (E : Extents) : LayoutMappingOps (LayoutLeftMapping E) (instLayoutMappingLayoutLeft E) where
  copy := fun m => m
  move := fun m => m
  moveAssign := fun _ other => other
  swap := fun a b => (b, a)
  eq := fun a b => LayoutLeftMapping.eqb a b
  eq_refl := fun a => LayoutLeftMapping.eqb_refl a
  eq_symm := fun a b h => LayoutLeftMapping.eqb_symm h
  eq_trans := fun a b c h1 h2 => LayoutLeftMapping.eqb_trans h1 h2
  eq_ext := fun a b h => by
    have hab : a = b := LayoutLeftMapping.ext a b
    subst hab
    exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  copy_spec := fun m => ⟨LayoutLeftMapping.eqb_refl m, rfl, fun _ => ⟨rfl, rfl⟩⟩
  move_spec := fun m => ⟨LayoutLeftMapping.eqb_refl m, rfl, fun _ => ⟨rfl, rfl⟩⟩
  moveAssign_spec := fun _ other => ⟨LayoutLeftMapping.eqb_refl other, rfl, fun _ => ⟨rfl, rfl⟩⟩
  swap_spec := fun a b => ⟨LayoutLeftMapping.eqb_refl b, LayoutLeftMapping.eqb_refl a, rfl, rfl⟩

/-- [mdspan.layout.reqmts]/1: the operations of `layout_right::mapping<E>`. -/
def LayoutRightMapping.ops (E : Extents) : LayoutMappingOps (LayoutRightMapping E) (instLayoutMappingLayoutRight E) where
  copy := fun m => m
  move := fun m => m
  moveAssign := fun _ other => other
  swap := fun a b => (b, a)
  eq := fun a b => LayoutRightMapping.eqb a b
  eq_refl := fun a => LayoutRightMapping.eqb_refl a
  eq_symm := fun a b h => LayoutRightMapping.eqb_symm h
  eq_trans := fun a b c h1 h2 => LayoutRightMapping.eqb_trans h1 h2
  eq_ext := fun a b h => by
    have hab : a = b := LayoutRightMapping.ext a b
    subst hab
    exact ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  copy_spec := fun m => ⟨LayoutRightMapping.eqb_refl m, rfl, fun _ => ⟨rfl, rfl⟩⟩
  move_spec := fun m => ⟨LayoutRightMapping.eqb_refl m, rfl, fun _ => ⟨rfl, rfl⟩⟩
  moveAssign_spec := fun _ other => ⟨LayoutRightMapping.eqb_refl other, rfl, fun _ => ⟨rfl, rfl⟩⟩
  swap_spec := fun a b => ⟨LayoutRightMapping.eqb_refl b, LayoutRightMapping.eqb_refl a, rfl, rfl⟩

/-- The `extents()` of the `LayoutMapping` instance of `layout_left::mapping` is
the stored `extents_`, i.e. `E`. -/
theorem instLayoutMappingLayoutLeft_extents (E : Extents) (m : LayoutLeftMapping E) :
    (instLayoutMappingLayoutLeft E).extents m = E := m.extents_is

/-- `extents()` of the instance of `layout_right::mapping`. -/
theorem instLayoutMappingLayoutRight_extents (E : Extents) (m : LayoutRightMapping E) :
    (instLayoutMappingLayoutRight E).extents m = E := m.extents_is

/-- `operator()` of the instance of `layout_left::mapping` is `LayoutLeftMapping.call`. -/
theorem instLayoutMappingLayoutLeft_call (E : Extents) (m : LayoutLeftMapping E) (i : List Nat) :
    (instLayoutMappingLayoutLeft E).call m i = m.call i := rfl

/-- `operator()` of the instance of `layout_right::mapping`. -/
theorem instLayoutMappingLayoutRight_call (E : Extents) (m : LayoutRightMapping E) (i : List Nat) :
    (instLayoutMappingLayoutRight E).call m i = m.call i := rfl

/-- [mdspan.layout.reqmts]/1 restated with the operations: a type meets the
layout mapping requirements when it has a `LayoutMapping` record and the
copy/move/swap/equality operations with their semantics. -/
def MeetsLayoutMappingReqmts' (M : Type) : Prop :=
  ∃ inst : LayoutMapping M, Nonempty M ∧ Nonempty (LayoutMappingOps M inst)

theorem meetsLayoutMappingReqmts'_left (E : Extents) :
    MeetsLayoutMappingReqmts' (LayoutLeftMapping E) :=
  ⟨_, ⟨⟨E, rfl⟩⟩, ⟨LayoutLeftMapping.ops E⟩⟩

theorem meetsLayoutMappingReqmts'_right (E : Extents) :
    MeetsLayoutMappingReqmts' (LayoutRightMapping E) :=
  ⟨_, ⟨⟨E, rfl⟩⟩, ⟨LayoutRightMapping.ops E⟩⟩

/-! ## `m(i...)` is below `numeric_limits<index_type>::max()` ([mdspan.layout.reqmts], `m(i...)`) -/

/-- The mandate of [mdspan.layout.left.overview]/2 and
[mdspan.layout.right.overview]/2: if `Extents::rank_dynamic() == 0`, the size
of the multidimensional index space `Extents()` is representable as a value of
`index_type`. -/
def Extents.RepresentableSpace (E : Extents) : Prop := E.space.size ≤ E.indexType.max

/-- For an `extents_type` whose index space is representable, every value
`m(i...)` of any layout mapping is below `numeric_limits<index_type>::max()`:
`call_bound` gives `m(i...) < size`, and `size <= max`. -/
theorem LayoutMapping.call_lt_max {M : Type} (inst : LayoutMapping M) (m : M)
    (h : (inst.extents m).RepresentableSpace) (i : List Nat) (hi : (inst.extents m).space.IsIndex i) :
    inst.call m i < (inst.extents m).indexType.max :=
  Nat.lt_of_lt_of_le (inst.call_bound m i hi) h

/-- The representability precondition is a consequence of the mandate when all
extents are static. -/
theorem Extents.representableSpace_of_static {E : Extents}
    (mandate : E.rankDynamic = 0 → E.RepresentableSpace) (hd : E.rankDynamic = 0) :
    E.RepresentableSpace := mandate hd

/-- [mdspan.layout.left.cons]/1 constructs a mapping only when the index space
is representable; afterwards `m(i...) < numeric_limits<index_type>::max()` for
every multidimensional index. -/
theorem LayoutLeftMapping.call_lt_max (E : Extents) (h : E.RepresentableSpace)
    (m : LayoutLeftMapping E) (i : List Nat) (hi : E.space.IsIndex i) :
    m.call i < E.indexType.max := by
  have h' := LayoutMapping.call_lt_max (instLayoutMappingLayoutLeft E) m
    (by rw [instLayoutMappingLayoutLeft_extents]; exact h) i (by
      rw [instLayoutMappingLayoutLeft_extents]; exact hi)
  rw [instLayoutMappingLayoutLeft_call, instLayoutMappingLayoutLeft_extents] at h'
  exact h'

/-- [mdspan.layout.right.cons]/1: the same for `layout_right::mapping`. -/
theorem LayoutRightMapping.call_lt_max (E : Extents) (h : E.RepresentableSpace)
    (m : LayoutRightMapping E) (i : List Nat) (hi : E.space.IsIndex i) :
    m.call i < E.indexType.max := by
  have h' := LayoutMapping.call_lt_max (instLayoutMappingLayoutRight E) m
    (by rw [instLayoutMappingLayoutRight_extents]; exact h) i (by
      rw [instLayoutMappingLayoutRight_extents]; exact hi)
  rw [instLayoutMappingLayoutRight_call, instLayoutMappingLayoutRight_extents] at h'
  exact h'

/-- `m(i...)` is nonnegative (a `Nat`) and, when `index_type` is no wider than
`size_t`, at most `numeric_limits<size_t>::max()`. -/
theorem LayoutLeftMapping.call_le_sizeTMax (E : Extents) (h : E.RepresentableSpace)
    (hw : E.indexType.max ≤ sizeTIndex.max) (m : LayoutLeftMapping E) (i : List Nat)
    (hi : E.space.IsIndex i) : m.call i ≤ sizeTIndex.max :=
  Nat.le_trans (Nat.le_of_lt (LayoutLeftMapping.call_lt_max E h m i hi)) hw

/-! ## The `is_always_*` rows are constant expressions -/

/-- `M::is_always_unique()`, `is_always_exhaustive()` and `is_always_strided()`
are constant expressions: their values belong to the type `M` (fields of the
`LayoutMapping` record) and do not depend on any object. -/
def LayoutMapping.isAlways (inst : LayoutMapping M) : Bool × Bool × Bool :=
  (inst.isAlwaysUnique, inst.isAlwaysExhaustive, inst.isAlwaysStrided)

/-- For `layout_left::mapping` and `layout_right::mapping` all three constant
expressions are `true`. -/
theorem LayoutLeftMapping.isAlways (E : Extents) :
    (instLayoutMappingLayoutLeft E).isAlways = (true, true, true) := rfl

theorem LayoutRightMapping.isAlways (E : Extents) :
    (instLayoutMappingLayoutRight E).isAlways = (true, true, true) := rfl

/-! ## The note of the `is_strided()` row: a strided mapping is affine -/

/-- The index `i` with all entries of rank index `>= k` replaced by `0`. -/
def partialIndex (n : Nat) (i : List Nat) (k : Nat) : List Nat :=
  (List.range n).map fun r => if r < k then i.getD r 0 else 0

theorem partialIndex_length (n : Nat) (i : List Nat) (k : Nat) :
    (partialIndex n i k).length = n := by
  simp only [partialIndex, List.length_map, List.length_range]

theorem partialIndex_getD (n : Nat) (i : List Nat) (k r : Nat) :
    (partialIndex n i k).getD r 0 = if r < n ∧ r < k then i.getD r 0 else 0 := by
  simp only [partialIndex, getD_map_range _ _ _ 0]
  by_cases h : r < n
  · simp only [h, true_and, ↓reduceIte]
  · simp only [h, false_and, ↓reduceIte]

/-- `k = 0`: all entries are zero. -/
theorem partialIndex_zero (n : Nat) (i : List Nat) : partialIndex n i 0 = List.replicate n 0 := by
  apply list_eq_of_getD
  · rw [partialIndex_length, List.length_replicate]
  · intro r hr
    rw [partialIndex_getD, getD_replicate]
    by_cases hrn : r < n <;> simp [hrn]

/-- `k = n`: the original index (when it has `n` entries). -/
theorem partialIndex_all {n : Nat} {i : List Nat} (hi : i.length = n) : partialIndex n i n = i := by
  apply list_eq_of_getD
  · rw [partialIndex_length, hi]
  · intro r hr
    rw [partialIndex_getD]
    have hrn : r < n := by rw [partialIndex_length] at hr; omega
    simp only [hrn, ↓reduceIte, true_and]

/-- `i` stepped `j` times by one in dimension `k`. -/
def stepN (n k : Nat) : Nat → List Nat → List Nat
  | 0, c => c
  | j + 1, c => (stepN n k j c).zipWith (· + ·) (drPack n k)

theorem zipWith_length {α β γ : Type} (f : α → β → γ) (l₁ : List α) (l₂ : List β)
    (h : l₁.length = l₂.length) : (List.zipWith f l₁ l₂).length = l₁.length := by
  rw [List.length_zipWith, h, Nat.min_self]

theorem stepN_length (n k : Nat) : ∀ j (c : List Nat) (_hc : c.length = n), (stepN n k j c).length = n := by
  intro j
  induction j with
  | zero => intro c hc; exact hc
  | succ j ih =>
    intro c hc
    rw [stepN, zipWith_length _ _ (drPack n k) (by rw [ih c hc, drPack_length]), ih c hc]

theorem stepN_getD (n k : Nat) : ∀ j (c : List Nat) (_hc : c.length = n) (r : Nat),
    (stepN n k j c).getD r 0 = c.getD r 0 + (if r < n ∧ r = k then j else 0) := by
  intro j
  induction j with
    | zero =>
      intro c hc r
      simp only [stepN]
      by_cases h : r < n ∧ r = k <;> simp [h]
    | succ j ih =>
    intro c hc r
    rw [stepN, getD_zipWith_add _ _ (by rw [stepN_length n k j c hc, drPack_length]), ih c hc r,
      drPack_getD n k r]
    by_cases h1 : r < n ∧ r = k
    · obtain ⟨h1, h2⟩ := h1
      subst h2
      have hval : ∀ x y : Nat, (if r < n ∧ True then x else y) = x := fun x y => ite_eq_left (⟨h1, trivial⟩ : r < n ∧ True)
      simp only [hval]
      omega
    · simp only [ite_eq_right h1, Nat.add_zero]

/-- A list of length `E.rank` whose entries are all below the extents is an index. -/
theorem isIndex_of_getD (E : Extents) (idx : List Nat) (hl : idx.length = E.rank)
    (h : ∀ r, r < E.rank → idx.getD r 0 < E.extent r) : E.space.IsIndex idx := by
  rw [E.space_isIndex]
  exact ⟨hl, h⟩

/-- The representability precondition of the note of [mdspan.layout.reqmts]
(`m.is_strided()`): stepping in dimension `k` does not overflow the index
type, i.e. `m((i + d_k)...)` is at least `m(i...)`. (`isStrided_spec` is stated
with the truncated subtraction of unsigned `index_type`; without this
condition the affine formula of the note would not follow.) -/
def LayoutMapping.NoWrap (inst : LayoutMapping M) (m : M) : Prop :=
  ∀ (c : List Nat) (k : Nat), (inst.extents m).space.IsIndex c →
    (inst.extents m).space.IsIndex (c.zipWith (· + ·) (drPack (inst.extents m).rank k)) →
    inst.call m c ≤ inst.call m (c.zipWith (· + ·) (drPack (inst.extents m).rank k))

/-- Iterating a single step `j` times in dimension `k` adds `j * stride(k)`
to `m(i...)`, provided all intermediate positions are indices and no step
overflows (`NoWrap`). -/
theorem LayoutMapping.call_stepN {M : Type} (inst : LayoutMapping M) (m : M) (E : Extents)
    (hE : inst.extents m = E) (hs : inst.isStrided m = true) (hw : inst.NoWrap m) (k : Nat) (hk : k < E.rank) :
    ∀ j (c : List Nat) (hc : E.space.IsIndex c)
      (hle : c.getD k 0 + j < E.extent k),
      inst.call m (stepN E.rank k j c) = inst.call m c + j * inst.stride m k := by
  intro j
  induction j with
  | zero => intro c _ _; simp only [stepN, Nat.zero_mul, Nat.add_zero]
  | succ j ih =>
    intro c hc _hle
    have hlen : c.length = E.rank := (E.space_isIndex c).mp hc |>.1

    have hidx : ∀ t : Nat, t ≤ j + 1 → E.space.IsIndex (stepN E.rank k t c) := by
      intro t ht
      refine isIndex_of_getD E _ (stepN_length E.rank k t c hlen) ?_
      intro r hr
      rw [stepN_getD E.rank k t c hlen r]
      by_cases h1 : r < E.rank ∧ r = k
      · obtain ⟨h1, h2⟩ := h1
        subst h2
        have hc : r < E.rank ∧ r = r := ⟨h1, rfl⟩
        rw [ite_eq_left hc]
        have ht : t ≤ j + 1 := ht
        omega
      · rw [ite_eq_right h1, Nat.add_zero]
        exact (E.space_isIndex c).mp hc |>.2 r hr
    have hk' : k < (inst.extents m).rank := by rw [hE]; exact hk
    have hstep := inst.isStrided_spec m hs k hk' (stepN E.rank k j c)
      (by rw [hE]; exact hidx j (Nat.le_succ j))
      (by rw [hE]; exact hidx (j + 1) (Nat.le_refl _))
    simp only [hE] at hstep
    have hih := ih c hc (by omega)
    have he : stepN E.rank k (j + 1) c = (stepN E.rank k j c).zipWith (· + ·) (drPack E.rank k) := rfl
    rw [he]
    have hle : inst.call m (stepN E.rank k j c) ≤
        inst.call m ((stepN E.rank k j c).zipWith (· + ·) (drPack E.rank k)) := by
      have hle' := hw (stepN E.rank k j c) k (by rw [hE]; exact hidx j (Nat.le_succ j))
        (by rw [hE]; exact hidx (j + 1) (Nat.le_refl _))
      simp only [hE] at hle'
      exact hle'
    have hsub : inst.call m ((stepN E.rank k j c).zipWith (· + ·) (drPack E.rank k)) =
        inst.call m (stepN E.rank k j c) + inst.stride m k := by omega
    rw [hsub, hih, Nat.succ_mul]
    omega

/-- The note of [mdspan.layout.reqmts] (`m.is_strided()`): for a strided
layout `m(i_0, ..., i_k) = m(0, ..., 0) + i_0 * s_0 + ... + i_k * s_k`. -/
theorem LayoutMapping.call_eq_affine_of_strided {M : Type} (inst : LayoutMapping M) (m : M) (E : Extents)
    (hE : inst.extents m = E) (hs : inst.isStrided m = true) (hw : inst.NoWrap m)
    (i : List Nat) (hi : E.space.IsIndex i) :
    inst.call m i = inst.call m (List.replicate E.rank 0) +
      ((List.range E.rank).map fun r => i.getD r 0 * inst.stride m r).sum := by
  have hlen : i.length = E.rank := (E.space_isIndex i).mp hi |>.1
  have hlt : ∀ r, r < E.rank → i.getD r 0 < E.extent r := (E.space_isIndex i).mp hi |>.2
  have main : ∀ k, k ≤ E.rank →
      inst.call m (partialIndex E.rank i k) = inst.call m (partialIndex E.rank i 0) +
        ((List.range k).map fun r => i.getD r 0 * inst.stride m r).sum := by
    intro k
    induction k with
    | zero => intro _; simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
    | succ k ih =>
      intro hk
      have hpart : E.space.IsIndex (partialIndex E.rank i k) := by
        refine isIndex_of_getD E _ (partialIndex_length E.rank i k) ?_
        intro r hr
        rw [partialIndex_getD]
        by_cases h1 : r < E.rank ∧ r < k
        · rw [ite_eq_left h1]
          exact hlt r hr
        · rw [ite_eq_right h1]
          exact Nat.zero_lt_of_lt (hlt r hr)
      have hzero : (partialIndex E.rank i k).getD k 0 = 0 := by
        rw [partialIndex_getD]
        have : ¬ (k < E.rank ∧ k < k) := fun h => Nat.lt_irrefl k h.2
        rw [ite_eq_right this]
      have hstep := inst.call_stepN m E hE hs hw k (Nat.lt_of_succ_le hk) (i.getD k 0)
        (partialIndex E.rank i k) hpart (by rw [hzero]; exact Nat.zero_add _ ▸ hlt k (Nat.lt_of_succ_le hk))
      have hsum : ((List.range (k + 1)).map fun r => i.getD r 0 * inst.stride m r).sum =
          ((List.range k).map fun r => i.getD r 0 * inst.stride m r).sum +
            i.getD k 0 * inst.stride m k := by
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have heq : stepN E.rank k (i.getD k 0) (partialIndex E.rank i k) = partialIndex E.rank i (k + 1) := by
        apply list_eq_of_getD
        · rw [stepN_length E.rank k _ _ (partialIndex_length E.rank i k), partialIndex_length]
        · intro r hr
          rw [stepN_length E.rank k _ _ (partialIndex_length E.rank i k)] at hr
          rw [stepN_getD E.rank k _ _ (partialIndex_length E.rank i k) r, partialIndex_getD,
            partialIndex_getD]
          by_cases h1 : r < E.rank ∧ r = k
          · obtain ⟨h1, h2⟩ := h1
            subst h2
            rw [ite_eq_right (fun h => Nat.lt_irrefl r h.2), Nat.zero_add,
              ite_eq_left ⟨h1, rfl⟩, ite_eq_left ⟨h1, Nat.lt_succ_self r⟩]
          · rw [ite_eq_right h1, Nat.add_zero]
            by_cases hk : r < k
            · rw [ite_eq_left ⟨hr, hk⟩, ite_eq_left ⟨hr, Nat.lt_succ_of_lt hk⟩]
            · rw [ite_eq_right (fun h => hk (by have := h.2; omega)),
                ite_eq_right (fun h => hk (by have := h.2; omega))]
      rw [← heq, hsum]
      have prev := ih (Nat.le_of_succ_le hk)
      omega
  have hmain := main E.rank (Nat.le_refl _)
  rw [partialIndex_all hlen, partialIndex_zero] at hmain
  exact hmain

/-- `layout_left::mapping` never overflows on a step: `m((i + d_r)...)` is
`m(i...) + m.stride(r)`, so the `NoWrap` precondition of the note holds. -/
theorem LayoutLeftMapping.noWrap (E : Extents) (m : LayoutLeftMapping E) :
    (instLayoutMappingLayoutLeft E).NoWrap m := by
  intro c k hc hstep
  rw [instLayoutMappingLayoutLeft_extents] at hstep ⊢
  rw [instLayoutMappingLayoutLeft_extents] at hc
  rw [instLayoutMappingLayoutLeft_call, instLayoutMappingLayoutLeft_call]
  have hlen : c.length = E.rank := (E.space_isIndex c).mp hc |>.1
  by_cases hk : k < E.rank
  · rw [LayoutLeftMapping.call, LayoutLeftMapping.call, m.extents_is]
    have hstep : callOf (extentsList E) (toFun (c.zipWith (· + ·) (drPack E.rank k))) =
        callOf (extentsList E) (fun r => toFun c r + stepAt k r) := by
      apply callOf_congr_on
      intro r _
      simp only [toFun]
      rw [getD_add_step c E.rank k hlen hk r]
    rw [hstep, callOf_add_step _ (toFun c) k (by rw [extentsList_length]; exact hk)]
    exact Nat.le_add_right _ _
  · have hz : ∀ r, (drPack E.rank k).getD r 0 = 0 := by
      intro r
      rw [drPack_getD]
      have h : ¬ (r < E.rank ∧ r = k) := fun h => hk (h.2 ▸ h.1)
      rw [ite_eq_right h]
    have hc' : c.zipWith (· + ·) (drPack E.rank k) = c := by
      apply list_eq_of_getD
      · rw [zipWith_length _ _ (drPack E.rank k) (by rw [drPack_length, hlen]), hlen]
      · intro r hr
        rw [getD_zipWith_add _ _ (by rw [drPack_length, hlen]), hz r, Nat.add_zero]
    rw [hc']
    exact Nat.le_refl _

/-- `layout_right::mapping` never overflows on a step (the mirrored argument). -/
theorem LayoutRightMapping.noWrap (E : Extents) (m : LayoutRightMapping E) :
    (instLayoutMappingLayoutRight E).NoWrap m := by
  intro c k hc hstep
  rw [instLayoutMappingLayoutRight_extents] at hstep ⊢
  rw [instLayoutMappingLayoutRight_extents] at hc
  rw [instLayoutMappingLayoutRight_call, instLayoutMappingLayoutRight_call]
  have hlen : c.length = E.rank := (E.space_isIndex c).mp hc |>.1
  by_cases hk : k < E.rank
  · rw [LayoutRightMapping.call, LayoutRightMapping.call, m.extents_is]
    rw [LayoutRightMapping.mirrorFun_add_step E c hlen hk]
    unfold LayoutRightMapping.mirrorFun
    rw [callOf_add_step (mirrorList E) _ (E.rank - 1 - k) (by rw [mirrorList_length]; omega)]
    exact Nat.le_add_right _ _
  · have hz : ∀ r, (drPack E.rank k).getD r 0 = 0 := by
      intro r
      rw [drPack_getD]
      have h : ¬ (r < E.rank ∧ r = k) := fun h => hk (h.2 ▸ h.1)
      rw [ite_eq_right h]
    have hc' : c.zipWith (· + ·) (drPack E.rank k) = c := by
      apply list_eq_of_getD
      · rw [zipWith_length _ _ (drPack E.rank k) (by rw [drPack_length, hlen]), hlen]
      · intro r hr
        rw [getD_zipWith_add _ _ (by rw [drPack_length, hlen]), hz r, Nat.add_zero]
    rw [hc']
    exact Nat.le_refl _

/-- The affine formula of the note of [mdspan.layout.reqmts] for
`layout_left::mapping`. -/
theorem LayoutLeftMapping.call_eq_affine (E : Extents) (m : LayoutLeftMapping E) (i : List Nat)
    (hi : E.space.IsIndex i) :
    m.call i = m.call (List.replicate E.rank 0) +
      ((List.range E.rank).map fun r => i.getD r 0 * m.strideOf r).sum := by
  have h := (instLayoutMappingLayoutLeft E).call_eq_affine_of_strided m E m.extents_is rfl
    (LayoutLeftMapping.noWrap E m) i hi
  rw [instLayoutMappingLayoutLeft_call, instLayoutMappingLayoutLeft_call] at h
  exact h

/-- The affine formula of the note for `layout_right::mapping`, with the
strides `rev-prod-of-extents`. -/
theorem LayoutRightMapping.call_eq_affine (E : Extents) (m : LayoutRightMapping E) (i : List Nat)
    (hi : E.space.IsIndex i) :
    m.call i = m.call (List.replicate E.rank 0) +
      ((List.range E.rank).map fun r => i.getD r 0 * m.strideOf r).sum := by
  have h := (instLayoutMappingLayoutRight E).call_eq_affine_of_strided m E m.extents_is rfl
    (LayoutRightMapping.noWrap E m) i hi
  rw [instLayoutMappingLayoutRight_call, instLayoutMappingLayoutRight_call] at h
  exact h

end CppStd.Containers.Part10
