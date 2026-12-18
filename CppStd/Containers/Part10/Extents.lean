import CppStd.Containers.Part10.Basic

/-!
# Class template `std::extents` ([mdspan.extents.overview], [mdspan.extents.expo],
[mdspan.extents.cons], [mdspan.extents.obs], [mdspan.extents.cmp],
[mdspan.extents.dextents], [mdspan.extents.dims])

An `extents<IndexType, Extents...>` object is modelled by its index type, the
list of template arguments `E_r` (with `dynamic_extent` marking a dynamic
extent) and the array `dynamic-extents` of run-time extents. The well-formedness
condition (`dynamic-extents` has `rank_dynamic()` elements) is the predicate
`Extents.Wf`; every constructor below produces well-formed values.
-/

namespace CppStd.Containers.Part10

/-! ## The type and its mandates -/

/-- [mdspan.extents.overview]/1: the mandates on `IndexType` and `Extents`:
`IndexType` is a signed or unsigned integer type (this is part of `IndexType`)
and each element of `Extents` is `dynamic_extent` or representable as a value
of `IndexType`. -/
def ExtentsMandates (idx : IndexType) (static : List Nat) : Prop :=
  static.all fun e => e = dynamicExtent ∨ e ≤ idx.max

instance (idx : IndexType) (static : List Nat) : Decidable (ExtentsMandates idx static) := by
  unfold ExtentsMandates
  infer_instance

/-- The abstract state of an `extents` specialization. -/
structure Extents where
  /-- `IndexType`. -/
  indexType : IndexType
  /-- `Extents...`: `E_r` for each rank index `r`; `dynamic_extent` marks a
  dynamic extent ([mdspan.extents.overview]/3). -/
  static : List Nat
  /-- `dynamic-extents`, the exposition-only `array<index_type, rank_dynamic()>`. -/
  dynamic : List Nat
  deriving Repr, DecidableEq

/-- [mdspan.extents.overview]/3: `E_r` is a dynamic extent iff it equals
`dynamic_extent`; otherwise it is a static extent. -/
def Extents.IsDynamic (e : Extents) (r : Nat) : Bool := e.static.getD r 0 == dynamicExtent

/-- `static_extent(r)` ([mdspan.extents.obs]/1): `E_r`. -/
def Extents.staticExtent (e : Extents) (r : Nat) : Nat := e.static.getD r 0

/-- [mdspan.extents.expo]/1: `dynamic-index(i)` is the number of `E_r` with
`r < i` that are dynamic extents; precondition `i <= rank()`. -/
def countDyn : List Nat → Nat → Nat
  | _, 0 => 0
  | [], _ + 1 => 0
  | e :: es, r + 1 => countDyn es r + if e = dynamicExtent then 1 else 0

/-- `dynamic-index` of an `extents` object. -/
def Extents.dynamicIndex (e : Extents) (i : Nat) : Nat := countDyn e.static i

/-- `rank()` ([mdspan.extents.overview]): `sizeof...(Extents)`. -/
def Extents.rank (e : Extents) : Nat := e.static.length

/-- `rank_dynamic()` ([mdspan.extents.overview]): `dynamic-index(rank())`. -/
def Extents.rankDynamic (e : Extents) : Nat := e.dynamicIndex (e.rank)

/-- Well-formedness: `dynamic-extents` has exactly `rank_dynamic()` elements. -/
def Extents.Wf (e : Extents) : Prop := e.dynamic.length = e.rankDynamic

instance : Inhabited Extents := ⟨⟨sizeTIndex, [], []⟩⟩

/-- [mdspan.extents.expo]/2: `dynamic-index-inv(i)`: the minimum `r` such that
`dynamic-index(r + 1) == i + 1`; precondition `i < rank_dynamic()`. -/
def dynInvGo : List Nat → Nat → Nat
  | [], _ => 0
  | e :: es, i =>
    if e = dynamicExtent then (if i = 0 then 0 else 1 + dynInvGo es (i - 1)) else 1 + dynInvGo es i

/-- `dynamic-index-inv` of an `extents` object. -/
def Extents.dynamicIndexInv (e : Extents) (i : Nat) : Nat := dynInvGo e.static i

/-- `D_r` ([mdspan.extents.overview]/3): `dynamic-extents[dynamic-index(r)]` for a
dynamic extent, otherwise `E_r`. -/
def Extents.D (e : Extents) (r : Nat) : Nat :=
  if e.IsDynamic r then e.dynamic.getD (e.dynamicIndex r) 0 else e.static.getD r 0

/-- `extent(r)` ([mdspan.extents.obs]/2): `D_r`; precondition `r < rank()`. -/
def Extents.extent (e : Extents) (r : Nat) : Nat := e.D r

/-- `fwd-prod-of-extents(i)` ([mdspan.extents.expo]/3): the product of
`extent(k)` for `k` in `[0, i)`, or 1 if `i` is 0. -/
def Extents.fwdProdOfExtents (e : Extents) (i : Nat) : Nat :=
  ((List.range i).map fun k => e.extent k).prod

/-- `rev-prod-of-extents(i)` ([mdspan.extents.expo]/4): the product of
`extent(k)` for `k` in `[i + 1, rank())`, or 1 if `i + 1 >= rank()`. -/
def Extents.revProdOfExtents (e : Extents) (i : Nat) : Nat :=
  ((List.range (e.rank - (i + 1))).map fun k => e.extent (i + 1 + k)).prod

/-- [mdspan.extents.expo]/5: `index-cast(i)` returns `i` if the decayed type of
the argument is an integral type other than `bool`, otherwise
`static_cast<index_type>(i)`. -/
def Extents.indexCast (e : Extents) (q : QualType) (i : Nat) : Nat :=
  if q.ty.isIntegral && q.ty != CppType.fundamental .bool then i else e.indexType.staticCast i

/-- The note of [mdspan.extents.expo]/5: when the argument is convertible to
`index_type`, in particular representable, the cast is the identity. -/
theorem Extents.indexCast_of_representable (e : Extents) (q : QualType) {i : Nat}
    (h : e.indexType.Representable i) : e.indexCast q i = i := by
  unfold indexCast
  split
  · rfl
  · exact e.indexType.staticCast_of_le_max h

/-! ## Basic laws of `dynamic-index` -/

theorem countDyn_zero (l : List Nat) : countDyn l 0 = 0 := by cases l <;> rfl

theorem countDyn_cons_succ (e : Nat) (es : List Nat) (r : Nat) :
    countDyn (e :: es) (r + 1) = countDyn es r + if e = dynamicExtent then 1 else 0 := rfl

theorem countDyn_nil_succ (r : Nat) : countDyn [] (r + 1) = 0 := rfl

theorem countDyn_le (l : List Nat) (i : Nat) : countDyn l i ≤ i := by
  induction l generalizing i with
  | nil => cases i <;> simp [countDyn]
  | cons e es ih => cases i with
    | zero => simp [countDyn]
    | succ n => rw [countDyn_cons_succ]; have := ih n; split <;> omega

theorem countDyn_mono (l : List Nat) {i j : Nat} (h : i ≤ j) : countDyn l i ≤ countDyn l j := by
  induction l generalizing i j with
  | nil => cases i <;> cases j <;> exact Nat.le_refl _
  | cons e es ih =>
    cases i with
    | zero => cases j with
      | zero => exact Nat.le_refl _
      | succ n => rw [countDyn_cons_succ, countDyn_zero]; exact Nat.zero_le _
    | succ n =>
      cases j with
      | zero => omega
      | succ m => rw [countDyn_cons_succ, countDyn_cons_succ]; have := ih (Nat.succ_le_succ_iff.mp h); split <;> omega

/-- `dynamic-index(rank())` counts the dynamic extents among `Extents`. -/
theorem countDyn_length (l : List Nat) : countDyn l l.length = l.count dynamicExtent := by
  induction l with
  | nil => simp [countDyn]
  | cons e es ih =>
    simp only [List.length_cons]
    rw [countDyn_cons_succ, List.count_cons, ih]
    by_cases he : e = dynamicExtent <;> simp [he]

theorem Extents.rankDynamic_eq_count (e : Extents) :
    e.rankDynamic = e.static.count dynamicExtent := countDyn_length e.static

theorem Extents.rankDynamic_le_rank (e : Extents) : e.rankDynamic ≤ e.rank :=
  countDyn_le e.static e.rank

/-- If `E_r` is a dynamic extent, `dynamic-index` strictly increases at `r`. -/
theorem countDyn_lt_of_dynamic {l : List Nat} {r : Nat} (h : l.getD r 0 = dynamicExtent) :
    countDyn l r < countDyn l (r + 1) := by
  match l, r with
  | e :: es, 0 =>
    simp only [List.getD_cons_zero] at h
    simp [countDyn, h]
  | e :: es, r + 1 =>
    rw [List.getD_cons_succ] at h
    rw [countDyn_cons_succ, countDyn_cons_succ]
    have := countDyn_lt_of_dynamic (l := es) (r := r) h
    by_cases he : e = dynamicExtent <;> simp [he] <;> omega
  | [], _ => simp [dynamicExtent] at h

/-- `dynamic-index` is unchanged at a static extent. -/
theorem countDyn_static {l : List Nat} {r : Nat} (h : l.getD r 0 ≠ dynamicExtent) :
    countDyn l (r + 1) = countDyn l r := by
  match l, r with
  | e :: es, 0 =>
    simp only [List.getD_cons_zero] at h
    simp [countDyn, h]
  | e :: es, r + 1 =>
    rw [List.getD_cons_succ] at h
    rw [countDyn_cons_succ, countDyn_cons_succ]
    have := countDyn_static (l := es) (r := r) h
    by_cases he : e = dynamicExtent <;> simp [he] <;> omega
  | [], r =>
    have h0 : List.getD ([] : List Nat) r 0 = 0 := rfl
    rw [h0] at h
    cases r <;> rfl

/-! ## Laws of `dynamic-index-inv` ([mdspan.extents.expo]/2) -/

theorem countDyn_cons_length (e : Nat) (es : List Nat) :
    countDyn (e :: es) (e :: es).length = countDyn es es.length + if e = dynamicExtent then 1 else 0 := by
  show countDyn (e :: es) (es.length + 1) = _
  rw [countDyn_cons_succ]

theorem dynInvGo_cons_dynamic (e : Nat) (es : List Nat) (i : Nat) (he : e = dynamicExtent) :
    dynInvGo (e :: es) i = if i = 0 then 0 else 1 + dynInvGo es (i - 1) := by
  rw [dynInvGo, ite_eq_left he]

theorem dynInvGo_cons_static (e : Nat) (es : List Nat) (i : Nat) (he : e ≠ dynamicExtent) :
    dynInvGo (e :: es) i = 1 + dynInvGo es i := by
  rw [dynInvGo, ite_eq_right he]

/-- `dynamic-index-inv(i)` is the `r` with `dynamic-index(r + 1) == i + 1`, and
is the least such `r`. -/
theorem dynInvGo_spec (l : List Nat) (i : Nat) (hi : i < countDyn l l.length) :
    countDyn l (dynInvGo l i + 1) = i + 1 ∧
      ∀ r, r < dynInvGo l i → countDyn l (r + 1) ≠ i + 1 := by
  induction l generalizing i with
  | nil => simp [countDyn] at hi
  | cons e es ih =>
    rw [countDyn_cons_length] at hi
    rw [dynInvGo]
    by_cases he : e = dynamicExtent
    · rw [ite_eq_left he] at hi ⊢
      cases i with
      | zero =>
        rw [ite_eq_left rfl]
        refine ⟨?_, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
        rw [countDyn_cons_succ, countDyn_zero, ite_eq_left he]
      | succ i' =>
        rw [ite_eq_right (Nat.succ_ne_zero _)]
        have hi' : i' < countDyn es es.length := by omega
        obtain ⟨h1, h2⟩ := ih i' hi'
        rw [countDyn_cons_succ, ite_eq_left he, Nat.succ_sub_one]
        have h1' := h1
        rw [Nat.add_comm (dynInvGo es i') 1] at h1'
        constructor
        · rw [← h1']
        · intro r hr
          cases r with
          | zero => rw [countDyn_cons_succ, countDyn_zero, ite_eq_left he]; omega
          | succ r' =>
            rw [countDyn_cons_succ, ite_eq_left he]
            intro hcon; have := h2 r' (by omega); omega
    · rw [ite_eq_right he] at hi ⊢
      have hi' : i < countDyn es es.length := by omega
      obtain ⟨h1, h2⟩ := ih i hi'
      rw [countDyn_cons_succ, ite_eq_right he]
      have h1' := h1
      rw [Nat.add_comm (dynInvGo es i) 1] at h1'
      constructor
      · rw [← h1']; first | rfl | omega
      · intro r hr
        cases r with
        | zero => rw [countDyn_cons_succ, countDyn_zero, ite_eq_right he]; omega
        | succ r' =>
          rw [countDyn_cons_succ, ite_eq_right he]
          intro hcon; have := h2 r' (by omega); omega

/-- `dynamic-index-inv` returns the position of the `i`th dynamic extent. -/
theorem dynInvGo_nth (l : List Nat) (i : Nat) (hi : i < countDyn l l.length) :
    l.getD (dynInvGo l i) 0 = dynamicExtent ∧ countDyn l (dynInvGo l i) = i := by
  induction l generalizing i with
  | nil => simp [countDyn] at hi
  | cons e es ih =>
    rw [countDyn_cons_length] at hi
    rw [dynInvGo]
    by_cases he : e = dynamicExtent
    · rw [ite_eq_left he] at hi ⊢
      cases i with
      | zero =>
        rw [ite_eq_left rfl, List.getD_cons_zero, countDyn_zero]
        exact ⟨he, rfl⟩
      | succ i' =>
        rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, Nat.add_comm 1 (dynInvGo es i')]
        have hi' : i' < countDyn es es.length := by omega
        obtain ⟨h1, h2⟩ := ih i' hi'
        rw [List.getD_cons_succ, countDyn_cons_succ, ite_eq_left he, h1, h2]
        omega
    · rw [ite_eq_right he] at hi ⊢
      rw [Nat.add_comm 1 (dynInvGo es i)]
      have hi' : i < countDyn es es.length := by omega
      obtain ⟨h1, h2⟩ := ih i hi'
      rw [List.getD_cons_succ, countDyn_cons_succ, ite_eq_right he, h1, h2]
      exact ⟨rfl, rfl⟩

/-- Round trip: for a rank index `r` whose `E_r` is dynamic,
`dynamic-index-inv(dynamic-index(r)) == r`. -/
theorem dynInvGo_countDyn (l : List Nat) (r : Nat) (hr : r < l.length)
    (h : l.getD r 0 = dynamicExtent) : dynInvGo l (countDyn l r) = r := by
  induction l generalizing r with
  | nil => simp at hr
  | cons e es ih =>
    cases r with
    | zero =>
      rw [List.getD_cons_zero] at h
      rw [dynInvGo, ite_eq_left h, countDyn_zero, ite_eq_left rfl]
    | succ r' =>
      rw [List.getD_cons_succ] at h
      have hr' : r' < es.length := by simpa using hr
      rw [countDyn_cons_succ, dynInvGo]
      by_cases he : e = dynamicExtent
      · rw [ite_eq_left he, ite_eq_left he, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
        rw [ih r' hr' h]
        omega
      · rw [ite_eq_right he, ite_eq_right he, Nat.add_zero, ih r' hr' h]
        omega

/-! ## Products of extents and the index space of an `extents` -/

/-- Product of `f k` for `k` in `[0, n)`. -/
def prodRange (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodRange f n * f n

theorem list_prod_range (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).prod = prodRange f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, ih]
    rw [show prodRange f (n + 1) = prodRange f n * f n from rfl, Nat.mul_one]

/-! ### `getD` on standard lists -/

theorem getD_replicate {α : Type} (n : Nat) (a d : α) (i : Nat) :
    (List.replicate n a).getD i d = if i < n then a else d := by
  induction n generalizing i with
  | zero => simp
  | succ n ih => cases i with
    | zero => simp
    | succ i => rw [List.replicate_succ, List.getD_cons_succ, ih]; simp [Nat.succ_lt_succ_iff]

theorem getD_map {α β : Type} (f : α → β) (d : α) (d' : β) : ∀ (l : List α) (i : Nat),
    (l.map f).getD i d' = if i < l.length then f (l.getD i d) else d' := by
  intro l
  induction l with
  | nil => intro i; simp
  | cons x xs ih => intro i; cases i with
    | zero => simp
    | succ i =>
      rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ, ih, List.length_cons]
      by_cases h : i < xs.length <;> simp [h, Nat.succ_lt_succ_iff]

theorem getD_append_singleton {α : Type} : ∀ (l : List α) (x d : α) (i : Nat),
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  intro l
  induction l with
  | nil => intro x d i; cases i <;> simp
  | cons y ys ih => intro x d i; cases i with
    | zero => simp
    | succ i =>
      rw [List.cons_append, List.getD_cons_succ, ih, List.length_cons]
      by_cases h : i < ys.length
      · simp [h, Nat.succ_lt_succ_iff]
      · rw [ite_eq_right h, ite_eq_right (by omega : ¬ i + 1 < ys.length + 1)]
        simp only [Nat.add_right_cancel_iff]

theorem getD_range (n : Nat) (i d : Nat) : (List.range n).getD i d = if i < n then i else d := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, getD_append_singleton, List.length_range, ih]
    by_cases h1 : i < n
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (by omega : i < n + 1)]
    · rw [ite_eq_right h1]
      by_cases h2 : i = n
      · rw [ite_eq_left h2, ite_eq_left (by omega : i < n + 1)]
        exact h2.symm
      · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ i < n + 1)]

theorem zip_replicate_right {α : Type} (a : α) : ∀ (l : List α) (n : Nat), l.length = n →
    l.zip (List.replicate n a) = l.map (fun x => (x, a)) := by
  intro l
  induction l with
  | nil => intro n h; cases n <;> rfl
  | cons x xs ih =>
    intro n h
    cases n with
    | zero => simp at h
    | succ m =>
      rw [List.replicate_succ, List.zip_cons_cons, List.map_cons]
      exact congrArg (fun t => (x, a) :: t) (ih m (by simpa using h))

theorem prodRange_congr (f g : Nat → Nat) (h : ∀ k, f k = g k) (n : Nat) :
    prodRange f n = prodRange g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show prodRange f (n + 1) = prodRange f n * f n from rfl,
      show prodRange g (n + 1) = prodRange g n * g n from rfl, ih, h n]

theorem IndexSpace.size_zero_lower (n : Nat) (f : Nat → Nat) (s : IndexSpace)
    (hl : s.lower = List.replicate n 0) (hu : s.upper = (List.range n).map f) :
    s.size = prodRange f n := by
  unfold IndexSpace.size IndexSpace.rank
  rw [hl, hu, List.length_replicate]
  by_cases hn : 0 < n
  · rw [ite_eq_left hn, zip_replicate_right 0 ((List.range n).map f) n (by simp)]
    have hmap : List.map (fun p : Nat × Nat => p.fst - p.snd)
        (List.map (fun x => (x, 0)) (List.map f (List.range n))) = (List.range n).map f := by
      rw [List.map_map, List.map_map]
      rfl
    rw [hmap, list_prod_range]
  · rw [ite_eq_right hn]
    have : n = 0 := by omega
    subst this
    rfl

/-- Out of range, the extent is 0. -/
theorem getD_of_le_length {α : Type} (d : α) : ∀ (l : List α) (i : Nat), l.length ≤ i →
    l.getD i d = d := by
  intro l
  induction l with
  | nil => intro i _; rfl
  | cons x xs ih =>
    intro i h
    cases i with
    | zero => simp at h
    | succ i => rw [List.getD_cons_succ, List.length_cons] at *; exact ih i (by omega)

theorem getD_lt_length_of_ne_0 {l : List Nat} {r : Nat} (h : l.getD r 0 ≠ 0) : r < l.length := by
  cases Nat.lt_or_ge r l.length with
  | inl h' => exact h'
  | inr h' => exact absurd (getD_of_le_length 0 l r h') h

/-- Out of range, the extent is 0. -/
theorem Extents.extent_of_le_rank (e : Extents) {r : Nat} (h : e.rank ≤ r) : e.extent r = 0 := by
  unfold Extents.extent Extents.D Extents.IsDynamic
  rw [getD_of_le_length 0 e.static r h]
  rfl

/-- The multidimensional index space represented by an `extents` object:
the `r`th interval is `[0, D_r)` ([mdspan.extents.overview]/4). -/
def Extents.space (e : Extents) : IndexSpace :=
  ⟨List.replicate e.rank 0, (List.range e.rank).map e.extent, by simp⟩

@[simp] theorem Extents.space_rank (e : Extents) : e.space.rank = e.rank := by
  simp [Extents.space, IndexSpace.rank]

theorem getD_extent_range (e : Extents) (r : Nat) :
    ((List.range e.rank).map e.extent).getD r 0 = if r < e.rank then e.extent r else 0 := by
  rw [getD_map _ 0 0, getD_range]
  simp only [List.length_range]
  by_cases hr : r < e.rank
  · simp only [hr, reduceIte]
  · simp only [hr, reduceIte]

/-- The `r`th interval of the space of `e` is `[0, extent r)`. -/
theorem Extents.space_interval (e : Extents) (r : Nat) :
    e.space.interval r = (0, e.extent r) := by
  unfold IndexSpace.interval Extents.space
  rw [getD_replicate, getD_extent_range]
  by_cases hr : r < e.rank
  · simp only [hr, reduceIte]
  · simp only [hr, reduceIte, Extents.extent_of_le_rank e (Nat.le_of_not_lt hr)]

/-- Being a multidimensional index in the space of `e` means having `rank()`
entries, each below the corresponding extent. -/
theorem Extents.space_isIndex (e : Extents) (idx : List Nat) :
    e.space.IsIndex idx ↔ idx.length = e.rank ∧ ∀ r, r < e.rank → idx.getD r 0 < e.extent r := by
  rw [e.space.isIndex_iff]
  simp only [IndexSpace.IsRankIndex, e.space_rank]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun r hr => ?_⟩
    have := (h2 r hr).2
    simp only [Extents.space, getD_extent_range, hr, reduceIte] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun r hr => ?_⟩
    simp only [Extents.space, getD_replicate, getD_extent_range, hr, reduceIte]
    exact ⟨Nat.zero_le _, h2 r hr⟩

/-- The size of the index space of `e` is `fwd-prod-of-extents(rank())`. -/
theorem Extents.space_size (e : Extents) : e.space.size = e.fwdProdOfExtents e.rank := by
  unfold Extents.fwdProdOfExtents
  rw [list_prod_range]
  exact IndexSpace.size_zero_lower e.rank e.extent e.space rfl rfl

/-! ## Well-formed values and laws of `extent` -/

/-- The value of an `extents` specialization with the given static extents and
all dynamic extents equal to 0 (the value-initialized `dynamic-extents{}`). -/
def Extents.ofStatic (idx : IndexType) (static : List Nat) : Extents :=
  ⟨idx, static, List.replicate (static.count dynamicExtent) 0⟩

@[simp] theorem Extents.ofStatic_rank (idx : IndexType) (static : List Nat) :
    (ofStatic idx static).rank = static.length := rfl

@[simp] theorem Extents.ofStatic_dynamicIndex (idx : IndexType) (static : List Nat) (i : Nat) :
    (ofStatic idx static).dynamicIndex i = countDyn static i := rfl

theorem Extents.ofStatic_rankDynamic (idx : IndexType) (static : List Nat) :
    (ofStatic idx static).rankDynamic = static.count dynamicExtent := countDyn_length static

theorem Extents.ofStatic_wf (idx : IndexType) (static : List Nat) : (ofStatic idx static).Wf := by
  unfold Extents.Wf
  rw [Extents.ofStatic_rankDynamic]
  exact List.length_replicate

@[simp] theorem Extents.ofStatic_isDynamic (idx : IndexType) (static : List Nat) (r : Nat) :
    (ofStatic idx static).IsDynamic r = (static.getD r 0 == dynamicExtent) := rfl

theorem Extents.ofStatic_extent (idx : IndexType) (static : List Nat) (r : Nat) :
    (ofStatic idx static).extent r = if static.getD r 0 == dynamicExtent then 0 else static.getD r 0 := by
  unfold Extents.extent Extents.D
  rw [Extents.ofStatic_isDynamic, Extents.ofStatic_dynamicIndex]
  have hd : (Extents.ofStatic idx static).dynamic = List.replicate (static.count dynamicExtent) 0 := rfl
  rw [hd, getD_replicate]
  by_cases h : (static.getD r 0 == dynamicExtent) = true
  · have hlt : countDyn static r < List.count dynamicExtent static := by
      have h1 := countDyn_lt_of_dynamic (beq_iff_eq.mp h)
      have hr : r < static.length := getD_lt_length_of_ne_0 (l := static) (r := r) (by
        intro h0
        rw [beq_iff_eq.mp h] at h0
        rw [dynamicExtent] at h0
        omega)
      have h2 := countDyn_mono static (Nat.succ_le_of_lt hr)
      rw [Nat.succ_eq_add_one] at h2
      have hc := countDyn_length static
      omega
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left hlt]
  · rw [show (Extents.ofStatic idx static).static = static from rfl]
    simp

/-- At a static extent, `extent(r)` is `E_r`. -/
theorem Extents.extent_static {e : Extents} {r : Nat} (h : ¬ e.IsDynamic r) :
    e.extent r = e.static.getD r 0 := by
  unfold Extents.extent Extents.D Extents.IsDynamic at *
  rw [ite_eq_right (by simpa using h)]

/-- At a dynamic extent, `extent(r)` is `dynamic-extents[dynamic-index(r)]`. -/
theorem Extents.extent_dynamic {e : Extents} {r : Nat} (h : e.IsDynamic r) :
    e.extent r = e.dynamic.getD (e.dynamicIndex r) 0 := by
  unfold Extents.extent Extents.D Extents.IsDynamic at *
  rw [ite_eq_left (by simpa using h)]

/-- `dynamic-index` is strictly below `rank_dynamic()` at a dynamic extent. -/
theorem Extents.dynamicIndex_lt_rankDynamic {e : Extents} {r : Nat} (hr : r < e.rank)
    (h : e.IsDynamic r) : e.dynamicIndex r < e.rankDynamic := by
  have h1 : (e.static.getD r 0) = dynamicExtent := by simpa [Extents.IsDynamic] using h
  have h2 := countDyn_lt_of_dynamic (l := e.static) h1
  have h4 : countDyn e.static (r + 1) ≤ countDyn e.static e.static.length :=
    countDyn_mono e.static (Nat.succ_le_of_lt hr)
  show countDyn e.static r < countDyn e.static e.static.length
  omega

/-- Round trip ([mdspan.extents.expo]/1, /2): for a dynamic extent `r`,
`dynamic-index-inv(dynamic-index(r)) == r`. -/
theorem Extents.dynamicIndexInv_roundtrip {e : Extents} {r : Nat} (hr : r < e.rank)
    (h : e.IsDynamic r) : e.dynamicIndexInv (e.dynamicIndex r) = r :=
  dynInvGo_countDyn e.static r hr (by simpa [Extents.IsDynamic] using h)

/-- `dynamic-index-inv(d)` is the least `r` with `dynamic-index(r + 1) == d + 1`. -/
theorem Extents.dynamicIndexInv_spec (e : Extents) (d : Nat) (hd : d < e.rankDynamic) :
    e.dynamicIndex (e.dynamicIndexInv d + 1) = d + 1 ∧
      ∀ r, r < e.dynamicIndexInv d → e.dynamicIndex (r + 1) ≠ d + 1 := by
  unfold Extents.dynamicIndexInv Extents.dynamicIndex Extents.rankDynamic at *
  have h := dynInvGo_spec e.static d hd
  exact ⟨h.1, h.2⟩

/-- `dynamic-index-inv(d)` is the position of the `d`th dynamic extent. -/
theorem Extents.dynamicIndexInv_nth (e : Extents) (d : Nat) (hd : d < e.rankDynamic) :
    e.IsDynamic (e.dynamicIndexInv d) ∧ e.dynamicIndex (e.dynamicIndexInv d) = d := by
  unfold Extents.dynamicIndexInv Extents.dynamicIndex Extents.rankDynamic at *
  have h := dynInvGo_nth e.static d hd
  exact ⟨by simpa [Extents.IsDynamic] using h.1, h.2⟩

/-- Reading the `d`th stored dynamic extent through `extent`. -/
theorem Extents.extent_inv (e : Extents) (d : Nat) (hd : d < e.rankDynamic) :
    e.extent (e.dynamicIndexInv d) = e.dynamic.getD d 0 := by
  rw [extent_dynamic (dynamicIndexInv_nth e d hd).1, (dynamicIndexInv_nth e d hd).2]

/-! ## Comparison operators ([mdspan.extents.cmp]) -/

/-- `operator==` of two `extents` specializations: `true` iff the ranks agree
and the extents agree at every rank index of the right operand. -/
def Extents.eqb (lhs rhs : Extents) : Bool :=
  lhs.rank == rhs.rank && (List.range rhs.rank).all fun r => lhs.extent r == rhs.extent r

/-- The proposition denoted by `lhs == rhs`. -/
def Extents.Eq (lhs rhs : Extents) : Prop := lhs.eqb rhs = true

instance (a b : Extents) : Decidable (a.Eq b) := by unfold Extents.Eq; infer_instance

theorem Extents.eq_iff (lhs rhs : Extents) :
    lhs.Eq rhs ↔ lhs.rank = rhs.rank ∧ ∀ r, r < rhs.rank → lhs.extent r = rhs.extent r := by
  unfold Extents.Eq Extents.eqb
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]

theorem Extents.Eq.refl (e : Extents) : e.Eq e := by
  rw [eq_iff]; exact ⟨rfl, fun _ _ => rfl⟩

theorem Extents.Eq.symm {a b : Extents} (h : a.Eq b) : b.Eq a := by
  rw [eq_iff] at h ⊢
  refine ⟨h.1.symm, fun r hr => ?_⟩
  rw [h.1] at hr
  exact (h.2 r hr).symm

theorem Extents.Eq.trans {a b c : Extents} (h1 : a.Eq b) (h2 : b.Eq c) : a.Eq c := by
  rw [eq_iff] at h1 h2 ⊢
  refine ⟨h1.1.trans h2.1, fun r hr => ?_⟩
  have hb : r < b.rank := Nat.lt_of_lt_of_le hr (Nat.le_of_eq h2.1.symm)
  exact (h1.2 r hb).trans (h2.2 r hr)

/-- Equality of the abstract values implies `==`. -/
theorem Extents.Eq.of_eq {a b : Extents} (h : a = b) : a.Eq b := by
  subst h; exact Extents.Eq.refl _

/-! ## Constructors ([mdspan.extents.cons]) -/

/-- [mdspan.extents.cons]/1, Constraints of the converting constructor from
`extents<OtherIndexType, OtherExtents...>`: equal rank, and for every `r`,
`OtherExtents_r` is dynamic, or `Extents_r` is dynamic, or they are equal. -/
def Extents.consOtherConstraints (other : Extents) (static : List Nat) : Prop :=
  static.length = other.rank ∧ ∀ r, r < other.rank →
    (other.static.getD r 0 = dynamicExtent ∨ static.getD r 0 = dynamicExtent ∨
      other.static.getD r 0 = static.getD r 0)

/-- [mdspan.extents.cons]/1, Expects: `other.extent(r)` equals `E_r` for every
`r` at which `E_r` (of `*this`) is a static extent, and either the rank is zero
or every extent of `other` is representable as `index_type`. -/
def Extents.consOtherExpects (other : Extents) (idx : IndexType) (static : List Nat) : Prop :=
  (∀ r, r < other.rank → static.getD r 0 ≠ dynamicExtent → other.extent r = static.getD r 0) ∧
  (other.rank = 0 ∨ ∀ r, r < other.rank → idx.Representable (other.extent r))

/-- [mdspan.extents.cons]/1, Remarks: the expression inside `explicit`:
`(((Extents_r != dynamic_extent) && (OtherExtents_r == dynamic_extent)) || ...) ||
(numeric_limits<index_type>::max() < numeric_limits<OtherIndexType>::max())`. -/
def Extents.consOtherExplicit (other : Extents) (idx : IndexType) (static : List Nat) : Bool :=
  ((List.range other.rank).any fun r =>
      (static.getD r 0 != dynamicExtent && other.static.getD r 0 == dynamicExtent)) ||
    idx.max < other.indexType.max

/-- The construction of [mdspan.extents.cons]/1: the `d`th dynamic extent of the
result is `other.extent(r)`, where `r` is the `d`th dynamic extent of `Extents`. -/
def Extents.fromOther (other : Extents) (idx : IndexType) (static : List Nat) : Extents :=
  ⟨idx, static, (List.range (static.count dynamicExtent)).map fun d =>
    other.extent (dynInvGo static d)⟩

theorem Extents.fromOther_wf (other : Extents) (idx : IndexType) (static : List Nat) :
    (fromOther other idx static).Wf := by
  unfold Extents.Wf Extents.fromOther
  simp only [List.length_map, List.length_range]
  exact (countDyn_length static).symm

/-- [mdspan.extents.cons]/1, Ensures: `*this == other`. -/
theorem Extents.fromOther_eq (other : Extents) (idx : IndexType) (static : List Nat)
    (hc : consOtherConstraints other static) (he : consOtherExpects other idx static) :
    (fromOther other idx static).Eq other := by
  rw [eq_iff]
  refine ⟨hc.1, fun r hr => ?_⟩
  have hr' : r < static.length := by rw [hc.1]; exact hr
  by_cases hd : static.getD r 0 = dynamicExtent
  · have hlt : countDyn static r < static.count dynamicExtent := by
      have h1 := countDyn_lt_of_dynamic (l := static) hd
      have h2 := countDyn_mono static (Nat.succ_le_of_lt hr')
      rw [Nat.succ_eq_add_one] at h2
      have hc := countDyn_length static
      omega
    have hdyn : (fromOther other idx static).IsDynamic r := beq_of_eq hd
    rw [extent_dynamic hdyn]
    show (List.map (fun d => other.extent (dynInvGo static d))
        (List.range (static.count dynamicExtent))).getD (countDyn static r) 0 = other.extent r
    rw [getD_map _ 0 0, List.length_range, ite_eq_left hlt, getD_range, ite_eq_left hlt,
      dynInvGo_countDyn static r hr' hd]
  · have h := he.1 r hr hd
    have hnd : ¬ (fromOther other idx static).IsDynamic r := by
      intro hcon
      exact hd (beq_iff_eq.mp hcon)
    rw [extent_static hnd]
    show static.getD r 0 = other.extent r
    exact h.symm

/-- Type traits of the `OtherIndexTypes` consulted by [mdspan.extents.cons]/2, /3. -/
structure IdxTraits (Ty : Type) where
  /-- `is_convertible_v<T, index_type>` (or `is_convertible_v<const T&, index_type>`). -/
  convertible : Ty → Bool
  /-- `is_nothrow_constructible_v<index_type, T>` (or with `const T&`). -/
  nothrowConstructible : Ty → Bool

/-- [mdspan.extents.cons]/2 and /3, Constraints: every `OtherIndexType` is
convertible to and nothrow-constructible into `index_type`, and
`N == rank_dynamic() || N == rank()`. -/
def Extents.consArrayConstraints (tr : IdxTraits Ty) (types : List Ty) (e : Extents) : Prop :=
  (∀ t ∈ types, tr.convertible t = true ∧ tr.nothrowConstructible t = true) ∧
    (types.length = e.rankDynamic ∨ types.length = e.rank)

/-- [mdspan.extents.cons]/2 and /3, Expects: if `N != rank_dynamic()` then
`exts[r]` equals `E_r` at every static extent, and either `N` is zero or every
element is representable as a nonnegative value of `index_type`. -/
def Extents.consArrayExpects (e : Extents) (exts : List Nat) : Prop :=
  (exts.length ≠ e.rankDynamic → ∀ r, r < e.rank → ¬ e.IsDynamic r → exts.getD r 0 = e.static.getD r 0) ∧
  (exts.length = 0 ∨ ∀ x ∈ exts, e.indexType.Representable x)

/-- [mdspan.extents.cons]/3 and /4: `explicit(N != rank_dynamic())`. -/
def Extents.consArrayExplicit (e : Extents) (N : Nat) : Bool := N != e.rankDynamic

/-- The Effects of [mdspan.extents.cons]/3 and /4 (also the construction
`extents(exts_arr)` of /2): if `N == rank_dynamic()`, `dynamic-extents[d]` is
`exts[d]`; otherwise it is `exts[dynamic-index-inv(d)]`. -/
def Extents.fromArray (e : Extents) (exts : List Nat) : Extents :=
  if exts.length = e.rankDynamic then ⟨e.indexType, e.static, exts⟩
  else ⟨e.indexType, e.static, (List.range e.rankDynamic).map fun d => exts.getD (e.dynamicIndexInv d) 0⟩

theorem Extents.fromArray_wf {e : Extents} {exts : List Nat}
    (_h : exts.length = e.rankDynamic ∨ exts.length = e.rank) : (e.fromArray exts).Wf := by
  unfold Extents.fromArray Extents.Wf
  split
  · rename_i h1; rw [h1]; rfl
  · simp only [List.length_map, List.length_range]
    rfl

@[simp] theorem Extents.isDynamic_mk (idx : IndexType) (static dyn : List Nat) (r : Nat) :
    (⟨idx, static, dyn⟩ : Extents).IsDynamic r = (static.getD r 0 == dynamicExtent) := rfl

@[simp] theorem Extents.dynamicIndex_mk (idx : IndexType) (static dyn : List Nat) (i : Nat) :
    (⟨idx, static, dyn⟩ : Extents).dynamicIndex i = countDyn static i := rfl

theorem Extents.extent_mk (idx : IndexType) (static dyn : List Nat) (r : Nat) :
    (⟨idx, static, dyn⟩ : Extents).extent r =
      if static.getD r 0 == dynamicExtent then dyn.getD (countDyn static r) 0 else static.getD r 0 := rfl

/-- Reading the `d`th element of the `range n`-indexed map. -/
theorem getD_map_range {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (d : α) :
    ((List.range n).map f).getD i d = if i < n then f i else d := by
  rw [getD_map _ 0 d, List.length_range]
  by_cases h : i < n
  · rw [ite_eq_left h, getD_range, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- [mdspan.extents.cons]/2, Ensures: `*this == extents(exts_arr)`, where
`exts_arr` holds all `rank()` extents: constructing from the full list of
extents (agreeing with `E_r` at static extents) yields an object equal to `e`. -/
theorem Extents.fromArray_eq_self (e : Extents) (exts : List Nat)
    (hN : exts.length = e.rank) (hne : e.rankDynamic ≠ e.rank)
    (h : ∀ r, r < e.rank → exts.getD r 0 = e.extent r) :
    (e.fromArray exts).Eq e := by
  rw [eq_iff]
  have hrank : (e.fromArray exts).rank = e.rank := by
    unfold Extents.fromArray
    split
    · rfl
    · rfl
  refine ⟨hrank, fun r hr => ?_⟩
  unfold Extents.fromArray
  rw [ite_eq_right (by omega), extent_mk]
  by_cases hd : e.IsDynamic r
  · have hlt : e.dynamicIndex r < e.rankDynamic := e.dynamicIndex_lt_rankDynamic hr hd
    have hd' : (e.static.getD r 0 == dynamicExtent) = true := hd
    have hlt' : countDyn e.static r < e.rankDynamic := hlt
    have hrt : e.dynamicIndexInv (countDyn e.static r) = r := e.dynamicIndexInv_roundtrip hr hd
    rw [hd', ite_eq_left rfl, getD_map_range _ _ _ 0, ite_eq_left hlt', hrt, h r hr]
  · have hd' : (e.static.getD r 0 == dynamicExtent) = false := by
      cases h' : (e.static.getD r 0 == dynamicExtent) with
      | true => exact absurd h' hd
      | false => rfl
    rw [hd', ite_eq_right (by simp), extent_static hd]

/-- Constructing from the list of all extents gives back `e`. -/
theorem Extents.fromArray_all (e : Extents) (hne : e.rankDynamic ≠ e.rank) :
    (e.fromArray ((List.range e.rank).map e.extent)).Eq e :=
  e.fromArray_eq_self _ (by simp) hne (fun r hr => by
    rw [getD_map_range _ _ _ 0, ite_eq_left hr])

/-- Constructing from exactly the stored dynamic extents gives back `e`. -/
theorem Extents.fromArray_dynamic (e : Extents) (hw : e.Wf) : e.fromArray e.dynamic = e := by
  unfold Extents.fromArray
  exact ite_eq_left hw

end CppStd.Containers.Part10
