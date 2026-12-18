/-
`layout_left::mapping<Extents>` ([mdspan.layout.left], with [mdspan.layout.left.overview],
[mdspan.layout.left.cons], [mdspan.layout.left.obs]) and `layout_right::mapping<Extents>`
([mdspan.layout.right], [mdspan.layout.right.overview], [mdspan.layout.right.cons],
[mdspan.layout.right.obs]).

`layout_left` has stride 1 in the leftmost extent, with strides increasing
left-to-right as prefix products of the extents; `layout_right` has stride 1 in
the rightmost extent with strides increasing right-to-left. Both are instances
of the layout mapping requirements ([mdspan.layout.reqmts]); uniqueness,
exhaustivity and the `required_span_size` law are proved from the mixed-radix
arithmetic in `Containers.Part10.LayoutGeneral`.
-/
import CppStd.Containers.Part10.LayoutGeneral

namespace CppStd.Containers.Part10

/-! ## Lists of extents -/

/-- The list of extents `D_0, ..., D_{rank-1}` of an `extents` object. -/
def extentsList (E : Extents) : List Nat := (List.range E.rank).map E.extent

theorem extentsList_length (E : Extents) : (extentsList E).length = E.rank := by
  simp only [extentsList, List.length_map, List.length_range]

theorem extentsList_getD (E : Extents) (r : Nat) (h : r < E.rank) :
    (extentsList E).getD r 0 = E.extent r := by
  simp only [extentsList, getD_map_range _ _ _ 0]
  rw [ite_eq_left h]

theorem extentsList_prod (E : Extents) : (extentsList E).prod = E.space.size := by
  rw [Extents.space_size]
  unfold Extents.fwdProdOfExtents
  simp only [extentsList]

theorem list_eq_of_getD : ∀ (l₁ l₂ : List Nat), l₁.length = l₂.length →
    (∀ k, k < l₁.length → l₁.getD k 0 = l₂.getD k 0) → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h _
    have h0 : l₂ = [] := List.length_eq_zero_iff.mp h.symm
    subst h0
    rfl
  | cons a l₁ ih =>
    intro l₂ h h'
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      have h0 : a = b := by
        have := h' 0 (by simp)
        simpa using this
      have hlen : l₁.length = l₂.length := by simpa using h
      rw [h0]
      exact congrArg (List.cons b) (ih l₂ hlen (fun k hk => h' (k + 1) (by simp [hk])))

/-- An index of an `extents` object, as a function on rank indices. -/
def toFun (idx : List Nat) : Nat → Nat := fun k => idx.getD k 0

theorem space_upper_getD (E : Extents) (r : Nat) (hr : r < E.rank) :
    E.space.upper.getD r 0 = E.extent r := by
  simp only [Extents.space, getD_extent_range, hr, reduceIte]

theorem IsIdx_of_isIndex {E : Extents} {idx : List Nat} (h : E.space.IsIndex idx) :
    IsIdx (extentsList E) (toFun idx) := by
  obtain ⟨h1, h2⟩ := E.space_isIndex idx |>.mp h
  intro k hk
  rw [extentsList_length] at hk
  rw [extentsList_getD E k hk]
  exact h2 k hk

/-- Building an index list from a function on rank indices. -/
def ofFun (n : Nat) (f : Nat → Nat) : List Nat := (List.range n).map f

theorem ofFun_length (n : Nat) (f : Nat → Nat) : (ofFun n f).length = n := by
  simp only [ofFun, List.length_map, List.length_range]

theorem ofFun_getD (n : Nat) (f : Nat → Nat) (k : Nat) : (ofFun n f).getD k 0 = if k < n then f k else 0 := by
  simp only [ofFun, getD_map_range _ _ _ 0]

theorem toFun_ofFun (n : Nat) (f : Nat → Nat) : ∀ k, k < n → toFun (ofFun n f) k = f k := by
  intro k hk
  simp only [toFun, ofFun_getD]
  rw [ite_eq_left hk]

/-- `callOf` only depends on the values of the index function below the rank. -/
theorem callOf_congr_on (d : List Nat) (f g : Nat → Nat) (h : ∀ k, k < d.length → f k = g k) :
    callOf d f = callOf d g := by
  unfold callOf
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [h k hk]

/-- An index function gives rise to an index in the index space. -/
theorem isIndex_of_IsIdx {E : Extents} {f : Nat → Nat} (h : IsIdx (extentsList E) f) :
    E.space.IsIndex (ofFun E.rank f) := by
  rw [E.space_isIndex, ofFun_length]
  refine ⟨rfl, fun r hr => ?_⟩
  rw [ofFun_getD, ite_eq_left hr]
  have := h r (by rw [extentsList_length]; exact hr)
  rw [extentsList_getD E r hr] at this
  exact this

theorem callOf_ofFun {E : Extents} (f : Nat → Nat) : callOf (extentsList E) (toFun (ofFun E.rank f)) = callOf (extentsList E) f :=
  callOf_congr_on _ _ _ (fun k hk => toFun_ofFun E.rank f k (by rw [extentsList_length] at hk; exact hk))

theorem take_map {α β : Type} (f : α → β) (i : Nat) : ∀ l : List α, List.take i (List.map f l) = List.map f (List.take i l) := by
  induction i with
  | zero => intro l; rfl
  | succ i ih =>
    intro l
    cases l with
    | nil => rfl
    | cons a l => simp only [List.map_cons, List.take_succ_cons, ih l]

/-! ## `layout_left::mapping` ([mdspan.layout.left])

[mdspan.layout.left.overview]/1: `layout_left` provides a layout mapping
where the leftmost extent has stride 1 and strides increase left-to-right as
the product of extents. -/
namespace LayoutLeftMapping

/-- `extents()` returns the exposition-only `extents_`. -/
def get (m : LayoutLeftMapping E) : Extents := m.extents

/-- [mdspan.layout.left.obs]/2: `operator()(Indices... i)` is
`((static_cast<index_type>(std::move(i)) * stride(P)) + ... + 0)`. -/
def call (m : LayoutLeftMapping E) (idx : List Nat) : Nat :=
  callOf (extentsList m.extents) (toFun idx)

/-- [mdspan.layout.left.obs]/3: `stride(i)` returns
`extents().fwd-prod-of-extents(i)`. -/
def strideOf (m : LayoutLeftMapping E) (r : Nat) : Nat := stridesOf (extentsList m.extents) r

theorem strideOf_eq (m : LayoutLeftMapping E) (r : Nat) (hr : r ≤ m.extents.rank) :
    m.strideOf r = m.extents.fwdProdOfExtents r := by
  unfold LayoutLeftMapping.strideOf stridesOf Extents.fwdProdOfExtents
  rw [extentsList, take_map, List.take_range, Nat.min_eq_left hr]

/-- [mdspan.layout.left.obs]/1: `required_span_size()` returns
`extents().fwd-prod-of-extents(extents_type::rank())`. -/
def requiredSpanSizeOf (m : LayoutLeftMapping E) : Nat := (extentsList m.extents).prod

theorem requiredSpanSize_eq (m : LayoutLeftMapping E) :
    m.requiredSpanSizeOf = m.extents.fwdProdOfExtents m.extents.rank := by
  rw [requiredSpanSizeOf, extentsList_prod, Extents.space_size]

/-- The `extents_` member is recovered from `extents()`. -/
theorem get_eq (m : LayoutLeftMapping E) : m.get = m.extents := rfl

/-- [mdspan.layout.left.cons]/1: `constexpr mapping(const extents_type& e) noexcept`
with the precondition that the size of the index space of `e` is representable
as `index_type`. Effects: direct-non-list-initializes `extents_` with `e`. -/
def consExtents (E : Extents) (_h : E.space.size ≤ E.indexType.max) : LayoutLeftMapping E := ⟨E, rfl⟩

/-- [mdspan.layout.left.cons]/2: the converting constructor from
`mapping<OtherExtents>`, `explicit(!is_convertible_v<OtherExtents, extents_type>)`,
with the constraint `is_constructible_v<extents_type, OtherExtents>` and the
precondition that `other.required_span_size()` is representable as
`index_type`. Effects: `extents_` is `other.extents()`. -/
def consOther (L : Lang Ty) (E : Extents) (other : LayoutLeftMapping OtherE)
    (_hc : L.extentsConstructible E.indexType E.static other.extents.indexType other.extents.static = true)
    (_h : other.requiredSpanSizeOf ≤ E.indexType.max) : LayoutLeftMapping E := ⟨E, rfl⟩

/-- [mdspan.layout.left.cons]/3: the converting constructor from
`layout_right::mapping<OtherExtents>` requires `extents_type::rank() <= 1`
(in a rank-0 or rank-1 index space both layouts coincide) and
`is_constructible_v<extents_type, OtherExtents>`. -/
def consRightConstraints (L : Lang Ty) (E : Extents) (otherE : Extents) : Prop :=
  E.rank ≤ 1 ∧ L.extentsConstructible E.indexType E.static otherE.indexType otherE.static = true

/-- [mdspan.layout.left.cons]/5: the constructor from
`layout_stride::mapping<OtherExtents>`; its `explicit` expression is
`!(extents_type::rank() == 0 && is_convertible_v<OtherExtents, extents_type>)`. -/
def consStrideExplicit (L : Lang Ty) (E : Extents) (OtherE : Extents) : Bool :=
  !(E.rank = 0 && L.extentsConvertible E.indexType E.static OtherE.indexType OtherE.static)

end LayoutLeftMapping

/-- [mdspan.layout.reqmts]/1: `layout_left::mapping<E>` meets the layout
mapping requirements. -/
instance instLayoutMappingLayoutLeft (E : Extents) : LayoutMapping (LayoutLeftMapping E) where
  extents m := m.extents
  call m := m.call
  requiredSpanSize m := m.requiredSpanSizeOf
  isUnique _ := true
  isExhaustive _ := true
  isStrided _ := true
  stride m := m.strideOf
  isAlwaysUnique := true
  isAlwaysExhaustive := true
  isAlwaysStrided := true
  policy := .left
  call_bound m i hi := by
    have h := callOf_lt_prod (extentsList m.extents) (IsIdx_of_isIndex hi)
    rw [extentsList_prod] at h
    exact h
  call_cast m i hi hle := by
    have hfun : toFun (i.map m.extents.indexType.staticCast) = toFun i := by
      funext k
      simp only [toFun]
      rw [getD_map _ 0 0]
      by_cases hk : k < i.length
      · rw [ite_eq_left hk]
        exact m.extents.indexType.staticCast_of_le_max (hle k)
      · rw [ite_eq_right hk, getD_of_le_length 0 i k (by omega)]
    unfold LayoutLeftMapping.call
    rw [hfun]
  requiredSpanSize_spec m := by
    by_cases h0 : m.extents.space.size = 0
    · exact Or.inl ⟨h0, by rw [LayoutLeftMapping.requiredSpanSizeOf, extentsList_prod, h0]⟩
    · right
      have hpos : 0 < m.extents.space.size := Nat.pos_of_ne_zero h0
      have hpos' : 0 < (extentsList m.extents).prod := by rw [extentsList_prod]; exact hpos
      refine ⟨m.extents.space.size - 1, ⟨?_, ?_⟩, ?_⟩
      · have hk : m.extents.space.size - 1 < (extentsList m.extents).prod := by
          rw [extentsList_prod]; exact Nat.sub_lt hpos Nat.zero_lt_one
        obtain ⟨f, hf, hcall⟩ := callOf_surj (extentsList m.extents) (m.extents.space.size - 1) hk
        refine ⟨ofFun m.extents.rank f, isIndex_of_IsIdx hf, ?_⟩
        rw [LayoutLeftMapping.call, callOf_ofFun]
        exact hcall
      · intro i hi
        have h := callOf_lt_prod (extentsList m.extents) (IsIdx_of_isIndex hi)
        rw [extentsList_prod] at h
        rw [LayoutLeftMapping.call]
        omega
      · rw [LayoutLeftMapping.requiredSpanSizeOf, extentsList_prod]
        omega
  isUnique_spec m _ i j hi hj hne := by
    intro heq
    apply hne
    have heq' : callOf (extentsList m.extents) (toFun i) = callOf (extentsList m.extents) (toFun j) := heq
    have hinj := callOf_inj (extentsList m.extents) (toFun i) (toFun j) (IsIdx_of_isIndex hi)
      (IsIdx_of_isIndex hj) heq'
    apply list_eq_of_getD
    · exact ((m.extents.space_isIndex i).mp hi).1.trans ((m.extents.space_isIndex j).mp hj).1.symm
    · intro k hk
      have hlen := ((m.extents.space_isIndex i).mp hi).1
      exact hinj k (by rw [extentsList_length, ← hlen]; exact hk)
  isExhaustive_spec m _ k hk := by
    have hk' : k < (extentsList m.extents).prod := by
      rw [show m.requiredSpanSizeOf = (extentsList m.extents).prod from rfl] at hk
      exact hk
    obtain ⟨f, hf, hcall⟩ := callOf_surj (extentsList m.extents) k hk'
    refine ⟨ofFun m.extents.rank f, isIndex_of_IsIdx hf, ?_⟩
    rw [LayoutLeftMapping.call, callOf_ofFun]
    exact hcall
  isStrided_spec m _ r hr i hi _ := by
    have hlen : i.length = m.extents.rank := ((m.extents.space_isIndex i).mp hi).1
    rw [LayoutLeftMapping.call, LayoutLeftMapping.call, LayoutLeftMapping.strideOf]
    have hstep : callOf (extentsList m.extents) (toFun (i.zipWith (· + ·) (drPack m.extents.rank r))) =
        callOf (extentsList m.extents) (fun k => toFun i k + stepAt r k) := by
      apply callOf_congr_on
      intro k _
      simp only [toFun]
      rw [getD_add_step i m.extents.rank r hlen hr k]
    rw [hstep, callOf_add_step _ (toFun i) r (by rw [extentsList_length]; exact hr)]
    omega
  isAlwaysUnique_spec _ _ := rfl
  isAlwaysExhaustive_spec _ _ := rfl
  isAlwaysStrided_spec _ _ := rfl

/-- [mdspan.layout.left.obs]/4: `operator==` is equivalent to
`x.extents() == y.extents()`. -/
def LayoutLeftMapping.eqb (x : LayoutLeftMapping E) (y : LayoutLeftMapping OtherE) : Bool :=
  (x.extents.eqb y.extents)

/-! ## `layout_right::mapping` ([mdspan.layout.right]) -/

/-- The list of extents in reverse order: `D_{rank-1}, ..., D_0`. -/
def mirrorList (E : Extents) : List Nat := (List.range E.rank).map fun k => E.extent (E.rank - 1 - k)

theorem range_reverse (n : Nat) : (List.range n).reverse = List.map (fun x => n - 1 - x) (List.range n) := by
  apply List.ext_getElem
  · simp only [List.length_reverse, List.length_map, List.length_range]
  · intro j _ h₂
    rw [List.getElem_reverse (l := List.range n)
        (by simpa only [List.length_reverse, List.length_map, List.length_range] using h₂),
      List.getElem_map]
    simp only [List.length_range]
    have hj : j < n := by simpa only [List.length_reverse, List.length_map, List.length_range] using h₂
    simp only [List.getElem_range]

theorem mirrorList_length (E : Extents) : (mirrorList E).length = E.rank := by
  simp only [mirrorList, List.length_map, List.length_range]

theorem mirrorList_eq_reverse (E : Extents) : mirrorList E = (extentsList E).reverse := by
  apply List.ext_getElem
  · rw [mirrorList_length, List.length_reverse, extentsList_length]
  · intro i _ h₂
    simp only [mirrorList, extentsList]
    rw [List.getElem_reverse (l := List.map E.extent (List.range E.rank))
        (by simpa only [extentsList, List.length_reverse, List.length_map, List.length_range] using h₂),
      List.getElem_map, List.getElem_map]
    have hi : i < E.rank := by simpa only [List.length_reverse, extentsList_length, List.length_map, List.length_range] using h₂
    simp only [List.length_map, List.length_range]
    simp only [List.getElem_range]

theorem drop_map_range (k : Nat) : ∀ (f : Nat → Nat) (n : Nat),
    ((List.range n).map f).drop k = (List.range (n - k)).map (fun j => f (k + j)) := by
  induction k with
  | zero => intro f n; simp only [List.drop_zero, Nat.sub_zero, Nat.zero_add]
  | succ k ih =>
    intro f n
    cases n with
    | zero => simp
    | succ m =>
      have h1 : (List.range (m + 1)).map f = f 0 :: (List.range m).map (fun j => f (j + 1)) := by
        rw [list_range_succ_start, List.map_cons, List.map_map]
        exact congrArg (List.cons (f 0)) rfl
      rw [h1, List.drop_succ_cons, ih (fun j => f (j + 1)) m, show m + 1 - (k + 1) = m - k from by omega]
      apply List.map_congr_left
      intro j _
      congr 1
      omega

theorem mirrorList_prod (E : Extents) : (mirrorList E).prod = E.space.size := by
  rw [mirrorList_eq_reverse, List.prod_reverse, extentsList_prod]

theorem mirrorList_getD (E : Extents) (k : Nat) (hk : k < E.rank) :
    (mirrorList E).getD k 0 = E.extent (E.rank - 1 - k) := by
  simp only [mirrorList, getD_map_range _ _ _ 0]
  rw [ite_eq_left hk]

namespace LayoutRightMapping

def get (m : LayoutRightMapping E) : Extents := m.extents

/-- [mdspan.layout.right.obs]/2: `operator()(i...)` is
`((static_cast<index_type>(std::move(i)) * stride(P)) + ... + 0)` with the
strides `rev-prod-of-extents(r)`: equivalently, the left layout of the
reversed extents on the reversed index. -/
def call (m : LayoutRightMapping E) (idx : List Nat) : Nat :=
  callOf (mirrorList m.extents) (fun k => idx.getD (m.extents.rank - 1 - k) 0)

/-- [mdspan.layout.right.obs]/3: `stride(i)` returns
`extents().rev-prod-of-extents(i)`. -/
def strideOf (m : LayoutRightMapping E) (r : Nat) : Nat :=
  stridesOf (mirrorList m.extents) (m.extents.rank - 1 - r)

theorem strideOf_eq (m : LayoutRightMapping E) (r : Nat) (hr : r < m.extents.rank) :
    m.strideOf r = m.extents.revProdOfExtents r := by
  unfold LayoutRightMapping.strideOf stridesOf Extents.revProdOfExtents
  rw [mirrorList_eq_reverse, List.take_reverse, extentsList_length,
    show m.extents.rank - (m.extents.rank - 1 - r) = r + 1 from by omega, List.prod_reverse,
    show (extentsList m.extents) = (List.range m.extents.rank).map m.extents.extent from rfl,
    drop_map_range, show m.extents.rank - (r + 1) = m.extents.rank - (r + 1) from rfl]

/-- [mdspan.layout.right.obs]/1: `required_span_size()` returns
`extents().fwd-prod-of-extents(extents_type::rank())`. -/
def requiredSpanSizeOf (m : LayoutRightMapping E) : Nat := (mirrorList m.extents).prod

theorem requiredSpanSize_eq (m : LayoutRightMapping E) :
    m.requiredSpanSizeOf = m.extents.fwdProdOfExtents m.extents.rank := by
  rw [requiredSpanSizeOf, mirrorList_prod, Extents.space_size]

def consExtents (E : Extents) (_h : E.space.size ≤ E.indexType.max) : LayoutRightMapping E := ⟨E, rfl⟩

def consOther (L : Lang Ty) (E : Extents) (other : LayoutRightMapping OtherE)
    (_hc : L.extentsConstructible E.indexType E.static other.extents.indexType other.extents.static = true)
    (_h : other.requiredSpanSizeOf ≤ E.indexType.max) : LayoutRightMapping E := ⟨E, rfl⟩

/-- [mdspan.layout.right.cons]/3: from `layout_left::mapping<OtherExtents>`
when `extents_type::rank() <= 1`. -/
def consLeftConstraints (L : Lang Ty) (E : Extents) (otherE : Extents) : Prop :=
  E.rank ≤ 1 ∧ L.extentsConstructible E.indexType E.static otherE.indexType otherE.static = true

/-- [mdspan.layout.right.cons]/5: `explicit` expression for the constructor
from `layout_stride::mapping<OtherExtents>`. -/
def consStrideExplicit (L : Lang Ty) (E : Extents) (OtherE : Extents) : Bool :=
  !(E.rank = 0 && L.extentsConvertible E.indexType E.static OtherE.indexType OtherE.static)

/-- The mirrored index function. -/
def mirrorFun (idx : List Nat) (n : Nat) : Nat → Nat := fun k => idx.getD (n - 1 - k) 0

theorem mirrorFun_add_step (E : Extents) {r : Nat} (idx : List Nat) (hlen : idx.length = E.rank)
    (hr : r < E.rank) :
    callOf (mirrorList E) (fun k => (idx.zipWith (· + ·) (drPack E.rank r)).getD (E.rank - 1 - k) 0) =
      callOf (mirrorList E) (fun k => mirrorFun idx E.rank k + stepAt (E.rank - 1 - r) k) := by
  apply callOf_congr_on
  intro k hk
  rw [mirrorList_length] at hk
  simp only [mirrorFun]
  rw [getD_add_step idx E.rank r hlen hr (E.rank - 1 - k)]
  simp only [stepAt]
  by_cases h1 : E.rank - 1 - k = r <;> by_cases h2 : k = E.rank - 1 - r <;> simp [h1, h2] <;> omega

end LayoutRightMapping

/-- The mirrored index of an index in the index space is an index in the
mirrored index space. -/
theorem mirror_IsIdx (E : Extents) {idx : List Nat} (h : E.space.IsIndex idx) :
    IsIdx (mirrorList E) (fun k => idx.getD (E.rank - 1 - k) 0) := by
  intro k hk
  rw [mirrorList_length] at hk
  rw [mirrorList_getD E k hk]
  exact ((E.space_isIndex idx).mp h).2 (E.rank - 1 - k) (by omega)

/-- Mirroring is injective on indices below the rank. -/
theorem mirror_getD_inj (E : Extents) {i j : List Nat} (hi : i.length = E.rank) (hj : j.length = E.rank)
    (h : ∀ k, k < E.rank → i.getD (E.rank - 1 - k) 0 = j.getD (E.rank - 1 - k) 0) : i = j := by
  apply list_eq_of_getD
  · exact hi.trans hj.symm
  · intro k hk
    have h1 := h (E.rank - 1 - k) (by rw [hi] at hk; omega)
    rw [show E.rank - 1 - (E.rank - 1 - k) = k from by rw [hi] at hk; omega] at h1
    exact h1

/-- [mdspan.layout.reqmts]/2: `layout_right::mapping<E>` meets the layout
mapping requirements. -/
instance instLayoutMappingLayoutRight (E : Extents) : LayoutMapping (LayoutRightMapping E) where
  extents m := m.extents
  call m := m.call
  requiredSpanSize m := m.requiredSpanSizeOf
  isUnique _ := true
  isExhaustive _ := true
  isStrided _ := true
  stride m := m.strideOf
  isAlwaysUnique := true
  isAlwaysExhaustive := true
  isAlwaysStrided := true
  policy := .right
  call_bound m i hi := by
    have h := callOf_lt_prod (mirrorList m.extents) (mirror_IsIdx m.extents hi)
    rw [mirrorList_prod] at h
    exact h
  call_cast m i hi hle := by
    have hfun : (fun k => (i.map m.extents.indexType.staticCast).getD (m.extents.rank - 1 - k) 0) =
        (fun k => i.getD (m.extents.rank - 1 - k) 0) := by
      funext k
      rw [getD_map _ 0 0]
      by_cases hk : m.extents.rank - 1 - k < i.length
      · rw [ite_eq_left hk]
        exact m.extents.indexType.staticCast_of_le_max (hle (m.extents.rank - 1 - k))
      · rw [ite_eq_right hk]
        rw [getD_of_le_length 0 i _ (by
          rw [show i.length = m.extents.rank from ((m.extents.space_isIndex i).mp hi).1] at hk ⊢; omega)]
    unfold LayoutRightMapping.call
    rw [hfun]
  requiredSpanSize_spec m := by
    by_cases h0 : m.extents.space.size = 0
    · exact Or.inl ⟨h0, by rw [LayoutRightMapping.requiredSpanSizeOf, mirrorList_prod, h0]⟩
    · right
      have hpos : 0 < m.extents.space.size := Nat.pos_of_ne_zero h0
      have hk : m.extents.space.size - 1 < (mirrorList m.extents).prod := by
        rw [mirrorList_prod]; exact Nat.sub_lt hpos Nat.zero_lt_one
      obtain ⟨f, hf, hcall⟩ := callOf_surj (mirrorList m.extents) (m.extents.space.size - 1) hk
      refine ⟨m.extents.space.size - 1, ⟨?_, fun i hi => ?_⟩, ?_⟩
      · refine ⟨ofFun m.extents.rank (fun k => f (m.extents.rank - 1 - k)), ?_, ?_⟩
        · rw [m.extents.space_isIndex, ofFun_length]
          refine ⟨rfl, fun r hr => ?_⟩
          rw [ofFun_getD, ite_eq_left hr]
          have h1 := hf (m.extents.rank - 1 - r) (by rw [mirrorList_length]; omega)
          rw [mirrorList_getD m.extents (m.extents.rank - 1 - r) (by omega)] at h1
          have : m.extents.rank - 1 - (m.extents.rank - 1 - r) = r := by omega
          rw [this] at h1
          exact h1
        · rw [LayoutRightMapping.call, ← hcall]
          apply callOf_congr_on
          intro k hk
          rw [mirrorList_length] at hk
          rw [ofFun_getD, ite_eq_left (by omega)]
          have : m.extents.rank - 1 - (m.extents.rank - 1 - k) = k := by omega
          rw [this]
      · have h := callOf_lt_prod (mirrorList m.extents) (mirror_IsIdx m.extents hi)
        rw [mirrorList_prod] at h
        rw [LayoutRightMapping.call]
        exact Nat.le_of_lt_succ (by omega)
      · rw [LayoutRightMapping.requiredSpanSizeOf, mirrorList_prod, Nat.add_comm]
        exact (Nat.sub_add_cancel hpos).symm
  isUnique_spec m _ i j hi hj hne := by
    intro heq
    apply hne
    have heq' : callOf (mirrorList m.extents) (fun k => i.getD (m.extents.rank - 1 - k) 0) =
        callOf (mirrorList m.extents) (fun k => j.getD (m.extents.rank - 1 - k) 0) := heq
    have hinj := callOf_inj (mirrorList m.extents) _ _ (mirror_IsIdx m.extents hi) (mirror_IsIdx m.extents hj) heq'
    apply mirror_getD_inj m.extents ((m.extents.space_isIndex i).mp hi).1 ((m.extents.space_isIndex j).mp hj).1
    intro k hk
    exact hinj k (by rw [mirrorList_length]; exact hk)
  isExhaustive_spec m _ k hk := by
    have hk' : k < (mirrorList m.extents).prod := by
      rw [show m.requiredSpanSizeOf = (mirrorList m.extents).prod from rfl] at hk
      exact hk
    obtain ⟨f, hf, hcall⟩ := callOf_surj (mirrorList m.extents) k hk'
    refine ⟨ofFun m.extents.rank (fun k => f (m.extents.rank - 1 - k)), ?_, ?_⟩
    · rw [m.extents.space_isIndex, ofFun_length]
      refine ⟨rfl, fun r hr => ?_⟩
      rw [ofFun_getD, ite_eq_left hr]
      have h1 := hf (m.extents.rank - 1 - r) (by rw [mirrorList_length]; omega)
      rw [mirrorList_getD m.extents (m.extents.rank - 1 - r) (by omega)] at h1
      have : m.extents.rank - 1 - (m.extents.rank - 1 - r) = r := by omega
      rw [this] at h1
      exact h1
    · rw [LayoutRightMapping.call, ← hcall]
      apply callOf_congr_on
      intro kk hk2
      rw [mirrorList_length] at hk2
      rw [ofFun_getD, ite_eq_left (by omega)]
      have h2 : m.extents.rank - 1 - (m.extents.rank - 1 - kk) = kk := by omega
      simp only [h2]
  isStrided_spec m _ r hr i hi _ := by
    have hlen : i.length = m.extents.rank := ((m.extents.space_isIndex i).mp hi).1
    rw [LayoutRightMapping.call, LayoutRightMapping.call, LayoutRightMapping.strideOf]
    rw [LayoutRightMapping.mirrorFun_add_step m.extents i hlen hr]
    unfold LayoutRightMapping.mirrorFun
    have hk' : m.extents.rank - 1 - r < (mirrorList m.extents).length := by rw [mirrorList_length]; omega
    rw [callOf_add_step (mirrorList m.extents) _ (m.extents.rank - 1 - r) hk']
    omega
  isAlwaysUnique_spec _ _ := rfl
  isAlwaysExhaustive_spec _ _ := rfl
  isAlwaysStrided_spec _ _ := rfl

/-- [mdspan.layout.right.obs]/4: `operator==` is equivalent to
`x.extents() == y.extents()`. -/
def LayoutRightMapping.eqb (x : LayoutRightMapping E) (y : LayoutRightMapping OtherE) : Bool :=
  (x.extents.eqb y.extents)

end CppStd.Containers.Part10
