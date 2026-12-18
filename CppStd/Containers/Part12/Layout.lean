import CppStd.Containers.Part12.Extents

/-!
# Layout mappings ([mdspan.layout.reqmts], [mdspan.layout.policy.reqmts], [mdspan.layout])

Local model of the layout mapping machinery that `[mdspan.mdspan]` and
`[mdspan.sub]` use. All five standard layouts are strided: a mapping is
modeled by its extents, its per-rank strides and (for the padded layouts) its
padding stride. `operator()` is the dot product of the index pack with the
strides.
-/

namespace CppStd.Containers.Part12

open Extents

/-- Dot product of two lists (truncating to the shorter). -/
def dot : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

@[simp] theorem dot_nil_left (b : List Nat) : dot [] b = 0 := by cases b <;> rfl
@[simp] theorem dot_nil_right (a : List Nat) : dot a [] = 0 := by cases a <;> rfl
@[simp] theorem dot_cons (a b : Nat) (as bs : List Nat) : dot (a :: as) (b :: bs) = a * b + dot as bs := rfl

/-- Strides of `layout_left::mapping`: `stride(r)` is the product of
`extent(0), …, extent(r-1)` ([mdspan.layout.left]). -/
def leftStrides : List Nat → List Nat
  | [] => []
  | e :: es => 1 :: (leftStrides es).map (· * e)

/-- Strides of `layout_right::mapping`: `stride(r)` is the product of
`extent(r+1), …, extent(rank-1)` ([mdspan.layout.right]). -/
def rightStrides : List Nat → List Nat
  | [] => []
  | _ :: es => es.prod :: rightStrides es

@[simp] theorem leftStrides_cons (e : Nat) (es : List Nat) :
    leftStrides (e :: es) = 1 :: (leftStrides es).map (· * e) := rfl
@[simp] theorem rightStrides_cons (e : Nat) (es : List Nat) :
    rightStrides (e :: es) = es.prod :: rightStrides es := rfl

@[simp] theorem leftStrides_length (es : List Nat) : (leftStrides es).length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih]
@[simp] theorem rightStrides_length (es : List Nat) : (rightStrides es).length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih]

theorem leftStrides_eq (es : List Nat) :
    leftStrides es = (List.range es.length).map (fun r => (es.take r).prod) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [leftStrides_cons, ih]
    refine List.ext_getElem (by simp) (fun r _ hr₂ => ?_)
    cases r with
    | zero => simp
    | succ r =>
      have hr₂' := hr₂
      simp at hr₂'
      have hlen' : (List.range (e :: es).length).length = es.length + 1 := by simp
      have hr' : r + 1 < (List.range (e :: es).length).length := by omega
      have hr'' : r < (List.range es.length).length := by simp; omega
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range hr'', List.getElem_range hr']
      rw [List.take_succ_cons, List.prod_cons]
      exact Nat.mul_comm _ _

theorem rightStrides_eq (es : List Nat) :
    rightStrides es = (List.range es.length).map (fun r => (es.drop (r + 1)).prod) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [rightStrides_cons, ih]
    refine List.ext_getElem (by simp) (fun r _ hr₂ => ?_)
    cases r with
    | zero => simp
    | succ r =>
      have hr₂' := hr₂
      simp at hr₂'
      have hlen' : (List.range (e :: es).length).length = es.length + 1 := by simp
      have hr' : r + 1 < (List.range (e :: es).length).length := by omega
      have hr'' : r < (List.range es.length).length := by simp; omega
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range hr'', List.getElem_range hr',
        List.drop_succ_cons]

/-- The layout policies of [mdspan.layout.policy.overview]. -/
inductive Layout where
  /-- `layout_left` -/
  | left
  /-- `layout_right` -/
  | right
  /-- `layout_stride` -/
  | stride
  /-- `layout_left_padded<PaddingValue>` -/
  | leftPadded (pad : Option Nat)
  /-- `layout_right_padded<PaddingValue>` -/
  | rightPadded (pad : Option Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `LEAST-MULTIPLE-AT-LEAST(x, y)` ([mdspan.layout.general]/2): `y` if `x` is
zero, otherwise the least multiple of `x` that is at least `y`. -/
def leastMultipleAtLeast (x y : Nat) : Nat := if x = 0 then y else ((y + x - 1) / x) * x

theorem leastMultipleAtLeast_le (x y : Nat) : y ≤ leastMultipleAtLeast x y := by
  unfold leastMultipleAtLeast
  split
  · exact Nat.le_refl _
  · next h =>
    have hx : 0 < x := by omega
    have hdm := Nat.div_add_mod (y + x - 1) x
    have hmod : (y + x - 1) % x < x := Nat.mod_lt _ hx
    have hle : (y + x - 1) % x ≤ y + x - 1 := Nat.mod_le _ _
    have h1 : (y + x - 1) / x * x = (y + x - 1) - (y + x - 1) % x := by
      refine Nat.eq_sub_of_add_eq ?_
      calc (y + x - 1) / x * x + (y + x - 1) % x = x * ((y + x - 1) / x) + (y + x - 1) % x := by
            rw [Nat.mul_comm]
        _ = y + x - 1 := hdm
    rw [h1]
    omega

/-- For nonzero `x`, the result is a multiple of `x`. -/
theorem leastMultipleAtLeast_multiple (x y : Nat) (h : x ≠ 0) :
    ∃ k, leastMultipleAtLeast x y = k * x := by
  unfold leastMultipleAtLeast
  rw [ite_eq_right h]
  exact ⟨_, rfl⟩

/-- For `x = 0`, the result is `y`. -/
theorem leastMultipleAtLeast_zero (y : Nat) : leastMultipleAtLeast 0 y = y := by
  unfold leastMultipleAtLeast
  simp only [ite_true]

/-- A layout mapping object `m` of some class `M`: its extents, its strides
`stride(r)` (one per rank index) and, for the padded layouts, the stored
padding stride (`static-padding-stride`, [mdspan.layout.leftpad]). -/
structure LayoutMapping where
  /-- The layout policy whose `mapping<Extents>` this is. -/
  layout : Layout
  /-- `extents()` -/
  ext : Extents
  /-- `stride(r)` for `r < rank()`; a list of length `rank()`. -/
  strides : List Nat
  deriving Repr, DecidableEq, Inhabited

namespace LayoutMapping

/-- `rank_`: the rank of the mapping's extents. -/
def rank_ (m : LayoutMapping) : Nat := m.ext.rank

/-- `operator()(i...)` ([mdspan.layout.left.obs] etc.): the dot product of the
index pack with the strides. -/
def call (m : LayoutMapping) (i : List Nat) : Nat := dot i m.strides

/-- `stride(r)`. -/
def stride (m : LayoutMapping) (r : Nat) : Nat := m.strides[r]?.getD 0

/-- `required_span_size()` ([mdspan.layout.reqmts]): `0` if the index space is
empty, otherwise `1 + ` the maximum of `operator()` over the index space. -/
def requiredSpanSize (m : LayoutMapping) : Nat :=
  if m.ext.size = 0 then 0 else 1 + ((m.ext.indexSpace).map m.call).foldr max 0

/-- The maximum of `operator()` over the index space. -/
def maxCall (m : LayoutMapping) : Nat := ((m.ext.indexSpace).map m.call).foldr max 0

theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Every value of `operator()` on a multidimensional index is below
`required_span_size()` (part of [mdspan.layout.reqmts] `m(i...)`: a
nonnegative integer less than `required_span_size()`). -/
theorem call_lt_requiredSpanSize (m : LayoutMapping) {i : List Nat} (h : m.ext.IsIndexIn i) :
    m.call i < m.requiredSpanSize := by
  unfold requiredSpanSize
  have hmem : m.call i ∈ (m.ext.indexSpace).map m.call := List.mem_map_of_mem (mem_indexSpace.mpr h)
  have hle := le_foldr_max hmem
  split
  · next hs => exfalso; rw [(indexSpace_eq_nil_iff m.ext).mpr hs] at hmem; simp at hmem
  · omega

/-- [mdspan.layout.reqmts]: `m(i...)` is invariant under converting the
indices to `index_type` (`index-cast` is the identity in this model). -/
theorem call_indexCast (m : LayoutMapping) (i : List Nat) (t : IntegerType) :
    m.call i = m.call (i.map t.indexCast) := by
  unfold IntegerType.indexCast
  have : List.map (fun v => v) i = i := by
    induction i with
    | nil => rfl
    | cons a i ih => rw [List.map_cons, ih]
  rw [this]

/-- Dot product with a unit vector added at position `r`. -/
theorem dot_addUnit (i : List Nat) (st : List Nat) (r : Nat) (h : i.length = st.length) :
    dot (addUnit i r) st = dot i st + st[r]?.getD 0 := by
  induction i generalizing st r with
  | nil => cases st with
    | nil => rfl
    | cons b bs => simp at h
  | cons a i ih =>
    cases st with
    | nil => simp at h
    | cons b bs =>
      have hlen : i.length = bs.length := by simpa using h
      have hau : addUnit (a :: i) r = (a :: i).mapIdx (fun k x => if k = r then x + 1 else x) := rfl
      rw [hau, List.mapIdx_cons, dot_cons, dot_cons]
      by_cases hk : r = 0
      · subst hk
        have hrest : (i.mapIdx fun k x => if k + 1 = 0 then x + 1 else x) = i := by
          refine List.ext_getElem (by simp) (fun k _ _ => ?_)
          rw [List.getElem_mapIdx]
          simp
        rw [hrest, List.getElem?_cons_zero]
        simp only [Option.getD_some, reduceIte]
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · have hr : (i.mapIdx fun k x => if k + 1 = r then x + 1 else x) = addUnit i (r - 1) := by
          have hau : addUnit i (r - 1) = i.mapIdx (fun k x => if k = r - 1 then x + 1 else x) := rfl
          rw [hau]
          refine List.ext_getElem (by simp) (fun k _ _ => ?_)
          simp only [List.getElem_mapIdx]
          by_cases h1 : k + 1 = r
          · have hk1 : k = r - 1 := by omega
            simp [hk1]
            omega
          · have hk1 : k ≠ r - 1 := by omega
            simp [h1, hk1]
        rw [hr]
        have hr1 : r = (r - 1) + 1 := by omega
        have hst : (b :: bs)[r]? = bs[r - 1]? := by
          have h := List.getElem?_cons_succ (a := b) (l := bs) (i := r - 1)
          rw [Nat.sub_add_cancel (show 1 ≤ r by omega)] at h
          exact h
        rw [hst]
        simp only [show (0 : Nat) ≠ r from by omega, ite_false]
        rw [ih bs (r - 1) hlen]
        omega

/-- `m((i + d_r)...) - m(i...)` equals `stride(r)`: every mapping in this
model is strided in the sense of [mdspan.layout.reqmts] `is_strided()`. -/
theorem call_addUnit (m : LayoutMapping) (h : m.strides.length = m.ext.rank) {i : List Nat}
    (hi : i.length = m.ext.rank) (r : Nat) :
    m.call (addUnit i r) = m.call i + m.stride r := dot_addUnit i m.strides r (by rw [h, hi])

/-- `M::is_unique()` ([mdspan.layout.reqmts]): `true` only if distinct
multidimensional indices map to distinct offsets. -/
def Unique (m : LayoutMapping) : Prop :=
  ∀ i j, m.ext.IsIndexIn i → m.ext.IsIndexIn j → m.call i = m.call j → i = j

/-- `M::is_exhaustive()` ([mdspan.layout.reqmts]): `true` only if every offset
below `required_span_size()` is hit. -/
def Exhaustive (m : LayoutMapping) : Prop :=
  ∀ k, k < m.requiredSpanSize → ∃ i, m.ext.IsIndexIn i ∧ m.call i = k

/-- `M::is_strided()` ([mdspan.layout.reqmts]): for every rank index `r` there
is a stride `s_r` with `m((i + d_r)...) - m(i...) = s_r` whenever both are
multidimensional indices. -/
def Strided (m : LayoutMapping) : Prop :=
  ∀ r, r < m.ext.rank → ∀ i, m.ext.IsIndexIn i → m.ext.IsIndexIn (addUnit i r) →
    m.call (addUnit i r) - m.call i = m.stride r

/-- The observations of a mapping class: the static `is_always_*()` members and
the per-object `is_*()` members. -/
structure Obs where
  /-- `is_always_unique()` -/
  alwaysUnique : Bool
  /-- `is_always_exhaustive()` -/
  alwaysExhaustive : Bool
  /-- `is_always_strided()` -/
  alwaysStrided : Bool
  /-- `is_unique()` -/
  unique : Bool
  /-- `is_exhaustive()` -/
  exhaustive : Bool
  /-- `is_strided()` -/
  strided : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A layout mapping class `M` (with observations `obs`) meets the layout
mapping requirements ([mdspan.layout.reqmts]) if the observations report
`true` only when the corresponding property holds, the strides cover the
rank, and `is_strided()` yields `stride(r)`. -/
structure MeetsLayoutMappingReqs (m : LayoutMapping) (obs : Obs) : Prop where
  /-- `is_unique()` is `true` only if the mapping is injective. -/
  unique : obs.unique = true → m.Unique
  /-- `is_exhaustive()` is `true` only if every offset is hit. -/
  exhaustive : obs.exhaustive = true → m.Exhaustive
  /-- `is_always_unique()` is `true` only if `is_unique()` is `true`. -/
  alwaysUnique : obs.alwaysUnique = true → obs.unique = true
  /-- `is_always_exhaustive()` is `true` only if `is_exhaustive()` is `true`. -/
  alwaysExhaustive : obs.alwaysExhaustive = true → obs.exhaustive = true
  /-- `is_always_strided()` is `true` only if `is_strided()` is `true`. -/
  alwaysStrided : obs.alwaysStrided = true → obs.strided = true
  /-- `is_strided()` is `true` only if the mapping is strided with strides
  `stride(r)`. -/
  strided : obs.strided = true → m.Strided
  /-- `stride(r)` is defined for every rank index. -/
  strides_length : m.strides.length = m.ext.rank

/-- The observations of the standard layouts. -/
def obs (m : LayoutMapping) : Obs :=
  let rank0 := m.ext.rank == 0
  let size0 := m.ext.size == 0
  let stat0 := m.ext.static.any (· == some 0)
  match m.layout with
  | .left => ⟨true, true, true, true, true, true⟩
  | .right => ⟨true, true, true, true, true, true⟩
  | .stride => ⟨true, !stat0 && !rank0, true, true, !rank0 && !size0, true⟩
  | .leftPadded pad =>
    let s1 := m.stride 1
    ⟨true, rank0 || m.ext.rank == 1 || (pad.isNone || (m.ext.staticExtent 0).isNone) == false
        && pad == m.ext.staticExtent 0, true, true,
      rank0 || m.ext.rank == 1 || m.ext.extent 0 == s1, true⟩
  | .rightPadded pad =>
    let rk := m.ext.rank
    ⟨true, rk == 0 || rk == 1 || (pad.isNone || (m.ext.staticExtent (rk - 1)).isNone) == false
        && pad == m.ext.staticExtent (rk - 1), true, true,
      rk == 0 || rk == 1 || m.ext.extent (rk - 1) == m.stride (rk - 2), true⟩

end LayoutMapping

/-! ## Standard layouts -/

/-- `layout_left::mapping<E>(e)` ([mdspan.layout.left.cons]). -/
def layoutLeftMapping (e : Extents) : LayoutMapping :=
  ⟨.left, e, e.ranks.map e.fwdProd⟩

/-- `layout_right::mapping<E>(e)` ([mdspan.layout.right.cons]). -/
def layoutRightMapping (e : Extents) : LayoutMapping :=
  ⟨.right, e, e.ranks.map e.revProd⟩

/-- `layout_stride::mapping<E>(e, s)` ([mdspan.layout.stride.cons]). -/
def layoutStrideMapping (e : Extents) (s : List Nat) : LayoutMapping :=
  ⟨.stride, e, s⟩

/-- `layout_left_padded<Pad>::mapping<E>(e)`: `stride(0)` is `1`; `stride(1)`
is `ext.extent(0)` if `Pad` is `dynamic_extent`, otherwise
`LEAST-MULTIPLE-AT-LEAST(Pad, ext.extent(0))` (for rank > 1); `stride(r)` is
`stride(r-1) * ext.extent(r-1)` ([mdspan.layout.leftpad.cons]). -/
def layoutLeftPaddedMappingWithStride (pad : Option Nat) (e : Extents) (s1 : Nat) : LayoutMapping :=
  let rec go : Nat → List Nat
    | 0 => [1]
    | r + 1 => let prev := go r; prev ++ [prev.getLast! * e.extent r]
  let strides := match e.rank with
    | 0 => []
    | 1 => [1]
    | r + 1 => (go r).set 1 s1
  ⟨.leftPadded pad, e, strides⟩

/-- `layout_left_padded<Pad>::mapping<E>(e)`: `stride(0)` is `1`; `stride(1)`
is `ext.extent(0)` if `Pad` is `dynamic_extent`, otherwise
`LEAST-MULTIPLE-AT-LEAST(Pad, ext.extent(0))` (for rank > 1); `stride(r)` is
`stride(r-1) * ext.extent(r-1)` ([mdspan.layout.leftpad.cons]). -/
def layoutLeftPaddedMapping (pad : Option Nat) (e : Extents) : LayoutMapping :=
  layoutLeftPaddedMappingWithStride pad e
    (if e.rank ≤ 1 then 0 else match pad with
      | none => e.extent 0
      | some p => leastMultipleAtLeast p (e.extent 0))

/-- `layout_right_padded<Pad>::mapping<E>(e)`: the mirror image of
`layout_left_padded` ([mdspan.layout.rightpad.cons]). -/
def layoutRightPaddedMapping (pad : Option Nat) (e : Extents) : LayoutMapping :=
  let m := layoutLeftPaddedMapping pad ⟨e.static.reverse, e.dynamic.reverse⟩
  ⟨.rightPadded pad, e, m.strides.reverse⟩

/-- `layout_right_padded<Pad>::mapping<E>(e, s)`: as `layout_right_padded`
but with the given padding stride `s` ([mdspan.layout.rightpad.cons]). -/
def layoutRightPaddedMappingWithStride (pad : Option Nat) (e : Extents) (s : Nat) : LayoutMapping :=
  let m := layoutLeftPaddedMappingWithStride pad ⟨e.static.reverse, e.dynamic.reverse⟩ s
  ⟨.rightPadded pad, e, m.strides.reverse⟩

namespace LayoutMapping

@[simp] theorem layoutLeftMapping_extents (e : Extents) : (layoutLeftMapping e).ext = e := rfl
@[simp] theorem layoutRightMapping_extents (e : Extents) : (layoutRightMapping e).ext = e := rfl
@[simp] theorem layoutStrideMapping_extents (e : Extents) (s : List Nat) :
    (layoutStrideMapping e s).ext = e := rfl

theorem leftStrides_extents (e : Extents) : leftStrides e.extents = (layoutLeftMapping e).strides := by
  rw [leftStrides_eq, layoutLeftMapping]
  have h1 : e.extents.length = e.rank := by simp [Extents.extents, Extents.ranks]
  have h2 : (fun r : Nat => (e.extents.take r).prod) = e.fwdProd := funext fun _ => rfl
  rw [h2]
  congr 1
  rw [h1]
  rfl

theorem rightStrides_extents (e : Extents) : rightStrides e.extents = (layoutRightMapping e).strides := by
  rw [rightStrides_eq, layoutRightMapping]
  have h1 : e.extents.length = e.rank := by simp [Extents.extents, Extents.ranks]
  have h2 : (fun r : Nat => (e.extents.drop (r + 1)).prod) = e.revProd := funext fun _ => rfl
  rw [h2]
  congr 1
  rw [h1]
  rfl

/-- Scaling every stride scales the offset. -/
theorem dot_map_mul (l : List Nat) (st : List Nat) (e : Nat) : dot l (st.map (· * e)) = e * dot l st := by
  induction l generalizing st with
  | nil => cases st <;> rfl
  | cons a l ih =>
    cases st with
    | nil => rfl
    | cons b bs =>
      rw [List.map_cons, dot_cons, dot_cons, ih, Nat.mul_add]
      ac_rfl

/-- The mixed-radix bound for `layout_left`: an index pack within the extents
maps below the product of the extents. -/
theorem dot_leftStrides_lt (es : List Nat) {i : List Nat} (h : i.length = es.length)
    (hb : ∀ k, k < es.length → i[k]! < es[k]!) : dot i (leftStrides es) < es.prod := by
  induction es generalizing i with
  | nil => simp [leftStrides]
  | cons e es ih =>
    have hlen : i.length = (e :: es).length := h
    obtain ⟨a, is, rfl⟩ : ∃ a is, i = a :: is := by
      cases i with
      | nil => simp at h
      | cons a is => exact ⟨a, is, rfl⟩
    rw [leftStrides_cons, dot_cons, List.prod_cons]
    have ha : a < e := by
      have := hb 0 (by simp); simpa using this
    have hlen' : is.length = es.length := by simpa using hlen
    have hb' : ∀ k, k < es.length → is[k]! < es[k]! := by
      intro k hk; have := hb (k + 1) (by simp; omega); simpa using this
    have hlt := ih hlen' hb'
    rw [dot_map_mul]
    have hm : e * (dot is (leftStrides es) + 1) ≤ e * es.prod := Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

/-- The mixed-radix bound for `layout_right`. -/
theorem dot_rightStrides_lt (es : List Nat) {i : List Nat} (h : i.length = es.length)
    (hb : ∀ k, k < es.length → i[k]! < es[k]!) : dot i (rightStrides es) < es.prod := by
  induction es generalizing i with
  | nil => simp [rightStrides]
  | cons e es ih =>
    have hlen : i.length = (e :: es).length := h
    obtain ⟨a, is, rfl⟩ : ∃ a is, i = a :: is := by
      cases i with
      | nil => simp at h
      | cons a is => exact ⟨a, is, rfl⟩
    rw [rightStrides_cons, dot_cons, List.prod_cons]
    have ha : a < e := by
      have := hb 0 (by simp); simpa using this
    have hlen' : is.length = es.length := by simpa using hlen
    have hb' : ∀ k, k < es.length → is[k]! < es[k]! := by
      intro k hk; have := hb (k + 1) (by simp; omega); simpa using this
    have hlt := ih hlen' hb'
    have hm : (a + 1) * es.prod ≤ e * es.prod := Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega

/-- Uniqueness of the `layout_left` representation: within the extents, equal
offsets imply equal index packs. -/
theorem dot_leftStrides_inj (es : List Nat) {i j : List Nat} (hi : i.length = es.length)
    (hj : j.length = es.length) (hbi : ∀ k, k < es.length → i[k]! < es[k]!)
    (hbj : ∀ k, k < es.length → j[k]! < es[k]!) (heq : dot i (leftStrides es) = dot j (leftStrides es)) :
    i = j := by
  induction es generalizing i j with
  | nil =>
    have hi' : i = [] := List.eq_nil_of_length_eq_zero hi
    have hj' : j = [] := List.eq_nil_of_length_eq_zero hj
    rw [hi', hj']
  | cons e es ih =>
    have hlen : i.length = (e :: es).length := hi
    have hlenj : j.length = (e :: es).length := hj
    obtain ⟨a, is, rfl⟩ : ∃ a is, i = a :: is := by
      cases i with
      | nil => simp at hlen
      | cons a is => exact ⟨a, is, rfl⟩
    obtain ⟨b, js, rfl⟩ : ∃ b js, j = b :: js := by
      cases j with
      | nil => simp at hlenj
      | cons b js => exact ⟨b, js, rfl⟩
    have hlen' : is.length = es.length := by simpa using hlen
    have hlen'' : js.length = es.length := by simpa using hlenj
    have hbi' : ∀ k, k < es.length → is[k]! < es[k]! := by
      intro k hk; have := hbi (k + 1) (by simp; omega); simpa using this
    have hbj' : ∀ k, k < es.length → js[k]! < es[k]! := by
      intro k hk; have := hbj (k + 1) (by simp; omega); simpa using this
    have ha : a < e := by have := hbi 0 (by simp); simpa using this
    have hb : b < e := by have := hbj 0 (by simp); simpa using this
    have he : 0 < e := by omega
    rw [leftStrides_cons, dot_cons, dot_cons, dot_map_mul, dot_map_mul] at heq
    have hbound_i := dot_leftStrides_lt es hlen' hbi'
    have hbound_j := dot_leftStrides_lt es hlen'' hbj'
    have key : ∀ x y : Nat, x < e → y < e → x + e * dot is (leftStrides es) = y + e * dot js (leftStrides es) →
        dot is (leftStrides es) = dot js (leftStrides es) := by
      intro x y hx hy hxy
      rcases Nat.lt_trichotomy x y with hlt | heq | hlt
      · exfalso
        have hdi : dot js (leftStrides es) + 1 ≤ dot is (leftStrides es) := by
          rcases Nat.lt_or_ge (dot js (leftStrides es)) (dot is (leftStrides es)) with h | h
          · omega
          · have := Nat.mul_le_mul_left e h
            omega
        have hm := Nat.mul_le_mul_left e hdi
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      · subst heq
        have hA : e * dot is (leftStrides es) = e * dot js (leftStrides es) := by omega
        exact Nat.mul_left_cancel he hA
      · exfalso
        have hdi : dot is (leftStrides es) + 1 ≤ dot js (leftStrides es) := by
          rcases Nat.lt_or_ge (dot is (leftStrides es)) (dot js (leftStrides es)) with h | h
          · omega
          · have := Nat.mul_le_mul_left e h
            omega
        have hm := Nat.mul_le_mul_left e hdi
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
    have hdots := key a b ha hb (by simpa using heq)
    have hab : a = b := by rw [hdots] at heq; omega
    subst hab
    exact congrArg _ (ih hlen' hlen'' hbi' hbj' hdots)

/-- `layout_left::mapping` reports `true` for all of `is_unique`,
`is_exhaustive` and `is_strided` ([mdspan.layout.left.overview]). -/
theorem layoutLeft_obs (e : Extents) : (layoutLeftMapping e).obs = ⟨true, true, true, true, true, true⟩ := rfl

/-- `layout_right::mapping` reports `true` for all of `is_unique`,
`is_exhaustive` and `is_strided` ([mdspan.layout.right.overview]). -/
theorem layoutRight_obs (e : Extents) : (layoutRightMapping e).obs = ⟨true, true, true, true, true, true⟩ := rfl

/-- Mixed-radix digits of `k` with respect to the extents `es`: digit `r` is
`(k / Π_{s<r} es[s]) % es[r]`, i.e. the index pack that `layout_left` maps to
offset `k`. -/
def digits : List Nat → Nat → List Nat
  | [], _ => []
  | e :: es, k => k % e :: digits es (k / e)

@[simp] theorem digits_nil (k : Nat) : digits [] k = [] := rfl
@[simp] theorem digits_cons (e : Nat) (es : List Nat) (k : Nat) :
    digits (e :: es) k = k % e :: digits es (k / e) := rfl

theorem digits_length (es : List Nat) (k : Nat) : (digits es k).length = es.length := by
  induction es generalizing k with
  | nil => rfl
  | cons e es' ih => simp [ih]

/-- Mixed-radix digits of a number below the product of the radices are in range. -/
theorem digits_lt (es : List Nat) {k : Nat} (hk : k < es.prod) {r : Nat} (hr : r < es.length) :
    (digits es k)[r]! < es[r]! := by
  induction es generalizing k r with
  | nil => simp at hr
  | cons e es' ih =>
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · subst h; simp at hk
      · exact h
    have hprod : k / e < es'.prod := (Nat.div_lt_iff_lt_mul he).mpr (by rw [Nat.mul_comm, ← List.prod_cons]; exact hk)
    rcases r with _ | r'
    · simp [Nat.mod_lt k he]
    · simp only [List.length_cons] at hr
      simpa using ih hprod (r := r') (by omega)

/-- Mixed-radix decomposition: `layout_left` maps the digits of `k` to `k`. -/
theorem dot_digits (es : List Nat) {k : Nat} (hk : k < es.prod) :
    dot (digits es k) (leftStrides es) = k := by
  induction es generalizing k with
  | nil => simp at hk; subst hk; rfl
  | cons e es' ih =>
    have he : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · subst h; simp at hk
      · exact h
    have hprod : k / e < es'.prod := (Nat.div_lt_iff_lt_mul he).mpr (by rw [Nat.mul_comm, ← List.prod_cons]; exact hk)
    simp only [digits_cons, leftStrides_cons, dot_cons, dot_map_mul, ih hprod]
    rw [Nat.mul_one]
    exact Nat.mod_add_div k e

/-- `dot` of appended singletons. -/
theorem dot_append_singleton (i s : List Nat) (a b : Nat) (h : i.length = s.length) :
    dot (i ++ [a]) (s ++ [b]) = dot i s + a * b := by
  induction i generalizing s with
  | nil => cases s with
    | nil => simp
    | cons c t => simp at h
  | cons x i' ih => cases s with
    | nil => simp at h
    | cons y s' =>
      simp only [List.cons_append, dot_cons, List.length_cons] at h ⊢
      rw [ih s' (by omega)]
      omega

/-- Reversing both operands leaves the dot product unchanged. -/
theorem dot_reverse (i s : List Nat) (h : i.length = s.length) :
    dot i.reverse s.reverse = dot i s := by
  induction i generalizing s with
  | nil => cases s with
    | nil => rfl
    | cons c t => simp at h
  | cons a i' ih => cases s with
    | nil => simp at h
    | cons b s' =>
      simp only [List.reverse_cons, List.length_cons] at h ⊢
      rw [dot_append_singleton _ _ _ _ (by simp; omega), dot_cons, ih s' (by omega)]
      omega

/-- Appending one extent to the list appends the running product to the
left-layout strides. -/
theorem leftStrides_append_singleton (l : List Nat) (e : Nat) :
    leftStrides (l ++ [e]) = leftStrides l ++ [l.prod] := by
  induction l with
  | nil => simp [leftStrides]
  | cons x t ih =>
    simp only [List.cons_append, leftStrides_cons, ih, List.map_append, List.map_cons, List.map_nil,
      List.prod_cons]
    rw [Nat.mul_comm]

/-- Looking up a reversed list from the front. -/
theorem getElem!_reverse {i : List Nat} {k : Nat} (hk : k < i.length) :
    i.reverse[k]! = i[i.length - 1 - k]! := by
  rw [getElem!_eq_getElem (by rw [List.length_reverse]; exact hk)]
  rw [getElem!_eq_getElem (by omega)]
  exact List.getElem_reverse (by rw [List.length_reverse]; exact hk)

theorem extents_length (e : Extents) : e.extents.length = e.rank := by simp [Extents.extents, Extents.ranks]

/-- Looking up the reversed extents from the front gives the mirrored extent. -/
theorem reverse_extents_get (e : Extents) {k : Nat} (hk : k < e.extents.length) :
    e.extents.reverse[k]! = e.extent (e.extents.length - 1 - k) := by
  rw [getElem!_eq_getElem (by rw [List.length_reverse]; exact hk),
    List.getElem_reverse (l := e.extents) (i := k) (h := by rw [List.length_reverse]; exact hk)]
  rw [← getElem!_eq_getElem (by omega)]
  exact extents_get e (by rw [← extents_length e]; omega)

/-- A reversed index pack stays within the reversed extents. -/
theorem reverse_bound (e : Extents) {i : List Nat} (h : e.IsIndexIn i) {k : Nat} (hk : k < e.extents.length) :
    i.reverse[k]! < e.extents.reverse[k]! := by
  have hl := extents_length e
  have hkr : k < i.length := by rw [h.1, ← hl]; exact hk
  rw [getElem!_reverse (i := i) (k := k) hkr, getElem!_reverse (i := e.extents) (k := k) hk]
  rw [extents_get e (by rw [hl]; omega)]
  have hb := h.2 (e.extents.length - 1 - k) (by rw [hl]; omega)
  rw [h.1, ← hl]
  exact hb

/-- `layout_right::mapping` reads an index pack back to front. -/
theorem dot_rightStrides (es : List Nat) {i : List Nat} (h : i.length = es.length) :
    dot i (rightStrides es) = dot i.reverse (leftStrides es.reverse) := by
  induction es generalizing i with
  | nil => cases i with
    | nil => rfl
    | cons a i' => simp at h
  | cons e es' ih => cases i with
    | nil => simp at h
    | cons a i' =>
      simp only [List.length_cons] at h
      simp only [List.reverse_cons]
      rw [leftStrides_append_singleton, List.prod_reverse, rightStrides_cons, dot_cons,
        ih (by omega),
        dot_append_singleton _ _ _ _ (by simp; omega)]
      omega

theorem foldr_max_lt {l : List Nat} {n : Nat} (h : ∀ x ∈ l, x < n) (hn : 0 < n) : l.foldr max 0 < n := by
  induction l with
  | nil => simpa using hn
  | cons a l ih =>
    simp only [List.foldr_cons]
    have h1 := h a (List.mem_cons_self)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

/-- Offsets produced by `layout_left` are below the product of the extents. -/
theorem layoutLeft_call_lt (e : Extents) {i : List Nat} (h : e.IsIndexIn i) :
    (layoutLeftMapping e).call i < e.size := by
  have hl := extents_length e
  rw [LayoutMapping.call, ← leftStrides_extents]
  refine dot_leftStrides_lt e.extents (by rw [hl]; exact h.1) (fun k hk => ?_)
  rw [extents_get e (by rw [← hl]; exact hk)]
  exact h.2 k (by rw [← hl]; exact hk)

/-- The offsets produced by `layout_left` over the index space are all below
`size()`, hence so is their maximum. -/
theorem layoutLeft_maxCall_lt (e : Extents) (h0 : 0 < e.size) :
    (layoutLeftMapping e).maxCall < e.size :=
  foldr_max_lt (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact layoutLeft_call_lt e (mem_indexSpace.mp hi)) h0

/-- `layout_left::mapping` meets the layout mapping requirements
([mdspan.layout.reqmts]): it is unique, exhaustive and strided, as it reports. -/
theorem layoutLeft_reqmts (e : Extents) :
    (layoutLeftMapping e).MeetsLayoutMappingReqs ((layoutLeftMapping e).obs) := by
  have hl := extents_length e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ i j hi hj heq
    simp only [LayoutMapping.call, ← leftStrides_extents] at heq
    exact dot_leftStrides_inj e.extents (by rw [hl]; exact hi.1) (by rw [hl]; exact hj.1)
      (fun k hk => by rw [extents_get e (by rw [← hl]; exact hk)]; exact hi.2 k (by show k < e.rank; rw [← hl]; exact hk))
      (fun k hk => by rw [extents_get e (by rw [← hl]; exact hk)]; exact hj.2 k (by show k < e.rank; rw [← hl]; exact hk)) heq
  · intro _ k hk
    have hk' : k < e.size := by
      unfold LayoutMapping.requiredSpanSize at hk
      by_cases h0 : e.size = 0
      · have h0' : (layoutLeftMapping e).ext.size = 0 := h0
        rw [h0'] at hk; simp at hk
      · have := layoutLeft_maxCall_lt e (Nat.pos_of_ne_zero h0)
        rw [LayoutMapping.maxCall] at this
        simp only [show (layoutLeftMapping e).ext.size ≠ 0 from h0, ite_false] at hk
        omega
    refine ⟨digits e.extents k, ⟨?_, ?_⟩, ?_⟩
    · rw [digits_length]; exact hl
    · intro r hr
      have hr' : r < e.extents.length := by rw [hl]; exact hr
      show (digits e.extents k)[r]! < e.extent r
      rw [← extents_get e (by rw [← hl]; exact hr')]
      exact digits_lt e.extents hk' hr'
    · rw [LayoutMapping.call, ← leftStrides_extents]
      exact dot_digits e.extents hk'
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _ r hr i hi _
    rw [call_addUnit _ (by rw [← leftStrides_extents e, leftStrides_length]; exact hl) hi.1 r]; simp [stride]
  · rw [← leftStrides_extents e, leftStrides_length]
    exact hl

/-- The digits of `k` with respect to the reversed extents, read back to front,
stay within the extents. -/
theorem digits_reverse_lt (e : Extents) {k : Nat} (hk : k < e.size) {r : Nat} (hr : r < e.rank) :
    (digits e.extents.reverse k).reverse[r]! < e.extent r := by
  have hl := extents_length e
  have hr2 : r < e.extents.length := by rw [hl]; exact hr
  have hk' : k < e.extents.reverse.prod := by rw [List.prod_reverse]; exact hk
  have hr' : e.extents.length - 1 - r < e.extents.reverse.length := by
    rw [List.length_reverse]; omega
  have h : (digits e.extents.reverse k)[e.extents.length - 1 - r]! <
      e.extents.reverse[e.extents.length - 1 - r]! := digits_lt e.extents.reverse hk' hr'
  rw [reverse_extents_get e (by omega)] at h
  rw [show e.extents.length - 1 - (e.extents.length - 1 - r) = r from by omega] at h
  rw [getElem!_reverse (i := digits e.extents.reverse k) (k := r)
    (by rw [digits_length, List.length_reverse, hl]; exact hr), digits_length, List.length_reverse]
  exact h

/-- Offsets produced by `layout_right` are below the product of the extents. -/
theorem layoutRight_call_lt (e : Extents) {i : List Nat} (h : e.IsIndexIn i) :
    (layoutRightMapping e).call i < e.size := by
  have hl := extents_length e
  rw [LayoutMapping.call, ← rightStrides_extents, dot_rightStrides _ (by rw [hl]; exact h.1),
    show e.size = e.extents.reverse.prod from (List.prod_reverse e.extents).symm]
  refine dot_leftStrides_lt _ (by simp only [List.length_reverse]; exact h.1.trans hl.symm)
    (fun k hk => reverse_bound e h (by rw [← List.length_reverse]; exact hk))

/-- The offsets produced by `layout_right` over the index space are all below
`size()`, hence so is their maximum. -/
theorem layoutRight_maxCall_lt (e : Extents) (h0 : 0 < e.size) :
    (layoutRightMapping e).maxCall < e.size :=
  foldr_max_lt (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact layoutRight_call_lt e (mem_indexSpace.mp hi)) h0

/-- `layout_right::mapping` meets the layout mapping requirements
([mdspan.layout.reqmts]): it is unique, exhaustive and strided, as it reports. -/
theorem layoutRight_reqmts (e : Extents) :
    (layoutRightMapping e).MeetsLayoutMappingReqs ((layoutRightMapping e).obs) := by
  have hl := extents_length e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ i j hi hj heq
    simp only [LayoutMapping.call, ← rightStrides_extents] at heq
    rw [dot_rightStrides (es := e.extents) (i := i) (hi.1.trans hl.symm),
      dot_rightStrides (es := e.extents) (i := j) (hj.1.trans hl.symm)] at heq
    have h := dot_leftStrides_inj e.extents.reverse (by simp only [List.length_reverse]; exact hi.1.trans hl.symm)
      (by simp only [List.length_reverse]; exact hj.1.trans hl.symm)
      (fun k hk => reverse_bound e hi (by rw [← List.length_reverse]; exact hk))
      (fun k hk => reverse_bound e hj (by rw [← List.length_reverse]; exact hk)) heq
    rw [← List.reverse_reverse i, ← List.reverse_reverse j, h]
  · intro _ k hk
    have hk' : k < e.size := by
      unfold LayoutMapping.requiredSpanSize at hk
      by_cases h0 : e.size = 0
      · have h0' : (layoutRightMapping e).ext.size = 0 := h0
        rw [h0'] at hk; simp at hk
      · have := layoutRight_maxCall_lt e (Nat.pos_of_ne_zero h0)
        rw [LayoutMapping.maxCall] at this
        simp only [show (layoutRightMapping e).ext.size ≠ 0 from h0, ite_false] at hk
        omega
    refine ⟨(digits e.extents.reverse k).reverse, ⟨?_, ?_⟩, ?_⟩
    · rw [List.length_reverse, digits_length, List.length_reverse, hl]; rfl
    · intro r hr
      show (digits e.extents.reverse k).reverse[r]! < e.extent r
      exact digits_reverse_lt e hk' hr
    · rw [LayoutMapping.call, ← rightStrides_extents,
        dot_rightStrides _ (by rw [List.length_reverse, digits_length, List.length_reverse, hl]),
        List.reverse_reverse]
      exact dot_digits _ (by rw [List.prod_reverse]; exact hk')
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl
  · intro _ r hr i hi _
    rw [call_addUnit _ (by rw [← rightStrides_extents e, rightStrides_length]; exact hl) hi.1 r]; simp [stride]
  · rw [← rightStrides_extents e, rightStrides_length]
    exact hl

end LayoutMapping
