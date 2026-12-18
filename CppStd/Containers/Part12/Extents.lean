import CppStd.Core

/-!
# Local model of `extents` ([mdspan.extents]) and multidimensional indices ([mdspan.overview])

The owning subclauses are formalized by another unit. This file gives the
minimal vocabulary that `[mdspan.mdspan]`, `[mdspan.sub]` and `[mdspan.copy]`
need: a specialization of `extents<IndexType, Extents...>` is modeled by its
list of static extents (`none` for `dynamic_extent`) and the values of its
dynamic extents. Index values are modeled by `Nat` (nonnegative); the
representability of a value in a signed or unsigned integer type is modeled by
`IntegerType`.
-/

namespace CppStd.Containers.Part12

/-- `dynamic_extent` ([mdspan.extents]): the constant denoting a dynamic
extent. -/
def dynamic_extent : Option StaticExtent := none

/-- A static extent: `some n` for a static extent `n`, `dynamic_extent`
otherwise. -/
abbrev StaticExtent := Option Nat

/-- A specialization of `extents<IndexType, Extents...>` ([mdspan.extents]): the
static extents in rank order, and the values of the dynamic extents in rank
order. -/
structure Extents where
  /-- `Extents...`: the static extents. -/
  static : List StaticExtent := []
  /-- Values of the dynamic extents, in increasing rank order. -/
  dynamic : List Nat := []
  deriving Repr, DecidableEq, Inhabited

namespace Extents

/-- [mdspan.extents] `rank()`: number of extents. -/
def rank (e : Extents) : Nat := e.static.length

/-- The rank indices of `e`. -/
def ranks (e : Extents) : List Nat := List.range e.rank

/-- `rank_dynamic()`: number of extents that are `dynamic_extent`. -/
def rankDynamic (e : Extents) : Nat := (e.static.filter (·.isNone)).length

/-- A well-formed extents object has exactly `rank_dynamic()` dynamic values. -/
def Valid (e : Extents) : Prop := e.dynamic.length = e.rankDynamic

/-- `static_extent(r)` ([mdspan.extents]). -/
def staticExtent (e : Extents) (r : Nat) : StaticExtent :=
  match e.static[r]? with
  | some s => s
  | none => none

/-- Number of dynamic extents before rank `r` (the position of `extent(r)` in
`dynamic`, if `r` is dynamic). -/
def dynIndex (e : Extents) (r : Nat) : Nat := ((e.static.take r).filter (·.isNone)).length

/-- `extent(r)` ([mdspan.extents]): the `r`th extent, static or dynamic. -/
def extent (e : Extents) (r : Nat) : Nat :=
  match e.static[r]? with
  | some (some n) => n
  | _ => e.dynamic[e.dynIndex r]?.getD 0

/-- The list of all extents `extent(0), …, extent(rank()-1)`. -/
def extents (e : Extents) : List Nat := e.ranks.map e.extent

/-- The size of the multidimensional index space: the product of all extents. -/
def size (e : Extents) : Nat := e.extents.prod

/-- `dextents<IndexType, R>`: `R` dynamic extents. -/
def dextents (R : Nat) : Extents := ⟨List.replicate R dynamic_extent, []⟩

/-- Build extents from static extents and dynamic values. -/
def ofLists (st : List StaticExtent) (ds : List Nat) : Extents := ⟨st, ds⟩

@[simp] theorem rank_mk (st : List StaticExtent) (ds : List Nat) : (ofLists st ds).rank = st.length := rfl
@[simp] theorem rankDynamic_mk (st : List StaticExtent) (ds : List Nat) :
    (ofLists st ds).rankDynamic = (st.filter (·.isNone)).length := rfl

/-- `l[i]!` is `l[i]` when `i` is in range. -/
@[simp] theorem getElem!_eq_getElem {l : List Nat} {i : Nat} (h : i < l.length) : l[i]! = l[i] := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- `l[i]!` is `0` when `i` is out of range. -/
@[simp] theorem getElem!_default {l : List Nat} {i : Nat} (h : ¬ i < l.length) : l[i]! = 0 := by
  simp only [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_eq_none_iff.mpr (by simpa using h)]
  rfl

theorem static_length {e : Extents} : e.static.length = e.rank := rfl

/-- If `e` is valid and `r` is a dynamic extent, the `dynIndex r`-th dynamic
value exists. -/
theorem dynIndex_lt (e : Extents) (r : Nat) (h : e.Valid) (hr : r < e.rank)
    (hd : e.static[r]? = dynamic_extent) : e.dynIndex r < e.dynamic.length := by
  have hsub : List.Sublist (e.static.take (r + 1)) e.static := List.take_sublist (r + 1) e.static
  have hle := (hsub.filter (·.isNone)).length_le
  have hlen : (e.static.filter (·.isNone)).length = e.dynamic.length := h.symm
  have htake : e.static.take (r + 1) = (e.static.take r) ++ [e.static[r]!] := by
    rw [List.take_succ_eq_append_getElem (by exact hr)]
    congr 1
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by exact hr)]
    simp
  have hfilter : ((e.static.take (r + 1)).filter (·.isNone)).length
      = ((e.static.take r).filter (·.isNone)).length + 1 := by
    rw [htake, List.filter_append, List.getElem!_eq_getElem?_getD, hd]
    simp [dynamic_extent]
    rfl
  unfold dynIndex
  omega

/-- If `e` is valid, `extent(r)` for a dynamic extent `r` is the `dynIndex r`-th
dynamic value. -/
theorem extent_dynamic (e : Extents) (r : Nat) (h : e.Valid) (hr : r < e.rank)
    (hd : e.static[r]? = dynamic_extent) : e.extent r = e.dynamic[e.dynIndex r]! := by
  unfold extent
  split
  case _ heq => rw [hd] at heq; simp_all [dynamic_extent]
  case _ =>
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (dynIndex_lt e r h hr hd)]
    rfl

/-- A pack of index values `i` is a multidimensional index in `e`
([mdspan.overview]) if it has `rank()` elements and each is in the interval
`[0, extent(k))`. -/
def IsIndexIn (e : Extents) (i : List Nat) : Prop :=
  i.length = e.rank ∧ ∀ k, k < e.rank → i[k]! < e.extent k

theorem isIndexIn_length {e : Extents} {i : List Nat} (h : e.IsIndexIn i) : i.length = e.rank := h.1

/-- For `r` in range, `extents()[r]` is `extent(r)`. -/
theorem extents_get (e : Extents) {k : Nat} (hk : k < e.rank) : e.extents[k]! = e.extent k := by
  have hl : e.extents.length = e.rank := by simp [extents, ranks]
  rw [getElem!_eq_getElem (by rw [hl]; exact hk)]
  simp only [extents, List.getElem_map, ranks, List.getElem_range]

/-- `extents_type(ds...)`: an `extents` object with the static extents of `e`
and the dynamic extent values `ds`; valid when `ds` has `rank_dynamic()`
elements ([mdspan.extents.cons]). -/
def setDynamic (e : Extents) (ds : List Nat) : Extents := ⟨e.static, ds⟩

@[simp] theorem setDynamic_rank (e : Extents) (ds : List Nat) : (setDynamic e ds).rank = e.rank := rfl

@[simp] theorem setDynamic_rankDynamic (e : Extents) (ds : List Nat) :
    (setDynamic e ds).rankDynamic = e.rankDynamic := rankDynamic_mk _ _

theorem setDynamic_valid (e : Extents) (ds : List Nat) (h : ds.length = e.rankDynamic) :
    (setDynamic e ds).Valid := by
  exact h

/-- Get an element of a multidimensional index. -/
theorem index_get {e : Extents} {i : List Nat} (h : e.IsIndexIn i) {k : Nat} (hk : k < e.rank) :
    i[k]! < e.extent k := h.2 k hk

/-- Every element of a multidimensional index is determined by its position. -/
theorem index_eq_get {e : Extents} {i : List Nat} (h : e.IsIndexIn i) :
    i = (e.ranks.map fun k => i[k]!) := by
  have hr : e.ranks = List.range i.length := by rw [h.1]; rfl
  rw [hr]
  refine List.ext_getElem (by simp) (fun j hj₁ hj₂ => ?_)
  have hj₂' : j < (List.range i.length).length := by simpa using hj₂
  simp only [List.getElem_map, List.getElem_range hj₂', getElem!_eq_getElem hj₁]

/-- Add a unit vector at rank `r` to a multidimensional index (`i + d_r` of
[mdspan.layout.general]). -/
def addUnit (i : List Nat) (r : Nat) : List Nat :=
  i.mapIdx fun k x => if k = r then x + 1 else x

@[simp] theorem addUnit_length (i : List Nat) (r : Nat) : (addUnit i r).length = i.length := by
  simp [addUnit]

/-- The `r`th element of `i + d_r` is `i_r + 1`; the others are unchanged. -/
@[simp] theorem addUnit_get (i : List Nat) (r k : Nat) (hk : k < i.length) :
    (addUnit i r)[k]! = if k = r then i[k]! + 1 else i[k]! := by
  show (i.mapIdx (fun k x => if k = r then x + 1 else x))[k]! = _
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (i := k) (h := by rw [List.length_mapIdx]; exact hk),
    List.getElem_mapIdx, getElem!_eq_getElem hk]
  simp

/-- `fwd-prod-of-extents(i)` ([mdspan.extents]): the product of `extent(k)` for
all `k` in `[0, i)`. -/
def fwdProd (e : Extents) (i : Nat) : Nat := (e.extents.take i).prod

/-- `rev-prod-of-extents(i)` ([mdspan.extents]): the product of `extent(k)` for
all `k` in `[i+1, rank())`. -/
def revProd (e : Extents) (i : Nat) : Nat := (e.extents.drop (i + 1)).prod

@[simp] theorem fwdProd_zero (e : Extents) : e.fwdProd 0 = 1 := rfl
@[simp] theorem fwdProd_rank (e : Extents) : e.fwdProd e.rank = e.size := by
  have h : e.extents.length = e.rank := by simp [extents, ranks]
  simp only [fwdProd, size]
  rw [List.take_of_length_le (l := e.extents) (i := e.rank) (by simp [h])]

/-- The multidimensional index space of `e`, in lexicographic order: all
multidimensional indices of the first `r` ranks. -/
def indicesUpTo (e : Extents) : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 => (e.indicesUpTo r).flatMap fun i => (List.range (e.extent r)).map (fun n => i ++ [n])

theorem indicesUpTo_succ (e : Extents) (r : Nat) :
    e.indicesUpTo (r + 1) = (e.indicesUpTo r).flatMap fun i => (List.range (e.extent r)).map (fun n => i ++ [n]) := rfl

/-- Every multidimensional index of `e`. -/
def indexSpace (e : Extents) : List (List Nat) := e.indicesUpTo e.rank

theorem mem_indicesUpTo {e : Extents} {r : Nat} {i : List Nat} :
    i ∈ e.indicesUpTo r ↔ i.length = r ∧ ∀ k, k < r → i[k]! < e.extent k := by
  induction r generalizing i with
  | zero =>
    simp only [indicesUpTo, List.mem_singleton]
    constructor
    · intro h; subst h; exact ⟨rfl, by simp⟩
    · intro h; have : i = [] := List.eq_nil_of_length_eq_zero h.1; subst this; rfl
  | succ r ih =>
    simp only [indicesUpTo_succ, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨i', hi', n, hn, rfl⟩
      have h := (ih.mp hi')
      refine ⟨by simp [h.1], fun k hk => ?_⟩
      have hle : k ≤ r := Nat.lt_succ_iff.mp hk
      by_cases hkr : k = r
      · subst hkr
        have hle' : i'.length ≤ k := by rw [h.1]; exact Nat.le_refl k
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (l₁ := i') (l₂ := [n]) hle', h.1]
        simpa using (List.mem_range.mp hn)
      · have hlt : k < i'.length := by rw [h.1]; exact Nat.lt_of_le_of_ne hle hkr
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (l₁ := i') (l₂ := [n]) hlt,
          List.getElem?_eq_getElem hlt]
        have hv := h.2 k (Nat.lt_of_le_of_ne hle hkr)
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hv
        exact hv
    · rintro ⟨hlen, hb⟩
      have hlen' : r < i.length := by omega
      have hdrop : i.drop r = [i[r]!] := by
        rw [List.drop_eq_getElem_cons hlen']
        congr 1
        · exact (getElem!_eq_getElem hlen').symm
        · exact List.drop_eq_nil_of_le (by rw [hlen]; exact Nat.le_refl _)
      refine ⟨i.take r, ih.mpr ⟨by simp [hlen], fun k hk => ?_⟩, i[r]!, ?_,
        by rw [← hdrop]; exact List.take_append_drop r i⟩
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (i := k) (j := r) hk,
          List.getElem?_eq_getElem (by rw [hlen]; omega)]
        have hv := hb k (Nat.lt_succ_of_lt hk)
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega)] at hv
        exact hv
      · rw [List.mem_range]
        exact hb r (by omega)

/-- The sum of `n` copies of `a`. -/
theorem sum_replicate {n a : Nat} : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih => simp

theorem length_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih, List.sum_cons]

theorem length_indicesUpTo (e : Extents) (r : Nat) (hr : r ≤ e.rank) :
    (e.indicesUpTo r).length = e.fwdProd r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have ih := ih (Nat.le_of_succ_le hr)
    have hr' : r < e.rank := Nat.lt_of_succ_le hr
    simp only [indicesUpTo_succ, length_flatMap]
    have hrep_sum : (e.indicesUpTo r).map (fun x => e.extent r)
        = List.replicate (e.indicesUpTo r).length (e.extent r) := List.map_const'
    have h1 : (e.indicesUpTo r).map (fun i => ((List.range (e.extent r)).map (fun n => i ++ [n])).length)
        = (e.indicesUpTo r).map (fun x => e.extent r) := by
      apply List.map_congr_left; intro; simp
    rw [h1, List.map_const', sum_replicate, ih]
    have h2 : e.fwdProd (r + 1) = e.fwdProd r * e.extent r := by
      have hlen : e.extents.length = e.rank := by simp [extents, ranks]
      simp only [fwdProd, List.take_succ_eq_append_getElem (l := e.extents) (by rw [hlen]; exact hr'),
        List.prod_append]
      simp [extents, ranks]
    rw [h2]

/-- `(List.range l.length).map (l[·]!)` is `l`. -/
theorem map_range_get (l : List Nat) : (List.range l.length).map (fun k => l[k]!) = l := by
  refine List.ext_getElem? (fun j => ?_)
  by_cases hj : j < l.length
  · rw [List.getElem?_eq_getElem hj, List.getElem?_map, List.getElem?_range (by simpa using hj), Option.map_some, getElem!_eq_getElem hj]
  · have h2 : ¬ (j < List.length ((List.range l.length).map (fun k => l[k]!))) := by
      have : (List.map (fun k => l[k]!) (List.range l.length)).length = l.length := by simp
      omega
    rw [List.getElem?_eq_none_iff.mpr (by simpa using hj), List.getElem?_eq_none_iff.mpr (by simpa using h2)]
theorem take_eq (l : List Nat) (i : Nat) (h : i ≤ l.length) : l.take i = (List.range i).map (fun k => l[k]!) := by
  refine List.ext_getElem? (fun j => ?_)
  by_cases hj : j < i
  · have hjl : j < l.length := by omega
    rw [List.getElem?_take_of_lt hj, List.getElem?_eq_getElem hjl, List.getElem?_map, List.getElem?_range (by simpa using hj), Option.map_some, getElem!_eq_getElem hjl]
  · have h1 : ¬ j < (l.take i).length := fun hh => hj (Nat.lt_of_lt_of_le hh (List.length_take_le i l))
    have h2 : ¬ (j < List.length ((List.range i).map (fun k => l[k]!))) := by
      have : (List.map (fun k => l[k]!) (List.range i)).length = i := by simp
      omega
    rw [List.getElem?_eq_none_iff.mpr (by simpa using h1), List.getElem?_eq_none_iff.mpr (by simpa using h2)]
/-- [mdspan.extents] `fwd-prod-of-extents`: the product of `extent(k)` for
`k < i`. -/
theorem fwdProd_eq (e : Extents) (i : Nat) (hi : i ≤ e.rank) : e.fwdProd i = ((List.range i).map e.extent).prod := by
  simp only [fwdProd]
  have hlen : e.extents.length = e.rank := by simp [extents, ranks]
  rw [take_eq _ i (by rw [hlen]; omega)]
  congr 1
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range] at hk
  rw [getElem!_eq_getElem (l := e.extents) (i := k) (by omega)]
  simp [extents, ranks]

theorem length_indexSpace (e : Extents) : (e.indexSpace).length = e.size := by
  rw [indexSpace, length_indicesUpTo e e.rank (Nat.le_refl _), fwdProd_rank]

theorem mem_indexSpace {e : Extents} {i : List Nat} : i ∈ e.indexSpace ↔ e.IsIndexIn i := by
  rw [indexSpace, mem_indicesUpTo]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => by have := h2 k hk; simpa using this⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => index_get ⟨h1, h2⟩ hk⟩

/-- The multidimensional index space is empty iff the size is zero. -/
theorem indexSpace_eq_nil_iff (e : Extents) : e.indexSpace = [] ↔ e.size = 0 := by
  constructor
  · intro h; have := length_indexSpace e; rw [h] at this; simp at this; exact this.symm
  · intro h; have := length_indexSpace e; rw [h] at this; simp at this; exact this

end Extents

/-! ## Integer types and representability -/

/-- A signed or unsigned integer type `IndexType`, modeled by its width. -/
structure IntegerType where
  /-- Number of bits. -/
  bits : Nat
  /-- Whether the type is signed. -/
  signed : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `size_t`: unsigned, `sizeof(size_t)` bits; the implementation's choice is a
parameter. -/
def size_t (impl : Implementation) : IntegerType := ⟨impl.width .unsignedLong, false⟩

namespace IntegerType

/-- `numeric_limits<IndexType>::max()`: the largest representable value. -/
def max (t : IntegerType) : Nat := if t.signed then 2 ^ (t.bits - 1) - 1 else 2 ^ t.bits

/-- `v` is representable as a value of type `IndexType` ([basic.fundamental]). -/
def Representable (t : IntegerType) (v : Nat) : Prop := v ≤ t.max

/-- `extents<IndexType>::index-cast(i)` ([mdspan.extents]): an integral value
other than `bool` is returned unchanged; the model identifies all integral
types with `Nat`, so `index-cast` is the identity. -/
def indexCast (_t : IntegerType) (v : Nat) : Nat := v

end IntegerType

end CppStd.Containers.Part12
