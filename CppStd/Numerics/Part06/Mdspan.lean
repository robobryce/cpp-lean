import CppStd.Core

/-!
# Local vocabulary for [linalg]: `mdspan`, extents, layouts and accessors

The algorithms and classes of [linalg] are generic over `mdspan<ElementType,
Extents, Layout, Accessor>` ([mdspan.overview]) and over `std::extents`
([mdspan.extents]). Neither clause is part of `CppStd.Core`, so this file gives
the minimal local model that the rest of the unit builds on:

* `Extents`: the static and runtime extents of one `extents` object;
* `LayoutMapping`: a `Layout::mapping<Extents>` reduced to the members named in
  [mdspan.layout.policy.reqmts];
* `Accessor` and `Mdspan`: an accessor policy and an `mdspan` as a triple of
  data handle, mapping and accessor ([mdspan.accessor.reqmts], [mdspan.overview]);
* `Store` and `View`: the abstract state used by the in-place algorithms of
  [linalg.algs.blas1]: a store of elements and `mdspan` arguments viewed as
  (mapping, offset) pairs into it.

Everything here is owned by the cited subclauses; the docstrings say which.
-/

namespace CppStd.Numerics.Part06

/-! ### Small list lemmas (proved here; no Mathlib) -/

/-- Total indexing: element `i`, or `0` if out of range. -/
def nth (l : List Nat) (i : Nat) : Nat :=
  match l[i]? with
  | some x => x
  | none => 0

theorem List.find?_eq_nil_iff {α : Type} (p : α → Bool) (l : List α) :
    l.find? p = none ↔ ∀ a ∈ l, p a = false := by
  induction l with
  | nil => simp [List.find?_nil]
  | cons x l ih =>
    cases hpx : p x with
    | true =>
      have h1 : (x :: l).find? p = some x := by simp [hpx]
      rw [h1]
      constructor
      · intro h; exact (Option.some_ne_none x h).elim
      · intro h
        have hx := h x List.mem_cons_self
        rw [hpx] at hx
        exact absurd hx (by decide)
    | false =>
      have h1 : (x :: l).find? p = l.find? p := by simp [hpx]
      rw [h1, ih]
      constructor
      · intro h a ha
        cases ha with
        | head => exact hpx
        | tail _ ha => exact h a ha
      · intro h a ha
        exact h a (List.mem_cons_of_mem _ ha)

theorem List.getElem?_eq_none_iff {α : Type} (l : List α) (i : Nat) :
    l[i]? = none ↔ l.length ≤ i := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i

theorem List.getElem?_eq_some_iff_get {α : Type} (l : List α) (i : Nat) (a : α) :
    l[i]? = some a ↔ ∃ h : i < l.length, l[i] = a := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem?_cons_succ, ih]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨Nat.succ_lt_succ_iff.2 h, rfl⟩
      · rintro ⟨h, rfl⟩; exact ⟨Nat.succ_lt_succ_iff.1 h, rfl⟩

theorem List.mem_of_getElem {α : Type} {l : List α} {i : Nat} (h : i < l.length) : l[i] ∈ l := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons x l ih =>
    cases i with
    | zero => exact List.mem_cons_self ..
    | succ i => exact List.mem_cons_of_mem _ (ih (Nat.succ_lt_succ_iff.1 h))

theorem List.mem_flatMap_iff {α β : Type} (f : α → List β) (l : List α) (y : β) :
    y ∈ l.flatMap f ↔ ∃ x ∈ l, y ∈ f x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.mem_append, ih]
    constructor
    · rintro (h | ⟨x, hx, hy⟩)
      · exact ⟨x, List.mem_cons_self .., h⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, hy⟩
    · rintro ⟨z, hz, hy⟩
      cases hz with
      | head => exact Or.inl hy
      | tail _ hz => exact Or.inr ⟨z, hz, hy⟩

/-- The cartesian product of a list of lists: one list per choice of one
element from each. `cartesian [] = [[]]`. -/
def cartesian : List (List Nat) → List (List Nat)
  | [] => [[]]
  | l :: ls => (cartesian ls).flatMap (fun t => l.map (fun x => x :: t))

theorem mem_cartesian_cons_iff (l : List Nat) (ls : List (List Nat)) (idx : List Nat) :
    idx ∈ cartesian (l :: ls) ↔ ∃ x t, idx = x :: t ∧ x ∈ l ∧ t ∈ cartesian ls := by
  simp only [cartesian, List.mem_flatMap_iff]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨x, hxl, hxt⟩ := List.mem_map.1 hx
    exact ⟨x, t, hxt.symm, hxl, ht⟩
  · rintro ⟨x, t, rfl, hx, ht⟩
    exact ⟨t, ht, List.mem_map.2 ⟨x, hx, rfl⟩⟩

theorem mem_cartesian_iff (ls : List (List Nat)) (idx : List Nat) :
    idx ∈ cartesian ls ↔ idx.length = ls.length ∧ ∀ r (h : r < ls.length), nth idx r ∈ ls[r] := by
  induction ls generalizing idx with
  | nil =>
    cases idx with
    | nil => exact ⟨fun _ => ⟨rfl, fun r hr => absurd hr (Nat.not_lt_zero _)⟩, fun _ => by simp [cartesian]⟩
    | cons _ _ => simp [cartesian]
  | cons l ls ih =>
    rw [mem_cartesian_cons_iff]
    constructor
    · rintro ⟨x, t, rfl, hx, ht⟩
      obtain ⟨hlen, hrm⟩ := (ih t).1 ht
      refine ⟨by simp [hlen], fun r hr => ?_⟩
      cases r with
      | zero => simpa [nth] using hx
      | succ r => exact hrm r (Nat.succ_lt_succ_iff.1 hr)
    · rintro ⟨hlen, hrm⟩
      cases idx with
      | nil => exact absurd hlen (by simp)
      | cons x t =>
        refine ⟨x, t, rfl, ?_, (ih t).2 ⟨by simpa using hlen, fun r hr => ?_⟩⟩
        · simpa [nth] using hrm 0 (Nat.succ_pos _)
        · simpa [nth] using hrm (r + 1) (Nat.succ_lt_succ_iff.2 hr)

/-! ### [mdspan.extents]: extents -/

/-- One extent of an `extents<IndexType, Exts...>` object ([mdspan.extents]):
either a static extent `E` (with `static_extent(r) == E`) or `dynamic_extent`
with a runtime value supplied at construction. -/
inductive Extent where
  /-- A static extent: `static_extent(r)` is `some n`. -/
  | static (n : Nat)
  /-- `dynamic_extent`: the runtime value is given to the constructor. -/
  | dynamic (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The runtime value `extent(r)` of an extent. -/
def Extent.value : Extent → Nat
  | .static n => n
  | .dynamic n => n

/-- `static_extent(r)`; `none` is `dynamic_extent`. -/
def Extent.staticValue : Extent → Option Nat
  | .static n => some n
  | .dynamic _ => none

def Extent.isDynamic : Extent → Bool
  | .dynamic _ => true
  | .static _ => false

/-- `extents<IndexType, Exts...>` ([mdspan.extents]): one extent per rank.
Every value of this type is a specialization of `std::extents`. -/
abbrev Extents := List Extent

/-- `dynamic_extent` ([mdspan.extents]). -/
def dynamicExtent : Option Nat := none

namespace Extents

/-- `Extents::rank()`. -/
def rank (e : Extents) : Nat := e.length

/-- `Extents::extent(r)`. -/
def extent (e : Extents) (r : Nat) : Nat :=
  match e[r]? with
  | some x => x.value
  | none => 0

/-- `Extents::static_extent(r)`. -/
def staticExtent (e : Extents) (r : Nat) : Option Nat :=
  match e[r]? with
  | some x => x.staticValue
  | none => none

/-- `Extents::rank_dynamic()`: the number of dynamic extents. -/
def rankDynamic (e : Extents) : Nat := (e.filter Extent.isDynamic).length

/-- The product of all extents; for rank 2, the number of elements. -/
def product (e : Extents) : Nat := (e.map Extent.value).prod

/-- The multidimensional indices in `e` ([mdspan.overview]): lists of length
`rank()` whose `r`-th entry is in `[0, extent(r))`. -/
def domain (e : Extents) : List (List Nat) := cartesian (e.map (fun x => List.range x.value))

/-- `idx` is a multidimensional index in `e`. -/
def InDomain (e : Extents) (idx : List Nat) : Prop := idx ∈ e.domain

theorem inDomain_iff (e : Extents) (idx : List Nat) :
    e.InDomain idx ↔ idx.length = e.rank ∧ ∀ r (h : r < e.rank), nth idx r < e.extent r := by
  rw [InDomain, domain, mem_cartesian_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa [rank] using h1, fun r hr => ?_⟩
    have hlen : r < (e.map (fun x => List.range x.value)).length := by
      simp only [List.length_map]; simpa [rank] using hr
    have hmem : nth idx r ∈ (e.map (fun x => List.range x.value))[r] := h2 r hlen
    simp only [List.getElem_map] at hmem
    have hlt := List.mem_range.1 hmem
    have hlt' : nth idx r < e.extent r := by
      rw [extent, List.getElem?_eq_getElem (by simpa [rank] using hr)]
      exact hlt
    exact hlt'
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa [rank] using h1, fun r hr => ?_⟩
    have hlt : nth idx r < e.extent r := h2 r (by simpa [rank] using hr)
    have hlen : r < e.length := by simpa [rank] using hr
    have hlt' : nth idx r < (e[r]'hlen).value := by
      have := hlt
      rw [extent, List.getElem?_eq_getElem hlen] at this
      exact this
    have hmem : nth idx r ∈ (e.map (fun x => List.range x.value))[r] := by
      simp only [List.getElem_map]
      exact List.mem_range.2 hlt'
    exact hmem

@[simp] theorem domain_nil : domain [] = [[]] := by decide

@[simp] theorem extent_nil (r : Nat) : extent [] r = 0 := by
  simp [extent]

/-- Swap the extents of rank 0 and rank 1 (used for rank-2 extents). -/
def swap01 (e : Extents) : Extents :=
  match e with
  | [a, b] => [b, a]
  | e => e

@[simp] theorem swap01_swap01 {e : Extents} (h : e.rank = 2) : e.swap01.swap01 = e := by
  match e with
  | [a, b] => rfl
  | [] => exact absurd h (by simp [rank])
  | [_] => exact absurd h (by simp [rank])
  | _ :: _ :: _ :: _ => exact absurd h (by simp [rank])

@[simp] theorem rank_swap01 (e : Extents) : e.swap01.rank = e.rank := by
  cases e with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil => rfl
    | cons b t => cases t with | nil => rfl | cons c u => rfl

/-- Runtime extents are swapped. -/
theorem extent_swap01 {e : Extents} (h : e.rank = 2) (r : Nat) (hr : r < 2) :
    e.swap01.extent r = e.extent (1 - r) := by
  match e with
  | [a, b] =>
    cases r with
    | zero => rfl
    | succ r => cases r with | zero => rfl | succ r => exact absurd hr (by omega)
  | [] => exact absurd h (by simp [rank])
  | [_] => exact absurd h (by simp [rank])
  | _ :: _ :: _ :: _ => exact absurd h (by simp [rank])

/-- Static extents are swapped. -/
theorem staticExtent_swap01 {e : Extents} (h : e.rank = 2) (r : Nat) (hr : r < 2) :
    e.swap01.staticExtent r = e.staticExtent (1 - r) := by
  match e with
  | [a, b] =>
    cases r with
    | zero => rfl
    | succ r => cases r with | zero => rfl | succ r => exact absurd hr (by omega)
  | [] => exact absurd h (by simp [rank])
  | [_] => exact absurd h (by simp [rank])
  | _ :: _ :: _ :: _ => exact absurd h (by simp [rank])

/-- `extents<IndexType, E0, E1>` is constructible from `extents<IndexType, F0, F1>` exactly
when each `E_r` is `dynamic_extent` or equals `F_r` ([mdspan.extents]). -/
def ConvertibleTo (src dst : Extents) : Bool :=
  src.rank == dst.rank && (List.zip dst src).all (fun (t, f) =>
    match t.staticValue, f.staticValue with
    | some a, some b => a == b
    | _, _ => true)

end Extents

/-! ### [mdspan.layout.policy.reqmts]: layout mappings -/

/-- The static members `is_always_unique()`, `is_always_exhaustive()` and
`is_always_strided()` of a layout mapping type ([mdspan.layout.policy.reqmts]). -/
structure LayoutTraits where
  is_always_unique : Bool
  is_always_exhaustive : Bool
  is_always_strided : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A `Layout::mapping<Extents>` ([mdspan.layout.policy.reqmts]) reduced to its
observable members: `extents()`, `operator()`, `required_span_size()`, the
`is_*()` observers and `stride(r)`. -/
structure LayoutMapping where
  /-- `extents()`. -/
  extents : Extents
  /-- `operator()(indices...)`: the offset of the element at a multidimensional
  index, relative to the data handle. -/
  index : List Nat → Nat
  /-- `required_span_size()`. -/
  required_span_size : Nat
  /-- `is_unique()`. -/
  is_unique : Bool
  /-- `is_exhaustive()`. -/
  is_exhaustive : Bool
  /-- `is_strided()`. -/
  is_strided : Bool
  /-- `stride(r)`. -/
  stride : Nat → Nat
  /-- The mapping type's static members. -/
  traits : LayoutTraits

namespace LayoutMapping

/-- Rank of the mapping's extents. -/
def rank (m : LayoutMapping) : Nat := m.extents.rank

/-- `m.extents().extent(r)`. -/
def extent (m : LayoutMapping) (r : Nat) : Nat := m.extents.extent r

/-- `m.extents().static_extent(r)`. -/
def staticExtent (m : LayoutMapping) (r : Nat) : Option Nat := m.extents.staticExtent r

/-- A contiguous, row-major (`layout_right`) mapping of rank 2
([mdspan.layout.right]): `operator()(i, j) = i * extent(1) + j`. -/
def layoutRight2 (rows cols : Nat) : LayoutMapping where
  extents := [.dynamic rows, .dynamic cols]
  index := fun idx => match idx with
    | [i, j] => i * cols + j
    | _ => 0
  required_span_size := rows * cols
  is_unique := true
  is_exhaustive := true
  is_strided := true
  stride := fun r => match r with
    | 0 => cols
    | 1 => 1
    | _ => 0
  traits := ⟨true, true, true⟩

/-- A contiguous, column-major (`layout_left`) mapping of rank 2
([mdspan.layout.left]): `operator()(i, j) = j * extent(0) + i`. -/
def layoutLeft2 (rows cols : Nat) : LayoutMapping where
  extents := [.dynamic rows, .dynamic cols]
  index := fun idx => match idx with
    | [i, j] => j * rows + i
    | _ => 0
  required_span_size := rows * cols
  is_unique := true
  is_exhaustive := true
  is_strided := true
  stride := fun r => match r with
    | 0 => 1
    | 1 => rows
    | _ => 0
  traits := ⟨true, true, true⟩

end LayoutMapping

/-! ### [mdspan.accessor.reqmts], [mdspan.overview]: accessors and `mdspan` -/

/-- An accessor policy ([mdspan.accessor.reqmts]) reduced to `access(p, i)`
and `offset(p, i)`. `Ref` is `reference`, `Handle` is `data_handle_type`. -/
structure Accessor (Ref Handle : Type) where
  /-- `access(p, i)`: the reference at offset `i` from data handle `p`. -/
  access : Handle → Nat → Ref
  /-- `offset_policy::offset(p, i)`: the data handle shifted by `i`. -/
  offset : Handle → Nat → Handle

/-- Static properties of an `mdspan` type that [linalg.helpers.concepts] and
[linalg.algs.reqs] constrain. -/
structure MdspanProps where
  /-- `T::is_always_unique()`. -/
  is_always_unique : Bool
  /-- `is_assignable_v<typename T::reference, typename T::element_type>`. -/
  reference_assignable : Bool
  /-- `is-layout-blas-packed<typename T::layout_type>` ([linalg.helpers.concepts]). -/
  layout_is_blas_packed : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `mdspan<ElementType, Extents, Layout, Accessor>` ([mdspan.overview]) as a
data handle, a mapping and an accessor. `Elem` is `element_type`, `Ref` is
`reference`. -/
structure Mdspan (Elem Ref Handle : Type) where
  /-- `mapping()`. -/
  mapping : LayoutMapping
  /-- `data_handle()`. -/
  data_handle : Handle
  /-- `accessor()`. -/
  accessor : Accessor Ref Handle
  /-- Static properties of the `mdspan` type. -/
  props : MdspanProps

namespace Mdspan

/-- `T::rank()`. -/
def rank (x : Mdspan Elem Ref Handle) : Nat := x.mapping.extents.rank

/-- `x.extent(r)`. -/
def extent (x : Mdspan Elem Ref Handle) (r : Nat) : Nat := x.mapping.extents.extent r

/-- `x.static_extent(r)` (`T::static_extent(r)`). -/
def staticExtent (x : Mdspan Elem Ref Handle) (r : Nat) : Option Nat :=
  x.mapping.extents.staticExtent r

/-- `x.mapping()(idx)`: offset of the element at multidimensional index `idx`. -/
def offset (x : Mdspan Elem Ref Handle) (idx : List Nat) : Nat := x.mapping.index idx

/-- `x[idx...]`: `accessor().access(data_handle(), mapping()(idx...))`. -/
def get (x : Mdspan Elem Ref Handle) (idx : List Nat) : Ref :=
  x.accessor.access x.data_handle (x.mapping.index idx)

/-- `x.extents()`. -/
def extents (x : Mdspan Elem Ref Handle) : Extents := x.mapping.extents

/-- `x.stride(r)` = `x.mapping().stride(r)`. -/
def stride (x : Mdspan Elem Ref Handle) (r : Nat) : Nat := x.mapping.stride r

/-- A mapping `m` is unique on the domain of extents `e`: distinct indices in
`e` get distinct offsets ([mdspan.layout.policy.reqmts] `is_unique()`). -/
def UniqueOn (m : LayoutMapping) (e : Extents) : Prop :=
  ∀ idx idy, e.InDomain idx → e.InDomain idy → m.index idx = m.index idy → idx = idy

end Mdspan

/-! ### Abstract state of the in-place algorithms: stores and views -/

/-- The elements reachable through the data handles of the `mdspan` arguments of
an algorithm: element `i` of the underlying array. -/
def Store (α : Type) := Nat → α

/-- An `mdspan` argument of an in-place algorithm ([linalg.algs.blas1] etc.):
its mapping, the offset of its data handle into the store, and the static
properties of its type. This is the `accessor_basic` specialization
([mdspan.accessor.default]) whose `reference` is a reference to an element. -/
structure View (α : Type) where
  /-- `mapping()`. -/
  mapping : LayoutMapping
  /-- Offset of `data_handle()` into the store. -/
  base : Nat
  /-- Static properties of the `mdspan` type. -/
  props : MdspanProps

namespace View

/-- Rank. -/
def rank (v : View α) : Nat := v.mapping.extents.rank

/-- `v.extent(r)`. -/
def extent (v : View α) (r : Nat) : Nat := v.mapping.extents.extent r

/-- `T::static_extent(r)`. -/
def staticExtent (v : View α) (r : Nat) : Option Nat := v.mapping.extents.staticExtent r

/-- `v.extents()`. -/
def extents (v : View α) : Extents := v.mapping.extents

/-- `v.stride(r)`. -/
def stride (v : View α) (r : Nat) : Nat := v.mapping.stride r

/-- Offset into the store of the element of `v` at multidimensional index `idx`. -/
def offset (v : View α) (idx : List Nat) : Nat := v.base + v.mapping.index idx

/-- `v[idx...]`. -/
def get (σ : Store α) (v : View α) (idx : List Nat) : α := σ (v.offset idx)

/-- Whether `idx` is in the domain of `v`. -/
def InDomain (v : View α) (idx : List Nat) : Prop := v.extents.InDomain idx

/-- Whether the index of `idx` is within the required span of `v`'s mapping
(so `get` reads an element the mapping was constructed for). -/
def InSpan (v : View α) (idx : List Nat) : Prop := v.mapping.index idx < v.mapping.required_span_size

/-- `m` is unique on the domain of `v` (`is_unique()` restricted to the domain). -/
def UniqueOn (v : View α) : Prop := Mdspan.UniqueOn v.mapping v.extents

end View

end CppStd.Numerics.Part06
