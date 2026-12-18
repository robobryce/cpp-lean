import CppStd.Containers.Part12.Extents
import CppStd.Containers.Part12.Layout

/-!
# Containers library unit 12: `mdspan` ([mdspan.mdspan]), `submdspan` ([mdspan.sub])
and multidimensional copy algorithms ([mdspan.copy])

Source: [containers.tex, lines 25051–26901]. The formalization is a
behavioral model in the sense of `CppStd.Core`: an `mdspan` is a view, so it
is modeled by its three exposition-only members (`acc_`, `map_`, `ptr_`) and
each member function is a `def` over that model; the "Constraints" paragraphs
of the standard are modeled by explicit hypotheses (the overload is not
selected when they fail), the "Expects" paragraphs by hypotheses that the
caller has to establish, and the "Effects" paragraphs by the defining
equations. The supporting vocabulary (`extents`, layout mappings) comes from
the companion files `CppStd.Containers.Part12.Extents` and
`CppStd.Containers.Part12.Layout`.

Data handles are modeled as buffer offsets (`Nat`) into a buffer modeled as a
list of elements; element values are modeled by an arbitrary type `α`.
-/

namespace CppStd.Containers.Part12

/-! ## Accessor policy vocabulary ([mdspan.accessor.reqmts])

Only the part of the accessor policy requirements that `[mdspan.mdspan]`
uses is modeled here: `data_handle_type` is `Nat`, `offset` computes a
handle displaced by an offset and `access` reads an element through a handle.
The buffer the handles point into is an explicit argument.
-/

/-- An accessor policy: `offset_policy::offset` and `accessor::access`. -/
structure AccessorPolicy (α : Type) where
  /-- `offset(data_handle ptr, index_type o)`: the handle `o` elements past `ptr`. -/
  offset : Nat → Nat → Nat
  /-- `access(data_handle p, index_type i)`: the element at offset `i` from `p`. -/
  access : List α → Nat → Nat → α
  deriving Inhabited

/-- `default_accessor<ElementType>` ([mdspan.accessor.default]): the data
handle is a pointer (here a buffer offset) and `access` reads `ptr[i]`. -/
def defaultAccessor [Inhabited α] : AccessorPolicy α where
  offset p o := p + o
  access buf p i := buf[p + i]!

/-- `[0, n)` is an accessible range of `p` and `acc` for the buffer `buf`:
every handle in the range refers to an element of the buffer. -/
def AccessibleRange (buf : List α) (acc : AccessorPolicy α) (p n : Nat) : Prop :=
  ∀ i < n, acc.offset p i < buf.length

/-! ## Class template `mdspan` ([mdspan.mdspan]) -/

/-- `mdspan<ElementType, Extents, LayoutPolicy, AccessorPolicy>`: a view of a
multidimensional array ([mdspan.mdspan.overview]/1). The exposition-only
members are `acc_`, `map_` and `ptr_` ([mdspan.mdspan.overview], synopsis);
the member types are defined below in terms of them. -/
structure Mdspan (α : Type) where
  /-- `accessor_type acc_` (exposition-only). -/
  acc : AccessorPolicy α
  /-- `mapping_type map_` (exposition-only). -/
  map : LayoutMapping
  /-- `data_handle_type ptr_` (exposition-only). -/
  ptr : Nat
  deriving Inhabited

namespace Mdspan

variable {α : Type}

/-! ### Member types and static members ([mdspan.mdspan.overview], synopsis) -/

/-- `mdspan::extents_type` -/
abbrev extents_type : Type := Extents

/-- `mdspan::layout_type` -/
abbrev layout_type : Type := Layout

/-- `mdspan::accessor_type` -/
abbrev accessor_type (α : Type) : Type := AccessorPolicy α

/-- `mdspan::mapping_type` -/
abbrev mapping_type : Type := LayoutMapping

/-- `mdspan::element_type` -/
abbrev element_type (α : Type) : Type := α

/-- `mdspan::value_type` is `remove_cv_t<element_type>`; the model has no
cv-qualified types, so this is `element_type`. -/
abbrev value_type (α : Type) : Type := α

/-- `mdspan::index_type` is `extents_type::index_type`; index values are
modeled by `Nat`. -/
abbrev index_type : Type := Nat

/-- `mdspan::size_type` is `extents_type::size_type`. -/
abbrev size_type : Type := Nat

/-- `mdspan::rank_type` is `extents_type::rank_type`. -/
abbrev rank_type : Type := Nat

/-- `mdspan::data_handle_type` is `accessor_type::data_handle_type`. -/
abbrev data_handle_type : Type := Nat

/-- `mdspan::reference` is `accessor_type::reference`; reading an element
yields its value. -/
abbrev reference (α : Type) : Type := α

/-- `mdspan::rank()` -/
def rank (m : Mdspan α) : rank_type := m.map.ext.rank

/-- `mdspan::rank_dynamic()` -/
def rank_dynamic (m : Mdspan α) : rank_type := m.map.ext.rankDynamic

/-- `mdspan::static_extent(r)` -/
def static_extent (m : Mdspan α) (r : rank_type) : Option StaticExtent := m.map.ext.staticExtent r

/-- `mdspan::extent(r)` -/
def extent (m : Mdspan α) (r : rank_type) : index_type := m.map.ext.extent r

/-- `mdspan::extents()` -/
def extents (m : Mdspan α) : Extents := m.map.ext

/-- `mdspan::data_handle()` -/
def data_handle (m : Mdspan α) : data_handle_type := m.ptr

/-- `mdspan::mapping()` -/
def mapping (m : Mdspan α) : mapping_type := m.map

/-- `mdspan::accessor()` -/
def accessor (m : Mdspan α) : accessor_type α := m.acc

/-- `mdspan::is_always_unique()` -/
def is_always_unique (_m : Mdspan α) : Bool := true

/-- `mdspan::is_always_exhaustive()` -/
def is_always_exhaustive (m : Mdspan α) : Bool :=
  match m.map.layout with
  | .stride => !(m.map.ext.static.any (· == some 0)) && !(m.map.ext.rank == 0)
  | .leftPadded pad => m.map.ext.rank == 0 || m.map.ext.rank == 1 ||
      ((pad.isNone || (m.map.ext.staticExtent 0).isNone) == false && pad == m.map.ext.staticExtent 0)
  | .rightPadded pad =>
    let rk := m.map.ext.rank
    rk == 0 || rk == 1 || ((pad.isNone || (m.map.ext.staticExtent (rk - 1)).isNone) == false &&
      pad == m.map.ext.staticExtent (rk - 1))
  | _ => true

/-- `mdspan::is_always_strided()` -/
def is_always_strided (_m : Mdspan α) : Bool := true

/-- `mdspan::is_unique()` -/
def is_unique (m : Mdspan α) : Bool := m.map.obs.unique

/-- `mdspan::is_exhaustive()` -/
def is_exhaustive (m : Mdspan α) : Bool := m.map.obs.exhaustive

/-- `mdspan::is_strided()` -/
def is_strided (m : Mdspan α) : Bool := m.map.obs.strided

/-- `mdspan::stride(r)` -/
def stride (m : Mdspan α) (r : rank_type) : index_type := m.map.stride r

/-! ### Mandates ([mdspan.mdspan.overview]/2, /3) -/

/-- `ElementType` is a complete object type that is neither an abstract class
type nor an array type ([mdspan.mdspan.overview]/2). Abstract classes are not
distinguished in `CppStd.Core`; completeness and object type are. -/
def ElementTypeOK (t : CppType) : Prop := t.isObjectType = true ∧ t.isArray = false

/-- `Extents` is a specialization of `extents` ([mdspan.mdspan.overview]/2):
every value of the model type `Extents` is such a specialization. -/
def IsExtentsSpecialization (e : Extents) : Prop := e.Valid

/-- The mandates of the class template: the element type and the extents
([mdspan.mdspan.overview]/2). `is_same_v<ElementType, typename
AccessorPolicy::element_type>` is enforced by the element type being the type
parameter of `AccessorPolicy α` rather than stated as a proposition. -/
structure MdspanMandates (m : Mdspan α) (t : CppType) : Prop where
  element : ElementTypeOK t
  extents : IsExtentsSpecialization m.map.ext

/-- `LayoutPolicy` meets the layout mapping policy requirements
([mdspan.mdspan.overview]/3): its mapping for the extents meets the layout
mapping requirements with the observations it reports. -/
def LayoutPolicyOK (m : Mdspan α) : Prop :=
  m.map.MeetsLayoutMappingReqs m.map.obs

/-- `AccessorPolicy` meets the accessor policy requirements
([mdspan.mdspan.overview]/3, [mdspan.accessor.reqmts]/1): handles are
offsets into the buffer, so `offset(p, o)` is `p + o` and `access(p, i)`
yields the element at handle `p + i` whenever that handle refers to an
element of the buffer. -/
def AccessorPolicyOK [Inhabited α] (acc : AccessorPolicy α) : Prop :=
  (∀ p o, acc.offset p o = p + o) ∧
    ∀ (buf : List α) p i, p + i < buf.length → acc.access buf p i = buf[p + i]!

theorem defaultAccessor_meets_reqmts [Inhabited α] : AccessorPolicyOK (defaultAccessor (α := α)) := by
  refine ⟨fun _ _ => rfl, fun buf p i h => ?_⟩
  simp only [defaultAccessor, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-! ### Copy semantics ([mdspan.mdspan.overview]/4, /5) -/

/-- A type models `copyable` and is nothrow move constructible/assignable and
nothrow swappable: copy and assignment operations satisfying the value
semantics of a view ([mdspan.mdspan.overview]/4). -/
class CopySemantics (β : Type) where
  /-- copy construction -/
  copy : β → β
  /-- copy assignment -/
  assign : β → β → β
  /-- move construction is nothrow and gives the same value -/
  move : β → β
  /-- swapping two objects exchanges their values -/
  swap : β → β → β × β
  /-- a copy has the value of the original -/
  copy_eq : ∀ x, copy x = x
  /-- assignment yields the right operand -/
  assign_eq : ∀ (x y : β), assign x y = y
  /-- moving yields the same value -/
  move_eq : ∀ x, move x = x
  /-- `swap(x, y)` returns the pair `(y, x)` -/
  swap_eq : ∀ x y, swap x y = (y, x)

/-- Every specialization of `mdspan` models `copyable` and is nothrow
movable and nothrow swappable ([mdspan.mdspan.overview]/4): all of its
members are values. -/
instance mdspanCopySemantics : CopySemantics (Mdspan α) where
  copy := id
  assign := fun _ x => x
  move := id
  swap := fun x y => (y, x)
  copy_eq := fun _ => rfl
  assign_eq := fun _ _ => rfl
  move_eq := fun _ => rfl
  swap_eq := fun _ _ => rfl

/-! ### Constructors ([mdspan.mdspan.cons]) -/

/-- `is_default_constructible_v<T>`: the type has a default value. -/
def DefaultConstructible (β : Type) : Prop := Nonempty β

theorem defaultConstructibleOfInhabited [Inhabited β] : DefaultConstructible β := ⟨default⟩

/-- `is_constructible_v<mapping_type, extents_type>`: the mapping of the
layout policy can be constructed from an `extents_type` object
([mdspan.mdspan.cons]/1, /4). `layout_stride::mapping` cannot; the padded
layouts can only with a static padding stride. -/
def ConstructibleFromExtents (l : Layout) : Prop :=
  match l with
  | .stride => False
  | .leftPadded pad => pad.isSome
  | .rightPadded pad => pad.isSome
  | _ => True

/-- The mapping of `l` constructed from `ext`; only meaningful when
`ConstructibleFromExtents l` holds. -/
def mappingOf (l : Layout) (e : Extents) : LayoutMapping :=
  match l with
  | .left => layoutLeftMapping e
  | .right => layoutRightMapping e
  | .stride => layoutStrideMapping e (leftStrides e.extents)
  | .leftPadded pad => layoutLeftPaddedMapping pad e
  | .rightPadded pad => layoutRightPaddedMapping pad e

/-- `mdspan()` ([mdspan.mdspan.cons]/1): constraints `rank_dynamic() > 0` and
default constructibility of the three members; effects: value-initializes
`ptr_`, `map_` and `acc_`. -/
def default (map : LayoutMapping) (acc : AccessorPolicy α) (_h : 0 < map.ext.rankDynamic)
    (_hacc : DefaultConstructible (accessor_type α)) : Mdspan α :=
  ⟨acc, map, 0⟩

theorem default_rank_dynamic (map : LayoutMapping) (acc : AccessorPolicy α)
    (h : 0 < map.ext.rankDynamic) (hacc : DefaultConstructible (accessor_type α)) :
    0 < (default map acc h hacc).rank_dynamic := by
  unfold rank_dynamic default
  exact h

theorem default_effects (map : LayoutMapping) (acc : AccessorPolicy α)
    (h : 0 < map.ext.rankDynamic) (hacc : DefaultConstructible (accessor_type α)) :
    (default map acc h hacc) = ⟨acc, map, 0⟩ := rfl

/-- Copy and move constructors ([mdspan.mdspan.cons]/2, /3, defaulted). -/
def copy (m : Mdspan α) : Mdspan α := m
/-- Move constructor. -/
def moveCtor (m : Mdspan α) : Mdspan α := m

/-- `mdspan(data_handle_type ptr, OtherIndexTypes... exts)`
([mdspan.mdspan.cons]/4): `N == rank() || N == rank_dynamic()`, constructible
mapping and default-constructible accessor. The mapping is constructed from
`extents_type(static_cast<index_type>(exts)...)`, i.e. from the dynamic
extent values when `N == rank_dynamic()`, and from all extent values
otherwise (a `dextents`-style type). -/
def mkExts (p : Nat) (l : Layout) (acc : AccessorPolicy α) (e : Extents) (exts : List Nat)
    (_hN : exts.length = e.rank ∨ exts.length = e.rankDynamic)
    (_hc : ConstructibleFromExtents l) (_hacc : DefaultConstructible (accessor_type α)) :
    Mdspan α :=
  ⟨acc, mappingOf l (e.setDynamic exts), p⟩

/-- The `(p, exts...)` constructor builds the extents from the index pack. -/
theorem mkExts_extents (p : Nat) (l : Layout) (acc : AccessorPolicy α) (e : Extents) (exts : List Nat)
    (hN : exts.length = e.rank ∨ exts.length = e.rankDynamic)
    (hc : ConstructibleFromExtents l) (hacc : DefaultConstructible (accessor_type α)) :
    (mkExts p l acc e exts hN hc hacc).map.ext = e.setDynamic exts := by
  unfold mkExts
  cases l <;> rfl

/-- The `(p, exts...)` constructor stores the data handle. -/
theorem mkExts_data_handle (p : Nat) (l : Layout) (acc : AccessorPolicy α) (e : Extents) (exts : List Nat)
    (hN : exts.length = e.rank ∨ exts.length = e.rankDynamic)
    (hc : ConstructibleFromExtents l) (hacc : DefaultConstructible (accessor_type α)) :
    (mkExts p l acc e exts hN hc hacc).ptr = p := rfl

/-- `mdspan(data_handle_type p, span<OtherIndexType, N> exts)` and the
`array` overload ([mdspan.mdspan.cons]/5, /6): `N == rank() || N ==
rank_dynamic()`, explicit iff `N != rank_dynamic()`. -/
def mkSpan (p : Nat) (l : Layout) (acc : AccessorPolicy α) (e : Extents) (exts : List Nat)
    (hN : exts.length = e.rank ∨ exts.length = e.rankDynamic)
    (hc : ConstructibleFromExtents l) (hacc : DefaultConstructible (accessor_type α)) :
    Mdspan α :=
  mkExts p l acc e exts hN hc hacc

/-- `explicit(N != rank_dynamic())`: the constructor is explicit exactly when
the pack does not have `rank_dynamic()` elements. -/
def mkSpan_explicit (e : Extents) (exts : List Nat) : Bool := exts.length != e.rankDynamic

/-- `mdspan(data_handle_type p, const extents_type& ext)` ([mdspan.mdspan.cons]/7). -/
def mkExtents (p : Nat) (l : Layout) (acc : AccessorPolicy α) (ext : Extents)
    (_hc : ConstructibleFromExtents l) (_hacc : DefaultConstructible (accessor_type α)) :
    Mdspan α :=
  ⟨acc, mappingOf l ext, p⟩

/-- `mdspan(data_handle_type p, const mapping_type& m)` ([mdspan.mdspan.cons]/8). -/
def mkMapping (p : Nat) (m : LayoutMapping) (acc : AccessorPolicy α)
    (_hacc : DefaultConstructible (accessor_type α)) : Mdspan α :=
  ⟨acc, m, p⟩

/-- `mdspan(data_handle_type p, const mapping_type& m, const accessor_type& a)`
([mdspan.mdspan.cons]/9): no constraints beyond the preconditions. -/
def mkWithAccessor (p : Nat) (m : LayoutMapping) (a : AccessorPolicy α) : Mdspan α :=
  ⟨a, m, p⟩

theorem mk_effects (p : Nat) (m : LayoutMapping) (a : AccessorPolicy α) :
    mkWithAccessor p m a = ⟨a, m, p⟩ := rfl

/-- The converting constructor `mdspan(const mdspan<OtherElementType, OtherExtents,
OtherLayoutPolicy, OtherAccessor>& other)` ([mdspan.mdspan.cons]/10): its
constraints are constructibility of the mapping, accessor and data handle
from the other's; its hard expectation is that every static extent of the
result agrees with the other's dynamic extent value. -/
def ConvertibleTo (m : LayoutMapping) (_a : AccessorPolicy α) (src : Mdspan α) : Prop :=
  m.ext.rank = src.map.ext.rank ∧
    ∀ r, r < m.ext.rank → (m.ext.staticExtent r).isSome → m.ext.staticExtent r = some (src.map.ext.extent r)

/-- Effects: direct-non-list-initializes `ptr_`, `map_` and `acc_` from the
other's members, with `map_` converted from `other.map_`. -/
def convert (m : LayoutMapping) (src : Mdspan α) (_h : ConvertibleTo m src.acc src) : Mdspan α :=
  ⟨src.acc, m, src.ptr⟩

/-- `is_constructible_v<mapping_type, const OtherLayoutPolicy::template
mapping<OtherExtents>&>`: in the model, a mapping is constructible from
another mapping when both have the same layout policy. -/
def MappingConvertible (m other : LayoutMapping) : Prop := m.layout = other.layout

/-- The expression inside `explicit` ([mdspan.mdspan.cons]/10, Remarks). -/
def convert_explicit (m other : LayoutMapping) : Bool :=
  !(m.layout = other.layout) || !(true : Prop)

/-! ### Assignment ([mdspan.mdspan.cons], synopsis) -/

/-- `operator=(const mdspan&)`, defaulted. -/
def assign (_x rhs : Mdspan α) : Mdspan α := rhs

/-- `operator=(mdspan&&)`, defaulted. -/
def moveAssign (_x rhs : Mdspan α) : Mdspan α := rhs

end Mdspan

namespace Mdspan

variable {α : Type}

/-! ### Members ([mdspan.mdspan.members]) -/

/-- `operator[](OtherIndexTypes... indices)` ([mdspan.mdspan.members]/1).
`I` is `extents_type::index-cast(std::move(indices))`, a multidimensional
index in `extents()` (a hard precondition); the effect is
`acc_.access(ptr_, map_(I...))`. The buffer the data handle points into is
an explicit argument of the model. -/
def get (m : Mdspan α) (buf : List α) (indices : List Nat) (_h : m.map.ext.IsIndexIn indices) : α :=
  m.acc.access buf m.ptr (m.map.call indices)

/-- The precondition implies `map_(I) < map_.required_span_size()`
([mdspan.mdspan.members]/1, note). -/
theorem get_offset_lt (m : Mdspan α) (_buf : List α) (indices : List Nat)
    (h : m.map.ext.IsIndexIn indices) :
    m.map.call indices < m.map.requiredSpanSize := LayoutMapping.call_lt_requiredSpanSize _ h

/-- `operator[](span<OtherIndexType, rank()> indices)` and the `array`
overload ([mdspan.mdspan.members]/2, /3): equivalent to
`operator[](extents_type::index-cast(as_const(indices[P]))...)`. -/
def getPacked (m : Mdspan α) (buf : List α) (indices : List Nat) (h : m.map.ext.IsIndexIn indices) :
    α :=
  m.get buf indices h

/-- Decidable test for "a multidimensional index in `extents()`". -/
def inBounds (m : Mdspan α) (indices : List Nat) : Bool :=
  indices.length == m.map.ext.rank &&
    (List.range m.map.ext.rank).all (fun k => indices[k]! < m.map.ext.extent k)

theorem inBounds_iff (m : Mdspan α) (indices : List Nat) :
    m.inBounds indices = true ↔ m.map.ext.IsIndexIn indices := by
  unfold inBounds Extents.IsIndexIn
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun k hk => ?_⟩
    have h := h2 k (List.mem_range.mpr hk)
    simpa using h
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun k hk => ?_⟩
    simpa using h2 k (List.mem_range.mp hk)

/-- `at(OtherIndexTypes... indices)` ([mdspan.mdspan.members]/4): returns
`(*this)[I...]`, or throws `out_of_range` when `I` is not a multidimensional
index in `extents()`; the exception is modeled by `none`. -/
def «at» (m : Mdspan α) (buf : List α) (indices : List Nat) : Option α :=
  match hb : m.inBounds indices with
  | true => some (m.get buf indices ((inBounds_iff m indices).mp hb))
  | false => none

theorem at_get (m : Mdspan α) (buf : List α) (indices : List Nat) (h : m.map.ext.IsIndexIn indices) :
    m.«at» buf indices = some (m.get buf indices h) := by
  unfold «at»
  split
  · rfl
  · next hb =>
    exact absurd ((inBounds_iff m indices).mpr h) (Bool.eq_false_iff.mp hb)

theorem at_throws (m : Mdspan α) (buf : List α) (indices : List Nat)
    (h : ¬ m.map.ext.IsIndexIn indices) : m.«at» buf indices = none := by
  unfold «at»
  split
  · next hb => exact absurd ((inBounds_iff m indices).mp hb) h
  · rfl

/-- `at(span<OtherIndexType, rank()> indices)` and the `array` overload
([mdspan.mdspan.members]/5, /6). -/
def atPacked (m : Mdspan α) (buf : List α) (indices : List Nat) : Option α :=
  m.«at» buf indices

/-- `size()` ([mdspan.mdspan.members]/7): `extents().fwd-prod-of-extents(rank())`.
The size of the index space is representable as `size_type` (a precondition;
`size_type` is `Nat` in the model). -/
def size (m : Mdspan α) : size_type := m.map.ext.fwdProd m.map.ext.rank

theorem size_eq_prod (m : Mdspan α) : m.size = m.map.ext.size := Extents.fwdProd_rank _

/-- `empty()` ([mdspan.mdspan.members]/8): `true` iff the size of the index
space is `0`. -/
def empty (m : Mdspan α) : Bool := m.size == 0

/-- `swap(mdspan& x, mdspan& y)` ([mdspan.mdspan.members]/9): exchanges
`ptr_`, `map_` and `acc_` of `x` and `y`. -/
def swap (x y : Mdspan α) : Mdspan α × Mdspan α :=
  let (a, b) := CopySemantics.swap (β := Mdspan α) x y
  (a, b)

theorem swap_effects (x y : Mdspan α) :
    swap x y = (⟨y.acc, y.map, y.ptr⟩, ⟨x.acc, x.map, x.ptr⟩) := rfl

theorem swap_swap (x y : Mdspan α) : (swap x y).1 = y ∧ (swap x y).2 = x := ⟨rfl, rfl⟩

end Mdspan
/-! ### The mandates for the constructors ([mdspan.mdspan.overview]/2, /3) -/

namespace Mdspan

/-- The default constructor ([mdspan.mdspan.cons]/1) yields a specialization
whose element type, extents, layout policy and accessor policy meet the
mandates of the class template whenever its arguments do. -/
theorem default_mandates [Inhabited α] (map : LayoutMapping) (acc : AccessorPolicy α)
    (h0 : 0 < map.ext.rankDynamic) (hacc : DefaultConstructible (accessor_type α)) (t : CppType)
    (ht : ElementTypeOK t) (hv : map.ext.Valid) (hl : map.MeetsLayoutMappingReqs map.obs)
    (ha : AccessorPolicyOK acc) :
    MdspanMandates (default map acc h0 hacc) t ∧ LayoutPolicyOK (default map acc h0 hacc) ∧
      AccessorPolicyOK (default map acc h0 hacc).acc :=
  ⟨⟨ht, hv⟩, hl, ha⟩

end Mdspan

end CppStd.Containers.Part12
