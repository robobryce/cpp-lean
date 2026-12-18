/-
`CppStd.Containers.Part10` (unit containers-10), part 4: the alias templates
`dextents` and `dims` ([mdspan.extents.dextents], [mdspan.extents.dims]) and
the proofs that the layout mapping policies of [mdspan.layout.policy.reqmts]
are met by `layout_left` and `layout_right`.

The header synopsis [mdspan.syn] names `extents`, `dextents`, `dims`, the
layout mapping policies and (outside this unit) the accessor policies and
`mdspan` itself; the entities of this unit are the declarations recorded in
the coverage file.
-/
import CppStd.Containers.Part10.Extents
import CppStd.Containers.Part10.LayoutLeftRight

namespace CppStd.Containers.Part10

/-! ## Alias templates `dextents` and `dims` ([mdspan.extents.dextents], [mdspan.extents.dims]) -/

/-- [mdspan.extents.dextents]/1: `dextents<IndexType, Rank>` denotes a
specialization `E` of `extents` with `E::rank() == Rank` and
`E::rank() == E::rank_dynamic()`, whose `index_type` is `IndexType`: every
extent is `dynamic_extent`. -/
def Extents.dextents (idx : IndexType) (rank : Nat) : Extents :=
  Extents.ofStatic idx (List.replicate rank dynamicExtent)

theorem Extents.dextents_rank (idx : IndexType) (rank : Nat) : (Extents.dextents idx rank).rank = rank := by
  simp only [Extents.dextents, Extents.ofStatic_rank, List.length_replicate]

theorem Extents.dextents_rankDynamic (idx : IndexType) (rank : Nat) :
    (Extents.dextents idx rank).rankDynamic = rank := by
  simp only [Extents.dextents, Extents.ofStatic_rankDynamic, List.count_replicate, beq_iff_eq]
  simp

/-- [mdspan.extents.dextents]/1: the defining property of the alias. -/
theorem Extents.dextents_spec (idx : IndexType) (rank : Nat) :
    (Extents.dextents idx rank).rank = rank ∧
      (Extents.dextents idx rank).rank = (Extents.dextents idx rank).rankDynamic ∧
      (Extents.dextents idx rank).indexType = idx := by
  have h1 : (Extents.dextents idx rank).rank = (Extents.dextents idx rank).rankDynamic := by
    rw [Extents.dextents_rankDynamic idx rank, Extents.dextents_rank idx rank]
  exact ⟨Extents.dextents_rank idx rank, h1, rfl⟩

/-- Every extent of `dextents` is dynamic, so the object is well-formed with
`Rank` dynamic extents. -/
theorem Extents.dextents_wf (idx : IndexType) (rank : Nat) : (Extents.dextents idx rank).Wf :=
  Extents.ofStatic_wf idx _

/-- The `r`th extent of `dextents<IndexType, Rank>` is dynamic precisely when
`r` is a rank index. -/
theorem Extents.dextents_isDynamic (idx : IndexType) (rank r : Nat) :
    (Extents.dextents idx rank).IsDynamic r = (r < rank) := by
  simp only [Extents.dextents, Extents.ofStatic_isDynamic, getD_replicate, beq_iff_eq]
  by_cases hr : r < rank <;> simp [hr, dynamicExtent]

/-- [mdspan.extents.dims]/1: `dims<Rank, IndexType = size_t>` denotes a
specialization `E` of `extents` with `E::rank() == Rank` and
`E::rank() == E::rank_dynamic()`, whose `index_type` is `IndexType`
(`size_t` by default); it is `dextents<IndexType, Rank>`. -/
def Extents.dims (rank : Nat) (idx : IndexType := sizeTIndex) : Extents := Extents.dextents idx rank

theorem Extents.dims_spec (rank : Nat) (idx : IndexType) :
    (Extents.dims rank idx).rank = rank ∧
      (Extents.dims rank idx).rank = (Extents.dims rank idx).rankDynamic ∧
      (Extents.dims rank idx).indexType = idx :=
  Extents.dextents_spec idx rank

/-- `dims<Rank>` uses `size_t` as `index_type`. -/
theorem Extents.dims_default (rank : Nat) :
    (Extents.dims rank).rank = rank ∧ (Extents.dims rank).rankDynamic = rank ∧
      (Extents.dims rank).indexType = sizeTIndex :=
  ⟨Extents.dextents_rank sizeTIndex rank, Extents.dextents_rankDynamic sizeTIndex rank, rfl⟩

/-- Every extent of `dextents<IndexType, Rank>` is a dynamic extent whose
value is `0` until supplied: `extent(r)` is `0` for every `r`. -/
theorem Extents.dextents_extent (idx : IndexType) (rank r : Nat) :
    (Extents.dextents idx rank).extent r = 0 := by
  rw [Extents.dextents, Extents.ofStatic_extent, getD_replicate]
  by_cases hr : r < rank <;> simp [hr, dynamicExtent]

/-! ## Layout mapping requirements are met ([mdspan.layout.reqmts],
[mdspan.layout.policy.reqmts]) -/

/-- [mdspan.layout.reqmts]/1: `layout_left::mapping<E>` meets the layout
mapping requirements (the expressions have the required semantics, and the
type is copyable, equality-comparable and nothrow-movable). -/
theorem layoutLeft_meetsMappingReqmts (E : Extents) : MeetsLayoutMappingReqmts (LayoutLeftMapping E) := by
  refine ⟨⟨inferInstance⟩, ⟨⟨E, rfl⟩⟩, inferInstance⟩

/-- [mdspan.layout.reqmts]/1: `layout_right::mapping<E>` meets the layout
mapping requirements. -/
theorem layoutRight_meetsMappingReqmts (E : Extents) : MeetsLayoutMappingReqmts (LayoutRightMapping E) := by
  refine ⟨⟨inferInstance⟩, ⟨⟨E, rfl⟩⟩, inferInstance⟩

/-- [mdspan.layout.policy.reqmts]/1: `layout_left` meets the layout mapping
policy requirements: for every `E`, `layout_left::mapping<E>` meets the layout
mapping requirements with `layout_type` `layout_left` and `extents_type` `E`. -/
theorem layoutLeft_meetsPolicyReqmts : MeetsLayoutPolicyReqmts .left := by
  intro E
  exact ⟨instLayoutMappingLayoutLeft E, rfl, fun m => ⟨m.extents_is, rfl⟩⟩

/-- [mdspan.layout.policy.reqmts]/1: `layout_right` meets the layout mapping
policy requirements. -/
theorem layoutRight_meetsPolicyReqmts : MeetsLayoutPolicyReqmts .right := by
  intro E
  exact ⟨instLayoutMappingLayoutRight E, rfl, fun m => ⟨m.extents_is, rfl⟩⟩

/-- `layout_left::mapping<E>` is a mapping of `layout_left` ([mdspan.layout.general]/2). -/
theorem layoutLeft_isMappingOf (E : Extents) : IsMappingOf .left (LayoutLeftMapping E) :=
  ⟨E, rfl⟩

/-- `layout_right::mapping<E>` is a mapping of `layout_right` ([mdspan.layout.general]/2). -/
theorem layoutRight_isMappingOf (E : Extents) : IsMappingOf .right (LayoutRightMapping E) :=
  ⟨E, rfl⟩

/-- [mdspan.layout.left.obs]/4: `operator==` on mappings of the same extents
type is `x.extents() == y.extents()`, i.e. equality of ranks and of every
extent ([mdspan.extents.cmp]/1). -/
theorem LayoutLeftMapping.eqb_iff {E : Extents} (x y : LayoutLeftMapping E) :
    x.eqb y = true ↔ x.extents.Eq y.extents := Iff.rfl

/-- [mdspan.layout.right.obs]/4: `operator==` on mappings of the same extents
type is `x.extents() == y.extents()`. -/
theorem LayoutRightMapping.eqb_iff {E : Extents} (x y : LayoutRightMapping E) :
    x.eqb y = true ↔ x.extents.Eq y.extents := Iff.rfl

/-- `operator==` is reflexive for both layouts ([mdspan.layout.left.obs]/4,
[mdspan.layout.right.obs]/4), since `extents` comparison is. -/
theorem LayoutLeftMapping.eqb_refl {E : Extents} (x : LayoutLeftMapping E) : x.eqb x = true :=
  (LayoutLeftMapping.eqb_iff x x).mpr (Extents.Eq.refl x.extents)

theorem LayoutRightMapping.eqb_refl {E : Extents} (x : LayoutRightMapping E) : x.eqb x = true :=
  (LayoutRightMapping.eqb_iff x x).mpr (Extents.Eq.refl x.extents)

/-- `operator==` is symmetric and transitive for both layouts. -/
theorem LayoutLeftMapping.eqb_symm {E : Extents} {x y : LayoutLeftMapping E} (h : x.eqb y = true) :
    y.eqb x = true := (LayoutLeftMapping.eqb_iff y x).mpr ((LayoutLeftMapping.eqb_iff x y).mp h |>.symm)

theorem LayoutRightMapping.eqb_symm {E : Extents} {x y : LayoutRightMapping E} (h : x.eqb y = true) :
    y.eqb x = true := (LayoutRightMapping.eqb_iff y x).mpr ((LayoutRightMapping.eqb_iff x y).mp h |>.symm)

theorem LayoutLeftMapping.eqb_trans {E : Extents} {x y z : LayoutLeftMapping E}
    (h1 : x.eqb y = true) (h2 : y.eqb z = true) : x.eqb z = true :=
  (LayoutLeftMapping.eqb_iff x z).mpr (((LayoutLeftMapping.eqb_iff x y).mp h1).trans ((LayoutLeftMapping.eqb_iff y z).mp h2))

theorem LayoutRightMapping.eqb_trans {E : Extents} {x y z : LayoutRightMapping E}
    (h1 : x.eqb y = true) (h2 : y.eqb z = true) : x.eqb z = true :=
  (LayoutRightMapping.eqb_iff x z).mpr (((LayoutRightMapping.eqb_iff x y).mp h1).trans ((LayoutRightMapping.eqb_iff y z).mp h2))

/-- Mappings constructed from the same extents object compare equal. -/
theorem LayoutLeftMapping.consExtents_eqb {E : Extents} (h1 h2 : E.space.size ≤ E.indexType.max) :
    (LayoutLeftMapping.consExtents E h1).eqb (LayoutLeftMapping.consExtents E h2) = true :=
  (LayoutLeftMapping.eqb_iff _ _).mpr (Extents.Eq.refl E)

theorem LayoutRightMapping.consExtents_eqb {E : Extents} (h1 h2 : E.space.size ≤ E.indexType.max) :
    (LayoutRightMapping.consExtents E h1).eqb (LayoutRightMapping.consExtents E h2) = true :=
  (LayoutRightMapping.eqb_iff _ _).mpr (Extents.Eq.refl E)

/-- [mdspan.layout.left.cons]/1: two mappings constructed from equal extents
are equal, and `extents()` recovers the argument. -/
theorem LayoutLeftMapping.consExtents_eq {E : Extents} (h1 h2 : E.space.size ≤ E.indexType.max) :
    LayoutLeftMapping.consExtents E h1 = LayoutLeftMapping.consExtents E h2 := rfl

/-- [mdspan.layout.right.cons]/1: two mappings constructed from equal extents
are equal, and `extents()` recovers the argument. -/
theorem LayoutRightMapping.consExtents_eq {E : Extents} (h1 h2 : E.space.size ≤ E.indexType.max) :
    LayoutRightMapping.consExtents E h1 = LayoutRightMapping.consExtents E h2 := rfl

/-- [mdspan.layout.left.cons]/1, [mdspan.layout.left.obs]/1: the
`required_span_size()` of a mapping constructed from `E` is the size of the
index space of `E`, which is at most `numeric_limits<index_type>::max()` by the
precondition, so every offset is representable. -/
theorem LayoutLeftMapping.requiredSpanSize_of_consExtents {E : Extents}
    (m : LayoutLeftMapping E) (h : m.extents.space.size ≤ m.extents.indexType.max) :
    m.requiredSpanSizeOf ≤ m.extents.indexType.max := by
  rw [LayoutLeftMapping.requiredSpanSize_eq, ← m.extents.space_size]
  exact h

/-- [mdspan.layout.right.cons]/1, [mdspan.layout.right.obs]/1. -/
theorem LayoutRightMapping.requiredSpanSize_of_consExtents {E : Extents}
    (m : LayoutRightMapping E) (h : m.extents.space.size ≤ m.extents.indexType.max) :
    m.requiredSpanSizeOf ≤ m.extents.indexType.max := by
  rw [LayoutRightMapping.requiredSpanSize_eq, ← m.extents.space_size]
  exact h

end CppStd.Containers.Part10
