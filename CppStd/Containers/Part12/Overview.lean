import CppStd.Containers.Part12.Mdspan

/-!
# Remaining mandates of the class template `mdspan` ([mdspan.mdspan.overview]/2, /5)

This file completes the mandates of [mdspan.mdspan.overview]/2 (the
`abstract class` restriction on `ElementType`, stated as a proposition, and
`is_same_v<ElementType, typename AccessorPolicy::element_type>`) and
formalizes [mdspan.mdspan.overview]/5: a specialization of `mdspan` is
trivially copyable when its `accessor_type`, `mapping_type` and
`data_handle_type` are.

Abstract classes are not part of `CppStd.Core`; the facts about class
entities that the mandate needs (whether a class is complete, whether it is
abstract) are supplied by a `ClassFacts` record, an explicit parameter in the
sense of TASK.md.
-/

namespace CppStd.Containers.Part12

/-! ### Class facts -/

/-- Facts about the class entities of a program that [mdspan.mdspan.overview]/2
needs: for a class type ([class]) whether its definition is complete
([basic.defs.complete]) and whether it is an abstract class
([class.abstract]). These facts are parameters of the model. -/
structure ClassFacts where
  /-- Whether the class `id` is a complete type. -/
  isComplete : EntityId → Bool
  /-- Whether the class `id` is an abstract class. -/
  isAbstract : EntityId → Bool
  deriving Inhabited

/-- `AccessorPolicy::element_type`: the element type an accessor policy is a
policy of; it is the element type of the `mdspan` it is used in. -/
def AccessorPolicy.element_type (_acc : AccessorPolicy α) : Type := α

namespace Mdspan

/-! ### The `ElementType` mandate in full ([mdspan.mdspan.overview]/2) -/

/-- `ElementType` is a complete object type that is neither an abstract class
type nor an array type ([mdspan.mdspan.overview]/2), with the class facts
`f` supplying completeness and abstractness for class types. -/
def ElementTypeMandate (f : ClassFacts) (t : CppType) : Prop :=
  t.isObjectType = true ∧ t.isArray = false ∧
    ∀ id, t = CppType.class_ id → f.isComplete id = true ∧ f.isAbstract id = false

/-- Every fundamental type that is an object type satisfies the mandate:
completeness and non-abstractness are trivial for non-class types. -/
theorem elementTypeMandate_fundamental (f : ClassFacts) (x : Fundamental) :
    ElementTypeMandate f (CppType.fundamental x) ↔ CppType.isObjectType (CppType.fundamental x) = true := by
  unfold ElementTypeMandate
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, by simp [CppType.isArray], fun id hsim => ?_⟩
    exact absurd hsim (by simp)

/-- A pointer type satisfies the mandate. -/
theorem elementTypeMandate_pointer (f : ClassFacts) (q : QualType) : ElementTypeMandate f (CppType.pointer q) := by
  refine ⟨by simp [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid], by simp [CppType.isArray], ?_⟩
  intro id hsim; exact absurd hsim (by simp)

/-- An array type never satisfies the mandate. -/
theorem not_elementTypeMandate_array (f : ClassFacts) (q : QualType) (n : Option Nat) :
    ¬ ElementTypeMandate f (CppType.array q n) := by
  intro h; have := h.2.1; simp [CppType.isArray] at this

/-- An abstract class type never satisfies the mandate. -/
theorem not_elementTypeMandate_abstract (f : ClassFacts) (id : EntityId) (h : f.isAbstract id = true) :
    ¬ ElementTypeMandate f (CppType.class_ id) := by
  intro hm
  have := (hm.2.2 id rfl).2
  rw [h] at this
  exact Bool.noConfusion this

/-- An incomplete class type never satisfies the mandate. -/
theorem not_elementTypeMandate_incomplete (f : ClassFacts) (id : EntityId) (h : f.isComplete id = false) :
    ¬ ElementTypeMandate f (CppType.class_ id) := by
  intro hm
  have := (hm.2.2 id rfl).1
  rw [h] at this
  exact Bool.noConfusion this

/-- A complete non-abstract class type satisfies the mandate. -/
theorem elementTypeMandate_class (f : ClassFacts) (id : EntityId) (hc : f.isComplete id = true)
    (ha : f.isAbstract id = false) : ElementTypeMandate f (CppType.class_ id) := by
  refine ⟨by simp [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid], by simp [CppType.isArray], ?_⟩
  intro id' hsim
  injection hsim with hid
  subst hid
  exact ⟨hc, ha⟩

/-- The full mandate implies the weaker `ElementTypeOK` of `Mdspan.lean`. -/
theorem elementTypeOK_of_mandate {f : ClassFacts} {t : CppType} (h : ElementTypeMandate f t) :
    ElementTypeOK t := ⟨h.1, h.2.1⟩

/-- When every class is complete and non-abstract (e.g. a program without
abstract classes), the weaker `ElementTypeOK` implies the full mandate. -/
theorem elementTypeMandate_ofElementTypeOK {f : ClassFacts}
    (hf : ∀ id, f.isComplete id = true ∧ f.isAbstract id = false) {t : CppType}
    (h : ElementTypeOK t) : ElementTypeMandate f t :=
  ⟨h.1, h.2, fun id _ => hf id⟩

/-- `is_same_v<ElementType, typename AccessorPolicy::element_type>` as a
proposition on an `mdspan` specialization with element type `α`. -/
def SameElementType (m : Mdspan α) : Prop := AccessorPolicy.element_type m.acc = α

theorem sameElementType (m : Mdspan α) : m.SameElementType := rfl

/-- The three mandates of the class template as one structure
([mdspan.mdspan.overview]/2): the element type, the extents and the
agreement of the element types. -/
structure MdspanMandatesFull (f : ClassFacts) (m : Mdspan α) (t : CppType) : Prop where
  /-- `ElementType` mandate -/
  element : ElementTypeMandate f t
  /-- `Extents` is a specialization of `extents` -/
  extents : IsExtentsSpecialization m.map.ext
  /-- `is_same_v<ElementType, typename AccessorPolicy::element_type>` -/
  same_element : AccessorPolicy.element_type m.acc = α

/-- The full mandates imply the ones of `Mdspan.lean`. -/
theorem MdspanMandatesFull.toMandates {f : ClassFacts} {m : Mdspan α} {t : CppType}
    (h : MdspanMandatesFull f m t) : MdspanMandates m t := ⟨elementTypeOK_of_mandate h.element, h.extents⟩

/-- The default constructor preserves the full mandates. -/
theorem default_mandatesFull {f : ClassFacts} [Inhabited α] (map : LayoutMapping) (acc : AccessorPolicy α)
    (h0 : 0 < map.ext.rankDynamic) (hacc : DefaultConstructible (accessor_type α)) {t : CppType}
    (ht : ElementTypeMandate f t) (hv : map.ext.Valid) (hl : map.MeetsLayoutMappingReqs map.obs)
    (ha : AccessorPolicyOK acc) :
    MdspanMandatesFull f (default map acc h0 hacc) t ∧ LayoutPolicyOK (default map acc h0 hacc) ∧
      AccessorPolicyOK (default map acc h0 hacc).acc :=
  ⟨⟨ht, hv, rfl⟩, hl, ha⟩

/-! ### Trivial copyability ([mdspan.mdspan.overview]/5) -/

/-- A trivially copyable type ([basic.types.general]/2, [class.copy.ctor]): the
type has a bytewise copy of its object representation (`bitwiseCopy`, what
`std::memcpy` performs) and its copy/move construction and copy/move
assignment are *trivial*, i.e. each is that bytewise copy. -/
class TriviallyCopyable (β : Type) where
  /-- `memcpy` of an object of type `β`. -/
  bitwiseCopy : β → β
  /-- copy constructor -/
  copy : β → β
  /-- move constructor -/
  moveCtor : β → β
  /-- copy assignment operator: returns the value of the left operand afterwards -/
  assign : β → β → β
  /-- move assignment operator -/
  moveAssign : β → β → β
  /-- the copy constructor is trivial -/
  copy_trivial : ∀ x, copy x = bitwiseCopy x
  /-- the move constructor is trivial -/
  moveCtor_trivial : ∀ x, moveCtor x = bitwiseCopy x
  /-- the copy assignment operator is trivial -/
  assign_trivial : ∀ (x y : β), assign x y = bitwiseCopy y
  /-- the move assignment operator is trivial -/
  moveAssign_trivial : ∀ (x y : β), moveAssign x y = bitwiseCopy y

export TriviallyCopyable (bitwiseCopy)

/-- Every one of the four special members yields the same value. -/
theorem TriviallyCopyable.all_eq {β : Type} [TriviallyCopyable β] (x : β) :
    TriviallyCopyable.copy x = TriviallyCopyable.moveCtor x :=
  (TriviallyCopyable.copy_trivial x).trans (TriviallyCopyable.moveCtor_trivial x).symm

theorem TriviallyCopyable.assign_eq_moveAssign {β : Type} [TriviallyCopyable β] (x y : β) :
    TriviallyCopyable.assign x y = TriviallyCopyable.moveAssign x y :=
  (TriviallyCopyable.assign_trivial x y).trans (TriviallyCopyable.moveAssign_trivial x y).symm

/-- A type whose object representation is its value (every value is its own
bytes) with identity special members: the canonical trivially copyable type. -/
@[instance_reducible] def triviallyCopyableId (β : Type) : TriviallyCopyable β where
  bitwiseCopy := id
  copy := id
  moveCtor := id
  assign := fun _ y => y
  moveAssign := fun _ y => y
  copy_trivial := fun _ => rfl
  moveCtor_trivial := fun _ => rfl
  assign_trivial := fun _ _ => rfl
  moveAssign_trivial := fun _ _ => rfl

instance triviallyCopyableNat : TriviallyCopyable Nat := triviallyCopyableId Nat

/-- `LayoutMapping` is a record of values in the model; it is trivially copyable. -/
instance triviallyCopyableLayoutMapping : TriviallyCopyable LayoutMapping := triviallyCopyableId LayoutMapping

/-- `data_handle_type` of `default_accessor` is a pointer; pointers are
trivially copyable. -/
instance triviallyCopyableDataHandle : TriviallyCopyable data_handle_type := triviallyCopyableId data_handle_type

/-- An accessor policy is a record of two functions; in the model its special
members are the identity, so it is trivially copyable. -/
instance triviallyCopyableAccessor : TriviallyCopyable (AccessorPolicy α) := triviallyCopyableId (AccessorPolicy α)

/-- [mdspan.mdspan.overview]/5: a specialization of `mdspan` is a trivially
copyable type if its `accessor_type`, `mapping_type`, and `data_handle_type`
are trivially copyable types. The special members of the `mdspan` are the
member-wise applications of the trivial special members of `acc_`, `map_`
and `ptr_`, and the bytewise copy of an `mdspan` is the member-wise bytewise
copy; triviality of the members makes each of the four the bytewise copy. -/
instance mdspanTriviallyCopyable {α : Type} [TriviallyCopyable (AccessorPolicy α)]
    [TriviallyCopyable LayoutMapping] [TriviallyCopyable data_handle_type] :
    TriviallyCopyable (Mdspan α) where
  bitwiseCopy m :=
    Mdspan.mk (bitwiseCopy m.acc) (bitwiseCopy m.map) (bitwiseCopy m.ptr)
  copy m :=
    Mdspan.mk (TriviallyCopyable.copy m.acc) (TriviallyCopyable.copy m.map) (TriviallyCopyable.copy m.ptr)
  moveCtor m :=
    Mdspan.mk (TriviallyCopyable.moveCtor m.acc) (TriviallyCopyable.moveCtor m.map)
      (TriviallyCopyable.moveCtor m.ptr)
  assign _ y :=
    Mdspan.mk (TriviallyCopyable.assign y.acc y.acc) (TriviallyCopyable.assign y.map y.map)
      (TriviallyCopyable.assign y.ptr y.ptr)
  moveAssign _ y :=
    Mdspan.mk (TriviallyCopyable.moveAssign y.acc y.acc) (TriviallyCopyable.moveAssign y.map y.map)
      (TriviallyCopyable.moveAssign y.ptr y.ptr)
  copy_trivial m := by
    show Mdspan.mk _ _ _ = Mdspan.mk _ _ _
    rw [TriviallyCopyable.copy_trivial, TriviallyCopyable.copy_trivial, TriviallyCopyable.copy_trivial]
  moveCtor_trivial m := by
    show Mdspan.mk _ _ _ = Mdspan.mk _ _ _
    rw [TriviallyCopyable.moveCtor_trivial, TriviallyCopyable.moveCtor_trivial, TriviallyCopyable.moveCtor_trivial]
  assign_trivial x y := by
    show Mdspan.mk _ _ _ = Mdspan.mk _ _ _
    rw [TriviallyCopyable.assign_trivial, TriviallyCopyable.assign_trivial, TriviallyCopyable.assign_trivial]
  moveAssign_trivial x y := by
    show Mdspan.mk _ _ _ = Mdspan.mk _ _ _
    rw [TriviallyCopyable.moveAssign_trivial, TriviallyCopyable.moveAssign_trivial,
      TriviallyCopyable.moveAssign_trivial]

/-- With the trivially copyable types of the model (whose bytewise copy is the
identity), the trivial copy of an `mdspan` is the member-wise copy, which is
the value itself. -/
theorem bitwiseCopy_mdspan {α : Type} (m : Mdspan α) :
    bitwiseCopy (β := Mdspan α) m = ⟨m.acc, m.map, m.ptr⟩ := rfl

theorem copy_mdspan_eq_mdspan_copy {α : Type} (m : Mdspan α) :
    TriviallyCopyable.copy (β := Mdspan α) m = Mdspan.copy m := rfl

/-- A trivial copy preserves every member of the view: the accessor, the
mapping (hence the extents) and the data handle. -/
theorem trivialCopy_preserves {α : Type} (m : Mdspan α) :
    (bitwiseCopy (β := Mdspan α) m).acc = m.acc ∧ (bitwiseCopy (β := Mdspan α) m).map = m.map ∧
      (bitwiseCopy (β := Mdspan α) m).ptr = m.ptr :=
  ⟨rfl, rfl, rfl⟩

/-- The bytewise copy of a trivially copyable `mdspan` reads the same elements
as the original. -/
theorem trivialCopy_get {α : Type} (m : Mdspan α) (buf : List α) (indices : List Nat)
    (h : m.map.ext.IsIndexIn indices) :
    (bitwiseCopy (β := Mdspan α) m).get buf indices h = m.get buf indices h := rfl

/-- [mdspan.mdspan.overview]/4 for the trivially copyable specialization: the
`CopySemantics` operations of `Mdspan.lean` are the trivial operations, i.e.
the bytewise copy, of the specialization. -/
theorem copySemantics_trivial {α : Type} (x y : Mdspan α) :
    CopySemantics.copy x = bitwiseCopy (β := Mdspan α) x ∧
      CopySemantics.move x = bitwiseCopy (β := Mdspan α) x ∧
      CopySemantics.assign x y = bitwiseCopy (β := Mdspan α) y ∧
      CopySemantics.move x = bitwiseCopy (β := Mdspan α) x :=
  ⟨rfl, rfl, rfl, rfl⟩

end Mdspan

end CppStd.Containers.Part12
