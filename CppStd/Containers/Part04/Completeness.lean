/-
Copyright (c) 2026 The C++ Standards Committee formalization contributors.
SPDX-License-Identifier: CC-BY-NC-SA-4.0

Type completeness for the container class templates: the allocator
completeness requirements ([allocator.requirements.completeness]) and
[forward.list.overview]/5, which allows an incomplete element type `T` when
instantiating `forward_list<T, Allocator>` provided the allocator meets those
requirements, and requires `T` to be complete before any member of the
resulting specialization is referenced.

Completeness of a class type depends on the point of the program at which it
is asked ([basic.def.odr]), so the facts below are indexed by a flag saying
whether `T` is complete at the point of interest. The allocator completeness
requirements hold "whether or not `T` is complete", i.e. for both values of
the flag.
-/
import CppStd.Containers.Part04.ForwardList

namespace CppStd.Containers.Part04

universe u

/-! ## The allocator completeness requirements ([allocator.requirements.completeness]) -/

/-- The member types of `allocator_traits<X>` ([allocator.traits]) other than
`value_type`. -/
inductive TraitsMemberType where
  /-- `allocator_traits<X>::pointer`. -/
  | pointer
  /-- `allocator_traits<X>::const_pointer`. -/
  | constPointer
  /-- `allocator_traits<X>::void_pointer`. -/
  | voidPointer
  /-- `allocator_traits<X>::const_void_pointer`. -/
  | constVoidPointer
  /-- `allocator_traits<X>::difference_type`. -/
  | differenceType
  /-- `allocator_traits<X>::size_type`. -/
  | sizeType
  /-- `allocator_traits<X>::propagate_on_container_copy_assignment`. -/
  | propagateOnCopyAssignment
  /-- `allocator_traits<X>::propagate_on_container_move_assignment`. -/
  | propagateOnMoveAssignment
  /-- `allocator_traits<X>::propagate_on_container_swap`. -/
  | propagateOnSwap
  /-- `allocator_traits<X>::is_always_equal`. -/
  | isAlwaysEqual
  /-- `allocator_traits<X>::rebind_alloc<U>`. -/
  | rebindAlloc (U' : CppType)
  /-- `allocator_traits<X>::rebind_traits<U>`. -/
  | rebindTraits (U' : CppType)
  deriving Inhabited

/-- The facts about an allocator class `X` for a type `T` that decide whether
`X` meets the allocator completeness requirements. Each field is indexed by
whether `T` is complete at the point considered. -/
structure AllocatorCompleteness (X : Type u) where
  /-- `X` is a complete type, given whether `T` is complete. -/
  allocatorComplete : Bool → Bool
  /-- Each member type of `allocator_traits<X>` other than `value_type` is a
  complete type, given whether `T` is complete. -/
  memberTypeComplete : TraitsMemberType → Bool → Bool

/-- [allocator.requirements.completeness]/1: `X` (an allocator class for `T`)
meets the allocator completeness requirements if, whether or not `T` is a
complete type, `X` is a complete type and all the member types of
`allocator_traits<X>` other than `value_type` are complete types. -/
def AllocatorCompleteness.meets (c : AllocatorCompleteness X) : Prop :=
  ∀ b : Bool, c.allocatorComplete b = true ∧ ∀ m, c.memberTypeComplete m b = true

/-- The default allocator `allocator<T>` meets the allocator completeness
requirements ([default.allocator.general]/4): it and all of its trait member
types are complete whether or not `T` is complete. -/
def defaultAllocatorCompleteness : AllocatorCompleteness Unit :=
  { allocatorComplete := fun _ => true
    memberTypeComplete := fun _ _ => true }

theorem defaultAllocatorCompleteness_meets : defaultAllocatorCompleteness.meets :=
  fun _ => ⟨rfl, fun _ => rfl⟩

/-- An allocator class template whose own definition, and the definitions of
its trait member types, depend on the completeness of `T`: e.g. one that
stores a `T` member. It does not meet the allocator completeness
requirements. -/
def dependentAllocatorCompleteness : AllocatorCompleteness Unit :=
  { allocatorComplete := fun b => b
    memberTypeComplete := fun _ b => b }

theorem dependentAllocatorCompleteness_not_meets :
    ¬ dependentAllocatorCompleteness.meets := by
  intro h
  have h0 := h false
  simp only [dependentAllocatorCompleteness] at h0
  exact Bool.noConfusion h0.1

/-- Completeness of the trait member types does not depend on which member
type is considered for an allocator meeting the requirements: all of them are
complete whether or not `T` is. -/
theorem AllocatorCompleteness.meets_iff (c : AllocatorCompleteness X) :
    c.meets ↔ (∀ b, c.allocatorComplete b = true) ∧ ∀ b m, c.memberTypeComplete m b = true := by
  constructor
  · intro h
    exact ⟨fun b => (h b).1, fun b m => (h b).2 m⟩
  · intro ⟨h1, h2⟩ b
    exact ⟨h1 b, h2 b⟩

/-- Meeting the requirements is inherited pointwise: an allocator whose
completeness facts imply those of an allocator meeting the requirements also
meets them. -/
theorem AllocatorCompleteness.meets_of_le {c d : AllocatorCompleteness X}
    (h : c.meets) (h1 : ∀ b, c.allocatorComplete b = true → d.allocatorComplete b = true)
    (h2 : ∀ m b, c.memberTypeComplete m b = true → d.memberTypeComplete m b = true) :
    d.meets := by
  intro b
  exact ⟨h1 b (h b).1, fun m => h2 m b ((h b).2 m)⟩

/-! ## Instantiating a container class template with `T` -/

/-- The facts about an instantiation of a container class template
`C<T, X>` at the point of instantiation: whether `T` is complete there, and
the allocator's completeness facts. -/
structure ContainerInstantiation (X : Type u) where
  /-- Whether `T` is a complete type at the point of instantiation. -/
  tComplete : Bool
  /-- The completeness facts of the allocator `X`. -/
  allocator : AllocatorCompleteness X

/-- [forward.list.overview]/5, first sentence: an incomplete type `T` may be
used when instantiating `forward_list` if the allocator meets the allocator
completeness requirements. Hence the instantiation is well-formed when `T` is
complete or the allocator meets the requirements, and ill-formed otherwise. -/
def forwardListInstantiationRequirement (i : ContainerInstantiation X) : Requirement :=
  { holds := i.tComplete = true ∨ i.allocator.meets
    onViolation := .illFormed }

/-- With the default allocator, `forward_list<T>` may be instantiated with an
incomplete `T`: the default allocator meets the allocator completeness
requirements. -/
theorem forwardListInstantiation_defaultAllocator (b : Bool) :
    (forwardListInstantiationRequirement
      { tComplete := b, allocator := defaultAllocatorCompleteness }).holds := by
  exact Or.inr defaultAllocatorCompleteness_meets

/-- With an allocator that does not meet the allocator completeness
requirements, `forward_list<T>` may be instantiated only when `T` is
complete. -/
theorem forwardListInstantiation_dependentAllocator (i : ContainerInstantiation Unit)
    (h : i.allocator = dependentAllocatorCompleteness) :
    (forwardListInstantiationRequirement i).holds ↔ i.tComplete = true := by
  constructor
  · intro hr
    cases hr with
    | inl hc => exact hc
    | inr hm =>
      rw [h] at hm
      exact absurd hm dependentAllocatorCompleteness_not_meets
  · intro hc; exact Or.inl hc

/-- [forward.list.overview]/5, second sentence: `T` shall be complete before
any member of the resulting specialization of `forward_list` is referenced. A
member reference is well-formed when the instantiation was permitted and `T`
is complete at the point of the reference. -/
structure MemberReference (X : Type u) where
  /-- The instantiation whose specialization's member is referenced. -/
  instantiation : ContainerInstantiation X
  /-- Whether `T` is a complete type at the point of the reference. -/
  tCompleteAtReference : Bool

/-- The requirement on a member reference: the instantiation is permitted and
`T` is complete when the member is referenced; otherwise the program is
ill-formed. -/
def memberReferenceRequirement (m : MemberReference X) : Requirement :=
  { holds := (forwardListInstantiationRequirement m.instantiation).holds ∧
      m.tCompleteAtReference = true
    onViolation := .illFormed }

/-- A well-formed member reference forces `T` to be complete at the point of
the reference. -/
theorem MemberReference.tComplete_of_holds {m : MemberReference X}
    (h : (memberReferenceRequirement m).holds) : m.tCompleteAtReference = true :=
  h.2

/-- A well-formed member reference forces the instantiation to have been
permitted with an allocator meeting the allocator completeness requirements
when `T` was incomplete at instantiation. -/
theorem MemberReference.allocator_meets_of_incomplete {m : MemberReference X}
    (h : (memberReferenceRequirement m).holds) (hi : m.instantiation.tComplete = false) :
    m.instantiation.allocator.meets := by
  have h1 := (h.1 : (forwardListInstantiationRequirement m.instantiation).holds)
  cases h1 with
  | inl hc => rw [hi] at hc; exact Bool.noConfusion hc
  | inr hm => exact hm

/-- The classic recursive use permitted by [forward.list.overview]/5: a node
type instantiated as `forward_list<Node>` while incomplete, whose members are
referenced once `Node` is complete, is well-formed. -/
theorem memberReference_defaultAllocator :
    (memberReferenceRequirement
      { instantiation := ⟨false, defaultAllocatorCompleteness⟩,
        tCompleteAtReference := true }).holds :=
  ⟨Or.inr defaultAllocatorCompleteness_meets, rfl⟩

/-- Referencing a member while `T` is still incomplete is ill-formed, even
though the instantiation itself was permitted. -/
theorem memberReference_incomplete_not_holds (c : AllocatorCompleteness X) :
    ¬ (memberReferenceRequirement
        { instantiation := ⟨false, c⟩, tCompleteAtReference := false }).holds := by
  intro h
  exact Bool.noConfusion h.2

/-- Once a member has been referenced, `T` is complete; a later re-instantiation
of the same specialization therefore has a complete `T` and is permitted
whatever the allocator. -/
theorem reinstantiation_after_member_reference {m : MemberReference X}
    (h : (memberReferenceRequirement m).holds) :
    (forwardListInstantiationRequirement
      { tComplete := m.tCompleteAtReference, allocator := m.instantiation.allocator }).holds := by
  exact Or.inl h.2

/-! ## The abstract model and completeness -/

/-- The abstract state `ForwardListState α X` models a specialization of
`forward_list<T, X>` whose members are referenced (elements are stored, so
their type is used). Such a reference requires `T` to be complete, so every
state carries the completeness of `T` at the reference: the reference
associated with a state is the one with `tCompleteAtReference := true`. -/
def ForwardListState.memberReference (i : ContainerInstantiation X)
    (_s : ForwardListState α X) : MemberReference X :=
  { instantiation := i, tCompleteAtReference := true }

/-- Referencing a member through an abstract state is well-formed exactly when
the instantiation was permitted. -/
theorem ForwardListState.memberReference_holds (i : ContainerInstantiation X)
    (s : ForwardListState α X) :
    (memberReferenceRequirement (s.memberReference i)).holds ↔
      (forwardListInstantiationRequirement i).holds := by
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, rfl⟩

/-- For a state built with the default allocator from any element sequence, the
member reference is well-formed even though the element type was incomplete at
instantiation: this is the `struct Node { std::forward_list<Node> children; }`
idiom. -/
theorem ForwardListState.memberReference_default (xs : List α) :
    (memberReferenceRequirement
      ((⟨xs, ()⟩ : ForwardListState α Unit).memberReference
        ⟨false, defaultAllocatorCompleteness⟩)).holds :=
  ⟨Or.inr defaultAllocatorCompleteness_meets, rfl⟩

/-- For a state built with the dependent allocator, the member reference is
well-formed only if `T` was already complete at instantiation. -/
theorem ForwardListState.memberReference_dependent (xs : List α) (b : Bool) :
    (memberReferenceRequirement
      ((⟨xs, ()⟩ : ForwardListState α Unit).memberReference
        ⟨b, dependentAllocatorCompleteness⟩)).holds ↔ b = true := by
  simp only [ForwardListState.memberReference, memberReferenceRequirement,
    forwardListInstantiationRequirement]
  constructor
  · intro h
    cases h.1 with
    | inl hc => exact hc
    | inr hm =>
      have h0 := hm false
      simp only [dependentAllocatorCompleteness] at h0
      exact Bool.noConfusion h0.1
  · intro hb; exact ⟨Or.inl hb, trivial⟩

#guard (forwardListInstantiationRequirement
    { tComplete := false, allocator := defaultAllocatorCompleteness }).onViolation = .illFormed
#guard dependentAllocatorCompleteness.allocatorComplete false = false
#guard defaultAllocatorCompleteness.memberTypeComplete .pointer false = true

end CppStd.Containers.Part04
