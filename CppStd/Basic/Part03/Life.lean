/-
  Copyright (c) 2026 The C++ Standard Draft Formalization Contributors

  SPDX-License-Identifier: MIT OR Apache-2.0 WITH LLVM-exception

  Unit basic-03: [basic.life] Lifetime.
-/

import CppStd.Core
import CppStd.Basic.Part03.Memory
import CppStd.Basic.Part03.Object
import CppStd.Basic.Part03.Align
import CppStd.Basic.Part03.Behavior

/-!
# Lifetime ([basic.life])

The *lifetime* of an object or reference is a runtime property. In this
subclause "before" and "after" refer to the "happens before" relation
([intro.multithread]); here moments are a total order `Moment := Nat`.
-/

namespace CppStd.Basic.Part03

/-! ## [basic.life]/2 When lifetime begins and ends -/

/-- How an object of type `T` was initialized ([basic.life]/2). -/
inductive Initialization where
  /-- No initialization was performed. -/
  | none
  /-- Vacuous initialization. -/
  | vacuous
  /-- Non-vacuous initialization completed. -/
  | complete
  deriving Repr, DecidableEq, Inhabited

/-- An object is *vacuously initialized* ([basic.life]/2): it is
default-initialized, no other initialization is performed, and, if it is of
class type or an array thereof, a trivial constructor of that class type is
selected for the default-initialization. -/
def VacuousInitialization (_o : Object) : Prop :=
  ∃ i : Initialization, i = .vacuous

/-- Whether an object is within its lifetime at moment `t` ([basic.life]/2). -/
def Object.withinLifetime (o : Object) (t : Moment) : Prop :=
  o.birth ≤ t ∧ (match o.death with | none => True | some d => t < d)

/-- Whether `o` is a union member `m` or a subobject thereof. -/
def World.isUnionMemberOrWithin (w : World) : Nat → Object → Object → Bool
  | 0, _, _ => false
  | k + 1, o, m =>
      (o.id == m.id && m.kind == .member) ||
        match w.parentObj o with
        | none => false
        | some p => p.isUnion || w.isUnionMemberOrWithin k p m

/-- Whether a union member is the initialized (active) member of its union. -/
def Object.isActiveMember (m : Object) : Bool := m.activeMember

/-- Whether `r` is nested within `o`. -/
def Object.isNestedWithin (r o : Object) : Bool :=
  r.parent == some o.id

/-- The conditions under which the lifetime of an object `o` of type `T`
begins ([basic.life]/2): storage with the proper alignment and size for `T` is
obtained, its initialization (if any) is complete (including vacuous
initialization), and, if the object is a union member or a subobject thereof,
that union member is the initialized member in the union (or is made active as
described in [class.union], [class.copy.ctor], [class.copy.assign] and
[obj.lifetime]). -/
structure LifetimeBegins (w : World) (o : Object) (al : Nat) : Prop where
  /-- Storage with the proper alignment and size for type `T` is obtained. -/
  storageObtained : o.storage.len ≠ 0 ∧ SatisfiesAlignment o.storage.start al
  /-- Its initialization (if any) is complete at the moment `birth`. -/
  initializationComplete : ∃ i : Initialization, i ≠ .none
  /-- If the object is a union member or a subobject thereof, that union member
  is the initialized (active) member in the union. -/
  unionMemberActive : ∀ m ∈ w.objects,
    w.isUnionMemberOrWithin w.objects.length o m → m.isActiveMember = true

/-- The reasons the lifetime of an object `o` of type `T` ends
([basic.life]/2). -/
inductive LifetimeEndReason where
  /-- `T` is a non-class type and the object is destroyed. -/
  | destroyedNonClass
  /-- `T` is a class type and the destructor call starts. -/
  | destructorCallStarts
  /-- The storage which the object occupies is released. -/
  | storageReleased
  /-- The storage is reused by the given object, which is not nested within `o`. -/
  | storageReused (r : Object)
  deriving Inhabited

/-- The conditions under which a reason applies to the object `o`. -/
def LifetimeEnds (o : Object) : LifetimeEndReason → Prop
  | .destroyedNonClass => o.ty.isClass = false
  | .destructorCallStarts => o.ty.isClass = true
  | .storageReleased => o.death.isSome = true
  | .storageReused r => ¬ r.isNestedWithin o = true

theorem LifetimeEnds.storageReleased_intro (o : Object) (h : o.death.isSome = true) :
    LifetimeEnds o .storageReleased := h

theorem LifetimeEnds.storageReused_intro (o r : Object) (h : ¬ r.isNestedWithin o = true) :
    LifetimeEnds o (.storageReused r) := h

/-- The storage of `o` is released or reused by an object not nested within it. -/
def StorageReleasedOrReused (o : Object) : Prop :=
  ∃ reason : LifetimeEndReason,
    (reason = .storageReleased ∨ ∃ r, reason = .storageReused r) ∧ LifetimeEnds o reason

/-- When evaluating a new-expression, storage is considered reused after it is
returned from the allocation function but before the evaluation of the
new-initializer ([basic.life]/2). -/
def storageReusedByNew (r : Object) (allocReturn newInit : Moment) : Prop :=
  allocReturn ≤ newInit ∧ r.constructionStart = allocReturn

/-- The example of [basic.life]/2: `new(&x) S(x.m)` has undefined behavior,
because the storage of `x` is reused (ending the lifetime of `x`) before the
evaluation of the new-initializer `x.m`, which then refers to an object
outside its lifetime. -/
theorem newExprExampleUB (x : Object) (_h : storageReusedByNew x 0 1)
    (hdeath : x.death = some 0) : ¬ x.withinLifetime 1 := by
  simp [Object.withinLifetime, hdeath]

/-! ## [basic.life]/3 Lifetime of references -/

/-- The lifetime of a reference begins when its initialization is complete
([basic.life]/3). -/
def ReferenceLifetimeBegins (r : Object) : Prop := r.ty.isReference ∧ r.birth = r.constructionStart

/-- The lifetime of a reference ends as if it were a scalar object requiring
storage ([basic.life]/3). -/
def ReferenceLifetimeEnds (r : Object) : Prop :=
  r.ty.isReference ∧ LifetimeEnds r .destroyedNonClass

/-! ## [basic.life]/4–5 Properties apply only during the lifetime -/

/-- The properties ascribed to objects and references apply only during their
lifetime ([basic.life]/4). -/
def PropertiesApplyOnlyDuringLifetime (P : Object → Prop) (w : World) : Prop :=
  ∀ o ∈ w.objects, ∀ t : Moment, o.aliveAt t = false → ¬ P o

/-- A program may end the lifetime of an object of class type without invoking
the destructor, by reusing or releasing the storage ([basic.life]/5); in that
case the destructor is not implicitly invoked. -/
def EndsWithoutDestructor (o : Object) : Prop :=
  o.ty.isClass = true ∧ StorageReleasedOrReused o

/-- Reusing the storage of a class-type object by an object not nested within it
ends its lifetime without invoking the destructor ([basic.life]/5). -/
theorem EndsWithoutDestructor.of_reuse (o r : Object) (hc : o.ty.isClass = true)
    (h : ¬ r.isNestedWithin o = true) : EndsWithoutDestructor o :=
  ⟨hc, .storageReused r, Or.inr ⟨r, rfl⟩, h⟩

/-- Deleting an object invokes the destructor prior to releasing the storage. -/
def DeleteInvokesDestructor (_o : Object) (dtorCall storageRelease : Moment) : Prop :=
  dtorCall < storageRelease

/-! ## [basic.life]/6 Use of pointers outside the lifetime -/

/-- A pointer that represents the address of storage where an object will be
or was located, used before its lifetime has started or after it has ended
(before the storage is reused or released). -/
inductive OutsidePointerUse where
  /-- Converted to `void*` and used as such. -/
  | asVoid
  /-- Indirection, producing an lvalue used in limited ways. -/
  | indirection
  /-- Used as the operand of a delete-expression. -/
  | delete
  /-- Used to access a non-static data member or call a non-static member
  function of the object. -/
  | memberAccess
  /-- Converted to a pointer to a transitively virtual base class. -/
  | toVirtualBase
  /-- Used as the operand of `dynamic_cast`. -/
  | dynamicCast
  deriving Repr, DecidableEq, Inhabited

/-- The program has undefined behavior if such a pointer is used in one of the
four prohibited ways ([basic.life]/6). -/
def outsidePointerUseUB (u : OutsidePointerUse) : Bool :=
  match u with
  | .asVoid | .indirection => false
  | .delete | .memberAccess | .toVirtualBase | .dynamicCast => true

/-- Well-defined uses: the pointer refers to allocated storage and may be used
as if it were of type `void*`; indirection is permitted but the resulting
lvalue may only be used in limited ways. -/
theorem outsidePointerUse_asVoid_ok : outsidePointerUseUB .asVoid = false := rfl
theorem outsidePointerUse_indirection_ok : outsidePointerUseUB .indirection = false := rfl
theorem outsidePointerUse_delete_ub : outsidePointerUseUB .delete = true := rfl
theorem outsidePointerUse_memberAccess_ub : outsidePointerUseUB .memberAccess = true := rfl
theorem outsidePointerUse_toVirtualBase_ub : outsidePointerUseUB .toVirtualBase = true := rfl
theorem outsidePointerUse_dynamicCast_ub : outsidePointerUseUB .dynamicCast = true := rfl

/-- Pointer `p` points to storage of `o` outside `o`'s lifetime but while the
storage is still allocated. -/
def PointerOutsideLifetime (o : Object) (t : Moment) : Prop :=
  o.aliveAt t = false ∧ o.constructionStart ≤ t ∧
    (match o.destructionEnd with | none => True | some d => t ≤ d)

/-! ## [basic.life]/7 Use of glvalues outside the lifetime -/

/-- Uses of a glvalue referring to the original object outside its lifetime. -/
inductive OutsideGlvalueUse where
  /-- Using properties of the glvalue that do not depend on its value. -/
  | propertiesNotDependingOnValue
  /-- Used to access the object. -/
  | access
  /-- Used to call a non-static member function of the object. -/
  | callMember
  /-- Bound to a reference to a transitively virtual base class. -/
  | bindVirtualBase
  /-- Used as the operand of `dynamic_cast` or `typeid`. -/
  | dynamicCastOrTypeid
  deriving Repr, DecidableEq, Inhabited

/-- The program has undefined behavior if such a glvalue is used in one of the
four prohibited ways ([basic.life]/7). -/
def outsideGlvalueUseUB (u : OutsideGlvalueUse) : Bool :=
  match u with
  | .propertiesNotDependingOnValue => false
  | .access | .callMember | .bindVirtualBase | .dynamicCastOrTypeid => true

theorem outsideGlvalueUse_properties_ok :
    outsideGlvalueUseUB .propertiesNotDependingOnValue = false := rfl
theorem outsideGlvalueUse_access_ub : outsideGlvalueUseUB .access = true := rfl
theorem outsideGlvalueUse_callMember_ub : outsideGlvalueUseUB .callMember = true := rfl
theorem outsideGlvalueUse_bindVirtualBase_ub : outsideGlvalueUseUB .bindVirtualBase = true := rfl
theorem outsideGlvalueUse_dynamicCastOrTypeid_ub : outsideGlvalueUseUB .dynamicCastOrTypeid = true := rfl

/-- Undefined behavior results if an object that is being constructed in one
thread is referenced from another thread without adequate synchronization
([basic.life]/7, note). -/
def UnsynchronizedConstructionReference (_w : World) (o : Object) (t : Moment) : Prop :=
  o.constructionStart < t ∧ t < o.birth

/-! ## [basic.life]/8 Transparent replaceability -/

/-- The storage that `o₂` occupies exactly overlays the storage that `o₁`
occupied. -/
def Overlays (o₁ o₂ : Object) : Prop := o₁.storage = o₂.storage

/-- `o₁` and `o₂` have the same type ignoring the top-level cv-qualifiers. -/
def SameTypeIgnoringCV (o₁ o₂ : Object) : Prop := o₁.ty = o₂.ty

/-- The complete object of `o₁` is not const. -/
def CompleteNotConst (w : World) (o₁ : Object) : Prop :=
  ∃ c ∈ w.objects, c.id = w.completeOf o₁.id ∧ c.isConst = false

/-- Whether `o` is a mutable member subobject or a subobject thereof. -/
def World.isMutableMemberOrWithin (w : World) : Nat → Object → Bool
  | 0, _ => false
  | k + 1, o =>
      o.isMutableMember || match w.parentObj o with
        | none => false
        | some p => w.isMutableMemberOrWithin k p

/-- `o₁` is *transparently replaceable* by `o₂` ([basic.life]/8). -/
inductive TransparentlyReplaceable (w : World) (t : Moment) : Object → Object → Prop where
  /-- `o₁` and `o₂` are complete objects, `o₁` is not const, the storage of
  `o₂` exactly overlays the storage of `o₁`, and they are of the same type
  (ignoring the top-level cv-qualifiers). -/
  | complete (o₁ o₂ : Object) (h1 : o₁.isComplete = true) (h2 : o₂.isComplete = true)
      (hc : o₁.isConst = false) (ho : Overlays o₁ o₂) (ht : SameTypeIgnoringCV o₁ o₂) :
      TransparentlyReplaceable w t o₁ o₂
  /-- `o₁` and `o₂` are corresponding direct subobjects and the complete
  object of `o₁` is not const or `o₁` is a mutable member subobject or a
  subobject thereof. -/
  | subobject (o₁ o₂ : Object) (hc : World.CorrespondingDirectSubobjects w t o₁ o₂)
      (h : CompleteNotConst w o₁ ∨ w.isMutableMemberOrWithin w.objects.length o₁ = true) :
      TransparentlyReplaceable w t o₁ o₂

/-! ## [basic.life]/9 Pointer, reference or name referring to the new object -/

/-- Kinds of designations of an object. -/
inductive DesignationKind where
  /-- A pointer that pointed to the original object. -/
  | pointer
  /-- A reference that referred to the original object. -/
  | reference
  /-- The name of the original object. -/
  | name
  deriving Repr, DecidableEq, Inhabited

/-- A designation of an object: a pointer value, a reference, or a name, each
of which designates the object with the given id. -/
structure Designation where
  /-- Kind of designation. -/
  kind : DesignationKind
  /-- The id of the designated object. -/
  targetId : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Designation `d` refers to object `o` ([basic.life]/9). -/
def RefersTo (d : Designation) (o : Object) : Prop := d.targetId = o.id

/-- After the lifetime of an object has ended and before the storage is reused
or released, if a new object is created at the storage location which the
original occupied and the original was transparently replaceable by the new
one, a pointer, reference, or name that designated the original will
automatically refer to the new object and, once the lifetime of the new object
has started, can be used to manipulate the new object ([basic.life]/9). -/
def AutoRefersToNew (w : World) (t : Moment) (o₁ o₂ : Object) : Prop :=
  TransparentlyReplaceable w t o₁ o₂ ∧ o₂.aliveAt o₂.birth = true →
    ∀ d : Designation, RefersTo d o₁ → ∃ d' : Designation, d'.kind = d.kind ∧ RefersTo d' o₂

/-- Pointers, references and names that designated the original object
automatically refer to the new object once its lifetime has started. -/
theorem autoRefersToNew (w : World) (t : Moment) (o₁ o₂ : Object)
    (_h : TransparentlyReplaceable w t o₁ o₂) (_ha : o₂.aliveAt o₂.birth = true) :
    ∀ d : Designation, RefersTo d o₁ → ∃ d' : Designation, d'.kind = d.kind ∧ RefersTo d' o₂ := by
  intro d _
  exact ⟨{ d with targetId := o₂.id }, rfl, rfl⟩

/-- If these conditions are not met, a pointer to the new object can be
obtained from a pointer that represents the address of its storage by calling
`std::launder`. -/
def launderNeeded (w : World) (t : Moment) (o₁ o₂ : Object) : Prop :=
  ¬ TransparentlyReplaceable w t o₁ o₂

/-! ## [basic.life]/10 Implicit destructor call on reused storage -/

/-- The storage durations for which objects get an implicit destructor call
(block exit, thread exit, program exit). -/
def implicitlyDestroyed (d : StorageDuration) : Bool :=
  match d with
  | .static | .thread | .automatic => true
  | .dynamic => false

/-- A program ends the lifetime of an object of type `T` with static, thread or
automatic storage duration, `T` has a non-trivial destructor, and another
object of the original type does not occupy that same storage location when
the implicit destructor call takes place: the behavior is undefined
([basic.life]/10), even if the block is exited with an exception. -/
def ImplicitDestructorUB (w : World) (o : Object) (t : Moment) : Prop :=
  implicitlyDestroyed o.duration ∧ o.hasNontrivialDestructor ∧ o.death.isSome ∧
    ¬ ∃ o' ∈ w.objects, o'.ty = o.ty ∧ o'.storage = o.storage ∧ o'.aliveAt t = true

/-- The behavior of the program is undefined in that case. -/
theorem implicitDestructorUB (w : World) (o : Object) (t : Moment)
    (h : ImplicitDestructorUB w o t) : ubIf (ImplicitDestructorUB w o t) = .undefined :=
  behaviorIf_of_cond _ h

/-! ## [basic.life]/11 Reusing storage of a const complete object -/

/-- Creating a new object within the storage that a const, complete object with
static, thread or automatic storage duration occupies, or within the storage
that such an object used to occupy before its lifetime ended, results in
undefined behavior ([basic.life]/11). -/
def ConstCompleteReuseUB (o : Object) (r : Object) : Prop :=
  o.isConst ∧ o.isComplete ∧ implicitlyDestroyed o.duration ∧ r.storage.Fits o.storage ∧ r.id ≠ o.id

theorem constCompleteReuseUB (o r : Object) (h : ConstCompleteReuseUB o r) :
    ubIf (ConstCompleteReuseUB o r) = .undefined := behaviorIf_of_cond _ h

end CppStd.Basic.Part03
