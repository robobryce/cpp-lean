import CppStd.Threads.Part08.Exec
import CppStd.Threads.Part08.Protectable
import CppStd.Threads.Part08.RcuBase

/-!
# [saferecl.hp] Hazard pointers

This module formalizes the hazard-pointer half of [saferecl]:
[saferecl.hp.general] (hazard pointers, protection epochs, retirement,
reclamation and possibly-reclaimable objects), the `<hazard_pointer>` synopsis
([hazard.pointer.syn]), `hazard_pointer_obj_base<T, D>` ([saferecl.hp.base]),
the class `hazard_pointer` ([saferecl.hp.holder]) and its non-member
functions ([saferecl.hp.holder.nonmem]).

Hazard-protectable types themselves are defined in `CppStd.Threads.Part08.Protectable`
(`isHazardProtectable`).
-/

/-! ## [saferecl.hp.general] General -/

namespace CppStd.Threads.Part08

theorem Option.eq_none_of_ne_some {α : Type} {o : Option α} (h : ∀ a, o ≠ some a) : o = none := by
  cases o with
  | none => rfl
  | some a => exact absurd rfl (h a)

/-- Identity of a hazard pointer: hazard pointers are created and destroyed
and are distinct from the `hazard_pointer` objects that own them. -/
abbrev HpId := Nat

/-- Complexity classes used in this unit ([complexity]). -/
inductive Complexity where
  | constant
  | linear
  | unspecified
  deriving Repr, DecidableEq

/-- Constant complexity. -/
abbrev ConstantComplexity := Complexity

/-- [saferecl.hp.general]/1: a hazard pointer is a single-writer multi-reader
pointer: only the owner thread sets its value, while any number of threads
may read it. Its value is a pointer or a null pointer value (`none`), and it
is owned by at most one thread at any time. -/
structure HazardPointer where
  /-- Identity. -/
  id : HpId
  /-- The value: `some p` points to `p`; `none` is a null pointer value. -/
  value : Option Pointer
  /-- The unique owner thread, if the hazard pointer is owned. -/
  owner : Option ThreadId
  deriving Repr

/-- [saferecl.hp.general]/1: single-writer: only the owner sets the value. A
write `w` to hazard pointer `h` in execution `x` is performed by the owner. -/
def SingleWriter (x : Execution) (w : Eval) (h : HazardPointer) (writesTo : Eval → HpId → Bool)
    (ownerAt : Eval → HpId → Option ThreadId) : Prop :=
  writesTo w h.id → ownerAt w h.id = some (x.thread w) ∧ h.owner = ownerAt w h.id

/-- [saferecl.hp.general]/3: a protection epoch of hazard pointer `h`: the time
span between an evaluation that initiates it (`start`) and the evaluation
ending it (`stop`, `none` while ongoing). During the epoch `h` is either
associated with a hazard-protectable object (`assoc = some p`) or unassociated. -/
structure ProtectionEpoch where
  /-- The hazard pointer whose epoch this is. -/
  hp : HpId
  /-- The evaluation initiating the epoch: creation, or a change of association. -/
  start : Eval
  /-- `some p`: associated with `*p`; `none`: unassociated. -/
  assoc : Option Pointer
  /-- The evaluation ending the epoch, if it has ended. -/
  stop : Option Eval := none
  deriving Repr

/-- The epoch has ended by evaluation `e`. -/
def ProtectionEpoch.endedBy (E : ProtectionEpoch) (e : Eval) : Prop := E.stop = some e

/-- The epoch is ongoing (has not ended). -/
def ProtectionEpoch.ongoing (E : ProtectionEpoch) : Prop := E.stop = none

/-- `E2` succeeds `E`: the change of association initiates `E2` and ends `E`
at the same evaluation ([saferecl.hp.general]/3). -/
def ProtectionEpoch.succ (E E' : ProtectionEpoch) : Prop := E.stop = some E'.start

/-- [saferecl.hp.general]/3: the time span between creation and destruction of
a hazard pointer `h` is partitioned into a series of protection epochs. The
epochs of `h` listed consecutively, with `prevEnd` the end of the epoch
preceding the head (`none` when the head is the first epoch, which begins upon
creation with `h` unassociated). -/
inductive EpochChain (h : HpId) : Option Eval → List ProtectionEpoch → Prop where
  /-- No epochs (`Es` is empty): `e` is the destruction, if the hazard
  pointer was destroyed. -/
  | nil (e : Option Eval) (Es : List ProtectionEpoch) (hnil : Es = []) : EpochChain h e Es
  /-- The last epoch is ongoing (or ended by the destruction `e`). -/
  | ongoing (E : ProtectionEpoch) (prevEnd : Option Eval) (hE : E.hp = h)
      (hprev : prevEnd = some E.start ∨ (prevEnd = none ∧ E.assoc = none)) :
      EpochChain h prevEnd [E]
  /-- Consecutive epochs: `E` ends exactly where `E'` begins. -/
  | cons (E E' : ProtectionEpoch) (Es : List ProtectionEpoch) (prevEnd : Option Eval)
      (hE : E.hp = h) (hprev : prevEnd = some E.start ∨ (prevEnd = none ∧ E.assoc = none))
      (hlink : E.succ E') (hrest : EpochChain h (some E'.start) (E' :: Es)) :
      EpochChain h prevEnd (E :: E' :: Es)

/-- [saferecl.hp.general]/3: upon creation a hazard pointer is unassociated:
the first epoch of a chain that starts at creation is unassociated. -/
theorem EpochChain.first_unassociated {h : HpId} {Es : List ProtectionEpoch}
    (hc : EpochChain h none Es) : ∀ E, Es.head? = some E → E.assoc = none := by
  refine EpochChain.rec (motive := fun prev Es _ => prev = none → ∀ E, Es.head? = some E → E.assoc = none)
    ?_ ?_ ?_ hc rfl
  · intro _ Es hnil _ E hE
    rw [hnil] at hE
    cases hE
  · intro E prevEnd hE hprev hnone E' hE'
    rw [List.head?_cons, Option.some.injEq] at hE'
    subst hE'
    rcases hprev with h | ⟨_, h⟩
    · exact absurd (hnone ▸ h) (by simp)
    · exact h
  · intro E E' Es prevEnd hE hprev _ _ _ hnone E'' hE''
    rw [List.head?_cons, Option.some.injEq] at hE''
    subst hE''
    rcases hprev with h | ⟨_, h⟩
    · exact absurd (hnone ▸ h) (by simp)
    · exact h

/-- Every epoch in a chain of `h` belongs to `h`. -/
theorem EpochChain.mem_hp {h : HpId} {prev : Option Eval} {Es : List ProtectionEpoch}
    (hc : EpochChain h prev Es) : ∀ E ∈ Es, E.hp = h := by
  refine EpochChain.rec (motive := fun _ Es _ => ∀ E ∈ Es, E.hp = h) ?_ ?_ ?_ hc
  · intro _ Es hnil E hE
    rw [hnil] at hE
    cases hE
  · intro E _ hE _ E' hE'
    rcases List.mem_cons.mp hE' with rfl | hE'
    · exact hE
    · exact absurd hE' (by simp)
  · intro E E' Es _ hE _ _ _ ih E'' hE''
    rcases List.mem_cons.mp hE'' with rfl | htail
    · exact hE
    · exact ih _ htail

/-- Adjacent pairs of a list satisfy a relation. -/
inductive Adjacent (R : α → α → Prop) : List α → Prop where
  | nil : Adjacent R []
  | single (a : α) : Adjacent R [a]
  | cons (a b : α) (l : List α) (h : R a b) (hl : Adjacent R (b :: l)) : Adjacent R (a :: b :: l)

theorem Adjacent.of_cons {R : α → α → Prop} {a b : α} {l : List α} (h : Adjacent R (a :: b :: l)) :
    R a b := by
  cases h with
  | cons _ _ _ h _ => exact h

/-- Consecutive epochs of a chain are linked: each epoch ends exactly where
the next begins ([saferecl.hp.general]/3). -/
theorem EpochChain.adjacent {h : HpId} {prev : Option Eval} {Es : List ProtectionEpoch}
    (hc : EpochChain h prev Es) : Adjacent ProtectionEpoch.succ Es := by
  refine EpochChain.rec (motive := fun _ Es _ => Adjacent ProtectionEpoch.succ Es) ?_ ?_ ?_ hc
  · intro _ Es hnil
    rw [hnil]
    exact .nil
  · intro E _ _ _
    exact .single E
  · intro E E' Es _ _ _ hlink _ ih
    exact .cons E E' Es hlink ih

theorem EpochChain.succ_of_cons {h : HpId} {prev : Option Eval} {E E' : ProtectionEpoch} {Es}
    (hc : EpochChain h prev (E :: E' :: Es)) : E.succ E' :=
  Adjacent.of_cons hc.adjacent

/-- [saferecl.hp.general]/4: an object `x` of hazard-protectable type is
retired with a deleter of type `D` when `hazard_pointer_obj_base<T, D>::retire`
is invoked on `x`; the retirement evaluation, if any. -/
def RetiredAt (retiredIn : Pointer → Option Eval) (X : Pointer) (R : Eval) : Prop :=
  retiredIn X = some R

/-- [saferecl.hp.general]/4: any given object shall be retired at most once. -/
def RetiredAtMostOnce (retireCalls : List (Pointer × Eval)) : Prop :=
  ∀ p e₁ e₂, (p, e₁) ∈ retireCalls → (p, e₂) ∈ retireCalls → e₁ = e₂

/-- [saferecl.hp.general]/5: a retired object `x` is reclaimed by invoking its
deleter with a pointer to `x`. -/
structure Reclamation (D : Type) (ops : DeleterOps D) where
  /-- The object reclaimed. -/
  obj : Pointer
  /-- The evaluation invoking the deleter. -/
  eval : Eval
  /-- The deleter invoked, with a pointer to `obj`. -/
  del : D


/-- [saferecl.hp.general]/5: the behavior is undefined if the invocation of
the deleter exits via an exception. -/
def reclaimBehavior (D : Type) (ops : DeleterOps D) (r : Reclamation D ops) : BehaviorClass :=
  match ops.call r.del r.obj with
  | .throws _ => .undefined
  | _ => .defined

theorem reclaimBehavior_throws (D : Type) (ops : DeleterOps D) (r : Reclamation D ops) (e : Exception)
    (h : ops.call r.del r.obj = .throws e) : reclaimBehavior D ops r = .undefined := by
  simp [reclaimBehavior, h]

theorem reclaimBehavior_ok (D : Type) (ops : DeleterOps D) (r : Reclamation D ops)
    (h : (ops.call r.del r.obj).isOk = true) : reclaimBehavior D ops r = .defined := by
  simp only [reclaimBehavior]
  cases hc : ops.call r.del r.obj with
  | ok _ => rfl
  | throws _ =>
      rw [hc] at h
      simp [Outcome.isOk] at h

/-- The epoch `E` of some hazard pointer began by an evaluation of
`try_protect` with argument `src`, whose atomic load is `L` ([saferecl.hp.general]/6). -/
structure BegunByTryProtect (x : Execution) (E : ProtectionEpoch) (src : MemLoc) (L : Eval) : Prop where
  /-- `L` is the atomic load `src.load(memory_order::acquire)` of the `try_protect` evaluation that began `E`. -/
  load : x.loc L = some src ∧ x.isAtomic L = true ∧ x.modifies L = false
  /-- `E` is the epoch started by the `reset_protection(old)` of that
  `try_protect` call, which is sequenced before the load `L`. -/
  begun : x.sb E.start L = true

/-- [saferecl.hp.general]/6: the conditions on an epoch `E` associated with
`x` (retired in `R`) for `x` to be possibly-reclaimable with respect to `A`. -/
structure EpochCondition (x : Execution) (R A : Eval) (E : ProtectionEpoch) : Prop where
  /-- If the beginning of `E` happens before `R`, the end of `E` strongly
  happens before `A`. -/
  begunBefore : x.hb E.start R = true → ∃ e, E.endedBy e ∧ x.shb e A = true
  /-- If `E` began by an evaluation of `try_protect` with argument `src` with
  labelled load `L`: if there is an atomic modification `B` on `src` such that
  `L` observes a modification modification-ordered before `B` and `B` happens
  before `x` is retired, the end of `E` strongly happens before `A`. -/
  viaSource : ∀ (src : MemLoc) (L : Eval) (B : Eval),
      BegunByTryProtect x E src L →
      x.loc B = some src → x.isAtomic B = true → x.modifies B = true →
      (∃ M, x.observes L = some M ∧ x.mo M B = true) →
      x.hb B R = true →
      ∃ e, E.endedBy e ∧ x.shb e A = true

/-- [saferecl.hp.general]/6: an object `x` of hazard-protectable type is
possibly-reclaimable with respect to an evaluation `A` if `x` is not reclaimed,
`x` is retired in `R` and `A` does not happen before `R`, and every protection
epoch of every hazard pointer during which it is associated with `x` satisfies
the two conditions of [saferecl.hp.general]/6. -/
structure PossiblyReclaimable (x : Execution) (X : Pointer) (A : Eval) (R : Eval)
    (retiredIn : Pointer → Option Eval) (reclaimed : Pointer → List Eval)
    (epochs : List ProtectionEpoch) : Prop where
  /-- `x` is not reclaimed (at `A`). -/
  notReclaimed : A ∉ reclaimed X
  /-- `x` is retired in `R`. -/
  retired : RetiredAt retiredIn X R
  /-- `A` does not happen before `R`. -/
  notBefore : x.hb A R = false
  /-- For all hazard pointers `h` and every protection epoch `E` of `h`
  during which `h` is associated with `x`. -/
  epochs : ∀ E ∈ epochs, E.assoc = some X → EpochCondition x R A E

/-- [saferecl.hp.general]/6, key consequence: an object protected by an epoch
that began before its retirement and has not ended strictly before `A` is not
possibly-reclaimable, hence (for a conforming reclaimer) not reclaimed. -/
theorem not_possiblyReclaimable_of_protected {x : Execution} {X : Pointer} {A R : Eval}
    {retiredIn : Pointer → Option Eval} {reclaimed : Pointer → List Eval} {epochs : List ProtectionEpoch}
    (E : ProtectionEpoch) (hE : E ∈ epochs) (hassoc : E.assoc = some X)
    (hbegun : x.hb E.start R = true)
    (hopen : ∀ e, E.endedBy e → x.shb e A = false) :
    ¬ PossiblyReclaimable x X A R retiredIn reclaimed epochs := by
  intro h
  obtain ⟨e, he, hshb⟩ := (h.epochs E hE hassoc).begunBefore hbegun
  exact absurd hshb (by rw [hopen e he]; simp)

/-- An object is not reclaimed at `A` if it is not possibly-reclaimable and
the reclaimer only reclaims possibly-reclaimable objects. -/
def ConformingReclaimer (x : Execution) (retiredIn : Pointer → Option Eval)
    (reclaimed : Pointer → List Eval) (epochs : List ProtectionEpoch) : Prop :=
  ∀ X A R, A ∈ reclaimed X → PossiblyReclaimable x X A R retiredIn reclaimed epochs

theorem protected_not_reclaimed {x : Execution} {X : Pointer} {A R : Eval}
    {retiredIn : Pointer → Option Eval} {reclaimed : Pointer → List Eval} {epochs : List ProtectionEpoch}
    (hconf : ConformingReclaimer x retiredIn reclaimed epochs)
    (E : ProtectionEpoch) (hE : E ∈ epochs) (hassoc : E.assoc = some X)
    (hbegun : x.hb E.start R = true)
    (hopen : ∀ e, E.endedBy e → x.shb e A = false) : A ∉ reclaimed X := by
  intro hmem
  exact not_possiblyReclaimable_of_protected E hE hassoc hbegun hopen (hconf X A R hmem)

/-- [saferecl.hp.general]/7: the number of possibly-reclaimable objects has an
unspecified bound; the bound may be a function of the number of hazard
pointers, the number of threads that retire objects, and the number of
threads that use hazard pointers. -/
def PossiblyReclaimableBoundClass : BehaviorClass := .unspecified

/-- The bound, as an implementation-provided function of the number of hazard
pointers, of threads that retire objects and of threads that use hazard
pointers (no value is constrained by the draft). -/
def PossiblyReclaimableBound (bound : Nat → Nat → Nat → Nat) (hazardPointers retiringThreads usingThreads : Nat) : Nat :=
  bound hazardPointers retiringThreads usingThreads

theorem possiblyReclaimableBound_unspecified : PossiblyReclaimableBoundClass = .unspecified := rfl

/-! ## [hazard.pointer.syn] Header `<hazard_pointer>` synopsis -/

/-- [hazard.pointer.syn]: the entities declared in namespace `std` by
`<hazard_pointer>`. -/
inductive HazardHeaderEntity where
  /-- `template<class T, class D = default_delete<T>> class hazard_pointer_obj_base;` -/
  | hazardPointerObjBase : HazardHeaderEntity
  /-- `class hazard_pointer;` -/
  | hazardPointer : HazardHeaderEntity
  /-- `hazard_pointer make_hazard_pointer();` -/
  | makeHazardPointer : HazardHeaderEntity
  /-- `void swap(hazard_pointer&, hazard_pointer&) noexcept;` -/
  | swapFunction : HazardHeaderEntity
  /-- `void make_hazard_pointer_batch(span<hazard_pointer>);` -/
  | makeHazardPointerBatch : HazardHeaderEntity
  /-- `void clear_hazard_pointer_batch(span<hazard_pointer>) noexcept;` -/
  | clearHazardPointerBatch : HazardHeaderEntity
  deriving Repr, DecidableEq

def hazardHeaderSynopsis : List HazardHeaderEntity :=
  [.hazardPointerObjBase, .hazardPointer, .makeHazardPointer, .swapFunction,
    .makeHazardPointerBatch, .clearHazardPointerBatch]

/-! ## [saferecl.hp.base] Class template `hazard_pointer_obj_base` -/

/-- [saferecl.hp.base]/1: `D` shall be a function object type for which, given
`d` of type `D` and `ptr` of type `T*`, `d(ptr)` is valid: modelled by
`DeleterOps.call` being total, and `T` by the type it deletes. -/
structure HpDeleterReqs (D : Type) (ops : DeleterOps D) (T : TypeName) : Prop where
  /-- `d(ptr)` is valid for every `d` and `ptr`: `call` is total. -/
  callValid : ∀ d : D, ∀ ptr : Pointer, ∃ o, ops.call d ptr = o

/-- [saferecl.hp.base]/3: `D` shall meet the requirements for
`Cpp17DefaultConstructible` and `Cpp17MoveAssignable`: modelled by the
presence of `default` and a total `moveAssign`. -/
structure HpDeleterTypeReqs (D : Type) (ops : DeleterOps D) : Type where
  /-- [cpp17.defaultconstructible] for `D`: `D()` is valid. The requirement
  is owned by the library clauses and is a parameter here. -/
  defaultConstructible : Prop
  /-- [cpp17.moveassignable]: `d = std::move(d2)` is valid. -/
  moveAssignable : ∀ target source : D, ∃ o, ops.moveAssign target source = o

/-- The move-assignment requirement holds for every `DeleterOps`: `moveAssign`
is total. -/
theorem hpDeleterMoveAssignable (D : Type) (ops : DeleterOps D) :
    ∀ target source : D, ∃ o, ops.moveAssign target source = o :=
  fun _ _ => ⟨_, rfl⟩

/-- State of a `hazard_pointer_obj_base<T, D>` subobject: the exposed `deleter`
and whether the complete object has been retired ([saferecl.hp.general]/4). -/
structure HpObjBaseState (D : Type) where
  /-- `D deleter;` (exposition only). -/
  deleter : D
  /-- Whether the complete object has been retired. -/
  retired : Bool := false
  deriving Repr

/-- The members of `hazard_pointer_obj_base<T, D>` ([saferecl.hp.base]): the
exposition-only `deleter`, public `retire`, and the defaulted special members. -/
structure HpObjBaseMembers (D : Type) where
  /-- `void retire(D d = D()) noexcept;` -/
  retireNoexcept : Bool := true
  /-- The exposition-only `D deleter;` is private. -/
  deleterPrivate : Bool := true
  /-- `hazard_pointer_obj_base() = default;` and the copy/move constructors
  and assignment operators are public (the default constructor protected),
  all defaulted and not deleted. -/
  specialMembersDefaulted : Bool := true
  /-- `~hazard_pointer_obj_base() = default;` -/
  destructorDefaulted : Bool := true
  deriving Repr

def hpObjBaseMembers : HpObjBaseMembers D :=
  { retireNoexcept := true, deleterPrivate := true, specialMembersDefaulted := true,
    destructorDefaulted := true }

/-- [saferecl.hp.base]/2: the behavior of a program that adds specializations
of `hazard_pointer_obj_base` is undefined. -/
def hpObjBaseProgramBehavior (addsSpecializations : Bool) : BehaviorClass :=
  if addsSpecializations then .undefined else .defined

/-- [saferecl.hp.base]/4: `T` may be an incomplete type; it shall be complete
before any member of the resulting specialization is referenced. -/
def CompleteBeforeHpMemberReference (_T : TypeName) (complete : Prop) (memberReferenced : Prop) : Prop :=
  memberReferenced → complete

/-- [saferecl.hp.base] `retire(d)`: Mandates and Preconditions. -/
structure HpRetirePre (T : ClassType) (D : Type) (ops : DeleterOps D)
    (this : BaseSubobject T) (s : HpObjBaseState D) (d : D) : Prop where
  /-- Mandates: `T` is a hazard-protectable type. -/
  protectable : isHazardProtectable T = true
  /-- Preconditions: `*this` is a base class subobject of an object `x` of
  type `T`. -/
  isBase : this.isBaseOf this.complete
  /-- Preconditions: `x` is not retired. -/
  notRetired : s.retired = false
  /-- Preconditions: move-assigning `d` to `deleter` does not exit via an
  exception. -/
  assignNoThrow : (ops.moveAssign s.deleter d).isOk = true

/-- [saferecl.hp.base] `retire(d)`: Effects: move-assigns `d` to `deleter`,
thereby setting it as the deleter of `x`, then retires `x`; may reclaim
possibly-reclaimable objects. -/
structure HpRetireEffect (D : Type) (x : Execution) (ops : DeleterOps D) (X : Pointer)
    (s s' : HpObjBaseState D) (retiredIn : Pointer → Option Eval) (R : Eval)
    (reclaimed reclaimed' : Pointer → List Eval) (epochs : List ProtectionEpoch) (d : D) : Prop where
  /-- `deleter = std::move(d)`. -/
  deleter' : ops.moveAssign s.deleter d = .ok s'.deleter
  /-- `x` is retired in `R` with the (new) deleter. -/
  retired' : s'.retired = true ∧ retiredIn X = some R
  /-- May reclaim possibly-reclaimable objects: every object reclaimed is
  possibly-reclaimable with respect to the reclamation evaluation. -/
  reclaim : ConformingReclaimer x retiredIn reclaimed' epochs


/-! ## [saferecl.hp.holder] Class `hazard_pointer` -/

/-! ### [saferecl.hp.holder.general] General -/

/-- The state of a `hazard_pointer` object: it is either empty or owns a
hazard pointer ([saferecl.hp.holder.general]/1). -/
structure Holder where
  /-- The hazard pointer owned, if any. -/
  owned : Option HpId
  deriving Repr, DecidableEq, Inhabited

/-- `*this` is empty: it does not own any hazard pointer. -/
def Holder.isEmpty (h : Holder) : Bool := h.owned.isNone

/-- `*this` owns a hazard pointer. -/
def Holder.owns (h : Holder) (p : HpId) : Prop := h.owned = some p

theorem empty_iff_not_owns {h : Holder} : h.isEmpty = true ↔ ∀ p, ¬ h.owns p := by
  constructor
  · intro he p hp
    have hp' : h.owned = some p := hp
    have he' : h.owned.isNone = true := he
    rw [hp'] at he'
    simp at he'
  · intro he
    show h.owned.isNone = true
    cases ho : h.owned with
    | none => rfl
    | some p => exact absurd (he p ho) (by simp)

/-- [saferecl.hp.holder.general]/1: each hazard pointer is owned by exactly
one object of type `hazard_pointer`. -/
def UniqueOwnership (owners : List Holder) : Prop :=
  ∀ p, (owners.filter fun h => h.owned == some p).length ≤ 1

/-- [saferecl.hp.holder.general]/1, Note: an empty `hazard_pointer` object is
different from one that owns an unassociated hazard pointer. -/
def Unassociated (assoc : HpId → Option Pointer) (h : Holder) : Prop :=
  ∃ p, h.owns p ∧ assoc p = none

theorem empty_not_unassociated {assoc : HpId → Option Pointer} {h : Holder}
    (hempty : h.isEmpty = true) : ¬ Unassociated assoc h := by
  rintro ⟨p, hp, _⟩
  exact (empty_iff_not_owns.mp hempty) p hp

/-- The members of `hazard_pointer` ([saferecl.hp.holder.general]). -/
structure HazardPointerMembers where
  /-- `hazard_pointer() noexcept;` -/
  defaultCtorNoexcept : Bool := true
  /-- `hazard_pointer(hazard_pointer&&) noexcept;` -/
  moveCtorNoexcept : Bool := true
  /-- `hazard_pointer& operator=(hazard_pointer&&) noexcept;` -/
  moveAssignNoexcept : Bool := true
  /-- `~hazard_pointer();` -/
  destructor : Bool := true
  /-- `bool empty() const noexcept;` -/
  emptyNoexcept : Bool := true
  /-- `template<class T> T* protect(const atomic<T*>& src) noexcept;` -/
  protectNoexcept : Bool := true
  /-- `template<class T> bool try_protect(T*& ptr, const atomic<T*>& src) noexcept;` -/
  tryProtectNoexcept : Bool := true
  /-- `template<class T> void reset_protection(const T* ptr) noexcept;` and
  `void reset_protection(nullptr_t = nullptr) noexcept;` -/
  resetProtectionNoexcept : Bool := true
  /-- `void swap(hazard_pointer&) noexcept;` -/
  swapNoexcept : Bool := true
  deriving Repr

def hazardPointerMembers : HazardPointerMembers := {}

/-- The world of hazard pointers: for every hazard pointer, its current
protection epoch (if it exists) and the epochs that have ended. -/
structure HpState where
  /-- The current (ongoing or just ended) epoch of each hazard pointer. -/
  current : HpId → Option ProtectionEpoch
  /-- The epochs that have ended. -/
  past : List ProtectionEpoch := []
  /-- The hazard pointers in existence, and their values. -/
  live : List HazardPointer := []

/-- [saferecl.hp.general]/3: creating hazard pointer `p` in evaluation `c`
(with a fresh identity) makes it unassociated. -/
def HpState.create (c : Eval) (p : HpId) (s : HpState) : HpState :=
  { s with
    current := fun q => if q = p then some ⟨p, c, none, none⟩ else s.current q
    live := s.live ++ [{ id := p, value := none, owner := none }] }

/-- [saferecl.hp.general]/3: changing the association of `p` to `a` in
evaluation `e` initiates a new protection epoch and ends the preceding one. -/
def HpState.associate (e : Eval) (p : HpId) (a : Option Pointer) (s : HpState) : HpState :=
  match s.current p with
  | some E => { s with
      past := s.past ++ [{ E with stop := some e }]
      current := fun q => if q = p then some ⟨p, e, a, none⟩ else s.current q }
  | none => s

/-- Destroying hazard pointer `p` in evaluation `e` ends its current epoch. -/
def HpState.destroy (e : Eval) (p : HpId) (s : HpState) : HpState :=
  match s.current p with
  | some E => { s with
      past := s.past ++ [{ E with stop := some e }]
      current := fun q => if q = p then none else s.current q
      live := s.live.filter fun h => h.id ≠ p }
  | none => s

theorem create_current (c : Eval) (p : HpId) (s : HpState) :
    (s.create c p).current p = some ⟨p, c, none, none⟩ := by
  show (if p = p then some ⟨p, c, none, none⟩ else s.current p) = _
  simp

theorem create_unassociated (c : Eval) (p : HpId) (s : HpState) :
    ((s.create c p).current p).bind ProtectionEpoch.assoc = none := by
  rw [create_current]
  rfl

theorem associate_current (e : Eval) (p : HpId) (a : Option Pointer) {s : HpState}
    {E : ProtectionEpoch} (hE : s.current p = some E) :
    (s.associate e p a).current p = some ⟨p, e, a, none⟩ := by
  show (match s.current p with
        | some E => { s with
            past := s.past ++ [{ E with stop := some e }]
            current := fun q => if q = p then some ⟨p, e, a, none⟩ else s.current q }
        | none => s).current p = _
  rw [hE]
  simp

/-- Associating a hazard pointer that has no current epoch does nothing. -/
theorem associate_current_none (e : Eval) (p : HpId) (a : Option Pointer) {s : HpState}
    (hE : s.current p = none) : (s.associate e p a).current p = none := by
  show (match s.current p with
        | some E => { s with
            past := s.past ++ [{ E with stop := some e }]
            current := fun q => if q = p then some ⟨p, e, a, none⟩ else s.current q }
        | none => s).current p = none
  rw [hE]
  exact hE

theorem associate_ends_epoch (e : Eval) (p : HpId) (a : Option Pointer) {s : HpState}
    {E : ProtectionEpoch} (hE : s.current p = some E) :
    ∃ E' ∈ (s.associate e p a).past, E' = { E with stop := some e } := by
  simp only [HpState.associate, hE]
  refine ⟨_, ?_, rfl⟩
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- `associate` to `none` is `reset_protection()`; associating to `some ptr`
is `reset_protection(ptr)` for a non-null `ptr` ([saferecl.hp.holder.mem]). -/
def HpState.resetProtection (e : Eval) (p : HpId) (ptr : Option Pointer) (s : HpState) : HpState :=
  s.associate e p ptr

/-- [saferecl.hp.holder.mem] `reset_protection(const T* ptr)`: if `ptr` is a
null pointer value, `reset_protection()` is invoked. -/
theorem resetProtection_null (e : Eval) (p : HpId) (s : HpState) :
    s.resetProtection e p none = s.associate e p none := rfl

/-! ### [saferecl.hp.holder.ctor] Constructors, destructor, and assignment -/

/-- [saferecl.hp.holder.ctor] `hazard_pointer() noexcept`: Ensures `*this` is
empty. -/
theorem defaultCtor_ensures : ({ owned := none } : Holder).isEmpty = true := by
  simp [Holder.isEmpty]

/-- [saferecl.hp.holder.ctor] `hazard_pointer(hazard_pointer&& other) noexcept`:
Ensures: if `other` is empty, `*this` is empty; otherwise `*this` owns the
hazard pointer originally owned by `other` and `other` is empty. -/
structure MoveCtorEnsures (other this : Holder) : Prop where
  /-- `*this` owns what `other` owned, if anything. -/
  owned : this.owned = other.owned
  /-- `other` is empty afterwards. -/
  otherEmpty : ({ owned := none } : Holder).isEmpty = true

theorem moveCtor_other_empty (other : Holder) (h : other.isEmpty = true) (he : MoveCtorEnsures other this) :
    this.isEmpty = true := by
  rw [Holder.isEmpty, MoveCtorEnsures.owned he]; exact h

theorem moveCtor_owns (p : HpId) (other : Holder) (h : other.owns p) (he : MoveCtorEnsures other this) :
    this.owns p := by
  rw [Holder.owns, MoveCtorEnsures.owned he]; exact h

/-- [saferecl.hp.holder.ctor] `~hazard_pointer()`: Effects: if `*this` is not
empty, destroys the hazard pointer owned by `*this`, thereby ending its
current protection epoch. -/
theorem destructor_ends_epoch (e : Eval) (h : Holder) (p : HpId) (_hp : h.owns p) {s : HpState}
    {E : ProtectionEpoch} (hE : s.current p = some E) :
    ∃ E' ∈ (s.destroy e p).past, E' = { E with stop := some e } := by
  simp only [HpState.destroy, hE]
  refine ⟨_, ?_, rfl⟩
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- [saferecl.hp.holder.ctor] `operator=(hazard_pointer&& other)`: Effects:
if `this == &other` is `true`, no effect; otherwise, if `*this` is not empty,
destroys the hazard pointer owned by `*this`, thereby ending its current
protection epoch. -/
structure MoveAssignEffect (self : Bool) (this other : Holder) (e : Option Eval) : Prop where
  /-- Self-assignment: no effect, no epoch is ended. -/
  selfAssign : self = true → e = none
  /-- Otherwise a non-empty `*this` destroys its hazard pointer (at `e`),
  ending its current protection epoch. -/
  ends : self = false → this.isEmpty = false → ∃ p, this.owns p ∧ e.isSome

/-- [saferecl.hp.holder.ctor] `operator=`: Ensures: if `other` was empty,
`*this` is empty; otherwise `*this` owns the hazard pointer originally owned
by `other`; if `this != &other`, `other` is empty. Returns `*this`. -/
structure MoveAssignEnsures (self : Bool) (otherBefore this' other' : Holder) : Prop where
  /-- `*this` owns what `other` owned. -/
  owned : this'.owned = otherBefore.owned
  /-- If `this != &other`, `other` is empty afterwards. -/
  otherEmpty : self = false → other'.isEmpty = true

theorem moveAssign_other_empty_ensures (self : Bool) (other this other' : Holder)
    (h : other.isEmpty = true) (he : MoveAssignEnsures self other this other') : this.isEmpty = true := by
  rw [Holder.isEmpty, MoveAssignEnsures.owned he]; exact h

theorem moveAssign_owns (self : Bool) (p : HpId) (other this other' : Holder)
    (h : other.owns p) (he : MoveAssignEnsures self other this other') : this.owns p := by
  rw [Holder.owns, MoveAssignEnsures.owned he]; exact h

/-! ### [saferecl.hp.holder.mem] Member functions -/

/-- [saferecl.hp.holder.mem] `bool empty() const noexcept`: Returns `true` if
and only if `*this` is empty. -/
def Holder.empty (h : Holder) : Bool := h.isEmpty

theorem empty_iff (h : Holder) : h.empty = true ↔ h.isEmpty = true := Iff.rfl

/-- [saferecl.hp.holder.mem] `try_protect(ptr, src)`: Mandates: `T` is a
hazard-protectable type; Expects: `*this` is not empty. -/
structure TryProtectPre (T : ClassType) (h : Holder) : Prop where
  /-- Mandates: `T` is a hazard-protectable type. -/
  protectable : isHazardProtectable T = true
  /-- Expects: `*this` is not empty. -/
  notEmpty : h.isEmpty = false

/-- [saferecl.hp.holder.mem] `try_protect(ptr, src)`: Effects: performs the
following steps in order: initializes `old` with `ptr`; evaluates
`reset_protection(old)`; assigns `src.load(memory_order::acquire)` to `ptr`;
if `old == ptr` is `false`, evaluates `reset_protection()`. Returns `old == ptr`. -/
structure TryProtectEffect (x : Execution) (h : Holder) (p : HpId) (src : MemLoc) (L : Eval)
    (old new : Pointer) (e₁ e₂ : Option Eval) (s₀ s₁ s₂ s₃ : HpState) : Prop where
  /-- `*this` owns `p` (Expects: not empty). -/
  owns : h.owns p
  /-- A hazard pointer that is owned has a current protection epoch: it was
  created with one and only its destruction ends it without starting a new one. -/
  hasEpoch : (s₀.current p).isSome = true
  /-- Step 2: `reset_protection(old)` at evaluation `e` ends the current epoch
  of `p` and associates `p` with `old`. -/
  resetOld : ∃ e, e₁ = some e ∧ s₁ = s₀.resetProtection e p (some old)
  /-- Step 3: `L` is the atomic load `src.load(memory_order::acquire)`, it
  reads `new`, and the load leaves the hazard pointer state unchanged. -/
  load : x.loc L = some src ∧ x.isAtomic L = true ∧ x.modifies L = false ∧ s₂ = s₁
  /-- Step 4: if `old == ptr` is `false`, `reset_protection()` is evaluated. -/
  resetIfChanged : old ≠ new → ∃ e, e₂ = some e ∧ s₃ = s₂.resetProtection e p none
  /-- If `old == ptr`, no further reset happens. -/
  noResetIfSame : old = new → e₂ = none ∧ s₃ = s₂
  /-- Steps are sequenced in order: `reset_protection(old)` (at `a`) is
  sequenced before the load `L`, which is sequenced before the optional
  `reset_protection()` (at `b`). -/
  sequenced : ∀ a b, e₁ = some a → e₂ = some b → x.sb a b = true

/-- The return value of `try_protect` is `old == ptr`. -/
def tryProtectResult (old new : Pointer) : Bool := old == new

theorem tryProtectResult_iff (old new : Pointer) : tryProtectResult old new = true ↔ old = new := by
  simp [tryProtectResult]

/-- After a successful `try_protect`, the hazard pointer is associated with
the returned pointer: `*ptr` is protected. -/
theorem try_protect_true_protects {x : Execution} {h : Holder} {p : HpId} {src : MemLoc} {L : Eval}
    {old new : Pointer} {e₁ e₂ : Option Eval} {s₀ s₁ s₂ s₃ : HpState}
    (he : TryProtectEffect x h p src L old new e₁ e₂ s₀ s₁ s₂ s₃)
    (hres : tryProtectResult old new = true) {E : ProtectionEpoch}
    (hE : s₀.current p = some E) : (s₃.current p).bind ProtectionEpoch.assoc = some old := by
  have hnew : old = new := (tryProtectResult_iff old new).mp hres
  obtain ⟨e, _, hr₁⟩ := he.resetOld
  obtain ⟨_, hnoreset⟩ := he.noResetIfSame hnew
  simp only [hnoreset, he.load.2.2.2, hr₁, HpState.resetProtection,
    associate_current e p (some old) hE]
  rfl

/-- After an unsuccessful `try_protect`, the hazard pointer is unassociated. -/
theorem try_protect_false_unassociated {x : Execution} {h : Holder} {p : HpId} {src : MemLoc} {L : Eval}
    {old new : Pointer} {e₁ e₂ : Option Eval} {s₀ s₁ s₂ s₃ : HpState}
    (he : TryProtectEffect x h p src L old new e₁ e₂ s₀ s₁ s₂ s₃)
    (hres : tryProtectResult old new = false) : (s₃.current p).bind ProtectionEpoch.assoc = none := by
  have hne : old ≠ new := by
    intro hEq
    rw [hEq] at hres
    simp [tryProtectResult] at hres
  obtain ⟨e, _, hr₂⟩ := he.resetIfChanged hne
  obtain ⟨e₁, _, hr₁⟩ := he.resetOld
  rw [he.load.2.2.2, hr₁] at hr₂
  rw [hr₂]
  simp only [HpState.resetProtection]
  cases h₀ : s₀.current p with
  | none =>
      have h1 := associate_current_none e₁ p (some old) h₀
      rw [associate_current_none e p none h1]
      rfl
  | some E =>
      have h1 := associate_current e₁ p (some old) h₀
      rw [associate_current e p none h1]
      rfl

/-- [saferecl.hp.holder.mem] `protect(src)`: Equivalent to
`T* ptr = src.load(memory_order::relaxed); while (!try_protect(ptr, src)) {} return ptr;`. -/
inductive ProtectLoop (x : Execution) (h : Holder) (p : HpId) (src : MemLoc) :
    Pointer → Pointer → HpState → HpState → Prop where
  /-- Zero iterations cannot happen: the loop body runs until success. -/
  | done (old new : Pointer) (L : Eval) (e₁ e₂ : Option Eval) (s₀ s₁ s₂ s₃ : HpState)
      (he : TryProtectEffect x h p src L old new e₁ e₂ s₀ s₁ s₂ s₃)
      (hres : tryProtectResult old new = true) : ProtectLoop x h p src old new s₀ s₃
  | iter (old new new' : Pointer) (L : Eval) (e₁ e₂ : Option Eval) (s₀ s₁ s₂ s₃ s₄ : HpState)
      (he : TryProtectEffect x h p src L old new e₁ e₂ s₀ s₁ s₂ s₃)
      (hres : tryProtectResult old new = false)
      (hrest : ProtectLoop x h p src new new' s₃ s₄) : ProtectLoop x h p src old new' s₀ s₄

/-- `protect` returns a pointer to an object that the hazard pointer is
associated with: the protection epoch started by the successful
`try_protect` protects `*ptr` until it ends. -/
theorem protect_protects {x : Execution} {h : Holder} {p : HpId} {src : MemLoc} {old new : Pointer}
    {s s' : HpState} (hp : ProtectLoop x h p src old new s s') :
    ∃ E, s'.current p = some E ∧ E.assoc = some new ∧ E.ongoing := by
  induction hp with
  | done old new L e₁ e₂ s₀ s₁ s₂ s₃ he hres =>
      have hnew : old = new := (tryProtectResult_iff old new).mp hres
      subst hnew
      obtain ⟨_, hr₂⟩ := he.noResetIfSame rfl
      obtain ⟨e, _, hr₁⟩ := he.resetOld
      rw [hr₂, he.load.2.2.2, hr₁, HpState.resetProtection]
      cases h₀ : s₀.current p with
      | none =>
          have h1 := he.hasEpoch
          rw [h₀] at h1
          simp at h1
      | some E₀ =>
          rw [associate_current e p (some old) h₀]
          exact ⟨⟨p, e, some old, none⟩, rfl, rfl, rfl⟩
  | iter old new new' L e₁ e₂ s₀ s₁ s₂ s₃ s₄ he hres _ ih => exact ih

/-- [saferecl.hp.holder.mem] `reset_protection(const T* ptr)`: Mandates: `T`
is hazard-protectable; Expects: `*this` is not empty; Effects: if `ptr` is a
null pointer value, invokes `reset_protection()`; otherwise associates the
hazard pointer owned by `*this` with `*ptr`, thereby ending the current
protection epoch. Complexity: constant. -/
structure ResetProtectionPtrSpec (T : ClassType) (h : Holder) (e : Eval) (p : HpId) (ptr : Option Pointer)
    (s s' : HpState) : Type where
  /-- Mandates: `T` is a hazard-protectable type. -/
  protectable : isHazardProtectable T = true
  /-- Expects: `*this` is not empty. -/
  notEmpty : h.owns p
  /-- Effects: the current epoch of `p` ends and `p` is associated with `ptr`
  (`none` for a null pointer value, i.e. `reset_protection()`). -/
  effect : s' = s.resetProtection e p ptr
  /-- Complexity: constant. -/
  complexity : Complexity := .constant

/-- [saferecl.hp.holder.mem] `reset_protection(nullptr_t = nullptr)`: Expects
`*this` is not empty; Ensures: the hazard pointer owned by `*this` is
unassociated. Complexity: constant. -/
theorem reset_protection_ensures_unassociated (e : Eval) (p : HpId) {s : HpState} {E : ProtectionEpoch}
    (hE : s.current p = some E) :
    ((s.resetProtection e p none).current p).bind ProtectionEpoch.assoc = none := by
  rw [resetProtection_null, associate_current e p none hE]; rfl

/-- [saferecl.hp.holder.mem] `swap(other)`: Effects: swaps the hazard pointer
ownership of this object with that of `other`; the owned hazard pointers, if
any, remain unchanged and continue to be associated with the objects they
were protecting; no protection epochs are ended or initiated. Complexity:
constant. -/
structure SwapEffect (a b a' b' : Holder) (s s' : HpState) : Type where
  /-- Ownership is exchanged. -/
  owned : a'.owned = b.owned ∧ b'.owned = a.owned
  /-- No protection epoch is ended or initiated: epochs unchanged. -/
  epochs : s'.current = s.current ∧ s'.past = s.past
  /-- Complexity: constant. -/
  complexity : Complexity := .constant

theorem swap_twice (a b a' b' : Holder) (h : SwapEffect a b a' b' s s') :
    ∃ h' : SwapEffect a' b' a b s s',
      h'.owned.1 = h.owned.2.symm ∧ h'.owned.2 = h.owned.1.symm ∧ h'.epochs = h.epochs :=
  ⟨⟨⟨h.owned.2.symm, h.owned.1.symm⟩, h.epochs, Complexity.constant⟩, rfl, rfl, rfl⟩

/-! ### [saferecl.hp.holder.nonmem] Non-member functions -/

/-- [saferecl.hp.holder.nonmem] `make_hazard_pointer()`: Effects: constructs
a hazard pointer; Returns: a `hazard_pointer` object that owns the
newly-constructed hazard pointer; Throws: may throw `bad_alloc` if memory
could not be allocated. -/
inductive MakeHazardPointerOutcome (c : Eval) (s : HpState) : Type where
  /-- Throws `bad_alloc`; no hazard pointer is constructed. -/
  | badAlloc : MakeHazardPointerOutcome c s
  /-- Constructs hazard pointer `p`, whose identity is fresh (not live in
  `s`), unassociated upon creation, and returns a holder owning it. -/
  | ok (p : HpId) (hfresh : p ∉ s.live.map HazardPointer.id) :
      MakeHazardPointerOutcome c s

/-- The holder returned by a successful `make_hazard_pointer` owns the newly
constructed hazard pointer, which is unassociated upon creation. -/
theorem make_hazard_pointer_owns (c : Eval) (s : HpState) (p : HpId) (_hf : p ∉ s.live.map HazardPointer.id) :
    Holder.owns { owned := some p } p ∧
      ((s.create c p).current p).bind ProtectionEpoch.assoc = none :=
  ⟨rfl, create_unassociated c p s⟩

/-- [saferecl.hp.holder.nonmem] `swap(a, b)`: Effects: equivalent to
`a.swap(b)`. -/
def swapFunctionEffect (a b a' b' : Holder) (s s' : HpState) : Type :=
  SwapEffect a b a' b' s s'

/-- The holders of `batch` after `make_hazard_pointer_batch` succeeds with
fresh hazard pointers `fresh`: every empty element becomes the owner of the
next fresh hazard pointer; non-empty elements are unchanged. -/
def fillEmpty : List Holder → List HpId → List Holder
  | [], _ => []
  | h :: t, p :: ps =>
      (if h.isEmpty then { owned := some p } else h) :: fillEmpty t (if h.isEmpty then ps else p :: ps)
  | _ :: _, [] => []

theorem fillEmpty_length (batch : List Holder) (fresh : List HpId) :
    (fillEmpty batch fresh).length ≤ batch.length := by
  induction batch generalizing fresh with
  | nil => simp [fillEmpty]
  | cons h t ih =>
      cases fresh with
      | nil => simp [fillEmpty]
      | cons p ps =>
          cases hh : h.isEmpty with
          | true => simp only [fillEmpty, hh, ↓reduceIte, List.length_cons]; exact Nat.succ_le_succ (ih ps)
          | false =>
              simp only [fillEmpty, hh, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              exact Nat.succ_le_succ (ih (p :: ps))

/-- Non-empty elements are unchanged by `fillEmpty`. -/
theorem fillEmpty_keep (h : Holder) (t : List Holder) (p : HpId) (ps : List HpId)
    (hne : h.isEmpty = false) :
    (fillEmpty (h :: t) (p :: ps)).head? = some h := by
  simp [fillEmpty, hne]

/-- [saferecl.hp.holder.nonmem] `make_hazard_pointer_batch(batch)`: Effects:
if an exception is thrown, there are no effects; otherwise, for each element
`e` of `batch` such that `e.empty()` is `true`, constructs a hazard pointer
and makes `e` the owner of that hazard pointer. Throws: `bad_alloc` if memory
for any of the newly-constructed hazard pointers could not be allocated. -/
inductive MakeBatchOutcome (c : Eval) (batch : List Holder) (s : HpState) : Type where
  /-- Throws `bad_alloc`: no effects. -/
  | badAlloc : MakeBatchOutcome c batch s
  /-- Success: `fresh` are the identities of the newly constructed (pairwise
  distinct, not live in `s`) hazard pointers, one per empty element of
  `batch`, and the elements become their owners. -/
  | ok (fresh : List HpId) (hlen : fresh.length = (batch.filter Holder.isEmpty).length)
      (hfresh : ∀ p ∈ fresh, p ∉ s.live.map HazardPointer.id)
      (hdist : fresh.Nodup) : MakeBatchOutcome c batch s

/-- Every element of the resulting batch owns a hazard pointer: each
formerly empty element owns a fresh one. -/
theorem fillEmpty_all_owners (batch : List Holder) (fresh : List HpId)
    (hlen : fresh.length = (batch.filter Holder.isEmpty).length) :
    ∀ h ∈ fillEmpty batch fresh, ∃ p, h.owns p := by
  induction batch generalizing fresh with
  | nil => intro h hE; simp [fillEmpty] at hE
  | cons a t ih =>
      rw [List.filter_cons] at hlen
      by_cases ha : Holder.isEmpty a = true
      · have hlen' : fresh.length = (a :: t.filter Holder.isEmpty).length := by
          rw [ha] at hlen; simpa using hlen
        cases fresh with
        | nil => simp at hlen'
        | cons p ps =>
            simp only [List.length_cons] at hlen'
            simp only [fillEmpty, ha, ↓reduceIte, List.mem_cons]
            intro h hE
            rcases hE with hE | htail
            · rw [hE]
              exact ⟨p, rfl⟩
            · exact ih ps (by omega) _ htail
      · simp only [Bool.not_eq_true] at ha
        have hlen' : fresh.length = (t.filter Holder.isEmpty).length := by
          rw [ha] at hlen; simpa using hlen
        cases fresh with
        | nil =>
            intro h hE
            rw [fillEmpty] at hE
            cases hE
        | cons p ps =>
            simp only [fillEmpty, ha, List.mem_cons]
            intro h hE
            rcases hE with hE | htail
            · rw [hE]
              cases ho : a.owned with
              | none => rw [Holder.isEmpty, ho] at ha; simp at ha
              | some q => exact ⟨q, ho⟩
            · exact ih (p :: ps) hlen' _ htail

/-- [saferecl.hp.holder.nonmem] `clear_hazard_pointer_batch(batch)`: Effects:
for each element `e` of `batch`, if `e.empty()` is `false`, destroys the
hazard pointer owned by `e` and makes `e` empty. -/
def clearBatch (batch : List Holder) : List Holder :=
  batch.map fun h => { h with owned := none }

theorem clearBatch_all_empty (batch : List Holder) : ∀ h ∈ clearBatch batch, h.isEmpty = true := by
  intro h hE
  induction batch with
  | nil => simp [clearBatch] at hE
  | cons a l ih =>
      rcases List.mem_cons.mp hE with h | htail
      · simp [h, Holder.isEmpty]
      · exact ih htail

theorem clearBatch_length (batch : List Holder) : (clearBatch batch).length = batch.length := by
  simp [clearBatch]

/-- Destroying hazard pointer `p` leaves the current epoch of every other
hazard pointer unchanged. -/
theorem destroy_keeps_other (e : Eval) (p q : HpId) (hne : p ≠ q) (s : HpState) :
    (s.destroy e p).current q = s.current q := by
  show (match s.current p with
        | some E => { s with
            past := s.past ++ [{ E with stop := some e }]
            current := fun r => if r = p then none else s.current r
            live := s.live.filter fun h => h.id ≠ p }
        | none => s).current q = s.current q
  cases h : s.current p with
  | some E =>
      show (if q = p then none else s.current q) = s.current q
      split
      case isTrue h' => exact absurd h'.symm hne
      case isFalse _ => rfl
  | none => rfl

/-- Clearing destroys exactly the hazard pointers that were owned by the
elements of the batch (each at evaluation `e`). -/
def clearBatchDestroys (e : Eval) : List Holder → HpState → HpState
  | [], s => s
  | h :: t, s =>
      match h.owned with
      | some p => clearBatchDestroys e t (s.destroy e p)
      | none => clearBatchDestroys e t s

/-- Hazard pointers not owned by any element of the batch keep their current
epoch when the batch is cleared. -/
theorem clearBatchDestroys_keeps_unowned (e : Eval) (batch : List Holder) (s : HpState) (q : HpId)
    (hq : ∀ h ∈ batch, h.owned ≠ some q) : (clearBatchDestroys e batch s).current q = s.current q := by
  induction batch generalizing s with
  | nil => rfl
  | cons a l ih =>
      rw [clearBatchDestroys]
      cases ho : a.owned with
      | none => exact ih s (fun h hh => hq h (List.mem_cons_of_mem _ hh))
      | some p =>
          have hne : p ≠ q := fun h => hq a (List.mem_cons_self ..) (h ▸ ho)
          rw [ih _ (fun h hh => hq h (List.mem_cons_of_mem _ hh)), destroy_keeps_other e p q hne]

/-- The example of [saferecl.hp.general]/8: `print_name` protects `*ptr`
from being reclaimed by `ptr->retire()` until the end of the protection
epoch: after `h.protect(name)` returns `ptr`, the hazard pointer of `h` is
associated with `ptr` in an ongoing epoch `E`, so as long as `E` began
before the retirement `R` of `*ptr`, `*ptr` is not reclaimed at any
evaluation `A` that the end of `E` does not strongly happen before. -/
theorem print_name_example {x : Execution} {h : Holder} {p : HpId} {src : MemLoc} {old new : Pointer}
    {s s' : HpState} (_hp : ProtectLoop x h p src old new s s')
    {retiredIn : Pointer → Option Eval} {reclaimed : Pointer → List Eval} {epochs : List ProtectionEpoch}
    (hconf : ConformingReclaimer x retiredIn reclaimed epochs) :
    ∀ E ∈ epochs, E.assoc = some new → ∀ R, RetiredAt retiredIn new R → x.hb E.start R = true →
      ∀ A, A ∉ reclaimed new ∨ ∃ e, E.endedBy e ∧ x.shb e A = true := by
  intro E hEe hassoc R _ hhb A
  by_cases hend : ∃ e, E.endedBy e ∧ x.shb e A = true
  · exact Or.inr hend
  · left
    refine protected_not_reclaimed hconf E hEe hassoc hhb ?_
    intro e he
    cases hb : x.shb e A with
    | false => rfl
    | true => exact absurd ⟨e, he, hb⟩ hend

/-- `Name` of the example is of hazard-protectable type. -/
example : isHazardProtectable Name = true := by decide

end CppStd.Threads.Part08
