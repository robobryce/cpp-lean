import CppStd.Core
import CppStd.Threads.Part08.Exec

/-!
# Protectable types ([saferecl.rcu.general]/2, [saferecl.hp.general]/2)

Both safe-reclamation techniques define "rcu-protectable" and
"hazard-protectable" with the same sentence, differing only in the base class
template (`rcu_obj_base<T, D>` or `hazard_pointer_obj_base<T, D>`), so the
definition is given once for a kind of base template and instantiated twice.
-/

namespace CppStd.Threads.Part08

/-- Access of a base class ([class.derived]). -/
inductive Access where
  | pub | prot | priv
  deriving Repr, DecidableEq, Inhabited

/-- The class types this unit names. Library class templates are modelled as
terms rather than `CppType.class_` so that specializations are compared
structurally. -/
inductive TypeName where
  /-- A class type identified by an `EntityId`. -/
  | cls (id : EntityId)
  /-- `rcu_obj_base<T, D>` ([saferecl.rcu.base]). -/
  | rcuObjBase (T D : TypeName)
  /-- `hazard_pointer_obj_base<T, D>` ([saferecl.hp.base]). -/
  | hazardPointerObjBase (T D : TypeName)
  /-- `default_delete<T>` ([default.delete]). -/
  | defaultDelete (T : TypeName)
  deriving Repr, DecidableEq, Inhabited

/-- One base-clause entry of a class ([class.derived]/?). -/
structure BaseClause where
  ty : TypeName
  access : Access := .pub
  virtual : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The subobject structure of a class type: base clauses and non-static
data members ([class.mem]). -/
structure ClassType where
  self : EntityId
  bases : List BaseClause := []
  members : List TypeName := []
  /-- Whether every special member function ([class.copy.ctor],
  [class.copy.assign], [class.move.ctor], [class.move.assign], [class.dtor])
  is defaulted and not deleted. -/
  specialMembersDefaulted : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- The two "object base" class templates of this subclause. -/
inductive ObjBaseKind where
  | rcu
  | hazard
  deriving Repr, DecidableEq, Inhabited

namespace ObjBaseKind

/-- The specialization `rcu_obj_base<T, D>` or `hazard_pointer_obj_base<T, D>`. -/
def template : ObjBaseKind → TypeName → TypeName → TypeName
  | .rcu, T, D => .rcuObjBase T D
  | .hazard, T, D => .hazardPointerObjBase T D

/-- Whether a type is a specialization of this template. -/
def isTemplate (k : ObjBaseKind) : TypeName → Bool
  | .rcuObjBase _ _ => k == .rcu
  | .hazardPointerObjBase _ _ => k == .hazard
  | _ => false

/-- Whether `ty` is `base<T, D>` for the fixed first argument `T`. -/
def matchesSelf (k : ObjBaseKind) (T : TypeName) : TypeName → Bool
  | .rcuObjBase X _ => k == .rcu && X == T
  | .hazardPointerObjBase X _ => k == .hazard && X == T
  | _ => false

theorem matchesSelf_iff (k : ObjBaseKind) (T ty : TypeName) :
    k.matchesSelf T ty = true ↔ ∃ D, ty = k.template T D := by
  cases k <;> cases ty <;> simp [matchesSelf, template]

/-- The base classes of `C` that are specializations of this template. -/
def templateBases (k : ObjBaseKind) (C : ClassType) : List BaseClause :=
  C.bases.filter fun b => k.isTemplate b.ty

/-- The base of kind `k` when `C` has exactly one, otherwise `none`. -/
def objBase? (k : ObjBaseKind) (C : ClassType) : Option BaseClause :=
  match k.templateBases C with
  | [b] => some b
  | _ => none

/-- [saferecl.rcu.general]/2, [saferecl.hp.general]/2: a class type `T` is
protectable if it has exactly one base class of type `base<T, D>` for some
`D`, that base is public and non-virtual, and it has no base classes of type
`base<X, Y>` for any other combination `X`, `Y`. -/
def isProtectable (k : ObjBaseKind) (C : ClassType) : Bool :=
  match k.objBase? C with
  | some b => b.access == .pub && b.virtual == false &&
      k.matchesSelf (.cls C.self) b.ty
  | none => false

/-- Protectability means the template bases of `C` are exactly one public,
non-virtual base `base<T, D>` for some `D`: the draft's "exactly one ... for
some `D`" phrasing. In particular such a base is unique. -/
theorem isProtectable_iff (k : ObjBaseKind) (C : ClassType) :
    k.isProtectable C = true ↔
      ∃ D, k.templateBases C = [⟨k.template (.cls C.self) D, .pub, false⟩] := by
  constructor
  · intro h
    cases hl : k.templateBases C with
    | nil => simp [isProtectable, objBase?, hl] at h
    | cons b bs =>
      cases bs with
      | cons c cs => simp [isProtectable, objBase?, hl] at h
      | nil =>
        simp only [isProtectable, objBase?, hl, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨D, hD⟩ := (ObjBaseKind.matchesSelf_iff k _ _).mp h.2
        refine ⟨D, ?_⟩
        cases b with | mk bt ba bv =>
          have hbt : bt = k.template (TypeName.cls C.self) D := hD
          rw [hbt]
          simp_all
  · intro ⟨D, hD⟩
    simp only [isProtectable, objBase?, hD]
    exact (ObjBaseKind.matchesSelf_iff k _ _).mpr ⟨D, rfl⟩

/-- Uniqueness of the protectable base: if `C` is protectable, every template
base of `C` equals `base<T, D>` for the (unique) `D`. -/
theorem templateBases_unique (k : ObjBaseKind) (C : ClassType)
    (h : k.isProtectable C = true) :
    ∀ b ∈ k.templateBases C, ∃ D, b = ⟨k.template (.cls C.self) D, .pub, false⟩ := by
  obtain ⟨D, hD⟩ := (k.isProtectable_iff C).mp h
  intro b hb
  simp only [hD, List.mem_singleton] at hb
  exact ⟨D, hb⟩

end ObjBaseKind

open ObjBaseKind

/-- [saferecl.rcu.general]/2: a class type is rcu-protectable. -/
def isRcuProtectable (C : ClassType) : Bool := isProtectable .rcu C

/-- [saferecl.hp.general]/2: a class type is hazard-protectable. -/
def isHazardProtectable (C : ClassType) : Bool := isProtectable .hazard C

/-- An object is protectable if it is of protectable type. -/
def ObjectProtectable (k : ObjBaseKind) (C : ClassType) : Prop := k.isProtectable C = true

/-! ## Trivial copyability ([class.prop]) -/

/-- Minimal model of "trivially copyable" ([class.prop]/?, [basic.types]) for
the types this unit names: types outside the model are classified by `leaf`,
a class is trivially copyable when its special members are all defaulted and
not deleted and every base class and non-static data member is trivially
copyable, and an object-base class `base<T, D>` (whose only subobject is
`D deleter`, all special members defaulted) is trivially copyable exactly when
`D` is. -/
inductive TriviallyCopyable (leaf : TypeName → Prop) : TypeName → Prop where
  | leaf (t : TypeName) : leaf t → TriviallyCopyable leaf t
  | objBase (k : ObjBaseKind) (T D : TypeName) :
      TriviallyCopyable leaf D → TriviallyCopyable leaf (k.template T D)
  | cls (C : ClassType) : C.specialMembersDefaulted = true →
      (∀ b ∈ C.bases, TriviallyCopyable leaf b.ty) →
      (∀ m ∈ C.members, TriviallyCopyable leaf m) →
      TriviallyCopyable leaf (.cls C.self)

/-- [saferecl.rcu.base]/6: if `D` is trivially copyable, all specializations
of `rcu_obj_base<T, D>` are trivially copyable. -/
theorem rcuObjBase_trivially_copyable {leaf : TypeName → Prop} {T D : TypeName}
    (h : TriviallyCopyable leaf D) : TriviallyCopyable leaf (.rcuObjBase T D) :=
  TriviallyCopyable.objBase .rcu T D h

/-- [saferecl.hp.base] (synopsis): the same holds for `hazard_pointer_obj_base`,
whose special members are all defaulted as well. -/
theorem hazardPointerObjBase_trivially_copyable {leaf : TypeName → Prop} {T D : TypeName}
    (h : TriviallyCopyable leaf D) : TriviallyCopyable leaf (.hazardPointerObjBase T D) :=
  TriviallyCopyable.objBase .hazard T D h

/-- The class `Name` of the example in [saferecl.hp.general]/8: a complete
type deriving from `hazard_pointer_obj_base<Name>`. -/
def Name : ClassType where
  self := ⟨7⟩
  bases := [{ ty := TypeName.hazardPointerObjBase (.cls ⟨7⟩) (.defaultDelete (.cls ⟨7⟩)) }]

/-- The class `Node` used as a running example for RCU. -/
def Node : ClassType where
  self := ⟨3⟩
  bases := [{ ty := .rcuObjBase (.cls ⟨3⟩) (.defaultDelete (.cls ⟨3⟩)) },
    { ty := .cls ⟨9⟩, access := .prot }]
  members := [.cls ⟨9⟩]

example : isHazardProtectable Name = true := by decide
example : isRcuProtectable Node = true := by decide
example : isHazardProtectable Node = false := by decide

/-- Adding a second `rcu_obj_base` base (another combination `X`, `Y`) makes a
class not rcu-protectable. -/
example : isRcuProtectable { Node with bases :=
    Node.bases ++ [{ ty := .rcuObjBase (.cls ⟨1⟩) (.cls ⟨2⟩) }] } = false := by decide

/-- A private or virtual base is not protecting. -/
example : isHazardProtectable { Name with bases :=
    [{ Name.bases.head! with access := Access.priv }] } = false := by decide
example : isHazardProtectable { Name with bases :=
    [{ Name.bases.head! with virtual := true }] } = false := by decide

/-- `rcu_obj_base<Name, D>` as a base does not make a class hazard-protectable. -/
example : isHazardProtectable { Name with bases :=
    [{ ty := .rcuObjBase (.cls ⟨7⟩) (.defaultDelete (.cls ⟨7⟩)) }] } = false := by decide

end CppStd.Threads.Part08
