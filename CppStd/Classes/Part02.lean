import CppStd.Classes.Part02.Model
import CppStd.Classes.Part02.Conv
import CppStd.Classes.Part02.Static
import CppStd.Classes.Part02.Bitfield
import CppStd.Classes.Part02.Free
import CppStd.Classes.Part02.Nest
import CppStd.Classes.Part02.Ambig
import CppStd.Classes.Part02.Local
import CppStd.Classes.Part02.Union
import CppStd.Classes.Part02.Derived
import CppStd.Classes.Part02.Virtual

/-!
# [class.conv]–[class.abstract]: user-defined conversions, static members,
bit-fields, allocation functions, nested and local classes, unions,
derived classes, virtual functions and abstract classes

This module collects the formalization of unit `classes-02`
(`classes.tex` lines 2403–4320). The subclauses are formalized in the
helper modules `CppStd/Classes/Part02/*`; this module combines their
well-formedness rules into a per-class conformance predicate
([intro.compliance]): a class of a program is well-formed only if every
rule of this unit that applies to it is satisfied, and a violation makes
the program ill-formed (`CppStd.Conformance.illFormed`).
-/

namespace CppStd.Classes.Part02

/-- Whether some class of the table is specified as a direct base class of
`c` ([class.union.general]/4: a union shall not be used as a base class). -/
def ClassTable.usedAsBase (ct : ClassTable) (c : ClassId) : Bool :=
  ct.classes.any (fun d => d.bases.any (·.base == c))

/-- The rules of this unit that apply to a class, as checks paired with the
subclause they come from. -/
def Class.ruleChecks (ct : ClassTable) (c : Class) : List (Bool × String) :=
  [ (!c.isUnion || decide (Union.wellFormed c (ct.usedAsBase c.id)), "class.union.general/4"),
    (!c.isAnonymousUnion || decide (AnonymousUnion.wellFormed c), "class.union.anon/1"),
    (!ct.isLocal c || decide (LocalClass.wellFormed ct c), "class.local/4"),
    (decide (ct.nestedDefinitionsOk c.id), "class.nest/2"),
    (c.members.all (fun m => !m.isAllocationFunction && !m.isDeallocationFunction || decide (m.allocationWellFormed)),
      "class.free/4") ]

/-- The subclauses whose rule is violated by a class ([intro.compliance.general]:
a program containing such a class is ill-formed and a diagnostic is
required). -/
def ClassTable.violatedRules (ct : ClassTable) (c : Class) : List String :=
  ((Class.ruleChecks ct c).filter (·.1 == false)).map (·.2)

/-- [intro.compliance]: the conformance status of a class with respect to
the rules of this unit. -/
def ClassTable.conformance (ct : ClassTable) (c : Class) : Conformance :=
  if (ct.violatedRules c).isEmpty then Conformance.wellFormed else Conformance.illFormed

theorem ClassTable.conformance_iff (ct : ClassTable) (c : Class) :
    (ct.conformance c) = Conformance.wellFormed ↔ (ct.violatedRules c) = [] := by
  unfold ClassTable.conformance
  split
  · rename_i h
    match ct.violatedRules c, h with
    | [], _ => constructor <;> intro _ <;> rfl
  · rename_i h
    constructor
    · intro heq; exact absurd heq (by decide)
    · intro heq; rw [heq] at h; simp at h

/-- A well-formed table: every class conforms. -/
def ClassTable.wellFormed (ct : ClassTable) : Prop :=
  ct.classes.all (fun c => (ct.violatedRules c).isEmpty)

instance (ct : ClassTable) : Decidable ct.wellFormed := by
  unfold ClassTable.wellFormed; infer_instance

/-- The example classes of [class.union.general]/4 and [class.nest]/2
together form a well-formed table. -/
example : ({ classes := [unionU, nestE, nestI1, nestI2] } : ClassTable).wellFormed := by decide

/-- A union used as a base class does not conform either. -/
example : ¬({ classes := [unionU, { dDerived with bases := [{ base := unionU.id }] }] } : ClassTable).wellFormed := by
  decide

/-- A class whose allocation function is virtual does not conform
([class.free]/4). -/
example : ¬({ classes := [d1, { id := ⟨2⟩, members := [{ bPlacementNew with isVirtual := true }] }] } :
    ClassTable).wellFormed := by decide

/-- A local class with a static data member does not conform ([class.local]/4). -/
example : ¬({ classes := [ { localClass with members := [{ name := "s", kind := .staticData }] } ] } : ClassTable).wellFormed := by
  decide

/-- [class.union.general]/4 as a requirement: a union with virtual functions,
base classes, used as a base class or with a reference member makes the
program ill-formed. -/
def unionRequirement (ct : ClassTable) (c : Class) : Requirement :=
  { holds := !c.isUnion ∨ Union.wellFormed c (ct.usedAsBase c.id), onViolation := .illFormed }

/-- [class.virtual]/6 as a requirement: a virtual function with a trailing
`requires-clause` makes the program ill-formed. -/
def virtualRequiresClauseRequirement (m : ClassMember) : Requirement :=
  { holds := OverrideRules.requiresClauseOk m, onViolation := .illFormed }

/-- [class.free]/4 as a requirement: allocation and deallocation functions
cannot be virtual. -/
def allocationVirtualRequirement (m : ClassMember) : Requirement :=
  { holds := m.allocationWellFormed, onViolation := .illFormed }

/-- [class.abstract]/6 as a requirement on behavior: a virtual call to a pure
virtual function from a constructor or destructor has undefined behavior. -/
def pureVirtualCallRequirement (inCtorOrDtor : Bool) (targetIsPure : Bool) : Requirement :=
  { holds := Call.pureVirtualFromCtorDtor inCtorOrDtor targetIsPure != .undefined, onViolation := .illFormedNDR }

/-- A union with a virtual function does not conform ([class.union.general]/4):
the requirement's `holds` is false and the consequence is ill-formed. -/
def badUnion : Class := { unionU with members := [{ name := "g", kind := .function, isVirtual := true }] }
def badTable : ClassTable := { classes := [badUnion] }

instance (ct : ClassTable) (c : Class) : Decidable (unionRequirement ct c).holds := by
  unfold unionRequirement; infer_instance

example : ¬(unionRequirement badTable badUnion).holds := by decide
example : (unionRequirement badTable badUnion).onViolation = Conformance.illFormed := by rfl
example : (badTable.violatedRules badUnion) = ["class.union.general/4"] := by decide

/-- Consequently the class is ill-formed. -/
example : (badTable.conformance badUnion) ≠ Conformance.wellFormed := by
  intro h
  rw [ClassTable.conformance_iff] at h
  rw [show badTable.violatedRules badUnion = ["class.union.general/4"] from by decide] at h
  simp at h

/-- If no rule is violated, every check of the class succeeds. -/
theorem Class.checks_all_of_violatedRules_nil (ct : ClassTable) (c : Class)
    (h : ct.violatedRules c = []) : (Class.ruleChecks ct c).all (·.1) := by
  simp only [ClassTable.violatedRules, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true'] at h
  rw [List.all_eq_true]
  intro x hx
  have := h x hx
  simpa using this

/-- The requirement holds for every class of a well-formed table. -/
theorem unionRequirement_holds_of_wellFormed (ct : ClassTable) (h : ct.wellFormed) (c : Class)
    (hc : c ∈ ct.classes) : (unionRequirement ct c).holds := by
  have h1 := List.all_eq_true.mp h c hc
  have h2 : ct.violatedRules c = [] := by
    match ct.violatedRules c, h1 with
    | [], _ => rfl
  have hall := Class.checks_all_of_violatedRules_nil ct c h2
  unfold unionRequirement
  have hfirst : ((!c.isUnion || decide (Union.wellFormed c (ct.usedAsBase c.id)), "class.union.general/4") : Bool × String) ∈ Class.ruleChecks ct c := by
    simp [Class.ruleChecks]
  have h2' := List.all_eq_true.mp hall _ hfirst
  simpa [Bool.or_eq_true, decide_eq_true_eq] using h2'

/-- A union requirement that fails makes a table ill-formed. -/
theorem not_wellFormed_of_violated (ct : ClassTable) (c : Class) (hc : c ∈ ct.classes)
    (h : (ct.violatedRules c) ≠ []) : ¬ct.wellFormed := by
  intro hw
  have h1 := List.all_eq_true.mp hw c hc
  apply h
  match ct.violatedRules c, h1 with
  | [], _ => rfl

example : ¬badTable.wellFormed := by
  refine not_wellFormed_of_violated _ _ (List.mem_cons_self ..) ?_
  decide

end CppStd.Classes.Part02
