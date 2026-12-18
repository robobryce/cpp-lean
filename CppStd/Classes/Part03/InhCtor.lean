import CppStd.Classes.Part03.BaseInit

/-!
# [class.inhctor.init] Initialization by inherited constructor
-/

namespace CppStd.Classes.Part03

open Program

/-- An inherited constructor: a constructor of base class `base` of `D`,
inherited by a using-declaration ([namespace.udecl]). -/
structure InheritedCtor where
  /-- The class whose object is initialized by the inherited constructor. -/
  derived : EntityId
  /-- The base class the constructor was inherited from. -/
  base : EntityId
  /-- The constructor itself. -/
  ctor : EntityId
  deriving Repr, DecidableEq, Inhabited

/-- The subobjects of `D` other than the `B` subobject: every base class
subobject from which the constructor was inherited is initialized by a
defaulted default constructor, as is the `D` object itself. -/
def InheritedCtor.otherSubobjects (P : Program) (ic : InheritedCtor) : List EntityId :=
  ((P.class? ic.derived).getD default).bases.map (·.base) |>.filter (· ≠ ic.base)

/-- [class.inhctor.init]/1: when a constructor for type `B` is invoked to
initialize an object of a different type `D`, initialization proceeds as if a
defaulted default constructor were used to initialize the `D` object and each
base class subobject from which the constructor was inherited, except that the
`B` subobject is initialized by the inherited constructor. -/
def initializationByInheritedConstructor (P : Program) (ic : InheritedCtor) : InitStep × List InitStep :=
  (.directBase ic.base, (ic.otherSubobjects P).map InitStep.directBase ++ [.body])

/-- The `B` subobject is the first initialized subobject; the others follow by
defaulted default constructors. -/
theorem inheritedInit_B_first (P : Program) (ic : InheritedCtor) :
    (initializationByInheritedConstructor P ic).1 = .directBase ic.base := rfl

/-- The invocation of the inherited constructor, including the evaluation of
any arguments, is omitted if the `B` subobject is not to be initialized as part
of the `D` object. -/
def inheritedInvocationOmitted (mostDerived : Bool) (baseIsVirtual : Bool) : Bool :=
  baseIsVirtual && !mostDerived

@[simp] theorem inheritedInvocationOmitted_virtual_nonMostDerived :
    inheritedInvocationOmitted false true = true := rfl
@[simp] theorem inheritedInvocationOmitted_mostDerived (v : Bool) :
    inheritedInvocationOmitted true v = false := by simp [inheritedInvocationOmitted]

/-- The complete initialization is considered a single function call: unless
omitted, the initialization of the inherited constructor's parameters is
sequenced before the initialization of any part of the `D` object. -/
def inheritedInitSequencing (omitted : Bool) (ic : InheritedCtor) : List InitStep :=
  if omitted then [] else .directBase ic.base :: []

theorem inheritedInit_params_before_subobjects (omitted : Bool) (ic : InheritedCtor) :
    ∀ x ∈ inheritedInitSequencing omitted ic, x = .directBase ic.base := by
  intro x hx
  cases omitted <;> simp only [inheritedInitSequencing, Bool.false_eq_true, ite_false, ite_true] at hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact absurd hx List.not_mem_nil
  · exact absurd hx List.not_mem_nil

/-- [class.inhctor.init]/2: if the constructor was inherited from multiple base
class subobjects of type `B`, the program is ill-formed. -/
def inheritedFromMultiple (P : Program) (D : EntityId) (B : EntityId) : Bool :=
  2 ≤ (((P.class? D).getD default).bases.filter (fun s : BaseSpec => s.base == B)).length

def inheritedFromMultipleRequirement (P : Program) (D B : EntityId) : Requirement :=
  { holds := inheritedFromMultiple P D B = false, onViolation := .illFormed }

/-- Example ([class.inhctor.init]/2): `struct A { A(int); }; struct B : A { using A::A; };`
inherits `A(int)` from a single base: well-formed. -/
def exampleInhB : ClassDecl :=
  { key := .structKey, bases := [{ base := { id := 0 }, access := .pub, virtual := false }],
    members := [], friends := [] }

def exampleInhProgram : Program :=
  { classes := [({ id := 1 }, exampleInhB)] }

theorem exampleInh_single_base : inheritedFromMultiple exampleInhProgram { id := 1 } { id := 0 } = false := by
  decide

/-- Example: inheriting a constructor from two base subobjects of the same type
is ill-formed (`inheritedFromMultiple` holds). -/
def exampleInhDiamond : ClassDecl :=
  { key := .structKey, bases :=
      [{ base := { id := 2 }, access := .pub, virtual := false },
       { base := { id := 2 }, access := .pub, virtual := false }],
    members := [], friends := [] }

def exampleInhDiamondProgram : Program :=
  { classes := [({ id := 3 }, exampleInhDiamond)] }

theorem exampleInh_double_base :
    (inheritedFromMultipleRequirement exampleInhDiamondProgram { id := 3 } { id := 2 }).onViolation = .illFormed ∧
      ¬ (inheritedFromMultipleRequirement exampleInhDiamondProgram { id := 3 } { id := 2}).holds := by
  refine ⟨rfl, ?_⟩
  simp only [inheritedFromMultipleRequirement, inheritedFromMultiple, exampleInhDiamondProgram,
    Program.class?, exampleInhDiamond, Option.getD]
  decide

theorem inheritedFromMultiple_two (P : Program) (D B : EntityId) (a1 a2 : Access) (v1 v2 : Bool)
    (h : P.class? D = some { key := .structKey, bases := [BaseSpec.mk B a1 v1, BaseSpec.mk B a2 v2], members := [], friends := [] }) :
    inheritedFromMultiple P D B = true := by
  simp only [inheritedFromMultiple, h, Option.getD_some, List.filter_cons, beq_self_eq_true, if_pos, List.filter_nil,
    List.length_cons, List.length_nil]
  decide

/-- [class.inhctor.init]/3: when an object is initialized by an inherited
constructor, initialization of the object is complete when the initialization
of all subobjects is complete. -/
def inheritedInitComplete (subobjectsInitialized : List Bool) : Bool :=
  subobjectsInitialized.all id

@[simp] theorem inheritedInitComplete_all (l : List Bool) (h : ∀ x ∈ l, x = true) :
    inheritedInitComplete l = true := List.all_eq_true.mpr h

@[simp] theorem inheritedInitComplete_not_all (l : List Bool) (h : ¬ ∀ x ∈ l, x = true) :
    inheritedInitComplete l = false := by
  simp only [inheritedInitComplete, Bool.eq_false_iff]
  intro hall
  exact h (List.all_eq_true.mp hall)

end CppStd.Classes.Part03
