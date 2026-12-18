import CppStd.Classes.Part02.Model
import CppStd.Classes.Part02.Derived

/-!
# [class.virtual] Virtual functions, [class.abstract] Abstract classes
-/

namespace CppStd.Classes.Part02

/-! ## [class.virtual]/1 Virtual functions -/

/-- [basic.scope.scope]: two member function declarations correspond if they
have the same name, the same parameter-type list, the same cv-qualification
and the same ref-qualifier; trailing `requires-clause`s are ignored
([class.virtual]/2). -/
def ClassMember.corresponds (g f : ClassMember) : Bool :=
  g.name == f.name && g.params == f.params && g.cv == f.cv && g.ref == f.ref

/-- Members of `D` together with the class that declares them. -/
def ClassTable.allMembersWithOwner (ct : ClassTable) : Nat → ClassId → List (ClassId × ClassMember)
  | 0, _ => []
  | d + 1, c =>
    (ct.membersOf c).map (fun m => (c, m)) ++
      ((ct.find? c).map (·.directBases) |>.getD []).flatMap (allMembersWithOwner ct d)

/-- Whether the member corresponding to `key` is virtual in class `C`: some
function declaration of `C` corresponding to `key` is declared `virtual`
or is virtual in a base class of `C`, or no declaration of `C` corresponds
to `key` and it is virtual in a base class of `C`. -/
def ClassTable.isVirtualIn (ct : ClassTable) : Nat → ClassId → ClassMember → Bool
  | 0, _, _ => false
  | d + 1, C, key =>
    (ct.membersOf C).any (fun f =>
      f.isFunctionDeclaration && f.corresponds key && (f.isVirtual || (ct.basesOf C).any (fun bs => ct.isVirtualIn d bs.base f)))
    || (ct.basesOf C).any (fun bs => ct.isVirtualIn d bs.base key)

/-- [class.virtual]/1: a non-static member function is a virtual function if
it is first declared with the keyword `virtual` or if it overrides a
virtual member function declared in a base class. -/
def ClassTable.isVirtualFunction (ct : ClassTable) : Nat → ClassId → ClassMember → Bool
  | 0, _, _ => false
  | d + 1, D, m =>
    m.isVirtual || (ct.basesOf D).any (fun bs => ct.isVirtualIn d bs.base m)

/-- A class with a virtual member function is *polymorphic*. -/
theorem Class.isPolymorphic_iff (c : Class) : c.isPolymorphic = true ↔ ∃ m ∈ c.members, m.isVirtual := by
  simp [Class.isPolymorphic, List.any_eq_true]

/-! ## [class.virtual]/2 Overriding and final overrider -/

/-- [class.virtual]/2: `G` declared in `D`, derived (directly or indirectly)
from `B`, overrides the virtual `F` declared in `B` if `G` corresponds to
a declaration of `F` (ignoring trailing `requires-clause`s). Access control
is not considered; a function with the same name but a different parameter
list does not override; a `using-declaration` does not declare a function
and does not override. -/
def ClassTable.overrides (ct : ClassTable) (D : ClassId) (g : ClassMember) (B : ClassId) (f : ClassMember) : Bool :=
  (D == B || ct.isBaseClassB 6 D B) && g.isFunctionDeclaration && f.isFunctionDeclaration && g.corresponds f

/-- For convenience, any virtual function declaration overrides itself. -/
theorem ClassMember.corresponds_refl (f : ClassMember) : f.corresponds f = true := by
  unfold ClassMember.corresponds
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨beq_self_eq_true _, qualTypeListBeq_refl _⟩, beq_self_eq_true _⟩, beq_self_eq_true _⟩

theorem ClassTable.overrides_self (ct : ClassTable) (D : ClassId) (f : ClassMember)
    (hf : f.isFunctionDeclaration) : ct.overrides D f D f = true := by
  simp [ClassTable.overrides, ClassMember.corresponds_refl, hf]

/-- `struct B { virtual void f(); }; struct D : B { void f(int); }; struct D2 : D { void f(); };` -/
def hB : Class := { id := ⟨1⟩, members := [{ name := "f", kind := .function, isVirtual := true }] }
def hD : Class :=
  { id := ⟨2⟩, bases := [{ base := ⟨1⟩ }], members := [{ name := "f", kind := .function, params := [.unqual (.fundamental .int)] }] }
def hD2 : Class := { id := ⟨3⟩, bases := [{ base := ⟨2⟩ }], members := [{ name := "f", kind := .function }] }
def hidingTable : ClassTable := { classes := [hB, hD, hD2] }

/-- `D::f(int)` hides the virtual `B::f()` and is not a virtual function. -/
example : !hidingTable.isVirtualFunction 4 ⟨2⟩ hD.members[0]! := by decide

/-- `D2::f()` has the same name and parameter list as `B::f()` and therefore
is a virtual function overriding `B::f()`, even though `B::f()` is not
visible in `D2`. -/
example : hidingTable.isVirtualFunction 4 ⟨3⟩ hD2.members[0]! := by decide

/-- [class.virtual]/2: it overrides `B::f()`. -/
example : hidingTable.overrides ⟨3⟩ hD2.members[0]! ⟨1⟩ hB.members[0]! := by decide

/-- But `D::f(int)` does not override `B::f()`. -/
example : !hidingTable.overrides ⟨2⟩ hD.members[0]! ⟨1⟩ hB.members[0]! := by decide

/-- [class.virtual]/2: a virtual member function `V` of a subobject `S` of a
most derived object of class `D` is a *final overrider* unless `D` has
another member function that overrides `V`. The overriders of `V` for the
subobject are the members of `D` (own or inherited) that correspond to `V`
and are declared in a class containing the subobject; a candidate is final
if no other candidate is declared in a class derived from its class. -/
def ClassTable.finalOverriders (ct : ClassTable) (D : ClassId) (containers : List ClassId)
    (V : ClassMember) : List (ClassId × ClassMember) :=
  let cands := (ct.allMembersWithOwner 6 D).filter (fun p =>
    p.2.isFunctionDeclaration && V.isFunctionDeclaration && p.2.corresponds V && containers.contains p.1)
  cands.filter (fun g => !cands.any (fun h => h.1 != g.1 && ct.isBaseClassB 6 h.1 g.1))

/-- The classes containing the subobject in which a member declared by
class `c` lives, within a most derived object of class `D`: `D` itself and
all classes on the paths to the subobjects of type `c`. -/
def ClassTable.containersFor (ct : ClassTable) (D c : ClassId) : List ClassId :=
  D :: (ct.baseSubobjectContainers D c).flatMap id

/-- In a derived class, if a virtual member function of a base class
subobject has more than one final overrider, the program is ill-formed. -/
def ClassTable.uniqueFinalOverrider (ct : ClassTable) (D B : ClassId) (V : ClassMember) : Prop :=
  ((ct.baseSubobjectContainers D B).all (fun c => decide ((ct.finalOverriders D c V).length ≤ 1))) = true

instance instVirtual1 (ct : ClassTable) (D B : ClassId) (V : ClassMember) : Decidable (ct.uniqueFinalOverrider D B V) := by
  unfold ClassTable.uniqueFinalOverrider; infer_instance

/-- The `struct A { virtual void f(); }; struct B1 : A { void f(); }; struct B2 : A { void f(); };
struct D : B1, B2 { };` example ([class.virtual]/12): `D` has two separate
`A` subobjects. -/
def xA : Class := { id := ⟨1⟩, members := [{ name := "f", kind := .function, isVirtual := true }] }
def xB1 : Class := { id := ⟨2⟩, bases := [{ base := ⟨1⟩ }], members := [{ name := "f", kind := .function }] }
def xB2 : Class := { id := ⟨3⟩, bases := [{ base := ⟨1⟩ }], members := [{ name := "f", kind := .function }] }
def xD : Class := { id := ⟨4⟩, bases := [{ base := ⟨2⟩ }, { base := ⟨3⟩ }] }
def xTable : ClassTable := { classes := [xA, xB1, xB2, xD] }

/-- OK: `A::f` and `C::f`... here `B1::f` and `B2::f` are the final
overriders for the `B1` and `B2` subobjects respectively. -/
example : xTable.uniqueFinalOverrider ⟨4⟩ ⟨1⟩ xA.members[0]! := by decide

/-- `ap->f()` with `ap` of type `A*` pointing into the `B1` subobject calls
`D::B1::f`. -/
example : (xTable.finalOverriders ⟨4⟩ [⟨4⟩, ⟨2⟩, ⟨1⟩] xA.members[0]!).map (·.1) == [⟨2⟩] := by decide

/-- `dp->f()` is an error: ambiguous (two `A` subobjects). -/
def ClassTable.conversionToBaseAmbiguous (ct : ClassTable) (D B : ClassId) : Bool :=
  1 < (ct.baseSubobjectContainers D B).length

example : xTable.conversionToBaseAmbiguous ⟨4⟩ ⟨1⟩ := by decide

/-- The `struct VB1 : virtual A { void f(); }; struct VB2 : virtual A { void f(); };
struct Error : VB1, VB2 { };` example ([class.virtual]/13). -/
def vA : Class := { id := ⟨1⟩, members := [{ name := "f", kind := .function, isVirtual := true }] }
def vVB1 : Class := { id := ⟨2⟩, bases := [{ base := ⟨1⟩, virtual := true }], members := [{ name := "f", kind := .function }] }
def vVB2 : Class := { id := ⟨3⟩, bases := [{ base := ⟨1⟩, virtual := true }], members := [{ name := "f", kind := .function }] }
def vError : Class := { id := ⟨4⟩, bases := [{ base := ⟨2⟩ }, { base := ⟨3⟩ }] }
def vOkay : Class :=
  { id := ⟨5⟩, bases := [{ base := ⟨2⟩ }, { base := ⟨3⟩ }], members := [{ name := "f", kind := .function }] }
def vVB1a : Class := { id := ⟨6⟩, bases := [{ base := ⟨1⟩, virtual := true }] }
def vDa : Class := { id := ⟨7⟩, bases := [{ base := ⟨6⟩ }, { base := ⟨3⟩ }] }
def vTable : ClassTable := { classes := [vA, vVB1, vVB2, vError, vOkay, vVB1a, vDa] }

/-- The single `A` subobject of an `Error` object is contained in `Error`,
`VB1` and `VB2`. -/
example : vTable.baseSubobjectContainers ⟨4⟩ ⟨1⟩ = [[⟨4⟩, ⟨2⟩, ⟨1⟩, ⟨3⟩]] := by decide

/-- Both `VB1::f` and `VB2::f` override `A::f` and there is no overrider of
both of them in `Error`: two final overriders, ill-formed. -/
example : ¬vTable.uniqueFinalOverrider ⟨4⟩ ⟨1⟩ vA.members[0]! := by decide
example : (vTable.finalOverriders ⟨4⟩ [⟨4⟩, ⟨2⟩, ⟨3⟩, ⟨1⟩] vA.members[0]!).map (·.1) == [⟨2⟩, ⟨3⟩] := by decide

/-- `Okay` is well-formed: `Okay::f` is the unique final overrider. -/
example : vTable.uniqueFinalOverrider ⟨5⟩ ⟨1⟩ vA.members[0]! := by decide
example : (vTable.finalOverriders ⟨5⟩ [⟨5⟩, ⟨2⟩, ⟨3⟩, ⟨1⟩] vA.members[0]!).map (·.1) == [⟨5⟩] := by decide

/-- `vb1ap->f()` with `vb1ap` of type `VB1a*` designating a `Da` calls
`VB2::f`, the final overrider in the shared `A` subobject. -/
example : (vTable.finalOverriders ⟨7⟩ (vTable.containersFor ⟨7⟩ ⟨1⟩) vA.members[0]!).map (·.1) == [⟨3⟩] := by decide

/-- [class.virtual]/2 (example): `struct A { virtual void f(); }; struct B : virtual A
{ virtual void f(); }; struct C : B, virtual A { using A::f; };`. The
`using-declaration` does not declare a member function, so it is not an
overrider: `c.f()` calls the final overrider `B::f`, while `c.C::f()` names
`A::f` through the `using-declaration`. -/
def uA : Class := { id := ⟨1⟩, members := [{ name := "f", kind := .function, isVirtual := true }] }
def uB : Class := { id := ⟨2⟩, bases := [{ base := ⟨1⟩, virtual := true }], members := [{ name := "f", kind := .function, isVirtual := true }] }
def uC : Class :=
  { id := ⟨3⟩, bases := [{ base := ⟨2⟩ }, { base := ⟨1⟩, virtual := true }],
    members := [{ name := "f", kind := .function, isUsingDeclaration := true, ty := .unqual (.class_ ⟨1⟩) }] }
def uTable : ClassTable := { classes := [uA, uB, uC] }

/-- For a `using-declaration`, `ty` records the class named by its
`nested-name-specifier` (here `A`). -/
def UsingDeclaration.target (m : ClassMember) : ClassId :=
  match m.ty.ty with
  | .class_ c => c
  | _ => ⟨0⟩

/-- `using A::f;` is not a function declaration. -/
example : !uC.members[0]!.isFunctionDeclaration := by decide

/-- It does not override `A::f`. -/
example : !uTable.overrides ⟨3⟩ uC.members[0]! ⟨1⟩ uA.members[0]! := by decide

/-- `c.f()`: the final overrider of `A::f` in the shared `A` subobject of a
`C` object is `B::f`. -/
example : (uTable.finalOverriders ⟨3⟩ (uTable.containersFor ⟨3⟩ ⟨1⟩) uA.members[0]!).map (·.1) == [⟨2⟩] := by
  decide

/-- `c.C::f()`: qualified lookup in `C` finds the `using-declaration`, which
denotes the named base-class member `A::f`. -/
def ClassTable.qualifiedLookup (ct : ClassTable) (C : ClassId) (name : String) : Option (ClassId × ClassMember) :=
  match (ct.membersOf C).find? (·.name == name) with
  | none => none
  | some m =>
    if m.isUsingDeclaration then
      match ct.find? (UsingDeclaration.target m) with
      | none => none
      | some c => c.members.find? (·.name == name) |>.map (fun f => (UsingDeclaration.target m, f))
    else some (C, m)

/-- The lookup finds `A::f` in the virtual base `A`, not `B::f`. -/
example : (uTable.qualifiedLookup ⟨3⟩ "f").map (·.1) == some ⟨1⟩ := by decide

/-- A qualified call does not use the virtual call mechanism: it calls the
member found by lookup ([class.virtual]/14). -/
def Call.dispatch (qualified : Bool) (staticTarget : ClassId × ClassMember) (finalOverrider : ClassId × ClassMember) :
    ClassId × ClassMember :=
  if qualified then staticTarget else finalOverrider

/-- `c.f()` dispatches to `B::f`; `c.C::f()` calls `A::f`. -/
example : (Call.dispatch false (⟨1⟩, uA.members[0]!) (⟨2⟩, uB.members[0]!)).1 == ⟨2⟩ := by decide
example : (Call.dispatch true (⟨1⟩, uA.members[0]!) (⟨2⟩, uB.members[0]!)).1 == ⟨1⟩ := by decide

/-! ## [class.virtual]/4–/9 Overriding constraints -/

/-- [class.virtual]/4: if a virtual function `B::f` is marked `final` and
`D::f` overrides it, the program is ill-formed. -/
def OverrideRules.finalOk (f g : ClassMember) : Prop :=
  !f.isFinal ∨ !g.corresponds f

instance instVirtual2 (f g : ClassMember) : Decidable (OverrideRules.finalOk f g) := by
  unfold OverrideRules.finalOk; infer_instance

/-- `struct B { virtual void f() const final; }; struct D : B { void f() const; };`:
error. -/
def fB : ClassMember := { name := "f", kind := .function, isVirtual := true, isFinal := true, cv := CV.c }
def fD : ClassMember := { name := "f", kind := .function, cv := CV.c }

example : ¬OverrideRules.finalOk fB fD := by decide

/-- [class.virtual]/5: if a virtual function is marked `override` and does
not override a member function of a base class, the program is ill-formed. -/
def OverrideRules.overrideMarkerOk (overridesBase : Bool) (g : ClassMember) : Prop :=
  !g.hasOverride ∨ overridesBase

instance instVirtual3 (b : Bool) (g : ClassMember) : Decidable (OverrideRules.overrideMarkerOk b g) := by
  unfold OverrideRules.overrideMarkerOk; infer_instance

/-- `virtual void f(long) override;` in `D : B` with `B::f(int)`: error. -/
def oB : Class := { id := ⟨1⟩, members := [{ name := "f", kind := .function, isVirtual := true, params := [.unqual (.fundamental .int)] }] }
def oDwrong : ClassMember :=
  { name := "f", kind := .function, isVirtual := true, hasOverride := true, params := [.unqual (.fundamental .long)] }
def oDright : ClassMember :=
  { name := "f", kind := .function, isVirtual := true, hasOverride := true, params := [.unqual (.fundamental .int)] }
/-- `struct D : B { ... };` -/
def oD : Class := { id := ⟨2⟩, bases := [{ base := ⟨1⟩ }] }

/-- A class table for the override examples. -/
def oTable : ClassTable := { classes := [oB, oD] }

example : ¬OverrideRules.overrideMarkerOk false oDwrong := by decide

/-- Whether `g` declared in class `⟨2⟩` overrides a member of `oB`. -/
def overridesOB (g : ClassMember) : Bool := oTable.isVirtualFunction 3 ⟨2⟩ g && g.corresponds oB.members[0]!

/-- `virtual void f(int) override;`: OK. -/
example : OverrideRules.overrideMarkerOk (overridesOB oDright) oDright := by decide
example : !overridesOB oDwrong := by decide

/-- [class.virtual]/6: a virtual function shall not have a trailing
`requires-clause`. -/
def OverrideRules.requiresClauseOk (m : ClassMember) : Prop := !m.isVirtual ∨ !m.hasTrailingRequires

instance instVirtual4 (m : ClassMember) : Decidable (OverrideRules.requiresClauseOk m) := by
  unfold OverrideRules.requiresClauseOk; infer_instance

/-- `virtual void f() requires true;`: error. -/
example : ¬OverrideRules.requiresClauseOk { name := "f", kind := .function, isVirtual := true, hasTrailingRequires := true } := by
  decide

/-- [class.virtual]/7: the `ref-qualifier`, or lack thereof, of an
overriding function shall be the same as that of the overridden function. -/
theorem ClassMember.refQualifierSame_of_corresponds {g f : ClassMember} (h : g.corresponds f) : g.ref = f.ref := by
  simp only [ClassMember.corresponds, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- Corresponding declarations also agree on cv-qualification and parameters. -/
theorem ClassMember.cvSame_of_corresponds {g f : ClassMember} (h : g.corresponds f) : g.cv = f.cv := by
  simp only [ClassMember.corresponds, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- The class named by a return type: a pointer to class, an lvalue
reference to class or an rvalue reference to class, with the cv-qualification
of the pointer or reference (`pcv`) and of the class (`ccv`). -/
inductive ReturnClass where
  /-- Pointer to a (cv-qualified) class type. -/
  | ptr (pcv ccv : CV) (cls : ClassId)
  /-- Lvalue reference to a class type. -/
  | lref (pcv ccv : CV) (cls : ClassId)
  /-- Rvalue reference to class type. -/
  | rref (pcv ccv : CV) (cls : ClassId)
  deriving Repr, DecidableEq

/-- Extract the return class of a member function's return type, if any. -/
def ClassMember.returnClass (m : ClassMember) : Option ReturnClass :=
  match m.ty with
  | .mk pcv (.pointer (.mk ccv (.class_ c))) => some (.ptr pcv ccv c)
  | .mk pcv (.reference .lvalue (.mk ccv (.class_ c))) => some (.lref pcv ccv c)
  | .mk pcv (.reference .rvalue (.mk ccv (.class_ c))) => some (.rref pcv ccv c)
  | _ => none

/-- [class.virtual]/8: return types are covariant if both are pointers to
classes, both lvalue references to classes or both rvalue references to
classes; the class in the return type of `B::f` is the same class as, or
an unambiguous accessible direct or indirect base class of, the class in the
return type of `D::f`; both pointers or references have the same
cv-qualification and the class type in the return type of `D::f` has the
same or less cv-qualification than the class type in the return type of
`B::f`. -/
def ReturnClass.covariant (ct : ClassTable) (d b : ReturnClass) : Bool :=
  match d, b with
  | .ptr dp dc D, .ptr bp bc B | .lref dp dc D, .lref bp bc B | .rref dp dc D, .rref bp bc B =>
      dp == bp && (D == B || ct.isBaseClassB 6 D B) && (dc.const <= bc.const && dc.volatile <= bc.volatile)
  | _, _ => false

/-- [class.virtual]/8: the return type of `g` (in class `D`) is acceptable
when overriding `f`: identical, or covariant. -/
def OverrideRules.returnTypeOk (ct : ClassTable) (g f : ClassMember) : Bool :=
  g.ty == f.ty ||
    (match g.returnClass, f.returnClass with
      | some d, some b => d.covariant ct b
      | _, _ => false)

/-- The example of [class.virtual]/9: `class B { }; class D : private B { friend class Derived; };
struct Base { virtual B* vf4(); virtual B* vf5(); };
struct Derived : public Base { D* vf4(); A* vf5(); };` -/
def retTable : ClassTable :=
  { classes :=
      [ { id := ⟨1⟩ },   -- B
        { id := ⟨2⟩, bases := [{ base := ⟨1⟩, access := .priv }] },   -- D
        { id := ⟨3⟩, bases := [{ base := ⟨9⟩ }] },   -- Derived : Base
        { id := ⟨9⟩ },   -- Base
        { id := ⟨4⟩ },   -- A (incomplete)
        { id := ⟨5⟩, bases := [{ base := ⟨9⟩ }] } ] }   -- No_good : Base

/-- `virtual B* vf4();` -/
def vf4B : ClassMember :=
  { name := "vf4", kind := .function, isVirtual := true, ty := .unqual (.pointer (.unqual (.class_ ⟨1⟩))) }

/-- `D* vf4();` in `Derived`: OK, returns pointer to derived class (covariant). -/
def vf4D : ClassMember :=
  { name := "vf4", kind := .function, ty := .unqual (.pointer (.unqual (.class_ ⟨2⟩))) }

/-- `D* vf4();` in `No_good`: error, `B` (base class of `D`) inaccessible. -/
def vf4NoGood : ClassMember :=
  { name := "vf4", kind := .function, ty := .unqual (.pointer (.unqual (.class_ ⟨2⟩))) }

/-- `A* vf5();`: error, returns pointer to incomplete class. -/
def vf5A : ClassMember :=
  { name := "vf5", kind := .function, ty := .unqual (.pointer (.unqual (.class_ ⟨4⟩))) }

/-- `char vf3();` overriding `void vf3();`: error, invalid difference in return type only. -/
def vf3B : ClassMember := { name := "vf3", kind := .function, isVirtual := true }
def vf3Char : ClassMember := { name := "vf3", kind := .function, ty := .unqual (.fundamental .char) }

/-- `D*` is covariant with `B*`: `B` is an unambiguous direct base class of `D`. -/
example : (ReturnClass.ptr CV.none CV.none ⟨2⟩).covariant retTable (.ptr CV.none CV.none ⟨1⟩) := by decide

/-- Covariance also requires the pointers themselves to be identically cv-qualified. -/
example : !(ReturnClass.ptr CV.c CV.none ⟨2⟩).covariant retTable (.ptr CV.none CV.none ⟨1⟩) := by decide

/-- But the class type in the return type of `D::f` may have less cv-qualification. -/
example : (ReturnClass.ptr CV.none CV.none ⟨2⟩).covariant retTable (.ptr CV.none CV.c ⟨1⟩) := by decide

/-- A pointer and a reference are not covariant. -/
example : !(ReturnClass.lref CV.none CV.none ⟨2⟩).covariant retTable (.ptr CV.none CV.none ⟨1⟩) := by decide

/-- [class.virtual]/8: `D::f` overriding `B::f` with identical return type is fine. -/
example : OverrideRules.returnTypeOk retTable vf4D vf4B := by decide

/-- Covariance also requires the pointers themselves to be identically cv-qualified. -/
example : !(ReturnClass.ptr CV.c CV.none ⟨2⟩).covariant retTable (.ptr CV.none CV.none ⟨1⟩) := by decide

/-- But the class type in the return type of `D::f` may have less cv-qualification. -/
example : (ReturnClass.ptr CV.none CV.none ⟨2⟩).covariant retTable (.ptr CV.none CV.c ⟨1⟩) := by decide

/-- `char vf3()` overriding `void vf3()`: not OK. -/
example : !OverrideRules.returnTypeOk retTable vf3Char vf3B := by decide

/-- `A* vf5()` overriding `B* vf5()`: not covariant, since `B` is not a base of `A`. -/
example : !OverrideRules.returnTypeOk retTable vf5A vf4B := by decide

/-- [class.virtual]/9: if the class type in the covariant return type of
`D::f` differs from that of `B::f`, it shall be complete at the locus of the
overriding declaration or shall be the class type `D`. -/
def OverrideRules.covariantClassOk (complete : Bool) (isD : Bool) : Prop := complete ∨ isD

instance instVirtual5 (a b : Bool) : Decidable (OverrideRules.covariantClassOk a b) := by
  unfold OverrideRules.covariantClassOk; infer_instance

/-- `A` is incomplete and not `Derived`: error. -/
example : ¬OverrideRules.covariantClassOk false false := by decide

/-- [class.virtual]/9: when the overriding function is called as the final
overrider, its result is converted to the type returned by the statically
chosen overridden function: `B* p = bp->vf4();` calls `Derived::vf4()` and
converts the result to `B*`. -/
def Call.resultType (staticReturnType : QualType) (_dynamicReturnType : QualType) : QualType :=
  staticReturnType

/-- `dp->vf4()` with `dp` a `Derived*` calls `Derived::vf4()` and does not
convert the result to `B*`. -/
example : Call.resultType (.unqual (.pointer (.unqual (.class_ ⟨2⟩)))) (.unqual (.pointer (.unqual (.class_ ⟨2⟩)))) == .unqual (.pointer (.unqual (.class_ ⟨2⟩))) := by
  decide

/-- [class.virtual]/10 (note): the interpretation of a call of a virtual
function depends on the dynamic type of the object (the final overrider is
called); that of a non-virtual member function depends only on the static
type of the pointer or reference denoting the object. -/
def Call.target (memberIsVirtual : Bool) (staticTarget finalOverrider : ClassId) : ClassId :=
  if memberIsVirtual then finalOverrider else staticTarget

/-- `bp->vf1()` with `bp` a `Base*` designating a `Derived`: calls `Derived::vf1()`. -/
example : Call.target true ⟨9⟩ ⟨3⟩ == ⟨3⟩ := by decide

/-- `bp->f()` (not virtual) calls `Base::f()`. -/
example : Call.target false ⟨9⟩ ⟨3⟩ == ⟨9⟩ := by decide

/-- [class.virtual]/11 (note): the `virtual` specifier implies membership,
so a virtual function cannot be a non-member function, nor a static member
function; a virtual function declared in one class can be declared a friend
in another class. -/
def VirtualFunction.wellFormed (isMember : Bool) (isStatic : Bool) : Prop :=
  isMember ∧ ¬isStatic

instance instDecidableVirtual1 (a b : Bool) : Decidable (VirtualFunction.wellFormed a b) := by
  unfold VirtualFunction.wellFormed; infer_instance

example : VirtualFunction.wellFormed true false := by decide
example : ¬VirtualFunction.wellFormed false false := by decide
example : ¬VirtualFunction.wellFormed true true := by decide

/-- [class.virtual]/12: a virtual function declared in a class shall be
defined, or declared pure in that class, or both; no diagnostic is required
if it is not. -/
def VirtualFunction.definedOrPure (m : ClassMember) : Prop := m.isDefined ∨ m.isPure

instance instVirtual6 (m : ClassMember) : Decidable (VirtualFunction.definedOrPure m) := by
  unfold VirtualFunction.definedOrPure; infer_instance

/-- [class.virtual]/14: explicit qualification with the scope operator
suppresses the virtual call mechanism: `B::f()` in `D::f` really calls
`B::f`. -/
def Call.qualified (qualifier : String) (f : String) : String := qualifier ++ "::" ++ f

example : Call.qualified "B" "f" = "B::f" := by rfl

/-! ## [class.virtual]/15–/16 Deleted and immediate functions -/

/-- [class.virtual]/15: a deleted function shall not override a function
that is not deleted, and a function that is not deleted shall not override a
deleted function. -/
def OverrideRules.deletedOk (g f : ClassMember) : Prop := g.isDeleted = f.isDeleted

instance instVirtual7 (g f : ClassMember) : Decidable (OverrideRules.deletedOk g f) := by
  unfold OverrideRules.deletedOk; infer_instance

example : ¬OverrideRules.deletedOk { name := "f", kind := .function, isDeleted := true } { name := "f", kind := .function } := by
  decide

/-- [class.virtual]/16: a non-immediate virtual function shall not be
overridden by an immediate virtual function, and an immediate virtual
function shall not be overridden by a non-immediate virtual function. -/
def OverrideRules.immediateOk (g f : ClassMember) : Prop := g.isImmediate = f.isImmediate

instance instVirtual8 (g f : ClassMember) : Decidable (OverrideRules.immediateOk g f) := by
  unfold OverrideRules.immediateOk; infer_instance

example : ¬OverrideRules.immediateOk { name := "f", kind := .function, isImmediate := true } { name := "f", kind := .function } := by
  decide

/-! ## [class.abstract] Abstract classes -/

/-- [class.abstract]/2: a virtual function is specified as a *pure virtual
function* by using a `pure-specifier` in the function declaration in the
class definition. -/
def ClassMember.isPureVirtual (m : ClassMember) : Bool := m.isPure && m.isVirtual

/-- A class is an *abstract class* if it has at least one pure virtual
function. -/
def Class.isAbstract (c : Class) : Bool := c.members.any (·.isPureVirtual)

/-- `class shape { ... virtual void rotate(int) = 0; virtual void draw() = 0; };` -/
def shape : Class :=
  { id := ⟨1⟩, members :=
      [ { name := "where", kind := .function }, { name := "move", kind := .function },
        { name := "rotate", kind := .function, isVirtual := true, isPure := true },
        { name := "draw", kind := .function, isVirtual := true, isPure := true } ] }

example : shape.isAbstract := by decide
example : !hB.isAbstract := by decide

/-- A use of a pure virtual function: whether it is a call with, or as if
with, the `qualified-id` syntax. -/
structure VirtualFunctionUse where
  /-- The call is qualified, or made as if qualified (e.g. by a
  `using-declaration`). -/
  qualified : Bool := false
  deriving Repr, DecidableEq

/-- A pure virtual function need be defined only if it is called with, or as
if with, the `qualified-id` syntax. -/
def PureVirtual.definitionRequired (m : ClassMember) (uses : List VirtualFunctionUse) : Prop :=
  (uses.any (·.qualified) → m.isDefined)

instance instVirtual9 (m : ClassMember) (uses : List VirtualFunctionUse) : Decidable (PureVirtual.definitionRequired m uses) := by
  unfold PureVirtual.definitionRequired; infer_instance

/-- `shape::draw()` is called only virtually (`s.draw()`): no definition needed. -/
example : PureVirtual.definitionRequired shape.members[3]! [{}] := by decide

/-- `ps->shape::draw()` needs a definition. -/
example : ¬PureVirtual.definitionRequired shape.members[3]! [{ qualified := true }] := by decide

/-- A defined pure virtual function may be called with a `qualified-id`. -/
example : PureVirtual.definitionRequired { shape.members[3]! with isDefined := true } [{ qualified := true }] := by
  decide

/-- A function declaration cannot provide both a `pure-specifier` and a
definition: `virtual void f() = 0 { };` is an error. -/
def PureVirtual.declarationOk (m : ClassMember) : Prop := !m.isPure ∨ !m.isDefinedInClass

instance instVirtual10 (m : ClassMember) : Decidable (PureVirtual.declarationOk m) := by
  unfold PureVirtual.declarationOk; infer_instance

example : ¬PureVirtual.declarationOk { name := "f", kind := .function, isVirtual := true, isPure := true, isDefinedInClass := true } := by
  decide

/-- [class.abstract]/2 (note): an abstract class can be used only as a base
class of some other class; no object of an abstract class can be created
except as subobjects of a class derived from it. -/
def ObjectCreation.allowed (isAbstract : Bool) (asBaseSubobject : Bool) : Prop :=
  !isAbstract ∨ asBaseSubobject

instance instVirtual11 (a b : Bool) : Decidable (ObjectCreation.allowed a b) := by
  unfold ObjectCreation.allowed; infer_instance

example : ¬ObjectCreation.allowed true false := by decide
example : ObjectCreation.allowed true true := by decide

/-- [class.abstract]/3 (note): an abstract class type cannot be used as a
parameter or return type of a function being defined or called, or as the
type of an explicit type conversion; pointers and references to abstract
class types can appear in such contexts. -/
def AbstractTypeUse.allowed (isAbstract : Bool) (isPointerOrReference : Bool) : Prop :=
  !isAbstract ∨ isPointerOrReference

instance instVirtual12 (a b : Bool) : Decidable (AbstractTypeUse.allowed a b) := by
  unfold AbstractTypeUse.allowed; infer_instance

/-- `void f(shape);` is ill-formed. -/
example : ¬AbstractTypeUse.allowed true false := by decide

/-- `void f(shape&);`, `shape* g()`, `static_cast<shape&>(s)` are fine. -/
example : AbstractTypeUse.allowed true true := by decide

/-- [class.abstract]/4: a class is abstract if it has at least one pure
virtual function for which the final overrider is pure virtual. -/
def ClassTable.isAbstractIn (ct : ClassTable) (D : ClassId) : Prop :=
  ((ct.allMembersWithOwner 6 D).filter (fun p => p.2.isVirtual && p.2.isPure)).any (fun p =>
    (ct.finalOverriders D (ct.containersFor D p.1) p.2).any (·.2.isPure))

instance instVirtual13 (ct : ClassTable) (D : ClassId) : Decidable (ct.isAbstractIn D) := by
  unfold ClassTable.isAbstractIn; infer_instance

/-- A class is abstract iff it has at least one pure virtual function for
which the final overrider is pure. -/
theorem ClassTable.isAbstract_of_isAbstractIn (ct : ClassTable) (D : ClassId) (V : ClassMember)
    (hV : V.isVirtual && V.isPure) (hmem : (D, V) ∈ ct.allMembersWithOwner 6 D)
    (hfin : ∃ g ∈ ct.finalOverriders D (ct.containersFor D D) V, g.2.isPure) :
    ct.isAbstractIn D := by
  unfold ClassTable.isAbstractIn
  simp only [List.any_eq_true, Bool.and_eq_true]
  refine ⟨(D, V), ?_, ?_⟩
  · exact List.mem_filter.mpr ⟨hmem, hV⟩
  · simpa using hfin

/-- `class ab_circle : public shape { void rotate(int) { } };`:
`ab_circle::draw()` is a pure virtual function by default, so `ab_circle` is
abstract. -/
def ab_circle : Class :=
  { id := ⟨2⟩, bases := [{ base := ⟨1⟩ }], members := [{ name := "rotate", kind := .function }] }

/-- `class circle : public shape { void rotate(int) { } void draw(); };`:
non-abstract; a definition of `circle::draw()` must be provided. -/
def circle : Class :=
  { id := ⟨3⟩, bases := [{ base := ⟨1⟩ }], members := [{ name := "rotate", kind := .function }, { name := "draw", kind := .function }] }

def abstractTable : ClassTable := { classes := [shape, ab_circle, circle] }

example : abstractTable.isAbstractIn ⟨2⟩ := by decide
example : ¬abstractTable.isAbstractIn ⟨3⟩ := by decide

/-- In `ab_circle` the final overrider of `shape::draw` is the inherited pure
`shape::draw`. -/
example : (abstractTable.finalOverriders ⟨2⟩ (abstractTable.containersFor ⟨2⟩ ⟨1⟩) shape.members[3]!).all (·.2.isPure) := by
  decide

/-- The final overrider of `shape::draw` in `circle` is `circle::draw`, which
is not pure. -/
example : (abstractTable.finalOverriders ⟨3⟩ [⟨3⟩, ⟨1⟩] shape.members[3]!).all (fun g => !g.2.isPure) := by
  decide

/-- [class.abstract]/5 (note): an abstract class can be derived from a
class that is not abstract, and a pure virtual function can override a
virtual function which is not pure. -/
def OverrideRules.pureMayOverrideNonPure (g f : ClassMember) : Bool := g.isPure || !f.isPure

/-- Overriding a non-pure virtual function with a pure one is allowed. -/
example : OverrideRules.pureMayOverrideNonPure { name := "f", kind := .function, isPure := true } { name := "f", kind := .function } := by
  decide

/-- [class.abstract]/6: member functions can be called from a constructor or
destructor of an abstract class; the effect of making a virtual call to a
pure virtual function directly or indirectly for the object being created
or destroyed from such a constructor or destructor is undefined behavior. -/
def Call.pureVirtualFromCtorDtor (inCtorOrDtor : Bool) (targetIsPure : Bool) : BehaviorClass :=
  if inCtorOrDtor && targetIsPure then .undefined else .defined

example : Call.pureVirtualFromCtorDtor true true = .undefined := by decide
example : Call.pureVirtualFromCtorDtor true false = .defined := by decide
example : Call.pureVirtualFromCtorDtor false true = .defined := by decide

/-- A non-virtual (qualified) call to a pure virtual function with a
definition is fine, but requires a definition. -/
example : Call.pureVirtualFromCtorDtor true false = .defined := by decide

end CppStd.Classes.Part02
