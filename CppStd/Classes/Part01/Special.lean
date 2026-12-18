import CppStd.Classes.Part01.Model

/-!
# [special] Special member functions
-/

namespace CppStd.Classes.Part01

/-! ## Boolean equality helpers -/

/-- Boolean equality of optional parameter types. -/
def optEq (p q : Option ParamType) : Bool := if p = q then true else false
/-- Boolean equality of cv-qualifier-seqs. -/
def cvEq (a b : CV) : Bool := if a = b then true else false
/-- Boolean equality of ref-qualifiers. -/
def refEq (a b : RefQualifier) : Bool := if a = b then true else false

theorem optEq_iff (p q : Option ParamType) : optEq p q = true ↔ p = q := by simp [optEq]
theorem cvEq_iff (a b : CV) : cvEq a b = true ↔ a = b := by simp [cvEq]
theorem refEq_iff (a b : RefQualifier) : refEq a b = true ↔ a = b := by simp [refEq]

/-! ## [special]/1 – implicit declaration -/

/-- How an implicitly-declared special member function is declared
([class.copy.ctor]/6, [class.copy.assign]/2). -/
inductive DeclaredAs where
  /-- Declared as defaulted ([dcl.fct.def.default]). -/
  | defaulted
  /-- Defined as deleted on declaration. -/
  | deleted
  deriving DecidableEq, Repr, Inhabited

/-- [special]/1, [class.default.ctor]/1, [class.copy.ctor]/6,8,
[class.copy.assign]/2,4, [class.dtor]/2: which special member functions are
implicitly declared for `X`, and whether defaulted or deleted. A value of
`none` means the function is not implicitly declared. -/
def implicitlyDeclared (X : ClassShape) : SpecialKind → Option DeclaredAs
  | .defaultCtor =>
      if !X.userDeclaredCtor && !X.anonymousUnion then some .defaulted else none
  | .copyCtor =>
      if !X.hasUserDeclared .copyCtor && !X.anonymousUnion then
        some (if X.hasUserDeclaredAny [.moveCtor, .moveAssign] then .deleted else .defaulted)
      else none
  | .moveCtor =>
      if X.moveImplicitlyDeclared then some .defaulted else none
  | .copyAssign =>
      if !X.hasUserDeclared .copyAssign && !X.anonymousUnion then
        some (if X.hasUserDeclaredAny [.moveCtor, .moveAssign] then .deleted else .defaulted)
      else none
  | .moveAssign =>
      if X.moveImplicitlyDeclared then some .defaulted else none
  | .dtor =>
      if !X.hasUserDeclared .dtor && !X.anonymousUnion then some .defaulted else none

/-- [special]/1: "An implicitly-declared special member function is
declared at the closing `}` of the class-specifier." -/
def implicitDeclarationPoint : ClassPhase := ClassPhase.defined

/-- [special]/1: "Programs shall not define implicitly-declared special
member functions": a definition of a special member function of kind `k`
requires that `k` be user-declared. -/
def definitionRequiresUserDeclaration (X : ClassShape) (k : SpecialKind) : Requirement :=
  ⟨X.hasUserDeclared k, .illFormed⟩

/-- [class.copy.ctor]/7,9, [class.copy.assign]/2,5: the parameter of the
implicitly-declared copy/move operations; default constructors and
destructors have none. -/
def defaultFirstParam (x : EntityId) : SpecialKind → Option ParamType
  | .copyCtor => some { cv := CV.c, kind := .lvalueRef, cls := x }
  | .moveCtor => some { cv := {}, kind := .rvalueRef, cls := x }
  | .copyAssign => some { cv := CV.c, kind := .lvalueRef, cls := x }
  | .moveAssign => some { cv := {}, kind := .rvalueRef, cls := x }
  | _ => none

/-- All six kinds, in the order of [special]/1. -/
def SpecialKindList : List SpecialKind :=
  [.defaultCtor, .copyCtor, .moveCtor, .copyAssign, .moveAssign, .dtor]

/-- The implicitly-declared special member function of kind `k` (if any),
given whether its defaulted definition is deleted (`defaultedDeleted k`). -/
def implicitSMF (X : ClassShape) (defaultedDeleted : SpecialKind → Bool) (k : SpecialKind) : Option SMF :=
  (implicitlyDeclared X k).map fun d =>
    { kind := k
      firstParam := defaultFirstParam X.id k
      deleted := d == .deleted || defaultedDeleted k
      userProvided := false }

/-- [special]/1 note: the implementation implicitly declares these member
functions for some class types; this is the full list of special member
functions of `X`, user-declared ones first. -/
def allSMFs (X : ClassShape) (defaultedDeleted : SpecialKind → Bool) : List SMF :=
  X.smfs ++ SpecialKindList.filterMap (implicitSMF X defaultedDeleted)

/-! ## [special]/2,3 – explicit reference, effects -/

/-- [special]/2: a program may explicitly refer to an implicitly-declared
special member function (call it or form a pointer to member). -/
def mayReferTo (X : ClassShape) (defaultedDeleted : SpecialKind → Bool) (k : SpecialKind) : Bool :=
  ((allSMFs X defaultedDeleted).any (·.kind == k))

/-- [special]/2 example: `struct A {}; struct B : A { B& operator=(const B&); }` with
`B::operator=(const B& s) { this->A::operator=(s); return *this; }`: the
implicitly declared `A::operator=` may be referred to from `B::operator=`. -/
private def exA : ClassShape := { id := EntityId.mk 1 }

example : mayReferTo exA (fun _ => false) .copyAssign = true := by
  simp [mayReferTo, allSMFs, implicitlyDeclared, ClassShape.hasUserDeclared, ClassShape.ownSMFs,
    SpecialKindList, implicitSMF, exA]

/-- [special]/3 note: the special member functions affect how objects are
created, copied, moved, destroyed. -/
inductive SMFPurpose where
  | creates | copies | moves | destroys
  deriving DecidableEq, Repr, Inhabited

/-- [special]/3: the purpose of each kind. -/
def SpecialKind.purpose : SpecialKind → List SMFPurpose
  | .defaultCtor => [.creates]
  | .copyCtor => [.copies, .creates]
  | .moveCtor => [.moves, .creates]
  | .copyAssign => [.copies]
  | .moveAssign => [.moves]
  | .dtor => [.destroys]

/-! ## [special]/4 – access -/

/-- [special]/4: "Special member functions obey the usual access rules": a
call to a special member function of `X` declared with access `a` from a
context with access `c` is well-formed only if `c` may access `a`. -/
def SMFAccessible (a : Access) (fromFriend : Bool) (fromDerived : Bool) (sameClass : Bool) : Bool :=
  a == .publicAccess || sameClass || (a == .protectedAccess && fromDerived) || fromFriend

/-- [special]/4 example: a protected constructor ensures that only derived
classes and friends can create objects using it. -/
example : SMFAccessible .protectedAccess false false false = false := by decide
example : SMFAccessible .protectedAccess false true true = true := by decide
example : SMFAccessible .protectedAccess true false false = true := by decide

/-! ## [special]/5 – same kind -/

/-- Kinds that are copy or move constructors. -/
def isCtorKind : SpecialKind → Bool | .copyCtor | .moveCtor => true | _ => false

/-- Kinds that are copy or move assignment operators. -/
def isAssignKind : SpecialKind → Bool | .copyAssign | .moveAssign => true | _ => false

/-- [special]/5: two special member functions are of the same kind if both
are default constructors, both are copy or move constructors with the same
first parameter type, or both are copy or move assignment operators with the
same first parameter type and the same cv-qualifiers and ref-qualifier. -/
def sameKind (f g : SMF) : Bool :=
  if f.kind == .defaultCtor && g.kind == .defaultCtor then true
  else if isCtorKind f.kind && isCtorKind g.kind then optEq f.firstParam g.firstParam
  else if isAssignKind f.kind && isAssignKind g.kind then
    optEq f.firstParam g.firstParam && cvEq f.cv g.cv && refEq f.ref g.ref
  else false

theorem optEq_symm (p q : Option ParamType) : optEq p q = optEq q p := by
  unfold optEq; split <;> split <;> simp_all
theorem cvEq_symm (a b : CV) : cvEq a b = cvEq b a := by
  unfold cvEq; split <;> split <;> simp_all
theorem refEq_symm (a b : RefQualifier) : refEq a b = refEq b a := by
  unfold refEq; split <;> split <;> simp_all

theorem sameKind_symm (f g : SMF) : sameKind f g = sameKind g f := by
  cases f.kind <;> cases g.kind <;>
    simp only [sameKind, isCtorKind, isAssignKind, Bool.true_and, Bool.false_and,
      Bool.and_false, Bool.and_true, Bool.false_or, Bool.true_or, optEq_symm, cvEq_symm, refEq_symm,
      Bool.and_comm, Bool.and_assoc, Bool.and_left_comm]

/-- [special]/5 example: `X(const X&)` and `X(X&&)` are both copy/move
constructors but of different kinds (different first parameter types). -/
private def copyOf (x : EntityId) : SMF :=
  { kind := .copyCtor, firstParam := some { cv := CV.c, kind := .lvalueRef, cls := x } }
private def moveOf (x : EntityId) : SMF :=
  { kind := .moveCtor, firstParam := some { cv := {}, kind := .rvalueRef, cls := x } }

/-- Two constructors for `const X&` — one defaulted, one explicit — are of
the same kind. -/
example : sameKind (copyOf (EntityId.mk 1)) { (copyOf (EntityId.mk 1)) with explicit := true } = true := by
  decide
/-- A copy constructor and a move constructor are not of the same kind. -/
example : sameKind (copyOf (EntityId.mk 1)) (moveOf (EntityId.mk 1)) = false := by decide

/-! ## [special]/6 – eligible special member functions -/

/-- [special]/6: `F1` is more explicit than `F2` if `F1` is explicit and `F2`
is not. -/
def moreExplicit (f₁ f₂ : SMF) : Bool := f₁.explicit && !f₂.explicit

/-- [special]/6: an *eligible* special member function is one that is not
deleted, whose associated constraints are satisfied (under the satisfied
atoms), and for which no special member function of the same kind exists that
is not more explicit, has satisfied constraints and is more constrained. -/
def eligible (atoms : List Nat) (fs : List SMF) (f : SMF) : Bool :=
  !f.deleted && f.constraints.satisfied atoms &&
    !(fs.any fun g => sameKind g f && !moreExplicit g f && g.constraints.satisfied atoms &&
      g.constraints.moreConstrained f.constraints)

/-- [special]/6: whether `X` has an eligible special member function of kind `k`. -/
def hasEligible (X : ClassShape) (defaultedDeleted : SpecialKind → Bool) (atoms : List Nat)
    (k : SpecialKind) : Bool :=
  ((allSMFs X defaultedDeleted).any fun f => f.kind == k && eligible atoms (allSMFs X defaultedDeleted) f)

/-- [special]/6 example: `X<int>` has `X() = default`, `X(const X&) = default` (#1) and an
explicit `X(const X&) requires true = default` (#2); both #1 and #2 are eligible. -/
private def exX (x : EntityId) : ClassShape :=
  { id := x
    smfs :=
      [ { kind := .defaultCtor }
      , { kind := .copyCtor, firstParam := some { cv := CV.c, kind := .lvalueRef, cls := x } }
      , { kind := .copyCtor, firstParam := some { cv := CV.c, kind := .lvalueRef, cls := x },
            explicit := true, constraints := [7] } ] }

example : ((exX (EntityId.mk 1)).smfs.map (eligible [7] (exX (EntityId.mk 1)).smfs)) = [true, true, true] := by
  decide
/-- With the atom unsatisfied, #2 is not eligible but #1 still is. -/
example : ((exX (EntityId.mk 1)).smfs.map (eligible [] (exX (EntityId.mk 1)).smfs)) = [true, true, false] := by
  decide

/-- [special]/6: an eligible function is not deleted. -/
theorem eligible_not_deleted (atoms : List Nat) (fs : List SMF) (f : SMF) (h : eligible atoms fs f = true) :
    f.deleted = false := by
  simp only [eligible, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1

/-- [special]/6: if `f` is eligible then no same-kind, satisfied, not-more-explicit function is
more constrained than `f`. -/
theorem eligible_no_more_constrained (atoms : List Nat) (fs : List SMF) (f : SMF)
    (h : eligible atoms fs f = true) (g : SMF) (hg : g ∈ fs) (hk : sameKind g f = true)
    (he : !moreExplicit g f = true) (hs : g.constraints.satisfied atoms = true) :
    !g.constraints.moreConstrained f.constraints = true := by
  simp only [eligible, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
  have h2 := h.2 g hg
  by_cases hmc : g.constraints.moreConstrained f.constraints = true
  · exfalso
    have hm : moreExplicit g f = false := by simpa using he
    apply h2
    simp [hk, he, hs, hm, hmc]
  · simp [hmc]

/-! ## [special]/7 – potentially constructed subobjects -/

/-- A potentially constructed subobject of `X` ([special]/7). -/
inductive ConstructedSubobject where
  /-- A direct non-static data member. -/
  | member (m : DataMember)
  /-- A non-virtual direct base, or a virtual base if `X` is not abstract. -/
  | base (b : BaseClass)
  deriving DecidableEq, Repr, Inhabited

/-- [special]/7: "For a class, its direct non-static data members, its
non-virtual direct base classes, and, if the class is not abstract, its
virtual base classes are called its potentially constructed subobjects." -/
def potentiallyConstructed (X : ClassShape) : List ConstructedSubobject :=
  X.members.map ConstructedSubobject.member ++ (X.potentiallyConstructedBases).map ConstructedSubobject.base

/-- Virtual bases are potentially constructed subobjects exactly when the
class is not abstract. -/
theorem mem_potentiallyConstructed_base (X : ClassShape) (b : BaseClass) :
    ConstructedSubobject.base b ∈ potentiallyConstructed X ↔ b ∈ X.potentiallyConstructedBases := by
  simp [potentiallyConstructed]

/-- An abstract class does not have its virtual bases as potentially
constructed subobjects. -/
theorem abstract_no_virtual_bases (X : ClassShape) (h : X.isAbstract = true) (b : BaseClass)
    (hb : b ∈ X.potentiallyConstructedBases) : b.virtual = false := by
  simp [ClassShape.potentiallyConstructedBases, ClassShape.isUnion, h] at hb
  exact hb.2

/-- A non-abstract class has all its bases as potentially constructed
subobjects. -/
theorem nonAbstract_all_bases (X : ClassShape) (h : X.isAbstract = false) (b : BaseClass)
    (hb : b ∈ X.bases) : b ∈ X.potentiallyConstructedBases := by
  simp [ClassShape.potentiallyConstructedBases, ClassShape.isUnion, h, hb]

/-- [class.default.ctor]/2, [class.dtor]/7: the potentially constructed
subobjects that are not variant members. -/
def nonVariantPotentiallyConstructed (X : ClassShape) : List ConstructedSubobject :=
  (potentiallyConstructed X).filter fun s => match s with
    | .member m => !m.variant
    | .base _ => true

end CppStd.Classes.Part01
