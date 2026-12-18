import CppStd.Classes.Part01.Ops

/-!
# [class.prop] Properties of classes
-/

namespace CppStd.Classes.Part01

/-! ## [class.prop]/1 – trivially copyable classes -/

/-- [class.prop]/1: a *trivially copyable* class has at least one eligible
copy constructor, move constructor, copy assignment operator or move
assignment operator, each of these is trivial, and it has a trivial,
non-deleted destructor. -/
def triviallyCopyable (atoms : List Nat) (X : ClassShape) : Bool :=
  let fs := allSMFs X (DefaultedDeleted X)
  let eligibleOps := fs.filter fun f =>
    (eligible atoms fs f && (isCtorKind f.kind || isAssignKind f.kind))
  !eligibleOps.isEmpty
  && eligibleOps.all (fun f => Trivial X f.kind)
  && fs.any (fun f => f.kind == .dtor && !f.deleted) && Trivial X .dtor

/-- [class.prop]/1: a trivially copyable class has a trivial destructor. -/
theorem triviallyCopyable_trivial_dtor (atoms : List Nat) (X : ClassShape)
    (h : triviallyCopyable atoms X = true) : Trivial X .dtor = true := by
  simp only [triviallyCopyable, Bool.and_eq_true, Bool.and_assoc] at h
  exact h.2.2.2

/-! ## [class.prop]/2 – standard-layout classes and the set `M(X)` -/

/-- The type of a data member as a `LayoutType`, if it is of class type or
a non-class type (reference members are excluded by the rule itself). -/
def DataMember.layoutType (m : DataMember) : Option LayoutType :=
  match m.ty with
  | .classType id _ _ => some (.classType id)
  | .scalar q => some (.otherType q)
  | .reference _ => none

/-- [class.prop]/2: `M(X)` for the type of a member `X₀`: for an array, the
element type and the elements of `M(Xₑ)`; for a class type, the type and its
`M`; empty for other types. -/
def memberM (m : DataMember) : List LayoutType :=
  match m.ty, m.layoutType with
  | .classType _ _ f, some t => t :: f.mSet
  | _, some t => [t]
  | _, none => []

/-- [class.prop]/2: the set `M(X)` of types of all non-base-class subobjects
that can be at a zero offset in `X`:
- a non-union class with no non-static data members: empty;
- a non-union class with a non-static data member of type `X₀` that is of
  zero size or the first non-static data member: `X₀` and the elements of
  `M(X₀)`;
- a union: the union of all `M(Uᵢ)` and `{Uᵢ}`;
- an array: `Xₑ` and `M(Xₑ)` (handled in `memberM` for array members). -/
def M (X : ClassShape) : List LayoutType :=
  if X.isUnion then X.members.flatMap memberM
  else
    match X.members with
    | [] => []
    | first :: rest =>
        memberM first ++ (rest.filter (·.zeroSize)).flatMap memberM

/-- [class.prop]/2: a class has the same access control for all non-static
data members. -/
def sameAccess (X : ClassShape) : Bool :=
  match X.members.map (·.access) with
  | [] => true
  | a :: rest => rest.all (· == a)

/-- Whether a data member is a bit-field ([class.bit]). -/
def DataMember.isBitField (m : DataMember) : Bool := m.bitFieldWidth.isSome

/-- [class.prop]/2: "has all non-static data members and bit-fields in the
class and its base classes first declared in the same class": the set of
declaring classes. -/
def memberDeclClasses (X : ClassShape) : List EntityId :=
  (if X.members.isEmpty then [] else [X.id]) ++ X.bases.flatMap (·.facts.memberDeclClass.getD X.id :: [])

/-- [class.prop]/2: a *standard-layout class*: no non-static data members of
non-standard-layout class type (or array thereof) or reference type; no
virtual functions or virtual base classes; the same access control for all
non-static data members; no non-standard-layout base classes; at most one
base class subobject of any given type; all non-static data members and
bit-fields in the class and its base classes first declared in the same
class; and no element of `M(S)` as a base class. -/
def standardLayout (X : ClassShape) : Bool :=
  X.members.all (fun m => !m.isReference && (m.classFacts.map (·.standardLayout)).getD true)
  && !X.hasVirtualFunctions && !X.hasVirtualBases
  && sameAccess X
  && X.bases.all (·.facts.standardLayout)
  && (X.bases.map (·.id)).eraseDups.length == X.bases.length
  && (memberDeclClasses X).eraseDups.length ≤ 1
  && X.bases.all (fun b => !(LayoutType.classType b.id ∈ M X))

/-- [class.prop]/2: the class in which all non-static data members and
bit-fields of `X` are first declared, if there is exactly one. -/
def declClassOf (X : ClassShape) : Option EntityId :=
  match (memberDeclClasses X).eraseDups with
  | [c] => some c
  | _ => none

/-- [class.prop]/4: a standard-layout struct is a standard-layout class
defined with class-key `struct` or `class`. -/
def standardLayoutStruct (X : ClassShape) : Bool := standardLayout X && !X.key.isUnion

/-- [class.prop]/4: a standard-layout union is a standard-layout class
defined with class-key `union`. -/
def standardLayoutUnion (X : ClassShape) : Bool := standardLayout X && X.key.isUnion

/-- [class.prop]/2: the facts of `X` derived from its shape, as seen by a
class that has `X` as a base class or a member. -/
def computedFacts (X : ClassShape) : ClassFacts where
  defaultCtorUsable := !X.hasUserProvided .defaultCtor && !defaultedDefaultCtorDeleted X
  trivialDefaultCtor := trivialDefaultCtor X
  copyCtorUsable := !DefaultedDeleted X .copyCtor
  trivialCopyCtor := trivialCopyMoveCtor X false
  constCopyCtorParam := (potentiallyConstructed X).all (fun s =>
    !(s.isClassType) || (s.classFacts.map (·.constCopyCtorParam)).getD true)
  moveCtorUsable := !DefaultedDeleted X .moveCtor
  trivialMoveCtor := trivialCopyMoveCtor X true
  copyAssignUsable := !DefaultedDeleted X .copyAssign
  trivialCopyAssign := trivialCopyMoveAssign X false
  constCopyAssignParam :=
    X.bases.all (·.facts.constCopyAssignParam) && X.members.all (fun m =>
      !m.isClassType || (m.classFacts.map (·.constCopyAssignParam)).getD true)
  moveAssignUsable := !DefaultedDeleted X .moveAssign
  trivialMoveAssign := trivialCopyMoveAssign X true
  dtorDeletedOrInaccessible := DefaultedDeleted X .dtor
  trivialDtor := trivialDtor X
  standardLayout := standardLayout X
  memberDeclClass := declClassOf X
  mSet := M X

/-! ## Examples of [class.prop]/3 -/

private def intFacts : ClassFacts where
  defaultCtorUsable := true
  trivialDefaultCtor := true
  copyCtorUsable := true
  trivialCopyCtor := true
  constCopyCtorParam := true
  moveCtorUsable := true
  trivialMoveCtor := true
  copyAssignUsable := true
  trivialCopyAssign := true
  constCopyAssignParam := true
  moveAssignUsable := true
  trivialMoveAssign := true
  dtorDeletedOrInaccessible := false
  trivialDtor := true
  standardLayout := true
  memberDeclClass := none
  mSet := []

/-- `int` as a data member type. -/
private def intMember (n : String) : DataMember :=
  { name := some n, ty := .scalar (.mk {} (.fundamental .int)), access := .publicAccess }

private def cls (id : Nat) (bases : List BaseClass) (members : List DataMember) : ClassShape :=
  { id := EntityId.mk id, key := .struct, bases := bases, members := members, isAggregate := true }
private def base (id : Nat) (f : ClassFacts) : BaseClass :=
  { id := EntityId.mk id, name := .identifier "", virtual := false, access := .publicAccess, facts := f }

/-- `struct B { int i; };` is a standard-layout class. -/
private def B : ClassShape := cls 1 [] [intMember "i"]
private def Bf : ClassFacts := computedFacts B
private def C : ClassShape := cls 2 [base 1 Bf] []
private def Cf : ClassFacts := computedFacts C
private def D : ClassShape := cls 3 [base 2 Cf] []
private def Df : ClassFacts := computedFacts D

/-- `struct E : D { char : 4; };` is not a standard-layout class: its
bit-field is declared in `E` while `B::i` is declared in `B`. -/
private def charBitField : DataMember :=
  { name := none, ty := .scalar (.mk {} (.fundamental .char)), access := .publicAccess, bitFieldWidth := some 4 }

private def E : ClassShape := cls 4 [base 3 Df] [charBitField]

example : standardLayout B = true := by decide
example : standardLayout C = true := by decide
example : standardLayout D = true := by decide
example : standardLayout E = false := by decide

/-- `struct Q {}; struct S : Q {}; struct T : Q {}; struct U : S, T {};`:
`U` is not standard-layout (two base class subobjects of type `Q`). -/
private def Q : ClassShape := cls 5 [] []
private def Qf : ClassFacts := computedFacts Q
private def S : ClassShape := cls 6 [base 5 Qf] []
private def T : ClassShape := cls 7 [base 5 Qf] []
private def U : ClassShape := cls 8 [base 6 (computedFacts S), base 7 (computedFacts T)] []

example : standardLayout Q = true := by decide
example : standardLayout U = false := by decide
/-- `Q` has an empty `M(Q)`. -/
example : M Q = [] := by decide
/-- `M(B)` is `{int}`. -/
example : M B = [LayoutType.otherType (.mk {} (.fundamental .int))] := by decide

/-! ## Examples of [class.prop]/6 -/

private def N : ClassShape :=
  { id := EntityId.mk 9, key := .struct, members := [intMember "i", intMember "j"], hasVirtualFunctions := true }
private def T2 : ClassShape :=
  { id := EntityId.mk 10, key := .struct,
    members := [intMember "i", { (intMember "j") with access := .privateAccess }] }
private def SL : ClassShape :=
  { id := EntityId.mk 11, key := .struct, members := [intMember "i", intMember "j"],
    dtorUserProvided := true,
    smfs := [{ kind := .dtor, userProvided := true }] }
private def POD : ClassShape :=
  { id := EntityId.mk 12, key := .struct, members := [intMember "i", intMember "j"] }

/-- `struct N { int i; int j; virtual ~N(); };` is neither trivially copyable nor standard-layout. -/
example : triviallyCopyable [] N = false := by decide
example : standardLayout N = false := by decide
/-- `struct T { int i; private: int j; };` is trivially copyable but not standard-layout. -/
example : triviallyCopyable [] T2 = true := by decide
example : standardLayout T2 = false := by decide
/-- `struct SL { int i; int j; ~SL(); };` is standard-layout but not trivially copyable. -/
example : standardLayout SL = true := by decide
example : triviallyCopyable [] SL = false := by decide
/-- `struct POD { int i; int j; };` is both. -/
example : triviallyCopyable [] POD = true := by decide
example : standardLayout POD = true := by decide

/-! ## [class.prop]/8 – implicit-lifetime classes -/

/-- [class.prop]/8: a class is an *implicit-lifetime class* if it is an
aggregate whose destructor is not user-provided, or it has at least one
trivial eligible constructor and a trivial, non-deleted destructor. -/
def implicitLifetime (atoms : List Nat) (X : ClassShape) : Bool :=
  (X.isAggregate && !X.dtorUserProvided)
  || (hasEligible X (DefaultedDeleted X) atoms .defaultCtor && Trivial X .defaultCtor && Trivial X .dtor
        && !DefaultedDeleted X .dtor)

/-- An aggregate with a non-user-provided destructor is an implicit-lifetime class. -/
example : implicitLifetime [] POD = true := by decide
/-- `SL` has a user-provided (non-trivial) destructor, so it is not an implicit-lifetime class. -/
example : implicitLifetime [] SL = false := by decide

/-! ## [class.prop]/2: `M(X)` structural facts -/

/-- A union's `M` is the union of its members' types and their `M` sets. -/
theorem M_union (X : ClassShape) (h : X.isUnion = true) : M X = X.members.flatMap memberM := by
  simp only [ClassShape.isUnion] at h
  have h' : X.isUnion = true := h
  simp only [M]
  rw [if_pos h']

/-- A class with no members has empty `M`. -/
theorem M_empty (X : ClassShape) (h : X.members = []) : M X = [] := by
  by_cases hu : X.isUnion = true
  · simp only [ClassShape.isUnion] at hu
    simp [M, hu, h]
  · simp only [ClassShape.isUnion] at hu
    simp [M, hu, h]

/-- [class.prop]/2: `M(X)` of a non-union class with a first member `X₀` consists of
`X₀`, `M(X₀)` and the zero-size members' types and sets. -/
theorem M_nonUnion (X : ClassShape) (h : X.isUnion = false) :
    M X = match X.members with
      | [] => []
      | first :: rest => memberM first ++ (rest.filter (·.zeroSize)).flatMap memberM := by
  simp only [ClassShape.isUnion] at h
  have h' : X.isUnion = false := h
  simp only [M]
  rw [if_neg (fun hc => Bool.noConfusion (hc.symm.trans h'))]

end CppStd.Classes.Part01
