import CppStd.Classes.Part01.Special

/-!
# Deleted and trivial special member functions

The rules deciding whether a *defaulted* special member function is defined
as deleted, and whether one is trivial. They are stated per kind, with the
paragraph that owns each rule. The results are the "facts" other classes see
in their subobjects.
-/

namespace CppStd.Classes.Part01

/-! ## Helpers -/

/-- The facts of a class-type subobject, if it is of class type. -/
def ConstructedSubobject.classFacts : ConstructedSubobject → Option ClassFacts
  | .member m => m.classFacts
  | .base b => some b.facts

/-- Whether a potentially constructed subobject is of class type or an array
thereof. -/
def ConstructedSubobject.isClassType (s : ConstructedSubobject) : Bool := s.classFacts.isSome

/-- Whether a subobject is a variant member ([class.union.anon]). -/
def ConstructedSubobject.isVariant : ConstructedSubobject → Bool
  | .member m => m.variant
  | .base _ => false

/-- Whether a subobject is a data member with a default member initializer. -/
def ConstructedSubobject.hasInitializer : ConstructedSubobject → Bool
  | .member m => m.hasInitializer
  | .base _ => false

/-- The data member, if the subobject is one. -/
def ConstructedSubobject.member? : ConstructedSubobject → Option DataMember
  | .member m => some m
  | .base _ => none

/-- [class.copy.ctor]/10: overload resolution as applied to find `M`'s
corresponding copy/move constructor results in a usable candidate and, for
a variant member, selects a trivial function. -/
def copyCtorUsableFor (variant : Bool) (move : Bool) (f : ClassFacts) : Bool :=
  if move then f.moveCtorUsable && (!variant || f.trivialMoveCtor)
  else f.copyCtorUsable && (!variant || f.trivialCopyCtor)

/-- [class.copy.assign]/7: the copy/move assignment analogue of `copyCtorUsableFor`. -/
def copyAssignUsableFor (variant : Bool) (move : Bool) (f : ClassFacts) : Bool :=
  if move then f.moveAssignUsable && (!variant || f.trivialMoveAssign)
  else f.copyAssignUsable && (!variant || f.trivialCopyAssign)

/-! ## [class.default.ctor]/2–3 – default constructor -/

/-- [class.default.ctor]/2 (3): overload resolution for `M`'s default
constructor finds a usable candidate for every non-variant potentially
constructed class-type subobject without a default member initializer. -/
def defaultCtorUsableForSubobjects (X : ClassShape) : Bool :=
  !(potentiallyConstructed X).any (fun s =>
    !s.isVariant && !s.hasInitializer && s.isClassType &&
      !(s.classFacts.map (·.defaultCtorUsable)).getD true)

/-- [class.default.ctor]/2: a defaulted default constructor for `X` is
defined as deleted if:
(1) any non-static data member with no default member initializer is of
reference type;
(2) `X` is a non-union class and any non-variant non-static data member of
const-qualified type with no initializer is not const-default-constructible;
(3) any non-variant potentially constructed subobject, except for a
non-static data member with a brace-or-equal-initializer, has class type `M`
where overload resolution does not find a usable default constructor; or
(4) any potentially constructed subobject `S` has class type `M` where `M`
has a deleted or inaccessible destructor and either `S` is non-variant or
`S` has a default member initializer. -/
def defaultedDefaultCtorDeleted (X : ClassShape) : Bool :=
  X.members.any (fun m => !m.hasInitializer && m.isReference)
  || (!X.isUnion && X.nonVariantMembers.any (fun m =>
        m.constQualified && !m.hasInitializer && !m.constDefaultConstructible))
  || !defaultCtorUsableForSubobjects X
  || (potentiallyConstructed X).any (fun s =>
        s.isClassType && (s.classFacts.map (·.dtorDeletedOrInaccessible)).getD false &&
          (!s.isVariant || s.hasInitializer))

/-- [class.default.ctor]/3: a default constructor is trivial if it is not
user-provided and `X` has no virtual functions and no virtual base classes,
no non-static data member of `X` has a default member initializer, all direct
base classes have trivial default constructors, and either `X` is a union or
every non-variant non-static data member of class type has a trivial default
constructor. -/
def trivialDefaultCtor (X : ClassShape) : Bool :=
  !X.hasUserProvided .defaultCtor && !X.hasVirtualFunctions && !X.hasVirtualBases
  && !X.members.any (·.hasInitializer)
  && X.bases.all (·.facts.trivialDefaultCtor)
  && (X.isUnion || X.nonVariantMembers.all (fun m =>
        (m.classFacts.map (·.trivialDefaultCtor)).getD true))

/-- A class has a usable (eligible) default constructor when some declared
one is not deleted and the subobjects' constructors are usable. -/
def ClassShape.hasUsableDefaultCtor (X : ClassShape) : Bool :=
  !X.hasUserProvided .defaultCtor → !defaultedDefaultCtorDeleted X

/-! ## [class.copy.ctor]/10,13 – copy/move constructors -/

/-- [class.copy.ctor]/10: a defaulted copy/move constructor for `X` is
defined as deleted if `X` has a potentially constructed subobject of class
type `M` for which overload resolution does not find a usable constructor
(or, for a variant member, selects a non-trivial function), any potentially
constructed subobject of class type `M` where `M` has a deleted or
inaccessible destructor, or — for the copy constructor only — a non-static
data member of rvalue reference type. -/
def defaultedCopyMoveCtorDeleted (X : ClassShape) (move : Bool) : Bool :=
  (potentiallyConstructed X).any (fun s =>
      s.isClassType && !(s.classFacts.map (fun f => copyCtorUsableFor s.isVariant move f)).getD true)
  || (potentiallyConstructed X).any (fun s =>
      s.isClassType && (s.classFacts.map (·.dtorDeletedOrInaccessible)).getD false)
  || (!move && X.members.any (·.isRvalueReference))

/-- [class.copy.ctor]/12: a copy/move constructor is trivial if it is not
user-provided and `X` has no virtual functions and no virtual base classes,
the constructor selected to copy/move each direct base class subobject is a
direct member of that base class and is trivial, and for each non-static
data member of `X` of class type (or array thereof) the constructor selected
to copy/move that member is trivial. -/
def trivialCopyMoveCtor (X : ClassShape) (move : Bool) : Bool :=
  !X.hasUserProvided (if move then .moveCtor else .copyCtor)
  && !X.hasVirtualFunctions && !X.hasVirtualBases
  && X.bases.all (fun b => if move then b.facts.trivialMoveCtor else b.facts.trivialCopyCtor)
  && X.members.all (fun m => (m.classFacts.map (fun f => if move then f.trivialMoveCtor else f.trivialCopyCtor)).getD true)

/-! ## [class.copy.assign]/7,9 – copy/move assignment -/

/-- [class.copy.assign]/7: a defaulted copy/move assignment operator for `X`
is defined as deleted if `X` has a non-static data member of const
non-class type (or array thereof), a non-static data member of reference
type, or a direct non-static data member or direct base class `M` of class
type that cannot be copied/moved because overload resolution does not find a
usable candidate (or, for a variant member, selects a non-trivial function). -/
def defaultedCopyMoveAssignDeleted (X : ClassShape) (move : Bool) : Bool :=
  X.members.any (fun m => m.constQualified && !m.isClassType)
  || X.members.any (·.isReference)
  || X.members.any (fun m =>
        m.isClassType && !(m.classFacts.map (fun f => copyAssignUsableFor m.variant move f)).getD true)
  || X.bases.any (fun b => !(copyAssignUsableFor false move b.facts))

/-- [class.copy.assign]/9: a copy/move assignment operator is trivial if it
is not user-provided and `X` has no virtual functions and no virtual base
classes, the assignment operator selected to copy/move each direct base
class subobject is a direct member of that base class and is trivial, and for
each non-static data member of `X` of class type (or array thereof) the
assignment operator selected to copy/move that member is trivial. -/
def trivialCopyMoveAssign (X : ClassShape) (move : Bool) : Bool :=
  !X.hasUserProvided (if move then .moveAssign else .copyAssign)
  && !X.hasVirtualFunctions && !X.hasVirtualBases
  && X.bases.all (fun b => if move then b.facts.trivialMoveAssign else b.facts.trivialCopyAssign)
  && X.members.all (fun m =>
        (m.classFacts.map (fun f => if move then f.trivialMoveAssign else f.trivialCopyAssign)).getD true)

/-! ## [class.dtor]/7–8 – destructor -/

/-- [class.dtor]/7: a defaulted destructor for `X` is defined as deleted if
`X` is a non-union class and any non-variant potentially constructed
subobject has class type `M` where `M` has a deleted or inaccessible
destructor; `X` is a union and overload resolution to default-initialize an
object of type `X` either fails or selects a deleted or non-trivial
constructor, or `X` has a variant member `V` of class type `M` with a default
member initializer where `M` has a non-trivial destructor; or, for a virtual
destructor, lookup of the non-array deallocation function results in an
ambiguity or a deleted or inaccessible function. -/
def defaultedDtorDeleted (X : ClassShape) : Bool :=
  (!X.isUnion && (potentiallyConstructed X).any (fun s =>
      !s.isVariant && s.isClassType && (s.classFacts.map (·.dtorDeletedOrInaccessible)).getD false))
  || (X.isUnion && (
        (!X.hasUsableDefaultCtor)
        || !trivialDefaultCtor X
        || X.members.any (fun m => m.variant && m.hasInitializer && m.isClassType &&
            !(m.classFacts.map (·.trivialDtor)).getD true)))
  || (X.dtorVirtual && X.deallocationLookupFails)

/-- [class.dtor]/8: a destructor is trivial if it is not user-provided, not
virtual, all direct base classes have trivial destructors, and either `X` is a
union or every non-variant non-static data member of `X` of class type (or
array thereof) has a trivial destructor. -/
def trivialDtor (X : ClassShape) : Bool :=
  !X.hasUserProvided .dtor && !X.dtorVirtual
  && X.bases.all (·.facts.trivialDtor)
  && (X.isUnion || X.nonVariantMembers.all (fun m =>
        (m.classFacts.map (·.trivialDtor)).getD true))

/-! ## Summary -/

/-- Whether the defaulted special member function of kind `k` is defined as
deleted, for each kind. -/
def DefaultedDeleted (X : ClassShape) : SpecialKind → Bool
  | .defaultCtor => defaultedDefaultCtorDeleted X
  | .copyCtor => defaultedCopyMoveCtorDeleted X false
  | .moveCtor => defaultedCopyMoveCtorDeleted X true
  | .copyAssign => defaultedCopyMoveAssignDeleted X false
  | .moveAssign => defaultedCopyMoveAssignDeleted X true
  | .dtor => defaultedDtorDeleted X

/-- Whether the special member function of kind `k` of `X` is trivial. -/
def Trivial (X : ClassShape) : SpecialKind → Bool
  | .defaultCtor => trivialDefaultCtor X
  | .copyCtor => trivialCopyMoveCtor X false
  | .moveCtor => trivialCopyMoveCtor X true
  | .copyAssign => trivialCopyMoveAssign X false
  | .moveAssign => trivialCopyMoveAssign X true
  | .dtor => trivialDtor X

/-- [class.default.ctor]/3, [class.copy.ctor]/12, [class.copy.assign]/9,
[class.dtor]/8: "otherwise ... non-trivial". -/
def NonTrivial (X : ClassShape) (k : SpecialKind) : Bool := !Trivial X k

/-- A trivial special member function is not user-provided. -/
theorem Trivial_not_userProvided (X : ClassShape) (k : SpecialKind) (h : Trivial X k = true) :
    X.hasUserProvided k = false := by
  cases k <;>
    simp only [Trivial, trivialDefaultCtor, trivialCopyMoveCtor, trivialCopyMoveAssign, trivialDtor,
      Bool.and_eq_true] at h
  all_goals first
    | (simpa using h.1.1.1.1.1)
    | (simpa using h.1.1.1)
    | (simpa using h.1.1.1.1)

/-! ## [class.pre]/8 note – class objects as values -/

/-- [class.pre]/8 note: class objects can be assigned ([class.copy.assign]),
passed as arguments to functions and returned by functions, except for
classes for which copying or moving has been restricted. -/
def classObjectUsableAsValue (X : ClassShape) (move : Bool) : Bool :=
  !(implicitSMF X (DefaultedDeleted X) (if move then SpecialKind.moveCtor else SpecialKind.copyCtor)).any
    (·.deleted)

/-- A class with a const non-class data member has a deleted copy assignment
operator, so its objects cannot be assigned ([class.copy.assign]/7). -/
def classObjectAssignable (X : ClassShape) (move : Bool) : Bool :=
  !(implicitSMF X (DefaultedDeleted X) (if move then SpecialKind.moveAssign else SpecialKind.copyAssign)).any
    (·.deleted)


end CppStd.Classes.Part01
