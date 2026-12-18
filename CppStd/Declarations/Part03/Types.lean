import CppStd.Declarations.Part03.Syntax

/-!
# Object types and class descriptions used by the initialization rules

[dcl.init] is about objects of every type. The object types that the rules
distinguish are modelled by `InitType`; the structure of a class (bases,
members, constructors, aggregate-ness) is described by a `ClassDesc` looked
up in a `ClassTable`, so that recursive class definitions are expressible.
-/

namespace CppStd.Declarations.Part03

/-- Member access ([class.access]). -/
inductive Access where
  | public_ | protected_ | private_
  deriving Repr, DecidableEq, Inhabited

/-- The `EntityId` used for `std::initializer_list` in constructor parameter
types. -/
def initListClassId : EntityId := cid 1000

/-- The `QualType` of `std::initializer_list<E>` as spelled in a synopsis. -/
def initListT : QualType := classT 1000

/-- Object (and reference) types as [dcl.init] distinguishes them. -/
inductive InitType where
  /-- A scalar type ([basic.types.general]/9): arithmetic, pointer,
  pointer-to-member, `std::nullptr_t` or `std::meta::info`. -/
  | scalar (q : QualType)
  /-- An enumeration type ([dcl.enum]), with its fixed underlying type if any
  and whether it is unscoped. -/
  | enum_ (cv : CV) (id : EntityId) (underlying : Option Fundamental) (unscoped : Bool)
  /-- A class type: its cv-qualification, its identifier and the types of its
  direct subobjects (base classes first, in declaration order). -/
  | class_ (cv : CV) (id : EntityId) (subs : List InitType)
  /-- An array of known or unknown bound ([dcl.array]); the cv-qualification
  of the array is that of its element type. -/
  | array (elem : InitType) (bound : Option Nat)
  /-- A specialization of `std::initializer_list<E>` ([initializer.list.syn]). -/
  | initList (elem : InitType)
  /-- A reference type ([dcl.ref]). -/
  | ref (kind : RefKind) (referent : QualType)
  deriving Repr

namespace InitType

mutual
  def beqList : List InitType → List InitType → Bool
    | [], [] => true
    | a :: as, b :: bs => beq a b && beqList as bs
    | _, _ => false
  /-- Structural equality of types. -/
  def beq : InitType → InitType → Bool
    | scalar a, scalar b => a == b
    | enum_ c a u s, enum_ c' a' u' s' => c == c' && a == a' && u == u' && s == s'
    | class_ c a ss, class_ c' a' ss' => c == c' && a == a' && beqList ss ss'
    | array e n, array e' n' => beq e e' && n == n'
    | initList e, initList e' => beq e e'
    | ref k r, ref k' r' => k == k' && r == r'
    | _, _ => false
end

instance : BEq InitType := ⟨beq⟩
instance : Inhabited InitType := ⟨.scalar intT⟩

/-- Top-level cv-qualification. -/
def cv : InitType → CV
  | scalar q => q.cv
  | enum_ c _ _ _ => c
  | class_ c _ _ => c
  | array e _ => e.cv
  | initList _ => CV.none
  | ref _ r => r.cv

/-- `const`-qualified type. -/
def isConst (t : InitType) : Bool := t.cv.const

def isReference : InitType → Bool
  | ref _ _ => true
  | _ => false

def isArray : InitType → Bool
  | array _ _ => true
  | _ => false

def isClass : InitType → Bool
  | class_ _ _ _ => true
  | _ => false

def isEnum : InitType → Bool
  | enum_ _ _ _ _ => true
  | _ => false

def isInitList : InitType → Bool
  | initList _ => true
  | _ => false

/-- A scalar type (arithmetic, pointer, ...), not an enumeration. -/
def isScalar : InitType → Bool
  | scalar q => !q.ty.isEnum
  | _ => false

/-- `std::meta::info`. -/
def isMetaInfo : InitType → Bool
  | scalar q => q.ty == .fundamental .metaInfo
  | _ => false

/-- `std::nullptr_t`. -/
def isNullptrT : InitType → Bool
  | scalar q => q.ty == .fundamental .nullptrT
  | _ => false

/-- The type as a `CppStd.QualType`. -/
def toQualType : InitType → QualType
  | scalar q => q
  | enum_ c i _ _ => .mk c (.enum i)
  | class_ c i _ => .mk c (.class_ i)
  | array e n => .mk CV.none (.array e.toQualType n)
  | initList _ => initListT
  | ref k r => .mk CV.none (.reference k r)

/-- Class identifier of a class type. -/
def classId? : InitType → Option EntityId
  | class_ _ i _ => some i
  | _ => none

end InitType

/-- A function parameter ([dcl.fct]) as constructor declarations need it. -/
structure Param where
  /-- The parameter's identifier, if any ([dcl.fct]). -/
  name : String := ""
  ty : QualType
  /-- The parameter has a default argument ([dcl.fct.default]). -/
  hasDefault : Bool := false
  deriving Repr, BEq

/-- A constructor ([class.ctor]) of a class. -/
structure CtorDesc where
  id : Nat
  params : List Param := []
  /-- User-provided ([dcl.fct.def.default]): defined or deleted by the user,
  not defaulted on its first declaration. -/
  userProvided : Bool := true
  /-- Inherited from a base class ([class.inhctor.init]). -/
  inherited : Bool := false
  isExplicit : Bool := false
  isDeleted : Bool := false
  deriving Repr, BEq, Inhabited

/-- Description of one direct subobject of a class: a direct base class
subobject or a direct non-static (or static) data member. -/
structure SubDesc where
  /-- Name of the member; empty for an anonymous union or an unnamed bit-field. -/
  name : String := ""
  /-- Type of the subobject. -/
  ty : InitType
  access : Access := .public_
  /-- Direct base class subobject ([class.derived]). -/
  isBase : Bool := false
  /-- Virtual base class subobject ([class.mi]). -/
  isVirtualBase : Bool := false
  /-- Static data member ([class.static.data]). -/
  isStatic : Bool := false
  /-- Unnamed bit-field ([dcl.bitfield]). -/
  isUnnamedBitfield : Bool := false
  /-- An anonymous union member ([class.union.anon]). -/
  isAnonymousUnion : Bool := false
  /-- Default member initializer ([class.mem]). -/
  dmi : Option InitClause := none
  deriving Repr

instance : Inhabited SubDesc := ⟨{ ty := default }⟩

/-- Description of a class type. -/
structure ClassDesc where
  name : String
  isUnion : Bool := false
  /-- Direct base classes in declaration order, followed by the direct
  non-static data members (and static data members) in declaration order. -/
  subs : List SubDesc := []
  /-- User-declared constructors. -/
  ctors : List CtorDesc := []
  hasInheritedCtors : Bool := false
  hasVirtualFunction : Bool := false
  hasVirtualBase : Bool := false

/-- A class table assigns a description to each class identifier. -/
abbrev ClassTable := EntityId → ClassDesc

/-- A table in which every class is empty. -/
def emptyTable : ClassTable := fun _ => { name := "" }

instance : Inhabited ClassTable := ⟨emptyTable⟩

/-- Whether a constructor is an initializer-list constructor
([dcl.init.list]/2): its first parameter is `std::initializer_list<E>` or
a reference to (cv-qualified) `std::initializer_list<E>`, and all other
parameters have default arguments. -/
def CtorDesc.isInitListCtor (c : CtorDesc) : Bool :=
  match c.params with
  | p :: rest =>
      ((p.ty.ty.isClass && p.ty.ty == initListT) ||
        (p.ty.ty.isReference &&
          (match p.ty.ty with
            | .reference _ r => r.removeCV == initListT
            | _ => false))) && rest.all (·.hasDefault)
  | [] => false

/-- Whether all arguments for a constructor's parameters can be omitted. -/
def CtorDesc.takesEmptyArgs (c : CtorDesc) : Bool := c.params.all (·.hasDefault)

/-- Whether a constructor is viable for an argument list of `n` expressions
(a simplification of [over.match.ctor] and [over.match.list]: parameters with
default arguments may be omitted, and no conversions are considered). -/
def CtorDesc.isViableFor (c : CtorDesc) (n : Nat) : Bool :=
  n <= c.params.length && (c.params.drop n).all (·.hasDefault)

/-! ## Constructing class types from the table -/

/-- The type of class `i` with cv-qualification `c`, its subobjects taken from
the table. -/
def ClassTable.classType (tbl : ClassTable) (c : CV) (i : EntityId) : InitType :=
  .class_ c i ((tbl i).subs.map (·.ty))

/-- Unqualified class type. -/
def ClassTable.cls (tbl : ClassTable) (i : EntityId) : InitType := tbl.classType CV.none i

/-- The description of a class type. -/
def ClassTable.descOf? (tbl : ClassTable) : InitType → Option ClassDesc
  | .class_ _ i _ => some (tbl i)
  | _ => none

/-- Recursive check that a class node carries the subobject types of its
table entry; types built with `ClassTable.classType` match. -/
def InitType.matchesTable (tbl : ClassTable) : InitType → Bool
  | .class_ _ i subs => subs.length == (tbl i).subs.length && subs.all (matchesTable tbl)
  | .array e _ => matchesTable tbl e
  | .initList e => matchesTable tbl e
  | _ => true

/-! ## Elements of aggregates ([dcl.init.aggr]/2) -/

/-- An element of an aggregate: the description of its subobject together with
its type. For array elements the description is a dummy. -/
structure Element where
  desc : SubDesc
  ty : InitType
  /-- Position of the element among the elements of the aggregate. -/
  index : Nat
  deriving Repr

/-- Direct subobjects of a class type paired with their descriptions. -/
def InitType.rawSubs (tbl : ClassTable) : InitType → List (InitType × SubDesc)
  | .class_ _ i subs => subs.zip (tbl i).subs
  | _ => []

/-- Whether a direct subobject is an element of its class: static data
members and unnamed bit-fields are not ([dcl.init.aggr]/13 note). -/
def SubDesc.isElement (d : SubDesc) : Bool := !d.isStatic && !d.isUnnamedBitfield

/-- The `i`th element of an aggregate ([dcl.init.aggr]/2): array elements in
increasing subscript order (unbounded for an array of unknown bound), or for
a class the direct base classes in declaration order followed by the direct
non-static data members that are not members of an anonymous union. -/
def InitType.elementAt (tbl : ClassTable) (T : InitType) (i : Nat) : Option Element :=
  match T with
  | .array e none => some ⟨{ ty := e }, e, i⟩
  | .array e (some n) => if i < n then some ⟨{ ty := e }, e, i⟩ else none
  | .class_ _ _ _ =>
      let els := (T.rawSubs tbl).filter fun (_, d) => d.isElement
      els[i]?.map fun (t, d) => ⟨d, t, i⟩
  | _ => none

/-- All elements, if the aggregate has a finite number of them. -/
def InitType.elementList? (tbl : ClassTable) (T : InitType) : Option (List Element) :=
  match T with
  | .array _ none => none
  | .array _ (some n) => (List.range n).mapM (T.elementAt tbl)
  | .class_ _ _ _ =>
      let n := (T.rawSubs tbl).filter (fun (_, d) => d.isElement) |>.length
      (List.range n).mapM (T.elementAt tbl)
  | _ => none

/-- Number of elements, if finite. -/
def InitType.elementCount? (tbl : ClassTable) (T : InitType) : Option Nat :=
  (T.elementList? tbl).map (·.length)

/-- Whether a class is an aggregate ([dcl.init.aggr]/1): no user-declared or
inherited constructors, no private or protected direct non-static data members,
no private or protected direct base classes, no virtual functions or virtual
base classes. -/
def ClassTable.isAggregateClass (tbl : ClassTable) (i : EntityId) : Bool :=
  let d := tbl i
  d.ctors.isEmpty && !d.hasInheritedCtors && !d.hasVirtualFunction && !d.hasVirtualBase &&
    d.subs.all fun s =>
      (!s.isBase || s.access == .public_) &&
      (s.isStatic || s.isUnnamedBitfield || s.access == .public_)

/-- An aggregate is an array or an aggregate class ([dcl.init.aggr]/1). -/
def InitType.isAggregate (tbl : ClassTable) (T : InitType) : Bool :=
  match T with
  | .array _ _ => true
  | .class_ _ i _ => tbl.isAggregateClass i
  | _ => false

/-- Whether `T` is an aggregate that itself has no aggregate elements
([dcl.init.aggr]/16). -/
def InitType.isAggregateWithoutElements (tbl : ClassTable) (T : InitType) : Bool :=
  T.isAggregate tbl && (T.elementAt tbl 0).isNone

/-- Direct base classes of a class. -/
def ClassTable.directBases (tbl : ClassTable) (i : EntityId) : List EntityId :=
  (tbl i).subs.filter (·.isBase) |>.filterMap (·.ty.classId?)

/-- Whether class `B` is an aggregate base of class `D` ([dcl.init.aggr]/4):
`B` is `D`, or an aggregate that is a direct base class of an aggregate base
of `D`. `fuel` bounds the depth of the base-class chain searched. -/
def ClassTable.aggregateBase (tbl : ClassTable) (B : EntityId) : Nat → EntityId → Bool
  | 0, _ => false
  | fuel + 1, D =>
      (D == B && tbl.isAggregateClass D) ||
        (tbl.directBases D).any fun A => tbl.isAggregateClass A && tbl.aggregateBase B fuel A

/-- Whether a class has a non-static data member named `name`, directly
(including within anonymous unions) or in a base class. -/
def ClassTable.hasMember (tbl : ClassTable) (name : String) : Nat → EntityId → Bool
  | 0, _ => false
  | fuel + 1, i =>
      (tbl i).subs.any (fun s => !s.isStatic && !s.isBase && s.name == name) ||
        (tbl i).subs.any fun s =>
          (s.isAnonymousUnion || s.isBase) && s.ty.classId?.any (tbl.hasMember name fuel)

/-! ## Designators ([dcl.init.aggr]/4) -/

/-- The index, among the elements of class type `T`, of the element that is
the subobject described by `d` itself or that contains it (as an anonymous
union contains its members). -/
def InitType.associatedElement (tbl : ClassTable) (T : InitType) (d : SubDesc) : Option Nat :=
  match T with
  | .class_ _ _ _ =>
      let els := (T.rawSubs tbl).filter fun (_, e) => e.isElement
      let test : InitType × SubDesc → Bool := fun (t, e) =>
        (!d.isBase && !e.isBase && !e.isAnonymousUnion && e.name == d.name) ||
          (d.isBase && e.isBase && t.beq d.ty) ||
          (e.isBase && t.classId?.any (fun i => tbl.hasMember d.name 8 i)) ||
          (e.isAnonymousUnion && t.classId?.any (fun i => tbl.hasMember d.name 4 i))
      (els.zipIdx.find? fun (e, _) => test e).map (·.2)
  | _ => none

/-- Outcome of resolving the `identifier` of a designator in a class `C`. -/
inductive DesignatorResult where
  /-- Resolved: index of the associated element of the designated member. -/
  | ok (element : Nat)
  /-- No such member. -/
  | notFound
  /-- Lookup is ambiguous: several base subobjects contain the name. -/
  | ambiguous
  /-- The unique subobject containing the member has a type that is not an
  aggregate base of `C`. -/
  | notAggregateBase
  deriving Repr, DecidableEq

/-- Name lookup of the `identifier` of a designator for class `C`
([dcl.init.aggr]/4). The lookup set shall comprise a declaration set consisting
of a single non-static data member and a subobject set containing only one
subobject whose type is an aggregate base of `C`. Resolves to the index among
the elements of `C` of the associated element of the designated member. -/
def ClassTable.designate (tbl : ClassTable) (C : EntityId) (name : String) : DesignatorResult :=
  let d := tbl C
  let T := tbl.cls C
  let els := (T.rawSubs tbl).filter fun (_, e) => e.isElement
  let own := els.zipIdx.find? fun (e, _) =>
    (!e.2.isBase && !e.2.isAnonymousUnion && e.2.name == name) ||
      (e.2.isAnonymousUnion && e.1.classId?.any (fun i => tbl.hasMember name 4 i))
  match own with
  | some (_, i) => .ok i
  | none =>
      let bases := d.subs.filter fun s => s.isBase && s.ty.classId?.any (fun i => tbl.hasMember name 8 i)
      match bases with
      | [] => .notFound
      | [b] =>
          if b.ty.classId?.all tbl.isAggregateClass then
            match T.associatedElement tbl b with
            | some i => .ok i
            | none => .notFound
          else .notAggregateBase
      | _ => .ambiguous

/-! ## Constructors and overload resolution of constructor calls -/

/-- The constructor selected to default-initialize an object of the class
([over.match.ctor] for the initializer `()`): the first user-declared
constructor all of whose parameters have default arguments, if any. -/
def ClassTable.selectDefaultCtor (tbl : ClassTable) (i : EntityId) : Option CtorDesc :=
  (tbl i).ctors.find? (·.takesEmptyArgs)

/-- Whether the class has a default constructor ([class.default.ctor]). -/
def ClassTable.hasDefaultCtor (tbl : ClassTable) (i : EntityId) : Bool :=
  (tbl i).ctors.any (·.takesEmptyArgs)

/-- Overload resolution of a constructor call ([over.match], [over.match.list]). -/
inductive OverloadResult where
  /-- The unique best constructor. -/
  | selected (ctorId : Nat)
  /-- No viable constructor. -/
  | noViable
  /-- Several equally good candidates. -/
  | ambiguous
  deriving Repr, DecidableEq

/-- Resolve a constructor call on class `i` with `n` arguments: among the
viable non-deleted constructors, initializer-list constructors are favored
([over.match.list]/1); otherwise a unique viable constructor is selected. -/
def ClassTable.resolveCtor (tbl : ClassTable) (i : EntityId) (n : Nat) : OverloadResult :=
  let viable := (tbl i).ctors.filter fun c => !c.isDeleted && c.isViableFor n
  let il := viable.filter (·.isInitListCtor)
  match il, viable with
  | [c], _ => .selected c.id
  | [], [c] => .selected c.id
  | [], [] => .noViable
  | _, _ => .ambiguous
