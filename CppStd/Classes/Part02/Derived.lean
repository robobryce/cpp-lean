import CppStd.Classes.Part02.Model
import CppStd.Grammar.Rules

/-!
# [class.derived.general] General, [class.mi] Multiple base classes
-/

namespace CppStd.Classes.Part02

/-! ## Grammar of [class.derived.general]/1 -/

/-- The grammar of this subclause: `base-clause`, `base-specifier-list`,
`base-specifier`, `class-or-decltype` and `access-specifier`. -/
example : CppStd.Grammar.rule_classes_20.alts = [[.t ":", .nt "base-specifier-list"]] := rfl
example : CppStd.Grammar.rule_classes_21.alts =
  [[.nt "base-specifier", .opt (.t "...")], [.nt "base-specifier-list", .t ",", .nt "base-specifier", .opt (.t "...")]] := rfl
example : CppStd.Grammar.rule_classes_22.alts =
  [[.opt (.nt "attribute-specifier-seq"), .nt "class-or-decltype"],
   [.opt (.nt "attribute-specifier-seq"), .t "virtual", .opt (.nt "access-specifier"), .nt "class-or-decltype"],
   [.opt (.nt "attribute-specifier-seq"), .nt "access-specifier", .opt (.t "virtual"), .nt "class-or-decltype"]] := rfl
example : CppStd.Grammar.rule_classes_23.alts =
  [[.opt (.nt "nested-name-specifier"), .nt "type-name"],
   [.nt "nested-name-specifier", .t "template", .nt "simple-template-id"],
   [.nt "computed-type-specifier"]] := rfl
example : CppStd.Grammar.rule_classes_24.alts = [[.t "private"], [.t "protected"], [.t "public"]] := rfl

/-- A `class-or-decltype` ([class.derived.general]/1). -/
inductive ClassOrDecltype where
  /-- `opt nested-name-specifier type-name` -/
  | typeName (nested : List String) (name : String)
  /-- `nested-name-specifier template simple-template-id` -/
  | templateId (nested : List String) (templateName : String) (args : Nat)
  /-- `computed-type-specifier` -/
  | computed (expr : String)
  deriving Repr, DecidableEq

/-- The component names of a `class-or-decltype` are those of its
`nested-name-specifier`, `type-name` and/or `simple-template-id`; the
lookup for the component name of the `type-name` or `simple-template-id`
is type-only ([basic.lookup]). -/
def ClassOrDecltype.componentNames : ClassOrDecltype → List String
  | .typeName n name => n ++ [name]
  | .templateId n t _ => n ++ [t]
  | .computed _ => []

/-- `NS::Base` -/
def cdBase : ClassOrDecltype := .typeName ["NS"] "Base"

/-- `std::vector<T>` -/
def cdVector : ClassOrDecltype := .templateId ["std"] "vector" 1

example : cdBase.componentNames = ["NS", "Base"] := by decide
example : cdVector.componentNames = ["std", "vector"] := by decide

/-! ## [class.derived.general]/2 Direct and indirect base classes -/

/-- [class.derived.general]/2: a `class-or-decltype` shall denote a
(possibly cv-qualified) class type that is not incompletely defined; any
cv-qualifiers are ignored. -/
def BaseSpec.denotesCompleteClass (ct : ClassTable) (bs : BaseSpec) : Prop :=
  (ct.find? bs.base).map (·.isComplete) == some true

instance instDerived1 (ct : ClassTable) (bs : BaseSpec) : Decidable (bs.denotesCompleteClass ct) := by
  unfold BaseSpec.denotesCompleteClass; infer_instance

/-- The direct base class relationship: the ordered pair `(D, B)`. -/
def DirectBase (D : ClassId) (bs : BaseSpec) : ClassId × ClassId := (D, bs.base)

/-- The example `struct Base { int a, b, c; };`. -/
def dBase : Class :=
  { id := ⟨1⟩, key := ClassKey.structK, isComplete := true,
    members := [{ name := "a", kind := .data }, { name := "b", kind := .data }, { name := "c", kind := .data }] }

/-- `struct Derived : Base { int b; };` -/
def dDerived : Class :=
  { id := ⟨2⟩, key := ClassKey.structK, bases := [{ base := ⟨1⟩ }], members := [{ name := "b", kind := .data }] }

/-- `struct Derived2 : Derived { int c; };` -/
def dDerived2 : Class :=
  { id := ⟨3⟩, key := ClassKey.structK, bases := [{ base := ⟨2⟩ }], members := [{ name := "c", kind := .data }] }

/-- The table of the example. -/
def derivedTable : ClassTable := { classes := [dBase, dDerived, dDerived2] }

/-- A direct base class shall be completely defined. -/
example : (dDerived.bases[0]!).denotesCompleteClass derivedTable := by decide
example : ¬({ base := ⟨9⟩ } : BaseSpec).denotesCompleteClass derivedTable := by decide
example : ¬({ base := ⟨1⟩ } : BaseSpec).denotesCompleteClass { derivedTable with classes := [{ dBase with isComplete := false }] } := by
  decide

/-- The direct base class pair for `Derived`. -/
example : DirectBase ⟨2⟩ (dDerived.bases[0]!) = (⟨2⟩, ⟨1⟩) := rfl

/-- [class.derived.general]/2: `B` is a base class of `D` if it is a direct
base class of `D` or a direct base class of one of `D`'s base classes
(indexed by a depth bound so that the relation is decidable). -/
inductive IsBaseClass (ct : ClassTable) : Nat → ClassId → ClassId → Prop
  | direct (d : Nat) (D : ClassId) (bs : BaseSpec) (h : bs ∈ ct.basesOf D) :
      IsBaseClass ct (d + 1) D bs.base
  | indirect (d : Nat) (D B : ClassId) (bs : BaseSpec) (h : bs ∈ ct.basesOf D)
      (hb : IsBaseClass ct d bs.base B) : IsBaseClass ct (d + 1) D B

/-- Decision procedure for `IsBaseClass`. -/
def ClassTable.isBaseClassB (ct : ClassTable) : Nat → ClassId → ClassId → Bool
  | 0, _, _ => false
  | d + 1, D, B => (ct.basesOf D).any (fun bs => bs.base == B || ct.isBaseClassB d bs.base B)

theorem IsBaseClass.iff (ct : ClassTable) (d : Nat) : ∀ (D B : ClassId),
    ct.isBaseClassB d D B = true ↔ IsBaseClass ct d D B := by
  induction d with
  | zero =>
    intro D B
    constructor
    · intro h; exact Bool.noConfusion h
    · intro h; cases h
  | succ d ih =>
    intro D B
    simp only [ClassTable.isBaseClassB, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · intro h
      match h with
      | ⟨bs, hbs, h1⟩ =>
        cases h1 with
        | inl h1 => rw [← h1]; exact IsBaseClass.direct d D bs hbs
        | inr h1 => exact IsBaseClass.indirect d D B bs hbs ((ih bs.base B).mp h1)
    · intro h
      cases h with
      | direct _ _ bs hbs => exact ⟨bs, hbs, Or.inl rfl⟩
      | indirect _ _ _ bs hbs hb => exact ⟨bs, hbs, Or.inr ((ih bs.base B).mpr hb)⟩

instance instDerived2 (ct : ClassTable) (d : Nat) (D B : ClassId) : Decidable (IsBaseClass ct d D B) :=
  decidable_of_iff _ (IsBaseClass.iff ct d D B)

/-- A class is an *indirect* base class of another if it is a base class but
not a direct base class. -/
def IsIndirectBaseClass (ct : ClassTable) (D B : ClassId) : Prop :=
  IsBaseClass ct 6 D B ∧ ¬(ct.basesOf D).any (·.base == B)

instance instDerived3 (ct : ClassTable) (D B : ClassId) : Decidable (IsIndirectBaseClass ct D B) := by
  unfold IsIndirectBaseClass; infer_instance

/-- `Base` is a base class of `Derived2` (through `Derived`). -/
example : IsBaseClass derivedTable 3 ⟨3⟩ ⟨1⟩ :=
  IsBaseClass.indirect 2 ⟨3⟩ ⟨1⟩ (dDerived2.bases[0]!) (by
      show dDerived2.bases[0]! ∈ derivedTable.basesOf ⟨3⟩; decide)
    (IsBaseClass.direct 1 ⟨2⟩ (dDerived.bases[0]!) (by
      show dDerived.bases[0]! ∈ derivedTable.basesOf ⟨2⟩; decide))

/-- `Base` is an indirect base class of `Derived2`. -/
example : IsIndirectBaseClass derivedTable ⟨3⟩ ⟨1⟩ := by decide

/-- `Base` is a direct (hence not indirect) base class of `Derived`. -/
example : ¬IsIndirectBaseClass derivedTable ⟨2⟩ ⟨1⟩ := by
  decide

/-- [class.derived.general]/2: members of a base class are also members of
the derived class, computed here by bounded lookup through the base
classes. -/
def ClassTable.allMembers (ct : ClassTable) : Nat → ClassId → List ClassMember
  | 0, _ => []
  | d + 1, c =>
    ct.membersOf c ++ ((ct.find? c).map (·.directBases) |>.getD []).flatMap (allMembers ct d)


/-- `c` of `Derived2` names `Derived::c` (hiding `Base::c`); `a` is inherited. -/
example : (derivedTable.allMembers 3 ⟨3⟩).map (·.name) = ["c", "b", "a", "b", "c"] := by decide

/-- A base member hidden in the derived class can be referred to with the
scope resolution operator `::`. -/
def qualifiedMember (base : String) (name : String) : String := base ++ "::" ++ name

/-- [class.derived.general]/2 (note): a pointer to a derived class can be
implicitly converted to a pointer to an accessible, unambiguous base class. -/
def convertibleToBase (accessible : Bool) (unambiguous : Bool) : Bool := accessible && unambiguous

example : convertibleToBase true true := by decide
example : !convertibleToBase false true := by decide
example : !convertibleToBase true false := by decide

/-! ## [class.derived.general]/3 Base class subobjects -/

/-- [class.derived.general]/3: the `base-specifier-list` specifies the type
of the base class subobjects contained in an object of the derived class
type: for `Derived2`, a `Derived` subobject which in turn has a `Base`
subobject. -/
def ClassTable.baseSubobjectPaths (ct : ClassTable) : Nat → ClassId → List (List ClassId)
  | 0, _ => []
  | d + 1, c =>
    ((ct.find? c).map (·.directBases) |>.getD []).flatMap (fun b => [[b]] ++ (baseSubobjectPaths ct d b).map (fun x => b :: x))

/-- An object of class `Derived2` has a subobject of class `Derived` which
in turn has a subobject of class `Base`. -/
example : derivedTable.baseSubobjectPaths 3 ⟨3⟩ = [[⟨2⟩], [⟨2⟩, ⟨1⟩]] := by decide

/-- [class.derived.general]/4: a `base-specifier` followed by an ellipsis is
a pack expansion ([temp.variadic]). -/
example : ({ base := ⟨0⟩, isPackExpansion := true } : BaseSpec).isPackExpansion := by decide

/-- The grammar allows `opt ...` after each `base-specifier`. -/
example : CppStd.Grammar.rule_classes_21.alts[0] = [.nt "base-specifier", .opt (.t "...")] := rfl

/-- [class.derived.general]/5: the order in which base class subobjects are
allocated in the most derived object is unspecified. -/
def baseSubobjectAllocationOrder : BehaviorClass := .unspecified

/-- [class.derived.general]/5 (note): a derived class and its base class
subobjects form a directed acyclic graph ("subobject lattice"). -/
def SubobjectLattice (ct : ClassTable) (D : ClassId) : Prop :=
  (ct.baseSubobjectPaths 6 D).all (fun p => decide (p.eraseDups.length = p.length)) = true

instance instDerived4 (ct : ClassTable) (D : ClassId) : Decidable (SubobjectLattice ct D) := by
  unfold SubobjectLattice; infer_instance

/-- The lattice of `Derived2` is acyclic. -/
example : SubobjectLattice derivedTable ⟨3⟩ := by decide

/-- [class.derived.general]/7 (note): two subobjects of the same class type
in the same most derived object cannot be allocated at the same address
(even if of zero size). -/
def distinctAddresses (addr : ClassId → Nat) (occurrences : List ClassId) : Prop :=
  ∀ i j, i < j → j < occurrences.length → addr occurrences[i]! ≠ addr occurrences[j]!

/-! ## [class.mi] Multiple base classes -/

/-- [class.mi]/1: a class can be derived from any number of base classes. -/
def ClassTable.directBaseCount (ct : ClassTable) (c : ClassId) : Nat :=
  (ct.find? c).map (·.bases.length) |>.getD 0

/-- `class D : public A, public B, public C { };` -/
def miD : Class := { id := ⟨4⟩, bases := [{ base := ⟨1⟩ }, { base := ⟨2⟩ }, { base := ⟨3⟩ }] }

example : ({ classes := [miD] } : ClassTable).directBaseCount ⟨4⟩ = 3 := by decide

/-- [class.mi]/2 (note): the order of derivation is not significant except
for initialization, cleanup and storage layout. -/
inductive OrderSignificance where
  | initialization | cleanup | storageLayout

/-- [class.mi]/3: a class shall not be specified as a direct base class of a
derived class more than once. -/
def Class.noDuplicateDirectBases (c : Class) : Prop := c.directBases.Nodup

instance instDerived5 (c : Class) : Decidable c.noDuplicateDirectBases := by
  unfold Class.noDuplicateDirectBases; infer_instance

/-- `class Y : public X, public X { };`: error. -/
example : ¬({ id := ⟨2⟩, bases := [{ base := ⟨1⟩ }, { base := ⟨1⟩ }] } : Class).noDuplicateDirectBases := by
  decide

/-- `class C : public A, public B` is well-formed although `L` is an
indirect base class twice. -/
def miL : Class := { id := ⟨1⟩, members := [{ name := "next", kind := .data }] }
def miA : Class := { id := ⟨2⟩, bases := [{ base := ⟨1⟩ }] }
def miB : Class := { id := ⟨3⟩, bases := [{ base := ⟨1⟩ }] }
def miC : Class := { id := ⟨4⟩, bases := [{ base := ⟨2⟩ }, { base := ⟨3⟩ }], members := [{ name := "f", kind := .function }] }
def miD2 : Class := { id := ⟨5⟩, bases := [{ base := ⟨2⟩ }, { base := ⟨1⟩ }], members := [{ name := "f", kind := .function }] }
def miTable : ClassTable := { classes := [miL, miA, miB, miC, miD2] }

example : miC.noDuplicateDirectBases := by decide
example : miD2.noDuplicateDirectBases := by decide

/-- `L` is an indirect base class of `C` twice. -/
example : ((miTable.baseSubobjectPaths 3 ⟨4⟩).filter (fun x => x.contains ⟨1⟩)).length = 2 := by decide

/-- [class.mi]/3 (note): lookup of a non-static data member or member
function of a class that is an indirect base class more than once is
ambiguous; static members, enumerations and types can be referred to
unambiguously. -/
def ClassTable.lookupAmbiguous (ct : ClassTable) (D : ClassId) (name : String) (kind : MemberKind) : Bool :=
  if kind == .staticData || kind == .staticFunction || kind == .enumeration || kind == .nestedClass || kind == .typeAlias then
    false
  else
    let hits := (ct.baseSubobjectPaths 6 D).map (fun p =>
      match p.getLast? with
      | none => none
      | some b => (ct.membersOf b).find? (fun (m : ClassMember) => m.name == name && m.kind == kind))
    1 < hits.countP (·.isSome)

/-- `C::f` referring to `next` is ambiguous without qualification. -/
example : miTable.lookupAmbiguous ⟨4⟩ "next" .data := by decide

/-- The static members, enumerations and types of `L` are unambiguous. -/
example : !miTable.lookupAmbiguous ⟨4⟩ "next" .staticData := by decide

/-- `A::next = B::next;` with explicit qualification is well-formed. -/
def Qualified.lookupOk (base : ClassId) (ct : ClassTable) (name : String) : Bool :=
  (ct.allMembers 6 base).any (·.name == name)

example : Qualified.lookupOk ⟨2⟩ miTable "next" := by decide
example : Qualified.lookupOk ⟨3⟩ miTable "next" := by decide

/-! ## [class.mi]/4 Virtual and non-virtual base classes -/

/-- A base class specifier without `virtual` specifies a non-virtual base
class; one with `virtual` specifies a virtual base class. -/
def BaseSpec.isVirtualBase (bs : BaseSpec) : Bool := bs.virtual

/-- A *transitively virtual* base class is a virtual base class or a base
class thereof. -/
def ClassTable.isTransitivelyVirtual (ct : ClassTable) : Nat → ClassId → ClassId → Bool
  | 0, _, _ => false
  | d + 1, D, B =>
    (ct.basesOf D).any (fun bs =>
      (bs.base == B && bs.virtual) || isTransitivelyVirtual ct d bs.base B)

/-- One subobject occurrence of class `B` in the lattice of `D`: the list of
classes that contain it or declare it (its "containers": the most derived
class and the path down to and including the subobject), with all occurrences
reached through a `virtual` edge to `B` sharing a single subobject. -/
def ClassTable.baseSubobjectContainers (ct : ClassTable) (D B : ClassId) : List (List ClassId) :=
  let ps := ct.baseSubobjectPaths 6 D
  let toB := ps.filter (fun p => p.getLast? == some B)
  let viaVirtual := toB.filter (fun p =>
    match p.reverse with
    | _ :: c :: _ => (ct.basesOf c).any (fun bs => bs.base == B && bs.virtual)
    | [_] => (ct.basesOf D).any (fun bs => bs.base == B && bs.virtual)
    | _ => false)
  let viaNonVirtual := toB.filter (fun p =>
    match p.reverse with
    | _ :: c :: _ => (ct.basesOf c).any (fun bs => bs.base == B && !bs.virtual)
    | [_] => (ct.basesOf D).any (fun bs => bs.base == B && !bs.virtual)
    | _ => false)
  viaNonVirtual.map (fun p => D :: p) ++
    (if viaVirtual.isEmpty then [] else [(D :: viaVirtual.flatMap id).eraseDups])

/-- [class.mi]/4: for each distinct occurrence of a non-virtual base class
in the lattice of the most derived class, the most derived object contains a
corresponding distinct base class subobject; for each distinct base class
specified virtual, a single subobject. -/
def ClassTable.subobjectCount (ct : ClassTable) (D B : ClassId) : Nat :=
  (ct.baseSubobjectContainers D B).length

/-- The example of [class.mi]/4 (note): `C : A, B` with `A, B : L`
(non-virtual): an object of `C` has two `L` subobjects. -/
example : miTable.subobjectCount ⟨4⟩ ⟨1⟩ = 2 := by decide

/-- `class V { }; class A : virtual public V { }; class B : virtual public V { }; class C : public A, public B { };` -/
def miV : Class := { id := ⟨6⟩ }
def miAv : Class := { id := ⟨7⟩, bases := [{ base := ⟨6⟩, virtual := true }] }
def miBv : Class := { id := ⟨8⟩, bases := [{ base := ⟨6⟩, virtual := true }] }
def miCv : Class := { id := ⟨9⟩, bases := [{ base := ⟨7⟩ }, { base := ⟨8⟩ }] }

/-- The virtual-base table. -/
def virtTable : ClassTable := { classes := [miV, miAv, miBv, miCv] }

/-- A single subobject of type `V` is shared by every base class subobject
that has a virtual base class of type `V`. -/
example : virtTable.subobjectCount ⟨9⟩ ⟨6⟩ = 1 := by decide

/-- Its containers are `A`, `B` and `C`. -/
example : (virtTable.baseSubobjectContainers ⟨9⟩ ⟨6⟩)[0]! = [⟨9⟩, ⟨7⟩, ⟨6⟩, ⟨8⟩] := by decide

/-- Without `virtual`, the same lattice yields two `V` subobjects. -/
example : ({ virtTable with classes := [miV, { miAv with bases := [{ base := ⟨6⟩ }] },
    { miBv with bases := [{ base := ⟨6⟩ }] }, miCv] } : ClassTable).subobjectCount ⟨9⟩ ⟨6⟩ = 2 := by decide

/-- The example of [class.mi]/6 (note): `class B { }; class X : virtual public B
{ }; class Y : virtual public B { }; class Z : public B { }; class AA : public
X, public Y, public Z { };` -/
def mixB : Class := { id := ⟨1⟩ }
def mixX : Class := { id := ⟨2⟩, bases := [{ base := ⟨1⟩, virtual := true }] }
def mixY : Class := { id := ⟨3⟩, bases := [{ base := ⟨1⟩, virtual := true }] }
def mixZ : Class := { id := ⟨4⟩, bases := [{ base := ⟨1⟩ }] }
def mixAA : Class := { id := ⟨5⟩, bases := [{ base := ⟨2⟩ }, { base := ⟨3⟩ }, { base := ⟨4⟩ }] }
def mixTable : ClassTable := { classes := [mixB, mixX, mixY, mixZ, mixAA] }

/-- `AA` has two subobjects of class `B`: `Z`'s `B` and the virtual `B`
shared by `X` and `Y`. -/
example : mixTable.subobjectCount ⟨5⟩ ⟨1⟩ = 2 := by decide

/-- One of them is the virtual occurrence shared by `X` and `Y`. -/
example : (mixTable.baseSubobjectContainers ⟨5⟩ ⟨1⟩).any (fun c => c.contains ⟨2⟩ && c.contains ⟨3⟩) := by
  decide

/-- The other is `Z`'s non-virtual `B`, contained in `AA` and `Z`. -/
example : (mixTable.baseSubobjectContainers ⟨5⟩ ⟨1⟩).any (fun c => c == [⟨5⟩, ⟨4⟩, ⟨1⟩]) := by decide

/-- A transitively virtual base class: `B` is transitively virtual in `AA`. -/
example : mixTable.isTransitivelyVirtual 6 ⟨5⟩ ⟨1⟩ := by decide

/-- In `miC` (no virtual bases), `L` is not transitively virtual. -/
example : !miTable.isTransitivelyVirtual 6 ⟨4⟩ ⟨1⟩ := by decide

end CppStd.Classes.Part02
