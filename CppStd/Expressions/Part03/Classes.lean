import CppStd.Expressions.Part03.Common

/-!
# Class relationships and members

Facts about classes that [expr.post] relies on are owned by other subclauses
([class.derived], [class.mi], [class.access.base], [class.member.lookup],
[class.virtual], [dcl.enum]). They are modelled here by a finite class graph
from which the relationships the draft defines are computed: a subobject of a
most derived object of class `D` is identified by the path of classes leading
to it, where the path restarts at a virtual base class, since all paths
through a virtual base denote the same subobject ([class.mi]).
-/

namespace CppStd.Expressions.Part03

/-! ## Declarations -/

/-- Class and enumeration ids are written as numerals in examples. -/
instance ofNatEntityId {n : Nat} : OfNat EntityId n := ⟨⟨n⟩⟩

/-- The class (or enumeration) with index `n`. -/
def cls (n : Nat) : EntityId := ⟨n⟩

/-- Access of a base class ([class.access.base]). -/
inductive Access where
  | publ | prot | priv
  deriving Repr, DecidableEq, Inhabited

/-- One direct base class ([class.derived]/2). -/
structure BaseDecl where
  base : EntityId
  access : Access := .publ
  virtual : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- What an `id-expression` after `.` or `->` can designate
([class.mem.general], [dcl.enum], [expr.ref]/8). -/
inductive MemberKind where
  | staticDataMember
  | nonStaticDataMember
  | staticMemberFunction
  | nonStaticMemberFunction
  /-- An overload set; the member function is selected by overload resolution
  and `isStatic` tells whether the selection is a static member function. -/
  | overloadSet (isStatic : Bool)
  | enumerator
  | nestedType
  /-- A direct base class relationship `(D, B)` designated by a
  splice-expression ([expr.ref]/8). -/
  | directBaseClass (D B : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- A member of a class, as [expr.ref] needs it. -/
structure Member where
  name : String
  kind : MemberKind
  /-- Declared type of the member (for an overload set: the type of the
  selected function). -/
  ty : QualType
  isMutable : Bool := false
  isBitField : Bool := false
  deriving Inhabited

/-- Facts about one class. -/
structure ClassInfo where
  bases : List BaseDecl := []
  complete : Bool := true
  /-- Has at least one virtual function or virtual base ([class.virtual]). -/
  polymorphic : Bool := false
  /-- Abstract class ([class.abstract]). -/
  abstract : Bool := false
  members : List Member := []
  deriving Inhabited

/-- A finite class graph. `classList` lists all classes; `info` gives the
facts for each. -/
structure ClassGraph where
  classList : List EntityId
  info : EntityId → ClassInfo
  deriving Inhabited

namespace ClassGraph

/-- Direct base class declarations of a class. -/
def basesOf (g : ClassGraph) (c : EntityId) : List BaseDecl := (g.info c).bases

/-- The identity of a base class subobject: the path of classes from the most
derived class, restarted at a virtual base class. -/
abbrev SubobjectPath := List EntityId

/-- The class type of a subobject path. -/
def pathClass? : SubobjectPath → Option EntityId
  | p => p.getLast?

/-- One-step extensions of a subobject path along direct bases. -/
def expandPath (g : ClassGraph) (p : SubobjectPath) : List SubobjectPath :=
  match pathClass? p with
  | none => []
  | some c => (g.basesOf c).flatMap fun b => [if b.virtual then [b.base] else p ++ [b.base]]

/-- One round of adding all direct base subobjects. -/
def step (g : ClassGraph) (acc : List SubobjectPath) : List SubobjectPath :=
  (acc ++ acc.flatMap (expandPath g)).eraseDups

/-- All base class subobjects of a most derived object of class `D`
([intro.object], [class.mi]). Each path has at most `classList.length + 1`
entries, so as many rounds suffice. -/
def subobjects (g : ClassGraph) (D : EntityId) : List SubobjectPath :=
  (List.range (g.classList.length + 1)).foldl (fun acc _ => g.step acc) [[D]]

/-- Base class edges between subobjects: (derived subobject, base subobject,
whether the base is public). -/
def edges (g : ClassGraph) (D : EntityId) : List (SubobjectPath × SubobjectPath × Bool) :=
  (g.subobjects D).flatMap fun p =>
    match pathClass? p with
    | none => []
    | some c => (g.basesOf c).flatMap fun b =>
      [(p, if b.virtual then [b.base] else p ++ [b.base], b.access == .publ)]

/-- Subobjects directly below `p` through public edges. -/
def publicChildren (g : ClassGraph) (D : EntityId) (p : SubobjectPath) : List SubobjectPath :=
  ((g.edges D).filter fun e => e.1 == p && e.2.2).map fun e => e.2.1

/-- Subobjects reachable from `p` through public edges only (including `p`):
"p is a public base class subobject" of each of them, [class.access.base]. -/
def publicBelow (g : ClassGraph) (D : EntityId) (p : SubobjectPath) : List SubobjectPath :=
  (List.range (g.classList.length + 1)).foldl
    (fun acc _ => (acc ++ acc.flatMap (g.publicChildren D)).eraseDups) [p]

/-- `publicReachable D p q`: `q` is a public base class subobject of `p`
([class.access.base]: `p` is derived from `q` through public edges). -/
def publicReachable (g : ClassGraph) (D : EntityId) (p q : SubobjectPath) : Bool :=
  q ∈ g.publicBelow D p

/-- `B` is a base class of `D` ([class.derived]/1). -/
def isBase (g : ClassGraph) (B D : EntityId) : Bool :=
  ((g.subobjects D).filter fun p => pathClass? p == some B && p != [D]).length > 0

/-- Number of subobjects of type `B` in a most derived object of type `D`. -/
def countSubobjects (g : ClassGraph) (B D : EntityId) : Nat :=
  ((g.subobjects D).filter fun p => pathClass? p == some B && p != [D]).length

/-- `B` is an ambiguous base class of `D` ([class.member.lookup], [class.access.base]/2):
`D` has more than one subobject of type `B`. -/
def isAmbiguousBase (g : ClassGraph) (B D : EntityId) : Bool := g.countSubobjects B D > 1

/-- `B` is a transitively virtual base class of `D` ([class.mi]/1): some
subobject path restarts at `B`. -/
def isVirtualBase (g : ClassGraph) (B D : EntityId) : Bool :=
  (g.subobjects D).any fun p =>
    (pathClass? p).any fun c => (g.basesOf c).any fun b => b.virtual && b.base == B

/-- A virtual base declaration anywhere below `D` makes `B` a transitively
virtual base of `D`; a plain non-virtual hierarchy has none. -/
theorem isVirtualBase_iff (g : ClassGraph) (B D : EntityId) :
    g.isVirtualBase B D = true ↔ ∃ p ∈ g.subobjects D, ∃ c ∈ pathClass? p,
      ∃ b ∈ g.basesOf c, b.virtual = true ∧ b.base = B := by
  simp [isVirtualBase, List.any_eq_true, Option.any_eq_true, and_assoc]

/-- `B` is an accessible (public) base class of `D` from a context outside
`D`: some `B` subobject is a public base of the `D` subobject
([class.access.base]). -/
def isAccessibleBase (g : ClassGraph) (B D : EntityId) : Bool :=
  ((g.subobjects D).filter fun p => pathClass? p == some B && g.publicReachable D [D] p).length > 0

/-- A valid standard conversion from "pointer to D" to "pointer to B" exists
([conv.ptr]/3) iff `B` is an accessible, unambiguous base of `D`. -/
def hasStdConvPtrUp (g : ClassGraph) (B D : EntityId) : Bool :=
  g.isBase B D && g.isAccessibleBase B D && !g.isAmbiguousBase B D

def isComplete (g : ClassGraph) (c : EntityId) : Bool := (g.info c).complete

def isPolymorphic (g : ClassGraph) (c : EntityId) : Bool := (g.info c).polymorphic

/-- Members of class `c` (direct members). -/
def membersOf (g : ClassGraph) (c : EntityId) : List Member := (g.info c).members

/-- Find a member by name among the direct members of `c`. -/
def member? (g : ClassGraph) (c : EntityId) (n : String) : Option Member :=
  (g.membersOf c).find? fun m => m.name == n

end ClassGraph

/-- Facts about enumeration types ([dcl.enum]) that this unit needs. -/
structure EnumInfo where
  /-- Scoped enumeration ([dcl.enum]/2). -/
  isScoped : Bool := false
  /-- Fixed underlying type, if any ([dcl.enum]/7). -/
  underlying : Option Fundamental := none
  deriving Repr, DecidableEq, Inhabited

/-- The compile-time environment of a program fragment: classes and
enumerations as the draft defines them elsewhere. -/
structure Env where
  graph : ClassGraph
  enumInfo : EntityId → EnumInfo
  deriving Inhabited

namespace Env

def isScopedEnum (E : Env) (q : QualType) : Bool :=
  match q.ty with
  | .enum id => (E.enumInfo id).isScoped
  | _ => false

def isUnscopedEnumOrIntegral (E : Env) (q : QualType) : Bool :=
  match q.ty with
  | .fundamental f => f.isIntegral
  | .enum id => !(E.enumInfo id).isScoped
  | _ => false

end Env

end CppStd.Expressions.Part03
