import CppStd.Core
import CppStd.Iostreams.Part02.Types

/-!
# [fpos] Class template `fpos`

Model: a file position is an `Int` (the `streamoff` = `Off` offset `O(p)`) together with a
state object of type `stateT`.  Equality of positions is the equality of their
offsets; the state object is carried along but does not participate in the
comparison ([fpos.operations] `p == q`, `P(O(p)) == p`).
-/

namespace CppStd.Iostreams.Part02

/-- [fpos.operations]/1: the requirements on `stateT`: DefaultConstructible,
CopyConstructible, CopyAssignable and Destructible.  Modelled as the existence of
a default value together with (total) copy and assignment functions; the three
"trivially" predicates record `is_trivially_copy_constructible_v<stateT>`,
`is_trivially_copy_assignable_v<stateT>` and `is_trivially_destructible_v<stateT>`. -/
structure StateT where
  /-- The type `stateT`. -/
  carrier : Type
  /-- DefaultConstructible. -/
  default : carrier
  /-- CopyConstructible / CopyAssignable: copying or assignment yields a value
  indistinguishable from the source, here the value itself. -/
  copy : carrier → carrier
  copy_self : ∀ s, copy s = s
  /-- `is_trivially_copy_constructible_v<stateT>`. -/
  triviallyCopyConstructible : Bool
  /-- `is_trivially_copy_assignable_v<stateT>`. -/
  triviallyCopyAssignable : Bool
  /-- `is_trivially_destructible_v<stateT>`. -/
  triviallyDestructible : Bool

/-- [fpos.general] synopsis: `template<class stateT> class fpos` with the
exposition-only member `stateT st;`. -/
structure Fpos (S : StateT) where
  /-- `O(p)`: the `streamoff` offset. -/
  offset : Int
  /-- `st`: the state object. -/
  st : S.carrier

instance (S : StateT) : Inhabited (Fpos S) := ⟨{ offset := 0, st := S.default }⟩

namespace Fpos

/-- [fpos.operations] table, row `P(o)`: `P(o)` converts from `offset` and
value-initializes the state object. -/
def ofOffset (S : StateT) (o : Int) : Fpos S := { offset := o, st := S.default }

/-- [fpos.operations] table, rows `P()` and `P p;`: `P()` is `P(0)`. -/
def init (S : StateT) : Fpos S := ofOffset S 0

/-- [fpos.operations] table, row `O(p)`: converts to `offset`. -/
def toOffset {S : StateT} (p : Fpos S) : Int := p.offset

/-- [fpos.operations] table, row `p == q`: two positions compare equal exactly
when their offsets are equal (hence `p == q` only if `O(p) == O(q)`). -/
def eq {S : StateT} (p q : Fpos S) : Prop := p.offset = q.offset

/-- [fpos.operations] table, row `p != q`: `!(p == q)`. -/
def ne {S : StateT} (p q : Fpos S) : Prop := ¬ p.eq q

/-- [fpos.operations] table, row `p + o`: `+` offset. -/
def addOffset {S : StateT} (p : Fpos S) (o : Int) : Fpos S :=
  { p with offset := p.offset + o }

/-- [fpos.operations] table, row `pl += o`: `+=` offset. -/
def addOffsetSelf {S : StateT} (p : Fpos S) (o : Int) : Fpos S := addOffset p o

/-- [fpos.operations] table, row `p - o`: `-` offset. -/
def subOffset {S : StateT} (p : Fpos S) (o : Int) : Fpos S :=
  { p with offset := p.offset - o }

/-- [fpos.operations] table, row `pl -= o`: `-=` offset. -/
def subOffsetSelf {S : StateT} (p : Fpos S) (o : Int) : Fpos S := subOffset p o

/-- [fpos.operations] table, row `o + p`: convertible to `P`, semantically `p + o`. -/
def offsetAdd {S : StateT} (o : Int) (p : Fpos S) : Fpos S := addOffset p o

/-- [fpos.operations] table, row `p - q`: distance. -/
def distance {S : StateT} (p q : Fpos S) : Int := p.offset - q.offset

/-- [fpos.members]/1: `void state(stateT s)` assigns `s` to `st`. -/
def setState {S : StateT} (p : Fpos S) (s : S.carrier) : Fpos S := { p with st := s }

/-- [fpos.members]/2: `state()` returns the current value of `st`. -/
def state {S : StateT} (p : Fpos S) : S.carrier := p.st

theorem state_setState {S : StateT} (p : Fpos S) (s : S.carrier) :
    (setState p s).state = s := rfl

/-- `state(s)` leaves the offset alone. -/
theorem setState_offset {S : StateT} (p : Fpos S) (s : S.carrier) :
    (setState p s).offset = p.offset := rfl

/-! ### Table [fpos.operations] as data -/

/-- One row of table [fpos.operations]: expression, return type, operational
semantics and assertion/note. -/
structure OperationRow where
  /-- The expression column. -/
  expression : String
  /-- The return type column. -/
  returnType : String
  /-- The operational semantics column. -/
  semantics : String
  /-- The assertion/note column (empty when none). -/
  note : String
  deriving Repr, DecidableEq

/-- Table [fpos.operations] "Position type requirements", rows in order. -/
def operationRows : List OperationRow :=
  [ { expression := "P(o)", returnType := "P", semantics := "converts from offset",
      note := "Effects: value-initializes the state object." },
    { expression := "P p(o); P p = o;", returnType := "", semantics := "",
      note := "Effects: value-initializes the state object. Ensures: p == P(o) is true." },
    { expression := "P()", returnType := "P", semantics := "P(0)", note := "" },
    { expression := "P p;", returnType := "", semantics := "P p(0);", note := "" },
    { expression := "O(p)", returnType := "streamoff", semantics := "converts to offset",
      note := "P(O(p)) == p" },
    { expression := "p == q", returnType := "bool", semantics := "",
      note := "Remarks: only if o == o2." },
    { expression := "p != q", returnType := "bool", semantics := "!(p == q)", note := "" },
    { expression := "p + o", returnType := "P", semantics := "+ offset",
      note := "Remarks: with ql = p + o, then: ql - o == p" },
    { expression := "pl += o", returnType := "P&", semantics := "+= offset",
      note := "Remarks: with ql = pl; before the +=, then: pl - o == ql" },
    { expression := "p - o", returnType := "P", semantics := "- offset",
      note := "Remarks: with ql = p - o, then: ql + o == p" },
    { expression := "pl -= o", returnType := "P&", semantics := "-= offset",
      note := "Remarks: with ql = pl; before the -=, then: pl + o == ql" },
    { expression := "o + p", returnType := "convertible to P", semantics := "p + o",
      note := "P(o + p) == p + o" },
    { expression := "p - q", returnType := "streamoff", semantics := "distance",
      note := "p == q + (p - q)" } ]

#guard operationRows.length == 13

/-! ### The operational semantics of the table -/

/-! `omega` does not see through the `Off` abbreviation; the linear facts the
table's remarks need are isolated here. -/
theorem off_add_sub (a b : Int) : a + b - b = a := by omega
theorem off_sub_add (a b : Int) : a - b + b = a := by omega
theorem off_add_comm (a b : Int) : a + b = b + a := by omega
theorem off_add_distance (p q : Int) : q + (p - q) = p := by omega
theorem off_sub_distance (p q : Int) : p - (p - q) = q := by omega

/-- Row `P p(o); P p = o;`: `p == P(o)` is `true`. -/
theorem eq_ofOffset {S : StateT} (o : Int) : Fpos.eq (ofOffset S o) (ofOffset S o) := rfl

/-- Row `O(p)`: `P(O(p)) == p`. -/
theorem eq_ofOffset_toOffset {S : StateT} (p : Fpos S) : Fpos.eq (ofOffset S p.toOffset) p := rfl

/-- Row `p == q`: equality is an equivalence relation. -/
theorem eq_refl {S : StateT} (p : Fpos S) : p.eq p := rfl
theorem eq_symm {S : StateT} {p q : Fpos S} (h : p.eq q) : q.eq p := h.symm
theorem eq_trans {S : StateT} {p q r : Fpos S} (h1 : p.eq q) (h2 : q.eq r) : p.eq r := h1.trans h2

/-- Row `p == q`, Remarks: `p == q` is `true` only if `o == o2`, where `p` is obtained from
`o` converted to `P` (or a copy of such a value) and `q` from `o2`. -/
theorem eq_of_converted {S : StateT} (o o2 : Int) (h : (ofOffset S o).eq (ofOffset S o2)) :
    o = o2 := h

/-- Copying a `P` value preserves `O(p)`; the remark quantifies over such copies. -/
theorem eq_copy {S : StateT} (p : Fpos S) (s : S.carrier) : (setState p s).toOffset = p.toOffset := rfl

/-- Row `p != q`: `!(p == q)`. -/
theorem ne_iff {S : StateT} (p q : Fpos S) : p.ne q ↔ ¬ p.eq q := Iff.rfl

/-- Row `p + o`, Remarks: with `ql = p + o`, `ql - o == p`. -/
theorem addOffset_subOffset {S : StateT} (p : Fpos S) (o : Int) :
    (subOffset (addOffset p o) o).eq p := by
  simp only [eq, subOffset, addOffset]; exact off_add_sub _ _

/-- Row `pl += o`, Remarks: with `ql = pl;` before the `+=`, `pl - o == ql`. -/
theorem addOffsetSelf_sub {S : StateT} (pl : Fpos S) (o : Int) :
    (subOffset (addOffsetSelf pl o) o).eq pl := by
  simp only [eq, addOffsetSelf, subOffset, addOffset]; exact off_add_sub _ _

/-- Row `p - o`, Remarks: with `ql = p - o`, `ql + o == p`. -/
theorem subOffset_addOffset {S : StateT} (p : Fpos S) (o : Int) :
    (addOffset (subOffset p o) o).eq p := by
  simp only [eq, subOffset, addOffset]; exact off_sub_add _ _

/-- Row `pl -= o`, Remarks: with `ql = pl;` before the `-=`, `pl + o == ql`. -/
theorem subOffsetSelf_add {S : StateT} (pl : Fpos S) (o : Int) :
    (addOffset (subOffsetSelf pl o) o).eq pl := subOffset_addOffset pl o

/-- Row `o + p`: semantically `p + o`. -/
theorem offsetAdd_eq {S : StateT} (o : Int) (p : Fpos S) : offsetAdd o p = addOffset p o := rfl

/-- Row `o + p`, note: `P(o + p) == p + o`. -/
theorem eq_offsetAdd {S : StateT} (o : Int) (p : Fpos S) :
    (ofOffset S (o + p.toOffset)).eq (offsetAdd o p) := by
  simp only [eq, ofOffset, offsetAdd, addOffset, toOffset]; exact off_add_comm _ _

/-- Row `p - q`: `p == q + (p - q)`. -/
theorem eq_add_distance {S : StateT} (p q : Fpos S) :
    p.eq (addOffset q (distance p q)) := by
  simp only [eq, addOffset, distance]; exact (off_add_distance p.offset q.offset).symm

/-- Row `p - q` in the other direction: `q == p - (p - q)`. -/
theorem eq_sub_distance {S : StateT} (p q : Fpos S) :
    q.eq (subOffset p (distance p q)) := by
  simp only [eq, subOffset, distance]; exact (off_sub_distance p.offset q.offset).symm

/-! ### Invalid position values -/

/-- [fpos.operations]/2: stream operations returning `traits::pos_type` return
`P(O(-1))` as the invalid value signalling an error. -/
def invalid (S : StateT) : Fpos S := ofOffset S (-1)

theorem invalid_toOffset {S : StateT} : (invalid S).toOffset = -1 := rfl

/-- [fpos.operations]/2: using the invalid value as an argument to any `istream`,
`ostream` or `streambuf` member accepting `traits::pos_type` makes the behavior
of that call undefined.  The behavior class of a call to a member that accepts a
`traits::pos_type` argument, as a function of the argument: undefined exactly for
the invalid value. -/
def posArgBehavior {S : StateT} {α : Type} (_member : Fpos S → α) (arg : Fpos S) :
    CppStd.BehaviorClass :=
  if arg.toOffset = -1 then .undefined else .defined

/-- Passing the invalid value yields undefined behavior. -/
theorem posArgBehavior_invalid {S : StateT} {α : Type} (member : Fpos S → α) :
    posArgBehavior member (invalid S) = .undefined := by
  simp only [posArgBehavior, invalid, toOffset, ofOffset]; rfl

/-- Passing any other offset is in the defined class of this model. -/
theorem posArgBehavior_not_invalid {S : StateT} {α : Type} (member : Fpos S → α) (arg : Fpos S)
    (h : arg.toOffset ≠ -1) : posArgBehavior member arg = .defined := by
  simp only [posArgBehavior, ite_eq_right_iff.mpr (fun h' => absurd h' h)]

/-- [fpos.operations]/1: `fpos<stateT>` has a trivial copy constructor, copy
assignment operator and destructor exactly when `stateT` has the corresponding
trivial operations. -/
structure SpecialMembers where
  /-- Trivial copy constructor. -/
  trivialCopyCtor : Bool
  /-- Trivial copy assignment operator. -/
  trivialCopyAssign : Bool
  /-- Trivial destructor. -/
  trivialDtor : Bool
  deriving Repr, DecidableEq

/-- [fpos.operations]/1: the triviality of `fpos<stateT>`'s special members. -/
def specialMembers (S : StateT) : SpecialMembers :=
  { trivialCopyCtor := S.triviallyCopyConstructible, trivialCopyAssign := S.triviallyCopyAssignable,
    trivialDtor := S.triviallyDestructible }

theorem specialMembers_iff (S : StateT) :
    (specialMembers S).trivialCopyCtor = true ↔ S.triviallyCopyConstructible = true := Iff.rfl

/-- [fpos.operations]/1: all specializations of `fpos` meet DefaultConstructible,
CopyConstructible, CopyAssignable, Destructible and EqualityComparable. -/
structure MeetsRequirements (S : StateT) : Prop where
  /-- DefaultConstructible: `P p;` is `P p(0);`. -/
  defaultConstructible : ∃ d : Fpos S, d.eq (init S)
  /-- CopyConstructible / CopyAssignable / Destructible: modelled by `StateT`'s
  `copy` being the identity. -/
  copyPreserves : ∀ (p : Fpos S), { p with st := S.copy p.st }.eq p
  /-- EqualityComparable: `eq` is reflexive, symmetric and transitive. -/
  eqRefl : ∀ p : Fpos S, p.eq p
  eqSymm : ∀ {p q : Fpos S}, p.eq q → q.eq p
  eqTrans : ∀ {p q r : Fpos S}, p.eq q → q.eq r → p.eq r

/-- Every `stateT` satisfying the [fpos.operations]/1 requirements gives a
`fpos<stateT>` meeting them. -/
theorem meetsRequirements (S : StateT) : MeetsRequirements S :=
  ⟨⟨init S, rfl⟩, fun _ => rfl, eq_refl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- `P()` equals `P(0)` equals `P p;`. -/
theorem init_eq (S : StateT) : (init S).eq (ofOffset S 0) := rfl

end Fpos

end CppStd.Iostreams.Part02
