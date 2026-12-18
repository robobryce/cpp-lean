import CppStd.Core
import CppStd.LibIntro.Part02.Common

/-!
# [utility.requirements] Requirements on types and expressions

Tables [cpp17.equalitycomparable]--[cpp17.destructible] are captured twice:
as data (`equalityComparableTable` etc., same rows as the draft) and as
structures whose fields are the semantic content of each row.
-/

namespace CppStd.LibIntro.Part02

/-! ## [utility.arg.requirements] Notation of the tables -/

/-- [utility.arg.requirements]/1: `T` denotes an object or reference type to
be supplied by a C++ program instantiating a template. -/
structure TemplateArgumentType where
  T : CppType
  objectOrReference : T.isObjectType = true ∨ T.isReference = true

/-- The kinds of names used in Tables [cpp17.equalitycomparable]--[cpp17.destructible]. -/
inductive ArgKind where
  /-- `a`, `b`, `c`: values of type (possibly const) `T`. -/
  | value (const : Bool)
  /-- `s`, `t`: modifiable lvalues of type `T`. -/
  | modifiableLvalue
  /-- `rv`: an rvalue of type `T`. -/
  | rvalue
  /-- `v`: an lvalue of type (possibly const) `T`. -/
  | vLvalue (const : Bool)
  /-- `v`: an rvalue of type `const T`. -/
  | vRvalue
  deriving Repr, DecidableEq

/-- The type of a name in the tables, given the template argument type `T`. -/
def TemplateArgumentType.typeOf (t : TemplateArgumentType) : ArgKind → QualType
  | .value c => .mk (if c then CV.c else CV.none) t.T
  | .modifiableLvalue => .mk CV.none t.T
  | .rvalue => .mk CV.none t.T
  | .vLvalue c => .mk (if c then CV.c else CV.none) t.T
  | .vRvalue => .mk CV.c t.T

/-- An rvalue `v` is always of type `const T`. -/
theorem TemplateArgumentType.typeOf_vRvalue (t : TemplateArgumentType) :
    t.typeOf .vRvalue = .mk CV.c t.T := rfl

/-- A modifiable lvalue `s` or `t` has unqualified type `T`. -/
theorem TemplateArgumentType.typeOf_modifiableLvalue (t : TemplateArgumentType) :
    (t.typeOf .modifiableLvalue).cv = CV.none := rfl

/-! ## `boolean-testable` -/

/-- Minimal form of `boolean-testable` ([concept.booleans], owned by
[concepts.booleans]): the expression's type is convertible to `bool`. -/
structure BooleanTestable (E : Type) where
  toBool : E → Bool

/-! ## Table [cpp17.equalitycomparable] -/

/-- Table [cpp17.equalitycomparable] `EqualityComparable`. -/
def equalityComparableTable : Table :=
  { label := "cpp17.equalitycomparable", concept := "EqualityComparable", inAdditionTo := none,
    columns := ["Return type", "Requirement"],
    rows := [{ expression := ["a == b"], cells :=
      ["decltype(a == b) models boolean-testable",
       "== is an equivalence relation: for all a, a == a; if a == b then b == a; if a == b and b == c then a == c"] }] }

/-- [cpp17.equalitycomparable]: `==` on `T` is an equivalence relation whose
return type models `boolean-testable`. -/
structure EqualityComparable (T : Type) where
  /-- `decltype(a == b)`. -/
  Ret : Type
  /-- The operation `a == b`. -/
  eq : T → T → Ret
  /-- `decltype(a == b)` models `boolean-testable`. -/
  booleanTestable : BooleanTestable Ret
  /-- `==` is an equivalence relation. -/
  isEquivalence : IsEquivalence (fun a b => booleanTestable.toBool (eq a b))

/-- A type with decidable equality, compared through `bool`, is `EqualityComparable`. -/
def decidableEqEqualityComparable (T : Type) [DecidableEq T] : EqualityComparable T where
  Ret := Bool
  eq a b := a == b
  booleanTestable := ⟨id⟩
  isEquivalence := ⟨fun a => by simp, fun h => by simp_all, fun h₁ h₂ => by simp_all⟩

/-- Any `EqualityComparable` type satisfies the three bullets of the
Requirement column: reflexivity, symmetry and transitivity. -/
theorem EqualityComparable.refl (T : Type) (E : EqualityComparable T) (a : T) :
    E.booleanTestable.toBool (E.eq a a) = true := E.isEquivalence.refl a

/-- Table [tab:cpp17.equalitycomparable]: equality is symmetric (`a == b` implies `b == a`). -/
theorem EqualityComparable.symm (T : Type) (E : EqualityComparable T) {a b : T} :
    E.booleanTestable.toBool (E.eq a b) = true → E.booleanTestable.toBool (E.eq b a) = true :=
  E.isEquivalence.symm

/-- Table [tab:cpp17.equalitycomparable]: equality is transitive. -/
theorem EqualityComparable.trans (T : Type) (E : EqualityComparable T) {a b c : T} :
    E.booleanTestable.toBool (E.eq a b) = true → E.booleanTestable.toBool (E.eq b c) = true →
      E.booleanTestable.toBool (E.eq a c) = true :=
  E.isEquivalence.trans

/-! ## Table [cpp17.lessthancomparable] -/

/-- Table [cpp17.lessthancomparable] `LessThanComparable`. -/
def lessThanComparableTable : Table :=
  { label := "cpp17.lessthancomparable", concept := "LessThanComparable", inAdditionTo := none,
    columns := ["Return type", "Requirement"],
    rows := [{ expression := ["a < b"], cells :=
      ["decltype(a < b) models boolean-testable", "< is a strict weak ordering relation"] }] }

/-- Two values are incomparable under `lt` if neither is less than the other. -/
def incomparable (lt : α → α → Bool) (a b : α) : Bool := !lt a b && !lt b a

/-- A strict weak ordering ([alg.sorting]): irreflexive, transitive, and
incomparability is transitive. -/
structure StrictWeakOrder {α : Type} (lt : α → α → Bool) : Prop where
  irrefl : ∀ a, lt a a = false
  trans : ∀ {a b c}, lt a b = true → lt b c = true → lt a c = true
  incomparabilityTrans : ∀ {a b c}, incomparable lt a b = true → incomparable lt b c = true →
    incomparable lt a c = true

namespace StrictWeakOrder

/-- `<` is asymmetric: `a < b` implies `!(b < a)`. -/
theorem asymm {lt : α → α → Bool} (h : StrictWeakOrder lt) {a b : α} (hab : lt a b = true) :
    lt b a = false := by
  cases hb : lt b a with
  | true => exact absurd (h.trans hab hb) (by simp [h.irrefl a])
  | false => rfl

/-- Incomparability under a strict weak ordering is reflexive. -/
theorem incomparable_refl {lt : α → α → Bool} (h : StrictWeakOrder lt) (a : α) :
    incomparable lt a a = true := by simp [incomparable, h.irrefl a]

/-- Incomparability is symmetric. -/
theorem incomparable_symm {lt : α → α → Bool} (a b : α) :
    incomparable lt a b = incomparable lt b a := by
  simp [incomparable, Bool.and_comm]

/-- Incomparability under a strict weak ordering is an equivalence relation. -/
theorem incomparable_isEquivalence {lt : α → α → Bool} (h : StrictWeakOrder lt) :
    IsEquivalence (incomparable lt) :=
  ⟨h.incomparable_refl, fun hab => by rw [incomparable_symm]; exact hab, fun h₁ h₂ => h.incomparabilityTrans h₁ h₂⟩

end StrictWeakOrder

/-- [cpp17.lessthancomparable]: `<` on `T` is a strict weak ordering whose
return type models `boolean-testable`. -/
structure LessThanComparable (T : Type) where
  /-- `decltype(a < b)`. -/
  Ret : Type
  /-- The operation `a < b`. -/
  lt : T → T → Ret
  booleanTestable : BooleanTestable Ret
  strictWeakOrder : StrictWeakOrder (fun a b => booleanTestable.toBool (lt a b))

/-- `Nat` with `<` is `LessThanComparable`. -/
def natLessThanComparable : LessThanComparable Nat where
  Ret := Bool
  lt a b := a < b
  booleanTestable := ⟨id⟩
  strictWeakOrder :=
    { irrefl := fun a => by simp [Nat.lt_irrefl]
      trans := fun h₁ h₂ => by simp_all <;> omega
      incomparabilityTrans := by
        intro a b c h₁ h₂
        simp only [incomparable, Bool.and_eq_true, Bool.not_eq_true'] at h₁ h₂
        simp only [incomparable, Bool.and_eq_true, Bool.not_eq_true']
        simp only [id, decide_eq_false_iff_not, Nat.not_lt] at h₁ h₂ ⊢
        omega }

/-! ## Table [cpp17.defaultconstructible] -/

/-- Table [cpp17.defaultconstructible] `DefaultConstructible`. -/
def defaultConstructibleTable : Table :=
  { label := "cpp17.defaultconstructible", concept := "DefaultConstructible", inAdditionTo := none,
    columns := ["Post-condition"],
    rows :=
      [ { expression := ["T t;"], cells := ["object t is default-initialized"] },
        { expression := ["T u{};"], cells := ["object u is value-initialized or aggregate-initialized"] },
        { expression := ["T()", "T{}"], cells :=
            ["an object of type T is value-initialized or aggregate-initialized"] }] }

/-- How an object of type `T` comes into being ([dcl.init]). -/
inductive InitKind where
  /-- Default-initialization ([dcl.init.general]). -/
  | defaultInit
  /-- Value-initialization ([dcl.init]). -/
  | valueInit
  /-- Aggregate-initialization ([dcl.init.aggr]). -/
  | aggregateInit
  deriving Repr, DecidableEq

/-- [cpp17.defaultconstructible]: the three forms of creating an object of
type `T` without arguments and the kind of initialization of each. -/
structure DefaultConstructible (T : Type) where
  /-- Whether `T` is an aggregate ([dcl.init.aggr]); only aggregates can be
  aggregate-initialized. -/
  isAggregate : Bool
  /-- `T t;`: the object `t`, which is default-initialized. -/
  defaultInit : T
  /-- `T u{};`: the object `u`. -/
  bracedInit : T
  bracedKind : InitKind
  bracedInit_post : bracedKind = InitKind.valueInit ∨ bracedKind = InitKind.aggregateInit
  /-- `T()` / `T{}`: the object produced by the prvalue. -/
  prvalueInit : T
  prvalueKind : InitKind
  prvalue_post : prvalueKind = InitKind.valueInit ∨ prvalueKind = InitKind.aggregateInit
  /-- Only aggregates can be aggregate-initialized ([dcl.init.aggr]). -/
  nonAggregate : isAggregate = false → bracedKind = InitKind.valueInit ∧ prvalueKind = InitKind.valueInit

/-- Aggregate-initialization of `u` requires `T` to be an aggregate. -/
theorem DefaultConstructible.aggregateInit_requires_aggregate {T : Type} (D : DefaultConstructible T)
    (h : D.bracedKind = InitKind.aggregateInit) : D.isAggregate = true := by
  cases hb : D.isAggregate with
  | false => rw [D.nonAggregate hb |>.1] at h; cases h
  | true => rfl

/-- Aggregate-initialization of the prvalue requires `T` to be an aggregate. -/
theorem DefaultConstructible.prvalueAggregateInit_requires_aggregate {T : Type} (D : DefaultConstructible T)
    (h : D.prvalueKind = InitKind.aggregateInit) : D.isAggregate = true := by
  cases hb : D.isAggregate with
  | false => rw [D.nonAggregate hb |>.2] at h; cases h
  | true => rfl

/-! ## Tables [cpp17.moveconstructible] and [cpp17.copyconstructible] -/

/-- Table [cpp17.moveconstructible] `MoveConstructible`. -/
def moveConstructibleTable : Table :=
  { label := "cpp17.moveconstructible", concept := "MoveConstructible", inAdditionTo := none,
    columns := ["Post-condition"],
    rows :=
      [ { expression := ["T u = rv;"], cells := ["u is equivalent to the value of rv before the construction"] },
        { expression := ["T(rv)"], cells :=
            ["T(rv) is equivalent to the value of rv before the construction"] },
        { expression := [], cells := ["rv's state is unspecified"] }] }

/-- Table [cpp17.copyconstructible] `CopyConstructible`, in addition to `MoveConstructible`. -/
def copyConstructibleTable : Table :=
  { label := "cpp17.copyconstructible", concept := "CopyConstructible",
    inAdditionTo := some "MoveConstructible", columns := ["Post-condition"],
    rows :=
      [ { expression := ["T u = v;"], cells := ["the value of v is unchanged and is equivalent to u"] },
        { expression := ["T(v)"], cells := ["the value of v is unchanged and is equivalent to T(v)"] }] }

/-- [cpp17.moveconstructible]: move construction of an object of type `T`
observed through its value in `V`. The state of `rv` afterwards is
unspecified (no constraint); `Req` is the requirement of the library
component using `rv` (tail note), which `rv` must still meet. -/
structure MoveConstructible (T V : Type) (value : T → V) (E : Equiv V) (Req : V → Prop) where
  /-- `T u = rv;`: given `rv` before the construction, yields `u` and `rv` after it. -/
  moveConstruct : T → T × T
  moveConstruct_post : ∀ rv, E.rel (value (moveConstruct rv).1) (value rv)
  /-- `T(rv)`: yields the prvalue's object and `rv` after the construction. -/
  movePrvalue : T → T × T
  movePrvalue_post : ∀ rv, E.rel (value (movePrvalue rv).1) (value rv)
  /-- `rv` must still meet the requirements of the library component using it
  (tail note): if `rv` met them before, it meets them after being moved from. -/
  movedFromStillMeets : ∀ rv, Req (value rv) → Req (value (moveConstruct rv).2) ∧ Req (value (movePrvalue rv).2)

/-- [cpp17.copyconstructible]: copy construction in addition to move construction. -/
structure CopyConstructible (T V : Type) (value : T → V) (E : Equiv V) (Req : V → Prop) where
  /-- `T u = v;`: yields `u` and `v` after the construction. -/
  copyConstruct : T → T × T
  copyConstruct_post : ∀ v, E.rel (value (copyConstruct v).1) (value v) ∧ value (copyConstruct v).2 = value v
  /-- `T(v)`: yields the prvalue's object and `v` after the construction. -/
  copyPrvalue : T → T × T
  copyPrvalue_post : ∀ v, E.rel (value (copyPrvalue v).1) (value v) ∧ value (copyPrvalue v).2 = value v

/-- A copy-constructible type is move-constructible: the copy operations
satisfy the move-construction post-conditions, since equivalence is
reflexive. -/
def CopyConstructible.toMoveConstructible {T V : Type} {value : T → V} {E : Equiv V} {Req : V → Prop}
    (C : CopyConstructible T V value E Req) : MoveConstructible T V value E Req where
  moveConstruct := C.copyConstruct
  moveConstruct_post rv := (C.copyConstruct_post rv).1
  movePrvalue := C.copyPrvalue
  movePrvalue_post rv := (C.copyPrvalue_post rv).1
  movedFromStillMeets rv h :=
    ⟨(C.copyConstruct_post rv).2 ▸ h, (C.copyPrvalue_post rv).2 ▸ h⟩

/-! ## Tables [cpp17.moveassignable] and [cpp17.copyassignable] -/

/-- Table [cpp17.moveassignable] `MoveAssignable`. -/
def moveAssignableTable : Table :=
  { label := "cpp17.moveassignable", concept := "MoveAssignable", inAdditionTo := none,
    columns := ["Return type", "Return value", "Post-condition"],
    rows :=
      [ { expression := ["t = rv"], cells :=
          ["T&", "t", "If t and rv do not refer to the same object, t is equivalent to the value of rv before the assignment"] },
        { expression := [], cells := ["", "", "rv's state is unspecified"] }] }

/-- Table [cpp17.copyassignable] `CopyAssignable`, in addition to `MoveAssignable`. -/
def copyAssignableTable : Table :=
  { label := "cpp17.copyassignable", concept := "CopyAssignable", inAdditionTo := some "MoveAssignable",
    columns := ["Return type", "Return value", "Post-condition"],
    rows :=
      [ { expression := ["t = v"], cells :=
          ["T&", "t", "t is equivalent to v, the value of v is unchanged"] }] }

/-- Objects of type `T` are named by their index in a store; `value` observes
an object's value. -/
abbrev Store (T : Type) := List T

/-- [cpp17.moveassignable]: `t = rv`. The store holds the objects; the
returned `T&` designates the assigned object. -/
structure MoveAssignable (T V : Type) [Inhabited T] (value : T → V) (E : Equiv V) where
  /-- `t = rv` on a store, giving the new store and the object the returned
  reference designates. -/
  moveAssign : Store T → (t rv : Nat) → Store T × Nat
  /-- Return type `T&`, return value `t`. -/
  returnsT : ∀ s t rv, (moveAssign s t rv).2 = t
  /-- If `t` and `rv` do not refer to the same object, `t` is equivalent to
  the value of `rv` before the assignment. -/
  moveAssign_post : ∀ s t rv, t ≠ rv → rv < s.length →
      E.rel (value ((moveAssign s t rv).1.getD t default)) (value (s.getD rv default))

/-- [cpp17.copyassignable]: `t = v`, in addition to `MoveAssignable`. -/
structure CopyAssignable (T V : Type) [Inhabited T] (value : T → V) (E : Equiv V) where
  /-- `t = v` on a store. -/
  copyAssign : Store T → (t v : Nat) → Store T × Nat
  /-- Return type `T&`, return value `t`. -/
  returnsT : ∀ s t v, (copyAssign s t v).2 = t
  /-- `t` is equivalent to `v`, and the value of `v` is unchanged. -/
  copyAssign_post : ∀ s t v, v < s.length →
      E.rel (value ((copyAssign s t v).1.getD t default)) (value (s.getD v default)) ∧
        value ((copyAssign s t v).1.getD v default) = value (s.getD v default)

/-- A copy-assignable type is move-assignable (with the copy operation used
as the move operation): the post-condition only asks for equivalence. -/
def CopyAssignable.toMoveAssignable {T V : Type} [Inhabited T] {value : T → V} {E : Equiv V}
    (C : CopyAssignable T V value E) : MoveAssignable T V value E where
  moveAssign := C.copyAssign
  returnsT := C.returnsT
  moveAssign_post s t rv _ hrv := (C.copyAssign_post s t rv hrv).1

/-! ## Table [cpp17.destructible] -/

/-- Table [cpp17.destructible] `Destructible`. -/
def destructibleTable : Table :=
  { label := "cpp17.destructible", concept := "Destructible", inAdditionTo := none,
    columns := ["Post-condition"],
    rows :=
      [ { expression := ["a.~T()"], cells := ["No exception is propagated"] },
        { expression := [], cells := ["Array types and non-object types are not Destructible"] }] }

/-- How a call may terminate: normally or by propagating an exception. -/
def Exit (E : Type) := Option E

/-- [cpp17.destructible]: `a.~T()` propagates no exception. -/
structure Destructible (T E : Type) where
  /-- How `a.~T()` exits. -/
  destruct : T → Exit E
  destruct_post : ∀ a, destruct a = none

/-- Types that can be `Destructible`: object types that are not arrays
(tail note of Table [cpp17.destructible]). -/
def destructibleType : CppType → Bool
  | .array _ _ => false
  | t => t.isObjectType

/-- Table [tab:cpp17.destructible]: a destructible type is an object type. -/
theorem destructibleType_isObjectType {t : CppType} (h : destructibleType t = true) :
    t.isObjectType = true := by
  cases t with
  | array _ _ => simp [destructibleType] at h
  | _ => simpa [destructibleType] using h

/-- Table [tab:cpp17.destructible]: a destructible type is not an array type. -/
theorem destructibleType_not_array {t : CppType} (h : destructibleType t = true) :
    t.isArray = false := by
  cases t with
  | array _ _ => simp [destructibleType] at h
  | _ => simp [CppType.isArray]

/-! ## [utility.requirements.general] General -/

/-- [utility.requirements.general]/1: the kinds of requirements on types and
expressions used to instantiate templates defined in the C++ standard library,
each described in the named subclause. -/
inductive UtilityRequirementTopic where
  /-- Requirements on types and expressions ([utility.arg.requirements]). -/
  | templateArguments
  /-- Requirements on swappable types and swappable expressions ([swappable.requirements]). -/
  | swappable
  /-- Requirements on pointer-like types supporting null values ([nullablepointer.requirements]). -/
  | nullablePointer
  /-- Requirements on hash function objects ([hash.requirements]). -/
  | hash
  /-- Requirements on storage allocators ([allocator.requirements]). -/
  | allocator
  deriving Repr, DecidableEq

/-- The subclause describing each kind of requirement. -/
def UtilityRequirementTopic.subclause : UtilityRequirementTopic → String
  | .templateArguments => "utility.arg.requirements"
  | .swappable => "swappable.requirements"
  | .nullablePointer => "nullablepointer.requirements"
  | .hash => "hash.requirements"
  | .allocator => "allocator.requirements"

/-- Every requirement kind names a distinct subclause. -/
theorem UtilityRequirementTopic.subclause_injective {a b : UtilityRequirementTopic}
    (h : a.subclause = b.subclause) : a = b := by
  cases a <;> cases b <;> simp_all [subclause]

/-- The number of requirement kinds listed in [utility.requirements.general]/1. -/
def UtilityRequirementTopic.count : Nat := 5

#guard UtilityRequirementTopic.count = 5

end CppStd.LibIntro.Part02
