import CppStd.Expressions.Part05.Common

/-!
# [expr.eq] Equality operators
-/

namespace CppStd.Expressions.Part05

open CppStd

/-! ## Values that `==` and `!=` compare -/

/-- Outcome of comparing two pointer-like values ([expr.eq]/3–6): the
comparison is defined (equal or unequal) or its result is unspecified. -/
inductive CompareOutcome where
  | equal | unequal | unspecified
  deriving Repr, DecidableEq, Inhabited

/-- A pointer value ([basic.compound]/...): a null pointer, the address `a`
of an object or function, or an invalid pointer value. Addresses are natural
numbers; what lives at an address is given by an `AddressWorld`. -/
inductive PtrValue where
  /-- The null pointer value. -/
  | null
  /-- A pointer representing address `a`. -/
  | address (a : Nat)
  /-- An invalid pointer value ([basic.compound]/...). -/
  | invalid
  deriving Repr, DecidableEq, Inhabited

/-- What the pointers of an evaluation point at: for each address, the
complete objects whose address it is and the complete objects whose
one-past-the-end address it is ([basic.compound]/...). -/
structure AddressWorld where
  /-- Complete objects whose address is `a`. -/
  objectsAt : Nat → List Nat
  /-- Complete objects whose one-past-the-last-element address is `a`. -/
  onePastOf : Nat → List Nat
  deriving Inhabited

/-- Whether the first bullet of [expr.eq]/5 applies to addresses `a`, `b`:
one address is that of a complete object and the other is the one-past-the-end
address of a *different* complete object (either way round). -/
def AddressWorld.confused (W : AddressWorld) (a b : Nat) : Bool :=
  (W.objectsAt a).any fun c₁ => (W.onePastOf b).any fun c₂ => c₁ ≠ c₂

theorem AddressWorld.confused_iff (W : AddressWorld) (a b : Nat) :
    W.confused a b = true ↔ ∃ c₁ ∈ W.objectsAt a, ∃ c₂ ∈ W.onePastOf b, c₁ ≠ c₂ := by
  simp [confused]

/-- [expr.eq]/5: comparing pointers. -/
def comparePtr (W : AddressWorld) (p q : PtrValue) : CompareOutcome :=
  match p, q with
  | .null, .null => .equal
  | .address a, .address b =>
    if W.confused a b || W.confused b a then .unspecified
    else if a = b then .equal else .unequal
  | .invalid, _ | _, .invalid => .unspecified
  | _, _ => .unequal

namespace AddressWorld

/-- Pointers to addresses `a`, `b` are *unambiguous* in `W` when no complete
object's address is the one-past-the-end address of a different complete
object among them: the first bullet of [expr.eq]/5 then does not apply. -/
def unambiguous (W : AddressWorld) (a b : Nat) : Prop :=
  (∀ c₁ ∈ W.objectsAt a, ∀ c₂ ∈ W.onePastOf b, c₁ = c₂) ∧
  (∀ c₁ ∈ W.objectsAt b, ∀ c₂ ∈ W.onePastOf a, c₁ = c₂)

theorem not_confused_of_unambiguous (W : AddressWorld) (a b : Nat) (h : W.unambiguous a b) :
    W.confused a b = false ∧ W.confused b a = false := by
  constructor
  · rw [← Bool.not_eq_true, confused_iff]
    rintro ⟨c₁, hc₁, c₂, hc₂, hne⟩
    exact hne (h.1 c₁ hc₁ c₂ hc₂)
  · rw [← Bool.not_eq_true, confused_iff]
    rintro ⟨c₁, hc₁, c₂, hc₂, hne⟩
    exact hne (h.2 c₁ hc₁ c₂ hc₂)

theorem unambiguous_of_not_confused (W : AddressWorld) (a b : Nat)
    (h₁ : W.confused a b = false) (h₂ : W.confused b a = false) : W.unambiguous a b := by
  rw [← Bool.not_eq_true, confused_iff] at h₁
  rw [← Bool.not_eq_true, confused_iff] at h₂
  refine ⟨?_, ?_⟩
  · intro c₁ hc₁ c₂ hc₂
    match Nat.decEq c₁ c₂ with
    | isTrue h => exact h
    | isFalse h => exact absurd ⟨c₁, hc₁, c₂, hc₂, fun e => h e⟩ h₁
  · intro c₁ hc₁ c₂ hc₂
    match Nat.decEq c₁ c₂ with
    | isTrue h => exact h
    | isFalse h => exact absurd ⟨c₁, hc₁, c₂, hc₂, fun e => h e⟩ h₂

/-- [expr.eq]/3 with its note: two non-invalid, unambiguous pointer values
either compare equal or compare unequal; and since comparison is a function
of the values, repeated comparisons agree. -/
theorem comparePtr_defined (W : AddressWorld) (p q : PtrValue)
    (hp : p ≠ .invalid) (hq : q ≠ .invalid)
    (h : ∀ a b, p = .address a → q = .address b → W.unambiguous a b) :
    comparePtr W p q ≠ .unspecified := by
  cases p with
  | null =>
    cases q with
    | null | address _ => simp [comparePtr]
    | invalid => exact absurd rfl hq
  | invalid => exact absurd rfl hp
  | address a =>
    cases q with
    | null => simp [comparePtr]
    | invalid => exact absurd rfl hq
    | address b =>
      have h' := not_confused_of_unambiguous W a b (h a b rfl rfl)
      simp only [comparePtr, h'.1, h'.2, ite_true, Bool.or_false]
      split <;> simp_all <;> split <;> simp_all

/-- [expr.eq]/5: two null pointers compare equal. -/
theorem comparePtr_null_null (W : AddressWorld) : comparePtr W .null .null = .equal := rfl

/-- [expr.eq]/5: two pointers representing the same address compare equal
unless the first bullet applies. -/
theorem comparePtr_same_address (W : AddressWorld) (a : Nat)
    (h : W.unambiguous a a) : comparePtr W (.address a) (.address a) = .equal := by
  have h' := not_confused_of_unambiguous W a a h
  simp [comparePtr, h'.1, h'.2]

/-- Comparing pointers is symmetric: the bullets of [expr.eq]/5 do not
distinguish the operands. -/
theorem comparePtr_comm (W : AddressWorld) (p q : PtrValue) :
    comparePtr W p q = comparePtr W q p := by
  cases p with
  | null => cases q <;> simp [comparePtr]
  | invalid => cases q <;> simp [comparePtr]
  | address a =>
    cases q with
    | null | invalid => simp [comparePtr]
    | address b =>
      simp only [comparePtr, Bool.or_comm]
      by_cases h₁ : W.confused a b = true <;> by_cases h₂ : W.confused b a = true <;>
        simp [h₁, h₂, eq_comm]
end AddressWorld

/-! ## Pointers to members -/

/-- A pointer-to-member value ([basic.compound]/...): the member it refers
to, the class of which that member is a member, the chain of classes from the
pointer's class through base classes down to the member's class (so that
`via` identifies which base-class subobject of a hypothetical object of the
pointer's class the member is reached through), and whether the member is a
virtual member function. -/
structure MemPtrValue where
  /-- The member referred to. -/
  member : Nat
  /-- The class of which `member` is a member ([expr.eq]/5, fourth bullet). -/
  memberClass : EntityId
  /-- Base-class path from the pointer's class to `memberClass`; it ends
  with `memberClass` unless the value was produced by a cast to a class that
  is not a base of `memberClass` (e.g. the cast in the example of the fourth
  bullet), in which case it is empty. -/
  via : List EntityId
  /-- Whether the member is a virtual member function. -/
  virtual : Bool
  deriving Repr, DecidableEq, Inhabited

/-- A pointer-to-member value is either the null member pointer value or
refers to a member; the model records which. -/
inductive MemPtr where
  /-- The null member pointer value. -/
  | null
  /-- Refers to a member. -/
  | ref (v : MemPtrValue)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.eq]/5: comparing pointers to members. -/
def compareMemPtr (H : ClassHierarchy) (p q : MemPtr) : CompareOutcome :=
  match p, q with
  | .null, .null => .equal
  | .null, _ | _, .null => .unequal
  | .ref a, .ref b =>
    if a.virtual || b.virtual then .unspecified
    else if a.memberClass != b.memberClass && !H.isBaseOf a.memberClass b.memberClass &&
            !H.isBaseOf b.memberClass a.memberClass then .unspecified
    else if H.isUnion a.memberClass && a.memberClass == b.memberClass then .equal
    else if a.member == b.member && a.via == b.via then .equal else .unequal

/-- [conv.mem]/2: conversion of a pointer-to-member of class `C` to the
corresponding type for a base class `B` of `C`: the path is cut at `B`.
`none` if `B` is not on the path. -/
def MemPtrValue.toBase (v : MemPtrValue) (base : EntityId) : Option MemPtrValue :=
  if v.via.dropWhile (· != base) |>.isEmpty then none
  else some { v with via := v.via.dropWhile (· != base) }

/-- [conv.mem]/1–2: the null member pointer converts to the null member
pointer of the target type; a pointer to a member of `C` converts to a base
class of `C` by cutting the path. -/
def MemPtr.convert (m : MemPtr) (base : EntityId) : Option MemPtr :=
  match m with
  | .null => some .null
  | .ref v => v.toBase base |>.map .ref

/-! ## Reflection values -/

/-- Values of type `std::meta::info` ([basic.fundamental]/...), as far as
[expr.eq]/6 needs them. -/
inductive MetaValue where
  /-- The null reflection value. -/
  | null
  /-- Represents a value (compared by template-argument-equivalence). -/
  | value (v : Nat)
  /-- Represents an object. -/
  | object (o : Nat)
  /-- Represents an entity. -/
  | entity (e : Nat)
  /-- Represents an annotation. -/
  | annotation (a : Nat)
  /-- Represents a direct base class relationship. -/
  | baseRelation (derived : Nat) (base : Nat)
  /-- Represents a data member description. -/
  | dataMember (name : Nat) (ty : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.eq]/6: two `std::meta::info` operands compare equal iff both are
null reflection values, represent template-argument-equivalent values
(`argEquiv` is [temp.type]'s equivalence, a parameter), represent the same
object, entity or annotation, the same direct base class relationship, or
equal data member descriptions; unequal otherwise. -/
def compareMeta (argEquiv : Nat → Nat → Bool) (a b : MetaValue) : Bool :=
  match a, b with
  | .null, .null => true
  | .value x, .value y => argEquiv x y
  | .object x, .object y | .entity x, .entity y | .annotation x, .annotation y => x == y
  | .baseRelation d₁ b₁, .baseRelation d₂ b₂ => d₁ == d₂ && b₁ == b₂
  | .dataMember n₁ t₁, .dataMember n₂ t₂ => n₁ == n₂ && t₁ == t₂
  | _, _ => false

/-! ## Operand values -/

/-- A minimal floating-point value ([basic.fundamental]/12): a finite number
or a NaN; infinities are not needed for equality. -/
inductive FPVal where
  /-- A finite value. -/
  | num (q : Rat)
  /-- Not a number. -/
  | nan
  deriving Repr, DecidableEq, Inhabited

/-- [expr.eq]/9 (IEC 60559 equality): NaN compares unequal to everything,
including itself. -/
def FPVal.eq (a b : FPVal) : Bool :=
  match a, b with
  | .num x, .num y => x == y
  | _, _ => false

/-- A value of an operand of `==` or `!=`. -/
inductive OperandValue where
  /-- A pointer value. -/
  | ptr (p : PtrValue)
  /-- A pointer-to-member value. -/
  | mptr (m : MemPtr)
  /-- A value of type `std::nullptr_t`. -/
  | nullptr
  /-- A reflection value. -/
  | reflection (m : MetaValue)
  /-- An integer or enumeration value after the usual arithmetic conversions. -/
  | intVal (v : Int)
  /-- A floating-point value after the usual arithmetic conversions. -/
  | fp (v : FPVal)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.eq] paragraphs 3 to 7: whether two converted operands (of the same
type) compare equal. `none` when the comparison has an unspecified result. -/
def compareOperands (W : AddressWorld) (H : ClassHierarchy) (argEquiv : Nat → Nat → Bool)
    (a b : OperandValue) : Option Bool :=
  match a, b with
  | .ptr p, .ptr q =>
    match comparePtr W p q with
    | .equal => some true
    | .unequal => some false
    | .unspecified => none
  | .mptr p, .mptr q =>
    match compareMemPtr H p q with
    | .equal => some true
    | .unequal => some false
    | .unspecified => none
  | .nullptr, .nullptr => some true
  | .reflection x, .reflection y => some (compareMeta argEquiv x y)
  | .intVal x, .intVal y => some (x == y)
  | .fp x, .fp y => some (FPVal.eq x y)
  | _, _ => none

/-- The operands of `==` and `!=` are well-formed only if, after the
specified conversions, they have the same type ([expr.eq]/2); values of
different kinds therefore do not arise as a converted operand pair. -/
def OperandValue.sameKind (a b : OperandValue) : Bool :=
  match a, b with
  | .ptr _, .ptr _ | .mptr _, .mptr _ | .nullptr, .nullptr | .reflection _, .reflection _
  | .intVal _, .intVal _ | .fp _, .fp _ => true
  | _, _ => false

theorem compareOperands_of_sameKind (W : AddressWorld) (H : ClassHierarchy)
    (argEquiv : Nat → Nat → Bool)
    (a b : OperandValue) (h : a.sameKind b = true) :
    (compareOperands W H argEquiv a b).isNone = true →
    (∃ p q : PtrValue, a = .ptr p ∧ b = .ptr q ∧ comparePtr W p q = .unspecified) ∨
    (∃ p q : MemPtr, a = .mptr p ∧ b = .mptr q ∧ compareMemPtr H p q = .unspecified) := by
  cases a with
  | ptr p =>
    cases b with
    | ptr q =>
      simp only [compareOperands]
      cases hc : comparePtr W p q with
      | unspecified => intro _; exact Or.inl ⟨p, q, rfl, rfl, hc⟩
      | equal => simp
      | unequal => simp
    | _ => exact absurd h (by simp [OperandValue.sameKind])
  | mptr p =>
    cases b with
    | mptr q =>
      simp only [compareOperands]
      cases hc : compareMemPtr H p q with
      | unspecified => intro _; exact Or.inr ⟨p, q, rfl, rfl, hc⟩
      | equal => simp
      | unequal => simp
    | _ => exact absurd h (by simp [OperandValue.sameKind])
  | _ =>
    cases b <;> simp_all [compareOperands, OperandValue.sameKind]
    all_goals cases h' : argEquiv _ _ <;> simp_all

/-! ## The operators -/

/-- [expr.eq]/7: if two operands compare equal, `==` yields `true` and `!=`
yields `false`; if they compare unequal, `==` yields `false` and `!=` yields
`true`. `none` when the comparison is unspecified. -/
def eqResult (r : Option Bool) : Option Bool := r
def neResult (r : Option Bool) : Option Bool := r.map not

theorem neResult_eq (r : Option Bool) : neResult r = (eqResult r).map not := rfl
theorem eqResult_of_ne (r : Option Bool) : eqResult r = (neResult r).map not := by
  cases r <;> simp [eqResult, neResult]

/-- The result of the operators is a prvalue of type `bool`. -/
def resultType : TypedExpr := .prvalue (.fundamental .bool)

/-- [expr.eq]/1–2: the requirements on the operands of an equality operator.
`lhs` and `rhs` are the unconverted operands. -/
structure EqualityOperands (P : ConvParams) where
  /-- Left operand. -/
  lhs : TypedExpr
  /-- Right operand. -/
  rhs : TypedExpr
  /-- [expr.eq]/2: the converted operands have scalar type. -/
  scalar : ((P.eqConvert lhs rhs.ty.ty.isPointer).ty.ty.isScalar &&
            (P.eqConvert rhs lhs.ty.ty.isPointer).ty.ty.isScalar) = true
  /-- [expr.eq]/2: in each case the operands have the same type after the
  specified conversions have been applied. -/
  sameType : (P.eqConvert lhs rhs.ty.ty.isPointer).ty = (P.eqConvert rhs lhs.ty.ty.isPointer).ty

/-- [expr.eq]/2 stated as a requirement with its consequence. -/
def scalarRequirement (P : ConvParams) (lhs rhs : TypedExpr) : Requirement :=
  ⟨((P.eqConvert lhs rhs.ty.ty.isPointer).ty.ty.isScalar &&
    (P.eqConvert rhs lhs.ty.ty.isPointer).ty.ty.isScalar), .illFormed⟩

/-- [expr.eq]/8: if both operands have arithmetic or enumeration type, the
usual arithmetic conversions are performed and the operator yields `true`
iff the operands (now of the common type) are equal; for integral values of
the common type this is integer equality. -/
theorem int_equal_iff (x y : Int) :
    compareOperands default default (fun _ _ => false) (.intVal x) (.intVal y) = some (x == y) := by
  simp [compareOperands]

theorem int_eq_iff (x y : Int) :
    compareOperands default default (fun _ _ => false) (.intVal x) (.intVal y) = some true ↔ x = y := by
  simp [int_equal_iff]

/-- [expr.eq]/9: for `int` operands after the usual arithmetic conversions,
`==` yields `true` exactly when the values are equal and `!=` exactly when
they are not. -/
example : (eqResult (compareOperands default default (fun _ _ => false) (.intVal 3) (.intVal 3))) = some true := by
  decide
example : (eqResult (compareOperands default default (fun _ _ => false) (.intVal 3) (.intVal 4))) = some false := by
  decide
example : (neResult (compareOperands default default (fun _ _ => false) (.intVal 3) (.intVal 4))) = some true := by
  decide

/-- [expr.eq]/6: two `std::nullptr_t` operands (or a `std::nullptr_t` and a
null pointer constant) compare equal. -/
example : compareOperands default default (fun _ _ => false) .nullptr .nullptr = some true := rfl

/-- [expr.eq]/6 example: null reflection values compare equal, as do equal
objects; different objects compare unequal. -/
example : compareOperands default default (fun _ _ => false) (.reflection .null) (.reflection .null) = some true := rfl
example : compareOperands default default (fun _ _ => false) (.reflection (.object 1)) (.reflection (.object 1)) = some true := rfl
example : compareOperands default default (fun _ _ => false) (.reflection (.object 1)) (.reflection (.object 2)) = some false := rfl
example : compareOperands default default (fun x y => x == y) (.reflection (.value 1)) (.reflection (.value 2)) = some false ∧
    compareOperands default default (fun _ _ => true) (.reflection (.value 1)) (.reflection (.value 2)) = some true := by
  decide

/-! ## The examples of [expr.eq]/5 -/

/-- Classes of the examples of [expr.eq]/5, as `EntityId`s. -/
def A : EntityId := ⟨0⟩
def B : EntityId := ⟨1⟩
def C : EntityId := ⟨2⟩
def L : EntityId := ⟨3⟩
def R : EntityId := ⟨4⟩
def D : EntityId := ⟨5⟩
def U : EntityId := ⟨7⟩

/-- The class hierarchy of the examples: `B : A` with member `x`, `C : A`
with member `x`; `L : B`, `R : B`, `D : L, R` for the second example. -/
def exampleHierarchy : ClassHierarchy where
  isBaseOf := fun b d =>
    (b == A && (d == B || d == C))               -- A is a base of B and C
    || (b == B && (d == L || d == R || d == D))  -- B is a base of L, R, D
    || (b == L && d == D) || (b == R && d == D)  -- L, R are bases of D
  isUnion := fun _ => false

/-- `bx` and `cx` of the first example: pointers of type `int A::*` referring
to `B::x` and `C::x` respectively. -/
def bx : MemPtr := .ref { member := 1, memberClass := B, via := [], virtual := false }
def cx : MemPtr := .ref { member := 2, memberClass := C, via := [], virtual := false }

/-- `bool b1 = (bx == cx);` is unspecified: the members belong to classes `B`
and `C`, neither a base class of the other. -/
example : compareMemPtr exampleHierarchy bx cx = .unspecified := by decide

/-- The second example: `pb` is `&B::f` (type `int (B::*)()`), `pl` and `pr`
are `pb` converted to `int (L::*)()` and `int (R::*)()`, `pdl` and `pdr` are
those converted to `int (D::*)()`. -/
def pb : MemPtr := .ref { member := 10, memberClass := B, via := [B], virtual := false }
def pl : MemPtr := .ref { member := 10, memberClass := B, via := [B], virtual := false }
def pr : MemPtr := .ref { member := 10, memberClass := B, via := [B], virtual := false }
def pdl : MemPtr := .ref { member := 10, memberClass := B, via := [L, B], virtual := false }
def pdr : MemPtr := .ref { member := 10, memberClass := B, via := [R, B], virtual := false }

/-- `bool x = (pdl == pdr);` is `false`: the same member of the same most
derived object is reached through different base-class subobjects. -/
example : compareMemPtr exampleHierarchy pdl pdr = .unequal := by decide

/-- `bool y = (pb == pl);` is `true`: `pl` is converted to the composite
pointer type `int (B::*)()`, which cuts its path at `B`, giving `pb`. -/
example : pl.convert B = some pb := by
  simp [MemPtr.convert, pl, pb, MemPtrValue.toBase]

example : compareMemPtr exampleHierarchy pb (pl.convert B).get! = .equal := by
  simp [MemPtr.convert, pl, pb, MemPtrValue.toBase]
  decide

/-- The null member pointer survives the conversion to a base class. -/
example : MemPtr.convert .null B = some .null := rfl

/-- A pointer to a virtual member function makes the comparison
unspecified ([expr.eq]/5, third bullet). -/
example : compareMemPtr exampleHierarchy (.ref { member := 10, memberClass := B, via := [B], virtual := true })
    (.ref { member := 10, memberClass := B, via := [B], virtual := false }) = .unspecified := by decide

/-- Two pointers to members of the same union compare equal, even to
different members ([expr.eq]/5, fifth bullet). -/
def unionHierarchy : ClassHierarchy where
  isBaseOf := fun _ _ => false
  isUnion := fun c => c == U

example : compareMemPtr unionHierarchy (.ref { member := 1, memberClass := U, via := [U], virtual := false })
    (.ref { member := 2, memberClass := U, via := [U], virtual := false }) = .equal := by decide

/-- The null member pointer value compares equal to itself and unequal to any
other pointer to member ([expr.eq]/5, first two bullets). -/
example : compareMemPtr exampleHierarchy .null .null = .equal ∧
    compareMemPtr exampleHierarchy .null pb = .unequal ∧
    compareMemPtr exampleHierarchy pb .null = .unequal := by decide

end CppStd.Expressions.Part05
