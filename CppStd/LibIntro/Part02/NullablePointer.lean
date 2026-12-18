import CppStd.Core
import CppStd.LibIntro.Part02.Common
import CppStd.LibIntro.Part02.ArgRequirements
import CppStd.LibIntro.Part02.Swappable

/-!
# [nullablepointer.requirements] `NullablePointer` requirements
-/

namespace CppStd.LibIntro.Part02

/-- Table [cpp17.nullablepointer] `NullablePointer`. -/
def nullablePointerTable : Table :=
  { label := "cpp17.nullablepointer", concept := "NullablePointer", inAdditionTo := none,
    columns := ["Return type", "Operational semantics"],
    rows :=
      [ { expression := ["P u(np);", "P u = np;", "P(np)"], cells := ["", "ensures u == nullptr"] },
        { expression := ["t = np"], cells := ["P&", "ensures t == nullptr"] },
        { expression := ["a != b"], cells :=
            ["decltype(a != b) models boolean-testable", "!(a == b)"] },
        { expression := ["a == np", "np == a"], cells :=
            ["decltype(a == np) and decltype(np == a) each model boolean-testable", "a == P()"] },
        { expression := ["a != np", "np != a"], cells :=
            ["decltype(a != np) and decltype(np != a) each model boolean-testable", "!(a == np)"] }] }

/-- [nullablepointer.requirements]/5 notation and Table [cpp17.nullablepointer]:
the operations of a `NullablePointer` type `P` and their operational semantics. -/
structure NullablePointerOps (P : Type) where
  /-- The null value of the type: `P()`. -/
  null : P
  /-- `a == b`. -/
  eq : P → P → Bool
  /-- `P` meets `EqualityComparable` through `==`. -/
  eqEquiv : IsEquivalence eq
  /-- `P u(np);`, `P u = np;` and `P(np)`: the value constructed from `np`. -/
  fromNullptr : P
  /-- `t = np`: the value of `t` after the assignment (return type `P&`). -/
  assignNull : P → P
  /-- `a == np` and `np == a`: comparison with a null pointer constant. -/
  eqNull : P → Bool
  /-- `a != np` and `np != a`. -/
  neNull : P → Bool
  /-- `a != b`. -/
  neq : P → P → Bool
  /-- `P u(np);`, `P u = np;`: ensures `u == nullptr`. -/
  fromNullptr_post : eqNull fromNullptr = true
  /-- `P(np)`: ensures `P(np) == nullptr`. -/
  prvalue_post : eqNull (fromNullptr) = true
  /-- `t = np`: ensures `t == nullptr`. -/
  assignNull_post : ∀ t, eqNull (assignNull t) = true
  /-- `a != b` is `!(a == b)`. -/
  neq_def : ∀ a b, neq a b = !eq a b
  /-- `a == np` is `a == P()`. -/
  eqNull_def : ∀ a, eqNull a = eq a null
  /-- `a != np` is `!(a == np)`. -/
  neNull_def : ∀ a, neNull a = !eqNull a

/-- [nullablepointer.requirements]/2: the null value is equivalent only to
itself: whatever is equivalent to the null value is itself null. -/
theorem NullablePointerOps.null_equivalent_only_to_itself {P : Type} (o : NullablePointerOps P)
    {a b : P} (h₁ : o.eqNull a = true) (h₂ : o.eq a b = true) : o.eqNull b = true := by
  rw [o.eqNull_def a] at h₁; rw [o.eqNull_def b]
  exact o.eqEquiv.trans (o.eqEquiv.symm h₂) h₁

/-- [cpp17.nullablepointer]: `==` is symmetric, so `np == a` is `a == np`. -/
theorem NullablePointerOps.eq_symm {P : Type} (o : NullablePointerOps P) (a b : P) :
    o.eq a b = o.eq b a := by
  cases h : o.eq a b with
  | true => rw [o.eqEquiv.symm h]
  | false =>
    cases h' : o.eq b a with
    | true => exact absurd (o.eqEquiv.symm h') (by rw [h]; simp)
    | false => rfl

/-- [cpp17.nullablepointer]: `a != np` is `!(a == np)`. -/
theorem NullablePointerOps.neNull_eq {P : Type} (o : NullablePointerOps P) (a : P) :
    o.neNull a = !o.eqNull a := o.neNull_def a

/-- [nullablepointer.requirements]/3: `P` is contextually convertible to
`bool` with the effect of `p != nullptr`. -/
def NullablePointerOps.toBool {P : Type} (o : NullablePointerOps P) (p : P) : Bool := o.neNull p

/-- The null value converts to `false`. -/
theorem NullablePointerOps.toBool_null {P : Type} (o : NullablePointerOps P) :
    o.toBool o.null = false := by
  simp [NullablePointerOps.toBool, o.neNull_def, o.eqNull_def, o.eqEquiv.refl]

/-- A value equal to the null value converts to `false`. -/
theorem NullablePointerOps.toBool_eq_null {P : Type} (o : NullablePointerOps P) {p : P}
    (h : o.eqNull p = true) : o.toBool p = false := by
  simp [NullablePointerOps.toBool, o.neNull_def, h]

/-- The expressions of Table [cpp17.nullablepointer] and the other operations
that are part of the `NullablePointer` requirements. -/
inductive NullablePointerOp where
  | constructFromNullptr | convertToBool | assignNull | eq | neq | eqNull | neNull
  deriving Repr, DecidableEq

/-- [nullablepointer.requirements]/4: no operation which is part of the
`NullablePointer` requirements exits via an exception. -/
def NoExitViaException (E : Type) (exits : NullablePointerOp → Option E) : Prop :=
  ∀ op, exits op = none

/-- [nullablepointer.requirements]/1 and /2: a `NullablePointer` type `P`. -/
structure NullablePointer (P V E : Type) [Inhabited P] (adl : AdlLookup) (value : P → V) (Eq : Equiv V)
    (Req : V → Prop) where
  /-- The operations of Table [cpp17.nullablepointer]. -/
  ops : NullablePointerOps P
  /-- `P` meets `EqualityComparable`. -/
  equalityComparable : EqualityComparable P
  /-- `P` meets `DefaultConstructible`. -/
  defaultConstructible : DefaultConstructible P
  /-- `P` meets `CopyConstructible` (and thereby `MoveConstructible`). -/
  copyConstructible : CopyConstructible P V value Eq Req
  /-- `P` meets `CopyAssignable` (and thereby `MoveAssignable`). -/
  copyAssignable : CopyAssignable P V value Eq
  /-- `P` meets `Swappable`: in every context meeting the requirement of
  [swappable.requirements]/3, lvalues of `P` are swappable. -/
  swappable : ∀ (cs : List SwapCandidate) (sem : SwapSemantics),
      (∃ c : SwapContext adl, c.candidates = cs) → MeetsSwappable cs sem value
  /-- `P` meets `Destructible`. -/
  destructible : Destructible P E
  /-- [nullablepointer.requirements]/2: a value-initialized object produces
  the null value. -/
  valueInit : P
  valueInit_post : ops.eqNull valueInit = true
  /-- [nullablepointer.requirements]/2: a default-initialized object may have an
  indeterminate or erroneous value ([basic.indet]). -/
  defaultInit : P

/-- The value-initialized object is equivalent to the null value only (the
null value is equivalent only to itself). -/
theorem NullablePointer.valueInit_eq_null {P V E : Type} [Inhabited P] {value : P → V} {Eq : Equiv V}
    {Req : V → Prop} (adl : AdlLookup) (N : NullablePointer P V E adl value Eq Req) :
    N.ops.eqNull N.valueInit = true :=
  N.valueInit_post

/-- Pointers to objects are `NullablePointer`: a model with `Option` as the
pointer type. -/
def optionPointerOps {α : Type} [DecidableEq α] : NullablePointerOps (Option α)
  where
  null := none
  eq a b := a == b
  eqEquiv := ⟨fun a => by simp, fun h => by simp_all, fun h₁ h₂ => by simp_all⟩
  fromNullptr := none
  assignNull _ := none
  eqNull a := a == none
  neNull a := !(a == none)
  neq a b := !(a == b)
  fromNullptr_post := rfl
  prvalue_post := rfl
  assignNull_post _ := rfl
  neq_def _ _ := rfl
  eqNull_def _ := rfl
  neNull_def _ := rfl

#guard optionPointerOps.toBool (some 3) = true
#guard optionPointerOps.toBool (none : Option Nat) = false
#guard optionPointerOps.neNull (some 'x') = true

end CppStd.LibIntro.Part02
