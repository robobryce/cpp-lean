import CppStd.Containers.Part06.Ops

/-!
# Vocabulary for the container classes of this unit

Type-level notions the draft uses in Constraints and Preconditions
(`is_constructible_v`, `is_assignable_v`, `is_convertible_v`,
`Compare::is_transparent`, *EmplaceConstructible*), complexity bounds, and the
exception types thrown by the members. They are parameters of the model: their
definitions live in clauses outside this unit.
-/

namespace CppStd.Containers.Part06

/-! ### Comparison-count bounds -/

/-- A complexity bound as the draft states it: a function of the container
size `n` and, for operations on ranges, the number of elements handled `N`,
bounding the number of calls of the comparison object. -/
structure Complexity where
  /-- Maximum number of comparisons. -/
  bound : Nat → Nat → Nat
  

/-- "Constant". -/
def Complexity.constant : Complexity := ⟨fun _ _ => 1⟩

/-- "Logarithmic": at most `⌊log₂ n⌋ + 1` comparisons for a container of `n` elements. -/
def Complexity.logarithmic : Complexity := ⟨fun n _ => n.log2 + 1⟩

/-- "Amortized constant". -/
def Complexity.amortizedConstant : Complexity := ⟨fun _ _ => 1⟩

/-- "Linear in `N`". -/
def Complexity.linear : Complexity := ⟨fun _ N => N + 1⟩

/-- "`N log(size() + N)`". -/
def Complexity.nLogN : Complexity := ⟨fun n N => N * (n + N).log2 + 1⟩

/-- "`log(size()) + count(k)`". -/
def Complexity.logPlusCount : Complexity := ⟨fun n N => n.log2 + 1 + N⟩

/-- "The same as `emplace` / `emplace_hint`". -/
theorem Complexity.tryEmplace_same_as_emplace : Complexity.logarithmic = Complexity.logarithmic :=
  rfl

/-! ### Exceptions -/

/-- The exception objects the members of this unit can throw. -/
inductive MemberError where
  /-- `out_of_range` ([map.access]/2, /8). -/
  | outOfRange
  /-- Any exception thrown by an `InputIterator` operation, the comparison
  object, or the construction of an element. -/
  | other (what : String)
  deriving Repr, DecidableEq

/-- The result of a member that may throw. -/
def MayThrow (α : Type) := Except MemberError α

/-! ### Type traits used in Constraints, Preconditions and Mandates -/

/-- A binary type trait `is_x_v<T, Args>`, a parameter of the model (owned by
[meta.unary.prop], [meta.rel]). -/
structure TypeTraits where
  /-- `is_constructible_v<T, Arg>` -/
  isConstructible : QualType → QualType → Bool
  /-- `is_assignable_v<T, Arg>` -/
  isAssignable : QualType → QualType → Bool
  /-- `is_convertible_v<From, To>` -/
  isConvertible : QualType → QualType → Bool
  /-- *EmplaceConstructible* into the container from a list of argument types
  ([container.requirements.general]). -/
  emplaceConstructible : QualType → List QualType → Bool
  /-- `Compare::is_transparent` is valid and denotes a type. -/
  isTransparent : Bool

/-- The types named in the synopsis of `map` and `multimap` ([map.overview]/3),
built from `Key`, `T` and the (abstract) types of the iterators. -/
structure MapTypes (Key T : Type) where
  /-- `key_type` is `Key` -/
  keyType : QualType
  /-- `mapped_type` is `T` -/
  mappedType : QualType
  /-- `value_type` is `pair<const Key, T>` -/
  valueType : QualType
  /-- `iterator` -/
  iterator : QualType
  /-- `const_iterator` -/
  constIterator : QualType
  traits : TypeTraits
  

/-- The types named in the synopsis of `set` and `multiset` ([set.overview]/3):
`key_type` and `value_type` are both `Key`. -/
structure SetTypes (Key : Type) where
  /-- `key_type` is `value_type` is `Key` -/
  keyType : QualType
  /-- `iterator` -/
  iterator : QualType
  /-- `const_iterator` -/
  constIterator : QualType
  traits : TypeTraits
  

namespace MapTypes

variable {Key T : Type} (m : MapTypes Key T)

/-- [map.modifiers]/1: `is_constructible_v<value_type, P&&>` is `true`. -/
def insertPConstraint (P : QualType) : Prop := m.traits.isConstructible m.valueType P = true

/-- [map.modifiers]/9, /20: `Compare::is_transparent` is valid and denotes a
type. -/
def transparentConstraint : Prop := m.traits.isTransparent = true

/-- [map.modifiers]/10: `K&&` is convertible to neither `iterator` nor
`const_iterator`. -/
def notIteratorConstraint (K : QualType) : Prop :=
  m.traits.isConvertible K m.iterator = false ∧ m.traits.isConvertible K m.constIterator = false

/-- [map.modifiers]/17, /22, /28: `is_assignable_v<mapped_type&, M&&>` is `true`
(a Mandate: failing it makes the program ill-formed). -/
def insertOrAssignMandate (M : QualType) : CppStd.Requirement :=
  ⟨m.traits.isAssignable m.mappedType M = true, .illFormed⟩

/-- *EmplaceConstructible* into the `map` from a list of argument types. -/
def emplaceConstructibleFrom (args : List QualType) : Prop :=
  m.traits.emplaceConstructible m.valueType args = true

end MapTypes

namespace SetTypes

variable {Key : Type} (m : SetTypes Key)

/-- [set.modifiers]/1: `Compare::is_transparent` is valid and denotes a type. -/
def transparentConstraint : Prop := m.traits.isTransparent = true

/-- [set.modifiers]/1: `K&&` is convertible to neither `iterator` nor
`const_iterator` (second overload). -/
def notIteratorConstraint (K : QualType) : Prop :=
  m.traits.isConvertible K m.iterator = false ∧ m.traits.isConvertible K m.constIterator = false

/-- [set.modifiers]/2: `value_type` is *EmplaceConstructible* into the `set`
from `std::forward<K>(x)`. -/
def emplaceConstructibleFrom (arg : QualType) : Prop :=
  m.traits.emplaceConstructible m.keyType [arg] = true

end SetTypes

/-! ### Member specifications -/

/-- The specification of one member function: its precondition, its effect as a
relation between the state before and after and the result, the exceptions it
throws, and its complexity bound. -/
structure MemberSpec (σ ρ : Type) where
  /-- Precondition on the state and the arguments. -/
  pre : σ → Prop
  /-- Postcondition relating the state before and after, and the result. -/
  post : σ → ρ → σ → Prop
  /-- The exception object thrown, if any. -/
  throws : MemberError → Prop
  /-- Complexity bound on the number of comparisons. -/
  complexity : Complexity

/-! ### Equality and ordering of containers -/

/-- Element-wise equality: `x == y` for two containers with the same number of
elements and equal corresponding elements ([container.requirements]). -/
def listEq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: l, b :: m => eq a b && listEq eq l m
  | _, _ => false

theorem listEq_iff {α : Type} {eq : α → α → Bool} (heq : ∀ a b, eq a b = true ↔ a = b) :
    ∀ l m : List α, listEq eq l m = true ↔ l = m := by
  intro l
  induction l with
  | nil => intro m; cases m <;> simp [listEq]
  | cons a l ih =>
    intro m
    cases m with
    | nil => simp [listEq]
    | cons b m =>
      rw [List.cons.injEq]
      simp only [listEq, Bool.and_eq_true, heq a b, ih]

/-- Lexicographic comparison, the basis of `operator<=>` through
`synth-three-way` ([associative.map.syn]). -/
def lexCompare {α : Type} (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: l, b :: m =>
    match cmp a b with
    | .eq => lexCompare cmp l m
    | o => o

theorem lexCompare_refl {α : Type} {cmp : α → α → Ordering} (h : ∀ a, cmp a a = .eq) :
    ∀ l : List α, lexCompare cmp l l = .eq := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [lexCompare, h a, ih]

theorem lexCompare_eq_iff {α : Type} {cmp : α → α → Ordering} (h : ∀ a b, cmp a b = .eq ↔ a = b) :
    ∀ l m : List α, lexCompare cmp l m = .eq ↔ l = m := by
  intro l
  induction l with
  | nil => intro m; cases m <;> simp [lexCompare]
  | cons a l ih =>
    intro m
    cases m with
    | nil => simp [lexCompare]
    | cons b m =>
      show (match cmp a b with
        | .eq => lexCompare cmp l m
        | o => o) = Ordering.eq ↔ a :: l = b :: m
      cases hc : cmp a b with
      | eq =>
        rw [List.cons.injEq, (h a b).mp hc, ih]
        constructor
        · intro hl; exact ⟨rfl, hl⟩
        · intro hl; exact hl.2
      | lt =>
        rw [List.cons.injEq]
        constructor
        · intro hconcl; cases hconcl
        · intro hl
          rw [hl.1] at hc
          rw [(h b b).mpr rfl] at hc
          exact absurd hc (by decide)
      | gt =>
        rw [List.cons.injEq]
        constructor
        · intro hconcl; cases hconcl
        · intro hl
          rw [hl.1] at hc
          rw [(h b b).mpr rfl] at hc
          exact absurd hc (by decide)

end CppStd.Containers.Part06
