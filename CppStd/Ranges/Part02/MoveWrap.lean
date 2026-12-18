import CppStd.Ranges.Part02.Common

/-!
# [range.move.wrap] Movable wrapper
-/

namespace CppStd.Ranges.Part02

/-! ## [range.move.wrap] Movable wrapper -/

/-- Facts about a type `T` that determine which members of
`movable-box<T>` ([range.move.wrap]/1) are available and whether they are
`noexcept`. Each is a concept or trait owned by [concepts], [cpp18.constexpr]
(`is_nothrow_*_constructible_v`, [type.traits]) or [basic.types] (`is_object_v`). -/
structure MovableBoxFacts (T : Type) where
  /-- `is_object_v<T>`. -/
  isObject : Prop
  /-- `move_constructible<T>`. -/
  moveConstructible : Prop
  /-- `default_initializable<T>`. -/
  defaultInitializable : Prop
  /-- `copyable<T>`. -/
  copyable : Prop
  /-- `copy_constructible<T>`. -/
  copyConstructible : Prop
  /-- `movable<T>`. -/
  movable : Prop
  /-- `is_nothrow_default_constructible_v<T>`. -/
  nothrowDefault : Bool
  /-- `is_nothrow_copy_constructible_v<T>`. -/
  nothrowCopy : Bool
  /-- `is_nothrow_move_constructible_v<T>`. -/
  nothrowMove : Bool

/-- The constraint of the class template ([range.move.wrap]/1 bullet 1):
`movable-box<T>` constrains `T` with `move_constructible<T> && is_object_v<T>`. -/
def MovableBoxFacts.constraints (f : MovableBoxFacts T) : Prop :=
  f.moveConstructible ∧ f.isObject

/-- [range.move.wrap]/1: `movable-box<T>` behaves exactly like `optional<T>`
with the listed differences. The abstract state is the engaged/disengaged
state and, when engaged, the contained `T`. -/
structure MovableBox (T : Type) where
  /-- The contained value; `none` is a disengaged box ([optional.objectobserve]). -/
  value? : Option T
  deriving Repr

namespace MovableBox

/-- `has_value()` ([optional.object.observe]). -/
def hasValue (b : MovableBox T) : Bool := b.value?.isSome

/-- `operator*` on an engaged box ([optional.object.observe]). -/
def value (b : MovableBox T) : Option T := b.value?

/-- `operator->()` on an engaged box ([optional.object.observe]). -/
def arrow (b : MovableBox T) : Option T := b.value?

/-- `reset()` disengages the box ([optional.reset]). -/
def reset (T : Type) : MovableBox T := ⟨none⟩

/-- `emplace(args...)` destroys the contained value and constructs a new one
from `args...` ([optional.emplace]); `a` is the object so constructed. -/
def emplace (a : T) : MovableBox T := ⟨some a⟩

/-- Construction engaged with `a` (`movable-box{a}`, `in_place` with
`args...` constructing `a`). -/
def engaged (a : T) : MovableBox T := ⟨some a⟩

/-- The default constructor ([range.move.wrap]/1 bullet 2):
`constexpr movable-box() noexcept(is_nothrow_default_constructible_v<T>)
requires default_initializable<T> : movable-box{in_place} {}`.
Unlike `optional<T>`'s default constructor, the box is *engaged* with a
value-initialized `T`. `t₀` is that value. -/
def defaultOf (t₀ : T) : MovableBox T := ⟨some t₀⟩

end MovableBox

/-! ### Assignment when `copyable<T>` is not modeled -/

/-- The copy assignment operator when `copyable<T>` is not modeled
([range.move.wrap]/1 bullet 3). `same` says whether `this == addressof(that)`
(self-assignment: no effect); otherwise `emplace(*that)` if `that` is engaged
and `reset()` if not. -/
def MovableBox.copyAssignNotCopyable (same : Bool) (this that : MovableBox T) : MovableBox T :=
  match same, that.value? with
  | true, _ => this
  | false, some v => MovableBox.emplace v
  | false, none => MovableBox.reset T

/-- The move assignment operator when `movable<T>` is not modeled
([range.move.wrap]/1 bullet 4); as above with `std::move(*that)`, i.e. the
contained value of `that` (moved-from; its value is unspecified afterwards,
[lib.types.movedfrom]). -/
def MovableBox.moveAssignNotMovable (same : Bool) (this that : MovableBox T) : MovableBox T :=
  match same, that.value? with
  | true, _ => this
  | false, some v => MovableBox.emplace v
  | false, none => MovableBox.reset T

namespace MovableBox

/-- Self-assignment has no effect. -/
theorem copyAssignNotCopyable_self (this that : MovableBox T) :
    copyAssignNotCopyable true this that = this := by
  cases that with | mk v => cases v <;> rfl

/-- Assignment from a different object: the result depends only on `that`. -/
theorem copyAssignNotCopyable_not_self (this that : MovableBox T) :
    copyAssignNotCopyable false this that = ⟨that.value?⟩ := by
  cases that with | mk v => cases v <;> rfl

/-- When `this` and `that` are the same object the self-check makes no
observable difference: the result is in both cases `that`'s state. -/
theorem copyAssignNotCopyable_eq (same : Bool) {this that : MovableBox T}
    (h : same = true → this = that) : copyAssignNotCopyable same this that = ⟨that.value?⟩ := by
  cases same with
  | true => rw [copyAssignNotCopyable_self, h rfl]
  | false => exact copyAssignNotCopyable_not_self this that

theorem moveAssignNotMovable_eq (same : Bool) {this that : MovableBox T}
    (h : same = true → this = that) : moveAssignNotMovable same this that = ⟨that.value?⟩ := by
  cases same with
  | true => rw [h rfl]; cases that with | mk v => cases v <;> rfl
  | false => cases that with | mk v => cases v <;> rfl

/-- After assignment the box is engaged iff `that` was engaged. -/
theorem copyAssignNotCopyable_hasValue (same : Bool) {this that : MovableBox T}
    (h : same = true → this = that) :
    (copyAssignNotCopyable same this that).hasValue = that.hasValue := by
  rw [copyAssignNotCopyable_eq same h]

/-- After assignment the contained value is `that`'s contained value. -/
theorem copyAssignNotCopyable_value (same : Bool) {this that : MovableBox T}
    (h : same = true → this = that) :
    (copyAssignNotCopyable same this that).value? = that.value? := by
  rw [copyAssignNotCopyable_eq same h]

/-- `reset()` disengages, `emplace` engages: the state transitions used by the
assignment operators. -/
theorem reset_disengages : (reset T).hasValue = false := rfl
theorem emplace_engages (a : T) : (emplace a).hasValue = true := rfl

end MovableBox

/-! ### Recommended storage -/

/-- [range.move.wrap]/2 (Recommended), first bullet: if `copy_constructible<T>`
holds, `movable-box<T>` should store only a `T` when either `T` models
`copyable` or both move and copy construction are non-throwing. -/
def MovableBoxFacts.shouldStoreOnlyValue (f : MovableBoxFacts T) : Prop :=
  f.copyable ∨ (f.nothrowMove = true ∧ f.nothrowCopy = true)

/-- [range.move.wrap]/2 (Recommended), second bullet: otherwise, when
`copy_constructible<T>` does not hold, `movable-box<T>` should store only a
`T` if `T` models `movable` or move construction is non-throwing. -/
def MovableBoxFacts.shouldStoreOnlyValueNotCopyConstructible (f : MovableBoxFacts T) : Prop :=
  f.movable ∨ f.nothrowMove = true

/-- The recommendation as a requirement on an implementation's choice of
storage for `movable-box<T>`; `storesOnlyValue` is the implementation's
choice ([range.move.wrap]/2 is a recommendation, so violation has no
consequence). -/
def MovableBoxFacts.recommended (f : MovableBoxFacts T) (storesOnlyValue : Bool) : CppStd.Requirement :=
  ⟨f.copyConstructible → (f.shouldStoreOnlyValue → storesOnlyValue = true) ∧
    (¬ f.copyConstructible → (f.shouldStoreOnlyValueNotCopyConstructible → storesOnlyValue = true)),
    .wellFormed⟩

/-- The facts of a toy type that is copyable and non-throwing in every way:
the recommendation applies and demands storage of only a `T`. -/
example : (⟨True, True, True, True, True, True, true, true, true⟩ :
    MovableBoxFacts Nat).recommended true |>.holds := by
  simp [MovableBoxFacts.recommended, MovableBoxFacts.shouldStoreOnlyValue]

/-- A type that is not `copy_constructible` and whose move constructor throws:
the recommendation does not demand storing only a `T` (it is satisfied either
way). -/
example : (⟨True, True, True, False, False, True, true, false, false⟩ :
    MovableBoxFacts Nat).recommended false |>.holds := by
  simp [MovableBoxFacts.recommended, MovableBoxFacts.shouldStoreOnlyValue,
    MovableBoxFacts.shouldStoreOnlyValueNotCopyConstructible]

end CppStd.Ranges.Part02
