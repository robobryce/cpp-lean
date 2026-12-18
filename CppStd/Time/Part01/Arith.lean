import CppStd.Core
import CppStd.Time.Part01.Ratio

/-!
# Arithmetic-like representations

[thread] needs the notion "an arithmetic type or a class emulating an arithmetic
type" ([time.clock.req] table, [time.duration.general]/2). `Arith R` is that
notion: the operations a representation provides, with the laws that the
chrono specifications rely on.
-/

namespace CppStd.Time.Part01

/-- An arithmetic type or a class emulating an arithmetic type
([time.duration.general]/2, [time.clock.req] Table [time.clock]): the
operations `duration` and `duration_cast` perform on a representation, with the
laws their specifications need. Integer division truncates towards zero as in
[expr.mul]; `ofInt` is `static_cast<Rep>(n)`. -/
class Arith (R : Type) where
  /-- `operator+`. -/
  add : R → R → R
  /-- `operator-` (binary). -/
  sub : R → R → R
  /-- `operator*`. -/
  mul : R → R → R
  /-- `operator/`; for integral representations truncation towards zero. -/
  div : R → R → R
  /-- `operator%`. -/
  mod : R → R → R
  /-- `operator-` (unary). -/
  neg : R → R
  /-- `static_cast<Rep>(n)` for an integer `n`. -/
  ofInt : Int → R
  /-- `operator<`. -/
  lt : R → R → Prop
  /-- `x < y` is decidable (so `if` and `decide` work on representations). -/
  ltDec : (x y : R) → Decidable (lt x y)
  /-- `x + Rep(0) == x`. -/
  add_zero : ∀ x : R, add x (ofInt 0) = x
  /-- `Rep(0) + x == x`. -/
  zero_add : ∀ x : R, add (ofInt 0) x = x
  /-- `x * Rep(1) == x`. -/
  mul_one : ∀ x : R, mul x (ofInt 1) = x
  /-- `x / Rep(1) == x`. -/
  div_one : ∀ x : R, div x (ofInt 1) = x
  /-- `x < x` is false. -/
  lt_irrefl : ∀ x : R, ¬lt x x
  /-- `operator<` is transitive. -/
  lt_trans : ∀ x y z : R, lt x y → lt y z → lt x z
  /-- Incomparability (`!x<y && !y<x`) is transitive: `operator<` is a strict
  weak order. -/
  incomp_trans : ∀ x y z : R, (¬lt x y ∧ ¬lt y x) → (¬lt y z ∧ ¬lt z y) →
    (¬lt x z ∧ ¬lt z x)
  /-- `-x < Rep(0)` iff `Rep(0) < x`: negation flips the sign. -/
  neg_lt_zero : ∀ x : R, lt (neg x) (ofInt 0) ↔ lt (ofInt 0) x

instance {R : Type} [a : Arith R] (x y : R) : Decidable (a.lt x y) := a.ltDec x y

namespace Arith

/-- `operator<=`: `!(y < x)`. -/
def le (R : Type) [Arith R] (x y : R) : Prop := ¬lt y x

instance {R : Type} [Arith R] (x y : R) : Decidable (le R x y) := by
  unfold le; infer_instance

/-- The incomparability relation of a strict weak order. -/
def incomp {R : Type} [Arith R] (x y : R) : Prop := ¬lt x y ∧ ¬lt y x

variable {R : Type} [Arith R]

theorem lt_asymm {x y : R} (h : lt x y) : ¬lt y x :=
  fun h' => lt_irrefl x (lt_trans x y x h h')

theorem le_of_lt {x y : R} (h : lt x y) : le R x y := lt_asymm h

theorem incomp_iff_le {x y : R} : incomp x y ↔ (le R x y ∧ le R y x) :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem not_le_of_lt {x y : R} (h : lt x y) : ¬le R y x := fun h' => h' h

/-- Every strict weak order partitions each pair into `<`, `>` or
incomparability. -/
theorem lt_or_gt_or_incomp (x y : R) : lt x y ∨ lt y x ∨ incomp x y := by
  by_cases h1 : lt x y
  · exact Or.inl h1
  by_cases h2 : lt y x
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨h1, h2⟩)

theorem le_refl (x : R) : le R x x := lt_irrefl x

theorem le_of_incomp {x y : R} (h : ¬lt y x) : le R x y := h

theorem incomp_symm (x y : R) : incomp x y ↔ incomp y x :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- With a total `lt`, incomparability is transitive; with
`incomp x x` (`lt_irrefl`) it is an equivalence. -/
theorem incomp_refl (x : R) : incomp x x := ⟨lt_irrefl x, lt_irrefl x⟩


end Arith

/-! ### `int` as a representation -/

/-- The arithmetic operations of a signed integer type. -/
instance : Arith Int where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := Int.tdiv
  mod := Int.tmod
  neg := (0 - ·)
  ofInt := id
  lt := (· < ·)
  ltDec := fun _ _ => inferInstance
  add_zero := by intro x; simp
  zero_add := by intro x; simp
  mul_one := by intro x; simp
  div_one := by intro x; simp [Int.tdiv_eq_ediv, Int.one_dvd, Int.ediv_one]
  lt_irrefl := Int.lt_irrefl
  lt_trans := fun _ _ _ hxy hyz => Int.lt_trans hxy hyz
  incomp_trans := by intro x y z hxy hyz; omega
  neg_lt_zero := by intro x; exact show (0 - x : Int) < 0 ↔ 0 < x from by omega

/-- `Arith.le` for `Int` is `≤`. -/
theorem Arith.le_Int (x y : Int) : Arith.le Int x y ↔ x ≤ y := Int.not_lt

/-- `numeric_limits<Rep>` ([numeric.limits]), as far as chrono needs it. -/
structure NumericLimits (R : Type) [Arith R] where
  /-- `numeric_limits<R>::lowest()`. -/
  lowest : R
  /-- `numeric_limits<R>::max()`. -/
  max : R
  /-- `numeric_limits<R>::is_signed`. -/
  isSigned : Bool
  /-- `lowest() <= 0`; holds for every arithmetic type. -/
  lowest_le_zero : Arith.le R lowest (Arith.ofInt 0)
  /-- `0 < max()`; holds for every arithmetic type. -/
  zero_lt_max : Arith.lt (Arith.ofInt 0) max

/-- `numeric_limits<long long>` with the minimum width of 64 bits
([basic.fundamental]): `lowest() = -2^63`, `max() = 2^63 - 1`. -/
def intLimits : NumericLimits Int where
  lowest := -(2 ^ 63)
  max := 2 ^ 63 - 1
  isSigned := true
  lowest_le_zero := by decide
  zero_lt_max := by decide

end CppStd.Time.Part01
