import CppStd.Core
import CppStd.Time.Part01.Ratio
import CppStd.Time.Part01.Arith

/-!
# [time.traits.is.fp] `treat_as_floating_point` and [time.traits.duration.values]
`duration_values`

The customization traits are described over a universe `T` of "types" the
program uses as representations; `Fundamental` is the concrete universe used
for examples.
-/

namespace CppStd.Time.Part01

/-! ## Type-level predicates over a universe of representation types -/

/-- The type-level predicates the chrono clause relies on, over a universe `T`
of representation types. -/
structure TypeTraits (T : Type) where
  /-- `treat_as_floating_point_v<Rep>` ([time.traits.is.fp]). -/
  treatAsFloatingPoint : T → Bool
  /-- `is_convertible_v<A, B>` ([meta.unary.prop]). -/
  isConvertible : T → T → Bool
  /-- `A` names a specialization of `chrono::duration`. -/
  isDuration : T → Bool
  /-- `numeric_limits<Rep>::is_signed`. -/
  repIsSigned : T → Bool

/-! ## [time.traits.is.fp] `treat_as_floating_point` -/

/-- [time.traits.is.fp]/1: `treat_as_floating_point` is used to decide whether a
`duration` converts implicitly to another with a different tick period: if
`treat_as_floating_point_v<Rep>` is `true` (the destination is treated as
floating-point), implicit conversions among `duration`s are allowed;
otherwise they depend on the tick periods. -/
def ImplicitConversionAllowed (tr : TypeTraits T) (rep rep2 : T) : Bool :=
  tr.treatAsFloatingPoint rep || !tr.treatAsFloatingPoint rep2

/-- The primary template `treat_as_floating_point<Rep> : is_floating_point<Rep>`
([time.traits.is.fp]), for the fundamental types. -/
def fundamentalTraits (I : Implementation) : TypeTraits Fundamental where
  treatAsFloatingPoint := Fundamental.isFloatingPoint
  isConvertible := fun a b => a.isArithmetic && b.isArithmetic
  isDuration := fun _ => false
  repIsSigned := I.isSigned

/-- Every arithmetic fundamental type is convertible to every other
([conv.prom], [conv.int], [conv.float]). -/
theorem fundamental_isConvertible (I : Implementation) (a b : Fundamental) :
    (fundamentalTraits I).isConvertible a b = (a.isArithmetic && b.isArithmetic) := rfl

theorem treat_as_floating_point_int (I : Implementation) :
    (fundamentalTraits I).treatAsFloatingPoint .int = false := rfl

theorem treat_as_floating_point_double (I : Implementation) :
    (fundamentalTraits I).treatAsFloatingPoint .double = true := rfl

/-- `duration<int, milli> d(3)` is OK: an integral representation converts
from an integral `Rep2` ([time.duration.cons]/1 example). -/
example (I : Implementation) :
    ImplicitConversionAllowed (fundamentalTraits I) .int .int = true := by
  simp only [ImplicitConversionAllowed, fundamentalTraits]
  decide

/-- `duration<int, milli> d2(3.5)` is an error: `int` is not treated as
floating-point while `double` is ([time.duration.cons]/1 example). -/
example (I : Implementation) :
    ImplicitConversionAllowed (fundamentalTraits I) .int .double = false := by
  simp only [ImplicitConversionAllowed, fundamentalTraits]
  decide

example (I : Implementation) :
    ImplicitConversionAllowed (fundamentalTraits I) .double .int = true := by
  simp only [ImplicitConversionAllowed, fundamentalTraits]
  decide

/-! ## [time.traits.duration.values] `duration_values` -/

/-- [time.traits.duration.values]/1: the trait supplies the special values of a
representation. The `Remarks` of the three members are fields: `zero()` is the
additive identity, `min() <= zero()` and `zero() < max()`. -/
structure DurationValues (R : Type) [Arith R] where
  zero : R -- `duration_values<Rep>::zero()`
  min : R -- `duration_values<Rep>::min()`
  max : R -- `duration_values<Rep>::max()`
  zero_additive_identity : ∀ x : R, Arith.add x zero = x ∧ Arith.add zero x = x
  min_le_zero : Arith.le R min zero
  zero_lt_max : Arith.lt zero max

/-- [time.traits.duration.values]/2, /4, /6 `Returns`: the primary template
returns `Rep(0)`, `numeric_limits<Rep>::lowest()` and
`numeric_limits<Rep>::max()`. -/
def durationValues (R : Type) [Arith R] (L : NumericLimits R) : DurationValues R where
  zero := Arith.ofInt 0
  min := L.lowest
  max := L.max
  zero_additive_identity := fun x => ⟨Arith.add_zero x, Arith.zero_add x⟩
  min_le_zero := L.lowest_le_zero
  zero_lt_max := L.zero_lt_max

/-- [time.traits.duration.values]/2 note: `Rep(0)` is used instead of `Rep()`
because `Rep()` can have another meaning; here the value is `ofInt 0`. -/
example : (durationValues Int intLimits).zero = 0 := rfl

/-- [time.traits.duration.values]/3: for a class representation whose special
values need another construction, the author specializes `duration_values`.
Any structure with the three `Remarks` is a valid specialization. -/
def tinyIntLimits : DurationValues Int where
  zero := 0
  min := -10
  max := 10
  zero_additive_identity := fun x => ⟨Arith.add_zero x, Int.zero_add x⟩
  min_le_zero := Int.not_lt.mpr (by decide)
  zero_lt_max := (by decide : (0 : Int) < 10)

end CppStd.Time.Part01
