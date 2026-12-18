import CppStd.Core
import CppStd.Time.Part01.Clock

/-!
# [time.traits.specializations] `common_type` of durations and time points,
and [time.traits.is.clock] `is_clock`
-/

namespace CppStd.Time.Part01

/-! ### [time.traits.specializations] -/

/-- `common_type_t<Rep1, Rep2>` with the conversions of each representation
into it: a representation type `CR` that is arithmetic, together with the
implicit conversions of `R1` and `R2` into it. -/
structure CommonRep (R1 R2 : Type) where
  /-- `common_type_t<R1, R2>`. -/
  CR : Type
  /-- The common representation is an arithmetic type. -/
  arith : Arith CR
  /-- Conversion of a `Rep1` value into the common representation. -/
  toCR1 : R1 → CR
  /-- Conversion of a `Rep2` value into the common representation. -/
  toCR2 : R2 → CR

/-- `common_type_t<Rep, Rep>` is `Rep` itself. -/
def CommonRep.refl (R : Type) [Arith R] : CommonRep R R := ⟨R, inferInstance, id, id⟩

/-- The common type of two representations is symmetric: swapping the
arguments swaps the two conversions. -/
def CommonRep.symm (c : CommonRep R1 R2) : CommonRep R2 R1 where
  CR := c.CR
  arith := c.arith
  toCR1 := c.toCR2
  toCR2 := c.toCR1

/-- The gcd of two periods is symmetric. -/
theorem Ratio.gcd_comm (a b : Ratio) : a.gcd b = b.gcd a := by
  simp [Ratio.gcd, Nat.gcd_comm, Nat.lcm_comm]

/-- [time.traits.specializations]/1: `common_type<duration<Rep1, Period1>,
duration<Rep2, Period2>>::type` is `duration<common_type_t<Rep1, Rep2>, P>`
where `P` is the greatest common divisor of `Period1` and `Period2`. -/
def commonDurationType (c : CommonRep R1 R2) (P1 P2 : Ratio) : Type :=
  Duration c.CR (P1.gcd P2)

/-- [time.traits.specializations]/1 note: the period can be computed as the
ratio of the gcd of the numerators and the lcm of the denominators. -/
theorem commonDuration_period (P1 P2 : Ratio) :
    (P1.gcd P2).num = Nat.gcd P1.num.natAbs P2.num.natAbs ∧
    (P1.gcd P2).den = Nat.lcm P1.den.natAbs P2.den.natAbs := ⟨rfl, rfl⟩

/-- [time.traits.specializations]/1 note: `type` is the `duration` with the
largest tick period to which both arguments convert without a division. -/
theorem commonDuration_no_division {P1 P2 : Ratio} (h1 : P1.IsPeriod) (h2 : P2.IsPeriod)
    (_c : CommonRep R1 R2) :
    (P1.div (P1.gcd P2)).den = 1 ∧ (P2.div (P1.gcd P2)).den = 1 := by
  refine ⟨Ratio.den_div_gcd_eq_one h1.1.1 h1.2, ?_⟩
  rw [Ratio.gcd_comm]
  exact Ratio.den_div_gcd_eq_one h2.1.1 h2.2

/-- `common_type_t<duration<Rep, P>, duration<Rep, P>>` is the duration itself. -/
theorem commonDuration_self (R : Type) [Arith R] (_c : CommonRep R R) (P : Ratio) (hP : P.IsPeriod) :
    P.gcd P = P := Duration.period_gcd_self hP

/-- [time.traits.specializations]/2 (second itemdecl): `common_type<time_point<Clock, Duration1>,
time_point<Clock, Duration2>>::type` is `time_point<Clock, common_type_t<Duration1, Duration2>>`. -/
def commonTimePointType (C : Clock) (c : CommonRep C.rep C.rep) (P1 P2 : Ratio) : Type :=
  TimePoint C.timePointClockId c.CR (P1.gcd P2)

/-- [time.traits.specializations]/3: the common type of two `time_point`
types is a `time_point` with the same clock as the two types and the common
type of their two `duration`s. -/
theorem commonTimePoint_clock (C : Clock) (c : CommonRep C.rep C.rep) (P1 P2 : Ratio) :
    commonTimePointType C c P1 P2 = TimePoint C.timePointClockId c.CR (P1.gcd P2) := rfl

/-- The clock of the common `time_point` type is the clock of the arguments. -/
def commonTimePointClockId (C : Clock) (_c : CommonRep C.rep C.rep) (_P1 _P2 : Ratio) : Nat :=
  C.timePointClockId

/-! ### [time.traits.is.clock] -/

/-- The facts about a universe `T` of types that `is_clock` depends on. -/
structure ClockUniverse (T : Type) where
  /-- `T::rep`, `T::period`, `T::duration` and `T::time_point` are valid
  qualified-ids each denoting a type ([time.traits.is.clock]/1, first bullet). -/
  hasMemberTypes : T → Bool
  /-- `T::is_steady` is well-formed as an unevaluated operand (second bullet). -/
  isSteadyWellFormed : T → Bool
  /-- `T::now()` is well-formed as an unevaluated operand (third bullet). -/
  nowWellFormed : T → Bool
  /-- `T` meets the `Clock` requirements ([time.clock.req]). -/
  MeetsClock : T → Prop
  /-- The requirements are decidable in this universe. -/
  MeetsClockDec : (t : T) → Decidable (MeetsClock t)
  /-- A type meeting the `Clock` requirements satisfies the syntactic bullets. -/
  meets_sound : ∀ t, MeetsClock t → hasMemberTypes t = true ∧ isSteadyWellFormed t = true ∧
    nowWellFormed t = true

/-- The minimum syntactic conditions of [time.traits.is.clock]/1. -/
def ClockUniverse.syntactic (U : ClockUniverse T) (t : T) : Prop :=
  U.hasMemberTypes t = true ∧ U.isSteadyWellFormed t = true ∧ U.nowWellFormed t = true

/-- `syntactic` is decidable from the three `Bool` predicates. -/
def ClockUniverse.syntacticDec (U : ClockUniverse T) (t : T) : Decidable (U.syntactic t) := by
  unfold ClockUniverse.syntactic; infer_instance

instance {T : Type} (U : ClockUniverse T) (t : T) : Decidable (U.syntactic t) := U.syntacticDec t

/-- `is_clock` is a `UnaryTypeTrait` ([meta.rqmts]) with base characteristic
`true_type` if `T` meets the `Clock` requirements, otherwise `false_type`;
how far an implementation goes towards deciding the negative is unspecified,
but at least a type with `value = true` satisfies the syntactic conditions. -/
structure IsClockTrait (T : Type) (U : ClockUniverse T) where
  /-- `is_clock_v<T>`. -/
  value : T → Bool
  /-- Minimum requirement: a qualifying type satisfies the three bullets. -/
  sound : ∀ t, value t = true → U.syntactic t
  /-- Every `Clock` qualifies. -/
  complete : ∀ t, U.MeetsClock t → value t = true

/-- The trait's value for a type that fails the syntactic minimum is `false`. -/
theorem IsClockTrait.not_syntactic {T : Type} {U : ClockUniverse T} (tr : IsClockTrait T U)
    {t : T} (h : ¬U.syntactic t) : tr.value t = false := by
  letI : Decidable (U.syntactic t) := by unfold ClockUniverse.syntactic; infer_instance
  cases hb : tr.value t with
  | true => exact absurd (tr.sound t hb) h
  | false => rfl

/-- The optimistic trait: `true` exactly for types meeting the requirements. -/
def IsClockTrait.exact (T : Type) (U : ClockUniverse T) : IsClockTrait T U where
  value t := @decide (U.MeetsClock t) (U.MeetsClockDec t)
  sound t h := U.meets_sound t (@of_decide_eq_true (U.MeetsClock t) (U.MeetsClockDec t) h)
  complete t h := @decide_eq_true (U.MeetsClock t) (U.MeetsClockDec t) h

/-- [time.traits.is.clock]/1: the extent to which an implementation determines
that a type cannot meet the `Clock` requirements is unspecified. The liberal
trait says `true` for every type passing the syntactic bullets; it and the
exact trait are both conforming, so for a syntactically valid type that does
not meet the requirements the value is unspecified. -/
def IsClockTrait.liberal (T : Type) (U : ClockUniverse T) : IsClockTrait T U where
  value t := @decide (U.syntactic t) (U.syntacticDec t)
  sound _t h := of_decide_eq_true h
  complete t h := decide_eq_true (U.meets_sound t h)

/-- Both the exact and the liberal trait are `UnaryTypeTrait`s with base
characteristic `true_type`/`false_type`; hence the value for a syntactically
valid non-`Clock` type `t` is unspecified. -/
theorem IsClockTrait.liberal_vs_exact (T : Type) (U : ClockUniverse T) (t : T)
    (hs : U.syntactic t) (hm : ¬U.MeetsClock t) :
    (IsClockTrait.liberal T U).value t = true ∧ (IsClockTrait.exact T U).value t = false := by
  refine ⟨@decide_eq_true (U.syntactic t) (U.syntacticDec t) hs, ?_⟩
  exact @decide_eq_false (U.MeetsClock t) (U.MeetsClockDec t) hm

/-- [time.traits.is.clock]/2: the behavior of a program that adds
specializations for `is_clock` is undefined. -/
def isClockSpecializationBehavior (programAddsSpecialization : Bool) : BehaviorClass :=
  if programAddsSpecialization then .undefined else .defined

theorem isClockSpecializationBehavior_adds : isClockSpecializationBehavior true = .undefined := rfl

end CppStd.Time.Part01
