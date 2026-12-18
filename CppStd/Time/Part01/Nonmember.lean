import CppStd.Time.Part01.Cast
import CppStd.Time.Part01.Specializations

/-!
# [time.duration.nonmember], [time.duration.comparisons], [time.duration.literals],
  [time.duration.alg] and [time.duration.io]
-/

namespace CppStd.Time.Part01

/-! ## [time.duration.nonmember] Non-member arithmetic -/

variable {R1 R2 : Type} [Arith R1] [Arith R2]

variable {R : Type} [Arith R] {P : Ratio}

attribute [instance] CommonRep.arith

/-- The conversion `CD(lhs)`: `lhs` cast to the common type
`common_type_t<duration<Rep1, Period1>, duration<Rep2, Period2>>`. -/
def CastOps.castLeft (c : CommonRep R1 R2) : CastOps R1 c.CR :=
  ⟨c.CR, c.arith, c.toCR1, id⟩

/-- The conversion `CD(rhs)`. -/
def CastOps.castRight (c : CommonRep R1 R2) : CastOps R2 c.CR :=
  ⟨c.CR, c.arith, c.toCR2, id⟩

/-- [time.duration.nonmember]/1: `CD(lhs)`, the first argument converted to
the common type. -/
def toCD (c : CommonRep R1 R2) (lhs : Duration R1 P1) (P2 : Ratio) :
    commonDurationType c P1 P2 :=
  Duration.cast (CastOps.castLeft c) lhs (P1.gcd P2)

/-- `CD(rhs)`, the second argument converted to the common type. -/
def toCD' (c : CommonRep R1 R2) (rhs : Duration R2 P2) (P1 : Ratio) :
    commonDurationType c P1 P2 :=
  Duration.cast (CastOps.castRight c) rhs (P1.gcd P2)

omit [Arith R2] in
/-- Since the common period is the gcd of the two periods, the conversion to
the common type involves no division ([time.traits.specializations]/1 note). -/
theorem toCD_rep (c : CommonRep R1 R2) (lhs : Duration R1 P1) (P2 : Ratio) :
    (toCD c lhs P2).rep =
      c.arith.div (c.arith.mul (c.toCR1 lhs.rep) (c.arith.ofInt (P1.div (P1.gcd P2)).num))
        (c.arith.ofInt (P1.div (P1.gcd P2)).den) := by
  rw [toCD, Duration.cast_rep]
  rfl

/-- Converting to the common type of a duration with itself leaves the count
unchanged (the conversion factor is `ratio<1>`). -/
theorem toCD_self (R : Type) [Arith R] (d : Duration R P) (hP : P.IsPeriod) :
    (toCD (CommonRep.refl R) d P).rep = d.rep := by
  rw [toCD, Duration.cast_rep, Duration.period_gcd_self hP, Ratio.div_self P hP]
  simp [Arith.mul_one, Arith.div_one, Ratio.one]
  rfl

/-- [time.duration.nonmember]/2, /3: `operator+` returns
`CD(CD(lhs).count() + CD(rhs).count())`. -/
def Duration.add' (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) :
    commonDurationType c P1 P2 :=
  ⟨c.arith.add (toCD c lhs P2).rep (toCD' c rhs P1).rep⟩

theorem Duration.add'_count (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) :
    (Duration.add' c lhs rhs).rep =
      c.arith.add (toCD c lhs P2).rep (toCD' c rhs P1).rep := rfl

/-- [time.duration.nonmember]/4, /5: `operator-` returns
`CD(CD(lhs).count() - CD(rhs).count())`. -/
def Duration.sub' (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) :
    commonDurationType c P1 P2 :=
  ⟨c.arith.sub (toCD c lhs P2).rep (toCD' c rhs P1).rep⟩

theorem Duration.sub'_count (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) :
    (Duration.sub' c lhs rhs).rep =
      c.arith.sub (toCD c lhs P2).rep (toCD' c rhs P1).rep := rfl

/-- [time.duration.nonmember]/7 (and /9, /11, /18): the `Constraints` that
`is_convertible_v<const Rep2&, common_type_t<Rep1, Rep2>>` is `true`. -/
def repConvertibleConstraint (tr : TypeTraits T) (_rep rep2 cr : T) : Prop :=
  tr.isConvertible rep2 cr = true

/-- [time.duration.nonmember]/11, /18: the second `Constraints` that `Rep2`
is not a specialization of `duration`. -/
def repNotDurationConstraint (tr : TypeTraits T) (rep2 : T) : Prop :=
  tr.isDuration rep2 = false

/-- [time.duration.nonmember]/6, /8: `operator*(d, s)` returns
`CD(CD(d).count() * s)`, a `duration<common_type_t<Rep1, Rep2>, Period>`. -/
def Duration.mulRep (c : CommonRep R1 R2) (d : Duration R1 P) (s : R2) : Duration c.CR P :=
  ⟨c.arith.mul (c.toCR1 d.rep) (c.toCR2 s)⟩

/-- [time.duration.nonmember]/9: `operator*(s, d)` returns `d * s`. -/
def Duration.mulRep' (c : CommonRep R1 R2) (s : R1) (d : Duration R2 P) : Duration c.CR P :=
  ⟨c.arith.mul (c.toCR2 d.rep) (c.toCR1 s)⟩

omit [Arith R1] [Arith R2] in
theorem Duration.mulRep_comm (c : CommonRep R1 R2) (d : Duration R2 P) (s : R1) :
    Duration.mulRep' c s d = Duration.mulRep (c.symm) d s := rfl

/-- [time.duration.nonmember]/12: `operator/(d, s)` returns
`CD(CD(d).count() / s)`. -/
def Duration.divRep (c : CommonRep R1 R2) (d : Duration R1 P) (s : R2) : Duration c.CR P :=
  ⟨c.arith.div (c.toCR1 d.rep) (c.toCR2 s)⟩

/-- [time.duration.nonmember]/15, /16: `operator/(lhs, rhs)` returns
`CD(lhs).count() / CD(rhs).count()`, of type `common_type_t<Rep1, Rep2>`. -/
def Duration.divDur (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) :
    c.CR :=
  c.arith.div (toCD c lhs P2).rep (toCD' c rhs P1).rep

/-- [time.duration.nonmember]/19: `operator%(d, s)` returns
`CD(CD(d).count() % s)`. -/
def Duration.modRep (c : CommonRep R1 R2) (d : Duration R1 P) (s : R2) : Duration c.CR P :=
  ⟨c.arith.mod (c.toCR1 d.rep) (c.toCR2 s)⟩

/-- [time.duration.nonmember]/21: `operator%(lhs, rhs)` returns
`CD(CD(lhs).count() % CD(rhs).count())`. -/
def Duration.modDur (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) :
    commonDurationType c P1 P2 :=
  ⟨c.arith.mod (toCD c lhs P2).rep (toCD' c rhs P1).rep⟩

/-- With representation `int`, `x / 0` and `x % 0` for durations are undefined
behaviour ([expr.mul]/4): the result is not constrained. -/
def divModZeroBehavior : BehaviorClass := .undefined

/-! ## [time.duration.comparisons] Comparisons -/

/-- [time.duration.comparisons]/3: `operator==` returns
`CT(lhs).count() == CT(rhs).count()`. -/
def Duration.eq' (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) : Prop :=
  (toCD c lhs P2).rep = (toCD' c rhs P1).rep

/-- [time.duration.comparisons]/5: `operator<` returns
`CT(lhs).count() < CT(rhs).count()`. -/
def Duration.lt' (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) : Prop :=
  c.arith.lt (toCD c lhs P2).rep (toCD' c rhs P1).rep

instance (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) :
    Decidable (Duration.lt' c lhs rhs) := c.arith.ltDec _ _

/-- [time.duration.comparisons]/7: `operator>` returns `rhs < lhs`. -/
def Duration.gt' (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) : Prop :=
  Duration.lt' c.symm rhs lhs

theorem Duration.gt_iff (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) :
    Duration.gt' c lhs rhs ↔ Duration.lt' c.symm rhs lhs := Iff.rfl

/-- [time.duration.comparisons]/9: `operator<=` returns `!(rhs < lhs)`. -/
def Duration.le' (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) : Prop :=
  ¬Duration.lt' c.symm rhs lhs

/-- [time.duration.comparisons]/11: `operator>=` returns `!(lhs < rhs)`. -/
def Duration.ge' (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) : Prop :=
  ¬Duration.lt' c lhs rhs

instance (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) :
    Decidable (Duration.le' c lhs rhs) := by unfold Duration.le'; infer_instance
instance (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) :
    Decidable (Duration.ge' c lhs rhs) := by unfold Duration.ge'; infer_instance

/-- `three_way_comparable<CT::rep>` ([cmp.concept]): a three-way comparison
operator whose results are consistent with `==` and `<`. -/
class ThreeWay (R : Type) [Arith R] where
  /-- `a <=> b`. -/
  compare : R → R → Ordering
  /-- `a <=> b` is `.lt` exactly when `a < b`. -/
  compare_lt_iff (a b : R) : compare a b = Ordering.lt ↔ Arith.lt a b
  /-- `a <=> b` is `.eq` exactly when `a == b`. -/
  compare_eq_iff (a b : R) : compare a b = Ordering.eq ↔ a = b

instance : ThreeWay Int where
  compare a b := if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt
  compare_lt_iff a b := by
    split
    · next h => exact ⟨fun _ => h, fun _ => rfl⟩
    · next h =>
      split
      · next heq =>
        have : ¬a < b := by omega
        exact ⟨fun hc => absurd hc (by simp), fun hc => absurd hc this⟩
      · next hne =>
        exact ⟨fun hc => absurd hc (by simp), fun hc => absurd hc h⟩
  compare_eq_iff a b := by
    split
    · next h =>
      exact ⟨fun hc => absurd hc (by simp), fun he => absurd (he ▸ h) (Int.lt_irrefl b)⟩
    · split
      · next heq => exact ⟨fun _ => heq, fun _ => rfl⟩
      · next hne =>
        exact ⟨fun hc => absurd hc (by simp), fun he => absurd he hne⟩

/-- [time.duration.comparisons]/12, /13: `operator<=>` requires
`three_way_comparable<typename CT::rep>` and returns
`CT(lhs).count() <=> CT(rhs).count()`. -/
def Duration.compare' (c : CommonRep R1 R2) [ThreeWay c.CR] (lhs : Duration R1 P1)
    (rhs : Duration R2 P2) : Ordering :=
  ThreeWay.compare (toCD c lhs P2).rep (toCD' c rhs P1).rep

theorem Duration.compare'_lt_iff (c : CommonRep R1 R2) [ThreeWay c.CR] (lhs : Duration R1 P1)
    (rhs : Duration R2 P2) :
    Duration.compare' c lhs rhs = Ordering.lt ↔ Duration.lt' c lhs rhs :=
  ThreeWay.compare_lt_iff _ _

theorem Duration.compare'_eq_iff (c : CommonRep R1 R2) [ThreeWay c.CR] (lhs : Duration R1 P1)
    (rhs : Duration R2 P2) :
    Duration.compare' c lhs rhs = Ordering.eq ↔ Duration.eq' c lhs rhs :=
  ThreeWay.compare_eq_iff _ _

/-- `operator<` is irreflexive and `operator<=` is its negation the other way
round; the four relational operators are consistent. -/
theorem Duration.le'_iff (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2) :
    Duration.le' c lhs rhs ↔ ¬Duration.lt' c.symm rhs lhs := Iff.rfl

/-- `x <= y` and `y < x` are exclusive. -/
theorem Duration.le'_not_lt (c : CommonRep R1 R2) (lhs : Duration R1 P1) (rhs : Duration R2 P2)
    (h : Duration.le' c lhs rhs) : ¬Duration.lt' c.symm rhs lhs := h

/-- `!(x < y)` and `!(y < x)` together give `x <= y` and `y <= x`: the
relational operators are consistent. -/
theorem Duration.le'_and_le'_of_not_lt (c : CommonRep R1 R2) (lhs : Duration R1 P1)
    (rhs : Duration R2 P2) (h1 : ¬Duration.lt' c lhs rhs)
    (h2 : ¬Duration.lt' c.symm rhs lhs) :
    Duration.le' c lhs rhs ∧ Duration.le' c.symm rhs lhs :=
  ⟨h2, h1⟩

/-- Comparison of durations with representation `int` and equal periods agrees
with comparison of counts: `CT(lhs).count()` is `lhs.count()` in that case. -/
theorem Duration.lt'_same_period (x y : Duration Int P) (hP : P.IsPeriod) :
    Duration.lt' (CommonRep.refl Int) x y ↔ Duration.ltI x y := by
  unfold Duration.lt' Duration.ltI
  have hx : (toCD (CommonRep.refl Int) x P).rep = x.rep := toCD_self Int x hP
  have hy : (toCD' (CommonRep.refl Int) y P).rep = y.rep := toCD_self Int y hP
  rw [hx, hy, Int.mul_assoc, Int.mul_assoc]
  exact (Int.mul_lt_mul_right (Int.mul_pos hP.2 hP.1.1)).symm

/-! ## [time.duration.literals] Suffixes for duration literals -/

/-- The suffixes of [time.duration.literals]/1. -/
inductive DurationSuffix where
  /-- `h`: `hours`, `ratio<3600>`. -/
  | h
  /-- `min`: `minutes`, `ratio<60>`. -/
  | min
  /-- `s`: `seconds`, `ratio<1>`. -/
  | s
  /-- `ms`: `milliseconds`, `milli`. -/
  | ms
  /-- `us`: `microseconds`, `micro`. -/
  | us
  /-- `ns`: `nanoseconds`, `nano`. -/
  | ns
  deriving DecidableEq, Repr

/-- The tick period denoted by each suffix. -/
def DurationSuffix.period : DurationSuffix → Ratio
  | .h => Ratio.hour
  | .min => Ratio.minute
  | .s => Ratio.one
  | .ms => Ratio.milli
  | .us => Ratio.micro
  | .ns => Ratio.nano

theorem DurationSuffix.period_pos (suf : DurationSuffix) : suf.period.IsPeriod := by
  cases suf with
  | h => exact ⟨⟨Int.zero_lt_one, by decide⟩, by decide⟩
  | min => exact ⟨⟨Int.zero_lt_one, by decide⟩, by decide⟩
  | s => exact Ratio.siPrefix_pos 0
  | ms => exact Ratio.milli_IsPeriod
  | us => exact Ratio.micro_IsPeriod
  | ns => exact Ratio.nano_IsPeriod

/-- [time.duration.literals]/3: applying a suffix to an integer literal whose
`duration` value cannot be represented in the result type because of overflow
makes the program ill-formed. -/
def integerLiteralConformance (L : NumericLimits Int) (n : Nat) : Conformance :=
  if (n : Int) ≤ L.max then Conformance.wellFormed else Conformance.illFormed

/-- The value of an integer duration literal with the given count and period. -/
def intLiteral (P : Ratio) (n : Nat) : Duration Int P := ⟨n⟩

/-- A floating-point duration literal has an unspecified floating-point
representation ([time.duration.literals]/2). -/
def floatingLiteral (P : Ratio) (x : Fundamental) : Duration Fundamental P := ⟨x⟩

theorem floatingLiteral_behavior : BehaviorClass.unspecified = BehaviorClass.unspecified := rfl

/-- [time.duration.literals]/4 example: `24h` is one day. -/
theorem lit_24h : intLiteral hour 24 = ⟨24⟩ := rfl

/-- [time.duration.literals]/4 example: `45min` is `minutes(45)`. -/
theorem lit_45min : intLiteral minute 45 = ⟨45⟩ := rfl

/-- [time.duration.literals]/4 example: `0.5h` is a duration with an
unspecified floating-point representation and period `ratio<3600>`. -/
theorem lit_halfhour_count : (floatingLiteral hour .double).rep = Fundamental.double := rfl

/-- [time.duration.literals]/5: `operator""h` applied to an integer literal
returns a `chrono::hours` value: the count is the literal and the period is
`ratio<3600, 1>`. -/
theorem hoursLiteral_spec (n : Nat) : (intLiteral Ratio.hour n).rep = n := rfl

/-- [time.duration.literals]/5–10 `Returns`: for every suffix `suf`,
`operator""suf(n)` is a duration literal representing `n` ticks of the
suffix's period, i.e. `n` hours, minutes, seconds, milliseconds,
microseconds or nanoseconds respectively. -/
def suffixLiteral (suf : DurationSuffix) (n : Nat) : Duration Int suf.period := ⟨n⟩

theorem suffixLiteral_spec (suf : DurationSuffix) (n : Nat) : (suffixLiteral suf n).rep = n := rfl

/-- `24h` is `hours(24)`, `45min` is `minutes(45)`, `1s` is `seconds(1)`. -/
theorem suffixLiteral_hours (n : Nat) : suffixLiteral .h n = intLiteral Ratio.hour n := rfl
theorem suffixLiteral_minutes (n : Nat) : suffixLiteral .min n = intLiteral Ratio.minute n := rfl
theorem suffixLiteral_seconds (n : Nat) : suffixLiteral .s n = intLiteral Ratio.one n := rfl
theorem suffixLiteral_milliseconds (n : Nat) :
    suffixLiteral .ms n = intLiteral Ratio.milli n := rfl
theorem suffixLiteral_microseconds (n : Nat) :
    suffixLiteral .us n = intLiteral Ratio.micro n := rfl
theorem suffixLiteral_nanoseconds (n : Nat) :
    suffixLiteral .ns n = intLiteral Ratio.nano n := rfl

/-- [time.duration.literals]/1: the six suffixes denote `hours`, `minutes`,
`seconds`, `milliseconds`, `microseconds` and `nanoseconds`, i.e. the
convenience typedefs with the same periods. -/
theorem suffixLiteral_types :
    (DurationSuffix.period DurationSuffix.h = Ratio.hour) ∧ (DurationSuffix.period DurationSuffix.min = Ratio.minute) ∧
      (DurationSuffix.period DurationSuffix.s = Ratio.one) ∧ (DurationSuffix.period DurationSuffix.ms = Ratio.milli) ∧
      (DurationSuffix.period DurationSuffix.us = Ratio.micro) ∧ (DurationSuffix.period DurationSuffix.ns = Ratio.nano) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- [time.duration.literals]/5 note: the suffix `s` is also used for
`basic_string`, but there is no conflict since duration suffixes apply to
number literals and string suffixes to character array literals. -/
inductive LiteralKind where
  /-- An integer or floating-point literal. -/
  | numeric
  /-- A character array literal. -/
  | string
  deriving DecidableEq

/-- Which literals a suffix may apply to. -/
def suffixApplies (k : LiteralKind) : Bool :=
  match k with
  | LiteralKind.numeric => true
  | LiteralKind.string => false

theorem suffixApplies_string : suffixApplies LiteralKind.string = false := rfl

/-! ## [time.duration.alg] Algorithms -/

/-- [time.duration.alg]/2: `abs(d)` requires `numeric_limits<Rep>::is_signed`
to be `true`. -/
def absConstraint (L : NumericLimits R) : Prop := L.isSigned = true

/-- [time.duration.alg]/3: if `d >= d.zero()`, return `d`, otherwise `-d`. -/
def Duration.abs' (DV : DurationValues R) (d : Duration R P) : Duration R P :=
  if Arith.le R (Duration.zero DV : Duration R P).rep d.rep then d else ⟨Arith.neg d.rep⟩

/-- `abs` is never negative and `abs(d) = d` for nonnegative `d`. -/
theorem Duration.abs'_nonneg (DV : DurationValues R) (hzero : DV.zero = Arith.ofInt 0)
    (d : Duration R P) :
    Arith.le R (Duration.zero DV : Duration R P).rep (Duration.abs' DV d).rep := by
  unfold Duration.abs'
  simp only [Duration.zero, hzero]
  split
  · next h => exact h
  · next h =>
    have hlt : Arith.lt d.rep (Arith.ofInt 0) := Classical.byContradiction h
    exact fun hneg => absurd ((Arith.neg_lt_zero d.rep).mp hneg) (Arith.lt_asymm hlt)

/-- `abs(d) = d` when `d` is not negative, and `-d` otherwise. -/
theorem Duration.abs'_of_nonneg (DV : DurationValues R) (d : Duration R P)
    (h : Arith.le R (Duration.zero DV : Duration R P).rep d.rep) : Duration.abs' DV d = d := by
  unfold Duration.abs'
  simp only [h, ite_true]

theorem Duration.abs'_of_neg (DV : DurationValues R) (d : Duration R P)
    (h : Arith.lt d.rep (Duration.zero DV : Duration R P).rep) :
    Duration.abs' DV d = ⟨Arith.neg d.rep⟩ := by
  unfold Duration.abs'
  simp only [Arith.not_le_of_lt h, ite_false]

/-! ## [time.duration.io] I/O -/

/-- [time.duration.io]/1: the unit suffix selected by `Period::type`. -/
def unitSuffix (P : Ratio) : String :=
  if P = Ratio.atto then "as"
  else if P = Ratio.femto then "fs"
  else if P = Ratio.pico then "ps"
  else if P = Ratio.nano then "ns"
  else if P = Ratio.micro then "us"  -- implementation-defined: "µs" or "us"
  else if P = Ratio.milli then "ms"
  else if P = Ratio.centi then "cs"
  else if P = Ratio.deci then "ds"
  else if P = Ratio.one then "s"
  else if P = Ratio.deca then "das"
  else if P = Ratio.hecto then "hs"
  else if P = Ratio.kilo then "ks"
  else if P = Ratio.mega then "Ms"
  else if P = Ratio.giga then "Gs"
  else if P = Ratio.tera then "Ts"
  else if P = Ratio.peta then "Ps"
  else if P = Ratio.exa then "Es"
  else if P = Ratio.minute then "min"
  else if P = Ratio.hour then "h"
  else if P = Ratio.day then "d"
  else if P.den = 1 then "[" ++ toString P.num ++ "]s"
  else "[" ++ toString P.num ++ "/" ++ toString P.den ++ "]s"

/-- The choice between `"µs"` and `"us"` for `micro` is
implementation-defined. -/
def microSuffixIsImplementationDefined : BehaviorClass := .implementationDefined

/-- The stream state an insertion depends on: flags, locale and precision. -/
structure OStreamState where
  /-- `os.flags()`. -/
  flags : Nat
  /-- `os.getloc()`. -/
  locale : Nat
  /-- `os.precision()`. -/
  precision : Nat
  /-- The characters inserted so far. -/
  str : String

/-- [time.duration.io]/1: `operator<<` inserts `d.count()` followed by the
unit suffix, formatted with the stream's flags, locale and precision. -/
def insertDuration (os : OStreamState) (countText : String) (P : Ratio) : OStreamState :=
  { os with str := os.str ++ countText ++ unitSuffix P }

/-- [time.duration.io]/2: `operator<<` returns `os`. -/
theorem insertDuration_returns_os (os : OStreamState) (countText : String) (P : Ratio) :
    (insertDuration os countText P).flags = os.flags ∧
      (insertDuration os countText P).locale = os.locale ∧
      (insertDuration os countText P).precision = os.precision := ⟨rfl, rfl, rfl⟩

/-- [time.duration.io]/3: `from_stream` attempts to parse `is` into `d`
according to `fmt`; on failure `is.setstate(failbit)` is called and `d` is
not modified. -/
structure ParseOutcome (α : Type) where
  /-- Whether a valid duration was decoded. -/
  ok : Bool
  /-- The decoded value (unchanged when `ok` is `false`). -/
  value : α
  /-- `*abbrev` when `%Z` was parsed. -/
  abbrevO : Option String
  /-- `*offset` when `%z` was parsed. -/
  offset : Option Int

/-- Result of a failed parse: `d` is not modified and `failbit` is set. -/
def parseFailure (d : Duration R P) : ParseOutcome (Duration R P) :=
  ⟨false, d, none, none⟩

omit [Arith R] in
theorem parseFailure_value_unchanged (d : Duration R P) : (parseFailure d).value = d := rfl

/-- The state of a `basic_istream` that `from_stream` observes: the remaining
input and the `failbit`. -/
structure IStreamState where
  /-- The remaining input. -/
  input : String
  /-- Whether `failbit` is set. -/
  failbit : Bool

/-- The decoder of [time.parse]: given the format `fmt` and the remaining
input, it either decodes a duration (together with the `%Z` abbreviation and
the `%z` offset if any) or fails. -/
structure StreamDecoder (R : Type) (P : Ratio) where
  /-- Attempt to decode. -/
  decode : String → String → Option (Duration R P × Option String × Option Int)

variable {R : Type} [Arith R] {P : Ratio}

/-- [time.duration.io]/3 `Effects`: `from_stream` decodes `is` into `d` using
`fmt`; on failure `is.setstate(ios_base::failbit)` is called and `d` is not
modified. -/
def fromStream (dec : StreamDecoder R P) (is : IStreamState) (fmt : String)
    (d : Duration R P) : IStreamState × ParseOutcome (Duration R P) :=
  match dec.decode fmt is.input with
  | some (v, ab, off) => (is, ⟨true, v, ab, off⟩)
  | none => ({ is with failbit := true }, parseFailure d)

omit [Arith R] in
/-- A failed parse sets `failbit` and leaves `d` unmodified. -/
theorem fromStream_fail (dec : StreamDecoder R P) (is : IStreamState) (fmt : String)
    (d : Duration R P) (h : dec.decode fmt is.input = none) :
    fromStream dec is fmt d = ({ is with failbit := true }, parseFailure d) := by
  simp only [fromStream, h]

omit [Arith R] in
/-- A successful parse leaves the stream state (other than consumption of the
input) as it is and yields the decoded duration. -/
theorem fromStream_ok (dec : StreamDecoder R P) (is : IStreamState) (fmt : String)
    (d : Duration R P) (v : Duration R P) (ab : Option String) (off : Option Int)
    (h : dec.decode fmt is.input = some (v, ab, off)) :
    fromStream dec is fmt d = (is, ⟨true, v, ab, off⟩) := by
  simp only [fromStream, h]

omit [Arith R] in
/-- [time.duration.io]/3: a decoder that never succeeds makes every call fail. -/
def StreamDecoder.alwaysFail (R : Type) (P : Ratio) : StreamDecoder R P where
  decode _ _ := none

omit [Arith R] in
/-- [time.duration.io]/3: a decoder that never succeeds makes every call fail. -/
theorem fromStream_alwaysFail (is : IStreamState) (fmt : String) (d : Duration R P) :
    fromStream (StreamDecoder.alwaysFail R P) is fmt d =
      ({ is with failbit := true }, parseFailure d) :=
  fromStream_fail _ is fmt d rfl

end CppStd.Time.Part01
