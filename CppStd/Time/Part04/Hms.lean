import CppStd.Time.Part04.Cal
import CppStd.Time.Part04.Support

/-!
# [time.hms] Class template `hh_mm_ss`
-/

namespace CppStd.Time.Part04

/-! ## A model of `chrono::duration` with an integral representation

`Duration` models `duration<Rep, period>` for an integral `Rep`: the value
`count * num / den` seconds, with `num`/`den` the `period` (a `ratio`).
`treat_as_floating_point_v<rep>` is `false` for this model; the
floating-point case of the specification is handled by parameterising the
constructor on that flag. -/

/- `duration<int, ratio<num, den>>`: `count` ticks of `num/den` seconds. -/
structure Duration where
  /-- `count()` -/
  count : Int
  /-- `period::num` -/
  num : Nat
  /-- `period::den` -/
  den : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Duration

instance : Zero Duration := ⟨⟨0, 1, 1⟩⟩

/-- `Duration::zero()`. -/
def zero : Duration := ⟨0, 1, 1⟩

@[simp] theorem zero_count : zero.count = 0 := rfl

theorem den_pos (d : Duration) (h : 0 < d.den) : 0 < (d.den : Int) := by omega
theorem num_pos (d : Duration) (h : 0 < d.num) : 0 < (d.num : Int) := by omega

/-- `duration_cast<To>(d)`: the value in ticks of `to`, truncated toward
zero (the behaviour for integral representations). -/
def castTo (to : Duration) (d : Duration) : Duration :=
  ⟨d.count * d.num * to.den / (d.den * to.num), to.num, to.den⟩

/-- The exact difference `x - y` (the common type of two durations). -/
def sub (x y : Duration) : Duration :=
  ⟨x.count * x.num * y.den - y.count * y.num * x.den, 1, x.den * y.den⟩

/-- The exact sum `x + y` (the common type of two durations). -/
def add (x y : Duration) : Duration :=
  ⟨x.count * x.num * y.den + y.count * y.num * x.den, 1, x.den * y.den⟩

/-- `-d`. -/
def neg (d : Duration) : Duration := ⟨-d.count, d.num, d.den⟩

/-- `d1 < d2` as durations. -/
def lt (d1 d2 : Duration) : Bool :=
  decide (d1.count * d1.num * d2.den < d2.count * d2.num * d1.den)

/-- The remainder `x - duration_cast<To>(x)`: what is left after truncating
`x` to the coarser unit `to`. -/
def remainder (x to : Duration) : Duration := sub x (castTo to x)

/-- The value in seconds, as a pair `(numerator, denominator)`. -/
def value (d : Duration) : Int × Nat := (d.count * d.num, d.den)

theorem lt_zero_iff (d : Duration) : lt d zero = true ↔ d.count * d.num < 0 := by
  simp [lt, zero, Int.mul_one]

/-- The truncation remainder is a modulus: its count is `A % D` for
`A = count * num * To::den` and `D = den * To::num`. -/
theorem remainder_castTo (x to : Duration) :
    remainder x to = ⟨x.count * x.num * to.den % (x.den * to.num), 1, x.den * to.den⟩ := by
  simp only [remainder, sub, castTo]
  have e : x.count * (x.num : Int) * (to.den : Int) / ((x.den : Int) * (to.num : Int)) * (to.num : Int) * (x.den : Int)
      = x.count * (x.num : Int) * (to.den : Int) / ((x.den : Int) * (to.num : Int)) *
        ((x.den : Int) * (to.num : Int)) := by
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  rw [e, Duration.mk.injEq]
  refine ⟨?_, rfl, rfl⟩
  have h := Int.ediv_mul_add_emod (x.count * (x.num : Int) * (to.den : Int)) ((x.den : Int) * (to.num : Int))
  rw [Int.sub_eq_iff_eq_add]
  exact (Int.add_comm _ _ ▸ h.symm)

/-- `duration_cast` of a non-negative duration is non-negative. -/
theorem castTo_nonneg {x : Duration} (hx : 0 ≤ x.count * x.num) (hd : 0 < x.den) (to : Duration)
    (ht : 0 < to.num) : 0 ≤ (castTo to x).count := by
  simp only [castTo]
  exact Int.ediv_nonneg (Int.mul_nonneg hx (Int.natCast_nonneg _))
    (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

/-- The truncation remainder of any duration is non-negative. -/
theorem remainder_nonneg (x : Duration) (hd : 0 < x.den) (to : Duration) (ht : 0 < to.num) :
    0 ≤ (remainder x to).count := by
  rw [remainder_castTo]
  have hd' : (x.den : Int) ≠ 0 := by omega
  have ht' : (to.num : Int) ≠ 0 := by omega
  exact Int.emod_nonneg _ (Int.mul_ne_zero hd' ht')

end Duration

/-! ## [time.hms.overview] Overview -/

/-- `chrono::hours` as a `Duration`. -/
def hoursDuration : Duration := ⟨0, 3600, 1⟩

/-- `chrono::minutes` as a `Duration`. -/
def minutesDuration : Duration := ⟨0, 60, 1⟩

/-- `chrono::seconds` as a `Duration`. -/
def secondsDuration : Duration := ⟨0, 1, 1⟩

/-- `ABS_D` of the constructor ([time.hms.members]/4): `-d` if `is-neg`,
otherwise `d`. -/
def absD (d : Duration) : Duration := if d.lt Duration.zero then d.neg else d

/-- [time.hms.overview]/1: `hh_mm_ss` splits a duration into a multi-field
time structure hours:minutes:seconds and possibly subseconds, where
subseconds is a duration unit based on a non-positive power of 10. The
exposition-only members are `is-neg`, `h_`, `m_`, `s_` and `ss_`. -/
structure Hms where
  /-- `is-neg` -/
  isNeg : Bool
  /-- `h_` -/
  h : Duration
  /-- `m_` -/
  m : Duration
  /-- `s_` -/
  s : Duration
  /-- `ss_` -/
  ss : Duration
  deriving Repr, DecidableEq, Inhabited

/-- The template argument of `hh_mm_ss`: either a `duration` specialization
(modelled by `Duration`) or some other type. -/
inductive DurationArg where
  /-- a specialization of `chrono::duration` -/
  | dur : Duration → DurationArg
  /-- any other type -/
  | other : DurationArg
  deriving Repr, DecidableEq

/-- [time.hms.overview]/2: if `Duration` is not a specialization of
`duration`, the program is ill-formed. -/
def illFormed (arg : DurationArg) : Prop :=
  match arg with
  | .other => True
  | .dur _ => False

theorem illFormed_iff (arg : DurationArg) : illFormed arg ↔ arg = .other := by
  cases arg <;> simp [illFormed]

/-- A well-formed template argument is a `duration` specialization. -/
theorem wellFormed_dur (arg : DurationArg) (h : ¬ illFormed arg) : ∃ d, arg = .dur d := by
  cases arg with
  | dur d => exact ⟨d, rfl⟩
  | other => exact absurd trivial h


namespace Hms

/-- [time.hms.members]/1: `fractional_width` is the number of fractional
decimal digits represented by `precision`: the smallest integer in
`[0, 18]` such that `precision` will exactly represent all values of
`Duration`, i.e. such that `10^fractional_width` is a multiple of the
(positive) denominator of the period; if no such value exists, 6. -/
def fractionalWidth (d : Duration) : Nat :=
  let den := d.den / Nat.gcd d.num d.den
  match (List.range 19).find? (fun w => 10 ^ w % den = 0) with
  | some w => w
  | none => 6

/- [time.hms.width]: the `fractional_width` of the listed durations. -/
#guard fractionalWidth hoursDuration = 0
#guard fractionalWidth minutesDuration = 0
#guard fractionalWidth secondsDuration = 0
#guard fractionalWidth ⟨0, 1, 1000⟩ = 3
#guard fractionalWidth ⟨0, 1, 1000000⟩ = 6
#guard fractionalWidth ⟨0, 1, 1000000000⟩ = 9
#guard fractionalWidth ⟨0, 1, 2⟩ = 1
#guard fractionalWidth ⟨0, 1, 3⟩ = 6
#guard fractionalWidth ⟨0, 1, 4⟩ = 2
#guard fractionalWidth ⟨0, 1, 5⟩ = 1
#guard fractionalWidth ⟨0, 1, 6⟩ = 6
#guard fractionalWidth ⟨0, 1, 7⟩ = 6
#guard fractionalWidth ⟨0, 1, 8⟩ = 3
#guard fractionalWidth ⟨0, 1, 9⟩ = 6
#guard fractionalWidth ⟨0, 1, 10⟩ = 1
#guard fractionalWidth ⟨0, 756, 625⟩ = 4

/-- [time.hms.members]/2: `precision` is
`duration<common_type_t<Duration::rep, seconds::rep>, ratio<1, 10^fractional_width>>`. -/
def precision (d : Duration) : Duration := ⟨0, 1, 10 ^ fractionalWidth d⟩

/-- The formatted fractional second output of `Duration{1}`: the
`fractional_width` digits of the fractional part of `num/den`, i.e. of
`10^fractional_width * num / den` modulo `10^fractional_width`
([time.hms.width]). -/
def fractionalOutput (d : Duration) : String :=
  let w := fractionalWidth d
  let digits := ToString.toString ((10 ^ w * d.num / d.den) % 10 ^ w)
  let pad := String.ofList (List.replicate (w - digits.length) '0')
  if w = 0 then "" else "0." ++ pad ++ digits

#guard fractionalOutput ⟨0, 1, 1000⟩ = "0.001"
#guard fractionalOutput ⟨0, 1, 1000000⟩ = "0.000001"
#guard fractionalOutput ⟨0, 1, 1000000000⟩ = "0.000000001"
#guard fractionalOutput ⟨0, 1, 2⟩ = "0.5"
#guard fractionalOutput ⟨0, 1, 3⟩ = "0.333333"
#guard fractionalOutput ⟨0, 1, 4⟩ = "0.25"
#guard fractionalOutput ⟨0, 1, 5⟩ = "0.2"
#guard fractionalOutput ⟨0, 1, 6⟩ = "0.166666"
#guard fractionalOutput ⟨0, 1, 7⟩ = "0.142857"
#guard fractionalOutput ⟨0, 1, 8⟩ = "0.125"
#guard fractionalOutput ⟨0, 1, 9⟩ = "0.111111"
#guard fractionalOutput ⟨0, 1, 10⟩ = "0.1"
#guard fractionalOutput ⟨0, 756, 625⟩ = "0.2096"
#guard fractionalOutput hoursDuration = ""

/- The Effects of the constructor `constexpr explicit hh_mm_ss(Duration d)`
([time.hms.members]/4), parameterised on `floating =
treat_as_floating_point_v<precision::rep>`: `is-neg` is `d < Duration::zero()`;
`h_` is `duration_cast<chrono::hours>(ABS_D)`; `m_` is
`duration_cast<chrono::minutes>(ABS_D - hours())`; `s_` is
`duration_cast<chrono::seconds>(ABS_D - hours() - minutes())`; and `ss_` is
`ABS_D - hours() - minutes() - seconds()` when `floating` is `true`,
otherwise `duration_cast<precision>(ABS_D - hours() - minutes() - seconds())`. -/
def make (floating : Bool) (d : Duration) : Hms :=
  ⟨d.lt Duration.zero,
    Duration.castTo hoursDuration (absD d),
    Duration.castTo minutesDuration (Duration.remainder (absD d) hoursDuration),
    Duration.castTo secondsDuration
      (Duration.remainder (Duration.remainder (absD d) hoursDuration) minutesDuration),
    if floating then
      Duration.remainder
        (Duration.remainder (Duration.remainder (absD d) hoursDuration) minutesDuration) secondsDuration
    else
      Duration.castTo (precision d)
        (Duration.remainder
          (Duration.remainder (Duration.remainder (absD d) hoursDuration) minutesDuration) secondsDuration)⟩

/-- The constructor for an integral representation. -/
def makeIntegral (d : Duration) : Hms := make false d

@[simp] theorem makeIntegral_eq (d : Duration) : makeIntegral d = make false d := rfl

/-- [time.hms.overview]/2: `hh_mm_ss<Duration>` is defined only for a
well-formed template argument; the members below are given for `Duration`. -/
def makeOf (arg : DurationArg) (h : ¬ illFormed arg) : Hms :=
  match arg, h with
  | .dur d, _ => make false d
  | .other, h => absurd trivial h

@[simp] theorem makeOf_dur (d : Duration) (h : ¬ illFormed (.dur d)) : makeOf (.dur d) h = make false d := rfl

/-- [time.hms.members]/3 `constexpr hh_mm_ss() noexcept : hh_mm_ss{Duration::zero()}`:
the default constructor constructs from a zero duration. -/
def ofZero : Hms := make false Duration.zero

@[simp] theorem ofZero_eq : ofZero = make false Duration.zero := rfl

/-- [time.hms.members]/5 `is_negative() const noexcept`: Returns `is-neg`. -/
def isNegative (x : Hms) : Bool := x.isNeg

/-- [time.hms.members]/6 `hours() const noexcept`: Returns `h_`. -/
def hours (x : Hms) : Duration := x.h

/-- [time.hms.members]/7 `minutes() const noexcept`: Returns `m_`. -/
def minutes (x : Hms) : Duration := x.m

/-- [time.hms.members]/8 `seconds() const noexcept`: Returns `s_`. -/
def seconds (x : Hms) : Duration := x.s

/-- [time.hms.members]/9 `subseconds() const noexcept`: Returns `ss_`. -/
def subseconds (x : Hms) : Duration := x.ss

/-- [time.hms.members]/11 `to_duration() const noexcept`: Returns
`-(h_ + m_ + s_ + ss_)` if `is-neg`, otherwise `h_ + m_ + s_ + ss_`. -/
def toDuration (x : Hms) : Duration :=
  let sum := ((x.h.add x.m).add x.s).add x.ss
  if x.isNeg then sum.neg else sum

/-- [time.hms.members]/10 `explicit operator precision() const noexcept`:
Returns `to_duration()`. -/
def toPrecision (x : Hms) : Duration := x.toDuration

@[simp] theorem toPrecision_eq (x : Hms) : x.toPrecision = x.toDuration := rfl

/-- [time.hms.overview]/1: `is_negative()` returns `true` when the input
duration is negative. -/
theorem make_isNegative (floating : Bool) (d : Duration) :
    (make floating d).isNegative = d.lt Duration.zero := rfl

/-- `ABS_D` is never negative. -/
theorem absD_nonneg (d : Duration) (hn : 0 < d.num) : 0 ≤ (absD d).count * (absD d).num := by
  simp only [absD]
  split
  · next h =>
    have h' : d.count * (d.num : Int) < 0 := (Duration.lt_zero_iff d).mp h
    simp only [Duration.neg, Int.neg_mul]
    omega
  · next h =>
    have h' : ¬ d.count * (d.num : Int) < 0 := fun hlt => h ((Duration.lt_zero_iff d).mpr hlt)
    omega

/-- `ABS_D` has the same period as `d`. -/
theorem absD_den (d : Duration) : (absD d).den = d.den := by
  simp only [absD]
  split <;> rfl

theorem absD_num (d : Duration) : (absD d).num = d.num := by
  simp only [absD]
  split <;> rfl

theorem remainder_den (x to : Duration) : (Duration.remainder x to).den = x.den * to.den := rfl

theorem remainder_num (x : Duration) (to : Duration) : (Duration.remainder x to).num = 1 := rfl

/-- The remainders have a non-negative count and unit period. -/
theorem remainder_nonneg' (d : Duration) (hd : 0 < d.den) (hn : 0 < d.num) :
    0 ≤ (Duration.remainder (absD d) hoursDuration).count ∧
      0 ≤ (Duration.remainder (Duration.remainder (absD d) hoursDuration) minutesDuration).count ∧
      0 ≤ (Duration.remainder (Duration.remainder (Duration.remainder (absD d) hoursDuration)
        minutesDuration) secondsDuration).count := by
  have hd' : 0 < (absD d).den := by rw [absD_den]; exact hd
  refine ⟨Duration.remainder_nonneg _ hd' _ (by decide), ?_, ?_⟩
  · have h1 : 0 < (Duration.remainder (absD d) hoursDuration).den := by
      rw [remainder_den, absD_den]; exact Nat.mul_pos hd (by decide)
    exact Duration.remainder_nonneg _ h1 _ (by decide)
  · have h1 : 0 < (Duration.remainder (Duration.remainder (absD d) hoursDuration) minutesDuration).den := by
      rw [remainder_den, remainder_den, absD_den]
      exact Nat.mul_pos (Nat.mul_pos hd (by decide)) (by decide)
    exact Duration.remainder_nonneg _ h1 _ (by decide)

theorem rem1_den_pos (d : Duration) (hd : 0 < d.den) :
    0 < (Duration.remainder (absD d) hoursDuration).den := by
  rw [remainder_den, absD_den]; exact Nat.mul_pos hd (by decide)

theorem rem2_den_pos (d : Duration) (hd : 0 < d.den) :
    0 < (Duration.remainder (Duration.remainder (absD d) hoursDuration) minutesDuration).den := by
  rw [remainder_den, remainder_den, absD_den]
  exact Nat.mul_pos (Nat.mul_pos hd (by decide)) (by decide)

theorem rem3_den_pos (d : Duration) (hd : 0 < d.den) :
    0 < (Duration.remainder (Duration.remainder (Duration.remainder (absD d) hoursDuration)
      minutesDuration) secondsDuration).den := by
  rw [remainder_den, remainder_den, remainder_den, absD_den, hoursDuration, minutesDuration,
    secondsDuration]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd (by decide)) (by decide)) (by decide)

/-- [time.hms.overview]/1: the individual duration fields always return
non-negative durations, even when `is_negative()` is `true`. -/
theorem make_fields_nonneg (floating : Bool) (d : Duration) (hd : 0 < d.den) (hn : 0 < d.num) :
    0 ≤ (make floating d).h.count ∧ 0 ≤ (make floating d).m.count ∧
      0 ≤ (make floating d).s.count ∧ 0 ≤ (make floating d).ss.count := by
  have hr := remainder_nonneg' d hd hn
  have hd' : 0 < (absD d).den := by rw [absD_den]; exact hd
  have hnum' : ∀ x : Duration, x.num = 1 → 0 ≤ x.count → 0 ≤ x.count * x.num := by
    intro x hx hc; rw [hx]; simpa using hc
  simp only [make]
  refine ⟨Duration.castTo_nonneg (absD_nonneg d hn) hd' _ (by decide), ?_, ?_, ?_⟩
  · exact Duration.castTo_nonneg (hnum' _ (remainder_num _ _) hr.1) (rem1_den_pos d hd) _ (by decide)
  · exact Duration.castTo_nonneg (hnum' _ (remainder_num _ _) hr.2.1) (rem2_den_pos d hd) _ (by decide)
  · split
    · exact hr.2.2
    · exact Duration.castTo_nonneg (hnum' _ (remainder_num _ _) hr.2.2) (rem3_den_pos d hd)
        _ (by simp [precision])

/-- The fields have the periods of `hours`, `minutes`, `seconds` and (in the
integral case) `precision`. -/
theorem make_periods (floating : Bool) (d : Duration) :
    (make floating d).h.num = 3600 ∧ (make floating d).h.den = 1 ∧
      (make floating d).m.num = 60 ∧ (make floating d).m.den = 1 ∧
      (make floating d).s.num = 1 ∧ (make floating d).s.den = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The Ensures clause of the constructor ([time.hms.members]/4): if
`treat_as_floating_point_v<precision::rep>` is `true`, `to_duration()`
returns `d`, otherwise `to_duration()` returns `duration_cast<precision>(d)`. -/
def Ensures (floating : Bool) (d : Duration) (x : Hms) : Prop :=
  x = make floating d ∧
    (if floating then x.toDuration.value = d.value
      else x.toDuration.value = (Duration.castTo (precision d) d).value)

/- The Ensures clause on the draft examples ([time.hms.nonmembers]/1): the
fields are exact differences in the floating case, so `to_duration()`
reproduces `d`; in the integral case `to_duration()` is
`duration_cast<precision>(d)`. -/
#guard (make true ⟨-65745, 1, 1⟩).toDuration.value = ⟨-65745, 1⟩
#guard (make true ⟨4083007, 1, 1000⟩).toDuration.value = ⟨4083007, 1000⟩
#guard (make false ⟨65745123, 1, 1000⟩).toDuration.value =
  (Duration.castTo (precision ⟨65745123, 1, 1000⟩) ⟨65745123, 1, 1000⟩).value
#guard (make false ⟨-4083007, 1, 1000⟩).toDuration.value =
  (Duration.castTo (precision ⟨-4083007, 1, 1000⟩) ⟨-4083007, 1, 1000⟩).value
example : Ensures true ⟨-65745, 1, 1⟩ (make true ⟨-65745, 1, 1⟩) := ⟨rfl, by rw [if_pos rfl]; decide⟩
example : Ensures false ⟨-4083007, 1, 1000⟩ (make false ⟨-4083007, 1, 1000⟩) :=
  ⟨rfl, by rw [if_neg (by decide)]; decide⟩

/- [time.hms.members]/4 note: when `precision::rep` is integral and
`precision::period` is `ratio<1>` (e.g. `Duration` is `seconds`), the
`subseconds()` field is `duration_cast<precision>` of a remainder below one
second, which is `0s`. -/
#guard (make false ⟨65745, 1, 1⟩).subseconds = ⟨0, 1, 1⟩
#guard (make false ⟨-65745, 1, 1⟩).subseconds = ⟨0, 1, 1⟩

/-! ## [time.hms.nonmembers] Non-members -/

/- [time.hms.nonmembers]/1 `operator<<`: Effects equivalent to
`return os << format(os.getloc(), STATICALLY-WIDEN<charT>("{:L%T}"), hms);`. -/
def streamFmt : String := "{:L%T}"

/-- The `%T` text of a `hh_mm_ss` ([time.clock.fmt] `%T` = `%H:%M:%S`, with
the fractional part appended when nonzero): a `-` sign when `is_negative()`,
then `hours:minutes:seconds`. -/
def toString (x : Hms) : String :=
  (if x.isNeg then "-" else "") ++
    (if x.h.count < 10 then "0" else "") ++ ToString.toString x.h.count ++ ":" ++
    (if x.m.count < 10 then "0" else "") ++ ToString.toString x.m.count ++ ":" ++
    (if x.s.count < 10 then "0" else "") ++ ToString.toString x.s.count

/-- The `operator<<` for `hh_mm_ss` ([time.hms.nonmembers]/1). -/
def stream (os : Ostream) (x : Hms) : Ostream :=
  os.insertFormat streamFmt [os.loc.hms x.toString]

theorem stream_eq (os : Ostream) (x : Hms) : stream os x = os.insertStr (os.loc.hms x.toString) := by
  simp [stream, streamFmt, Ostream.insertFormat_one]

/- Examples of [time.hms.nonmembers]/1 (the "C" locale): `-4083007ms`
prints `-01:08:03.007`, `4083007ms` prints `01:08:03.007`, `65745123ms`
prints `18:15:45.123` and `65745s` prints `18:15:45`. -/
#guard (make false ⟨-4083007, 1, 1000⟩).toString = "-01:08:03"
#guard (make false ⟨-4083007, 1, 1000⟩).ss.count = 7
#guard (make false ⟨4083007, 1, 1000⟩).toString = "01:08:03"
#guard (make false ⟨4083007, 1, 1000⟩).ss.count = 7
#guard (make false ⟨65745123, 1, 1000⟩).toString = "18:15:45"
#guard (make false ⟨65745123, 1, 1000⟩).ss.count = 123
#guard (make false ⟨65745, 1, 1⟩).toString = "18:15:45"
#guard (make false ⟨65745, 1, 1⟩).ss.count = 0
#guard (make false ⟨65745, 1, 1⟩).isNegative = false
#guard (make false ⟨-65745, 1, 1⟩).isNegative = true
#guard ofZero.toString = "00:00:00"

end Hms

end CppStd.Time.Part04
