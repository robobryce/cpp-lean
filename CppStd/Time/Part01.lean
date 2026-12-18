import CppStd.Core
import CppStd.Time.Part01.Ratio
import CppStd.Time.Part01.Arith
import CppStd.Time.Part01.Traits
import CppStd.Time.Part01.Duration
import CppStd.Time.Part01.Clock
import CppStd.Time.Part01.Specializations
import CppStd.Time.Part01.Cast
import CppStd.Time.Part01.Nonmember

/-!
# [time] Time library — unit `time-01`

This unit formalizes subclauses [time.general], [time.syn], [time.clock.req],
[time.traits] and [time.duration] of the C++ working draft, lines 1–2212 of
`source/time.tex`. The table of contents and the subclause index are at the
end of this file (`CppStd.Time.Part01.subclauseIndex`).

* [time.general] and [time.syn] are formalized here.
* [time.clock.req] is in `CppStd.Time.Part01.Clock`.
* [time.traits] is in `CppStd.Time.Part01.Traits` and
  `CppStd.Time.Part01.Specializations`.
* [time.duration] is in `CppStd.Time.Part01.Duration` (class, constructors,
  observer, arithmetic, special values), `CppStd.Time.Part01.Cast`
  (`duration_cast`, `floor`, `ceil`, `round`) and
  `CppStd.Time.Part01.Nonmember` (non-member arithmetic, comparisons,
  literals, algorithms, I/O).
* `ratio` and the arithmetic model of representations are in
  `CppStd.Time.Part01.Ratio` and `CppStd.Time.Part01.Arith`.
-/

namespace CppStd.Time.Part01

/-! ## [time.general] General -/

/-- [time.general]/1: the rows of the Time library summary (tref time.summary). -/
inductive TimeLibraryRow where
  /-- [time.clock.req]: Clock requirements. -/
  | clockReq
  /-- [time.traits]: Time-related traits. -/
  | traits
  /-- [time.duration]: Class template `duration`. -/
  | duration
  /-- [time.point]: Class template `time_point`. -/
  | point
  /-- [time.clock]: Clocks. -/
  | clock
  /-- [time.cal]: Civil calendar. -/
  | cal
  /-- [time.hms]: Class template `hh_mm_ss`. -/
  | hms
  /-- [time.12]: 12/24 hour functions. -/
  | hms12
  /-- [time.zone]: Time zones. -/
  | zone
  /-- [time.format]: Formatting. -/
  | format
  /-- [time.parse]: Parsing. -/
  | parse
  /-- [time.hash]: Hash support. -/
  | hash
  /-- [ctime.syn]: C library time utilities. -/
  | ctime
  deriving DecidableEq, Repr

/-- The header each summary row belongs to: `<chrono>` for all rows of this
Clause except the C library utilities, which are in `<ctime>`. -/
def TimeLibraryRow.header : TimeLibraryRow → String
  | .ctime => "<ctime>"
  | _ => "<chrono>"

/-- The rows of the summary table, in order. -/
def timeSummaryTable : List TimeLibraryRow :=
  [.clockReq, .traits, .duration, .point, .clock, .cal, .hms, .hms12, .zone, .format, .parse, .hash,
    .ctime]

/-- The rows formalized by this unit. -/
def time01Rows : List TimeLibraryRow := [.clockReq, .traits, .duration]

theorem time01Rows_subset : ∀ r ∈ time01Rows, r ∈ timeSummaryTable := by
  intro r hr
  simp only [time01Rows, List.mem_cons, List.not_mem_nil] at hr
  rcases hr with rfl | rfl | rfl | h
  · simp [timeSummaryTable]
  · simp [timeSummaryTable]
  · simp [timeSummaryTable]
  · exact absurd h (by simp)

/-! ## [time.syn] Header `<chrono>` synopsis -/

variable {R : Type} [Arith R]

/-- The convenience typedefs of [time.syn]: a `duration` with the given period
and a signed integer representation of at least the given width. -/
structure ConvenienceAlias where
  /-- The typedef name. -/
  name : String
  /-- The tick period. -/
  period : Ratio
  /-- The minimum width of the signed integer representation, in bits. -/
  minBits : Nat

/-- [time.syn]: `nanoseconds` is `duration<signed integer type of at least 64
bits, nano>`, and likewise for the other typedefs. -/
def nanoseconds : ConvenienceAlias := ⟨"nanoseconds", Ratio.nano, 64⟩
/-- `microseconds`. -/
def microseconds : ConvenienceAlias := ⟨"microseconds", Ratio.micro, 55⟩
/-- `milliseconds`. -/
def milliseconds : ConvenienceAlias := ⟨"milliseconds", Ratio.milli, 45⟩
/-- `seconds`. -/
def seconds : ConvenienceAlias := ⟨"seconds", Ratio.one, 35⟩
/-- `minutes`. -/
def minutes : ConvenienceAlias := ⟨"minutes", Ratio.minute, 29⟩
/-- `hours`. -/
def hours : ConvenienceAlias := ⟨"hours", Ratio.hour, 23⟩
/-- `days`. -/
def days : ConvenienceAlias := ⟨"days", Ratio.day, 25⟩
/-- `weeks`. -/
def weeks : ConvenienceAlias := ⟨"weeks", Ratio.week, 22⟩
/-- `years`. -/
def years : ConvenienceAlias := ⟨"years", Ratio.year, 17⟩
/-- `months`. -/
def months : ConvenienceAlias := ⟨"months", Ratio.month, 20⟩

/-- The convenience typedefs in synopsis order. -/
def convenienceAliases : List ConvenienceAlias :=
  [nanoseconds, microseconds, milliseconds, seconds, minutes, hours, days, weeks, years, months]

theorem convenienceAliases_periods :
    convenienceAliases.map (·.period) =
      [Ratio.nano, Ratio.micro, Ratio.milli, Ratio.one, Ratio.minute, Ratio.hour, Ratio.day,
        Ratio.week, Ratio.year, Ratio.month] := rfl

/-- Every convenience typedef has a tick period. -/
theorem convenienceAliases_IsPeriod : ∀ a ∈ convenienceAliases, a.period.IsPeriod := by
  intro a ha
  simp only [convenienceAliases, List.mem_cons, List.not_mem_nil] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact Ratio.nano_IsPeriod
  · exact Ratio.micro_IsPeriod
  · exact Ratio.milli_IsPeriod
  · exact Ratio.siPrefix_pos 0
  · exact ⟨⟨Int.zero_lt_one, by decide⟩, by decide⟩
  · exact ⟨⟨Int.zero_lt_one, by decide⟩, by decide⟩
  · exact ⟨⟨Int.zero_lt_one, by decide⟩, by decide⟩
  · exact ⟨⟨Int.zero_lt_one, by decide⟩, by decide⟩
  · exact ⟨⟨Int.zero_lt_one, by decide⟩, by decide⟩
  · exact ⟨⟨Int.zero_lt_one, by decide⟩, by decide⟩
  · exact absurd h (by simp)

/-- A representation `R` is "a signed integer type of at least `n` bits" when
its limits are signed and it can represent every value in
`[-(2^(n-1) - 1), 2^(n-1) - 1]`, the symmetric part of the range of an
`n`-bit signed integer type. -/
def RepAtLeast (L : NumericLimits R) (n : Nat) : Prop :=
  L.isSigned = true ∧
    Arith.le R (Arith.ofInt (2 ^ (n - 1) - 1)) L.max ∧
    Arith.le R L.lowest (Arith.ofInt (-(2 ^ (n - 1) - 1)))

/-- [time.syn]: the typedef `a` denotes `duration<Rep, a.period>` for any signed
integer type `Rep` of at least `a.minBits` bits. -/
def aliasType (a : ConvenienceAlias) (R : Type) [Arith R] (L : NumericLimits R) :
    Requirement := ⟨RepAtLeast L a.minBits, .illFormed⟩

/-- The value of a convenience typedef: a duration with the typedef's period. -/
def aliasDuration (a : ConvenienceAlias) {R : Type} [Arith R] (r : R) :
    Duration R a.period := ⟨r⟩

/-- `int` is a signed integer type of at least 64 bits, so it can serve as the
representation of every convenience typedef. -/
theorem intRepAtLeast_64 : RepAtLeast intLimits 64 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [intLimits, Arith.le_Int] <;> decide

/-- Every convenience typedef can be instantiated with representation `int`. -/
theorem convenienceAliases_int : ∀ a ∈ convenienceAliases, RepAtLeast intLimits a.minBits := by
  intro a ha
  simp only [convenienceAliases, List.mem_cons, List.not_mem_nil] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact intRepAtLeast_64
  · exact ⟨rfl, by simp [Arith.le_Int]; decide, by simp [Arith.le_Int]; decide⟩
  · exact ⟨rfl, by simp [Arith.le_Int]; decide, by simp [Arith.le_Int]; decide⟩
  · exact ⟨rfl, by simp [Arith.le_Int]; decide, by simp [Arith.le_Int]; decide⟩
  · exact ⟨rfl, by simp [Arith.le_Int]; decide, by simp [Arith.le_Int]; decide⟩
  · exact ⟨rfl, by simp [Arith.le_Int]; decide, by simp [Arith.le_Int]; decide⟩
  · exact ⟨rfl, by simp [Arith.le_Int]; decide, by simp [Arith.le_Int]; decide⟩
  · exact ⟨rfl, by simp [Arith.le_Int]; decide, by simp [Arith.le_Int]; decide⟩
  · exact ⟨rfl, by simp [Arith.le_Int]; decide, by simp [Arith.le_Int]; decide⟩
  · exact ⟨rfl, by simp [Arith.le_Int]; decide, by simp [Arith.le_Int]; decide⟩
  · exact absurd h (by simp)

/-- [time.syn]: `seconds` is `duration<..., ratio<1>>`, so its count is a
number of seconds and `seconds(n)` equals the literal `n`s. -/
theorem seconds_count (n : Int) : ((aliasDuration seconds n : Duration Int Ratio.one)).rep = n := rfl

theorem seconds_eq_literal (n : Nat) :
    (aliasDuration seconds (n : Int) : Duration Int Ratio.one) = intLiteral Ratio.one n := rfl

/-! ## Subclause index -/

/-- Every subclause of [time] in the range formalized by this unit. -/
inductive Subclause where
  /-- [time.general]/1: summary table. -/
  | general
  /-- [time.syn]: header synopsis. -/
  | syn
  /-- [time.clock.req]: Clock requirements. -/
  | clockReq
  /-- [time.traits]: time-related traits. -/
  | traits
  /-- [time.traits.is.fp]. -/
  | traitsIsFp
  /-- [time.traits.duration.values]. -/
  | traitsDurationValues
  /-- [time.traits.specializations]. -/
  | traitsSpecializations
  /-- [time.traits.is.clock]. -/
  | traitsIsClock
  /-- [time.duration]: class template `duration`. -/
  | duration
  /-- [time.duration.general]. -/
  | durationGeneral
  /-- [time.duration.cons]. -/
  | durationCons
  /-- [time.duration.observer]. -/
  | durationObserver
  /-- [time.duration.arithmetic]. -/
  | durationArithmetic
  /-- [time.duration.special]. -/
  | durationSpecial
  /-- [time.duration.nonmember]. -/
  | durationNonmember
  /-- [time.duration.comparisons]. -/
  | durationComparisons
  /-- [time.duration.cast]. -/
  | durationCast
  /-- [time.duration.literals]. -/
  | durationLiterals
  /-- [time.duration.alg]. -/
  | durationAlg
  /-- [time.duration.io]. -/
  | durationIo
  deriving DecidableEq, Repr

/-- The module formalizing each subclause. -/
def Subclause.module : Subclause → String
  | .general => "CppStd/Time/Part01.lean"
  | .syn => "CppStd/Time/Part01.lean"
  | .clockReq => "CppStd/Time/Part01/Clock.lean"
  | .traits => "CppStd/Time/Part01/Traits.lean"
  | .traitsIsFp => "CppStd/Time/Part01/Traits.lean"
  | .traitsDurationValues => "CppStd/Time/Part01/Traits.lean"
  | .traitsSpecializations => "CppStd/Time/Part01/Specializations.lean"
  | .traitsIsClock => "CppStd/Time/Part01/Specializations.lean"
  | .duration => "CppStd/Time/Part01/Duration.lean"
  | .durationGeneral => "CppStd/Time/Part01/Duration.lean"
  | .durationCons => "CppStd/Time/Part01/Duration.lean"
  | .durationObserver => "CppStd/Time/Part01/Duration.lean"
  | .durationArithmetic => "CppStd/Time/Part01/Duration.lean"
  | .durationSpecial => "CppStd/Time/Part01/Duration.lean"
  | .durationNonmember => "CppStd/Time/Part01/Nonmember.lean"
  | .durationComparisons => "CppStd/Time/Part01/Nonmember.lean"
  | .durationCast => "CppStd/Time/Part01/Cast.lean"
  | .durationLiterals => "CppStd/Time/Part01/Nonmember.lean"
  | .durationAlg => "CppStd/Time/Part01/Nonmember.lean"
  | .durationIo => "CppStd/Time/Part01/Nonmember.lean"

/-- The subclause label of each entry. -/
def Subclause.label : Subclause → String
  | .general => "time.general"
  | .syn => "time.syn"
  | .clockReq => "time.clock.req"
  | .traits => "time.traits"
  | .traitsIsFp => "time.traits.is.fp"
  | .traitsDurationValues => "time.traits.duration.values"
  | .traitsSpecializations => "time.traits.specializations"
  | .traitsIsClock => "time.traits.is.clock"
  | .duration => "time.duration"
  | .durationGeneral => "time.duration.general"
  | .durationCons => "time.duration.cons"
  | .durationObserver => "time.duration.observer"
  | .durationArithmetic => "time.duration.arithmetic"
  | .durationSpecial => "time.duration.special"
  | .durationNonmember => "time.duration.nonmember"
  | .durationComparisons => "time.duration.comparisons"
  | .durationCast => "time.duration.cast"
  | .durationLiterals => "time.duration.literals"
  | .durationAlg => "time.duration.alg"
  | .durationIo => "time.duration.io"

/-- All subclauses of the unit, in draft order. -/
def subclauseIndex : List Subclause :=
  [.general, .syn, .clockReq, .traits, .traitsIsFp, .traitsDurationValues, .traitsSpecializations,
    .traitsIsClock, .duration, .durationGeneral, .durationCons, .durationObserver,
    .durationArithmetic, .durationSpecial, .durationNonmember, .durationComparisons,
    .durationCast, .durationLiterals, .durationAlg, .durationIo]

/-- Every subclause has an entry in the index. -/
theorem subclauseIndex_complete : ∀ s : Subclause, s ∈ subclauseIndex := by
  intro s
  cases s <;> simp [subclauseIndex]

end CppStd.Time.Part01
