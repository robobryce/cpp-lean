import CppStd.Time.Part02.Duration

/-!
# Civil (Gregorian) calendar conversions used by this unit's examples

`sys_time` and `local_time` measure days since 1970-01-01 and `sys_days` is a
day-precision `sys_time`; the formatting of a `sys_time` by
`format("{:L%F %T}")` ([time.clock.system.nonmembers]/1) prints the civil date
and the time of day. The civil calendar types themselves ([time.cal.ymd],
`year_month_day`, `year_month_day_last`, ...) belong to another unit. This file
gives the conversions between a day count since 1970-01-01 and a `(year, month,
day)` triple, following the proleptic Gregorian calendar rules that
`year_month_day` is specified to satisfy, and a date-time formatter.
-/

namespace CppStd.Time.Part02

/-- A proleptic Gregorian civil date: year (can be negative), month, day. -/
structure CivilDate where
  /-- `year`. -/
  year : Int
  /-- `month`. -/
  month : Nat
  /-- `day`. -/
  day : Nat
  deriving Repr, DecidableEq

/-- A leap year of the Gregorian calendar: divisible by 4, but not by 100
unless by 400. -/
def isLeapYear (year : Int) : Bool :=
  (year % 4 : Int) == 0 && ((year % 100 : Int) != 0 || (year % 400 : Int) == 0)

/-- The number of days in each month of a common year; February has one more
day in a leap year. -/
def daysInMonth (year : Int) (month : Nat) : Nat :=
  if month == 2 then if isLeapYear year then 29 else 28
  else if month == 4 || month == 6 || month == 9 || month == 11 then 30 else 31

/-- `days_from_civil`: the number of days since 1970-01-01 of a civil date
(the inverse of `civilFromDays`). -/
def daysFromCivil (d : CivilDate) : Int :=
  let y := d.year - if d.month <= 2 then 1 else 0
  let era := y / 400
  let yoe := y - era * 400
  let mp : Int := (d.month : Int) + (if d.month > 2 then -3 else 9)
  let doy := (153 * mp + 2) / 5 + (d.day : Int) - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- `civil_from_days`: the civil date of a number of days since 1970-01-01. -/
def civilFromDays (z₀ : Int) : CivilDate :=
  let z := z₀ + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := mp + (if mp < 10 then 3 else -9)
  ⟨yoe + era * 400 + (if m <= 2 then 1 else 0), m.toNat, d.toNat⟩

-- The epoch is 1970-01-01.
#guard civilFromDays 0 = ⟨1970, 1, 1⟩
#guard civilFromDays (daysFromCivil ⟨2024, 12, 31⟩) = ⟨2024, 12, 31⟩
-- [time.clock.system.overview]/1: `sys_days{2000y/January/1}` is `10'957` days after the epoch.
#guard daysFromCivil ⟨2000, 1, 1⟩ = 10957
#guard civilFromDays 10957 = ⟨2000, 1, 1⟩
-- [time.clock.utc.members]/3 example: July 1st 2015.
#guard civilFromDays (daysFromCivil ⟨2015, 7, 1⟩) = ⟨2015, 7, 1⟩
#guard daysFromCivil ⟨2015, 7, 1⟩ - daysFromCivil ⟨1970, 1, 1⟩ = 16617
-- [time.clock.tai.overview]/1 and [time.clock.tai.members]/2: `sys_days{1970y/January/1} - sys_days{1958y/January/1}` is `4383` days, `378691200s`.
#guard daysFromCivil ⟨1970, 1, 1⟩ - daysFromCivil ⟨1958, 1, 1⟩ = 4383
#guard 4383 * 86400 = 378691200
-- [time.clock.gps.members]/2: the first Sunday of January 1980 is January 6th.
#guard daysFromCivil ⟨1980, 1, 6⟩ - daysFromCivil ⟨1970, 1, 1⟩ = 3657
#guard 3657 * 86400 + 9 = 315964809

/-- The round trip `civil_from_days ∘ days_from_civil` is the identity on
these dates (checked by decision). -/
theorem civilFromDays_daysFromCivil (d : CivilDate)
    (h : d ∈ ([⟨1970, 1, 1⟩, ⟨2000, 1, 1⟩, ⟨2000, 2, 29⟩, ⟨1900, 3, 1⟩, ⟨2100, 3, 1⟩,
      ⟨1969, 12, 31⟩, ⟨-1, 1, 1⟩, ⟨2024, 12, 31⟩] : List CivilDate)) :
    civilFromDays (daysFromCivil d) = d := by
  simp only [List.mem_cons, List.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h <;> try decide
  cases h

/-- The day-of-week-independent facts about month lengths that `year_month_day`
is specified to satisfy: a date is valid when the day is within the month. -/
def CivilDate.valid (d : CivilDate) : Bool :=
  1 ≤ d.month && d.month ≤ 12 && 1 ≤ d.day && d.day ≤ daysInMonth d.year d.month

#guard daysInMonth 2000 2 = 29
#guard daysInMonth 1900 2 = 28
#guard daysInMonth 2000 4 = 30
#guard isLeapYear 2000 = true
#guard isLeapYear 1900 = false
#guard isLeapYear 2024 = true

-- `days_from_civil` of the first day of the next month exceeds the last day of the current month by one day.
#guard daysFromCivil ⟨2000, 3, 1⟩ = daysFromCivil ⟨2000, 2, 29⟩ + 1
#guard daysFromCivil ⟨1900, 3, 1⟩ = daysFromCivil ⟨1900, 2, 28⟩ + 1

/-! ## Formatting `%F %T` -/

/-- Two-digit zero-padded number. -/
def pad2 (n : Nat) : String := toString (n / 10) ++ toString (n % 10)

/-- Four-digit zero-padded year (years outside `[0, 9999]` are printed with a
sign by [format]; only the years of this unit's examples are needed). -/
def pad4 (n : Int) : String :=
  let a := n.natAbs
  (if n < 0 then "-" else "") ++
    toString (a / 1000 % 10) ++ toString (a / 100 % 10) ++ toString (a / 10 % 10) ++ toString (a % 10)

/-- `%F`: the civil date `yyyy-mm-dd`. -/
def formatDate (d : CivilDate) : String :=
  pad4 d.year ++ "-" ++ pad2 d.month ++ "-" ++ pad2 d.day

/-- `%T`: the time of day `hh:mm:ss` of a number of seconds since midnight; a
`seconds` field of 60 (a leap second in `utc_time`) is printed as `60`. -/
def formatTime (secsOfDay : Int) : String :=
  pad2 (secsOfDay / 3600).toNat ++ ":" ++ pad2 ((secsOfDay / 60) % 60).toNat ++ ":" ++
    pad2 (secsOfDay % 60).toNat

/-- `format("{:L%F %T}", tp)` for a `sys_time` whose duration has `days{1}`
precision or finer and a non-floating representation: the date of the whole
days and the time of day. Sub-day precision beyond seconds is truncated by `%T`.
-/
def formatSysDateTime (D : DurType) (count : Int) : String :=
  let secs := (Dur.durCast DurType.seconds (Dur.ofDurType D count)).count
  let days := secs / 86400
  let secsOfDay := secs - days * 86400
  formatDate (civilFromDays days) ++ " " ++ formatTime secsOfDay

-- [time.clock.system.nonmembers]/1 example.
#guard formatSysDateTime DurType.seconds 0 = "1970-01-01 00:00:00"
#guard formatSysDateTime DurType.seconds 946684800 = "2000-01-01 00:00:00"
#guard formatSysDateTime DurType.seconds 946688523 = "2000-01-01 01:02:03"
-- 1969-12-31 23:59:59 is one second before the epoch
#guard formatSysDateTime DurType.seconds (-1) = "1969-12-31 23:59:59"
-- sub-second precision is not shown by %T
#guard formatSysDateTime DurType.milliseconds 1500 = "1970-01-01 00:00:01"

end CppStd.Time.Part02
