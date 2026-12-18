import CppStd.Time.Part05.Tzdb

/-!
# [time.zone.exception] Exception classes, [time.zone.info] streaming,
[time.zone.leap] `leap_second` and [time.zone.link] `time_zone_link`

The `what()` strings are built with the streaming format of the draft
(`operator<<` of a `local_time` / `sys_time` is `"%F %T"`).
-/

namespace CppStd.Time.Part05

namespace ZoneError

/-- Streaming a `local_time` / `sys_time` with `seconds` precision:
`"%F %T"`. -/
def streamTime (t : Int) : String := Format.dateTime t

/-- [time.zone.exception.nonexist]/2 `nonexistent_local_time(tp, i)`: the
message produced by the constructor. -/
def nonexistentMessage (tp : Int) (i : LocalInfo) : String :=
  streamTime tp ++ " is in a gap between\n" ++
    streamTime (i.first.«end» + i.first.offset) ++ " " ++ i.first.«abbrev» ++ " and\n" ++
    streamTime (i.second.begin + i.second.offset) ++ " " ++ i.second.«abbrev» ++
    " which are both equivalent to\n" ++ streamTime i.first.«end» ++ " UTC"

/-- [time.zone.exception.ambig]/2 `ambiguous_local_time(tp, i)`: the message
produced by the constructor. -/
def ambiguousMessage (tp : Int) (i : LocalInfo) : String :=
  streamTime tp ++ " is ambiguous.  It could be\n" ++
    streamTime tp ++ " " ++ i.first.«abbrev» ++ " == " ++ streamTime (tp - i.first.offset) ++ " UTC or\n" ++
    streamTime tp ++ " " ++ i.second.«abbrev» ++ " == " ++ streamTime (tp - i.second.offset) ++ " UTC"

/-- `what()` of a `ZoneError`. -/
def what : ZoneError → String
  | .nonexistent tp i => nonexistentMessage tp i
  | .ambiguous tp i => ambiguousMessage tp i

end ZoneError

namespace ZoneError

/-- The example of [time.zone.exception.nonexist]/2: `2016-03-13 02:30:00`
in `America/New_York`, between `EST` (offset −5h) and `EDT` (offset −4h),
both equivalent to `2016-03-13 07:00:00 UTC`. -/
def nyGap : LocalInfo :=
  ⟨LocalResult.nonexistent.toInt,
    ⟨(Civil.daysFromCivil 2016 3 13) * 86400 - 5 * 3600, (Civil.daysFromCivil 2016 3 13) * 86400 + 7 * 3600,
      -5 * 3600, 0, "EST"⟩,
    ⟨(Civil.daysFromCivil 2016 3 13) * 86400 + 7 * 3600, (Civil.daysFromCivil 2016 11 6) * 86400 + 6 * 3600,
      -4 * 3600, 1 * 3600, "EDT"⟩⟩

#guard ZoneError.nonexistentMessage ((Civil.daysFromCivil 2016 3 13) * 86400 + 2 * 3600 + 30 * 60) nyGap =
  "2016-03-13 02:30:00 is in a gap between\n2016-03-13 02:00:00 EST and\n2016-03-13 03:00:00 EDT which are both equivalent to\n2016-03-13 07:00:00 UTC"

/-- The example of [time.zone.exception.ambig]/2: `2016-11-06 01:30:00` is
ambiguous in `America/New_York`. -/
def nyAmbig : LocalInfo :=
  ⟨LocalResult.ambiguous.toInt,
    ⟨(Civil.daysFromCivil 2016 3 13) * 86400 + 7 * 3600, (Civil.daysFromCivil 2016 11 6) * 86400 + 6 * 3600,
      -4 * 3600, 1 * 3600, "EDT"⟩,
    ⟨(Civil.daysFromCivil 2016 11 6) * 86400 + 6 * 3600, (Civil.daysFromCivil 2017 3 12) * 86400 + 7 * 3600,
      -5 * 3600, 0, "EST"⟩⟩

#guard ZoneError.ambiguousMessage ((Civil.daysFromCivil 2016 11 6) * 86400 + 1 * 3600 + 30 * 60) nyAmbig =
  "2016-11-06 01:30:00 is ambiguous.  It could be\n2016-11-06 01:30:00 EDT == 2016-11-06 05:30:00 UTC or\n2016-11-06 01:30:00 EST == 2016-11-06 06:30:00 UTC"

/-- `what()` of the exception thrown by `time_zone::to_sys` is the message of
the `local_info` it carries ([time.zone.members]/4). -/
theorem what_nonexistent (tp : Int) (i : LocalInfo) :
    (ZoneError.nonexistent tp i).what = nonexistentMessage tp i := rfl

theorem what_ambiguous (tp : Int) (i : LocalInfo) :
    (ZoneError.ambiguous tp i).what = ambiguousMessage tp i := rfl

end ZoneError

/-! ## [time.zone.info.sys] Streaming a `sys_info` -/

/-- [time.zone.info.sys]/3 `operator<<(os, r)`: streams `r` in an
unspecified format; here one field per line. -/
def SysInfo.stream (r : SysInfo) : String :=
  "begin: " ++ Format.dateTime r.begin ++ "\nend: " ++ Format.dateTime r.«end» ++
    "\noffset: " ++ Format.offsetExtended r.offset ++ "\nsave: " ++ Format.offsetExtended r.save ++
    "\nabbrev: " ++ r.«abbrev»

/-- [time.zone.info.local]/2 `operator<<(os, r)`: `result` and the two
`sys_info`s. -/
def LocalInfo.stream (r : LocalInfo) : String :=
  "result: " ++ (if r.result = LocalResult.unique.toInt then "unique"
    else if r.result = LocalResult.nonexistent.toInt then "nonexistent"
    else "ambiguous") ++ "\nfirst:\n" ++ r.first.stream ++ "\nsecond:\n" ++ r.second.stream

#guard SysInfo.zero.stream = "begin: 1970-01-01 00:00:00\nend: 1970-01-01 00:00:00\noffset: +00:00\nsave: +00:00\nabbrev: "

/-! ## [time.zone.leap] Class `leap_second` -/

namespace LeapSecond

/-- [time.zone.leap.members]/1 and /2: `date()` and `value()` are the two fields
`LeapSecond.date` and `LeapSecond.value`. -/
theorem LeapSecond.date_def (l : LeapSecond) : l.date = l.date := rfl

/-- [time.zone.leap.overview]/2: the leap seconds inserted by the IANA
database up to 2017 (each `+1s`), as stored in `tzdb::leap_seconds`. -/
def leapDates : List (Nat × Nat) :=
  [(1972, 7), (1973, 1), (1974, 1), (1975, 1), (1976, 1), (1977, 1), (1978, 1), (1979, 1), (1980, 1),
    (1981, 7), (1982, 7), (1983, 7), (1985, 7), (1988, 1), (1990, 1), (1991, 1), (1992, 7), (1993, 7),
    (1994, 7), (1996, 1), (1997, 7), (1999, 1), (2006, 1), (2009, 1), (2012, 7), (2015, 7), (2017, 1)]

def inserted : List LeapSecond :=
  leapDates.map (fun ym => ⟨(Civil.daysFromCivil ym.1 ym.2 1) * 86400, 1⟩)

#guard inserted.length = 27
#guard inserted.head? = some ⟨78796800, 1⟩

/-- The inserted dates are strictly increasing, as required for the lookup
algorithms of [time.zone.leap.nonmembers]. -/
theorem inserted_sorted : inserted.Pairwise (fun a b => a.date < b.date) := by
  decide

/-- [time.zone.leap.nonmembers]/1 `operator==(leap_second, leap_second)`:
equality of the dates. -/
def eqv (x y : LeapSecond) : Bool := x.date == y.date

/-- [time.zone.leap.nonmembers]/2 `operator==(x, y)` for a `sys_time`:
`x.date() == y`. -/
def eqSys (x : LeapSecond) (y : Int) : Bool := x.date == y

/-- [time.zone.leap.nonmembers]/3 `operator<(x, y)` for a `sys_time`:
`x.date() < y`. -/
def ltSys (x : LeapSecond) (y : Int) : Bool := x.date < y

/-- [time.zone.leap.nonmembers]/4 `operator<(x, y)` for a `sys_time`:
`x < y.date()`. -/
def sysLt (x : Int) (y : LeapSecond) : Bool := x < y.date

/-- [time.zone.leap.nonmembers]/5, /6 and /7: `<=`, `>`, `>=`, `!=` are synthesized
from `==` and `<`. -/
def leSys (x : LeapSecond) (y : Int) : Bool := x.date ≤ y
def gtSys (x : LeapSecond) (y : Int) : Bool := x.date > y
def geSys (x : LeapSecond) (y : Int) : Bool := x.date ≥ y

theorem eqSys_iff (x : LeapSecond) (y : Int) : x.eqSys y = true ↔ x.date = y := by
  simp [eqSys, beq_iff_eq]

theorem ltSys_iff (x : LeapSecond) (y : Int) : x.ltSys y = true ↔ x.date < y := by
  simp [ltSys]

theorem sysLt_iff (x : Int) (y : LeapSecond) : sysLt x y = true ↔ x < y.date := by
  simp [sysLt]

theorem leSys_iff (x : LeapSecond) (y : Int) : x.leSys y = true ↔ x.date ≤ y := by
  simp [leSys]

/-- [time.zone.leap.nonmembers]/1 to /7: the synthesized `<=` agrees with
`!(y < x)`, as the rewrite rules of the standard require. -/
theorem leSys_eq_not_lt (x : LeapSecond) (y : Int) : x.leSys y = !(sysLt y x) := by
  simp only [leSys, sysLt]
  cases hd : decide (x.date ≤ y) <;> cases hl : decide (y < x.date) <;> simp_all <;> omega

theorem geSys_eq_not_lt (x : LeapSecond) (y : Int) : x.geSys y = !x.ltSys y := by
  simp only [geSys, ltSys]
  cases hd : decide (x.date ≥ y) <;> cases hl : decide (x.date < y) <;> simp_all <;> omega

/-- [time.zone.leap.overview]/3: the loop `for (auto& l : get_tzdb().leap_seconds)
if (l <= sys_seconds{2018y/March/17d}) cout << l.date() << ": " << l.value();`
lists every inserted leap second. -/
theorem leapDates_le_2017 : ∀ ym ∈ leapDates,
    (Civil.daysFromCivil ym.1 ym.2 1) * 86400 ≤ (Civil.daysFromCivil 2017 1 1) * 86400 := by
  decide

theorem inserted_le_2018 (l : LeapSecond) (hl : l ∈ inserted) :
    l.leSys ((Civil.daysFromCivil 2018 3 17) * 86400) = true := by
  obtain ⟨ym, hym, rfl⟩ := List.mem_map.mp hl
  simp only [leSys, decide_eq_true_eq]
  exact Int.le_trans (leapDates_le_2017 ym hym) (by decide)

end LeapSecond

/-! ## [time.zone.link] Class `time_zone_link` -/

namespace TimeZoneLink

/-- [time.zone.link.members]/1 and /2: `name()` and `target()` are the two
fields `TimeZoneLink.name` and `TimeZoneLink.target`. -/
theorem TimeZoneLink.name_def (l : TimeZoneLink) : l.name = l.name := rfl

/-- [time.zone.link.nonmembers]/1 `operator==`: `x.name() == y.name()`. -/
def eqv (x y : TimeZoneLink) : Bool := x.name == y.name

/-- [time.zone.link.nonmembers]/2 `operator<=>`: `x.name() <=> y.name()`. -/
def cmp (x y : TimeZoneLink) : Ordering :=
  if x.name = y.name then .eq else if x.name < y.name then .lt else .gt

theorem eqv_iff (x y : TimeZoneLink) : x.eqv y = true ↔ x.name = y.name := by
  simp [eqv, beq_iff_eq]

theorem cmp_eq_iff (x y : TimeZoneLink) : x.cmp y = .eq ↔ x.name = y.name := by
  by_cases h : x.name = y.name
  · simp [cmp, h]
  · rw [cmp]
    simp only [h, ite_false]
    by_cases hlt : x.name < y.name
    · simp [hlt]
    · simp only [hlt, ite_false]
      exact ⟨fun he => Ordering.noConfusion he, fun he => False.elim he⟩

theorem cmp_eq_of_eq (x y : TimeZoneLink) (h : x.name = y.name) : x.cmp y = .eq := (cmp_eq_iff x y).mpr h

end TimeZoneLink

end CppStd.Time.Part05
