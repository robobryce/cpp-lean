import CppStd.Time.Part02.Clock
import CppStd.Time.Part02.Civil
import CppStd.Time.Part02.Leap
import CppStd.Time.Part02.Parse

/-!
# [time.clock]: clocks

Formalization of the clock clauses of the C++ working draft
(`/home/ubuntu/repos/cppdraft/source/time.tex`, [time.clock] to [time.clock.cast.fn]).
-/

namespace CppStd.Time.Part02

/-! ## [time.clock]: in general -/

/-- The provided clocks of [time.clock]/1: `system_clock`, `steady_clock`,
`high_resolution_clock`, `utc_clock`, `tai_clock`, `gps_clock` and `file_clock`. -/
def providedClocks : List ClockId :=
  [.system, .steady, .highResolution, .utc, .tai, .gps, .file]

#guard providedClocks.length = 7

/-- [time.clock.general]/1: the types of [time.clock] meet the *TrivialClock*
requirements unless otherwise specified: a provided clock with an arithmetic
representation whose `now()` does not throw meets them. -/
theorem provided_meetsTrivialClock (c : Clock) (h : c.throwsNow = false) (ha : c.rep.isArithmetic = true) :
    Clock.MeetsTrivialClock c := by
  refine ⟨ha, ?_⟩
  simp only [Clock.nowNoexcept, h, Bool.not_false]

/-! ## [time.clock.system]: `system_clock` -/

/-- `system_clock` ([time.clock.system.overview]/1): wall clock time from the
system-wide real-time clock; `now()` may throw, `is_steady` is `false` unless
`now()` cannot throw and the period and `rep` make it steady. -/
structure SystemClock where
  /-- `system_clock::period`. -/
  period : Ratio
  /-- The period is a valid `ratio`. -/
  period_valid : Ratio.Valid period
  /-- `system_clock::is_steady`. -/
  isSteady : Bool
  /-- `system_clock::now()`: the reading of the `i`-th call, in ticks. -/
  ticks : Nat → Int
  /-- `is_steady` is `true` only if the readings are monotone. -/
  steady_sound : isSteady = true → ∀ i j, i ≤ j → ticks i ≤ ticks j

/-- [time.clock.system.overview]/1: `system_clock::period` is `ratio<unspecified, 1>`,
so `system_clock::duration` is a whole number of seconds; `rep` is signed and
at least 23 bits (modelled as `long long`). -/
theorem SystemClock.period_den_pos (sc : SystemClock) : 0 < sc.period.den := sc.period_valid.2

/-- `durCast` to the duration's own type is the identity on the raw triple. -/
theorem durCast_ofRaw (T : DurType) (c : Int) (h : Ratio.Valid T.period) :
    Dur.durCast T ⟨T.rep, T.period, c⟩ = ⟨T.rep, T.period, c⟩ := by
  have := Dur.durCast_sameType T c h
  simpa only [Dur.ofDurType] using this

/-- `system_clock::duration` is a whole number of seconds, so `system_clock::time_point`
can be represented with seconds precision without loss. -/
def SystemClock.duration (sc : SystemClock) : DurType :=
  ⟨.longLong, sc.period⟩

/-- The `Clock` of a `system_clock`. -/
def SystemClock.clock (sc : SystemClock) : Clock where
  id := .system
  rep := .longLong
  period := sc.period
  period_valid := sc.period_valid
  isSteady := sc.isSteady
  throwsNow := true
  now i := TimePoint.ofType .system ⟨.longLong, sc.period⟩ (sc.ticks i)
  now_clock i := rfl
  now_duration i := ⟨rfl, rfl⟩
  isSteady_sound h i j hij := by
    have h1 := sc.steady_sound h i j hij
    exact h1

/-- [time.clock.system.members]/1: `system_clock::now()` returns the current
time ([time.clock.general]); `sys_days` ([time.clock.system.members]/1) is
`time_point<system_clock, days>`, and `system_clock::to_time_t(t)` returns a
`time_t` representing `t` truncated to seconds. -/
def toTimeT (tp : TimePoint) : Int := (Dur.durCast DurType.seconds tp.d).count

/-- [time.clock.system.members]/2: `from_time_t(t)` is `time_point<system_clock,
seconds>` representing `t` seconds since the epoch. -/
def fromTimeT (t : Int) : TimePoint := sysSeconds t

/-- [time.clock.system.members]/1: `to_time_t` truncates to seconds; for a
`sys_seconds` value it is the identity. -/
theorem toTimeT_whole (t : Int) : toTimeT (sysSeconds t) = t := by
  simp only [toTimeT, sysSeconds, sysTime, TimePoint.ofType, Dur.ofDurType]
  rw [durCast_ofRaw _ _ (by decide)]

/-- [time.clock.system.members]/2: `from_time_t(to_time_t(t)) == t` for a
`sys_seconds` `t`. -/
theorem fromTimeT_toTimeT (t : Int) : fromTimeT (toTimeT (sysSeconds t)) = sysSeconds t := by
  rw [toTimeT_whole, fromTimeT]

/-- `operator<<(os, tp)` for a `sys_time` ([time.clock.system.nonmembers]/1):
`format(os.getloc(), "{:L%F %T}", tp)`, with seconds precision as
`YYYY-MM-DD HH:MM:SS`. -/
def streamOutSys (os : OStream) (t : Int) : OStream :=
  { os with output := os.output ++ " " ++ formatSysDateTime DurType.seconds t }

/-- `from_stream` for `sys_time` ([time.clock.system.nonmembers]/2). -/
def fromStreamSys (p : Parser TimePoint) (is : IStream) (fmt : String) (tp : TimePoint)
    (abbrevArg : OutArg String) (offset : OutArg Int) : FromStreamResult TimePoint :=
  CppStd.Time.Part02.fromStream p (fun v _ => v) is fmt tp abbrevArg offset

-- [time.clock.system.members]/3 example: `to_time_t(system_clock::now())` and
-- `from_time_t(t)`: 10957 days after 1970-01-01 is 2000-01-01.
#guard toTimeT (sysSeconds (10957 * 86400)) = 10957 * 86400
#guard (fromTimeT 10957).timeSinceEpoch.count = 10957

/-! ## [time.clock.utc]: `utc_clock` -/

/-- The civil dates (as day counts since the epoch) of the leap second
insertions through 2017 ([time.clock.utc.overview]/2: 22 positive and 0
negative leap seconds by 2000-01-01; 27 by 2017-01-01). -/
def leapDates : List Int :=
  [daysFromCivil ⟨1972, 6, 30⟩, daysFromCivil ⟨1972, 12, 31⟩, daysFromCivil ⟨1973, 12, 31⟩,
   daysFromCivil ⟨1974, 12, 31⟩, daysFromCivil ⟨1975, 12, 31⟩, daysFromCivil ⟨1976, 12, 31⟩,
   daysFromCivil ⟨1977, 12, 31⟩, daysFromCivil ⟨1978, 12, 31⟩, daysFromCivil ⟨1979, 12, 31⟩,
   daysFromCivil ⟨1981, 6, 30⟩, daysFromCivil ⟨1982, 6, 30⟩, daysFromCivil ⟨1983, 6, 30⟩,
   daysFromCivil ⟨1985, 6, 30⟩, daysFromCivil ⟨1987, 12, 31⟩, daysFromCivil ⟨1989, 12, 31⟩,
   daysFromCivil ⟨1990, 12, 31⟩, daysFromCivil ⟨1992, 6, 30⟩, daysFromCivil ⟨1993, 6, 30⟩,
   daysFromCivil ⟨1994, 6, 30⟩, daysFromCivil ⟨1995, 12, 31⟩, daysFromCivil ⟨1997, 6, 30⟩,
   daysFromCivil ⟨1998, 12, 31⟩, daysFromCivil ⟨2005, 12, 31⟩, daysFromCivil ⟨2008, 12, 31⟩,
   daysFromCivil ⟨2012, 6, 30⟩, daysFromCivil ⟨2015, 6, 30⟩, daysFromCivil ⟨2016, 12, 31⟩]

/-- The insertion instants in `sys_seconds`: the midnight after each date. -/
def leapInstants : List Int := leapDates.map (fun d => (d + 1) * 86400)

/-- The leap second table used by this unit's checks: 27 instants, strictly
increasing, the first one on 1972-07-01. -/
def leapTable : LeapTable where
  instants := leapInstants
  increasing := by decide

#guard leapInstants.length = 27
#guard cnt leapInstants 0 = 0
#guard cnt leapInstants 946684800 = 22
#guard fromSys leapInstants 946684800 = 946684822
#guard 10957 * 86400 + 22 = 946684822
#guard daysFromCivil ⟨1972, 1, 1⟩ * 86400 = 63072000
#guard cnt leapInstants (daysFromCivil ⟨2017, 1, 1⟩ * 86400) = 27

/-- `utc_clock` ([time.clock.utc.overview]/1): counts time including leap
seconds since 1970-01-01 00:00:00 UTC. `now()` is `from_sys(system_clock::now())`
or more accurate; the clock is a *TrivialClock* only if `now()` does not throw,
which this model guarantees. -/
structure UtcClock where
  /-- The leap second table of the implementation. -/
  table : LeapTable
  /-- `utc_clock::now()`: the `sys_seconds` reading of the `i`-th call of the
  system clock, before conversion. -/
  sysNow : Nat → Int
  /-- `utc_clock::is_steady`. -/
  isSteady : Bool
  /-- `is_steady` is `true` only if the system clock readings are monotone. -/
  steady_sound : isSteady = true → ∀ i j, i ≤ j → sysNow i ≤ sysNow j

/-- `cnt` is monotone in the instant: a later `sys_time` has at least as many
leap seconds inserted. -/
theorem cnt_mono (L : List Int) {a b : Int} (h : a ≤ b) : cnt L a ≤ cnt L b := by
  induction L with
  | nil => simp [cnt]
  | cons s l ih =>
    rw [cnt, cnt]
    have := ih
    split <;> split <;> omega

/-- The `Clock` of a `utc_clock`. -/
def UtcClock.clock (uc : UtcClock) : Clock where
  id := .utc
  rep := .longLong
  period := DurType.seconds.period
  period_valid := DurType.seconds_valid
  isSteady := uc.isSteady
  throwsNow := false
  now i := utcSeconds (fromSys uc.table.instants (uc.sysNow i))
  now_clock i := rfl
  now_duration i := ⟨rfl, rfl⟩
  isSteady_sound h i j hij := by
    have h1 := uc.steady_sound h i j hij
    have h2 := cnt_mono uc.table.instants h1
    simp only [utcSeconds, utcTime, TimePoint.ofType, Dur.ofDurType, Dur.count, fromSys]
    omega

/-- `utc_clock::now()` ([time.clock.utc.members]/1): `from_sys(system_clock::now())`. -/
theorem UtcClock_now (uc : UtcClock) (i : Nat) :
    (uc.clock.now i).timeSinceEpoch.count = fromSys uc.table.instants (uc.sysNow i) := rfl

/-- `utc_clock::to_sys(u)` ([time.clock.utc.members]/2), for a seconds-precision
`u`: the `sys_seconds` `t` with `from_sys(t) == u` if it exists, otherwise the
last `sys_seconds` before the leap second insertion. -/
def UtcClock.toSys (uc : UtcClock) (u : Int) : Int := CppStd.Time.Part02.toSys uc.table.instants u

/-- `utc_clock::from_sys(t)` ([time.clock.utc.members]/3). -/
def UtcClock.fromSys (uc : UtcClock) (t : Int) : Int := CppStd.Time.Part02.fromSys uc.table.instants t

/-- [time.clock.utc.members]/2: `from_sys(to_sys(u)) == u` for every `u` in the
image of `from_sys`. -/
theorem UtcClock.fromSys_toSys (uc : UtcClock) {u : Int} (h : ∃ t, u = UtcClock.fromSys uc t) :
    uc.fromSys (uc.toSys u) = u := by
  have h' : ∃ t, u = CppStd.Time.Part02.fromSys uc.table.instants t := h
  show CppStd.Time.Part02.fromSys uc.table.instants (CppStd.Time.Part02.toSys uc.table.instants u) = u
  exact CppStd.Time.Part02.fromSys_toSys uc.table.increasing h'

-- [time.clock.utc.members]/3 example: around 2015-07-01 00:00:00 `from_sys`
-- counts 25, 25, 26, 26 leap seconds at the instants -2, -1, 0, +1 (in the
-- smallest unit); in seconds the boundary is the last second of June 30th.
#guard cnt leapInstants (daysFromCivil ⟨2015, 7, 1⟩ * 86400 - 1) = 25
#guard cnt leapInstants (daysFromCivil ⟨2015, 7, 1⟩ * 86400) = 26
#guard cnt leapInstants (daysFromCivil ⟨2015, 7, 1⟩ * 86400 + 1) = 26

/-- `get_leap_second_info(ut)` ([time.clock.utc.nonmembers]/2) for the
implementation's table. -/
def getLeapSecondInfo' (uc : UtcClock) (u : Int) : LeapSecondInfo :=
  getLeapSecondInfo uc.table.instants u

/-- [time.clock.utc.nonmembers]/2: `elapsed` is the sum of leap seconds between
1970-01-01 and `ut`. -/
theorem getLeapSecondInfo'_fromSys (uc : UtcClock) (t : Int) :
    (getLeapSecondInfo' uc (UtcClock.fromSys uc t)).elapsed = cnt uc.table.instants t := by
  rw [getLeapSecondInfo', UtcClock.fromSys, getLeapSecondInfo_fromSys uc.table.increasing]

-- The leap second of 2015-06-30 23:59:60 is a `utc_seconds` value during an
-- insertion: `is` is true and `elapsed` counts it.
#guard (getLeapSecondInfo' ⟨leapTable, fun _ => 0, false, by simp⟩
    (daysFromCivil ⟨2015, 7, 1⟩ * 86400 + 25)).is = true
#guard (getLeapSecondInfo' ⟨leapTable, fun _ => 0, false, by simp⟩
    (daysFromCivil ⟨2015, 7, 1⟩ * 86400 + 25)).elapsed = 26

/-- `operator<<(os, ut)` ([time.clock.utc.nonmembers]/1): same constraint and
effect as for `sys_time`, `format(os.getloc(), "{:L%F %T}", ut)`; a leap
second is printed with the second field `60` ([time.format]). -/
def streamOutUtc (os : OStream) (u : Int) : OStream :=
  let sys := CppStd.Time.Part02.toSys leapInstants u
  let secsOfDay := sys % 86400
  let text :=
    if inGap leapInstants u then
      formatDate (civilFromDays (sys / 86400)) ++ " " ++ formatTime secsOfDay ++ " (leap second 60)"
    else formatSysDateTime DurType.seconds sys
  { os with output := os.output ++ " " ++ text }

/-- `from_stream` for `utc_time` ([time.clock.utc.nonmembers]/2): the parsed
time minus the parsed offset, converted with `from_sys`. -/
def fromStreamUtc (uc : UtcClock) (p : Parser TimePoint) (is : IStream) (fmt : String) (tp : TimePoint)
    (abbrevArg : OutArg String) (offset : OutArg Int) : FromStreamResult TimePoint :=
  CppStd.Time.Part02.fromStream p
    (fun v off => utcSeconds (uc.fromSys ((Dur.durCast DurType.seconds (TimePoint.subDur v (Dur.seconds off)).d).count))
    ) is fmt tp abbrevArg offset

/-! ## [time.clock.tai]: `tai_clock` -/

/-- `tai_clock::to_utc(t)` ([time.clock.tai.members]/2):
`utc_time<common_type_t<Duration, seconds>>{t.time_since_epoch()} - 378691210s`. -/
def taiToUtc (tp : TimePoint) : TimePoint :=
  let ct := Dur.commonType tp.d.ty DurType.seconds
  utcTime ct ((Dur.durCast ct tp.d).count - 378691210)

/-- `tai_clock::from_utc(t)` ([time.clock.tai.members]/3):
`tai_time<common_type_t<Duration, seconds>>{t.time_since_epoch()} + 378691210s`. -/
def utcToTai (tp : TimePoint) : TimePoint :=
  let ct := Dur.commonType tp.d.ty DurType.seconds
  taiTime ct ((Dur.durCast ct tp.d).count + 378691210)

/-- `tai_clock::now()` ([time.clock.tai.members]/1): `from_utc(utc_clock::now())`. -/
def taiNow (uc : UtcClock) (i : Nat) : TimePoint := utcToTai (uc.clock.now i)

-- The notes of [time.clock.tai.members]/2-3:
-- `378691210s == sys_days{1970y/January/1} - sys_days{1958y/January/1} + 10s`.
#guard daysFromCivil ⟨1970, 1, 1⟩ - daysFromCivil ⟨1958, 1, 1⟩ = 4383
#guard 4383 * 86400 + 10 = 378691210

/-- `to_utc` and `from_utc` are mutually inverse on seconds-precision values. -/
theorem utcToTai_taiToUtc (c : Int) :
    utcToTai (taiToUtc (taiTime DurType.seconds c)) = taiTime DurType.seconds c := by
  have hs : Ratio.Valid DurType.seconds.period := by decide
  simp only [taiToUtc, utcToTai, Dur.commonType_self, TimePoint.ofType, Dur.ofDurType, taiTime, utcTime, Dur.ty]
  rw [durCast_ofRaw _ _ hs, durCast_ofRaw _ _ hs]
  apply congrArg (TimePoint.mk .tai)
  apply congrArg (Dur.mk DurType.seconds.rep DurType.seconds.period)
  show c - 378691210 + 378691210 = c
  omega

/-- `to_utc` and `from_utc` are mutually inverse on seconds-precision values
(the other direction). -/
theorem taiToUtc_utcToTai (c : Int) :
    taiToUtc (utcToTai (utcTime DurType.seconds c)) = utcTime DurType.seconds c := by
  have hs : Ratio.Valid DurType.seconds.period := by decide
  simp only [taiToUtc, utcToTai, Dur.commonType_self, TimePoint.ofType, Dur.ofDurType, taiTime, utcTime, Dur.ty]
  rw [durCast_ofRaw _ _ hs, durCast_ofRaw _ _ hs]
  apply congrArg (TimePoint.mk .utc)
  apply congrArg (Dur.mk DurType.seconds.rep DurType.seconds.period)
  show c + 378691210 - 378691210 = c
  omega

/-- Same with a `tai_time` input: `to_utc(from_utc(t)) == t` is [time.clock.tai.members]/2. -/
theorem taiToUtc_utcToTai' (c : Int) :
    taiToUtc (utcToTai (taiTime DurType.seconds c)) = utcTime DurType.seconds c := by
  have hs : Ratio.Valid DurType.seconds.period := by decide
  simp only [taiToUtc, utcToTai, Dur.commonType_self, TimePoint.ofType, Dur.ofDurType, taiTime, utcTime, Dur.ty]
  rw [durCast_ofRaw _ _ hs, durCast_ofRaw _ _ hs]
  apply congrArg (TimePoint.mk .utc)
  apply congrArg (Dur.mk DurType.seconds.rep DurType.seconds.period)
  show c + 378691210 - 378691210 = c
  omega

-- [time.clock.tai.overview]/1: 1958-01-01 00:00:00 TAI is 1957-12-31 23:59:50 UTC;
-- 2000-01-01 00:00:00 UTC is 2000-01-01 00:00:32 TAI (22 leap seconds plus the
-- 10s initial offset); by 2017-01-01 there are 27 leap seconds, so 2017-01-01 00:00:00 UTC
-- is `378691210s - 27s = 378691183s` in TAI time.
#guard 946684800 + 22 + 10 = 946684832
#guard 378691210 - 27 = 378691183

/-- `operator<<` for `tai_time` ([time.clock.tai.nonmembers]/1): formatted as the
`sys_time` obtained through `to_sys(to_utc(t))`. -/
def streamOutTai (os : OStream) (tp : TimePoint) : OStream :=
  streamOutUtc os ((Dur.durCast DurType.seconds (taiToUtc tp).d).count)

/-- `from_stream` for `tai_time` ([time.clock.tai.nonmembers]/2). -/
def fromStreamTai (p : Parser TimePoint) (is : IStream) (fmt : String) (tp : TimePoint)
    (abbrevArg : OutArg String) (offset : OutArg Int) : FromStreamResult TimePoint :=
  CppStd.Time.Part02.fromStream p (fun v _ => v) is fmt tp abbrevArg offset

/-! ## [time.clock.gps]: `gps_clock` -/

/-- `gps_clock::to_utc(t)` ([time.clock.gps.members]/2):
`utc_time<common_type_t<Duration, seconds>>{t.time_since_epoch()} + 315964809s`. -/
def gpsToUtc (tp : TimePoint) : TimePoint :=
  let ct := Dur.commonType tp.d.ty DurType.seconds
  utcTime ct ((Dur.durCast ct tp.d).count + 315964809)

/-- `gps_clock::from_utc(t)` ([time.clock.gps.members]/3):
`gps_time<common_type_t<Duration, seconds>>{t.time_since_epoch()} - 315964809s`. -/
def utcToGps (tp : TimePoint) : TimePoint :=
  let ct := Dur.commonType tp.d.ty DurType.seconds
  gpsTime ct ((Dur.durCast ct tp.d).count - 315964809)

/-- `gps_clock::now()` ([time.clock.gps.members]/1): `from_utc(utc_clock::now())`. -/
def gpsNow (uc : UtcClock) (i : Nat) : TimePoint := utcToGps (uc.clock.now i)

-- The note of [time.clock.gps.members]/2-3:
-- `315964809s == sys_days{1980y/January/Sunday[1]} - sys_days{1970y/January/1} + 9s`.
#guard daysFromCivil ⟨1980, 1, 6⟩ - daysFromCivil ⟨1970, 1, 1⟩ = 3657
#guard 3657 * 86400 + 9 = 315964809
-- [time.clock.gps.overview]/1: GPS is behind TAI by 19s (the 10s offset between
-- 1958 and 1970 plus the 9 leap seconds inserted between 1970 and 1980).
#guard daysFromCivil ⟨1980, 1, 6⟩ - daysFromCivil ⟨1958, 1, 1⟩ = 4383 + 3657
#guard 10 + 9 = 19
#guard cnt leapInstants (daysFromCivil ⟨1980, 1, 6⟩ * 86400) = 9

/-- `to_utc` and `from_utc` are mutually inverse on seconds-precision values. -/
theorem utcToGps_gpsToUtc (c : Int) :
    utcToGps (gpsToUtc (gpsTime DurType.seconds c)) = gpsTime DurType.seconds c := by
  have hs : Ratio.Valid DurType.seconds.period := by decide
  simp only [gpsToUtc, utcToGps, Dur.commonType_self, TimePoint.ofType, Dur.ofDurType, gpsTime, utcTime, Dur.ty]
  rw [durCast_ofRaw _ _ hs, durCast_ofRaw _ _ hs]
  apply congrArg (TimePoint.mk .gps)
  apply congrArg (Dur.mk DurType.seconds.rep DurType.seconds.period)
  show c + 315964809 - 315964809 = c
  omega

/-- `operator<<` for `gps_time` ([time.clock.gps.nonmembers]/1). -/
def streamOutGps (os : OStream) (tp : TimePoint) : OStream :=
  streamOutUtc os ((Dur.durCast DurType.seconds (gpsToUtc tp).d).count)

/-- `from_stream` for `gps_time` ([time.clock.gps.nonmembers]/2). -/
def fromStreamGps (p : Parser TimePoint) (is : IStream) (fmt : String) (tp : TimePoint)
    (abbrevArg : OutArg String) (offset : OutArg Int) : FromStreamResult TimePoint :=
  CppStd.Time.Part02.fromStream p (fun v _ => v) is fmt tp abbrevArg offset

/-! ## [time.clock.file]: `file_clock` -/

/-- `file_clock` ([time.clock.file.overview]/1): an alias for a type meeting the
*TrivialClock* requirements with a signed arithmetic `rep`, an unspecified
epoch and `noexcept(file_clock::now())`. The type provides precisely one of
`to_sys`/`from_sys` or `to_utc`/`from_utc` ([time.clock.file.members]/1). -/
inductive FileClockBase where
  /-- `to_sys` / `from_sys` are provided. -/
  | sys
  /-- `to_utc` / `from_utc` are provided. -/
  | utc
  deriving DecidableEq, Repr

/-- A `file_clock`: its epoch is `epochOffset` seconds before the epoch of its
base clock. -/
structure FileClock where
  /-- Which pair of conversions the type provides. -/
  base : FileClockBase
  /-- The offset of the `file_clock` epoch from the base clock's epoch, in seconds. -/
  epochOffset : Int
  /-- `file_clock::now()`: the reading of the `i`-th call, in seconds since the
  `file_clock` epoch. -/
  nowSecs : Nat → Int

/-- `file_clock::to_sys(t)` / `to_utc(t)` ([time.clock.file.members]/1), in seconds. -/
def FileClock.toBase (fc : FileClock) (t : Int) : Int := t + fc.epochOffset

/-- `file_clock::from_sys(t)` / `from_utc(t)` ([time.clock.file.members]/1), in seconds. -/
def FileClock.fromBase (fc : FileClock) (t : Int) : Int := t - fc.epochOffset

/-- The conversions are mutually inverse. -/
theorem FileClock.fromBase_toBase (fc : FileClock) (t : Int) : fc.fromBase (fc.toBase t) = t := by
  simp only [FileClock.fromBase, FileClock.toBase]
  omega

theorem FileClock.toBase_fromBase (fc : FileClock) (t : Int) : fc.toBase (fc.fromBase t) = t := by
  simp only [FileClock.fromBase, FileClock.toBase]
  omega

/-- The `Clock` of a `file_clock`. -/
def FileClock.clock (fc : FileClock) : Clock where
  id := .file
  rep := .longLong
  period := DurType.seconds.period
  period_valid := DurType.seconds_valid
  isSteady := false
  throwsNow := false
  now i := fileTime DurType.seconds (fc.nowSecs i)
  now_clock i := rfl
  now_duration i := ⟨rfl, rfl⟩
  isSteady_sound h := Bool.noConfusion h

/-- `file_clock` meets the *TrivialClock* requirements ([time.clock.file.overview]/1). -/
theorem FileClock.meetsTrivialClock (fc : FileClock) : Clock.MeetsTrivialClock fc.clock :=
  provided_meetsTrivialClock fc.clock rfl (by
    simp only [FileClock.clock]
    decide)

/-- `operator<<(os, t)` for `file_time` ([time.clock.file.nonmembers]/1): formatted
through the base clock as `format(os.getloc(), "{:L%F %T}", t)`. -/
def streamOutFile (fc : FileClock) (os : OStream) (t : Int) : OStream :=
  streamOutSys os (fc.toBase t)

/-- `from_stream` for `file_time` ([time.clock.file.nonmembers]/2). -/
def fromStreamFile (p : Parser TimePoint) (is : IStream) (fmt : String) (tp : TimePoint)
    (abbrevArg : OutArg String) (offset : OutArg Int) : FromStreamResult TimePoint :=
  CppStd.Time.Part02.fromStream p (fun v _ => v) is fmt tp abbrevArg offset

/-! ## [time.clock.steady], [time.clock.hires], [time.clock.local] -/

/-- `steady_clock` ([time.clock.steady]/1): `is_steady = true`, so `t1 <= t2` is
always `true` for calls `t1` before `t2` ([time.clock.req]); the time between
ticks is constant. -/
structure SteadyClock where
  /-- The tick period. -/
  period : Ratio
  /-- The period is a valid `ratio`. -/
  period_valid : Ratio.Valid period
  /-- `steady_clock::now()`: the reading of the `i`-th call, in ticks. -/
  ticks : Nat → Int
  /-- The readings never decrease: the property that makes the clock steady. -/
  mono : ∀ i j, i ≤ j → ticks i ≤ ticks j

/-- The `Clock` of a `steady_clock`. -/
def SteadyClock.clock (sc : SteadyClock) : Clock where
  id := .steady
  rep := .longLong
  period := sc.period
  period_valid := sc.period_valid
  isSteady := true
  throwsNow := false
  now i := TimePoint.ofType .steady ⟨.longLong, sc.period⟩ (sc.ticks i)
  now_clock i := rfl
  now_duration i := ⟨rfl, rfl⟩
  isSteady_sound _ i j hij := sc.mono i j hij

/-- [time.clock.steady]/1: for a steady clock, `t1 <= t2` whenever `t1` is
observed before `t2`, as time points. -/
theorem SteadyClock.le (sc : SteadyClock) (i j : Nat) (h : i ≤ j) :
    TimePoint.leTP (sc.clock.now i) (sc.clock.now j) = true :=
  Clock.steady_le (c := sc.clock) rfl i j h

/-- [time.clock.hires]/1: `high_resolution_clock` denotes the provided clock
with the shortest period, and is otherwise a synonym for `steady_clock` or
`system_clock`. -/
structure HighResolutionClock where
  /-- The clock it is a synonym of. -/
  base : Clock
  /-- The base is `system_clock` or `steady_clock`. -/
  base_mem : base.id = .system ∨ base.id = .steady
  /-- Its period is not longer than the period of any other provided clock. -/
  shortest : ∀ c : Clock, c.id ∈ providedClocks → c.id = base.id ∨
    Dur.ltDur (Dur.ofDurType base.duration 1) (Dur.ofDurType c.duration 1) = true ∨
      Dur.eqDur (Dur.ofDurType base.duration 1) (Dur.ofDurType c.duration 1) = true

/-! ## `local_t` -/

/-- `local_seconds` ([time.clock.local]/1). -/
def localSeconds (c : Int) : TimePoint := localTime DurType.seconds c
/-- `local_days` ([time.clock.local]/1). -/
def localDays (c : Int) : TimePoint := localTime DurType.days c

#guard (localSeconds 0).clock = .local
#guard (localDays 3).timeSinceEpoch.count = 3
#guard (localSeconds 5) = TimePoint.ofType .local DurType.seconds 5

/-! ## [time.clock.cast]: `clock_time_conversion` and `clock_cast` -/

/-- A specialization of `clock_time_conversion<DestClock, SourceClock>`
([time.clock.conv]/1): a const `operator()` taking a `time_point<SourceClock,
Duration>` and returning a `time_point<DestClock, OtherDuration>` representing
an equivalent point in time; `none` models "not well-formed" for the
constrained specializations that are ill-formed. -/
structure ClockConv where
  /-- `DestClock`. -/
  dest : ClockId
  /-- `SourceClock`. -/
  src : ClockId
  /-- `operator()(t)`. -/
  conv : TimePoint → Option TimePoint
  /-- The result is a `time_point<DestClock, OtherDuration>`. -/
  dest_clock : ∀ tp v, tp.clock = src → conv tp = some v → v.clock = dest
  /-- Every time point of `SourceClock` is convertible. -/
  src_clock : ∀ tp, tp.clock = src → (conv tp).isNone = false

/-- [time.clock.conv]/1: a program may specialize `clock_time_conversion` if at
least one of the template parameters is a user-defined clock type. -/
def mayUserSpecialize (dest src : ClockId) : Bool :=
  dest == .user 0 || src == .user 0

#guard mayUserSpecialize .system (.user 0) = true
#guard mayUserSpecialize .system .utc = false

/-- [time.clock.cast.id]/1-3: the identity specializations
`clock_time_conversion<Clock, Clock>`, `<system_clock, system_clock>` and
`<utc_clock, utc_clock>` return `t`. -/
def ctcId (c : ClockId) : ClockConv :=
  ⟨c, c, fun tp => some tp, fun _ _ htp h => by cases h; exact htp, fun _ _ => rfl⟩

theorem ctcId_conv (c : ClockId) (tp : TimePoint) : (ctcId c).conv tp = some tp := rfl

/-- [time.clock.cast.sys.utc]/1: `clock_time_conversion<utc_clock, system_clock>`
returns `utc_clock::from_sys(t)` (seconds precision). -/
def ctcUtcSys (uc : UtcClock) : ClockConv :=
  ⟨.utc, .system, fun tp => some (utcSeconds (uc.fromSys ((Dur.durCast DurType.seconds tp.d).count))),
    fun _ _ _ h => by cases h; rfl, fun _ _ => rfl⟩

/-- [time.clock.cast.sys.utc]/2: `clock_time_conversion<system_clock, utc_clock>`
returns `utc_clock::to_sys(t)`. -/
def ctcSysUtc (uc : UtcClock) : ClockConv :=
  ⟨.system, .utc, fun tp => some (sysSeconds (uc.toSys ((Dur.durCast DurType.seconds tp.d).count))),
    fun _ _ _ h => by cases h; rfl, fun _ _ => rfl⟩

/-- Composing the two conversions on a `sys_seconds` is the identity
([time.clock.utc.members]/2-3). -/
theorem ctcSysUtc_ctcUtcSys (uc : UtcClock) (t : Int) :
    (ctcSysUtc uc).conv (Option.getD ((ctcUtcSys uc).conv (sysSeconds t)) (sysSeconds 0)) =
      some (sysSeconds t) := by
  simp only [ctcSysUtc, ctcUtcSys, UtcClock.toSys, UtcClock.fromSys, sysSeconds, sysTime, utcSeconds, utcTime,
    TimePoint.ofType, Dur.ofDurType, Option.getD_some, Option.some.injEq]
  rw [durCast_ofRaw _ _ (by decide), durCast_ofRaw _ _ (by decide)]
  exact congrArg sysSeconds (toSys_fromSys uc.table.increasing t)

/-- [time.clock.cast.sys]/1-2: `clock_time_conversion<system_clock, SourceClock>`
returns `SourceClock::to_sys(t)` and `clock_time_conversion<DestClock, system_clock>`
returns `DestClock::from_sys(t)` when well-formed. -/
def ctcToSys (src : ClockId) (toSys' : TimePoint → Option TimePoint)
    (h : ∀ tp v, toSys' tp = some v → v.clock = .system)
    (total : ∀ tp, tp.clock = src → (toSys' tp).isNone = false) : ClockConv :=
  ⟨.system, src, toSys', fun _ _ _ hc => h _ _ hc, total⟩

/-- [time.clock.cast.sys]/1-2: `clock_time_conversion<DestClock, system_clock>`
returns `DestClock::from_sys(t)` when well-formed. -/
def ctcFromSys (dest : ClockId) (fromSys' : TimePoint → Option TimePoint)
    (h : ∀ tp v, fromSys' tp = some v → v.clock = dest)
    (total : ∀ tp, tp.clock = .system → (fromSys' tp).isNone = false) : ClockConv :=
  ⟨dest, .system, fromSys', fun _ _ _ hc => h _ _ hc, total⟩

/-- [time.clock.cast.utc]/1-2: `clock_time_conversion<utc_clock, SourceClock>`
returns `SourceClock::to_utc(t)` and `clock_time_conversion<DestClock, utc_clock>`
returns `DestClock::from_utc(t)`. -/
def ctcFromUtc (dest : ClockId) (fromUtc : TimePoint → Option TimePoint)
    (h : ∀ tp v, fromUtc tp = some v → v.clock = dest)
    (total : ∀ tp, tp.clock = .utc → (fromUtc tp).isNone = false) : ClockConv :=
  ⟨dest, .utc, fromUtc, fun _ _ _ hc => h _ _ hc, total⟩

/-- [time.clock.cast.utc]/1-2: `clock_time_conversion<utc_clock, SourceClock>`
returns `SourceClock::to_utc(t)` when well-formed. -/
def ctcToUtc (src : ClockId) (toUtc : TimePoint → Option TimePoint)
    (h : ∀ tp v, toUtc tp = some v → v.clock = .utc)
    (total : ∀ tp, tp.clock = src → (toUtc tp).isNone = false) : ClockConv :=
  ⟨.utc, src, toUtc, fun _ _ _ hc => h _ _ hc, total⟩

/-- The composition `to` after `from` of two conversions, when both are well-formed. -/
def ClockConv.comp (f : ClockConv) (to : ClockConv) (tp : TimePoint) : Option TimePoint :=
  Option.bind (f.conv tp) to.conv

theorem ClockConv.comp_clock (f : ClockConv) (to : ClockConv)
    (hf : f.dest = to.src) (tp : TimePoint) (htp : tp.clock = f.src) (v : TimePoint)
    (h : f.comp to tp = some v) : v.clock = to.dest := by
  simp only [ClockConv.comp] at h
  obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.mp h
  exact to.dest_clock w v (hf ▸ f.dest_clock tp w htp hw) hv

/-- The first `some` of a list of alternatives; `none` if there is none. -/
def firstSome : List (Option TimePoint) → Option TimePoint
  | [] => none
  | some v :: _ => some v
  | none :: l => firstSome l

/-- A value produced by `firstSome` is one of the alternatives. -/
theorem firstSome_mem {l : List (Option TimePoint)} {v : TimePoint} (h : firstSome l = some v) :
    some v ∈ l := by
  induction l with
  | nil => simp [firstSome] at h
  | cons o l ih =>
    cases o with
    | some a => simp only [firstSome, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    | none => simp only [firstSome] at h; exact List.mem_cons_of_mem _ (ih h)

/-- `clock_cast<DestClock>(t)` ([time.clock.cast.fn]/1): tries, in order, the
direct conversion `clock_time_conversion<DestClock, SourceClock>{}(t)`, the
conversion through `system_clock`, the conversion through `utc_clock`, and the
conversion through `system_clock` then `utc_clock`; the first well-formed
(`some`) one is used. -/
def clockCast (srcToDest srcToSys sysToDest srcToUtc utcToDest sysToUtc : ClockConv)
    (tp : TimePoint) : Option TimePoint :=
  firstSome [srcToDest.conv tp, srcToSys.comp sysToDest tp, srcToUtc.comp utcToDest tp,
    Option.bind (srcToSys.comp sysToUtc tp) utcToDest.conv]

/-- The result of `clock_cast<DestClock>` is a `time_point<DestClock>`: it comes
from the direct conversion, the conversion through `system_clock`, the
conversion through `utc_clock`, or the conversion through both. -/
theorem clockCast_clock (srcToDest srcToSys sysToDest srcToUtc utcToDest sysToUtc : ClockConv)
    (hd1 : srcToSys.dest = sysToDest.src) (hd2 : srcToUtc.dest = utcToDest.src)
    (hd3 : srcToSys.dest = sysToUtc.src) (hd4 : sysToUtc.dest = utcToDest.src)
    (tp : TimePoint) (hsrc : tp.clock = srcToDest.src ∧ tp.clock = srcToSys.src ∧ tp.clock = srcToUtc.src)
    (v : TimePoint) (h : clockCast srcToDest srcToSys sysToDest srcToUtc utcToDest sysToUtc tp = some v) :
    v.clock = utcToDest.dest ∨ v.clock = sysToDest.dest ∨ v.clock = srcToDest.dest := by
  rcases hsrc with ⟨h1, h2, h3⟩
  have hm := firstSome_mem h
  simp only [clockCast, List.mem_cons, Option.some.injEq] at hm
  rcases hm with hm | hm | hm | hm | hm
  · exact Or.inr (Or.inr (srcToDest.dest_clock tp v h1 hm.symm))
  · exact Or.inr (Or.inl (ClockConv.comp_clock srcToSys sysToDest hd1 tp h2 v hm.symm))
  · exact Or.inl (ClockConv.comp_clock srcToUtc utcToDest hd2 tp h3 v hm.symm)
  · obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.mp hm.symm
    exact Or.inl (utcToDest.dest_clock w v
      (hd4 ▸ ClockConv.comp_clock srcToSys sysToUtc hd3 tp h2 w hw) hv)
  · exact absurd hm (by simp)

#guard clockCast (ctcId .system) (ctcId .system) (ctcId .system) (ctcId .system) (ctcId .system) (ctcId .system)
    (sysSeconds 1) = some (sysSeconds 1)
#guard clockCast (ctcSysUtc ⟨leapTable, fun _ => 0, false, by simp⟩) (ctcId .system) (ctcId .system)
    (ctcId .utc) (ctcId .utc) (ctcId .system) (utcSeconds 2) = some (sysSeconds 2)

-- [time.clock.cast.fn]/2 example: `clock_cast<utc_clock>(sys_seconds{sys_days{1970y/January/1}})`
-- is `0s` and for 2000-01-01 it is `946'684'822s`.
#guard (ctcUtcSys ⟨leapTable, fun _ => 0, false, by simp⟩).conv (sysSeconds 0) = some (utcSeconds 0)
#guard (ctcUtcSys ⟨leapTable, fun _ => 0, false, by simp⟩).conv (sysSeconds 946684800) = some (utcSeconds 946684822)

/-- The `clock_time_conversion<tai_clock, utc_clock>` specialization is
`tai_clock::from_utc` ([time.clock.tai.overview]/1). -/
def ctcTaiFromUtc : ClockConv :=
  ⟨.tai, .utc, fun tp => some (utcToTai tp),
    fun _ _ _ hv => by have h2 := Option.some.inj hv; subst h2; rfl, fun _ _ => rfl⟩

/-- The `clock_time_conversion<utc_clock, tai_clock>` specialization is `tai_clock::to_utc`. -/
def ctcUtcFromTai : ClockConv :=
  ⟨.utc, .tai, fun tp => some (taiToUtc tp),
    fun _ _ _ hv => by have h2 := Option.some.inj hv; subst h2; rfl, fun _ _ => rfl⟩

/-- The two are inverse on seconds-precision values. -/
theorem ctcTai_roundTrip (c : Int) :
    ctcTaiFromUtc.comp ctcUtcFromTai (taiTime DurType.seconds c) = some (utcTime DurType.seconds c) := by
  simp only [ClockConv.comp, ctcTaiFromUtc, ctcUtcFromTai, Option.bind_some]
  exact congrArg some (taiToUtc_utcToTai' c)

/-- Composing the other way round on a `utc_time` gives back the `tai_time`. -/
theorem ctcTai_roundTrip' (c : Int) :
    ctcUtcFromTai.comp ctcTaiFromUtc (utcTime DurType.seconds c) = some (taiTime DurType.seconds c) := by
  simp only [ClockConv.comp, ctcTaiFromUtc, ctcUtcFromTai, Option.bind_some]
  exact congrArg some (utcToTai_taiToUtc c)

end CppStd.Time.Part02
