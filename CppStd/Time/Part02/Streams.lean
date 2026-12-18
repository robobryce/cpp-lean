import CppStd.Time.Part02.Clocks

/-!
# Streaming operators and `from_stream` for particular clocks

This file closes the remaining paragraphs of the clock subclauses: the
*Constraints* and example of `operator<<(sys_time)` ([time.clock.system.nonmembers]),
the leap-second example of `operator<<(utc_time)` ([time.clock.utc.nonmembers]),
the *TrivialClock* paragraphs and examples of `tai_clock` and `gps_clock`
([time.clock.tai], [time.clock.gps]) and the `local_time` streaming functions
([time.clock.local]).
-/

namespace CppStd.Time.Part02

/-! ## `operator<<` and its constraint ([time.clock.system.nonmembers]/1) -/

/-- [time.clock.system.nonmembers]/1, *Constraints*:
`treat_as_floating_point_v<typename Duration::rep>` is `false` and
`Duration{1} < days{1}` is `true` (the duration is fine enough: one tick is
shorter than a day). The same expression is the constraint of
`operator<<(os, local_time)` ([time.clock.local]/2). -/
def streamOutConstraint (D : DurType) : Bool :=
  !treatAsFloatingPoint D.rep && Dur.ltDur (Dur.ofDurType D 1) (Dur.days 1)

/-- The constraint as a requirement: a coarser or floating-point `Duration`
makes `os << tp` ill-formed. -/
def streamOutRequirement (D : DurType) : CppStd.Requirement where
  holds := streamOutConstraint D = true
  onViolation := .illFormed

/-- [time.clock.system.nonmembers]/1 and /3: the constraint holds for `seconds`. -/
theorem streamOutConstraint_seconds : streamOutConstraint DurType.seconds = true := by
  simp only [streamOutConstraint, DurType.seconds, DurType.days, Dur.period, Dur.ty,
    Dur.implicitlyConvertible, treatAsFloatingPoint]
  decide

/-- [time.clock.system.nonmembers]/4: it does not hold for `sys_days`
(`days{1} < days{1}` is `false`), so `operator<<(os, sys_days)` is a different
overload that prints only the date. -/
theorem streamOutConstraint_days : streamOutConstraint DurType.days = false := by
  simp only [streamOutConstraint, DurType.days, Dur.period, Dur.ty, treatAsFloatingPoint]
  decide

/-- A duration coarser than a day does not satisfy the constraint. -/
theorem streamOutConstraint_weeks : streamOutConstraint DurType.weeks = false := by
  simp only [streamOutConstraint, DurType.weeks, DurType.days, Dur.period, Dur.ty,
    treatAsFloatingPoint]
  decide

/-- The `format(os.getloc(), "{:L%F %T}", tp)` part of `operator<<` for a
`sys_time<Duration>` with a non-floating `rep` no coarser than `days`: the
date and the time of day of the time point. -/
def sysFormatter (D : DurType) : Formatter Dur := ⟨fun _ _ d => formatSysDateTime D d.count⟩

/-- [time.clock.system.nonmembers]/2: `operator<<(os, tp)` appends the formatted
time point to the stream and returns the stream. -/
theorem streamOut_sysFormatter (D : DurType) (os : OStream) (tp : TimePoint) :
    streamOut (sysFormatter D) os tp.d = { os with output := os.output ++ formatSysDateTime D tp.d.count } := rfl

-- [time.clock.system.nonmembers]/3 example.
#guard (streamOut (sysFormatter DurType.seconds) {} (Dur.seconds 0)).output = "1970-01-01 00:00:00"
#guard (streamOut (sysFormatter DurType.seconds) {} (Dur.seconds 946684800)).output = "2000-01-01 00:00:00"
#guard (streamOut (sysFormatter DurType.seconds) {} (Dur.seconds 946688523)).output = "2000-01-01 01:02:03"

/-- [time.clock.system.nonmembers]/4–5: `operator<<(os, sys_days)` is
`os << year_month_day{dp}` and returns `os`: only the date is inserted. -/
def streamOutSysDays (os : OStream) (dp : TimePoint) : OStream :=
  { os with output := os.output ++ formatDate (civilFromDays dp.d.count) }

theorem streamOutSysDays_output (os : OStream) (dp : TimePoint) :
    (streamOutSysDays os dp).output = os.output ++ formatDate (civilFromDays dp.d.count) := rfl

-- [time.clock.system.members]/1 example: `sys_days{2000-01-01}` prints as its date.
#guard (streamOutSysDays {} (sysDays 10957)).output = "2000-01-01"

/-! ## `from_stream` and the parsed offset ([time.clock.system.nonmembers]/6) -/

/-- `from_stream(is, fmt, tp, abbrev, offset)` for the clocks whose paragraph
ends with "the parsed offset will be subtracted from the successfully parsed
timestamp prior to assigning that difference to `tp`"
([time.clock.system.nonmembers]/6, [time.clock.utc.nonmembers]/4,
[time.clock.tai.nonmembers]/4, [time.clock.gps.nonmembers]/4,
[time.clock.file.nonmembers]/2). -/
def fromStreamWithOffset (p : Parser TimePoint) (is : IStream) (fmt : String)
    (tp : TimePoint) (abbrevArg : OutArg String) (offset : OutArg Int) : FromStreamResult TimePoint :=
  CppStd.Time.Part02.fromStream p (fun v off => TimePoint.subDur v (Dur.seconds off)) is fmt tp abbrevArg offset

/-- On success the parsed offset (in `minutes`) is subtracted from the parsed
timestamp before it is assigned to `tp`. -/
theorem fromStreamWithOffset_sub (p : Parser TimePoint) (is : IStream) (fmt : String)
    (r : Parsed TimePoint) (tp : TimePoint) (abbrevArg : OutArg String) (offset : OutArg Int)
    (h : p.run is fmt = some r) :
    (fromStreamWithOffset p is fmt tp abbrevArg offset).tp =
      TimePoint.subDur r.value (Dur.seconds (r.offset.getD 0)) := by
  simp only [fromStreamWithOffset, fromStream, h]

/-- The failure case sets `failbit` and leaves `tp` alone. -/
theorem fromStreamWithOffset_fail (p : Parser TimePoint) (is : IStream) (fmt : String)
    (tp : TimePoint) (abbrevArg : OutArg String) (offset : OutArg Int) (h : p.run is fmt = none) :
    fromStreamWithOffset p is fmt tp abbrevArg offset = ⟨is.setFail, tp, abbrevArg, offset⟩ := by
  simp only [fromStreamWithOffset, fromStream, h]

/-! ## [time.clock.local]: `local_time` streaming -/

/-- [time.clock.local]/2–4: `operator<<(os, lt)` has the *Constraints* that
`os << sys_time<Duration>{lt.time_since_epoch()}` is a valid expression, i.e.
the constraint of [time.clock.system.nonmembers]/1 for `Duration`, and the
*Effects* `os << sys_time<Duration>{lt.time_since_epoch()}`; `os` is returned. -/
def streamOutLocal (os : OStream) (lt : TimePoint) : OStream :=
  streamOut (sysFormatter lt.d.ty) os lt.d

/-- [time.clock.local]/2: the *Constraints* is that `os <<
sys_time<Duration>{lt.time_since_epoch()}` is well-formed, i.e. the constraint
of [time.clock.system.nonmembers]/1 for the `sys_time` built from `lt`. -/
theorem streamOutLocal_constraint_eq (lt : TimePoint) :
    (streamOutRequirement (sysTime lt.d.ty lt.d.count).d.ty).holds ↔
      (streamOutRequirement lt.d.ty).holds := Iff.rfl

theorem streamOutLocal_output (os : OStream) (lt : TimePoint) :
    (streamOutLocal os lt).output = os.output ++ formatSysDateTime lt.d.ty lt.d.count := rfl

/-- [time.clock.local]/3–4: the inserted text is that of the `sys_time` with the
same `time_since_epoch()`. -/
theorem streamOutLocal_eq_sys (os : OStream) (lt : TimePoint) :
    streamOutLocal os lt = streamOut (sysFormatter lt.d.ty) os (sysTime lt.d.ty lt.d.count).d := rfl

-- `local_seconds{2000-01-01 01:02:03}` prints like the `sys_seconds` of [time.clock.system.nonmembers]/3.
#guard (streamOutLocal {} (localSeconds 946688523)).output = "2000-01-01 01:02:03"
#guard (streamOutLocal {} (localSeconds 0)).output = "1970-01-01 00:00:00"
-- `operator<<` is unavailable for a `local_days` or `local_weeks`: the constraint fails.
#guard streamOutConstraint (localDays 3).d.ty = false
#guard streamOutConstraint DurType.weeks = false

/-- [time.clock.local]/5–6: `from_stream(is, fmt, tp, abbrev, offset)` for a
`local_time`. Unlike the other clocks, the paragraph has no sentence
subtracting the parsed offset: a parsed `%Z` goes to `*abbrev`, a parsed `%z`
to `*offset`, and `tp` is the parsed timestamp itself. -/
def fromStreamLocal (p : Parser TimePoint) (is : IStream) (fmt : String) (tp : TimePoint)
    (abbrevArg : OutArg String) (offset : OutArg Int) : FromStreamResult TimePoint :=
  CppStd.Time.Part02.fromStream p (fun v _ => v) is fmt tp abbrevArg offset

/-- On success `tp` is the parsed value, with the parsed offset *not*
subtracted (contrast [time.clock.system.nonmembers]/6). -/
theorem fromStreamLocal_noOffset (p : Parser TimePoint) (is : IStream) (fmt : String)
    (r : Parsed TimePoint) (tp : TimePoint) (abbrevArg : OutArg String) (offset : OutArg Int)
    (h : p.run is fmt = some r) :
    (fromStreamLocal p is fmt tp abbrevArg offset).tp = r.value ∧
      (fromStreamLocal p is fmt tp abbrevArg offset).is = is := by
  simp only [fromStreamLocal, fromStream, h, IStream.setFail_fail]
  constructor <;> trivial

/-- A parsed `%z` is still stored in `*offset` when `offset` is non-null. -/
theorem fromStreamLocal_offset (p : Parser TimePoint) (is : IStream) (fmt : String)
    (r : Parsed TimePoint) (tp : TimePoint) (abbrevArg : OutArg String) (o : Int)
    (h : p.run is fmt = some r) :
    (fromStreamLocal p is fmt tp abbrevArg (some o)).offset = some (r.offset.getD 0) := by
  simp only [fromStreamLocal, fromStream, h, OutArg.assign, Option.isNone_some, Bool.false_eq_true, if_false]

/-- If the parse fails, `failbit` is set and `tp` is not modified. -/
theorem fromStreamLocal_fail (p : Parser TimePoint) (is : IStream) (fmt : String)
    (tp : TimePoint) (abbrevArg : OutArg String) (offset : OutArg Int) (h : p.run is fmt = none) :
    (fromStreamLocal p is fmt tp abbrevArg offset).is.failbit = true ∧
      (fromStreamLocal p is fmt tp abbrevArg offset).tp = tp := by
  simp only [fromStreamLocal, fromStream, h, IStream.setFail_fail]
  constructor <;> trivial

/-! ## [time.clock.utc.nonmembers]/2: the leap second example -/

/-- The insertion instants of the model's table in milliseconds. -/
def leapInstantsMs : List Int := leapInstants.map (fun s => s * 1000)

theorem leapInstantsMs_increasing : increasing leapInstantsMs = true := by decide

/-- `from_sys` at a resolution of `tick` ticks per second. -/
def fromSysAt (L : List Int) (tick : Int) (t : Int) : Int := t + tick * cnt L t

/-- Whether the `utc_time` instant `u`, counted in ticks of `tick` per second,
is during a positive leap second insertion: `u` lies strictly between
`from_sys(s - 1)`, the last tick before the insertion, and `from_sys(s)`,
the first tick after it, for an insertion instant `s` of the table. -/
def inGapAt (L : List Int) (tick : Int) (u : Int) : Bool :=
  L.any (fun s => decide (fromSysAt L tick (s - 1) < u ∧ u < fromSysAt L tick s))

/-- `%T` with a sub-second precision: `hh:mm:ss.mmm`; the second field of a
leap second is `60` ([time.format.spec], `%S`). -/
def formatTimeMs (ms : Int) : String :=
  let whole := ms / 1000
  let frac := (ms % 1000).toNat
  let pad3 (n : Nat) : String := toString (n / 100) ++ toString (n / 10 % 10) ++ toString (n % 10)
  pad2 (whole / 3600).toNat ++ ":" ++ pad2 ((whole / 60) % 60).toNat ++ ":" ++ pad2 (whole % 60).toNat ++
    "." ++ pad3 frac

/-- `format(os.getloc(), "{:L%F %T}", u)` for a `utc_time` of `tick` ticks per
second: the UTC date of `u` (the date of the `sys_time` it converts back to,
which during a leap second is the second before the insertion) and the time of
day counted from the start of that UTC day; during a leap second the time of
day is `23:59:60` followed by the fractions of the next second. -/
def formatUtcAt (L : List Int) (tick : Int) (u : Int) : String :=
  let sys := u - tick * cnt L u
  let day := sys / (tick * 86400)
  let dayStart := day * (tick * 86400)
  formatDate (civilFromDays day) ++ " " ++
    (let s := u - fromSysAt L tick dayStart
     if tick * 86400 ≤ s then "23:59:60" ++ (formatTimeMs s).drop 8 else formatTimeMs s)

/-- The `sys_time` of the example: `sys_days{July/1/2015} - 500ms`, in
milliseconds. -/
def utcExampleSys : Int := daysFromCivil ⟨2015, 7, 1⟩ * 86400000 - 500

/-- `u = clock_cast<utc_clock>(t)` for the example's `t`. -/
def utcExampleStart : Int := fromSysAt leapInstantsMs 1000 utcExampleSys

/-- The `i`-th value of `u` in the loop `for (auto i = 0; i < 8; ++i, u += 250ms)`. -/
def utcExample (i : Nat) : Int := utcExampleStart + 250 * i

/-- `cout << u << " UTC\\n"` for the `i`-th iteration. -/
def utcExampleLine (i : Nat) : String := formatUtcAt leapInstantsMs 1000 (utcExample i) ++ " UTC"

/-- [time.clock.utc.nonmembers]/2 example: the eight lines produced by the loop.
The leap second inserted on 2015-06-30 is printed as `23:59:60.000` through
`23:59:60.750`. -/
theorem utcExample_output :
    (List.range 8).map utcExampleLine =
      ["2015-06-30 23:59:59.500 UTC", "2015-06-30 23:59:59.750 UTC", "2015-06-30 23:59:60.000 UTC",
       "2015-06-30 23:59:60.250 UTC", "2015-06-30 23:59:60.500 UTC", "2015-06-30 23:59:60.750 UTC",
       "2015-07-01 00:00:00.000 UTC", "2015-07-01 00:00:00.250 UTC"] := by decide

/-- The first `u` is half a second before the insertion: not during the leap
second; the converted `sys_time` is the example's `t`. -/
theorem utcExample_not_gap_zero : inGapAt leapInstantsMs 1000 (utcExample 0) = false := by decide

/-- The third value is during the leap second. -/
theorem utcExample_gap_two : inGapAt leapInstantsMs 1000 (utcExample 2) = true := by decide

/-- The sixth value is still during the leap second. -/
theorem utcExample_gap_five : inGapAt leapInstantsMs 1000 (utcExample 5) = true := by decide

/-- The seventh value is the first `utc_time` of 2015-07-01: not during a leap
second. -/
theorem utcExample_six_not_gap : inGapAt leapInstantsMs 1000 (utcExample 6) = false := by decide

/-- At the leap second the `sys_time` image is the second before the insertion. -/
theorem utcExample_two_sys : utcExample 2 - 1000 * cnt leapInstantsMs (utcExample 2) =
    daysFromCivil ⟨2015, 7, 1⟩ * 86400000 - 1000 := by decide

/-- Sub-second values before the insertion are exactly `t + 25s` of leap
seconds: `clock_cast<utc_clock>` of the example's `t` is `23:59:59.500` in
UTC time. -/
theorem utcExampleStart_eq : utcExampleStart = daysFromCivil ⟨2015, 7, 1⟩ * 86400000 + 24500 := by decide

/-! ## [time.clock.tai.overview]/2 and [time.clock.gps.overview]/2: *TrivialClock* -/

/-- A clock whose `now()` is derived from `utc_clock::now()` through an
`from_utc` that shifts the seconds count by a fixed `offset`
([time.clock.tai.overview]/2, [time.clock.gps.overview]/2): `tai_clock` and
`gps_clock` are *TrivialClock*s only if the implementation can guarantee that
`now()` does not propagate an exception. -/
structure OffsetClock where
  /-- The clock's identity, `.tai` or `.gps`. -/
  id : ClockId
  /-- `t.time_since_epoch() + offset` is `from_utc(t)`'s count. -/
  offset : Int
  /-- The `utc_clock` whose `now()` is converted. -/
  utc : UtcClock
  /-- Whether `utc_clock::now()` may propagate an exception. It is
  `from_sys(system_clock::now())`, and `system_clock::now()` may throw, which
  is why the notes of [time.clock.tai.overview]/2 and [time.clock.gps.overview]/2
  say `noexcept(from_utc(utc_clock::now()))` is `false`. -/
  utcNowThrows : Bool

/-- `from_utc(t)` for an offset clock: `t.time_since_epoch() + offset` in the
common type of the duration and `seconds`. -/
def offsetFromUtc (id : ClockId) (k : Int) (tp : TimePoint) : TimePoint :=
  let ct := Dur.commonType tp.d.ty DurType.seconds
  TimePoint.ofType id ct ((Dur.durCast ct tp.d).count + k)

/-- The `Clock` bundle of an offset clock: a signed arithmetic `rep`, a period
no coarser than `seconds` (seconds here), the `is_steady` of the `utc_clock`,
and `now()` the `from_utc` of `utc_clock::now()`, which propagates an
exception exactly when `utc_clock::now()` does because `from_utc` is
`noexcept`. -/
def OffsetClock.clock (oc : OffsetClock) : Clock where
  id := oc.id
  rep := .longLong
  period := DurType.seconds.period
  period_valid := DurType.seconds_valid
  isSteady := oc.utc.isSteady
  throwsNow := oc.utcNowThrows
  now i := offsetFromUtc oc.id oc.offset (oc.utc.clock.now i)
  now_clock i := rfl
  now_duration i := by
    simp only [offsetFromUtc, TimePoint.ofType, Dur.ofDurType, Dur.ty, utcSeconds, utcTime,
      UtcClock.clock, Dur.commonType_self]
    exact ⟨rfl, trivial⟩
  isSteady_sound h i j hij := by
    have h1 : (oc.utc.clock.now i).timeSinceEpoch.count ≤ (oc.utc.clock.now j).timeSinceEpoch.count :=
      oc.utc.clock.isSteady_sound h i j hij
    rw [UtcClock_now oc.utc i, UtcClock_now oc.utc j] at h1
    show (offsetFromUtc oc.id oc.offset (oc.utc.clock.now i)).d.count ≤
      (offsetFromUtc oc.id oc.offset (oc.utc.clock.now j)).d.count
    simp only [offsetFromUtc, TimePoint.ofType, Dur.ofDurType, Dur.ty, utcSeconds, utcTime,
      UtcClock.clock, Dur.commonType_self]
    rw [durCast_ofRaw _ _ (by decide), durCast_ofRaw _ _ (by decide)]
    simp only [Dur.ofDurType, Dur.count]
    omega

theorem OffsetClock.nowNoexcept (oc : OffsetClock) :
    oc.clock.nowNoexcept = !oc.utcNowThrows := rfl

/-- [time.clock.tai.overview]/2, [time.clock.gps.overview]/2: an offset clock is
not a *TrivialClock* unless `now()` does not propagate an exception; since its
representation is an arithmetic type, this is the only missing requirement. -/
theorem OffsetClock.meetsTrivialClock_iff (oc : OffsetClock) :
    Clock.MeetsTrivialClock oc.clock ↔ oc.utcNowThrows = false := by
  simp only [Clock.MeetsTrivialClock, OffsetClock.nowNoexcept]
  constructor
  · intro h
    cases hb : oc.utcNowThrows with
    | true => rw [hb] at h; exact absurd h (by simp)
    | false => rfl
  · intro h
    exact ⟨rfl, by rw [h]; rfl⟩

/-- The note of [time.clock.tai.overview]/2 and [time.clock.gps.overview]/2: when
`utc_clock::now()` may throw, `noexcept(from_utc(utc_clock::now()))` is `false`
and the clock does not meet the *TrivialClock* requirements. -/
theorem OffsetClock.notTrivialClock (oc : OffsetClock) (h : oc.utcNowThrows = true) :
    ¬ Clock.MeetsTrivialClock oc.clock := fun hm =>
  absurd ((OffsetClock.meetsTrivialClock_iff oc).1 hm) (by rw [h]; exact Bool.noConfusion)

/-- `tai_clock` ([time.clock.tai.overview]): the offset clock whose `from_utc`
adds `378691210s` ([time.clock.tai.members]/3). -/
structure TaiClock where
  /-- The `utc_clock` whose `now()` is converted. -/
  utc : UtcClock
  /-- Whether `utc_clock::now()` may propagate an exception. -/
  utcNowThrows : Bool

/-- `tai_clock` as an offset clock. -/
def TaiClock.toOffset (tc : TaiClock) : OffsetClock :=
  { id := .tai, offset := 378691210, utc := tc.utc, utcNowThrows := tc.utcNowThrows }

/-- The `Clock` of `tai_clock`. -/
def TaiClock.clock (tc : TaiClock) : Clock := tc.toOffset.clock

/-- [time.clock.tai.overview]/2: `tai_clock` is a *TrivialClock* iff the
implementation guarantees that `now()` does not throw. -/
theorem TaiClock.meetsTrivialClock_iff (tc : TaiClock) :
    Clock.MeetsTrivialClock tc.clock ↔ tc.utcNowThrows = false :=
  OffsetClock.meetsTrivialClock_iff tc.toOffset

/-- [time.clock.tai.members]/1: `tai_clock::now()` is `from_utc(utc_clock::now())`,
the same reading as `taiNow`. -/
theorem TaiClock.now_eq (tc : TaiClock) (i : Nat) : tc.clock.now i = taiNow tc.utc i := rfl

/-- `gps_clock` ([time.clock.gps.overview]): the offset clock whose `from_utc`
subtracts `315964809s` ([time.clock.gps.members]/3). -/
structure GpsClock where
  /-- The `utc_clock` whose `now()` is converted. -/
  utc : UtcClock
  /-- Whether `utc_clock::now()` may propagate an exception. -/
  utcNowThrows : Bool

/-- `gps_clock` as an offset clock. -/
def GpsClock.toOffset (gc : GpsClock) : OffsetClock :=
  { id := .gps, offset := -315964809, utc := gc.utc, utcNowThrows := gc.utcNowThrows }

/-- The `Clock` of `gps_clock`. -/
def GpsClock.clock (gc : GpsClock) : Clock := gc.toOffset.clock

/-- [time.clock.gps.overview]/2: `gps_clock` is a *TrivialClock* iff the
implementation guarantees that `now()` does not throw. -/
theorem GpsClock.meetsTrivialClock_iff (gc : GpsClock) :
    Clock.MeetsTrivialClock gc.clock ↔ gc.utcNowThrows = false :=
  OffsetClock.meetsTrivialClock_iff gc.toOffset

/-- [time.clock.gps.members]/1: `gps_clock::now()` is `from_utc(utc_clock::now())`,
the same reading as `gpsNow`. -/
theorem GpsClock.now_eq (gc : GpsClock) (i : Nat) : gc.clock.now i = gpsNow gc.utc i := rfl

/-- [time.clock.tai.overview]/2 and [time.clock.gps.overview]/2, notes: with the
note's premise that `utc_clock::now()` may throw, neither clock is a
*TrivialClock*. -/
theorem OffsetClock.note (oc : OffsetClock) (h : oc.utcNowThrows = true) :
    oc.clock.nowNoexcept = false := by simp only [OffsetClock.nowNoexcept, h, Bool.not_true]

/-- The `clock_time_conversion<gps_clock, utc_clock>` specialization is
`gps_clock::from_utc` ([time.clock.gps.overview]/1). -/
def ctcGpsFromUtc : ClockConv :=
  ⟨.gps, .utc, fun tp => some (utcToGps tp),
    fun _ _ _ hv => by have h2 := Option.some.inj hv; subst h2; rfl, fun _ _ => rfl⟩

/-- `%F %T` of a `tai_time`: the date and time of day of `t.time_since_epoch()`
counted from the TAI epoch 1958-01-01 00:00:00 ([time.clock.tai.overview]/1). -/
def formatTai (tp : TimePoint) : String :=
  formatSysDateTime DurType.seconds ((Dur.durCast DurType.seconds tp.d).count + daysFromCivil ⟨1958, 1, 1⟩ * 86400)

/-- `%F %T` of a `gps_time`: counted from the GPS epoch, the first Sunday of
January 1980, 1980-01-06 ([time.clock.gps.overview]/1). -/
def formatGps (tp : TimePoint) : String :=
  formatSysDateTime DurType.seconds ((Dur.durCast DurType.seconds tp.d).count + daysFromCivil ⟨1980, 1, 6⟩ * 86400)

/-- `%Z`: the time zone abbreviation the formatted time point is stamped with. -/
def formatStamped (zone : String) (text : String) : String := text ++ " " ++ zone

/-- The `utc_clock` of the examples: the model's leap second table. -/
def exampleUtc : UtcClock := ⟨leapTable, fun _ => 0, false, by simp⟩

/-- `st = sys_days{2000y/January/1}` of the examples. -/
def exampleSysDays : TimePoint := sysDays 10957

/-- `tt = clock_cast<tai_clock>(st)` ([time.clock.tai.nonmembers]/2 example):
`sys -> utc -> tai`. -/
def taiExample : Option TimePoint := (ctcUtcSys exampleUtc).comp ctcTaiFromUtc exampleSysDays

/-- `gt = clock_cast<gps_clock>(st)` ([time.clock.gps.nonmembers]/2 example):
`sys -> utc -> gps`. -/
def gpsExample : Option TimePoint := (ctcUtcSys exampleUtc).comp ctcGpsFromUtc exampleSysDays

/-- `format("{0:%F %T %Z} == {1:%F %T %Z}\n", st, tt)` of the examples. -/
def formatZoneEq (z0 z1 : String) (st : TimePoint) (tt : TimePoint) : String :=
  formatStamped z0 (formatSysDateTime DurType.seconds st.d.count) ++ " == " ++ formatStamped z1 (formatTai tt)

-- [time.clock.tai.nonmembers]/2 example: `st` and `tt` print as
-- `2000-01-01 00:00:00 UTC == 2000-01-01 00:00:32 TAI`
-- (22 leap seconds plus the 10s offset, [time.clock.tai.overview]/1).
#guard taiExample.map (formatZoneEq "UTC" "TAI" (sysSeconds 946684800)) =
  some "2000-01-01 00:00:00 UTC == 2000-01-01 00:00:32 TAI"
-- `tt.time_since_epoch()` is `946'684'822s + 378691210s`.
#guard taiExample.map (fun tp => tp.timeSinceEpoch.count) = some (946684822 + 378691210)

-- [time.clock.gps.nonmembers]/2 example: `st` and `gt` print as
-- `2000-01-01 00:00:00 UTC == 2000-01-01 00:00:13 GPS`
-- (the 9 leap seconds inserted between 1970 and 1980 leave GPS 13s behind UTC in 2000).
#guard gpsExample.map (fun gt => formatStamped "UTC" (formatSysDateTime DurType.seconds (sysSeconds 946684800).d.count) ++
    " == " ++ formatStamped "GPS" (formatGps gt)) =
  some "2000-01-01 00:00:00 UTC == 2000-01-01 00:00:13 GPS"
-- `gt.time_since_epoch()` is `946'684'822s - 315964809s`.
#guard gpsExample.map (fun tp => tp.timeSinceEpoch.count) = some (946684822 - 315964809)

/-- The TAI epoch is `4383` days before 1970-01-01, so `formatTai` prints the
TAI wall-clock time ([time.clock.tai.overview]/1). -/
theorem formatTai_epoch : daysFromCivil ⟨1958, 1, 1⟩ = -4383 := by decide

/-- The GPS epoch 1980-01-06 is `3657` days after 1970-01-01. -/
theorem formatGps_epoch : daysFromCivil ⟨1980, 1, 6⟩ = 3657 := by decide

end CppStd.Time.Part02
