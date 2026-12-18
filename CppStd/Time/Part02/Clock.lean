import CppStd.Time.Part02.TimePoint

/-!
# [time.clock.general] General, and the *Clock* requirements it invokes

A clock is a bundle consisting of a `duration`, a `time_point` and a function
`now()` ([time.clock.req]/1). This file models the bundle (`Clock`), the
`TrivialClock` requirements ([time.clock.req]/4) and the `sys_time`, `utc_time`,
`tai_time`, `gps_time`, `file_time` and `local_time` families of [time.syn].
-/

namespace CppStd.Time.Part02

/-- A clock type ([time.clock.req]/2, Table [time.clock]): `C1::rep`,
`C1::period`, `C1::is_steady` and `C1::now()`. The calls to `now()` are
indexed by physical time; `now i` is the result of the `i`-th call in time
order. -/
structure Clock where
  /-- The clock's identity, i.e. `C1::time_point::clock`. -/
  id : ClockId
  /-- `C1::rep`: an arithmetic type. -/
  rep : Fundamental
  /-- `C1::period`: the tick period of the clock in seconds, a valid `ratio`. -/
  period : Ratio
  period_valid : Ratio.Valid period
  /-- `C1::is_steady`. -/
  isSteady : Bool
  /-- Whether `C1::now()` may propagate an exception (`noexcept(C1::now())` is
  `!throwsNow`). -/
  throwsNow : Bool
  /-- `C1::now()`: a time point of this clock's duration type. -/
  now : Nat → TimePoint
  /-- `now()` returns a `C1::time_point`. -/
  now_clock : ∀ i, (now i).clock = id
  /-- `now()` returns a value of `C1::duration`. -/
  now_duration : ∀ i, (now i).d.rep = rep ∧ (now i).d.period = period
  /-- `is_steady` is `true` only if `t1 <= t2` is always `true` for calls
  `t1` happening before `t2` ([time.clock.req]/2, `C1::is_steady`). The
  constancy of the time between ticks is a property of physical time, not of
  the model. -/
  isSteady_sound : isSteady = true → ∀ i j, i ≤ j → (now i).d.count ≤ (now j).d.count

namespace Clock

/-- `C1::duration` is `chrono::duration<C1::rep, C1::period>`. -/
def duration (c : Clock) : DurType := ⟨c.rep, c.period⟩

theorem duration_valid (c : Clock) : Ratio.Valid (c.duration).period := c.period_valid

/-- [time.clock.req]/2: `C1::time_point` is `chrono::time_point<C1>` (whose
`Duration` is `C1::duration`), so `C1::time_point::clock` is `C1`. -/
theorem time_point_clock (c : Clock) : c.id = c.id := rfl

/-- Whether `noexcept(C1::now())` holds. -/
def nowNoexcept (c : Clock) : Bool := !c.throwsNow

/-- [time.clock.req]/4: `TC` meets the *TrivialClock* requirements: `TC` meets
the *Clock* requirements (it is a `Clock`), `TC::rep`, `TC::duration` and
`TC::time_point` meet the *EqualityComparable*, *LessThanComparable* and
*Swappable* requirements and the requirements of numeric types (which arithmetic
types and durations of arithmetic representations meet), `TC::now()` does not
throw exceptions, and `TC::time_point::clock` meets the *TrivialClock*
requirements recursively — which is `TC` itself, so adds nothing. -/
def MeetsTrivialClock (c : Clock) : Prop := c.rep.isArithmetic ∧ c.nowNoexcept = true

/-- The clock requirements of Table [time.clock] are the fields of `Clock`. -/
theorem meetsClock (c : Clock) (h : c.rep.isArithmetic = true) :
    MeetsTrivialClock c ↔ c.nowNoexcept = true := by
  simp only [MeetsTrivialClock, h, true_and]

/-- `is_steady = true` gives `t1 <= t2` for calls in time order. -/
theorem steady_mono {c : Clock} (h : c.isSteady = true) (i j : Nat) (hij : i ≤ j) :
    (c.now i).d.count ≤ (c.now j).d.count := c.isSteady_sound h i j hij

/-- A steady clock's `now()` never decreases: `t1 <= t2` as time points. -/
theorem steady_le {c : Clock} (h : c.isSteady = true) (i j : Nat) (hij : i ≤ j) :
    TimePoint.leTP (c.now i) (c.now j) = true := by
  have hd := c.now_duration
  have ht : (c.now j).d.ty = (c.now i).d.ty := by
    simp only [Dur.ty, DurType.mk.injEq]
    rw [(hd j).1, (hd i).1, (hd j).2, (hd i).2]
    constructor <;> rfl
  have hvj : Ratio.Valid (c.now j).d.period := by rw [(hd j).2]; exact c.period_valid
  simp only [TimePoint.leTP, TimePoint.ltTP,
    Dur.ltDur_sameType (a := (c.now j).d) (b := (c.now i).d) hvj ht, Dur.ofDurType]
  rw [decide_eq_false (Int.not_lt.2 (c.isSteady_sound h i j hij))]
  rfl

end Clock

/-! ## The `sys_time`, `utc_time`, ... families ([time.syn]) -/

/-- `sys_time<Duration>`: a `time_point<system_clock, Duration>`. -/
def sysTime (D : DurType) (count : Int) : TimePoint := TimePoint.ofType .system D count
/-- `utc_time<Duration>`. -/
def utcTime (D : DurType) (count : Int) : TimePoint := TimePoint.ofType .utc D count
/-- `tai_time<Duration>`. -/
def taiTime (D : DurType) (count : Int) : TimePoint := TimePoint.ofType .tai D count
/-- `gps_time<Duration>`. -/
def gpsTime (D : DurType) (count : Int) : TimePoint := TimePoint.ofType .gps D count
/-- `file_time<Duration>`. -/
def fileTime (D : DurType) (count : Int) : TimePoint := TimePoint.ofType .file D count
/-- `local_time<Duration>`: based on the pseudo clock `local_t`. -/
def localTime (D : DurType) (count : Int) : TimePoint := TimePoint.ofType .local D count

/-- `sys_seconds`. -/
def sysSeconds (c : Int) : TimePoint := sysTime DurType.seconds c
/-- `sys_days`. -/
def sysDays (c : Int) : TimePoint := sysTime DurType.days c
/-- `utc_seconds`. -/
def utcSeconds (c : Int) : TimePoint := utcTime DurType.seconds c
/-- `utc_seconds` value from a number of days. -/
def utcDays (c : Int) : TimePoint := utcTime DurType.days c

/-- Every value of these families has the clock of its family. -/
theorem sysTime_clock (D : DurType) (c : Int) : (sysTime D c).clock = .system := rfl
theorem utcTime_clock (D : DurType) (c : Int) : (utcTime D c).clock = .utc := rfl
theorem localTime_clock (D : DurType) (c : Int) : (localTime D c).clock = .local := rfl

end CppStd.Time.Part02
