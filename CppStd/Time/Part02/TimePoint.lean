import CppStd.Time.Part02.Duration

/-!
# [time.point] Class template `time_point`

`time_point<Clock, Duration>` is modelled by `TimePoint`: the clock it belongs
to and its exposition-only duration `d_` ([time.point.general]/1). The clock is
an identity (`ClockId`); the clock's own `duration` is given by the `Clock`
structure of `CppStd/Time/Part02/Clock.lean`.

Since every `Dur` is a value of a `chrono::duration` specialization, the
ill-formedness rule of [time.point.general]/2 ("if `Duration` is not a
specialization of `duration`, the program is ill-formed") and the
"`ToDuration` is a specialization of `duration`" constraints of [time.point.cast]
hold by construction of the model.
-/

namespace CppStd.Time.Part02

/-- The `Clock` template argument of `time_point`: the standard clocks of
[thread.time] and user-defined clocks. -/
inductive ClockId where
  | system | utc | tai | gps | file | steady | highResolution | local
  /-- A user-defined clock type. -/
  | user (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `time_point<Clock, Duration>` ([time.point.general]/1). -/
structure TimePoint where
  /-- `time_point::clock`. -/
  clock : ClockId
  /-- `d_`, exposition only ([time.point.general]/1). -/
  d : Dur
  deriving Repr, DecidableEq

namespace TimePoint

/-- `time_point::duration`. -/
def duration (tp : TimePoint) : DurType := tp.d.ty
/-- `time_point::rep` is `duration::rep`. -/
def rep (tp : TimePoint) : Fundamental := tp.d.rep
/-- `time_point::period` is `duration::period`. -/
def period (tp : TimePoint) : Ratio := tp.d.period

/-- `time_point<Clock, Duration>` for an explicit duration type. -/
def ofType (c : ClockId) (T : DurType) (count : Int) : TimePoint := ⟨c, Dur.ofDurType T count⟩

theorem ofType_duration (c : ClockId) (T : DurType) (count : Int) : (ofType c T count).duration = T := rfl

/-! ## Constructors [time.point.cons] -/

/-- [time.point.cons]/1: `time_point()` initializes `d_` with
`duration::zero()` and represents the epoch. -/
def epoch (c : ClockId) (T : DurType) : TimePoint := ofType c T 0

theorem epoch_time_since_epoch (c : ClockId) (T : DurType) : ((epoch c T).d).count = 0 := rfl

/-- [time.point.cons]/2: `time_point(d)` initializes `d_` with `d`; the object
represents the epoch `+ d`. -/
def ofDur (c : ClockId) (d : Dur) : TimePoint := ⟨c, d⟩

theorem ofDur_time_since_epoch (c : ClockId) (d : Dur) : (ofDur c d).d = d := rfl

/-- `is_convertible_v<Duration2, duration>`: the constraint of the converting
constructor [time.point.cons]/3. -/
def convertConstraint (T : DurType) (t : TimePoint) : Bool := Dur.implicitlyConvertible t.d.ty T

/-- [time.point.cons]/3: `time_point(const time_point<clock, Duration2>& t)`
initializes `d_` with `t.time_since_epoch()`, converted to `duration`. -/
def convert (T : DurType) (t : TimePoint) : TimePoint := ⟨t.clock, Dur.durCast T t.d⟩

theorem convert_time_since_epoch (T : DurType) (t : TimePoint) :
    (convert T t).d = Dur.durCast T t.d := rfl

theorem convert_id (T : DurType) (count : Int) (h : Ratio.Valid T.period) :
    convert T (ofType .system T count) = ofType .system T count := by
  simp only [convert, ofType, Dur.durCast_sameType T count h]

/-! ## Observer [time.point.observer] -/

/-- [time.point.observer]/1: `time_since_epoch()` returns `d_`. -/
def timeSinceEpoch (tp : TimePoint) : Dur := tp.d

theorem timeSinceEpoch_ofType (c : ClockId) (T : DurType) (count : Int) :
    (ofType c T count).timeSinceEpoch = Dur.ofDurType T count := rfl

/-! ## Arithmetic [time.point.arithmetic] -/

/-- One tick of the time point's duration ([time.point.arithmetic]: `++d_`, `--d_`). -/
def oneTick (tp : TimePoint) : Dur := ⟨tp.d.rep, tp.d.period, 1⟩

/-- [time.point.arithmetic]/1–2: `operator++` is `++d_` and returns `*this`. -/
def inc (tp : TimePoint) : TimePoint := ⟨tp.clock, Dur.add tp.d (oneTick tp)⟩

/-- [time.point.arithmetic]/3: `operator++(int)` is `return time_point{d_++}`:
the result is the old value and the object is incremented. -/
def postinc (tp : TimePoint) : TimePoint × TimePoint := (tp, inc tp)

/-- [time.point.arithmetic]/5–6: `operator--` is `--d_` and returns `*this`. -/
def dec (tp : TimePoint) : TimePoint := ⟨tp.clock, Dur.sub tp.d (oneTick tp)⟩

/-- [time.point.arithmetic]/7: `operator--(int)` returns the old value and
decrements the object. -/
def postdec (tp : TimePoint) : TimePoint × TimePoint := (tp, dec tp)

/-- [time.point.arithmetic]/9–10: `operator+=(d)` is `d_ += d` and returns
`*this`. -/
def addDur (tp : TimePoint) (d : Dur) : TimePoint := ⟨tp.clock, Dur.add tp.d d⟩

/-- [time.point.arithmetic]/11–12: `operator-=(d)` is `d_ -= d` and returns
`*this`. -/
def subDur (tp : TimePoint) (d : Dur) : TimePoint := ⟨tp.clock, Dur.sub tp.d d⟩

theorem inc_dec (tp : TimePoint) : dec (inc tp) = tp := by
  simp [inc, dec, oneTick, Dur.add, Dur.sub]

theorem dec_inc (tp : TimePoint) : inc (dec tp) = tp := by
  simp [inc, dec, oneTick, Dur.add, Dur.sub]

theorem addSubDur (tp : TimePoint) (d : Dur) : subDur (addDur tp d) d = tp := by
  simp [addDur, subDur, Dur.add, Dur.sub]

theorem subAddDur (tp : TimePoint) (d : Dur) : addDur (subDur tp d) d = tp := by
  simp [addDur, subDur, Dur.add, Dur.sub]

/-- [time.point.arithmetic]/3: the postfix result is the value on entry and the
stored value is the incremented one. -/
theorem postinc_spec (tp : TimePoint) : postinc tp = (tp, inc tp) := rfl

/-! ## Special values [time.point.special] -/

/-- [time.point.special]/1: `min()` returns `time_point(duration::min())`. -/
def min (I : CppStd.Implementation) (T : DurType) (c : ClockId) : TimePoint :=
  ⟨c, Dur.min I T⟩

/-- [time.point.special]/2: `max()` returns `time_point(duration::max())`. -/
def max (I : CppStd.Implementation) (T : DurType) (c : ClockId) : TimePoint :=
  ⟨c, Dur.max I T⟩

theorem min_time_since_epoch (I : CppStd.Implementation) (T : DurType) (c : ClockId) :
    (min I T c).d = Dur.min I T := rfl

theorem max_time_since_epoch (I : CppStd.Implementation) (T : DurType) (c : ClockId) :
    (max I T c).d = Dur.max I T := rfl

/-- `min()` is never after `max()`; for a representation at least one bit wide. -/
theorem min_le_max (I : CppStd.Implementation) (T : DurType) (c : ClockId)
    (hw : 1 ≤ I.width T.rep) : (min I T c).d.count ≤ (max I T c).d.count := by
  simp only [min, max, Dur.min, Dur.max, Dur.minCount, Dur.maxCount, Dur.ofDurType]
  split

  · rename_i hs
    generalize hw' : I.width T.rep = w at *
    have p := Dur.two_pow_pos (w - 1 : Nat)
    omega
  · rename_i hs
    generalize hw' : I.width T.rep = w at *
    have p := Dur.two_pow_pos w
    omega

/-- For a signed representation `min()` precedes the epoch: this is the
constraint on `system_clock::rep` ([time.clock.system.members]/1). -/
theorem min_lt_zero_signed (I : CppStd.Implementation) (T : DurType) (c : ClockId)
    (h : I.isSigned T.rep = true) : (min I T c).d.count < 0 := Dur.min_lt_zero h

/-! ## Non-member arithmetic [time.point.nonmember] -/

/-- [time.point.nonmember]/1: `lhs + rhs` returns
`CT(lhs.time_since_epoch() + rhs)` with `CT` the common duration type. -/
def addLeft (tp : TimePoint) (d : Dur) : TimePoint := ⟨tp.clock, Dur.addCT tp.d d⟩

/-- [time.point.nonmember]/2: `lhs + rhs` is `rhs + lhs`. -/
def addRight (d : Dur) (tp : TimePoint) : TimePoint := addLeft tp d

/-- [time.point.nonmember]/3: `lhs - rhs` returns
`CT(lhs.time_since_epoch() - rhs)`. -/
def subLeft (tp : TimePoint) (d : Dur) : TimePoint := ⟨tp.clock, Dur.subCT tp.d d⟩

/-- [time.point.nonmember]/4: the difference of two time points is the
`common_type_t<Duration1, Duration2>` value
`lhs.time_since_epoch() - rhs.time_since_epoch()`. -/
def diff (lhs rhs : TimePoint) : Dur := Dur.subCT lhs.d rhs.d

theorem addRight_eq (d : Dur) (tp : TimePoint) : addRight d tp = addLeft tp d := rfl

/-- Adding a duration of the time point's own duration type and subtracting it
again is the identity. -/
theorem addLeft_subLeft (tp : TimePoint) (d : Dur) (h : Ratio.Valid tp.d.period)
    (hty : tp.d.ty = d.ty) : subLeft (addLeft tp d) d = tp := by
  simp only [addLeft, subLeft, Dur.addCT_subCT_sameType h hty]

theorem subLeft_addLeft (tp : TimePoint) (d : Dur) (h : Ratio.Valid tp.d.period)
    (hty : tp.d.ty = d.ty) : addLeft (subLeft tp d) d = tp := by
  simp only [addLeft, subLeft, Dur.subCT_addCT_sameType h hty]

/-- `lhs - rhs == lhs - rhs.time_since_epoch()` for the common case of equal
duration types. -/
theorem diff_sameType (lhs rhs : TimePoint) (h : Ratio.Valid lhs.d.period)
    (hty : lhs.d.ty = rhs.d.ty) : diff lhs rhs = Dur.sub lhs.d rhs.d := Dur.subCT_sameType h hty

/-! ## Comparisons [time.point.comparisons] -/

/-- [time.point.comparisons]/1: `lhs == rhs` is
`lhs.time_since_epoch() == rhs.time_since_epoch()`. -/
def eqTP (lhs rhs : TimePoint) : Bool := Dur.eqDur lhs.d rhs.d

/-- [time.point.comparisons]/2: `lhs < rhs` is
`lhs.time_since_epoch() < rhs.time_since_epoch()`. -/
def ltTP (lhs rhs : TimePoint) : Bool := Dur.ltDur lhs.d rhs.d

/-- [time.point.comparisons]/3: `lhs > rhs` is `rhs < lhs`. -/
def gtTP (lhs rhs : TimePoint) : Bool := ltTP rhs lhs

/-- [time.point.comparisons]/4: `lhs <= rhs` is `!(rhs < lhs)`. -/
def leTP (lhs rhs : TimePoint) : Bool := !ltTP rhs lhs

/-- [time.point.comparisons]/5: `lhs >= rhs` is `!(lhs < rhs)`. -/
def geTP (lhs rhs : TimePoint) : Bool := !ltTP lhs rhs

/-- The tick counts of two time points in their common duration type, the
operands of every comparison. -/
def cmpCounts (lhs rhs : TimePoint) : Int × Int :=
  let T := Dur.commonType lhs.d.ty rhs.d.ty
  ((Dur.durCast T lhs.d).count, (Dur.durCast T rhs.d).count)

/-- [time.point.comparisons]/6: `lhs <=> rhs` is
`lhs.time_since_epoch() <=> rhs.time_since_epoch()`, an `Ordering`
(`strong_ordering`, [cmp.strongord], as `duration`'s `<=>` yields). -/
def compareTP (lhs rhs : TimePoint) : Ordering :=
  compare (cmpCounts lhs rhs).1 (cmpCounts lhs rhs).2

theorem eqTP_iff_counts (lhs rhs : TimePoint) :
    eqTP lhs rhs = decide ((cmpCounts lhs rhs).1 = (cmpCounts lhs rhs).2) := by
  simp only [eqTP, Dur.eqDur, cmpCounts]
  exact intBeqDecide _ _

theorem ltTP_iff_counts (lhs rhs : TimePoint) :
    ltTP lhs rhs = decide ((cmpCounts lhs rhs).1 < (cmpCounts lhs rhs).2) := rfl

theorem compareTP_eq_lt (lhs rhs : TimePoint) :
    compareTP lhs rhs = .lt ↔ ltTP lhs rhs = true := by
  simp only [compareTP, ltTP_iff_counts, Int.compare_eq_lt, cmpCounts]
  exact (decide_eq_true_iff (p := (cmpCounts lhs rhs).1 < (cmpCounts lhs rhs).2)).symm

/-! ### The comparisons on time points of one duration type -/

variable {c : ClockId} {T : DurType}

/-- For time points of the same duration type, `==` compares tick counts. -/
theorem eqTP_sameType (hv : Ratio.Valid T.period) (a b : Int) :
    eqTP (ofType c T a) (ofType c T b) = decide (a = b) := by
  simp only [eqTP, ofType]
  rw [Dur.eqDur_sameType (a := Dur.ofDurType T a) (b := Dur.ofDurType T b) hv rfl]
  exact intBeqDecide a b

/-- For time points of the same duration type, `<` compares tick counts. -/
theorem ltTP_sameType (hv : Ratio.Valid T.period) (a b : Int) :
    ltTP (ofType c T a) (ofType c T b) = decide (a < b) := by
  simp only [ltTP, ofType]
  rw [Dur.ltDur_sameType (a := Dur.ofDurType T a) (b := Dur.ofDurType T b) hv rfl]
  rfl

/-- `==` is reflexive. -/
theorem eqTP_refl (hv : Ratio.Valid T.period) (a : Int) :
    eqTP (ofType c T a) (ofType c T a) = true := by
  rw [eqTP_sameType hv]
  exact decide_eq_true rfl

/-- `==` is symmetric. -/
theorem eqTP_symm (hv : Ratio.Valid T.period) (a b : Int) :
    eqTP (ofType c T a) (ofType c T b) = eqTP (ofType c T b) (ofType c T a) := by
  rw [eqTP_sameType hv, eqTP_sameType hv]
  by_cases h : a = b
  · simp [h]
  · have h' : ¬ b = a := fun e => h e.symm
    simp [h, h']

/-- `==` is transitive. -/
theorem eqTP_trans (hv : Ratio.Valid T.period) (a b k : Int) (h1 : eqTP (ofType c T a) (ofType c T b) = true)
    (h2 : eqTP (ofType c T b) (ofType c T k) = true) : eqTP (ofType c T a) (ofType c T k) = true := by
  rw [eqTP_sameType hv] at h1 h2 ⊢
  simp only [decide_eq_true_eq] at h1 h2 ⊢
  omega

/-- `<` is irreflexive ([time.point.comparisons]/2). -/
theorem ltTP_irrefl (hv : Ratio.Valid T.period) (a : Int) :
    ltTP (ofType c T a) (ofType c T a) = false := by
  rw [ltTP_sameType hv]
  exact decide_eq_false (by omega)

/-- `<` is transitive. -/
theorem ltTP_trans (hv : Ratio.Valid T.period) (a b k : Int) (h1 : ltTP (ofType c T a) (ofType c T b) = true)
    (h2 : ltTP (ofType c T b) (ofType c T k) = true) : ltTP (ofType c T a) (ofType c T k) = true := by
  rw [ltTP_sameType hv] at h1 h2 ⊢
  simp only [decide_eq_true_eq] at h1 h2 ⊢
  omega

/-- `>=` is the negation of `<`. -/
theorem ltTP_false_iff_geTP (hv : Ratio.Valid T.period) (a b : Int) :
    ltTP (ofType c T a) (ofType c T b) = false ↔ geTP (ofType c T a) (ofType c T b) = true := by
  rw [geTP, ltTP_sameType hv]
  cases h : decide (a < b) <;> simp [h]

/-- Trichotomy: exactly one of `<`, `==`, `>` holds. -/
theorem ltTP_trichotomy (hv : Ratio.Valid T.period) (a b : Int) :
    (ltTP (ofType c T a) (ofType c T b) = true ∧ eqTP (ofType c T a) (ofType c T b) = false ∧
      gtTP (ofType c T a) (ofType c T b) = false) ∨
    (ltTP (ofType c T a) (ofType c T b) = false ∧ eqTP (ofType c T a) (ofType c T b) = true ∧
      gtTP (ofType c T a) (ofType c T b) = false) ∨
    (ltTP (ofType c T a) (ofType c T b) = false ∧ eqTP (ofType c T a) (ofType c T b) = false ∧
      gtTP (ofType c T a) (ofType c T b) = true) := by
  rw [ltTP_sameType hv, eqTP_sameType hv, gtTP, ltTP_sameType hv]
  by_cases h : a < b
  · simp [decide_eq_true h, decide_eq_false (by omega : ¬ a = b), decide_eq_false (by omega : ¬ b < a)]
  · by_cases h2 : a = b
    · subst h2; simp [decide_eq_false (by omega : ¬ a < a), decide_eq_true rfl]
    · simp [decide_eq_false h, decide_eq_false h2, decide_eq_true (by omega : b < a)]

/-- [time.point.comparisons]/4: `lhs <= rhs` iff `lhs < rhs` or `lhs == rhs`. -/
theorem leTP_iff (hv : Ratio.Valid T.period) (a b : Int) :
    leTP (ofType c T a) (ofType c T b) = true ↔
      ltTP (ofType c T a) (ofType c T b) = true ∨ eqTP (ofType c T a) (ofType c T b) = true := by
  rw [leTP, ltTP_sameType hv (a := b) (b := a), ltTP_sameType hv, eqTP_sameType hv]
  by_cases h : a < b
  · simp [decide_eq_true h, decide_eq_false (by omega : ¬ b < a)]
  · by_cases h2 : a = b
    · subst h2; simp [decide_eq_false (by omega : ¬ a < a), decide_eq_true rfl]
    · simp [decide_eq_false h, decide_eq_false h2, decide_eq_true (by omega : b < a)]

/-- [time.point.comparisons]/5: `lhs >= rhs` iff `rhs <= lhs`. -/
theorem geTP_iff_leTP (hv : Ratio.Valid T.period) (a b : Int) :
    geTP (ofType c T a) (ofType c T b) = leTP (ofType c T b) (ofType c T a) := by
  simp [geTP, leTP]

/-- `<=>` agrees with `<` ([time.point.comparisons]/6). -/
theorem compareTP_lt_iff (hv : Ratio.Valid T.period) (a b : Int) :
    compareTP (ofType c T a) (ofType c T b) = Ordering.lt ↔ ltTP (ofType c T a) (ofType c T b) = true := by
  simp only [compareTP, cmpCounts, ofType, Dur.ty, Dur.ofDurType, Dur.commonType_self]
  show compare (Dur.durCast T (Dur.ofDurType T a)).count (Dur.durCast T (Dur.ofDurType T b)).count = Ordering.lt ↔
    ltTP (ofType c T a) (ofType c T b) = true
  rw [Dur.durCast_sameType _ _ hv, Dur.durCast_sameType _ _ hv]
  simp only [ltTP, ofType]
  rw [Dur.ltDur_sameType (a := Dur.ofDurType T a) (b := Dur.ofDurType T b) hv rfl,
    Int.compare_eq_lt, decide_eq_true_eq]

/-- `<=>` agrees with `==`. -/
theorem compareTP_eq_iff (hv : Ratio.Valid T.period) (a b : Int) :
    compareTP (ofType c T a) (ofType c T b) = Ordering.eq ↔ eqTP (ofType c T a) (ofType c T b) = true := by
  simp only [compareTP, cmpCounts, ofType, Dur.ty, Dur.ofDurType, Dur.commonType_self]
  show compare (Dur.durCast T (Dur.ofDurType T a)).count (Dur.durCast T (Dur.ofDurType T b)).count = Ordering.eq ↔
    eqTP (ofType c T a) (ofType c T b) = true
  rw [Dur.durCast_sameType _ _ hv, Dur.durCast_sameType _ _ hv]
  simp only [eqTP, ofType]
  rw [Dur.eqDur_sameType (a := Dur.ofDurType T a) (b := Dur.ofDurType T b) hv rfl,
    Int.compare_eq_eq, decide_eq_true_eq]

/-! ## Conversions [time.point.cast] -/

/-- [time.point.cast]/1: `time_point_cast<ToDuration>(t)` returns
`time_point<Clock, ToDuration>(duration_cast<ToDuration>(t.time_since_epoch()))`. -/
def timePointCast (To : DurType) (t : TimePoint) : TimePoint := ⟨t.clock, Dur.durCast To t.d⟩

theorem timePointCast_time_since_epoch (To : DurType) (t : TimePoint) :
    (timePointCast To t).d = Dur.durCast To t.d := rfl

/-- [time.point.cast]/2: `floor<ToDuration>(tp)` returns
`time_point<Clock, ToDuration>(floor<ToDuration>(tp.time_since_epoch()))`. -/
def floorTP (To : DurType) (tp : TimePoint) : TimePoint := ⟨tp.clock, Dur.durFloor To tp.d⟩

/-- [time.point.cast]/3: `ceil<ToDuration>(tp)`. -/
def ceilTP (To : DurType) (tp : TimePoint) : TimePoint := ⟨tp.clock, Dur.durCeil To tp.d⟩

/-- The constraint of [time.point.cast]/4: `treat_as_floating_point_v<typename
ToDuration::rep>` is `false`. -/
def roundConstraint (To : DurType) : Bool := !treatAsFloatingPoint To.rep

/-- [time.point.cast]/4: `round<ToDuration>(tp)`. -/
def roundTP (To : DurType) (tp : TimePoint) : TimePoint := ⟨tp.clock, Dur.durRound To tp.d⟩

theorem floorTP_time_since_epoch (To : DurType) (tp : TimePoint) :
    (floorTP To tp).d = Dur.durFloor To tp.d := rfl

theorem ceilTP_time_since_epoch (To : DurType) (tp : TimePoint) :
    (ceilTP To tp).d = Dur.durCeil To tp.d := rfl

theorem roundTP_time_since_epoch (To : DurType) (tp : TimePoint) :
    (roundTP To tp).d = Dur.durRound To tp.d := rfl

/-- Casting to a finer duration and back to the original duration restores the
time point. -/
theorem timePointCast_comp (D To : DurType) (c : ClockId) (count : Int)
    (hv : Ratio.Valid D.period) (ht : Ratio.Valid To.period)
    (h : (D.period.den * To.period.num) ∣ (D.period.num * To.period.den)) :
    timePointCast D (timePointCast To (ofType c D count)) = ofType c D count := by
  simp only [timePointCast, ofType,
    Dur.durCast_comp_exact (D := D) (To := To) (d := Dur.ofDurType D count) hv ht rfl h]

/-! ## Checks -/

-- `time_point` defaults: `time_point()` is the epoch, `time_point(d)` is epoch + d.
#guard (TimePoint.epoch .system DurType.seconds).d.count == 0
#guard (TimePoint.ofDur .system (Dur.seconds 5)).timeSinceEpoch.count == 5
-- `++`, `--`, `+=`, `-=`
#guard (TimePoint.ofDur .system (Dur.seconds 5) |> TimePoint.inc).d.count == 6
#guard (TimePoint.ofDur .system (Dur.seconds 5) |> TimePoint.dec).d.count == 4
#guard (TimePoint.postinc (TimePoint.ofDur .system (Dur.seconds 5))).1.d.count == 5
#guard (TimePoint.postinc (TimePoint.ofDur .system (Dur.seconds 5))).2.d.count == 6
#guard (TimePoint.ofDur .system (Dur.seconds 5) |> fun t => TimePoint.addDur t (Dur.seconds 3)).d.count == 8
#guard (TimePoint.ofDur .system (Dur.seconds 5) |> fun t => TimePoint.subDur t (Dur.seconds 3)).d.count == 2
-- [time.point.nonmember]: `sys_seconds{sys_days{1970y/January/1}}.time_since_epoch()` is `0s`
-- and `946'684'800s` for 2000y/January/1, which is `10'957 * 86'400s`.
#guard (Dur.durCast DurType.seconds (Dur.days 0)).count == 0
#guard (Dur.durCast DurType.seconds (Dur.days 10957)).count == 946684800
#guard 10957 * 86400 == 946684800
#guard (TimePoint.ofDur .system (Dur.days 10957) |> fun t => TimePoint.timePointCast DurType.seconds t).d.count == 946684800
-- `tp + d` and `tp - d` in the common type `seconds`.
#guard (TimePoint.ofDur .system (Dur.seconds 5) |> fun t => TimePoint.addLeft t (Dur.milliseconds 1500)).d.count == 6500
#guard (TimePoint.ofDur .system (Dur.seconds 5) |> fun t => TimePoint.subLeft t (Dur.milliseconds 1500)).d.count == 3500
#guard (TimePoint.diff (TimePoint.ofDur .system (Dur.seconds 5)) (TimePoint.ofDur .system (Dur.milliseconds 1500))).count == 3500
-- comparisons
#guard TimePoint.eqTP (TimePoint.ofDur .system (Dur.seconds 5)) (TimePoint.ofDur .system (Dur.milliseconds 5000))
#guard TimePoint.ltTP (TimePoint.ofDur .system (Dur.seconds 5)) (TimePoint.ofDur .system (Dur.milliseconds 5001))
#guard !TimePoint.ltTP (TimePoint.ofDur .system (Dur.seconds 5)) (TimePoint.ofDur .system (Dur.milliseconds 4999))
#guard TimePoint.leTP (TimePoint.ofDur .system (Dur.seconds 5)) (TimePoint.ofDur .system (Dur.seconds 5))
#guard TimePoint.geTP (TimePoint.ofDur .system (Dur.seconds 5)) (TimePoint.ofDur .system (Dur.seconds 5))
#guard TimePoint.compareTP (TimePoint.ofDur .system (Dur.seconds 5)) (TimePoint.ofDur .system (Dur.seconds 6)) == Ordering.lt
-- casts: 1500ms truncated to `1s`, floored to `1s`, ceiled to `2s`
#guard (TimePoint.ofDur .system (Dur.milliseconds 1500) |> TimePoint.timePointCast DurType.seconds).d.count == 1
#guard (TimePoint.ofDur .system (Dur.milliseconds 1500) |> TimePoint.floorTP DurType.seconds).d.count == 1
#guard (TimePoint.ofDur .system (Dur.milliseconds 1500) |> TimePoint.ceilTP DurType.seconds).d.count == 2
#guard (TimePoint.ofDur .system (Dur.milliseconds 2500) |> TimePoint.roundTP DurType.seconds).d.count == 2
#guard (TimePoint.ofDur .system (Dur.milliseconds 1500) |> TimePoint.roundTP DurType.seconds).d.count == 2
#guard (TimePoint.ofDur .system (Dur.milliseconds 500) |> TimePoint.roundTP DurType.seconds).d.count == 0
#guard (TimePoint.ofDur .system (Dur.milliseconds (-1500)) |> TimePoint.roundTP DurType.seconds).d.count == -2
#guard (TimePoint.ofDur .system (Dur.milliseconds (-2500)) |> TimePoint.roundTP DurType.seconds).d.count == -2
#guard (TimePoint.ofDur .system (Dur.milliseconds (-1500)) |> TimePoint.timePointCast DurType.seconds).d.count == -1
#guard (TimePoint.ofDur .system (Dur.milliseconds (-1500)) |> TimePoint.floorTP DurType.seconds).d.count == -2
#guard (TimePoint.ofDur .system (Dur.milliseconds (-1500)) |> TimePoint.ceilTP DurType.seconds).d.count == -1
#guard DurType.seconds.period == ⟨1, 1⟩
#guard (Dur.commonType DurType.seconds DurType.milliseconds).period == DurType.milliseconds.period

end TimePoint
