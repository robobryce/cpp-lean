import CppStd.Time.Part02.TimePoint

/-!
# [time.point.cons]: the constructors' constraints and effects

The converting constructor `time_point(const time_point<clock, Duration2>& t)`
has the *Constraints* `is_convertible_v<Duration2, duration>`; its effect is
`d_ == t.time_since_epoch()` converted to `duration` without a division when
the representation is not floating-point ([time.duration.cons]/3).
-/

namespace CppStd.Time.Part02

namespace TimePoint

/-- [time.point.general]/1, synopsis: `time_point(const duration& d)` is "same
as `time_point() + d`". -/
theorem ofDur_eq_epoch_add (c : ClockId) (d : Dur) : ofDur c d = addDur (epoch c d.ty) d := by
  simp [addDur, epoch, ofType, Dur.add, Dur.ofDurType, Dur.ty]
  rfl

/-- [time.point.cons]/1–2: the default-constructed time point is the epoch, so
`time_point() + d` is `time_point(d)`. -/
theorem epoch_add (c : ClockId) (T : DurType) (n : Int) :
    addDur (epoch c T) (Dur.ofDurType T n) = ofType c T n := by
  simp [addDur, epoch, ofType, Dur.add, Dur.ofDurType]

/-- [time.point.cons]/3: the *Constraints* of the converting constructor as a
requirement: `is_convertible_v<Duration2, duration>` is `true`, otherwise the
program is ill-formed. -/
def convertRequirement (T : DurType) (t : TimePoint) : CppStd.Requirement where
  holds := convertConstraint T t = true
  onViolation := .illFormed

/-- [time.point.cons]/3: `is_convertible_v<Duration2, duration>` is
`treat_as_floating_point_v<rep>` or an integral conversion ratio, i.e. the
constraint of the `duration` converting constructor ([time.duration.cons]/3). -/
theorem convertConstraint_iff (T : DurType) (t : TimePoint) :
    convertConstraint T t = true ↔
      treatAsFloatingPoint T.rep = true ∨
        (t.d.period.num * T.period.den) % (t.d.period.den * T.period.num) = 0 := by
  simp only [convertConstraint, Dur.ty, Dur.implicitlyConvertible, Bool.or_eq_true, beq_iff_eq]

/-- [time.point.cons]/3: a duration converts to its own type. -/
theorem convertConstraint_self (T : DurType) (c : ClockId) (n : Int) :
    convertConstraint T (ofType c T n) = true := by
  simp only [convertConstraint, ofType, Dur.ty, Dur.implicitlyConvertible, treatAsFloatingPoint,
    Dur.ofDurType]
  cases h : T.rep.isFloatingPoint with
  | true => simp [h]
  | false =>
    simp only [h, Bool.false_or, beq_iff_eq]
    rw [Nat.mul_comm]
    exact Nat.mod_self _

/-- [time.point.cons]/3: `days` converts to `seconds` (an integral number of
ticks); `seconds` does not convert to `days` with an integral representation. -/
theorem convertConstraint_days_seconds : convertConstraint DurType.seconds (ofType .system DurType.days 1) = true := by
  simp only [convertConstraint, ofType, Dur.ty, Dur.implicitlyConvertible, treatAsFloatingPoint,
    Dur.ofDurType, DurType.days, DurType.seconds, Dur.period]
  decide

theorem convertConstraint_seconds_days : convertConstraint DurType.days (ofType .system DurType.seconds 1) = false := by
  simp only [convertConstraint, ofType, Dur.ty, Dur.implicitlyConvertible, treatAsFloatingPoint,
    Dur.ofDurType, DurType.days, DurType.seconds, Dur.period]
  decide

/-- [time.point.cons]/4: the converting constructor keeps the clock
(`time_point<clock, Duration2>` and `time_point<clock, duration>` share `clock`). -/
theorem convert_clock (T : DurType) (t : TimePoint) : (convert T t).clock = t.clock := rfl

/-- [time.point.cons]/4: the new time point represents `epoch + t.time_since_epoch()`
(in the new duration type). -/
theorem convert_eq_epoch_add (T : DurType) (t : TimePoint) :
    convert T t = addDur (epoch t.clock T) (convert T t).d := by
  simp only [addDur, epoch, ofType, convert, Dur.add, Dur.ofDurType, Dur.ty, TimePoint.mk.injEq,
    Dur.mk.injEq, Int.zero_add, true_and, and_true]
  rfl

/-- [time.point.cons]/3–4: when the constraint holds and the representation is
not floating-point, the conversion ratio is integral, so `d_` is
`t.time_since_epoch()` rescaled exactly, with no truncation. -/
theorem convert_count_exact (T : DurType) (t : TimePoint) (ht : Ratio.Valid t.d.period)
    (hv : Ratio.Valid T.period) (hf : treatAsFloatingPoint T.rep = false) (hc : convertConstraint T t = true) :
    (convert T t).d.count * ((t.d.period.den * T.period.num : Nat) : Int) =
      t.d.count * ((t.d.period.num * T.period.den : Nat) : Int) := by
  obtain h := (convertConstraint_iff T t).1 hc
  rcases h with h | h
  · simp only [h, Bool.true_eq_false] at hf
  · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    show Int.tdiv (t.d.count * ((t.d.period.num * T.period.den : Nat) : Int))
      ((t.d.period.den * T.period.num : Nat) : Int) * _ = _
    have hdvd : ((t.d.period.den * T.period.num : Nat) : Int) ∣
        t.d.count * ((t.d.period.num * T.period.den : Nat) : Int) :=
      ⟨(k : Int) * t.d.count, by
        rw [hk]
        simp only [Int.natCast_mul, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]⟩
    rw [Int.tdiv_eq_ediv_of_dvd hdvd]
    exact Int.ediv_mul_cancel hdvd

/-- [time.point.cons]/3–4: in particular a `sys_days` value converts to
`sys_seconds` with `86400` seconds per day. -/
theorem convert_days_to_seconds (c : ClockId) (n : Int) :
    convert DurType.seconds (ofType c DurType.days n) = ofType c DurType.seconds (86400 * n) := by
  have hd : Ratio.Valid DurType.days.period := by decide
  have h := convert_count_exact DurType.seconds (ofType c DurType.days n) hd (by decide)
    (by decide) convertConstraint_days_seconds
  simp only [convert, ofType, Dur.ofDurType, DurType.days, DurType.seconds,
    Int.natCast_mul, Int.natCast_one] at h
  simp only [convert, ofType]
  apply congrArg (TimePoint.mk c)
  apply congrArg (Dur.mk DurType.seconds.rep DurType.seconds.period)
  simp only [DurType.seconds, DurType.days]
  show (Dur.durCast { rep := .longLong, period := ⟨1, 1⟩ }
    { rep := .int, period := ⟨86400, 1⟩ , count := n }).count = 86400 * n
  omega

end TimePoint

end CppStd.Time.Part02
