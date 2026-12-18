/-!
# Minimal chrono vocabulary for [time.zone] and [time.format]

The vocabulary of [time.duration] and [time.point] (durations, periods,
`sys_time`, `local_time`, `common_type_t`) is owned by units time-01/time-02
and is not available in `CppStd.Core`, so this file gives the minimal local
definitions that [time.zone] and [time.format] need. Durations carry an
exact rational period; time points are counts of such periods since an
epoch. Arithmetic on counts is exact integer arithmetic; converting a count
from one period to another truncates toward negative infinity (for positive
divisors Lean's `/` on `Int` is floor division).

Also included: the proleptic Gregorian civil calendar conversions used to
format a `sys_time` as `YYYY-MM-DD HH:MM:SS` (the format [time.clock.system]
and [time.cal] specify for streaming), and the formatting helpers that the
exception messages of [time.zone.exception] and the duration formatting of
[time.format] are built from.
-/

namespace CppStd.Time.Part05

/-! ## [time.duration] periods -/

/-- The period `ratio<Period, Period::type>` of a `chrono::duration`, as a
positive rational number of seconds ([time.duration]/1). -/
structure Period where
  /-- Numerator of the period. -/
  num : Nat
  /-- Denominator of the period. -/
  den : Nat
  deriving Repr, DecidableEq, Inhabited

namespace Period

/-- `ratio<1, 1>`: the period of `chrono::seconds`. -/
def second : Period := ⟨1, 1⟩
/-- `ratio<60, 1>`: the period of `chrono::minutes`. -/
def minute : Period := ⟨60, 1⟩
/-- `ratio<1, 1000>`: the period of `chrono::milliseconds`. -/
def millisecond : Period := ⟨1, 1000⟩
/-- `ratio<86'400, 1>`: the period of `chrono::days`. -/
def day : Period := ⟨86400, 1⟩

/-- A period denotes a positive rational: numerator and denominator are
positive. -/
def Valid (p : Period) : Prop := 0 < p.num ∧ 0 < p.den

theorem second_valid : Valid second := ⟨by decide, by decide⟩
theorem minute_valid : Valid minute := ⟨by decide, by decide⟩
theorem millisecond_valid : Valid millisecond := ⟨by decide, by decide⟩
theorem day_valid : Valid day := ⟨by decide, by decide⟩

/-- `p` is at least as fine as `q`: the period of `p` is not longer than the
period of `q` (as rationals). -/
def FinerOrEq (p q : Period) : Prop := p.num * q.den ≤ q.num * p.den

instance (p q : Period) : Decidable (p.FinerOrEq q) := Nat.decLe _ _

theorem finerOrEq_refl (p : Period) : p.FinerOrEq p := Nat.le_refl _

theorem finerOrEq_trans {p q r : Period} (hq : q.Valid) (h₁ : p.FinerOrEq q)
    (h₂ : q.FinerOrEq r) : p.FinerOrEq r := by
  simp only [FinerOrEq] at h₁ h₂ ⊢
  have a : p.num * q.den * r.den ≤ q.num * p.den * r.den := Nat.mul_le_mul_right _ h₁
  have b : q.num * r.den * p.den ≤ r.num * q.den * p.den := Nat.mul_le_mul_right _ h₂
  rw [Nat.mul_right_comm q.num p.den r.den] at a
  have c := Nat.le_trans a b
  rw [Nat.mul_right_comm p.num q.den r.den, Nat.mul_right_comm r.num q.den p.den] at c
  rw [Nat.mul_comm (p.num * r.den) q.den, Nat.mul_comm (r.num * p.den) q.den] at c
  exact Nat.le_of_mul_le_mul_left c hq.2

/-- For valid periods, fineness is total. -/
theorem finerOrEq_total (p q : Period) : p.FinerOrEq q ∨ q.FinerOrEq p :=
  Nat.le_total _ _

/-- `common_type_t<duration<rep1, p>, duration<rep2, q>>` has the finer of
the two periods ([time.duration.common]). -/
def common (p q : Period) : Period := if p.FinerOrEq q then p else q

theorem common_valid {p q : Period} (hp : p.Valid) (hq : q.Valid) : (common p q).Valid := by
  unfold common
  split
  · exact hp
  · exact hq

theorem common_finest {p q : Period} (_hp : p.Valid) (_hq : q.Valid) :
    (common p q).FinerOrEq p ∧ (common p q).FinerOrEq q := by
  unfold common
  split
  · exact ⟨finerOrEq_refl _, ‹_›⟩
  · exact ⟨(finerOrEq_total p q).resolve_left ‹¬ p.FinerOrEq q›, finerOrEq_refl _⟩

theorem common_of_finest {p q : Period} (h : p.FinerOrEq q) : common p q = p := by
  unfold common
  exact ite_eq_left h

/-- Truncating division toward zero, as C++ integer division
([expr.mul]/4) and hence [time.duration.cast] do. -/
def truncDiv (a b : Int) : Int :=
  if a % b = 0 then a / b else if 0 ≤ a then a / b else (a + b - 1) / b

theorem truncDiv_nonneg (a : Int) (b : Nat) (ha : 0 ≤ a) : truncDiv a b = a / b := by
  unfold truncDiv
  by_cases h : a % b = 0
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_left ha]

theorem truncDiv_exact {a b : Int} (h : a % b = 0) : truncDiv a b = a / b := by
  unfold truncDiv; rw [ite_eq_left h]

/-- A count of `p` periods expressed as a count of `q` periods
([time.duration.cast]): `c · p / q`, truncated toward zero. -/
def convert (p q : Period) (c : Int) : Int :=
  truncDiv (c * (p.num * q.den)) (p.den * q.num)

theorem convert_self {p : Period} (hp : p.Valid) (c : Int) : convert p p c = c := by
  have hn : ((p.den : Int) * p.num) ≠ 0 := Int.mul_ne_zero
    (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hp.2)) (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hp.1))
  unfold convert
  rw [Int.mul_comm (p.num : Int) p.den, truncDiv_exact (Int.mul_emod_left _ _),
    Int.mul_ediv_cancel _ hn]

/-- A count of seconds expressed in period `p` is `c · den / num`, truncated
toward zero; exact when `p.num` divides. -/
theorem convert_second {p : Period} (c : Int) :
    convert Period.second p c = truncDiv (c * (p.den : Int)) p.num := by
  simp only [convert, second, Int.ofNat_one, Int.one_mul]

/-- Converting seconds to a period whose numerator is 1 is exact. -/
theorem convert_second_exact {p : Period} (h1 : p.num = 1) (c : Int) :
    convert Period.second p c = c * (p.den : Int) := by
  rw [convert_second, h1, Int.ofNat_one]
  have h : (c * (p.den : Int)) % 1 = 0 := by simp
  rw [truncDiv_exact h]
  have := Int.mul_ediv_cancel (a := c * (p.den : Int)) (b := (1 : Int)) (by decide)
  rw [Int.mul_one] at this
  exact this

end Period

/-! ## [time.point] time points -/

/-- The clocks whose time points this unit needs: `sys_time`, `local_time`
([time.point], [time.clock.system], [time.clock.local]) and the clocks whose
formatters [time.format] mentions. -/
inductive Clock where
  | sys | local | utc | tai | gps | file
  deriving Repr, DecidableEq, Inhabited

/-- A `chrono::time_point<Clock, Duration>`: a count of periods since the
clock's epoch ([time.point]/1). The clock is a type index; the period is a
value index so that `common_type_t` can be computed. -/
structure TimePoint (c : Clock) (p : Period) where
  /-- `time_since_epoch().count()`. -/
  count : Int
  deriving Repr

/-- `sys_time<p>` ([time.clock.system]). -/
abbrev SysTime (p : Period := Period.second) := TimePoint .sys p
/-- `local_time<p>` ([time.clock.local]). -/
abbrev LocalTime (p : Period := Period.second) := TimePoint .local p
/-- `sys_seconds`. -/
abbrev SysSeconds := SysTime Period.second
/-- `local_seconds`. -/
abbrev LocalSeconds := LocalTime Period.second
/-- `sys_days`. -/
abbrev SysDays := SysTime Period.day

namespace TimePoint

/-- `time_since_epoch()` as a bare count. -/
def ticks (tp : TimePoint c p) : Int := tp.count

/-- `sys_time<Duration>{tp.time_since_epoch()}` with a different period
([time.point.cons], [time.duration.cast]). -/
def convertTo (q : Period) (tp : TimePoint c p) : TimePoint c q := ⟨Period.convert p q tp.count⟩

/-- `floor<seconds>(tp)`: the count expressed in seconds. -/
def inSeconds (tp : TimePoint c p) : Int := Period.convert p Period.second tp.count

/-- The whole number of seconds of `tp`, rounded toward negative infinity (the
exact time is `floorSeconds tp` ≤ `tp` < `floorSeconds tp + 1`). -/
def floorSeconds (tp : TimePoint c p) : Int := tp.count * p.num / p.den

theorem floorSeconds_second (tp : TimePoint c Period.second) :
    tp.floorSeconds = tp.count := by
  simp [floorSeconds, Period.second]

/-- `sys_time<p>{seconds{s}}`. -/
def ofSeconds (p : Period) (c : Clock) (s : Int) : TimePoint c p :=
  ⟨Period.convert Period.second p s⟩

/-- `tp + seconds{s}` in the same period. -/
def addSeconds (s : Int) (tp : TimePoint c p) : TimePoint c p :=
  ⟨tp.count + Period.convert Period.second p s⟩

/-- `tp - seconds{s}` in the same period. -/
def subSeconds (s : Int) (tp : TimePoint c p) : TimePoint c p :=
  ⟨tp.count - Period.convert Period.second p s⟩

theorem convertTo_self {p : Period} (hp : p.Valid) (tp : TimePoint c p) :
    tp.convertTo p = tp := by
  cases tp
  simp only [convertTo, Period.convert_self hp]

/-- When `p` is finer than or equal to `seconds`, converting `tp` to the
common period of `p` and `seconds` changes nothing: this is the
"at least as fine as `seconds`, and finer if `tp` has finer precision" of
[time.zone.members] `to_sys`. -/
theorem inSeconds_convertTo_of_finest {p : Period} (hp : p.Valid)
    (h : p.FinerOrEq Period.second) (tp : TimePoint c p) :
    (tp.convertTo (Period.common p Period.second)).inSeconds = tp.inSeconds := by
  rw [Period.common_of_finest h, convertTo_self hp]

end TimePoint

/-! ## The civil calendar ([time.cal], [time.clock.system] formatting) -/

namespace Civil

/-- Days since 1970-01-01 of a proleptic Gregorian date (Howard Hinnant's
`days_from_civil`, written with floor division). -/
def daysFromCivil (y m d : Int) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The proleptic Gregorian date of a day count since 1970-01-01 (Howard
Hinnant's `civil_from_days`, written with floor division). -/
def civilFromDays (z : Int) : Int × Int × Int :=
  let z := z + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then y + 1 else y, m, d)

/-- ISO weekday of a day count since the epoch: Monday is 1, ..., Sunday is 7
(1970-01-01 was a Thursday). -/
def weekday (z : Int) : Int := (z + 3) % 7 + 1

/-- Split a count of seconds since 1970-01-01 00:00:00 into a day count and
a time of day (0 ≤ `tod` < 86'400). -/
def split (s : Int) : Int × Int := (s / 86400, s % 86400)

/-- The year, month, day, hour, minute, second of a count of seconds since
the epoch. -/
def ofSeconds (s : Int) : Int × Int × Int × Int × Int × Int :=
  let (days, tod) := split s
  let (y, m, d) := civilFromDays days
  (y, m, d, tod / 3600, (tod % 3600) / 60, tod % 60)

end Civil

namespace Format

/-- Left-pad the decimal digits of a natural number to `w` characters. -/
def padNat (w : Nat) (n : Nat) : String :=
  let ds := ToString.toString n
  String.ofList (List.replicate (w - ds.length) '0') ++ ds

/-- `%Y`-style year: decimal, left-padded with `0` to four digits; a
negative year is prefixed with `-` ([time.cal.year] streaming). -/
def year (y : Int) : String :=
  if y < 0 then "-" ++ padNat 4 (Int.toNat (-y)) else padNat 4 (Int.toNat y)

/-- `%m` / `%d` / `%H` / `%M` / `%S`: a decimal number padded to two digits. -/
def two (n : Int) : String := padNat 2 (Int.toNat n)

/-- `%F`: `YYYY-MM-DD`. -/
def ymd (y m d : Int) : String := year y ++ "-" ++ two m ++ "-" ++ two d

/-- `%T`: `HH:MM:SS` (non-negative inputs). -/
def hms (h mi s : Int) : String := two h ++ ":" ++ two mi ++ ":" ++ two s

/-- `operator<<` for a `sys_time` or `local_time` with at least `seconds`
precision ([time.clock.system.nonmembers], [time.clock.local.nonmembers]):
`"%F %T"`. -/
def dateTime (s : Int) : String :=
  let (y, m, d, h, mi, sec) := Civil.ofSeconds s
  ymd y m d ++ " " ++ hms h mi sec

/-- The `%T` replacement for a non-negative count of seconds interpreted as
a time of day elapsed since midnight. -/
def timeOfDayT (secs : Nat) : String :=
  hms (secs / 3600) ((secs % 3600) / 60) (secs % 60)

/-- The `%H` / `%M` / `%S` replacement for a non-negative count of seconds
interpreted as a time of day elapsed since midnight. -/
def timeOfDay (spec : Char) (secs : Nat) : Option String :=
  match spec with
  | 'H' => some (two (secs / 3600))
  | 'M' => some (two ((secs % 3600) / 60))
  | 'S' => some (two (secs % 60))
  | 'T' => some (timeOfDayT secs)
  | _ => none

/-- `hh_mm_ss` ([time.hms]) gives the hour, minute, second fields of a count
of seconds. -/
def hmsComponents (secs : Nat) : Nat × Nat × Nat :=
  (secs / 3600, (secs % 3600) / 60, secs % 60)

end Format

/-! ## Checks of the civil-calendar helpers against the draft's examples -/

-- The epoch formats as `1970-01-01 00:00:00`.
#guard Format.dateTime 0 == "1970-01-01 00:00:00"

-- `civilFromDays` inverts `daysFromCivil` on the dates the draft's examples use.
#guard Civil.civilFromDays (Civil.daysFromCivil 2016 3 13) == (2016, 3, 13)
#guard Civil.civilFromDays (Civil.daysFromCivil 1969 12 31) == (1969, 12, 31)
#guard Civil.civilFromDays (Civil.daysFromCivil 2016 11 6) == (2016, 11, 6)
#guard Civil.civilFromDays 0 == (1970, 1, 1)
#guard Civil.civilFromDays (Civil.daysFromCivil 1900 3 1) == (1900, 3, 1)

-- 1970-01-01 was a Thursday (ISO weekday 4) and 2016-03-13 a Sunday (7).
#guard Civil.weekday 0 == 4
#guard Civil.weekday (Civil.daysFromCivil 2016 3 13) == 7

-- `sys_days{1958y/January/1}` is 4'383 days before the epoch and
-- `sys_days{1980y/January/Sunday[1]}` (1980-01-06) is 3'657 days after it
-- (the offsets [time.format] uses for `tai_time` and `gps_time`).
#guard Civil.daysFromCivil 1958 1 1 == -4383
#guard Civil.daysFromCivil 1980 1 6 == 3657

-- `format("{:%T}", 10'000s)` is `02:46:40` ([time.format]/4 example).
#guard Format.timeOfDayT 10000 == "02:46:40"

end CppStd.Time.Part05
