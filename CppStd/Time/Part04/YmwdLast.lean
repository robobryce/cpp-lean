import CppStd.Time.Part04.Cal
import CppStd.Time.Part04.Support

/-!
# [time.cal.ymwdlast] Class `year_month_weekday_last`
-/

namespace CppStd.Time.Part04

/-- [time.cal.ymwdlast.overview] synopsis: the class stores a `chrono::year`
in `y_`, a `chrono::month` in `m_` and a `chrono::weekday_last` in `wdl_`. -/
structure YearMonthWeekdayLast where
  /-- `y_` -/
  y : Year
  /-- `m_` -/
  m : Month
  /-- `wdl_` -/
  wdl : WeekdayLast
  deriving Repr, DecidableEq, Inhabited

namespace YearMonthWeekdayLast

/-! ## [time.cal.ymwdlast.overview] Overview -/

/-- [time.cal.ymwdlast.overview]/2: the members of `year_month_weekday_last`
are `year`, `month` and `weekday_last`; it has no user-provided copy
operations and no virtual functions. -/
abbrev typeDesc : TypeDesc :=
  .class_ [Year.typeDesc, Month.typeDesc, WeekdayLast.typeDesc] false false false

/-- [time.cal.ymwdlast.overview]/2: `year_month_weekday_last` is a trivially
copyable and standard-layout class type. -/
theorem triviallyCopyable :
    typeDesc.triviallyCopyable = true ∧ typeDesc.standardLayout = true :=
  class_prop_scalar _ (by
    intro m hm
    simp only [typeDesc, List.mem_cons] at hm
    rcases hm with rfl | rfl | rfl | hm
    · exact year_typeDesc_props
    · exact month_typeDesc_props
    · exact weekdayLast_typeDesc_props
    · cases hm)

/-- [time.cal.ymwdlast.overview]/1: `year_month_weekday_last` represents a
specific year, month, and the last weekday of the month. It is a field-based
time point with a resolution of `days`; it supports `years`- and
`months`-oriented arithmetic (not `days`-oriented arithmetic), offers a
conversion to `sys_days`, and meets the `Cpp17EqualityComparable`
requirements. -/
structure Overview where
  /-- The date represented: the last `weekday()` of `year()/month()`. -/
  representedDay : YearMonthWeekdayLast → Int
  /-- The resolution of the time point. -/
  resolution : Resolution
  /-- `years`-oriented arithmetic. -/
  addYears : YearMonthWeekdayLast → Years → YearMonthWeekdayLast
  /-- `years`-oriented subtraction. -/
  subYears : YearMonthWeekdayLast → Years → YearMonthWeekdayLast
  /-- `months`-oriented arithmetic. -/
  addMonths : YearMonthWeekdayLast → Months → YearMonthWeekdayLast
  /-- `months`-oriented subtraction. -/
  subMonths : YearMonthWeekdayLast → Months → YearMonthWeekdayLast
  /-- The conversion to `sys_days`. -/
  toSysDays : YearMonthWeekdayLast → SysDays
  /-- `operator==`. -/
  eq : YearMonthWeekdayLast → YearMonthWeekdayLast → Bool
  /-- Whether `days`-oriented arithmetic is supported: it is not. -/
  supportsDaysArithmetic : Bool

/-! ## [time.cal.ymwdlast.members] Member functions -/

/-- [time.cal.ymwdlast.members]/1 `year_month_weekday_last(const chrono::year&
y, const chrono::month& m, const chrono::weekday_last& wdl) noexcept`:
initializes `y_` with `y`, `m_` with `m`, and `wdl_` with `wdl`. -/
def make (y : Year) (m : Month) (wdl : WeekdayLast) : YearMonthWeekdayLast := ⟨y, m, wdl⟩

@[simp] theorem make_y (y : Year) (m : Month) (wdl : WeekdayLast) : (make y m wdl).y = y := rfl
@[simp] theorem make_m (y : Year) (m : Month) (wdl : WeekdayLast) : (make y m wdl).m = m := rfl
@[simp] theorem make_wdl (y : Year) (m : Month) (wdl : WeekdayLast) : (make y m wdl).wdl = wdl := rfl

/-- [time.cal.ymwdlast.members]/13–14 `ok() const noexcept`: Returns
`y_.ok() && m_.ok() && wdl_.ok()`. -/
def ok (x : YearMonthWeekdayLast) : Bool := (decide x.y.ok && decide x.m.ok && decide x.wdl.ok)

@[simp] theorem ok_eq_true_iff (x : YearMonthWeekdayLast) :
    x.ok = true ↔ x.y.ok ∧ x.m.ok ∧ x.wdl.ok := by
  simp [ok, and_assoc]

/-- The Constraints of the `operator+=` / `operator-=` / `operator+` / `operator-`
overloads taking `const months&` ([time.cal.ymwdlast.members]/3;
[time.cal.ymwdlast.nonmembers]/1, /3, /5). -/
def monthsConstraint (a : ICS) : Prop := monthsOverloadConstraint a

/-- A `months` argument satisfies the Constraints clause. -/
theorem monthsConstraint_of_months (a : ICS) (h : a.convertibleToYears = false) :
    monthsConstraint a := ICS.constraint_of_months a h

/-- A `years` argument does not (so the `years` overload is selected). -/
theorem monthsConstraint_fail_of_years (a : ICS) (h : a.convertibleToYears = true)
    (h2 : a.toYears < a.toMonths) : ¬ monthsConstraint a := ICS.constraint_fails_of_years a h h2

/-- [time.cal.ymwdlast.nonmembers]/1–2 `operator+(const year_month_weekday_last&
ymwdl, const months& dm) noexcept` (subject to the Constraints on the
`months` overload): Returns `(ymwdl.year() / ymwdl.month() + dm) /
ymwdl.weekday_last()`. -/
def addMonths (x : YearMonthWeekdayLast) (dm : Months) : YearMonthWeekdayLast :=
  let ym := YearMonth.addMonths (YearMonth.make x.y x.m) dm
  ⟨ym.y, ym.m, x.wdl⟩

/-- [time.cal.ymwdlast.nonmembers]/3–4 `operator+(const months& dm, const
year_month_weekday_last& ymwdl)`: Returns `ymwdl + dm`. -/
def addMonthsLeft (dm : Months) (x : YearMonthWeekdayLast) : YearMonthWeekdayLast := addMonths x dm

/-- [time.cal.ymwdlast.nonmembers]/5–6 `operator-(const year_month_weekday_last&
ymwdl, const months& dm)`: Returns `ymwdl + (-dm)`. -/
def subMonths (x : YearMonthWeekdayLast) (dm : Months) : YearMonthWeekdayLast :=
  addMonths x dm.neg

/-- [time.cal.ymwdlast.nonmembers]/7–8 `operator+(const year_month_weekday_last&
ymwdl, const years& dy) noexcept`: Returns `{ymwdl.year()+dy, ymwdl.month(),
ymwdl.weekday_last()}`. -/
def addYears (x : YearMonthWeekdayLast) (dy : Years) : YearMonthWeekdayLast :=
  ⟨x.y.addYears dy, x.m, x.wdl⟩

/-- [time.cal.ymwdlast.nonmembers]/9–10 `operator+(const years& dy, const
year_month_weekday_last& ymwdl)`: Returns `ymwdl + dy`. -/
def addYearsLeft (dy : Years) (x : YearMonthWeekdayLast) : YearMonthWeekdayLast := addYears x dy

/-- [time.cal.ymwdlast.nonmembers]/11–12 `operator-(const year_month_weekday_last&
ymwdl, const years& dy)`: Returns `ymwdl + (-dy)`. -/
def subYears (x : YearMonthWeekdayLast) (dy : Years) : YearMonthWeekdayLast :=
  addYears x dy.neg

@[simp] theorem addMonthsLeft_eq (dm : Months) (x : YearMonthWeekdayLast) :
    addMonthsLeft dm x = addMonths x dm := rfl
@[simp] theorem subMonths_eq (x : YearMonthWeekdayLast) (dm : Months) :
    subMonths x dm = addMonths x dm.neg := rfl
@[simp] theorem addYearsLeft_eq (dy : Years) (x : YearMonthWeekdayLast) :
    addYearsLeft dy x = addYears x dy := rfl
@[simp] theorem subYears_eq (x : YearMonthWeekdayLast) (dy : Years) :
    subYears x dy = addYears x dy.neg := rfl

/-- `ymwdl + dm` keeps the `weekday_last` and shifts the `(year, month)` pair
by the `year_month` arithmetic of [time.cal.ym]; when the month of `ymwdl`
is valid, `result - ymwdl` as `year_month`s equals `dm`. -/
theorem addMonths_wdl (x : YearMonthWeekdayLast) (dm : Months) : (addMonths x dm).wdl = x.wdl := rfl
theorem addMonths_ym (x : YearMonthWeekdayLast) (dm : Months) :
    YearMonth.make (addMonths x dm).y (addMonths x dm).m = YearMonth.addMonths (YearMonth.make x.y x.m) dm := rfl
theorem addMonths_sub (x : YearMonthWeekdayLast) (dm : Months) (hm : 1 ≤ x.m.m ∧ x.m.m ≤ 12) :
    (YearMonth.make (addMonths x dm).y (addMonths x dm).m).subMonthsCount (YearMonth.make x.y x.m) = dm :=
  YearMonth.addMonths_sub _ _ hm

/-- `ymwdl + dy` keeps month and `weekday_last` and shifts the year;
`ymwdl - dy` shifts the year by `-dy`. -/
theorem addYears_y (x : YearMonthWeekdayLast) (dy : Years) : (addYears x dy).y = x.y.addYears dy := rfl
theorem addYears_m (x : YearMonthWeekdayLast) (dy : Years) : (addYears x dy).m = x.m := rfl
theorem addYears_wdl (x : YearMonthWeekdayLast) (dy : Years) : (addYears x dy).wdl = x.wdl := rfl
theorem subYears_y (x : YearMonthWeekdayLast) (dy : Years) : (subYears x dy).y.y = x.y.y - dy.count := rfl

/-- [time.cal.ymwdlast.members]/3–4 `operator+=(const months& m) noexcept`:
Constraints as for `operator+` with `months`; Effects `*this = *this + m`;
Returns `*this`. -/
def addAssignMonths (x : YearMonthWeekdayLast) (m : Months) : YearMonthWeekdayLast := addMonths x m

/-- [time.cal.ymwdlast.members]/7–8 `operator-=(const months& m) noexcept`:
Effects `*this = *this - m`; Returns `*this`. -/
def subAssignMonths (x : YearMonthWeekdayLast) (m : Months) : YearMonthWeekdayLast := subMonths x m

/-- [time.cal.ymwdlast.members]/9–10 `operator+=(const years& y) noexcept`:
Effects `*this = *this + y`; Returns `*this`. -/
def addAssignYears (x : YearMonthWeekdayLast) (y : Years) : YearMonthWeekdayLast := addYears x y

/-- [time.cal.ymwdlast.members]/11–12 `operator-=(const years& y) noexcept`:
Effects `*this = *this - y`; Returns `*this`. -/
def subAssignYears (x : YearMonthWeekdayLast) (y : Years) : YearMonthWeekdayLast := subYears x y

/-- The compound-assignment members are the non-member operators applied to
`*this`, as their Effects clauses state. -/
theorem addAssignMonths_spec (x : YearMonthWeekdayLast) (m : Months) : addAssignMonths x m = addMonths x m := rfl
theorem subAssignMonths_spec (x : YearMonthWeekdayLast) (m : Months) : subAssignMonths x m = subMonths x m := rfl
theorem addAssignYears_spec (x : YearMonthWeekdayLast) (y : Years) : addAssignYears x y = addYears x y := rfl
theorem subAssignYears_spec (x : YearMonthWeekdayLast) (y : Years) : subAssignYears x y = subYears x y := rfl

/-- [time.cal.ymwdlast.members]/15–16 `year() const noexcept`: Returns `y_`. -/
def year (x : YearMonthWeekdayLast) : Year := x.y

/-- [time.cal.ymwdlast.members]/17–18 `month() const noexcept`: Returns `m_`. -/
def month (x : YearMonthWeekdayLast) : Month := x.m

/-- [time.cal.ymwdlast.members]/19–20 `weekday() const noexcept`: Returns
`wdl_.weekday()`. -/
def weekday (x : YearMonthWeekdayLast) : Weekday := x.wdl.wd

/-- [time.cal.ymwdlast.members]/21–22 `weekday_last() const noexcept`: Returns
`wdl_`. -/
def weekdayLast (x : YearMonthWeekdayLast) : WeekdayLast := x.wdl

/-- The last `weekday()` of `year()/month()`: day `first + 7 * k` of the
month, the largest such day not exceeding the last day of the month. -/
def lastWeekdayDay (y : Year) (m : Month) (wd : Weekday) : Int :=
  let first := firstWeekdayDay y m wd
  let last := lastDayOf y m
  first + 7 * ((last - first) / 7)

/-- [time.cal.ymwdlast.members]/23–24 `operator sys_days() const noexcept`:
if `y_.ok() && m_.ok() && wdl_.ok()`, returns a `sys_days` that represents
the date `y_/m_/wdl_.weekday()` of the last week of `y_/m()`; otherwise the
returned value is unspecified. -/
def toSysDays (x : YearMonthWeekdayLast) : SysDays :=
  sysDaysOfInt x.y x.m (lastWeekdayDay x.y x.m x.wdl.wd)

/-- The behavior class of `operator sys_days`: defined when the fields are
ok, unspecified otherwise. -/
def toSysDaysBehavior (x : YearMonthWeekdayLast) : BehaviorClass :=
  if x.y.ok ∧ x.m.ok ∧ x.wdl.ok then .defined else .unspecified

@[simp] theorem toSysDays_eq (x : YearMonthWeekdayLast) :
    x.toSysDays.time_since_epoch.count = daysFromCivil x.y.y x.m.m (lastWeekdayDay x.y x.m x.wdl.wd) := rfl

/-- When `y`, `m` and `wd` are valid, `lastWeekdayDay` is a day of the last
week of `y/m` falling on `wd`: it is at most the last day of the month, less
than seven days before it (so it lies in the last week of the month), and
differs from the first `wd` of the month by a multiple of 7. -/
theorem lastWeekdayDay_spec (y : Year) (m : Month) (wd : Weekday) (hy : y.ok) (hm : m.ok)
    (hwd : wd.ok) :
    let first := firstWeekdayDay y m wd
    let last := lastDayOf y m
    let d := first + 7 * ((last - first) / 7)
    1 ≤ first ∧ first ≤ 7 ∧ first ≤ last ∧ d ≤ last ∧ last - d < 7 ∧ (d - first) % 7 = 0 := by
  have hb := firstWeekdayDay_bounds y m wd hwd
  have hlast := lastDayOf_bounds (y := y) (m := m) hm
  have hwd' : wd.wd ≤ 6 := hwd
  have hy' : -32767 ≤ y.y ∧ y.y ≤ 32767 := hy
  have hm' : 1 ≤ m.m ∧ m.m ≤ 12 := hm
  intro first last d
  have h7 : (0 : Int) ≤ 7 := by decide
  have hem0 := Int.emod_nonneg (last - first) (by decide : (7 : Int) ≠ 0)
  have hem : (last - first) % 7 < 7 := by
    have := Int.emod_lt (b := 7) (last - first) (by decide)
    simpa using this
  omega

/-- [time.cal.ymwdlast.members]/25–26 `explicit operator local_days() const
noexcept`: Returns `local_days{sys_days{*this}.time_since_epoch()}`. -/
def toLocalDays (x : YearMonthWeekdayLast) : LocalDays :=
  ⟨x.toSysDays.time_since_epoch⟩

@[simp] theorem toLocalDays_eq (x : YearMonthWeekdayLast) :
    x.toLocalDays.time_since_epoch = x.toSysDays.time_since_epoch := rfl

/-! ## [time.cal.ymwdlast.nonmembers] Non-member functions -/

/-- [time.cal.ymwdlast.nonmembers]/13 `operator==`: Returns
`x.year() == y.year() && x.month() == y.month() && x.weekday_last() == y.weekday_last()`. -/
def eq (x y : YearMonthWeekdayLast) : Bool :=
  x.y == y.y && x.m == y.m && WeekdayLast.eq x.wdl y.wdl

theorem eq_iff {x y : YearMonthWeekdayLast} : eq x y = true ↔ x = y := by
  cases x; cases y
  simp [eq, beq_iff_eq, YearMonthWeekdayLast.mk.injEq, WeekdayLast.eq_iff, and_assoc]

/-- [time.cal.ymwdlast.overview]/1: `operator==` is reflexive, symmetric and
transitive, so the class meets `Cpp17EqualityComparable`. -/
theorem equalityComparable : EqualityComparable eq :=
  equalityComparable_of_eq _ (fun a b => eq_iff)

/-- [time.cal.ymwdlast.nonmembers]/14–15 `operator<<`: Effects equivalent to
`return os << format(os.getloc(), STATICALLY-WIDEN<charT>("{}/{:L}/{:L}"),
ymwd.year(), ymwd.month(), ymwd.weekday_last());`. -/
def streamFmt : String := "{}/{:L}/{:L}"

/-- The `operator<<` for `year_month_weekday_last` ([time.cal.ymwdlast.nonmembers]/14). -/
def stream (os : Ostream) (x : YearMonthWeekdayLast) : Ostream :=
  os.insertFormat streamFmt [os.loc.year x.y, os.loc.month x.m, os.loc.weekdayLast x.wdl]

theorem stream_eq (os : Ostream) (x : YearMonthWeekdayLast) :
    stream os x =
      os.insertStr (os.loc.year x.y ++ "/" ++ os.loc.month x.m ++ "/" ++ os.loc.weekdayLast x.wdl) := by
  simp [stream, streamFmt, Ostream.insertFormat_three]

/-- The overview of [time.cal.ymwdlast.overview]/1 instantiated with the
member and non-member functions specified above. -/
def overview : Overview where
  representedDay x := lastWeekdayDay x.y x.m x.wdl.wd
  resolution := .days
  addYears := addYears
  subYears := subYears
  addMonths := addMonths
  subMonths := subMonths
  toSysDays := toSysDays
  eq := eq
  supportsDaysArithmetic := false

@[simp] theorem overview_addYears : overview.addYears = addYears := rfl
@[simp] theorem overview_subYears : overview.subYears = subYears := rfl
@[simp] theorem overview_addMonths : overview.addMonths = addMonths := rfl
@[simp] theorem overview_subMonths : overview.subMonths = subMonths := rfl
@[simp] theorem overview_toSysDays : overview.toSysDays = toSysDays := rfl
@[simp] theorem overview_eq : overview.eq = eq := rfl

/- Examples ([time.cal.ymwdlast]): the last Monday of January 2024 is the
29th, the last Friday of February 2024 is the 23rd (2024 is a leap year, the
29th is a Thursday), and the last Sunday of February 2015 (28 days, starting
on a Sunday) is the 22nd. -/
#guard (make (Year.ofInt 2024) Month.January ⟨Weekday.Monday⟩).toSysDays.time_since_epoch.count
  == daysFromCivil 2024 1 29
#guard (make (Year.ofInt 2024) Month.February ⟨Weekday.Friday⟩).toSysDays.time_since_epoch.count
  == daysFromCivil 2024 2 23
#guard (make (Year.ofInt 2015) Month.February ⟨Weekday.Sunday⟩).toSysDays.time_since_epoch.count
  == daysFromCivil 2015 2 22
#guard (make (Year.ofInt 2024) Month.February ⟨Weekday.Thursday⟩).toSysDays.time_since_epoch.count
  == daysFromCivil 2024 2 29
#guard (make (Year.ofInt 2024) Month.February ⟨Weekday.Monday⟩).ok = true
#guard (make (Year.ofInt 2024) (Month.ofUnsigned 13 : Month) ⟨Weekday.Monday⟩).ok = false

end YearMonthWeekdayLast

end CppStd.Time.Part04
