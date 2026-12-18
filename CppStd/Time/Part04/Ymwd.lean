import CppStd.Time.Part04.Cal
import CppStd.Time.Part04.Support

/-!
# [time.cal.ymwd] Class `year_month_weekday`
-/

namespace CppStd.Time.Part04

/-- [time.cal.ymwd.overview] synopsis: the class stores a `chrono::year` in
`y_`, a `chrono::month` in `m_` and a `chrono::weekday_indexed` in `wdi_`. -/
structure YearMonthWeekday where
  /-- `y_` -/
  y : Year
  /-- `m_` -/
  m : Month
  /-- `wdi_` -/
  wdi : WeekdayIndexed
  deriving Repr, DecidableEq, Inhabited

namespace YearMonthWeekday

/-! ## [time.cal.ymwd.overview] Overview -/

/-- [time.cal.ymwd.overview]/2: `year_month_weekday` is a trivially copyable
and standard-layout class type: its members `year`, `month` and
`weekday_indexed` (a class of two scalar-like members) are trivially
copyable and standard-layout, it has no user-provided copy operations and no
virtual functions. -/
abbrev YearMonthWeekday.typeDesc : TypeDesc :=
  .class_ [Year.typeDesc, Month.typeDesc, WeekdayIndexed.typeDesc] false false false

theorem triviallyCopyable :
    YearMonthWeekday.typeDesc.triviallyCopyable = true ∧ YearMonthWeekday.typeDesc.standardLayout = true :=
  class_prop_scalar _ (by
    intro m hm
    simp only [YearMonthWeekday.typeDesc, List.mem_cons] at hm
    rcases hm with rfl | rfl | rfl | hm
    · exact year_typeDesc_props
    · exact month_typeDesc_props
    · exact weekdayIndexed_typeDesc_props
    · cases hm)

example : YearMonthWeekday.typeDesc = .class_ [Year.typeDesc, Month.typeDesc, WeekdayIndexed.typeDesc] false false false := rfl

/-- [time.cal.ymwd.overview]/1: `year_month_weekday` represents a specific
year, month, and *n*-th weekday of the month. It is a field-based time point
with a resolution of `days`; it supports `years`- and `months`-oriented
arithmetic (not `days`-oriented arithmetic), offers a conversion to
`sys_days`, and meets the `Cpp17EqualityComparable` requirements. -/
structure Overview where
  /-- The date represented: the `index()`th `weekday()` of `year()/month()`. -/
  representedDay : YearMonthWeekday → Int
  /-- The resolution of the time point. -/
  resolution : Resolution
  /-- `years`-oriented arithmetic. -/
  addYears : YearMonthWeekday → Years → YearMonthWeekday
  /-- `years`-oriented subtraction. -/
  subYears : YearMonthWeekday → Years → YearMonthWeekday
  /-- `months`-oriented arithmetic. -/
  addMonths : YearMonthWeekday → Months → YearMonthWeekday
  /-- `months`-oriented subtraction. -/
  subMonths : YearMonthWeekday → Months → YearMonthWeekday
  /-- The conversion to `sys_days`. -/
  toSysDays : YearMonthWeekday → SysDays
  /-- `operator==`. -/
  eq : YearMonthWeekday → YearMonthWeekday → Bool
  /-- Whether `days`-oriented arithmetic is supported: it is not. -/
  supportsDaysArithmetic : Bool

/-! ## [time.cal.ymwd.members] Member functions -/

/-- [time.cal.ymwd.members]/1 `year_month_weekday(const chrono::year& y, const
chrono::month& m, const chrono::weekday_indexed& wdi) noexcept`: initializes
`y_` with `y`, `m_` with `m`, and `wdi_` with `wdi`. -/
def make (y : Year) (m : Month) (wdi : WeekdayIndexed) : YearMonthWeekday := ⟨y, m, wdi⟩

@[simp] theorem make_y (y : Year) (m : Month) (wdi : WeekdayIndexed) : (make y m wdi).y = y := rfl
@[simp] theorem make_m (y : Year) (m : Month) (wdi : WeekdayIndexed) : (make y m wdi).m = m := rfl
@[simp] theorem make_wdi (y : Year) (m : Month) (wdi : WeekdayIndexed) : (make y m wdi).wdi = wdi := rfl

/-- [time.cal.ymwd.members]/17–18 `ok() const noexcept`: if any of
`y_.ok()`, `m_.ok()`, `wdi_.ok()` is `false`, `false`; otherwise `true` iff
`*this` represents a valid date (the `index()`th `weekday()` of the month
exists, i.e. its day number does not exceed the last day of the month). -/
def ok (x : YearMonthWeekday) : Bool :=
  decide (x.y.ok && x.m.ok && x.wdi.ok) && decide (ymwdIsValidDate x.y x.m x.wdi.wd x.wdi.index)

@[simp] theorem ok_eq_true_iff (x : YearMonthWeekday) :
    x.ok = true ↔ x.y.ok ∧ x.m.ok ∧ x.wdi.ok ∧ ymwdIsValidDate x.y x.m x.wdi.wd x.wdi.index := by
  simp [ok, and_assoc]

theorem ok_true (x : YearMonthWeekday) (h : x.ok = true) :
    x.y.ok ∧ x.m.ok ∧ x.wdi.ok ∧ ymwdIsValidDate x.y x.m x.wdi.wd x.wdi.index :=
  (ok_eq_true_iff x).mp h

/-- The Constraints of the `operator+=` / `operator-=` / `operator+` / `operator-`
overloads taking `const months&` ([time.cal.ymwd.members]/4, /8;
[time.cal.ymwd.nonmembers]/1, /3, /5). -/
def monthsConstraint (a : ICS) : Prop := monthsOverloadConstraint a

/-- A `months` argument satisfies the Constraints clause. -/
theorem monthsConstraint_of_months (a : ICS) (h : a.convertibleToYears = false) :
    monthsConstraint a := ICS.constraint_of_months a h

/-- A `years` argument does not (so the `years` overload is selected). -/
theorem monthsConstraint_fail_of_years (a : ICS) (h : a.convertibleToYears = true)
    (h2 : a.toYears < a.toMonths) : ¬ monthsConstraint a := ICS.constraint_fails_of_years a h h2

/-- [time.cal.ymwd.nonmembers]/1–2 `operator+(const year_month_weekday& ymwd,
const months& dm) noexcept` (subject to the Constraints on the `months`
overload): Returns `(ymwd.year() / ymwd.month() + dm) / ymwd.weekday_indexed()`. -/
def addMonths (x : YearMonthWeekday) (dm : Months) : YearMonthWeekday :=
  let ym := YearMonth.addMonths (YearMonth.make x.y x.m) dm
  ⟨ym.y, ym.m, x.wdi⟩

/-- [time.cal.ymwd.nonmembers]/3–4 `operator+(const months& dm, const
year_month_weekday& ymwd)`: Returns `ymwd + dm`. -/
def addMonthsLeft (dm : Months) (x : YearMonthWeekday) : YearMonthWeekday := addMonths x dm

/-- [time.cal.ymwd.nonmembers]/5–6 `operator-(const year_month_weekday& ymwd,
const months& dm)`: Returns `ymwd + (-dm)`. -/
def subMonths (x : YearMonthWeekday) (dm : Months) : YearMonthWeekday :=
  addMonths x dm.neg

/-- [time.cal.ymwd.nonmembers]/7–8 `operator+(const year_month_weekday& ymwd,
const years& dy) noexcept`: Returns `{ymwd.year()+dy, ymwd.month(), ymwd.weekday_indexed()}`. -/
def addYears (x : YearMonthWeekday) (dy : Years) : YearMonthWeekday :=
  ⟨x.y.addYears dy, x.m, x.wdi⟩

/-- [time.cal.ymwd.nonmembers]/9–10 `operator+(const years& dy, const
year_month_weekday& ymwd)`: Returns `ymwd + dy`. -/
def addYearsLeft (dy : Years) (x : YearMonthWeekday) : YearMonthWeekday := addYears x dy

/-- [time.cal.ymwd.nonmembers]/11–12 `operator-(const year_month_weekday& ymwd,
const years& dy)`: Returns `ymwd + (-dy)`. -/
def subYears (x : YearMonthWeekday) (dy : Years) : YearMonthWeekday :=
  addYears x dy.neg

@[simp] theorem addMonths_eq (x : YearMonthWeekday) (dm : Months) :
    addMonths x dm = ⟨(YearMonth.addMonths (YearMonth.make x.y x.m) dm).y,
      (YearMonth.addMonths (YearMonth.make x.y x.m) dm).m, x.wdi⟩ := rfl
@[simp] theorem addMonthsLeft_eq (dm : Months) (x : YearMonthWeekday) :
    addMonthsLeft dm x = addMonths x dm := rfl
@[simp] theorem subMonths_eq (x : YearMonthWeekday) (dm : Months) :
    subMonths x dm = addMonths x dm.neg := rfl
@[simp] theorem addYears_eq (x : YearMonthWeekday) (dy : Years) :
    addYears x dy = ⟨x.y.addYears dy, x.m, x.wdi⟩ := rfl
@[simp] theorem addYearsLeft_eq (dy : Years) (x : YearMonthWeekday) :
    addYearsLeft dy x = addYears x dy := rfl
@[simp] theorem subYears_eq (x : YearMonthWeekday) (dy : Years) :
    subYears x dy = addYears x dy.neg := rfl

/-- `ymwd + dm` keeps the `weekday_indexed` and shifts the `(year, month)`
pair by the `year_month` arithmetic of [time.cal.ym]; when the month of
`ymwd` is valid, `result - ymwd` as `year_month`s equals `dm`. -/
theorem addMonths_wdi (x : YearMonthWeekday) (dm : Months) : (addMonths x dm).wdi = x.wdi := rfl
theorem addMonths_ym (x : YearMonthWeekday) (dm : Months) :
    YearMonth.make (addMonths x dm).y (addMonths x dm).m = YearMonth.addMonths (YearMonth.make x.y x.m) dm := rfl
theorem addMonths_sub (x : YearMonthWeekday) (dm : Months) (hm : 1 ≤ x.m.m ∧ x.m.m ≤ 12) :
    (YearMonth.make (addMonths x dm).y (addMonths x dm).m).subMonthsCount (YearMonth.make x.y x.m) = dm :=
  YearMonth.addMonths_sub _ _ hm

/-- `ymwd + dy` keeps month and `weekday_indexed` and shifts the year;
`ymwd - dy` shifts the year by `-dy`. -/
theorem addYears_y (x : YearMonthWeekday) (dy : Years) : (addYears x dy).y = x.y.addYears dy := rfl
theorem addYears_m (x : YearMonthWeekday) (dy : Years) : (addYears x dy).m = x.m := rfl
theorem addYears_wdi (x : YearMonthWeekday) (dy : Years) : (addYears x dy).wdi = x.wdi := rfl
theorem subYears_y (x : YearMonthWeekday) (dy : Years) : (subYears x dy).y.y = x.y.y - dy.count := rfl

/-- [time.cal.ymwd.members]/5–7 `operator+=(const months& m) noexcept`:
Constraints as for `operator+` with `months`; Effects `*this = *this + m`;
Returns `*this`. -/
def addAssignMonths (x : YearMonthWeekday) (m : Months) : YearMonthWeekday := addMonths x m

/-- [time.cal.ymwd.members]/10–12 `operator-=(const months& m) noexcept`:
Effects `*this = *this - m`; Returns `*this`. -/
def subAssignMonths (x : YearMonthWeekday) (m : Months) : YearMonthWeekday := subMonths x m

/-- [time.cal.ymwd.members]/13–14 `operator+=(const years& y) noexcept`:
Effects `*this = *this + y`; Returns `*this`. -/
def addAssignYears (x : YearMonthWeekday) (y : Years) : YearMonthWeekday := addYears x y

/-- [time.cal.ymwd.members]/15–16 `operator-=(const years& y) noexcept`:
Effects `*this = *this - y`; Returns `*this`. -/
def subAssignYears (x : YearMonthWeekday) (y : Years) : YearMonthWeekday := subYears x y

/-- The compound-assignment members are the non-member operators applied to
`*this`, as their Effects clauses state; the returned value is the new
`*this`. -/
theorem addAssignMonths_spec (x : YearMonthWeekday) (m : Months) : addAssignMonths x m = addMonths x m := rfl
theorem subAssignMonths_spec (x : YearMonthWeekday) (m : Months) : subAssignMonths x m = subMonths x m := rfl
theorem addAssignYears_spec (x : YearMonthWeekday) (y : Years) : addAssignYears x y = addYears x y := rfl
theorem subAssignYears_spec (x : YearMonthWeekday) (y : Years) : subAssignYears x y = subYears x y := rfl

/-- [time.cal.ymwd.members]/19–20 `year() const noexcept`: Returns `y_`. -/
def year (x : YearMonthWeekday) : Year := x.y

/-- [time.cal.ymwd.members]/21–22 `month() const noexcept`: Returns `m_`. -/
def month (x : YearMonthWeekday) : Month := x.m

/-- [time.cal.ymwd.members]/23–24 `weekday() const noexcept`: Returns
`wdi_.weekday()`. -/
def weekday (x : YearMonthWeekday) : Weekday := x.wdi.wd

/-- [time.cal.ymwd.members]/25–26 `index() const noexcept`: Returns
`wdi_.index()`. -/
def index (x : YearMonthWeekday) : Nat := x.wdi.index

/-- [time.cal.ymwd.members]/27–28 `weekday_indexed() const noexcept`: Returns
`wdi_`. -/
def weekdayIndexed (x : YearMonthWeekday) : WeekdayIndexed := x.wdi

/-- [time.cal.ymwd.members]/29–30 `operator sys_days() const noexcept`: if
`y_.ok() && m_.ok() && wdi_.weekday().ok()`, returns a `sys_days` that
represents the date `(index() - 1) * 7` days after the first `weekday()` of
`year()/month()`; if `index()` is 0 the date is 7 days prior to the first
`weekday()`; otherwise the returned value is unspecified. -/
def toSysDays (x : YearMonthWeekday) : SysDays :=
  sysDaysOfInt x.y x.m (ymwdDay x.y x.m x.wdi.wd x.wdi.index)

/-- The behavior class of `operator sys_days`: defined when the fields are
ok, unspecified otherwise. -/
def toSysDaysBehavior (x : YearMonthWeekday) : BehaviorClass :=
  if x.y.ok ∧ x.m.ok ∧ x.wdi.wd.ok then .defined else .unspecified

@[simp] theorem toSysDays_eq (x : YearMonthWeekday) :
    x.toSysDays.time_since_epoch.count =
      daysFromCivil x.y.y x.m.m (ymwdDay x.y x.m x.wdi.wd x.wdi.index) := rfl

/-- The `sys_days` is `(index() - 1) * 7` days after the first `weekday()` of
`year()/month()` ([time.cal.ymwd.members]/29–30): its count exceeds that of
the first day of the month by `firstWeekdayDay + 7 * index - 8`, i.e. the
date is day number `firstWeekdayDay + 7 * index - 7` of the month, and
`firstWeekdayDay` is in `[1, 7]`, so for `index()` in `[1, 5]` the date is
`(index() - 1) * 7` days after the first `weekday()`. -/
theorem toSysDays_represents (x : YearMonthWeekday) :
    x.toSysDays.time_since_epoch.count - (sysDaysOfInt x.y x.m 1).time_since_epoch.count
      = ymwdDay x.y x.m x.wdi.wd x.wdi.index - 1 := by
  rw [toSysDays_eq]
  simp only [sysDaysOfInt]
  have h := daysFromCivil_add x.y.y x.m.m 1 ((ymwdDay x.y x.m x.wdi.wd x.wdi.index : Int) - 1)
  have hd : 1 + ((ymwdDay x.y x.m x.wdi.wd x.wdi.index : Int) - 1) = ymwdDay x.y x.m x.wdi.wd x.wdi.index := by omega
  rw [hd] at h
  omega

/-- [time.cal.ymwd.members]/31–32 `explicit operator local_days() const
noexcept`: Returns `local_days{sys_days{*this}.time_since_epoch()}`. -/
def toLocalDays (x : YearMonthWeekday) : LocalDays :=
  ⟨x.toSysDays.time_since_epoch⟩

@[simp] theorem toLocalDays_eq (x : YearMonthWeekday) :
    x.toLocalDays.time_since_epoch = x.toSysDays.time_since_epoch := rfl

/-- [time.cal.ymwd.members]/2–5 `year_month_weekday(const sys_days& dp)
noexcept`: constructs an object which corresponds to the date represented by
`dp`. The draft does not fix the computation; the Remarks clause states the
property it must have: for any `ymwd` with `ymwd.ok()`, `ymwd ==
year_month_weekday{sys_days{ymwd}}`. This is the specification, as a predicate
on the constructor function. -/
def SpecCtorFromSysDays (f : SysDays → YearMonthWeekday) : Prop :=
  ∀ ymwd : YearMonthWeekday, ymwd.ok = true → f (YearMonthWeekday.toSysDays ymwd) = ymwd

/-- A constructor from `sys_days`: the civil date of `dp` together with the
weekday of `dp` and its occurrence number in the month. -/
def ofSysDays (dp : SysDays) : YearMonthWeekday :=
  let ymd := civilFromDays dp.time_since_epoch.count
  let wd := Weekday.ofSysDays dp
  ⟨ymd.y, ymd.m, ⟨wd, ymwdIndexOf ymd wd⟩⟩

/- The concrete constructor reproduces `ymwd` for valid `ymwd`: checked on
the example dates below ([time.cal.ymwd.members]/5 Remarks). -/
#guard ofSysDays (YearMonthWeekday.toSysDays (make (Year.ofInt 2024) Month.January (Weekday.Thursday.index 1))) ==
  make (Year.ofInt 2024) Month.January (Weekday.Thursday.index 1)
#guard ofSysDays (YearMonthWeekday.toSysDays (make (Year.ofInt 2024) Month.January (Weekday.Monday.index 5))) ==
  make (Year.ofInt 2024) Month.January (Weekday.Monday.index 5)
#guard ofSysDays (sysDaysOf (Year.ofInt 1970) Month.January (Day.ofUnsigned 1)) ==
  make (Year.ofInt 1970) Month.January (Weekday.Thursday.index 1)

/-- [time.cal.ymwd.members]/6–7 `explicit year_month_weekday(const local_days&
dp) noexcept`: Equivalent to constructing with
`sys_days{dp.time_since_epoch()}`. -/
def ofLocalDays (dp : LocalDays) : YearMonthWeekday :=
  ofSysDays ⟨dp.time_since_epoch⟩

@[simp] theorem ofLocalDays_eq (dp : LocalDays) :
    ofLocalDays dp = ofSysDays ⟨dp.time_since_epoch⟩ := rfl

/-! ## [time.cal.ymwd.nonmembers] Non-member functions -/

/-- [time.cal.ymwd.nonmembers]/1 `operator==`: Returns `x.year() == y.year() &&
x.month() == y.month() && x.weekday_indexed() == y.weekday_indexed()`. -/
def eq (x y : YearMonthWeekday) : Bool :=
  x.y == y.y && x.m == y.m && WeekdayIndexed.eq x.wdi y.wdi

theorem eq_iff {x y : YearMonthWeekday} : eq x y = true ↔ x = y := by
  cases x; cases y
  simp [eq, beq_iff_eq, YearMonthWeekday.mk.injEq, WeekdayIndexed.eq_iff, and_assoc]

/-- [time.cal.ymwd.overview]/1: `operator==` is reflexive, symmetric and
transitive, so the class meets `Cpp17EqualityComparable`. -/
theorem equalityComparable : EqualityComparable eq :=
  equalityComparable_of_eq _ (fun a b => eq_iff)

/-- [time.cal.ymwd.nonmembers]/13–14 `operator<<`: Effects equivalent to
`return os << format(os.getloc(), STATICALLY-WIDEN<charT>("{}/{:L}/{:L}"),
ymwd.year(), ymwd.month(), ymwd.weekday_indexed());`. -/
def streamFmt : String := "{}/{:L}/{:L}"

/-- The `operator<<` for `year_month_weekday` ([time.cal.ymwd.nonmembers]/13). -/
def stream (os : Ostream) (x : YearMonthWeekday) : Ostream :=
  os.insertFormat streamFmt [os.loc.year x.y, os.loc.month x.m, os.loc.weekdayIndexed x.wdi]

theorem stream_eq (os : Ostream) (x : YearMonthWeekday) :
    stream os x = os.insertStr (os.loc.year x.y ++ "/" ++ os.loc.month x.m ++ "/" ++ os.loc.weekdayIndexed x.wdi) := by
  simp [stream, streamFmt, Ostream.insertFormat_three]

/-- The overview of [time.cal.ymwd.overview]/1 instantiated with the member
and non-member functions specified above. -/
def overview : Overview where
  representedDay x := ymwdDay x.y x.m x.wdi.wd x.wdi.index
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

/-- The `ok()` dates of a valid `year_month_weekday` are exactly the days
`(index() - 1) * 7` after the first `weekday()` of the month, so
`ok()` is `true` iff `ymwdDay` lands within the month ([time.cal.ymwd.members]/17–18,
/29–30). -/
theorem ok_iff_day_in_month (x : YearMonthWeekday) :
    x.ok = true ↔ x.y.ok ∧ x.m.ok ∧ x.wdi.ok ∧ 1 ≤ x.wdi.index ∧
      ymwdDay x.y x.m x.wdi.wd x.wdi.index ≤ lastDayOf x.y x.m := by
  simp [ok, ymwdIsValidDate, and_assoc]

/- Examples ([time.cal.ymwd]): January 2024 begins on a Monday, so
`January/Monday[5]` is the 29th and `ok()`, while `January/Thursday[5]` has no
fifth Thursday and is not `ok()`. -/
#guard (make (Year.ofInt 2024) Month.January (Weekday.Monday.index 5)).ok = true
#guard (make (Year.ofInt 2024) Month.January (Weekday.Thursday.index 5)).ok = false
#guard (make (Year.ofInt 2024) Month.January (Weekday.Monday.index 5)).toSysDays.time_since_epoch.count == daysFromCivil 2024 1 29

end YearMonthWeekday

end CppStd.Time.Part04
