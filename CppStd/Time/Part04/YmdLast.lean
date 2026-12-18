import CppStd.Time.Part04.Cal
import CppStd.Time.Part04.Support

/-!
# [time.cal.ymdlast] Class `year_month_day_last`
-/

namespace CppStd.Time.Part04

/-- [time.cal.ymdlast.overview] synopsis: the class stores a `chrono::year`
in `y_` and a `chrono::month_day_last` in `mdl_` (exposition-only members). -/
structure YearMonthDayLast where
  /-- `y_` -/
  y : Year
  /-- `mdl_` -/
  mdl : MonthDayLast
  deriving Repr, DecidableEq, Inhabited

namespace YearMonthDayLast

/-! ## [time.cal.ymdlast.members] Member functions -/

/-- [time.cal.ymdlast.members]/25–26 `ok() const noexcept`: Returns
`y_.ok() && mdl_.ok()`. -/
def ok (x : YearMonthDayLast) : Bool := (decide x.y.ok && decide x.mdl.ok)

@[simp] theorem ok_eq_true_iff (x : YearMonthDayLast) :
    x.ok = true ↔ x.y.ok ∧ x.mdl.ok := by
  simp [ok]

theorem ok_true (x : YearMonthDayLast) (h : x.ok = true) : x.y.ok ∧ x.mdl.ok :=
  (ok_eq_true_iff x).mp h

/-- [time.cal.ymdlast.members]/1 `year_month_day_last(const chrono::year& y, const
chrono::month_day_last& mdl) noexcept`: initializes `y_` with `y` and `mdl_`
with `mdl`. -/
def make (y : Year) (mdl : MonthDayLast) : YearMonthDayLast := ⟨y, mdl⟩

@[simp] theorem make_y (y : Year) (mdl : MonthDayLast) : (make y mdl).y = y := rfl
@[simp] theorem make_mdl (y : Year) (mdl : MonthDayLast) : (make y mdl).mdl = mdl := rfl

/-- The Constraints of the `operator+=` / `operator-=` / `operator+` / `operator-`
overloads taking `const months&` ([time.cal.ymdlast.members]/2, /6;
[time.cal.ymdlast.nonmembers]/1, /3, /5). -/
def monthsConstraint (a : ICS) : Prop := monthsOverloadConstraint a

/-- A `months` argument satisfies the Constraints clause. -/
theorem monthsConstraint_of_months (a : ICS) (h : a.convertibleToYears = false) :
    monthsConstraint a := ICS.constraint_of_months a h

/-- A `years` argument does not (so the `years` overload is selected). -/
theorem monthsConstraint_fail_of_years (a : ICS) (h : a.convertibleToYears = true)
    (h2 : a.toYears < a.toMonths) : ¬ monthsConstraint a := ICS.constraint_fails_of_years a h h2

/-- [time.cal.ymdlast.nonmembers]/3–4 `operator+(const year_month_day_last& ymdl,
const months& dm) noexcept` (subject to the Constraints on the `months`
overload): Returns `(ymdl.year() / ymdl.month() + dm) / last`. -/
def addMonths (x : YearMonthDayLast) (dm : Months) : YearMonthDayLast :=
  let ym := YearMonth.addMonths (YearMonth.make x.y x.mdl.m) dm
  ⟨ym.y, MonthDayLast.make ym.m⟩

/-- [time.cal.ymdlast.nonmembers]/5–6 `operator+(const months& dm, const
year_month_day_last& ymdl)`: Returns `ymdl + dm`. -/
def addMonthsLeft (dm : Months) (x : YearMonthDayLast) : YearMonthDayLast := addMonths x dm

/-- [time.cal.ymdlast.nonmembers]/7–8 `operator-(const year_month_day_last& ymdl,
const months& dm)`: Returns `ymdl + (-dm)`. -/
def subMonths (x : YearMonthDayLast) (dm : Months) : YearMonthDayLast :=
  addMonths x dm.neg

/-- [time.cal.ymdlast.nonmembers]/9–10 `operator+(const year_month_day_last& ymdl,
const years& dy) noexcept`: Returns `{ymdl.year()+dy, ymdl.month_day_last()}`. -/
def addYears (x : YearMonthDayLast) (dy : Years) : YearMonthDayLast :=
  ⟨x.y.addYears dy, x.mdl⟩

/-- [time.cal.ymdlast.nonmembers]/11–12 `operator+(const years& dy, const
year_month_day_last& ymdl)`: Returns `ymdl + dy`. -/
def addYearsLeft (dy : Years) (x : YearMonthDayLast) : YearMonthDayLast := addYears x dy

/-- [time.cal.ymdlast.nonmembers]/13–14 `operator-(const year_month_day_last& ymdl,
const years& dy)`: Returns `ymdl + (-dy)`. -/
def subYears (x : YearMonthDayLast) (dy : Years) : YearMonthDayLast :=
  addYears x dy.neg

@[simp] theorem addMonths_eq (x : YearMonthDayLast) (dm : Months) :
    addMonths x dm = ⟨(YearMonth.addMonths (YearMonth.make x.y x.mdl.m) dm).y,
      MonthDayLast.make (YearMonth.addMonths (YearMonth.make x.y x.mdl.m) dm).m⟩ := rfl
@[simp] theorem addMonthsLeft_eq (dm : Months) (x : YearMonthDayLast) :
    addMonthsLeft dm x = addMonths x dm := rfl
@[simp] theorem subMonths_eq (x : YearMonthDayLast) (dm : Months) :
    subMonths x dm = addMonths x dm.neg := rfl
@[simp] theorem addYears_eq (x : YearMonthDayLast) (dy : Years) :
    addYears x dy = ⟨x.y.addYears dy, x.mdl⟩ := rfl
@[simp] theorem addYearsLeft_eq (dy : Years) (x : YearMonthDayLast) :
    addYearsLeft dy x = addYears x dy := rfl
@[simp] theorem subYears_eq (x : YearMonthDayLast) (dy : Years) :
    subYears x dy = addYears x dy.neg := rfl

/-- `ymdl + dy` keeps the month-day-last and shifts the year; `ymdl - dy`
shifts the year by `-dy` ([time.cal.year.nonmembers] `year + years`). -/
theorem addYears_y (x : YearMonthDayLast) (dy : Years) : (addYears x dy).y = x.y.addYears dy := rfl
theorem addYears_mdl (x : YearMonthDayLast) (dy : Years) : (addYears x dy).mdl = x.mdl := rfl
theorem subYears_y (x : YearMonthDayLast) (dy : Years) :
    (subYears x dy).y.y = x.y.y - dy.count := rfl

/-- [time.cal.ymdlast.members]/3–4 `operator+=(const months& m) noexcept`:
Effects `*this = *this + m`; Returns `*this`. The function gives the new
value of `*this`, which is also the value the returned reference designates. -/
def addAssignMonths (x : YearMonthDayLast) (m : Months) : YearMonthDayLast := addMonths x m

/-- [time.cal.ymdlast.members]/7–8 `operator-=(const months& m) noexcept`:
Effects `*this = *this - m`; Returns `*this`. -/
def subAssignMonths (x : YearMonthDayLast) (m : Months) : YearMonthDayLast := subMonths x m

/-- [time.cal.ymdlast.members]/9–10 `operator+=(const years& y) noexcept`:
Effects `*this = *this + y`; Returns `*this`. -/
def addAssignYears (x : YearMonthDayLast) (y : Years) : YearMonthDayLast := addYears x y

/-- [time.cal.ymdlast.members]/11–12 `operator-=(const years& y) noexcept`:
Effects `*this = *this - y`; Returns `*this`. -/
def subAssignYears (x : YearMonthDayLast) (y : Years) : YearMonthDayLast := subYears x y

/-- The compound-assignment members are the non-member operators applied to
`*this`, as their Effects clauses state ([time.cal.ymdlast.members]/3, /7,
/9, /11); the returned value is the new `*this`. -/
theorem addAssignMonths_spec (x : YearMonthDayLast) (m : Months) : addAssignMonths x m = addMonths x m := rfl
theorem subAssignMonths_spec (x : YearMonthDayLast) (m : Months) : subAssignMonths x m = subMonths x m := rfl
theorem addAssignYears_spec (x : YearMonthDayLast) (y : Years) : addAssignYears x y = addYears x y := rfl
theorem subAssignYears_spec (x : YearMonthDayLast) (y : Years) : subAssignYears x y = subYears x y := rfl

/-- `operator+` with `months` is a `year_month` shift: the year and month of
`ymdl + dm` are those of `ymdl.year() / ymdl.month() + dm`
([time.cal.ym]), so the month of the result is valid, and when `ymdl.month()`
is valid `result - ymdl` (as `year_month`s) equals `dm`. -/
theorem addMonths_ym (x : YearMonthDayLast) (dm : Months) :
    YearMonth.make (addMonths x dm).y (addMonths x dm).mdl.m =
      YearMonth.addMonths (YearMonth.make x.y x.mdl.m) dm := rfl

theorem addMonths_month_ok (x : YearMonthDayLast) (dm : Months) :
    ((YearMonth.make x.y x.mdl.m).addMonths dm).m.ok := YearMonth.addMonths_month_ok _ _

theorem addMonths_sub (x : YearMonthDayLast) (dm : Months) (hm : 1 ≤ x.mdl.m.m ∧ x.mdl.m.m ≤ 12) :
    (YearMonth.make (addMonths x dm).y (addMonths x dm).mdl.m).subMonthsCount
        (YearMonth.make x.y x.mdl.m) = dm := YearMonth.addMonths_sub _ _ hm

/-- [time.cal.ymdlast.members]/13–14 `year() const noexcept`: Returns `y_`. -/
def year (x : YearMonthDayLast) : Year := x.y

/-- [time.cal.ymdlast.members]/15–16 `month() const noexcept`: Returns
`mdl_.month()`. -/
def month (x : YearMonthDayLast) : Month := x.mdl.m

/-- [time.cal.ymdlast.members]/17–18 `month_day_last() const noexcept`: Returns
`mdl_`. -/
def monthDayLast (x : YearMonthDayLast) : MonthDayLast := x.mdl

/-- [time.cal.ymdlast.members]/19–20 `day() const noexcept`: if `ok()` is
`true`, a `day` representing the last day of the `(year(), month())` pair;
otherwise the returned value is unspecified (the note says it might be
computed on demand). -/
def day (x : YearMonthDayLast) : Day := ⟨lastDayOf x.y x.mdl.m⟩

/-- The behavior class of `day()`: defined when `ok()`, unspecified
otherwise. -/
def dayBehavior (x : YearMonthDayLast) : BehaviorClass :=
  if x.ok = true then BehaviorClass.defined else BehaviorClass.unspecified

theorem dayBehavior_ok (x : YearMonthDayLast) (h : x.ok = true) : dayBehavior x = .defined := by
  simp [dayBehavior, h]

theorem dayBehavior_not_ok (x : YearMonthDayLast) (h : x.ok = false) : dayBehavior x = .unspecified := by
  simp [dayBehavior, h]

/-- When `ok()` is `true`, `day()` is the last day of the month: the date
`year()/month()/day()` is valid and no larger day is. -/
theorem day_is_last (x : YearMonthDayLast) (h : x.ok = true) :
    (YearMonthDay.make x.y x.mdl.m x.day).ok ∧
      ∀ d, (YearMonthDay.make x.y x.mdl.m ⟨d⟩).ok → d ≤ x.day.d :=
  lastDayOf_ok (ok_true x h).1 (ok_true x h).2

/-- [time.cal.ymdlast.members]/21–22 `operator sys_days() const noexcept`:
Returns `sys_days{year()/month()/day()}`. -/
def toSysDays (x : YearMonthDayLast) : SysDays :=
  sysDaysOf x.y x.mdl.m x.day

/-- [time.cal.ymdlast.members]/23–24 `explicit operator local_days() const
noexcept`: Returns `local_days{sys_days{*this}.time_since_epoch()}`. -/
def toLocalDays (x : YearMonthDayLast) : LocalDays :=
  ⟨x.toSysDays.time_since_epoch⟩

@[simp] theorem toSysDays_eq (x : YearMonthDayLast) :
    x.toSysDays.time_since_epoch.count = daysFromCivil x.y.y x.mdl.m.m (lastDayOf x.y x.mdl.m) := rfl

@[simp] theorem toLocalDays_eq (x : YearMonthDayLast) :
    x.toLocalDays.time_since_epoch = x.toSysDays.time_since_epoch := rfl

/-! ## [time.cal.ymdlast.nonmembers] Non-member functions: equality and ordering -/

/-- [time.cal.ymdlast.nonmembers]/1 `operator==`: Returns `x.year() == y.year()
&& x.month_day_last() == y.month_day_last()`. -/
def eq (x y : YearMonthDayLast) : Bool := x.y == y.y && x.mdl == y.mdl

/-- [time.cal.ymdlast.nonmembers]/2 `operator<=>`: Equivalent to
`if (auto c = x.year() <=> y.year(); c != 0) return c; return
x.month_day_last() <=> y.month_day_last();` — a `strong_ordering`. -/
def compare (x y : YearMonthDayLast) : Int :=
  let c := Year.compare x.y y.y
  if c ≠ 0 then c else MonthDayLast.compare x.mdl y.mdl

theorem eq_iff {x y : YearMonthDayLast} : eq x y = true ↔ x = y := by
  cases x; cases y
  simp [eq, beq_iff_eq, MonthDayLast.mk.injEq, Month.compare]

/-- `x <=> y` is zero exactly when `x == y` (`strong_ordering` is consistent
with equality). -/
theorem compare_eq_iff {x y : YearMonthDayLast} : compare x y = 0 ↔ x = y := by
  match x, y with
  | ⟨y1, m1⟩, ⟨y2, m2⟩ =>
    simp only [compare, Year.compare, MonthDayLast.compare, Month.compare, YearMonthDayLast.mk.injEq]
    by_cases hc : compareInt y1.y y2.y = 0
    · have hy : y1 = y2 := Year.ext (compareInt_eq_iff.mp hc)
      subst hy
      simp [hc, compareInt_eq_iff]
      constructor
      · intro h; exact MonthDayLast.ext (Month.ext (Int.ofNat_inj.mp h))
      · intro h; rw [h]
    · simp [hc]
      intro h1 _
      rw [h1] at hc
      exact absurd ((compareInt_eq_iff (a := y2.y) (b := y2.y)).mpr rfl) hc

theorem eq_iff_compare {x y : YearMonthDayLast} : compare x y = 0 ↔ eq x y = true := by
  rw [compare_eq_iff, eq_iff]

/-- `operator<=>` is the lexicographic order on `(year, month)`. -/
theorem compare_eq_lexCompare (x y : YearMonthDayLast) :
    compare x y = lexCompare (fun z => z.y.y) (fun z => z.mdl.m.m) x y := by
  simp only [compare, lexCompare, Year.compare, MonthDayLast.compare, Month.compare]
  by_cases hc : compareInt x.y.y y.y.y = 0
  · simp [hc]
  · simp [hc]

/-- `operator<=>` is a strict weak ordering, so `year_month_day_last` meets
`Cpp17LessThanComparable` ([time.cal.ymdlast.overview]/1). -/
theorem lessThanComparable : LessThanComparable (fun x y => decide (compare x y < 0)) := by
  have h : (fun x y : YearMonthDayLast => decide (compare x y < 0)) =
      (fun a b => decide (lexCompare (fun z => z.y.y) (fun z => z.mdl.m.m) a b < 0)) := by
    funext x y; rw [compare_eq_lexCompare]
  rw [h]
  exact lessThanComparable_lex _ _

/-! ### Overview ([time.cal.ymdlast.overview]/1) -/

/-- [time.cal.ymdlast.overview]/1: `year_month_day_last` represents the last
day of a specific year and month. It is a field-based time point with a
resolution of `days`, restricted to pointing to the last day of a year and
month; it supports `years`- and `months`-oriented arithmetic (not `days`-
oriented arithmetic), offers a conversion to `sys_days` (which supports
`days`-oriented arithmetic), and meets the `Cpp17EqualityComparable` and
`Cpp17LessThanComparable` requirements. -/
structure Overview where
  /-- The represented point: the last day of `year()` / `month()`. -/
  representedDate : YearMonthDayLast → YearMonthDay
  /-- The resolution of the time point. -/
  resolution : Resolution
  /-- `years`-oriented arithmetic: `operator+=` / `operator+` with `years`. -/
  addYears : YearMonthDayLast → Years → YearMonthDayLast
  /-- `years`-oriented subtraction. -/
  subYears : YearMonthDayLast → Years → YearMonthDayLast
  /-- `months`-oriented arithmetic. -/
  addMonths : YearMonthDayLast → Months → YearMonthDayLast
  /-- `months`-oriented subtraction. -/
  subMonths : YearMonthDayLast → Months → YearMonthDayLast
  /-- The conversion to `sys_days`, which efficiently supports `days`-
  oriented arithmetic. -/
  toSysDays : YearMonthDayLast → SysDays
  /-- `operator==`. -/
  eq : YearMonthDayLast → YearMonthDayLast → Bool
  /-- `operator<`, derived from `operator<=>`. -/
  lt : YearMonthDayLast → YearMonthDayLast → Bool
  /-- Whether `days`-oriented arithmetic (`operator+` with `days`) is
  supported: it is not. -/
  supportsDaysArithmetic : Bool

/-- The overview of [time.cal.ymdlast.overview]/1 instantiated with the
member and non-member functions specified above. -/
def overview : Overview where
  representedDate x := ⟨x.y, x.mdl.m, x.day⟩
  resolution := .days
  addYears := addYears
  subYears := subYears
  addMonths := addMonths
  subMonths := subMonths
  toSysDays := toSysDays
  eq := eq
  lt x y := decide (compare x y < 0)
  supportsDaysArithmetic := false

@[simp] theorem overview_addYears : overview.addYears = addYears := rfl
@[simp] theorem overview_subYears : overview.subYears = subYears := rfl
@[simp] theorem overview_addMonths : overview.addMonths = addMonths := rfl
@[simp] theorem overview_subMonths : overview.subMonths = subMonths := rfl
@[simp] theorem overview_toSysDays : overview.toSysDays = toSysDays := rfl
@[simp] theorem overview_eq : overview.eq = eq := rfl
@[simp] theorem overview_lt (x y : YearMonthDayLast) :
    overview.lt x y = decide (compare x y < 0) := rfl

/-- [time.cal.ymdlast.overview]/1: `operator==` is reflexive, symmetric and
transitive, so the class meets `Cpp17EqualityComparable`. -/
theorem equalityComparable : EqualityComparable overview.eq :=
  equalityComparable_of_eq _ (fun a b => by simp [overview_eq, eq_iff])

/-! ## [time.cal.ymdlast.nonmembers] Non-member functions: streaming -/

/-- [time.cal.ymdlast.nonmembers]/15–16 `operator<<`: Effects equivalent to
`return os << format(os.getloc(), STATICALLY-WIDEN<charT>("{}/{:L}"),
ymdl.year(), ymdl.month_day_last());`. -/
def streamFmt : String := "{}/{:L}"

/-- The `operator<<` for `year_month_day_last` ([time.cal.ymdlast.nonmembers]/15). -/
def stream (os : Ostream) (x : YearMonthDayLast) : Ostream :=
  os.insertFormat streamFmt [os.loc.year x.y, os.loc.monthDayLast x.mdl]

theorem stream_eq (os : Ostream) (x : YearMonthDayLast) :
    stream os x = os.insertStr (os.loc.year x.y ++ "/" ++ os.loc.monthDayLast x.mdl) := by
  simp [stream, streamFmt, Ostream.insertFormat_two]

/- Example: `2015y/February/last` is the last day of February 2015 (the
28th), and 2016 is a leap year (the 29th); the last day of January 1970 is
day 30 of the `sys_days` epoch. -/
#guard (YearMonthDayLast.make (Year.ofInt 2015) (MonthDayLast.make Month.February)).day.d == 28
#guard (YearMonthDayLast.make (Year.ofInt 2016) (MonthDayLast.make Month.February)).day.d == 29
#guard (YearMonthDayLast.make (Year.ofInt 1970) (MonthDayLast.make Month.January)).toSysDays.time_since_epoch.count == 30

end YearMonthDayLast

end CppStd.Time.Part04
