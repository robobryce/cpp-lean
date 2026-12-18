import CppStd.Time.Part04.Cal
import CppStd.Time.Part04.YmdLast
import CppStd.Time.Part04.Ymwd
import CppStd.Time.Part04.YmwdLast

/-!
# [time.cal.operators] Conventional syntax operators

A set of overloaded `operator/` functions provides a conventional syntax for
the creation of civil calendar dates. Where a `day` is needed, `last`, a
`weekday[i]` or a `weekday[last]` can also be specified, and incomplete-date
types such as `year_month` and `month_day` are created by not applying the
second division operator. Each overload below is named by its two operand
types; the `int` operands are converted with `year(int)`, `month(unsigned)`
and `day(unsigned)`.
-/

namespace CppStd.Time.Part04

/-! ### `year_month` -/

/- `constexpr year_month operator/(const year& y, const month& m) noexcept`;
Returns `{y, m}`. -/
def divYearMonth (y : Year) (m : Month) : YearMonth := YearMonth.make y m

/- `constexpr year_month operator/(const year& y, int m) noexcept`;
Returns `y / month(m)`. -/
def divYearInt (y : Year) (m : Nat) : YearMonth := divYearMonth y (Month.ofUnsigned m)

@[simp] theorem divYearInt_eq (y : Year) (m : Nat) : divYearInt y m = divYearMonth y (Month.ofUnsigned m) := rfl
@[simp] theorem divYearMonth_y (y : Year) (m : Month) : (divYearMonth y m).y = y := rfl
@[simp] theorem divYearMonth_m (y : Year) (m : Month) : (divYearMonth y m).m = m := rfl

/-! ### `month_day` -/

/- `constexpr month_day operator/(const month& m, const day& d) noexcept`;
Returns `{m, d}`. -/
def divMonthDay (m : Month) (d : Day) : MonthDay := MonthDay.make m d

/- `constexpr month_day operator/(const month& m, int d) noexcept`;
Returns `m / day(d)`. -/
def divMonthInt (m : Month) (d : Nat) : MonthDay := divMonthDay m (Day.ofUnsigned d)

/- `constexpr month_day operator/(int m, const day& d) noexcept`;
Returns `month(m) / d`. -/
def divIntDay (m : Nat) (d : Day) : MonthDay := divMonthDay (Month.ofUnsigned m) d

/- `constexpr month_day operator/(const day& d, const month& m) noexcept`;
Returns `m / d`. -/
def divDayMonth (d : Day) (m : Month) : MonthDay := divMonthDay m d

/- `constexpr month_day operator/(const day& d, int m) noexcept`;
Returns `month(m) / d`. -/
def divDayInt (d : Day) (m : Nat) : MonthDay := divMonthDay (Month.ofUnsigned m) d

@[simp] theorem divMonthInt_eq (m : Month) (d : Nat) : divMonthInt m d = divMonthDay m (Day.ofUnsigned d) := rfl
@[simp] theorem divIntDay_eq (m : Nat) (d : Day) : divIntDay m d = divMonthDay (Month.ofUnsigned m) d := rfl
@[simp] theorem divDayMonth_eq (d : Day) (m : Month) : divDayMonth d m = divMonthDay m d := rfl
@[simp] theorem divDayInt_eq (d : Day) (m : Nat) : divDayInt d m = divMonthDay (Month.ofUnsigned m) d := rfl
@[simp] theorem divMonthDay_m (m : Month) (d : Day) : (divMonthDay m d).m = m := rfl
@[simp] theorem divMonthDay_d (m : Month) (d : Day) : (divMonthDay m d).d = d := rfl

/-! ### `month_day_last` -/

/- `constexpr month_day_last operator/(const month& m, last_spec) noexcept`;
Returns `month_day_last{m}`. -/
def divMonthLast (m : Month) (_ : LastSpec) : MonthDayLast := MonthDayLast.make m

/- `constexpr month_day_last operator/(int m, last_spec) noexcept`;
Returns `month(m) / last`. -/
def divIntLast (m : Nat) (l : LastSpec) : MonthDayLast := divMonthLast (Month.ofUnsigned m) l

/- `constexpr month_day_last operator/(last_spec, const month& m) noexcept`;
Returns `m / last`. -/
def divLastMonth (l : LastSpec) (m : Month) : MonthDayLast := divMonthLast m l

/- `constexpr month_day_last operator/(last_spec, int m) noexcept`;
Returns `month(m) / last`. -/
def divLastInt (l : LastSpec) (m : Nat) : MonthDayLast := divMonthLast (Month.ofUnsigned m) l

@[simp] theorem divIntLast_eq (m : Nat) (l : LastSpec) : divIntLast m l = divMonthLast (Month.ofUnsigned m) l := rfl
@[simp] theorem divLastMonth_eq (l : LastSpec) (m : Month) : divLastMonth l m = divMonthLast m l := rfl
@[simp] theorem divLastInt_eq (l : LastSpec) (m : Nat) : divLastInt l m = divMonthLast (Month.ofUnsigned m) l := rfl
@[simp] theorem divMonthLast_m (m : Month) (l : LastSpec) : (divMonthLast m l).m = m := rfl

/-! ### `month_weekday` -/

/- `constexpr month_weekday operator/(const month& m, const weekday_indexed& wdi)
noexcept`; Returns `{m, wdi}`. -/
def divMonthWeekdayIndexed (m : Month) (wdi : WeekdayIndexed) : MonthWeekday := ⟨m, wdi⟩

/- `constexpr month_weekday operator/(int m, const weekday_indexed& wdi) noexcept`;
Returns `month(m) / wdi`. -/
def divIntWeekdayIndexed (m : Nat) (wdi : WeekdayIndexed) : MonthWeekday :=
  divMonthWeekdayIndexed (Month.ofUnsigned m) wdi

/- `constexpr month_weekday operator/(const weekday_indexed& wdi, const month& m)
noexcept`; Returns `m / wdi`. -/
def divWeekdayIndexedMonth (wdi : WeekdayIndexed) (m : Month) : MonthWeekday :=
  divMonthWeekdayIndexed m wdi

/- `constexpr month_weekday operator/(const weekday_indexed& wdi, int m) noexcept`;
Returns `month(m) / wdi`. -/
def divWeekdayIndexedInt (wdi : WeekdayIndexed) (m : Nat) : MonthWeekday :=
  divMonthWeekdayIndexed (Month.ofUnsigned m) wdi

@[simp] theorem divIntWeekdayIndexed_eq (m : Nat) (wdi : WeekdayIndexed) :
    divIntWeekdayIndexed m wdi = divMonthWeekdayIndexed (Month.ofUnsigned m) wdi := rfl
@[simp] theorem divWeekdayIndexedMonth_eq (wdi : WeekdayIndexed) (m : Month) :
    divWeekdayIndexedMonth wdi m = divMonthWeekdayIndexed m wdi := rfl
@[simp] theorem divWeekdayIndexedInt_eq (wdi : WeekdayIndexed) (m : Nat) :
    divWeekdayIndexedInt wdi m = divMonthWeekdayIndexed (Month.ofUnsigned m) wdi := rfl

/-! ### `month_weekday_last` -/

/- `constexpr month_weekday_last operator/(const month& m, const weekday_last& wdl)
noexcept`; Returns `{m, wdl}`. -/
def divMonthWeekdayLast (m : Month) (wdl : WeekdayLast) : MonthWeekdayLast := ⟨m, wdl⟩

/- `constexpr month_weekday_last operator/(int m, const weekday_last& wdl) noexcept`;
Returns `month(m) / wdl`. -/
def divIntWeekdayLast (m : Nat) (wdl : WeekdayLast) : MonthWeekdayLast :=
  divMonthWeekdayLast (Month.ofUnsigned m) wdl

/- `constexpr month_weekday_last operator/(const weekday_last& wdl, const month& m)
noexcept`; Returns `m / wdl`. -/
def divWeekdayLastMonth (wdl : WeekdayLast) (m : Month) : MonthWeekdayLast :=
  divMonthWeekdayLast m wdl

/- `constexpr month_weekday_last operator/(const weekday_last& wdl, int m) noexcept`;
Returns `month(m) / wdl`. -/
def divWeekdayLastInt (wdl : WeekdayLast) (m : Nat) : MonthWeekdayLast :=
  divMonthWeekdayLast (Month.ofUnsigned m) wdl

@[simp] theorem divIntWeekdayLast_eq (m : Nat) (wdl : WeekdayLast) :
    divIntWeekdayLast m wdl = divMonthWeekdayLast (Month.ofUnsigned m) wdl := rfl
@[simp] theorem divWeekdayLastMonth_eq (wdl : WeekdayLast) (m : Month) :
    divWeekdayLastMonth wdl m = divMonthWeekdayLast m wdl := rfl
@[simp] theorem divWeekdayLastInt_eq (wdl : WeekdayLast) (m : Nat) :
    divWeekdayLastInt wdl m = divMonthWeekdayLast (Month.ofUnsigned m) wdl := rfl

/-! ### `year_month_day` -/

/- `constexpr year_month_day operator/(const year_month& ym, const day& d)
noexcept`; Returns `{ym.year(), ym.month(), d}`. -/
def divYearMonthDay (ym : YearMonth) (d : Day) : YearMonthDay :=
  YearMonthDay.make ym.y ym.m d

/- `constexpr year_month_day operator/(const year_month& ym, int d) noexcept`;
Returns `ym / day(d)`. -/
def divYearMonthInt (ym : YearMonth) (d : Nat) : YearMonthDay :=
  divYearMonthDay ym (Day.ofUnsigned d)

/- `constexpr year_month_day operator/(const year& y, const month_day& md)
noexcept`; Returns `y / md.month() / md.day()`. -/
def divYearMonthDay' (y : Year) (md : MonthDay) : YearMonthDay :=
  divYearMonthDay (divYearMonth y md.m) md.d

/- `constexpr year_month_day operator/(int y, const month_day& md) noexcept`;
Returns `year(y) / md`. -/
def divIntMonthDay (y : Int) (md : MonthDay) : YearMonthDay := divYearMonthDay' (Year.ofInt y) md

/- `constexpr year_month_day operator/(const month_day& md, const year& y)
noexcept`; Returns `y / md`. -/
def divMonthDayYear (md : MonthDay) (y : Year) : YearMonthDay := divYearMonthDay' y md

/- `constexpr year_month_day operator/(const month_day& md, int y) noexcept`;
Returns `year(y) / md`. -/
def divMonthDayInt (md : MonthDay) (y : Int) : YearMonthDay := divYearMonthDay' (Year.ofInt y) md

@[simp] theorem divYearMonthInt_eq (ym : YearMonth) (d : Nat) :
    divYearMonthInt ym d = divYearMonthDay ym (Day.ofUnsigned d) := rfl
@[simp] theorem divYearMonthDay'_eq (y : Year) (md : MonthDay) :
    divYearMonthDay' y md = divYearMonthDay (divYearMonth y md.m) md.d := rfl
@[simp] theorem divIntMonthDay_eq (y : Int) (md : MonthDay) :
    divIntMonthDay y md = divYearMonthDay' (Year.ofInt y) md := rfl
@[simp] theorem divMonthDayYear_eq (md : MonthDay) (y : Year) :
    divMonthDayYear md y = divYearMonthDay' y md := rfl
@[simp] theorem divMonthDayInt_eq (md : MonthDay) (y : Int) :
    divMonthDayInt md y = divYearMonthDay' (Year.ofInt y) md := rfl

/- `[time.cal.operators]` example: `2015y/4d/April` and `2015/April/4` are
errors: there is no viable `operator/` taking a `year` and a `day`, or an
`int` and a `month`. The overloads above are the only ones. -/
def noYearDivDay : Year → Day → Empty → YearMonthDay := fun _ _ e => Empty.elim e
def noIntDivMonth : Int → Month → Empty → YearMonth := fun _ _ e => Empty.elim e

/-! ### `year_month_day_last` -/

/- `constexpr year_month_day_last operator/(const year_month& ym, last_spec)
noexcept`; Returns `{ym.year(), month_day_last{ym.month()}}`. -/
def divYearMonthLast (ym : YearMonth) (_ : LastSpec) : YearMonthDayLast :=
  YearMonthDayLast.make ym.y (MonthDayLast.make ym.m)

/- `constexpr year_month_day_last operator/(const year& y, const
month_day_last& mdl) noexcept`; Returns `{y, mdl}`. -/
def divYearMonthDayLast (y : Year) (mdl : MonthDayLast) : YearMonthDayLast :=
  YearMonthDayLast.make y mdl

/- `constexpr year_month_day_last operator/(int y, const month_day_last& mdl)
noexcept`; Returns `year(y) / mdl`. -/
def divIntMonthDayLast (y : Int) (mdl : MonthDayLast) : YearMonthDayLast :=
  divYearMonthDayLast (Year.ofInt y) mdl

/- `constexpr year_month_day_last operator/(const month_day_last& mdl,
const year& y) noexcept`; Returns `y / mdl`. -/
def divMonthDayLastYear (mdl : MonthDayLast) (y : Year) : YearMonthDayLast :=
  divYearMonthDayLast y mdl

/- `constexpr year_month_day_last operator/(const month_day_last& mdl, int y)
noexcept`; Returns `year(y) / mdl`. -/
def divMonthDayLastInt (mdl : MonthDayLast) (y : Int) : YearMonthDayLast :=
  divYearMonthDayLast (Year.ofInt y) mdl

@[simp] theorem divYearMonthLast_eq (ym : YearMonth) (l : LastSpec) :
    divYearMonthLast ym l = YearMonthDayLast.make ym.y (MonthDayLast.make ym.m) := rfl
@[simp] theorem divIntMonthDayLast_eq (y : Int) (mdl : MonthDayLast) :
    divIntMonthDayLast y mdl = divYearMonthDayLast (Year.ofInt y) mdl := rfl
@[simp] theorem divMonthDayLastYear_eq (mdl : MonthDayLast) (y : Year) :
    divMonthDayLastYear mdl y = divYearMonthDayLast y mdl := rfl
@[simp] theorem divMonthDayLastInt_eq (mdl : MonthDayLast) (y : Int) :
    divMonthDayLastInt mdl y = divYearMonthDayLast (Year.ofInt y) mdl := rfl

/-! ### `year_month_weekday` -/

/- `constexpr year_month_weekday operator/(const year_month& ym, const
weekday_indexed& wdi) noexcept`; Returns `{ym.year(), ym.month(), wdi}`. -/
def divYearMonthWeekdayIndexed (ym : YearMonth) (wdi : WeekdayIndexed) : YearMonthWeekday :=
  YearMonthWeekday.make ym.y ym.m wdi

/- `constexpr year_month_weekday operator/(const year& y, const month_weekday&
mwd) noexcept`; Returns `{y, mwd.month(), mwd.weekday_indexed()}`. -/
def divYearMonthWeekday (y : Year) (mwd : MonthWeekday) : YearMonthWeekday :=
  YearMonthWeekday.make y mwd.m mwd.wdi

/- `constexpr year_month_weekday operator/(int y, const month_weekday& mwd)
noexcept`; Returns `year(y) / mwd`. -/
def divIntMonthWeekday (y : Int) (mwd : MonthWeekday) : YearMonthWeekday :=
  divYearMonthWeekday (Year.ofInt y) mwd

/- `constexpr year_month_weekday operator/(const month_weekday& mwd, const
year& y) noexcept`; Returns `y / mwd`. -/
def divMonthWeekdayYear (mwd : MonthWeekday) (y : Year) : YearMonthWeekday :=
  divYearMonthWeekday y mwd

/- `constexpr year_month_weekday operator/(const month_weekday& mwd, int y)
noexcept`; Returns `year(y) / mwd`. -/
def divMonthWeekdayInt (mwd : MonthWeekday) (y : Int) : YearMonthWeekday :=
  divYearMonthWeekday (Year.ofInt y) mwd

@[simp] theorem divYearMonthWeekdayIndexed_eq (ym : YearMonth) (wdi : WeekdayIndexed) :
    divYearMonthWeekdayIndexed ym wdi = YearMonthWeekday.make ym.y ym.m wdi := rfl
@[simp] theorem divIntMonthWeekday_eq (y : Int) (mwd : MonthWeekday) :
    divIntMonthWeekday y mwd = divYearMonthWeekday (Year.ofInt y) mwd := rfl
@[simp] theorem divMonthWeekdayYear_eq (mwd : MonthWeekday) (y : Year) :
    divMonthWeekdayYear mwd y = divYearMonthWeekday y mwd := rfl
@[simp] theorem divMonthWeekdayInt_eq (mwd : MonthWeekday) (y : Int) :
    divMonthWeekdayInt mwd y = divYearMonthWeekday (Year.ofInt y) mwd := rfl

/-! ### `year_month_weekday_last` -/

/- `constexpr year_month_weekday_last operator/(const year_month& ym, const
weekday_last& wdl) noexcept`; Returns `{ym.year(), ym.month(), wdl}`. -/
def divYearMonthWeekdayLast (ym : YearMonth) (wdl : WeekdayLast) : YearMonthWeekdayLast :=
  YearMonthWeekdayLast.make ym.y ym.m wdl

/- `constexpr year_month_weekday_last operator/(const year& y, const
month_weekday_last& mwdl) noexcept`;
Returns `{y, mwdl.month(), mwdl.weekday_last()}`. -/
def divYearMonthWeekdayLast' (y : Year) (mwdl : MonthWeekdayLast) : YearMonthWeekdayLast :=
  YearMonthWeekdayLast.make y mwdl.m mwdl.wdl

/- `constexpr year_month_weekday_last operator/(int y, const
month_weekday_last& mwdl) noexcept`; Returns `year(y) / mwdl`. -/
def divIntMonthWeekdayLast (y : Int) (mwdl : MonthWeekdayLast) : YearMonthWeekdayLast :=
  divYearMonthWeekdayLast' (Year.ofInt y) mwdl

/- `constexpr year_month_weekday_last operator/(const month_weekday_last& mwdl,
const year& y) noexcept`; Returns `y / mwdl`. -/
def divMonthWeekdayLastYear (mwdl : MonthWeekdayLast) (y : Year) : YearMonthWeekdayLast :=
  divYearMonthWeekdayLast' y mwdl

/- `constexpr year_month_weekday_last operator/(const month_weekday_last& mwdl,
int y) noexcept`; Returns `year(y) / mwdl`. -/
def divMonthWeekdayLastInt (mwdl : MonthWeekdayLast) (y : Int) : YearMonthWeekdayLast :=
  divYearMonthWeekdayLast' (Year.ofInt y) mwdl

@[simp] theorem divYearMonthWeekdayLast_eq (ym : YearMonth) (wdl : WeekdayLast) :
    divYearMonthWeekdayLast ym wdl = YearMonthWeekdayLast.make ym.y ym.m wdl := rfl
@[simp] theorem divYearMonthWeekdayLast'_eq (y : Year) (mwdl : MonthWeekdayLast) :
    divYearMonthWeekdayLast' y mwdl = YearMonthWeekdayLast.make y mwdl.m mwdl.wdl := rfl
@[simp] theorem divIntMonthWeekdayLast_eq (y : Int) (mwdl : MonthWeekdayLast) :
    divIntMonthWeekdayLast y mwdl = divYearMonthWeekdayLast' (Year.ofInt y) mwdl := rfl
@[simp] theorem divMonthWeekdayLastYear_eq (mwdl : MonthWeekdayLast) (y : Year) :
    divMonthWeekdayLastYear mwdl y = divYearMonthWeekdayLast' y mwdl := rfl
@[simp] theorem divMonthWeekdayLastInt_eq (mwdl : MonthWeekdayLast) (y : Int) :
    divMonthWeekdayLastInt mwdl y = divYearMonthWeekdayLast' (Year.ofInt y) mwdl := rfl

/-! ### Examples of [time.cal.operators] -/

/- `2015y/4/4` is `year_month_day{year(2015), month(4), day(4)}`. -/
#guard divYearMonthInt (divYearInt (Year.ofInt 2015) 4) 4 ==
  YearMonthDay.make (Year.ofInt 2015) (Month.ofUnsigned 4) (Day.ofUnsigned 4)

/- `year_month ym = 2015y/April; month_day md1 = April/4; month_day md2 = 4d/April`. -/
#guard divYearMonth (Year.ofInt 2015) Month.April == YearMonth.make (Year.ofInt 2015) Month.April
#guard divMonthInt Month.April 4 == divDayInt (Day.ofUnsigned 4) 4
#guard (divMonthInt Month.April 4).m == Month.April && (divMonthInt Month.April 4).d == Day.ofUnsigned 4

/- `2021y/January/last` is `year_month_day_last{2021y, January/last}`; a
`weekday[i]` or `weekday[last]` can be used where a day is needed. -/
#guard (divYearMonthLast (divYearMonth (Year.ofInt 2021) Month.January) last) ==
  divYearMonthDayLast (Year.ofInt 2021) (divMonthLast Month.January last)
#guard (divYearMonthWeekdayIndexed (divYearMonth (Year.ofInt 2021) Month.January)
    (Weekday.Monday.index 2)) ==
  divYearMonthWeekday (Year.ofInt 2021) (divMonthWeekdayIndexed Month.January (Weekday.Monday.index 2))
#guard (divYearMonthWeekdayLast (divYearMonth (Year.ofInt 2021) Month.January) ⟨Weekday.Monday⟩) ==
  divYearMonthWeekdayLast' (Year.ofInt 2021) (divMonthWeekdayLast Month.January ⟨Weekday.Monday⟩)

end CppStd.Time.Part04
