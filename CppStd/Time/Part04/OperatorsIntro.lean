import CppStd.Time.Part04.Operators

/-!
# [time.cal.operators] Paragraphs 1-3: the overload set, the three orders
and incomplete dates

The 41 overloads of `Operators.lean` are collected into one overloaded
function `div` on an inductive type of operands. Its viable argument pairs
are exactly the 41 declared overloads (`div_eq_none_iff`). The note's three
orders (year/month/day, month/day/year, day/month/year), the alternatives to a
`day` (`last`, `weekday[i]`, `weekday[last]`) and the incomplete-date types are
expressions built from `div`.
-/

namespace CppStd.Time.Part04

/-- [time.cal.operators]/1: the left and right operand types of the overloaded
`operator/`. An `int` operand is one of `int m` (converted by `month(m)`),
`int d` (converted by `day(d)`), or `int y` (converted by `year(y)`). -/
inductive Op where
  /-- `int m`: converted by `month(unsigned)`. -/
  | intM : Nat → Op
  /-- `int d`: converted by `day(unsigned)`. -/
  | intD : Nat → Op
  /-- `int y`: converted by `year(int)`. -/
  | intY : Int → Op
  /-- `const year&` -/
  | year : Year → Op
  /-- `const month&` -/
  | month : Month → Op
  /-- `const day&` -/
  | day : Day → Op
  /-- `last_spec` -/
  | last : LastSpec → Op
  /-- `const weekday_indexed&` -/
  | wdi : WeekdayIndexed → Op
  /-- `const weekday_last&` -/
  | wdl : WeekdayLast → Op
  /-- `const year_month&` -/
  | yearMonth : YearMonth → Op
  /-- `const month_day&` -/
  | monthDay : MonthDay → Op
  /-- `const month_day_last&` -/
  | monthDayLast : MonthDayLast → Op
  /-- `const month_weekday&` -/
  | monthWeekday : MonthWeekday → Op
  /-- `const month_weekday_last&` -/
  | monthWeekdayLast : MonthWeekdayLast → Op
  deriving Repr, DecidableEq, Inhabited

/-- [time.cal.operators]/1: the civil calendar types the overloads create. -/
inductive DivResult where
  /-- `year_month` -/
  | yearMonth : YearMonth → DivResult
  /-- `month_day` -/
  | monthDay : MonthDay → DivResult
  /-- `month_day_last` -/
  | monthDayLast : MonthDayLast → DivResult
  /-- `month_weekday` -/
  | monthWeekday : MonthWeekday → DivResult
  /-- `month_weekday_last` -/
  | monthWeekdayLast : MonthWeekdayLast → DivResult
  /-- `year_month_day` -/
  | yearMonthDay : YearMonthDay → DivResult
  /-- `year_month_day_last` -/
  | yearMonthDayLast : YearMonthDayLast → DivResult
  /-- `year_month_weekday` -/
  | yearMonthWeekday : YearMonthWeekday → DivResult
  /-- `year_month_weekday_last` -/
  | yearMonthWeekdayLast : YearMonthWeekdayLast → DivResult
  deriving Repr, DecidableEq, Inhabited

/-- [time.cal.operators]/4-44: the overloaded `operator/` as one function.
Each viable pair of operands is one declared overload ([time.cal.operators]/4-44)
and evaluates its Returns clause; any other pair has no viable `operator/`
(the example of [time.cal.operators]/4). -/
def div : Op → Op → Option DivResult
  | .year y, .month m => some (.yearMonth (divYearMonth y m))
  | .year y, .intM m => some (.yearMonth (divYearInt y m))
  | .month m, .day d => some (.monthDay (divMonthDay m d))
  | .month m, .intD d => some (.monthDay (divMonthInt m d))
  | .intM m, .day d => some (.monthDay (divIntDay m d))
  | .day d, .month m => some (.monthDay (divDayMonth d m))
  | .day d, .intM m => some (.monthDay (divDayInt d m))
  | .month m, .last l => some (.monthDayLast (divMonthLast m l))
  | .intM m, .last l => some (.monthDayLast (divIntLast m l))
  | .last l, .month m => some (.monthDayLast (divLastMonth l m))
  | .last l, .intM m => some (.monthDayLast (divLastInt l m))
  | .month m, .wdi w => some (.monthWeekday (divMonthWeekdayIndexed m w))
  | .intM m, .wdi w => some (.monthWeekday (divIntWeekdayIndexed m w))
  | .wdi w, .month m => some (.monthWeekday (divWeekdayIndexedMonth w m))
  | .wdi w, .intM m => some (.monthWeekday (divWeekdayIndexedInt w m))
  | .month m, .wdl w => some (.monthWeekdayLast (divMonthWeekdayLast m w))
  | .intM m, .wdl w => some (.monthWeekdayLast (divIntWeekdayLast m w))
  | .wdl w, .month m => some (.monthWeekdayLast (divWeekdayLastMonth w m))
  | .wdl w, .intM m => some (.monthWeekdayLast (divWeekdayLastInt w m))
  | .yearMonth ym, .day d => some (.yearMonthDay (divYearMonthDay ym d))
  | .yearMonth ym, .intD d => some (.yearMonthDay (divYearMonthInt ym d))
  | .year y, .monthDay md => some (.yearMonthDay (divYearMonthDay' y md))
  | .intY y, .monthDay md => some (.yearMonthDay (divIntMonthDay y md))
  | .monthDay md, .year y => some (.yearMonthDay (divMonthDayYear md y))
  | .monthDay md, .intY y => some (.yearMonthDay (divMonthDayInt md y))
  | .yearMonth ym, .last l => some (.yearMonthDayLast (divYearMonthLast ym l))
  | .year y, .monthDayLast mdl => some (.yearMonthDayLast (divYearMonthDayLast y mdl))
  | .intY y, .monthDayLast mdl => some (.yearMonthDayLast (divIntMonthDayLast y mdl))
  | .monthDayLast mdl, .year y => some (.yearMonthDayLast (divMonthDayLastYear mdl y))
  | .monthDayLast mdl, .intY y => some (.yearMonthDayLast (divMonthDayLastInt mdl y))
  | .yearMonth ym, .wdi w => some (.yearMonthWeekday (divYearMonthWeekdayIndexed ym w))
  | .year y, .monthWeekday mwd => some (.yearMonthWeekday (divYearMonthWeekday y mwd))
  | .intY y, .monthWeekday mwd => some (.yearMonthWeekday (divIntMonthWeekday y mwd))
  | .monthWeekday mwd, .year y => some (.yearMonthWeekday (divMonthWeekdayYear mwd y))
  | .monthWeekday mwd, .intY y => some (.yearMonthWeekday (divMonthWeekdayInt mwd y))
  | .yearMonth ym, .wdl w => some (.yearMonthWeekdayLast (divYearMonthWeekdayLast ym w))
  | .year y, .monthWeekdayLast mwdl =>
      some (.yearMonthWeekdayLast (divYearMonthWeekdayLast' y mwdl))
  | .intY y, .monthWeekdayLast mwdl =>
      some (.yearMonthWeekdayLast (divIntMonthWeekdayLast y mwdl))
  | .monthWeekdayLast mwdl, .year y =>
      some (.yearMonthWeekdayLast (divMonthWeekdayLastYear mwdl y))
  | .monthWeekdayLast mwdl, .intY y =>
      some (.yearMonthWeekdayLast (divMonthWeekdayLastInt mwdl y))
  | _, _ => none

/-- The 41 declared overloads ([time.cal.operators]/4-44) as a predicate on
operand pairs. -/
def viable : Op → Op → Bool
  | .year _, .month _ => true
  | .year _, .intM _ => true
  | .month _, .day _ => true
  | .month _, .intD _ => true
  | .intM _, .day _ => true
  | .day _, .month _ => true
  | .day _, .intM _ => true
  | .month _, .last _ => true
  | .intM _, .last _ => true
  | .last _, .month _ => true
  | .last _, .intM _ => true
  | .month _, .wdi _ => true
  | .intM _, .wdi _ => true
  | .wdi _, .month _ => true
  | .wdi _, .intM _ => true
  | .month _, .wdl _ => true
  | .intM _, .wdl _ => true
  | .wdl _, .month _ => true
  | .wdl _, .intM _ => true
  | .yearMonth _, .day _ => true
  | .yearMonth _, .intD _ => true
  | .year _, .monthDay _ => true
  | .intY _, .monthDay _ => true
  | .monthDay _, .year _ => true
  | .monthDay _, .intY _ => true
  | .yearMonth _, .last _ => true
  | .year _, .monthDayLast _ => true
  | .intY _, .monthDayLast _ => true
  | .monthDayLast _, .year _ => true
  | .monthDayLast _, .intY _ => true
  | .yearMonth _, .wdi _ => true
  | .year _, .monthWeekday _ => true
  | .intY _, .monthWeekday _ => true
  | .monthWeekday _, .year _ => true
  | .monthWeekday _, .intY _ => true
  | .yearMonth _, .wdl _ => true
  | .year _, .monthWeekdayLast _ => true
  | .intY _, .monthWeekdayLast _ => true
  | .monthWeekdayLast _, .year _ => true
  | .monthWeekdayLast _, .intY _ => true
  | _, _ => false

/-- [time.cal.operators]/1: overload resolution succeeds exactly on the 41
declared overloads; every other operand pair has no viable `operator/`. -/
theorem div_eq_none_iff (a b : Op) : div a b = none ↔ viable a b = false := by
  cases a <;> cases b <;> simp [div, viable]

/-- [time.cal.operators]/4 example: `2015y/4d/April` has no viable
`operator/` for its first `/`: a `year` and a `day` cannot be divided. -/
theorem div_year_day (y : Year) (d : Day) : div (.year y) (.day d) = none := rfl

/-- [time.cal.operators]/4 example: `2015/April/4` has no viable `operator/`
for its first `/`: an `int` and a `month` cannot be divided. -/
theorem div_int_month (i : Int) (m : Month) : div (.intY i) (.month m) = none := rfl

/-! ### The three orders and the alternatives to a day ([time.cal.operators]/2) -/

/-- [time.cal.operators]/2: the three orders in which year, month and day
are accepted. -/
inductive Order where
  /-- `year/month/day` -/
  | ymd : Order
  /-- `month/day/year` -/
  | mdy : Order
  /-- `day/month/year` -/
  | dmy : Order
  deriving Repr, DecidableEq, Inhabited

/-- [time.cal.operators]/2: what can be specified anywhere a `day` is
needed: a `day`, or `last`, a `weekday[i]` or a `weekday[last]`. -/
inductive DayArg where
  /-- `day` -/
  | dayD : Day → DayArg
  /-- `last` -/
  | lastD : LastSpec → DayArg
  /-- `weekday[i]` -/
  | wdiD : WeekdayIndexed → DayArg
  /-- `weekday[last]` -/
  | wdlD : WeekdayLast → DayArg
  deriving Repr, DecidableEq, Inhabited

/-- The `day`-like operand as an `Op`. -/
def DayArg.toOp : DayArg → Op
  | .dayD d => .day d
  | .lastD l => .last l
  | .wdiD w => .wdi w
  | .wdlD w => .wdl w


/-- An incomplete-date result as an operand of the second division; a full
date has no further division. -/
def DivResult.asOp : DivResult → Option Op
  | .yearMonth ym => some (.yearMonth ym)
  | .monthDay md => some (.monthDay md)
  | .monthDayLast mdl => some (.monthDayLast mdl)
  | .monthWeekday mwd => some (.monthWeekday mwd)
  | .monthWeekdayLast mwdl => some (.monthWeekdayLast mwdl)
  | _ => none

/-- [time.cal.operators]/2, /3: the first division of each of the three
orders, as the operand of the second division (an incomplete date); it does not
involve the year in the orders that end with the year. -/
def firstDiv (o : Order) (y : Year) (m : Month) (x : DayArg) : Option Op :=
  match o with
  | .ymd => (div (.year y) (.month m)).bind DivResult.asOp
  | .mdy => (div (.month m) x.toOp).bind DivResult.asOp
  | .dmy => (div x.toOp (.month m)).bind DivResult.asOp

/-- [time.cal.operators]/2: the second division of each order: the incomplete
date divided (or dividing) the remaining operand. -/
def fullDate (o : Order) (y : Year) (m : Month) (x : DayArg) : Option DivResult :=
  (firstDiv o y m x).bind fun p =>
    div p (match o with
      | .ymd => x.toOp
      | .mdy => .year y
      | .dmy => .year y)

/-- [time.cal.operators]/2: `year/month/day`, `month/day/year` and
`day/month/year` all produce `year_month_day{y, m, d}`. -/
theorem fullDate_day (y : Year) (m : Month) (d : Day) (o : Order) :
    fullDate o y m (.dayD d) = some (.yearMonthDay (YearMonthDay.make y m d)) := by
  cases o <;> simp [fullDate, firstDiv, DayArg.toOp, DivResult.asOp, div] <;> rfl

/-- [time.cal.operators]/2: with `last` in place of the day, each of the
three orders produces `year_month_day_last{y, month_day_last{m}}`. -/
theorem fullDate_last (y : Year) (m : Month) (l : LastSpec) (o : Order) :
    fullDate o y m (.lastD l) = some (.yearMonthDayLast (YearMonthDayLast.make y (MonthDayLast.make m))) := by
  cases o <;> simp [fullDate, firstDiv, DayArg.toOp, DivResult.asOp, div] <;> rfl

/-- [time.cal.operators]/2: with `weekday[i]` in place of the day, each of
the three orders produces `year_month_weekday{y, m, wdi}`. -/
theorem fullDate_wdi (y : Year) (m : Month) (w : WeekdayIndexed) (o : Order) :
    fullDate o y m (.wdiD w) = some (.yearMonthWeekday (YearMonthWeekday.make y m w)) := by
  cases o <;> simp [fullDate, firstDiv, DayArg.toOp, DivResult.asOp, div] <;> rfl

/-- [time.cal.operators]/2: with `weekday[last]` in place of the day, each of
the three orders produces `year_month_weekday_last{y, m, wdl}`. -/
theorem fullDate_wdl (y : Year) (m : Month) (w : WeekdayLast) (o : Order) :
    fullDate o y m (.wdlD w) =
      some (.yearMonthWeekdayLast (YearMonthWeekdayLast.make y m w)) := by
  cases o <;> simp [fullDate, firstDiv, DayArg.toOp, DivResult.asOp, div] <;> rfl

/-- [time.cal.operators]/2: the full-date types produced by the three orders
depend only on the `day` argument: `day` gives `year_month_day`, `last`
gives `year_month_day_last`, `weekday[i]` gives `year_month_weekday` and
`weekday[last]` gives `year_month_weekday_last`. -/
def expectedTag : DayArg → Nat
  | .dayD _ => 0
  | .lastD _ => 1
  | .wdiD _ => 2
  | .wdlD _ => 3

/-- The full-date type of a result that contains a year. -/
def resultTag : DivResult → Nat
  | .yearMonthDay _ => 0
  | .yearMonthDayLast _ => 1
  | .yearMonthWeekday _ => 2
  | .yearMonthWeekdayLast _ => 3
  | _ => 4

/-- [time.cal.operators]/2: in each of the three orders, each `day`
alternative produces a (full) civil calendar date of the matching type. -/
theorem fullDate_resultTag (y : Year) (m : Month) (x : DayArg) (o : Order) :
    (fullDate o y m x).map resultTag = some (expectedTag x) := by
  cases x <;> cases o <;>
    simp [fullDate, firstDiv, DayArg.toOp, DivResult.asOp, div, expectedTag, resultTag]

/-! ### Incomplete dates ([time.cal.operators]/3) -/

/-- An incomplete-date type: a civil calendar type without a year. -/
def isIncomplete : Op → Bool
  | .yearMonth _ => true
  | .monthDay _ => true
  | .monthDayLast _ => true
  | .monthWeekday _ => true
  | .monthWeekdayLast _ => true
  | _ => false


/-- [time.cal.operators]/3: the result of the first division of any order is
an incomplete-date type (`year_month`, `month_day`, `month_day_last`,
`month_weekday` or `month_weekday_last`). -/
theorem firstDiv_isIncomplete (o : Order) (y : Year) (m : Month) (x : DayArg) :
    (firstDiv o y m x).map isIncomplete = some true := by
  cases o <;> cases x <;>
    simp [firstDiv, DayArg.toOp, DivResult.asOp, div, isIncomplete]

/-- [time.cal.operators]/3: `2015y/April` is a `year_month`: the first
division of `year/month/day` alone creates the incomplete date. -/
theorem firstDiv_ymd (y : Year) (m : Month) (x : DayArg) :
    firstDiv .ymd y m x = some (.yearMonth (YearMonth.make y m)) := by
  cases x <;> rfl

/-- [time.cal.operators]/3: `April/4` is a `month_day`: the first division
of `month/day/year` alone creates the incomplete date. -/
theorem firstDiv_mdy_day (m : Month) (d : Day) (y : Year) :
    firstDiv .mdy y m (.dayD d) = some (.monthDay (MonthDay.make m d)) := rfl

/-- [time.cal.operators]/3: `4d/April` is a `month_day`: the first division
of `day/month/year` alone creates the incomplete date. -/
theorem firstDiv_dmy_day (m : Month) (d : Day) (y : Year) :
    firstDiv .dmy y m (.dayD d) = some (.monthDay (MonthDay.make m d)) := rfl

/-- [time.cal.operators]/3: the two `month_day`s of the example are the same
incomplete date, and `April/4` equals `month(4)/day(4)`. -/
theorem divDayMonth_eq_divMonthDay (m : Month) (d : Day) : divDayMonth d m = divMonthDay m d := rfl

/-- [time.cal.operators]/3: applying the second division to an incomplete date of
any order yields the same full date as the year/month/day order. -/
theorem fullDate_orders_agree (y : Year) (m : Month) (x : DayArg) (o o' : Order) :
    fullDate o y m x = fullDate o' y m x := by
  cases x with
  | dayD d => rw [fullDate_day, fullDate_day]
  | lastD l => rw [fullDate_last, fullDate_last]
  | wdiD w => rw [fullDate_wdi, fullDate_wdi]
  | wdlD w => rw [fullDate_wdl, fullDate_wdl]

/- [time.cal.operators]/3 example: `year_month ym = 2015y/April`,
`month_day md1 = April/4`, `month_day md2 = 4d/April`; `md1 == md2`. -/
#guard div (.year (Year.ofInt 2015)) (.month Month.April) =
  some (.yearMonth (YearMonth.make (Year.ofInt 2015) Month.April))
#guard div (.month Month.April) (.intD 4) =
  some (.monthDay (MonthDay.make Month.April (Day.ofUnsigned 4)))
#guard div (.day (Day.ofUnsigned 4)) (.month Month.April) =
  some (.monthDay (MonthDay.make Month.April (Day.ofUnsigned 4)))
#guard firstDiv .mdy (Year.ofInt 2015) Month.April (.dayD (Day.ofUnsigned 4)) =
  firstDiv .dmy (Year.ofInt 2015) Month.April (.dayD (Day.ofUnsigned 4))

/- [time.cal.operators]/4 example: `2015/4/4` is integer division (`125`),
`2015y/4/4` is `year_month_day{2015y, April, 4d}`, and the two ill-typed
expressions have no viable overload. -/
#guard (2015 / 4 / 4 : Int) = 125
#guard div (.yearMonth (divYearInt (Year.ofInt 2015) 4)) (.intD 4) =
  some (.yearMonthDay (YearMonthDay.make (Year.ofInt 2015) (Month.ofUnsigned 4) (Day.ofUnsigned 4)))
#guard div (.year (Year.ofInt 2015)) (.intD 4) = none
#guard div (.intY 2015) (.month Month.April) = none

/- [time.cal.operators]/2: `2021y/January/last` in the three orders. -/
#guard fullDate .ymd (Year.ofInt 2021) Month.January (.lastD last) =
  some (.yearMonthDayLast (YearMonthDayLast.make (Year.ofInt 2021) (MonthDayLast.make Month.January)))
#guard fullDate .mdy (Year.ofInt 2021) Month.January (.lastD last) =
  fullDate .dmy (Year.ofInt 2021) Month.January (.lastD last)

end CppStd.Time.Part04
