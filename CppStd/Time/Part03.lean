import CppStd.Time.Part03.Compare
import CppStd.Time.Part03.Prelim
import CppStd.Time.Part03.Year
import CppStd.Time.Part03.Weekday
import CppStd.Time.Part03.Wdi
import CppStd.Time.Part03.Md
import CppStd.Time.Part03.Mwd
import CppStd.Time.Part03.Ym
import CppStd.Time.Part03.Ymd

/-!
# Unit `time-03`: calendar types [time.cal.year] – [time.cal.ymd.nonmembers]

This unit formalizes the calendar classes of the C++ working draft
(`time.tex`, lines 4551–6804): `year`, `weekday`, `weekday_indexed`,
`weekday_last`, `month_day`, `month_day_last`, `month_weekday`,
`month_weekday_last`, `year_month` and `year_month_day`, together with their
non-member operators and the `operator/` conventional-syntax overloads of
[time.cal.operators] that construct them.

## Modules

* `CppStd.Time.Part03.Compare` — order-theoretic vocabulary: `Ord` (the
  `strong_ordering` result type), strict weak orders (`SWO`), total orders
  and lexicographic products used for `operator<=>`.
* `CppStd.Time.Part03.Prelim` — durations (`years`, `months`, `days`), the
  `sys_days`/`local_days` time points, the minimal `month`/`day`/`last_spec`
  models used as members, the civil-calendar algorithms (`toDays`,
  `fromDays`), a model of stream output/input (`Formatter`, `Parser`,
  `fromStream`) and the `months`-versus-`years` overload-resolution
  constraint.
* `CppStd.Time.Part03.Year` — [time.cal.year].
* `CppStd.Time.Part03.Weekday` — [time.cal.wd].
* `CppStd.Time.Part03.Wdi` — [time.cal.wdi] and [time.cal.wdl].
* `CppStd.Time.Part03.Md` — [time.cal.md] and [time.cal.md.last].
* `CppStd.Time.Part03.Mwd` — [time.cal.mwd] and [time.cal.mwdlast].
* `CppStd.Time.Part03.Ym` — [time.cal.ym].
* `CppStd.Time.Part03.Ymd` — [time.cal.ymd].

## Modeling conventions

* Every class is a `structure` with the exposition-only members as fields;
  `operator==` and `operator<=>` are total functions `eq : Bool` and
  `cmp : Ord`, and `operator<=>` is proved to agree with a strict weak
  order (`SWO`) on the members, which gives `LessThanComparable`.
* Implementation-defined storage (the truncated representation of `year`
  and `weekday`, the unspecified `weekday_indexed` encoding) is a
  parameter, `Year.Storage`, `Weekday.Storage` and
  `WeekdayIndexed.Storage`, with the identity storage `storageId` used in
  the examples.
* Stream output and input are modeled abstractly by `Formatter`/`Formatter2`
  /`Formatter3` and `Parser`/`fromStream`.
-/
