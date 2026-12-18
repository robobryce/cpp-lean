import CppStd.Time.Part02.Duration
import CppStd.Time.Part02.Cons
import CppStd.Time.Part02.Streams
import CppStd.Time.Part02.TimePoint
import CppStd.Time.Part02.Clock
import CppStd.Time.Part02.Parse
import CppStd.Time.Part02.Civil
import CppStd.Time.Part02.Leap
import CppStd.Time.Part02.Clocks
import CppStd.Time.Part02.Calendar

/-!
# [time.point], [time.clock], [time.cal]

Formalization of the `time_point`, clock and calendar clauses of the C++
working draft (`time.tex`, lines 2213-4550), unit `time-02`.

* `CppStd.Time.Part02.Duration` models `duration` (helper for `time_point`).
* `CppStd.Time.Part02.TimePoint` models `time_point` ([time.point]).
* `CppStd.Time.Part02.Clock` models the *Clock* requirements and the
  `sys_time`/`utc_time`/`tai_time`/`gps_time`/`file_time`/`local_time` families.
* `CppStd.Time.Part02.Parse` models `operator<<` and `from_stream` ([time.format]).
* `CppStd.Time.Part02.Civil` models `year_month_day` arithmetic ([time.cal.ymd]).
* `CppStd.Time.Part02.Leap` models leap seconds ([time.clock.utc]).
* `CppStd.Time.Part02.Clocks` models the provided clocks and `clock_cast`
  ([time.clock.system] to [time.clock.cast.fn]).
* `CppStd.Time.Part02.Calendar` models `day` and `month` ([time.cal.day], [time.cal.month]).
* `CppStd.Time.Part02.Cons` states the constraints and exactness of the
  `time_point` constructors ([time.point.cons]).
* `CppStd.Time.Part02.Streams` models the streaming constraints and examples of
  `sys_time`, `utc_time`, `tai_time`, `gps_time` and `local_time`, and the
  *TrivialClock* status of `tai_clock` and `gps_clock`.
-/
