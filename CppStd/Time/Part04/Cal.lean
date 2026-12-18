/-!
# Calendar vocabulary for [time.cal.ymdlast] … [time.12]

Minimal local models of the calendar types that the subclauses of this unit
use but that are defined elsewhere in [time.cal] and [time.clock.system]:
`year`, `month`, `day`, `weekday`, `weekday_indexed`, `weekday_last`,
`month_day_last`, `month_weekday`, `month_weekday_last`, `year_month`,
`year_month_day`, `last_spec`, the durations `days`, `months`, `years`, and the
time points `sys_days` / `local_days`.

Each type is modelled as its stored value (the draft's exposition-only member),
with the `ok()` predicate and the arithmetic of the owning subclause.
Where the draft leaves a stored value unspecified (constructors called with
out-of-range arguments) the model picks one value allowed by the draft and
says so in the docstring.
-/

namespace CppStd.Time.Part04

/-! ## Durations ([time.duration], [time.clock.system]) -/

/-- `std::chrono::years`: a count of years ([time.duration], convenience
typedefs). Only the count is modelled. -/
structure Years where
  count : Int
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::months`. -/
structure Months where
  count : Int
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::days`. -/
structure Days where
  count : Int
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::hours`. -/
structure Hours where
  count : Int
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::minutes`. -/
structure Minutes where
  count : Int
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::seconds`. -/
structure Seconds where
  count : Int
  deriving Repr, DecidableEq, Inhabited

namespace Years
/-- `years{-dm}`: unary minus on a duration negates the count. -/
def neg (d : Years) : Years := ⟨-d.count⟩
end Years

namespace Months
/-- Unary minus ([time.duration.nonmember]). -/
def neg (d : Months) : Months := ⟨-d.count⟩
end Months

namespace Days
def neg (d : Days) : Days := ⟨-d.count⟩
end Days

namespace Hours
def neg (h : Hours) : Hours := ⟨-h.count⟩
end Hours

/-! ## Time points ([time.clock.system]) -/

/-- `std::chrono::sys_days` = `sys_time<days>`: a time point measuring days
since the epoch 1970-01-01 ([time.clock.system]). `time_since_epoch()` is the
only member used here. -/
structure SysDays where
  time_since_epoch : Days
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::local_days` = `local_time<days>` ([time.clock.local]). -/
structure LocalDays where
  time_since_epoch : Days
  deriving Repr, DecidableEq, Inhabited

/-! ## Calendar types ([time.cal]) -/

/-- `std::chrono::year` ([time.cal.year]): stores an `int` in `y_`. -/
structure Year where
  y : Int
  deriving Repr, DecidableEq, Inhabited, Ord

/-- `std::chrono::month` ([time.cal.month]): stores an `unsigned char` in `m_`. -/
structure Month where
  m : Nat
  deriving Repr, DecidableEq, Inhabited, Ord

/-- `std::chrono::day` ([time.cal.day]): stores an `unsigned char` in `d_`. -/
structure Day where
  d : Nat
  deriving Repr, DecidableEq, Inhabited, Ord

/-- `std::chrono::weekday` ([time.cal.wd]): stores an `unsigned char` in
`wd_`, Sunday being `0`. -/
structure Weekday where
  wd : Nat
  deriving Repr, DecidableEq, Inhabited, Ord

/-- `std::chrono::weekday_indexed` ([time.cal.wdidx]). -/
structure WeekdayIndexed where
  wd : Weekday
  index : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::weekday_last` ([time.cal.wdlast]). -/
structure WeekdayLast where
  wd : Weekday
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::month_day` ([time.cal.md]): a month and a day. -/
structure MonthDay where
  m : Month
  d : Day
  deriving Repr, DecidableEq, Inhabited


/-- `std::chrono::month_day_last` ([time.cal.mdlast]). -/
structure MonthDayLast where
  m : Month
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::month_weekday` ([time.cal.mwd]). -/
structure MonthWeekday where
  m : Month
  wdi : WeekdayIndexed
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::month_weekday_last` ([time.cal.mwdlast]). -/
structure MonthWeekdayLast where
  m : Month
  wdl : WeekdayLast
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::year_month` ([time.cal.ym]). -/
structure YearMonth where
  y : Year
  m : Month
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::year_month_day` ([time.cal.ymd]). -/
structure YearMonthDay where
  y : Year
  m : Month
  d : Day
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::last_spec` ([time.cal.last]): a tag type. -/
structure LastSpec where
  deriving Repr, DecidableEq, Inhabited

/-- `std::chrono::last` ([time.cal.last]). -/
def last : LastSpec := {}

/-- A `std::strong_ordering` ([cmp.ord.strgstrong]) value as an integer:
`less = -1`, `equal = 0`, `greater = 1`. -/
def compareInt (a b : Int) : Int := if a < b then -1 else if a = b then 0 else 1

theorem Int.toNat_pos_iff {x : Int} : 0 < x.toNat ↔ 0 < x := by
  constructor
  · intro h; by_cases hx : 0 < x
    · exact hx
    · have : Int.toNat x = 0 := Int.toNat_eq_zero.mpr (by omega); omega
  · intro h; by_cases hx : 0 < x.toNat
    · exact hx
    · have : x ≤ 0 := Int.toNat_eq_zero.mp (by omega); omega

theorem compareInt_eq_iff {a b : Int} : compareInt a b = 0 ↔ a = b := by
  unfold compareInt
  split
  · constructor <;> intro h <;> omega
  · split
    · next h1 h2 => exact ⟨fun _ => h2, fun _ => rfl⟩
    · constructor <;> intro h <;> omega

theorem compareInt_lt_iff {a b : Int} : compareInt a b = -1 ↔ a < b := by
  unfold compareInt
  split
  · constructor <;> intro h <;> omega
  · split
    · constructor <;> intro h <;> omega
    · constructor <;> intro h <;> omega

theorem compareInt_lt_zero {a b : Int} : compareInt a b < 0 ↔ a < b := by
  unfold compareInt
  split
  · constructor <;> intro h <;> omega
  · split
    · constructor <;> intro h <;> omega
    · constructor <;> intro h <;> omega

theorem compareInt_gt_zero {a b : Int} : compareInt a b > 0 ↔ a > b := by
  unfold compareInt
  split
  · constructor <;> intro h <;> omega
  · split
    · constructor <;> intro h <;> omega
    · constructor <;> intro h <;> omega

theorem compareInt_gt_iff {a b : Int} : compareInt a b = 1 ↔ a > b := by
  unfold compareInt
  split
  · constructor <;> intro h <;> omega
  · split
    · constructor <;> intro h <;> omega
    · constructor <;> intro h <;> omega

/-! ### `ok()` predicates and constructors of the calendar types -/

namespace Year

/-- Two `year`s with equal stored values are equal. -/
theorem ext {x y : Year} (h : x.y = y.y) : x = y := by cases x; cases y; exact congrArg _ h

/-- [time.cal.ym.members] `year::ok()`: `min().y_ <= y_ && y_ <= max().y_`. -/
def ok (y : Year) : Prop := -32767 ≤ y.y ∧ y.y ≤ 32767

instance (y : Year) : Decidable y.ok := by unfold ok; infer_instance

/-- `year::min()` ([time.cal.year]). -/
def min : Year := ⟨-32767⟩
/-- `year::max()` ([time.cal.year]). -/
def max : Year := ⟨32767⟩

/-- [time.cal.ym.members] `year(int y)`: initializes `y_` with `y`; the
value is unspecified when `y` is outside `[-32767, 32767]`. The model stores
`y` unchanged, one of the values an implementation may store. -/
def ofInt (i : Int) : Year := ⟨i⟩

/-- [time.cal.year.nonmembers] `year + years`: `year{int{x} + y.count()}`. -/
def addYears (y : Year) (dy : Years) : Year := ⟨y.y + dy.count⟩

/-- [time.cal.year.nonmembers] `year - years`: `x + -y`. -/
def subYears (y : Year) (dy : Years) : Year := y.addYears dy.neg

/-- [time.cal.year.nonmembers] `x <=> y`: `int{x} <=> int{y}`, a
`strong_ordering`. -/
def compare (x y : Year) : Int := compareInt x.y y.y

/-- [time.cal.ym.members] `year::is_leap()`: `y_ % 4 == 0 && (y_ % 100 != 0 ||
y_ % 400 == 0)`; `Int.emod` gives the same zero/non-zero answer as the
truncated `%` of C++. -/
def isLeap (y : Year) : Bool :=
  y.y % 4 == 0 && (y.y % 100 != 0 || y.y % 400 == 0)

theorem compare_eq_iff {x y : Year} : compare x y = 0 ↔ x = y := by
  cases x; cases y; simp [compare, compareInt_eq_iff]

end Year

namespace Month

/-- Two `month`s with equal stored values are equal. -/
theorem ext {x y : Month} (h : x.m = y.m) : x = y := by cases x; cases y; exact congrArg _ h

/-- [time.cal.mymembers] `month::ok()`: `1 <= m_ && m_ <= 12`. -/
def ok (m : Month) : Prop := 1 ≤ m.m ∧ m.m ≤ 12

instance (m : Month) : Decidable m.ok := by unfold ok; infer_instance

/-- [time.cal.month.members] `month(unsigned m)`: initializes `m_` with `m`;
unspecified outside `[1, 255]`. The model stores `m % 256`, a value in the
`unsigned char` storage that an implementation may hold. -/
def ofUnsigned (m : Nat) : Month := ⟨m % 256⟩

/-- [conv.integral] `int` → `unsigned` is modulo 2^32. -/
def ofInt (i : Int) : Month := ofUnsigned (i % 4294967296).toNat

/-- [time.cal.month.nonmembers] `operator<=>`: `unsigned{x} <=> unsigned{y}`. -/
def compare (x y : Month) : Int := compareInt x.m y.m

theorem compare_eq_iff {x y : Month} : compare x y = 0 ↔ x = y := by
  cases x; cases y; simp [compare, compareInt_eq_iff, Int.ofNat_inj]

/-- [time.cal.month] month constants. -/
def January : Month := ⟨1⟩
def February : Month := ⟨2⟩
def March : Month := ⟨3⟩
def April : Month := ⟨4⟩
def May : Month := ⟨5⟩
def June : Month := ⟨6⟩
def July : Month := ⟨7⟩
def August : Month := ⟨8⟩
def September : Month := ⟨9⟩
def October : Month := ⟨10⟩
def November : Month := ⟨11⟩
def December : Month := ⟨12⟩

end Month

namespace Day

/-- Two `day`s with equal stored values are equal. -/
theorem ext {x y : Day} (h : x.d = y.d) : x = y := by cases x; cases y; exact congrArg _ h

/-- [time.cal.day.members] `day::ok()`: `1 <= d_ && d_ <= 31`. -/
def ok (d : Day) : Prop := 1 ≤ d.d ∧ d.d ≤ 31

instance (d : Day) : Decidable d.ok := by unfold ok; infer_instance

/-- [time.cal.day.members] `day(unsigned d)`: initializes `d_`; unspecified
outside `[1, 255]`. The model stores `d % 256`. -/
def ofUnsigned (d : Nat) : Day := ⟨d % 256⟩

/-- `int` → `unsigned` → `day`. -/
def ofInt (i : Int) : Day := ofUnsigned (i % 4294967296).toNat

end Day

namespace Weekday

/-- Two `weekday`s with equal stored values are equal. -/
theorem ext {x y : Weekday} (h : x.wd = y.wd) : x = y := by cases x; cases y; exact congrArg _ h

/-- [time.cal.wd.members] `weekday::ok()`: `wd_ <= 6`. -/
def ok (w : Weekday) : Prop := w.wd ≤ 6

instance (w : Weekday) : Decidable w.ok := by unfold ok; infer_instance

/-- [time.cal.wd.members] `weekday(unsigned wd)`: initializes `wd_` with
`wd == 7 ? 0 : wd`; the value is unspecified when `wd` is outside `[0, 255]`
(it is truncated to fit the storage). The model stores `wd % 256`. -/
def ofUnsigned (wd : Nat) : Weekday := ⟨if wd = 7 then 0 else wd % 256⟩

/-- [time.cal.wd] weekday constants, Sunday = 0 … Saturday = 6. -/
def Sunday : Weekday := ⟨0⟩
def Monday : Weekday := ⟨1⟩
def Tuesday : Weekday := ⟨2⟩
def Wednesday : Weekday := ⟨3⟩
def Thursday : Weekday := ⟨4⟩
def Friday : Weekday := ⟨5⟩
def Saturday : Weekday := ⟨6⟩

/-- [time.cal.wd.members] `weekday::c_encoding()`. -/
def c_encoding (w : Weekday) : Nat := w.wd
/-- [time.cal.wd.members] `weekday::iso_encoding()`: `wd_ == 0u ? 7u : wd_`. -/
def iso_encoding (w : Weekday) : Nat := if w.wd = 0 then 7 else w.wd

/-- [time.cal.wd.members] `weekday(const sys_days& dp)`: the day of the week
of the date represented by `dp`, computed from the fact that the epoch
(1970-01-01) is a Thursday (`4`). -/
def ofSysDays (dp : SysDays) : Weekday :=
  ⟨((dp.time_since_epoch.count + 4) % 7).toNat⟩

/-- [time.cal.wd.members] `operator[](unsigned index)`. -/
def index (w : Weekday) (i : Nat) : WeekdayIndexed := ⟨w, i⟩

/-- [time.cal.wd.members] `operator[](last_spec)`. -/
def lastOf (w : Weekday) (_ : LastSpec) : WeekdayLast := ⟨w⟩

end Weekday

namespace WeekdayIndexed
/-- [time.cal.wdidx.members] `weekday_indexed::ok()`: `wd_.ok() && 1 <=
index_ && index_ <= 5`. -/
def ok (wdi : WeekdayIndexed) : Prop := wdi.wd.ok ∧ 1 ≤ wdi.index ∧ wdi.index ≤ 5

instance (wdi : WeekdayIndexed) : Decidable wdi.ok := by unfold ok; infer_instance

/-- Two `weekday_indexed`s with equal fields are equal. -/
theorem ext {x y : WeekdayIndexed} (h1 : x.wd = y.wd) (h2 : x.index = y.index) : x = y := by
  match x, y with
  | ⟨w1, i1⟩, ⟨w2, i2⟩ =>
    have h1' : w1 = w2 := h1
    have h2' : i1 = i2 := h2
    subst h1'; subst h2'; rfl

/-- [time.cal.wdidx.nonmembers] `x == y`: `x.weekday() == y.weekday() && x.index()
== y.index()`. -/
def eq (x y : WeekdayIndexed) : Bool := x.wd == y.wd && x.index == y.index

theorem eq_iff {x y : WeekdayIndexed} : eq x y = true ↔ x = y := by
  cases x; cases y; simp [eq]
end WeekdayIndexed

namespace WeekdayLast
/-- [time.cal.wdlast.members] `weekday_last::ok()`: `wd_.ok()`. -/
def ok (wdl : WeekdayLast) : Prop := wdl.wd.ok

instance (wdl : WeekdayLast) : Decidable wdl.ok := by unfold ok; infer_instance

/-- Two `weekday_last`s with equal fields are equal. -/
theorem ext {x y : WeekdayLast} (h : x.wd = y.wd) : x = y := by cases x; cases y; exact congrArg _ h

/-- [time.cal.wdlast.nonmembers] `operator==`. -/
def eq (x y : WeekdayLast) : Bool := x.wd == y.wd

theorem eq_iff {x y : WeekdayLast} : eq x y = true ↔ x = y := by
  cases x; cases y; simp [eq]
end WeekdayLast

namespace MonthDay

/-- [time.cal.md.members] `month_day() = month_day{month{}, day{}}`. -/
def make (m : Month) (d : Day) : MonthDay := ⟨m, d⟩

/-- [time.cal.md.members] `ok()`: `m_.ok() && d_.ok()`. -/
def ok (md : MonthDay) : Prop := md.m.ok ∧ md.d.ok

instance (md : MonthDay) : Decidable md.ok := by unfold ok; infer_instance

theorem ext' {x y : MonthDay} (h1 : x.m = y.m) (h2 : x.d = y.d) : x = y := by
  match x, y with
  | ⟨m1, d1⟩, ⟨m2, d2⟩ =>
    have h1' : m1 = m2 := h1
    have h2' : d1 = d2 := h2
    subst h1'; subst h2'; rfl

end MonthDay

namespace MonthDayLast
/-- [time.cal.mdlast.members] `month_day_last::ok()`: `m_.ok()`. -/
def ok (mdl : MonthDayLast) : Prop := mdl.m.ok

instance (mdl : MonthDayLast) : Decidable mdl.ok := by unfold ok; infer_instance

/-- [time.cal.mdlast.members] `month_day_last(const month& m)`: initializes
`m_` with `m`. -/
def make (m : Month) : MonthDayLast := ⟨m⟩

/-- Two `month_day_last`s with equal fields are equal. -/
theorem ext {x y : MonthDayLast} (h : x.m = y.m) : x = y := by cases x; cases y; exact congrArg _ h

/-- [time.cal.mdlast.nonmembers] `operator==`: `x.month() == y.month()`. -/
def eq (x y : MonthDayLast) : Bool := x.m == y.m

/-- [time.cal.mdlast.nonmembers] `operator<=>`: `x.month() <=> y.month()`. -/
def compare (x y : MonthDayLast) : Int := Month.compare x.m y.m

theorem eq_iff {x y : MonthDayLast} : eq x y = true ↔ x = y := by
  cases x; cases y; simp [eq]

theorem compare_eq_iff {x y : MonthDayLast} : compare x y = 0 ↔ x = y := by
  cases x; cases y; simpa [compare] using Month.compare_eq_iff
end MonthDayLast

namespace MonthWeekday
/-- [time.cal.mwd.members] `month_weekday::ok()`: `m_.ok() && wdi_.ok()`. -/
def ok (mw : MonthWeekday) : Prop := mw.m.ok ∧ mw.wdi.ok
end MonthWeekday

namespace MonthWeekdayLast
/-- [time.cal.mwdlast.members] `month_weekday_last::ok()`: `m_.ok() &&
wdl_.ok()`. -/
def ok (mwl : MonthWeekdayLast) : Prop := mwl.m.ok ∧ mwl.wdl.ok
end MonthWeekdayLast

/-! ### Months and years arithmetic ([time.cal.ym]) -/

namespace YearMonth

/-- [time.cal.ym.members] `year_month::ok()`: `y_.ok() && m_.ok()`. -/
def ok (ym : YearMonth) : Prop := ym.y.ok ∧ ym.m.ok

/-- [time.cal.ym.members] `year_month(const year& y, const month& m)`. -/
def make (y : Year) (m : Month) : YearMonth := ⟨y, m⟩

/-- [time.cal.ym.nonmembers] `operator-(const year_month& x, const year_month& y)`
returns `months`: `x.year() - y.year() + months{unsigned{x.month()} -
unsigned{y.month()}}`, i.e. `12 * (x.y - y.y) + (x.m - y.m)` counts. -/
def subMonthsCount (x y : YearMonth) : Months :=
  ⟨(x.y.y - y.y.y) * 12 + (x.m.m - y.m.m : Int)⟩

/-- [time.cal.ym.nonmembers] `year_month + months`: returns a `year_month`
`z` with `z.ok() && z - ym == dm`, in O(1) with respect to the value of `dm`.
The month index `12 * y + (m - 1) + dm` is split back into year and month. -/
def addMonths (ym : YearMonth) (dm : Months) : YearMonth :=
  ⟨Year.ofInt ((ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count) / 12),
   Month.ofUnsigned (((ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count) % 12 + 1).toNat)⟩

/-- [time.cal.ym.nonmembers] `year_month + years`: `ym + -dy` … `{ym.year() + dy, ym.month()}`. -/
def addYears (ym : YearMonth) (dy : Years) : YearMonth := ⟨ym.y.addYears dy, ym.m⟩

/-- [time.cal.ym.nonmembers] `year_month - years`: `ym + -dy`. -/
def subYears (ym : YearMonth) (dy : Years) : YearMonth := ym.addYears dy.neg

/-- `month(unsigned m)` stores `m` itself when it fits the `unsigned char`
storage. -/
theorem Month.ofUnsigned_lt {n : Nat} (h : n < 256) : Month.ofUnsigned n = ⟨n⟩ := by
  simp [Month.ofUnsigned, Nat.mod_eq_of_lt h]

theorem Month.ofInt_lt {i : Int} (h : 0 ≤ i) (h2 : i < 256) : Month.ofInt i = ⟨i.toNat⟩ := by
  have hm : i % (4294967296 : Int) = i := by omega
  unfold Month.ofInt
  rw [hm]
  exact Month.ofUnsigned_lt (by rw [Int.toNat_lt (by omega : 0 ≤ i)]; omega)

/-- The month of `ym + dm` is `((12 * y + (m - 1) + dm) mod 12) + 1`. -/
theorem addMonths_month (ym : YearMonth) (dm : Months) :
    (ym.addMonths dm).m.m = ((ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count) % 12 + 1).toNat := by
  have hlt : ((ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count) % 12 + 1).toNat < 256 := by
    rw [Int.toNat_lt (by omega)]
    omega
  simp only [addMonths]
  rw [Month.ofUnsigned_lt hlt]

/-- [time.cal.ym.nonmembers] /1: `z - ym == dm` for `z = ym + dm`, provided
`ym.month()` is a valid month (so that the stored month is `m` itself). -/
theorem addMonths_sub (ym : YearMonth) (dm : Months) (_hm : 1 ≤ ym.m.m ∧ ym.m.m ≤ 12) :
    (ym.addMonths dm).subMonthsCount ym = dm := by
  have hcast : (((ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count) % 12 + 1).toNat : Int) =
      (ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count) % 12 + 1 := Int.toNat_of_nonneg (by omega)
  have hcast' : ((ym.addMonths dm).m.m : Int) =
      (ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count) % 12 + 1 := by
    rw [addMonths_month ym dm]; exact hcast
  simp only [subMonthsCount]
  rw [hcast', Months.mk.injEq]
  have hy : (ym.addMonths dm).y.y = (ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count) / 12 := rfl
  rw [hy]
  clear hcast hcast' hy
  generalize hT : ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count = t
  omega

/-- The month of `ym + dm` is always a valid month. -/
theorem addMonths_month_ok (ym : YearMonth) (dm : Months) : (ym.addMonths dm).m.ok := by
  rw [Month.ok, addMonths_month]
  constructor
  · have := Int.toNat_pos_iff (x := (ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count) % 12 + 1)
    omega
  · rw [Int.toNat_le]; omega

/-- The year of `ym + dm` is `(12 * y + (m - 1) + dm) / 12`; it is in range
whenever that quotient is. -/
theorem addMonths_year (ym : YearMonth) (dm : Months) :
    (ym.addMonths dm).y.y = (ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count) / 12 := rfl

/-- `ym + dm` is `ok()` whenever its year is in range ([time.cal.ym.nonmembers] /1
promises a `z` with `z.ok()`; this holds whenever the resulting year is
representable). -/
theorem addMonths_ok (ym : YearMonth) (dm : Months)
    (h : -32767 ≤ (ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count) / 12 ∧
      (ym.y.y * 12 + (ym.m.m - 1 : Int) + dm.count) / 12 ≤ 32767) :
    (ym.addMonths dm).ok := by
  unfold YearMonth.ok Year.ok
  rw [addMonths_year]
  exact ⟨⟨h.1, h.2⟩, addMonths_month_ok ym dm⟩

end YearMonth

/-! ### Days in a month ([time.cal.ymd.members] `ok()`) -/

/-- Number of days in `month` of `year` ([time.cal.ymd.members] `ok()`: `d_`
is in `[1d, (y_/m_/last).day()]`). February has 29 days in a leap year
(`year::is_leap()`). -/
def lastDayOf (y : Year) (m : Month) : Nat :=
  if m.m = 2 then if y.isLeap then 29 else 28
  else if m.m = 4 ∨ m.m = 6 ∨ m.m = 9 ∨ m.m = 11 then 30
  else if m.m = 1 ∨ m.m = 3 ∨ m.m = 5 ∨ m.m = 7 ∨ m.m = 8 ∨ m.m = 10 ∨ m.m = 12 then 31
  else 0

/-- In a valid month the last day is between 28 and 31. -/
theorem lastDayOf_bounds {y : Year} {m : Month} (hm : 1 ≤ m.m ∧ m.m ≤ 12) :
    28 ≤ lastDayOf y m ∧ lastDayOf y m ≤ 31 := by
  unfold lastDayOf
  split
  · split <;> omega
  · split
    · omega
    · split
      · omega
      · omega

namespace YearMonthDay
/-- [time.cal.ymd.members] `year_month_day::ok()`: `y_.ok() && m_.ok() && 1d <=
d_ && d_ <= (y_/m_/last).day()`. -/
def ok (ymd : YearMonthDay) : Prop :=
  ymd.y.ok ∧ ymd.m.ok ∧ 1 ≤ ymd.d.d ∧ ymd.d.d ≤ lastDayOf ymd.y ymd.m

/-- [time.cal.ymd.members] `year_month_day(const year& y, const month& m, const day& d)`. -/
def make (y : Year) (m : Month) (d : Day) : YearMonthDay := ⟨y, m, d⟩
end YearMonthDay

/-- The last day of a valid month is itself a valid day of that month
(`(y / m / last).day()` is the largest value for which `y/m/d` is `ok()`). -/
theorem lastDayOf_ok {y : Year} {m : Month} (hy : y.ok) (hm : 1 ≤ m.m ∧ m.m ≤ 12) :
    (YearMonthDay.make y m ⟨lastDayOf y m⟩).ok ∧
    ∀ d', (YearMonthDay.make y m ⟨d'⟩).ok → d' ≤ lastDayOf y m := by
  have hb := lastDayOf_bounds (y := y) (m := m) hm
  simp only [YearMonthDay.ok, Month.ok, YearMonthDay.make]
  refine ⟨⟨hy, hm, ?_, Nat.le_refl _⟩, fun d' h => h.2.2.2⟩
  have := hb.1
  omega

/-! ### Days since the epoch ([time.clock.system], [time.cal.ymd.members]
`operator sys_days`, [time.cal.wd.members] `weekday(const sys_days&)`) -/

/-- The number of days from 1970-01-01 to `y-m-d` of the proleptic Gregorian
calendar: this is what `sys_days{y/m/d}.time_since_epoch()` counts
([time.cal.ymd.members] `operator sys_days`: "a count of days from the
`sys_days` epoch to `*this`"). The computation is the usual
civil-from-days formula: shifting the year to start in March makes the month
lengths regular (31, 30, 31, 30, 31, …, so month `mp` starts on day
`(153 * mp + 2) / 5`). -/
def daysFromCivil (y : Int) (m : Nat) (d : Int) : Int :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := (if 0 ≤ y' then y' else y' - 399) / 400
  let yoe := y' - era * 400
  let mp := if 2 < m then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- `sys_days{y/m/d}.time_since_epoch()` for a `year_month_day`. -/
def toSysDaysCount (ymd : YearMonthDay) : Days :=
  ⟨daysFromCivil ymd.y.y ymd.m.m ymd.d.d⟩

/-- `sys_days{y/m/d}` ([time.cal.ymd.members] `operator sys_days`). -/
def toSysDays (ymd : YearMonthDay) : SysDays := ⟨toSysDaysCount ymd⟩

/-- `sys_days{year/m/day}`. -/
def sysDaysOf (y : Year) (m : Month) (d : Day) : SysDays :=
  ⟨⟨daysFromCivil y.y m.m d.d⟩⟩

/- [time.clock.system] example: `sys_days{1970y/January/1}` is the
epoch, and `sys_days{2000y/January/1}` is `10957` days later. -/
#guard daysFromCivil 1970 1 1 == 0
#guard daysFromCivil 2000 1 1 == 10957
#guard daysFromCivil 1972 1 1 - daysFromCivil 1970 1 1 == 730

/- [time.cal.wd.members] example: 1970-01-01 is a Thursday (`4`). -/
#guard (Weekday.ofSysDays (sysDaysOf (Year.ofInt 1970) Month.January (Day.ofUnsigned 1))).wd == 4

/-- Adding one day adds one to the count ([time.clock.system]: `sys_days` has
resolution `days`). -/
theorem daysFromCivil_succ (y : Int) (m : Nat) (d : Int) :
    daysFromCivil y m (d + 1) = daysFromCivil y m d + 1 := by
  simp only [daysFromCivil]
  omega

/-- `sys_days{y/m/d}` from an integer day number. -/
def sysDaysOfInt (y : Year) (m : Month) (d : Int) : SysDays := ⟨⟨daysFromCivil y.y m.m d⟩⟩

/-- Adding any (possibly negative) number of days to the day number adds the
same number to the count. -/
theorem daysFromCivil_add (y : Int) (m : Nat) (d k : Int) :
    daysFromCivil y m (d + k) = daysFromCivil y m d + k := by
  have main : ∀ (n : Nat) (d : Int), daysFromCivil y m (d + n) = daysFromCivil y m d + n := by
    intro n d
    induction n with
    | zero => simp
    | succ n ih =>
      have hc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hc, ← Int.add_assoc, daysFromCivil_succ, ih]
      omega
  by_cases hk : 0 ≤ k
  · have h := main k.toNat d
    rw [Int.toNat_of_nonneg hk] at h
    exact h
  · have hk' : 0 ≤ -k := by omega
    have h := main (-k).toNat (d + k)
    rw [Int.toNat_of_nonneg hk'] at h
    rw [show (d + k + -k : Int) = d from by omega] at h
    omega

/-! ### Weekday arithmetic used by `year_month_weekday` -/

/-- Day of the month (1 … 7) of the first `wd` of `y/m`: the first day of the
month has weekday `w1`; the first `wd` is `wd - w1 + 1` days later if `wd ≥ w1`,
else it wraps to the next week. -/
def firstWeekdayDay (y : Year) (m : Month) (wd : Weekday) : Int :=
  let w1 := (Weekday.ofSysDays (sysDaysOf y m (Day.ofUnsigned 1))).wd
  if w1 ≤ wd.wd then (wd.wd - w1 : Int) + 1 else (wd.wd - w1 : Int) + 8

/-- The date represented by a `year_month_weekday` with `index()` `i`:
`(index() - 1) * 7` days after the first `weekday()` of `year()/month()`
([time.cal.ymwd.members] `operator sys_days`). For `i = 0` this is 7 days
before the first `weekday()`. -/
def ymwdDay (y : Year) (m : Month) (wd : Weekday) (i : Nat) : Int :=
  firstWeekdayDay y m wd + 7 * i - 7

/-- The first `weekday()` of `year()/month()` falls within the first seven
days of the month. -/
theorem firstWeekdayDay_bounds (y : Year) (m : Month) (wd : Weekday) (hwd : wd.ok) :
    1 ≤ firstWeekdayDay y m wd ∧ firstWeekdayDay y m wd ≤ 7 := by
  have hlt := Int.emod_lt (b := 7) ((sysDaysOf y m (Day.ofUnsigned 1)).time_since_epoch.count + 4) (by decide)
  have hlt' : ((sysDaysOf y m (Day.ofUnsigned 1)).time_since_epoch.count + 4) % 7 < 7 := by
    simpa using hlt
  have h0 := Int.emod_nonneg ((sysDaysOf y m (Day.ofUnsigned 1)).time_since_epoch.count + 4) (by decide : (7 : Int) ≠ 0)
  have hwd' : wd.wd ≤ 6 := hwd
  simp only [firstWeekdayDay, Weekday.ofSysDays, Int.toNat_le, hlt']
  split <;> omega

/-- The inverse of `daysFromCivil` ([time.cal.ymd.members] `year_month_day(const
sys_days& dp)`, [time.cal.wd.members] `weekday(const sys_days& dp)`): the
civil date on which `z` days after the epoch falls. -/
def civilFromDays (z : Int) : YearMonthDay :=
  let z := z + 719468
  let era := (if 0 ≤ z then z else z - 146096) / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := if m ≤ 2 then y + 1 else y
  ⟨Year.ofInt y, Month.ofUnsigned m.toNat, Day.ofUnsigned d.toNat⟩

/- Check of `civilFromDays` against [time.cal.ymd.members] examples and the
epoch: `sys_days{1970y/January/1}` → 1970-01-01 (Thursday), and
`year_month_day{sys_days{2017y/January/32}}` is `2017y/February/1`. -/
#guard daysFromCivil 2017 1 32 == daysFromCivil 2017 2 1
#guard (civilFromDays 0).y.y == 1970 && (civilFromDays 0).m.m == 1 && (civilFromDays 0).d.d == 1
#guard (civilFromDays (daysFromCivil 2017 1 32)).y.y == 2017 && (civilFromDays (daysFromCivil 2017 1 32)).m.m == 2 && (civilFromDays (daysFromCivil 2017 1 32)).d.d == 1
#guard (civilFromDays (daysFromCivil 2024 12 31)).m.m == 12 && (civilFromDays (daysFromCivil 2024 12 31)).d.d == 31

/-- The `index()` of the `weekday_indexed` describing the date `ymd`: the
occurrence number (1 … 5) of `wd` within the month of `ymd`, when `wd` is the
weekday of `ymd`. -/
def ymwdIndexOf (ymd : YearMonthDay) (wd : Weekday) : Nat :=
  ((ymd.d.d : Int) - firstWeekdayDay ymd.y ymd.m wd).toNat / 7 + 1

/-- Whether `(y, m, wd, i)` represents a valid date ([time.cal.ymwd.members]
`ok()`: "if `*this` represents a valid date"): the `i`th `wd` of the month
exists, i.e. its day number does not exceed the last day of the month. -/
def ymwdIsValidDate (y : Year) (m : Month) (wd : Weekday) (i : Nat) : Prop :=
  1 ≤ i ∧ ymwdDay y m wd i ≤ lastDayOf y m

instance (y : Year) (m : Month) (wd : Weekday) (i : Nat) : Decidable (ymwdIsValidDate y m wd i) := by
  unfold ymwdIsValidDate; infer_instance

end CppStd.Time.Part04
