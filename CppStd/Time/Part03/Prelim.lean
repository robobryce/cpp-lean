import CppStd.Core
import CppStd.Time.Part03.Compare

/-!
# Preliminaries for [time.cal.year] … [time.cal.ymd.nonmembers]

Entities that these subclauses use but that are defined in other subclauses
of [time.cal] are given minimal local definitions here (each docstring names
the owning subclause). The civil-calendar conversion between a
`(year, month, day)` triple and a count of days since `1970-01-01` is the
algorithm every `sys_days` conversion in this unit relies on; it is defined
executably. The `operator<<` and `from_stream` specifications are reduced to
parameters (`Formatter`, `Parser`) standing for `std::format` and the parse
grammar of [time.parse].
-/

namespace CppStd.Time.Part03

/-! ## Durations ([time.duration]) and time points ([time.clock.system]) -/

/-- Tags of the `duration` specializations used in this unit. -/
inductive Period where
  | years | months | days | minutes
  deriving Repr, DecidableEq, Inhabited

/-- `duration<int, Period>` ([time.duration]): a count of periods. -/
structure Duration (p : Period) where
  /-- `count()`. -/
  count : Int
  deriving Repr, DecidableEq

instance : Neg (Duration p) := ⟨fun d => ⟨-d.count⟩⟩
instance : Inhabited (Duration p) := ⟨⟨0⟩⟩
instance : Add (Duration p) := ⟨fun a b => ⟨a.count + b.count⟩⟩
instance : Sub (Duration p) := ⟨fun a b => ⟨a.count - b.count⟩⟩

/-- `std::chrono::years`. -/
abbrev Years := Duration .years
/-- `std::chrono::months`. -/
abbrev Months := Duration .months
/-- `std::chrono::days`. -/
abbrev Days := Duration .days
/-- `std::chrono::minutes`. -/
abbrev Minutes := Duration .minutes

@[simp] theorem neg_count (d : Duration p) : (-d).count = -d.count := rfl
@[simp] theorem add_count (a b : Duration p) : (a + b).count = a.count + b.count := rfl
@[simp] theorem sub_count (a b : Duration p) : (a - b).count = a.count - b.count := rfl

/-- `sys_days`, i.e. `time_point<system_clock, days>` ([time.clock.system]):
a count of days since the epoch of `system_clock`, `1970-01-01`. -/
structure SysDays where
  /-- `time_since_epoch().count()`. -/
  count : Int
  deriving Repr, DecidableEq

/-- `local_days`, i.e. `time_point<local_t, days>` ([time.clock.local]). -/
structure LocalDays where
  count : Int
  deriving Repr, DecidableEq

/-- The calendar date of the `system_clock` epoch: `1970-01-01` was a
Thursday ([time.clock.system]). -/
def epochYear : Int := 1970
def epochMonth : Nat := 1
def epochDay : Nat := 1

/-! ## `month`, `day` and `last_spec` (minimal local models) -/

/-- `std::chrono::month` ([time.cal.month]): holds an `unsigned char m_`. -/
structure Month where
  m_ : Nat
  deriving Repr, DecidableEq

/-- `month::ok()` ([time.cal.month.members]): `1 <= m_ && m_ <= 12`. -/
def Month.ok (m : Month) : Bool := 1 ≤ m.m_ && m.m_ ≤ 12

/-- `explicit month(unsigned m)` ([time.cal.month.members]/1) for the
in-range case `m ∈ [0, 255]`, where `m_` is initialized with `m`. -/
def Month.ofNat (n : Nat) : Month := ⟨n⟩

/-- The twelve calendrical constants `January` … `December`
([time.cal.general], [time.synop]). -/
def january : Month := ⟨1⟩
def february : Month := ⟨2⟩
def march : Month := ⟨3⟩
def april : Month := ⟨4⟩
def may : Month := ⟨5⟩
def june : Month := ⟨6⟩
def july : Month := ⟨7⟩
def august : Month := ⟨8⟩
def september : Month := ⟨9⟩
def october : Month := ⟨10⟩
def november : Month := ⟨11⟩
def december : Month := ⟨12⟩

/-- `std::chrono::day` ([time.cal.day]): holds an `unsigned char d_`. -/
structure Day where
  d_ : Nat
  deriving Repr, DecidableEq

/-- `day::ok()` ([time.cal.day.members]): `1 <= d_ && d_ <= 31`. -/
def Day.ok (d : Day) : Bool := 1 ≤ d.d_ && d.d_ ≤ 31

/-- `explicit day(unsigned d)` ([time.cal.day.members]/1) for `d ∈ [0, 255]`. -/
def Day.ofNat (n : Nat) : Day := ⟨n⟩

/-- `operator==(const month&, const month&)` ([time.cal.month.nonmembers]):
`unsigned{x} == unsigned{y}`. -/
def Month.eq (x y : Month) : Bool := decide (x.m_ = y.m_)

/-- `operator<=>(const month&, const month&)` ([time.cal.month.nonmembers]):
the order of the held values. -/
def Month.cmp (x y : Month) : Ord := TotalOrder.int.cmp (x.m_ : Int) (y.m_ : Int)

/-- `operator==(const day&, const day&)` ([time.cal.day.nonmembers]). -/
def Day.eq (x y : Day) : Bool := decide (x.d_ = y.d_)

/-- `operator<=>(const day&, const day&)` ([time.cal.day.nonmembers]). -/
def Day.cmp (x y : Day) : Ord := TotalOrder.int.cmp (x.d_ : Int) (y.d_ : Int)

/-- Equality of `month` values is an equivalence. -/
theorem Month.eq_refl (x : Month) : Month.eq x x = true := by simp [Month.eq]
theorem Month.eq_symm {x y : Month} (h : Month.eq x y = true) : Month.eq y x = true := by
  simp only [Month.eq, decide_eq_true_eq] at h ⊢; exact h.symm
theorem Month.eq_trans {x y z : Month} (h1 : Month.eq x y = true) (h2 : Month.eq y z = true) :
    Month.eq x z = true := by
  simp only [Month.eq, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2

/-- Equality of `day` values is an equivalence. -/
theorem Day.eq_refl (x : Day) : Day.eq x x = true := by simp [Day.eq]
theorem Day.eq_symm {x y : Day} (h : Day.eq x y = true) : Day.eq y x = true := by
  simp only [Day.eq, decide_eq_true_eq] at h ⊢; exact h.symm
theorem Day.eq_trans {x y z : Day} (h1 : Day.eq x y = true) (h2 : Day.eq y z = true) :
    Day.eq x z = true := by
  simp only [Day.eq, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2

@[simp] theorem Month.eq_iff_cmp_eq (x y : Month) : Month.eq x y = true ↔ Month.cmp x y = .eq := by
  rw [show Month.cmp x y = TotalOrder.int.cmp (x.m_ : Int) (y.m_ : Int) from rfl]
  simp only [Month.eq, decide_eq_true_eq, TotalOrder.cmp_eq_iff_eq, Int.ofNat_inj]

@[simp] theorem Day.eq_iff_cmp_eq (x y : Day) : Day.eq x y = true ↔ Day.cmp x y = .eq := by
  rw [show Day.cmp x y = TotalOrder.int.cmp (x.d_ : Int) (y.d_ : Int) from rfl]
  simp only [Day.eq, decide_eq_true_eq, TotalOrder.cmp_eq_iff_eq, Int.ofNat_inj]

/-- `std::chrono::last_spec` ([time.cal.last]): the tag `last`. -/
structure LastSpec where
  deriving Repr, DecidableEq, Inhabited

/-- `last` ([time.cal.general]). -/
def last : LastSpec := {}

/-! ## The civil calendar -/

/-- `y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)` with C++ `%` (truncated
remainder, [expr.mul]); it decides whether `y` is a leap year of the civil
calendar ([time.cal.year.members]/9). -/
def isLeapYear (y : Int) : Bool :=
  y.tmod 4 == 0 && (y.tmod 100 != 0 || y.tmod 400 == 0)

/-- The number of days of month `m` (1–12) in year `y`: February has 29 days
in a leap year and 28 otherwise, April, June, September and November have 30,
the rest 31. For `m` outside 1–12 the result is 0. -/
def daysInMonth (y : Int) (m : Nat) : Nat :=
  if m == 2 then if isLeapYear y then 29 else 28
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30
  else if 1 ≤ m && m ≤ 12 then 31 else 0

/-- The number of days of `month_day_last`'s month: for `month_day::ok()`
([time.cal.md.members]/4) February is taken to have 29 days whatever the
year. -/
def daysInMonthLeap (m : Nat) : Nat :=
  if m == 2 then 29 else daysInMonth 2000 m

/-- The count of days since `1970-01-01` of the date `(y, m, d)`, for any
integers (dates outside the normal ranges are extrapolated the same way):
Howard Hinnant's `days_from_civil`. Division and remainder are Euclidean. -/
def toDays (y : Int) (m d : Nat) : Int :=
  let y := if (m : Int) ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let mp := if (m : Int) > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The date `(y, m, d)` of the day `n` days since `1970-01-01`: Howard
Hinnant's `civil_from_days`. -/
def fromDays (n : Int) : Int × Nat × Nat :=
  let z := n + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := if m ≤ 2 then y + 1 else y
  (y, Int.toNat m, Int.toNat d)

/-- The day of the week (Sunday = 0, …, Saturday = 6) of the day `n` days
since `1970-01-01`, a Thursday. Uses Euclidean remainder so the result is
always in `[0, 6]`. -/
def weekdayOfDays (n : Int) : Nat := Int.toNat ((n + 4) % 7)

/-- The day of the week of the date `(y, m, d)`. -/
def weekdayOfDate (y : Int) (m d : Nat) : Nat := weekdayOfDays (toDays y m d)

/-- [time.cal.ymd.members]/… (remarks on `operator sys_days`): a `sys_days`
in the range `[days{-12687428}, days{11248737}]` converted to a
`year_month_day` and back has the same value. -/
def roundTripLow : Int := -12687428
def roundTripHigh : Int := 11248737

/-- The round-trip property stated in the remarks of
`year_month_day::operator sys_days()`. -/
def SysDaysRoundTrip (n : Int) : Prop := toDays (fromDays n).1 (fromDays n).2.1 (fromDays n).2.2 = n

/-- Every day in the stated range round-trips. -/
def SysDaysRoundTripRange : Prop := ∀ n, roundTripLow ≤ n → n ≤ roundTripHigh → SysDaysRoundTrip n

/-! ## `operator<<` and `from_stream` parameters -/

/-- The `std::format` facility ([format]) for one argument type: given a
format string (`STATICALLY-WIDEN<charT>("…")`) and an argument, produce the
output. `os.getloc()` is bound into the function. -/
structure Formatter (α : Type) where
  format : String → α → String

/-- `std::format` with two arguments. -/
structure Formatter2 (α β : Type) where
  format : String → α → β → String

/-- The state of a `basic_istream` that this unit observes: whether
`failbit` is set ([ios bitmask] types, `ios_base::setstate`). -/
structure Istream where
  failbit : Bool := false
  deriving Repr, DecidableEq

/-- What a successful parse produces ([time.parse]): the decoded value and,
if `%Z` / `%z` (or a modified variant) was parsed, the abbreviation and the
offset. -/
structure ParseResult (α : Type) where
  value : α
  tzAbbrev : Option String
  offset : Option Minutes

/-- The parser of [time.parse], left as a parameter: given the format
NTCTS `fmt` and the input, it either decodes a value or fails. -/
structure Parser (α : Type) where
  run : List Char → List Char → Option (ParseResult α)

/-- Assign through a non-null pointer: `*p = v` if `p` is non-null and `v`
present; otherwise leave `*p` unchanged. -/
def assignIfPresent (p : Option α) (v : Option α) : Option α :=
  match p, v with
  | some _, some v => some v
  | _, _ => p

/-- The effects and return of a `from_stream` overload: on success the
object is assigned, and `*abbrev` / `*offset` are assigned if non-null and
parsed; on failure `is.setstate(ios_base::failbit)` is called and the object
is not modified. Returns the stream, the object and the (possibly assigned)
out-parameters. -/
def fromStream (P : Parser α) (is : Istream) (fmt input : List Char) (v : α)
    (tzAbbrev : Option String) (offset : Option Minutes) :
    Istream × α × Option String × Option Minutes :=
  match P.run fmt input with
  | some r => (is, r.value, assignIfPresent tzAbbrev r.tzAbbrev, assignIfPresent offset r.offset)
  | none => ({ failbit := true }, v, tzAbbrev, offset)

@[simp] theorem fromStream_none (P : Parser α) (is : Istream) (fmt input : List Char) (v : α)
    (tzAbbrev : Option String) (offset : Option Minutes) (h : P.run fmt input = none) :
    fromStream P is fmt input v tzAbbrev offset = ({ failbit := true }, v, tzAbbrev, offset) := by
  rw [fromStream, h]

@[simp] theorem fromStream_some (P : Parser α) (is : Istream) (fmt input : List Char) (v : α)
    (tzAbbrev : Option String) (offset : Option Minutes) (r : ParseResult α)
    (h : P.run fmt input = some r) :
    fromStream P is fmt input v tzAbbrev offset =
      (is, r.value, assignIfPresent tzAbbrev r.tzAbbrev, assignIfPresent offset r.offset) := by
  rw [fromStream, h]

/-- On failure the stream has `failbit` set and the object is unmodified. -/
theorem fromStream_fail_keeps (P : Parser α) (is : Istream) (fmt input : List Char) (v : α)
    (tzAbbrev : Option String) (offset : Option Minutes) (h : P.run fmt input = none) :
    (fromStream P is fmt input v tzAbbrev offset).1.failbit = true ∧
      (fromStream P is fmt input v tzAbbrev offset).2.1 = v := by
  simp [h]

/-- On success the stream is unchanged and the object holds the parsed value. -/
theorem fromStream_success_assigns (P : Parser α) (is : Istream) (fmt input : List Char) (v : α)
    (tzAbbrev : Option String) (offset : Option Minutes) (r : ParseResult α)
    (h : P.run fmt input = some r) :
    (fromStream P is fmt input v tzAbbrev offset).1 = is ∧
      (fromStream P is fmt input v tzAbbrev offset).2.1 = r.value := by
  simp [h]

/-- A parsed `%Z` abbreviation is assigned to `*abbrev` when `abbrev` is
non-null. -/
theorem fromStream_abbrev (P : Parser α) (is : Istream) (fmt input : List Char) (v : α)
    (tzAbbrev : Option String) (offset : Option Minutes) (r : ParseResult α) (s : String)
    (h : P.run fmt input = some r) (hr : r.tzAbbrev = some s) (ha : tzAbbrev.isSome) :
    (fromStream P is fmt input v tzAbbrev offset).2.2.1 = some s := by
  simp [h, hr, assignIfPresent]
  cases tzAbbrev with
  | none => simp at ha
  | some a => rfl

/-- A parsed `%z` offset is assigned to `*offset` when `offset` is non-null. -/
theorem fromStream_offset (P : Parser α) (is : Istream) (fmt input : List Char) (v : α)
    (tzAbbrev : Option String) (offset : Option Minutes) (r : ParseResult α) (o : Minutes)
    (h : P.run fmt input = some r) (hr : r.offset = some o) (ha : offset.isSome) :
    (fromStream P is fmt input v tzAbbrev offset).2.2.2 = some o := by
  simp [h, hr, assignIfPresent]
  cases offset with
  | none => simp at ha
  | some a => rfl

/-! ## The `months`-versus-`years` constraint -/

/-- The implicit conversion sequences ([over.ics.rank]) of an argument type
`P` to `months` and to `years`, as ranks (smaller is a better conversion
sequence); `none` when not convertible. -/
structure ICSRanks (P : Type) where
  rank : Period → Option Nat

/-- The `\constraints` paragraph attached to every function of [time.cal]
taking a `const months&` ([time.cal.ym.members]/6, /8, [time.cal.ym.nonmembers],
[time.cal.ymd.members], [time.cal.ymd.nonmembers]): if the argument
is convertible to `years`, its conversion sequence to `years` is worse than
its conversion sequence to `months`. -/
def MonthsConstraint (R : ICSRanks P) : Prop :=
  ∀ ry, R.rank .years = some ry → ∃ rm, R.rank .months = some rm ∧ rm < ry

/-- A type convertible only to `months` satisfies the constraint. -/
theorem monthsConstraint_of_months (R : ICSRanks P) (h : R.rank .years = none) :
    MonthsConstraint R := by
  intro ry hr
  rw [h] at hr
  contradiction

/-- `months` itself satisfies the constraint: it is not convertible to
`years` ([time.duration], no conversion between different periods). -/
def icsOfMonths : ICSRanks Months where
  rank
    | .months => some 0
    | _ => none

theorem icsOfMonths_constraint : MonthsConstraint (P := Months) icsOfMonths :=
  monthsConstraint_of_months (P := Months) icsOfMonths rfl

/-- The conversion sequences of a `years` argument: convertible to `years`,
not to `months` (different `duration` periods, [time.duration]). -/
def icsOfYears : ICSRanks Years where
  rank
    | .years => some 0
    | _ => none

/-- A `years` argument cannot select an overload taking `const months&`: the
`\constraints` paragraph of [time.cal.ym.members]/6 etc. fails for it, so
overload resolution ([over.match]) picks the `years` overload. -/
theorem icsOfYears_not_constraint : ¬ MonthsConstraint (P := Years) icsOfYears := by
  intro h
  obtain ⟨rm, hr, _⟩ := h 0 rfl
  contradiction

/-- An integer in `[1, 12]` converts to a `Nat` in `[1, 12]`. -/
theorem toNat_range_1_12 {z : Int} (h1 : 1 ≤ z) (h2 : z ≤ 12) : 1 ≤ Int.toNat z ∧ Int.toNat z ≤ 12 := by
  have hz : (Int.toNat z : Int) = z := Int.toNat_of_nonneg (by omega)
  constructor
  · have h : (1 : Int) ≤ (Int.toNat z : Int) := by rw [hz]; omega
    exact Int.ofNat_le.mp h
  · have h : (Int.toNat z : Int) ≤ (12 : Int) := by rw [hz]; omega
    exact Int.ofNat_le.mp h

/-- Every month of every year has at least 28 days. -/
theorem daysInMonth_ge_28 (y : Int) {m : Nat} (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    28 ≤ daysInMonth y m := by
  unfold daysInMonth
  by_cases hm2 : m == 2
  · simp only [hm2, ite_true]; cases isLeapYear y <;> simp
  · simp only [hm2, Bool.false_eq_true, ite_false]
    by_cases hm4 : m == 4 || m == 6 || m == 9 || m == 11
    · simp only [hm4, ite_true]; omega
    · simp only [hm4, Bool.false_eq_true, ite_false]
      have hb : (1 ≤ m && m ≤ 12) = true := by simp [h1, h2]
      simp only [hb, ite_true]
      omega

/-- February has 29 days exactly in leap years, 28 otherwise. -/
theorem daysInMonth_feb (y : Int) :
    daysInMonth y 2 = if isLeapYear y then 29 else 28 := by
  unfold daysInMonth; cases isLeapYear y <;> simp

end CppStd.Time.Part03
