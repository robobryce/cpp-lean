import CppStd.Time.Part03.Ym

/-!
# [time.cal.ymd] Class `year_month_day`
-/

namespace CppStd.Time.Part03

/-- A `std::format` facility for three arguments ([format]). -/
structure Formatter3 (α β γ : Type) where
  /-- `format(loc, fmt, a, b, c)` -/
  format : String → α → β → γ → String

/-- `std::chrono::year_month_day_last` ([time.cal.ymdlast]): the last day of a
specific month of a specific year. Only the part needed by the
`year_month_day` constructor from `year_month_day_last` is modeled; the class
itself belongs to another unit. -/
structure YearMonthDayLast where
  /-- exposition-only `y_` -/
  y_ : Year
  /-- exposition-only `m_` -/
  m_ : Month
  /-- exposition-only `d_`: `y / m / last` -/
  d_ : Day
  deriving Repr, DecidableEq

/-- `constexpr year_month_day_last(const chrono::year& y, const chrono::month& m) noexcept`
([time.cal.ymdlast.members]): `d_` is `y / m / last`, i.e. the number of days
of the month. -/
def YearMonthDayLast.ofYm (y : Year) (m : Month) : YearMonthDayLast :=
  ⟨y, m, ⟨daysInMonth y.y_ m.m_⟩⟩

/-- `std::chrono::year_month_day` ([time.cal.ymd.overview]/1): a specific
year, month and day; a field-based time point with a resolution of one day.
Represents a date ([time.cal.ymd.overview]/2). -/
structure YearMonthDay where
  /-- exposition-only `y_` -/
  y_ : Year
  /-- exposition-only `m_` -/
  m_ : Month
  /-- exposition-only `d_` -/
  d_ : Day
  deriving Repr, DecidableEq

namespace YearMonthDay

/-- `constexpr year_month_day(const chrono::year& y, const chrono::month& m, const chrono::day& d)`
([time.cal.ymd.members]/1): initializes `y_` with `y`, `m_` with `m` and
`d_` with `d`. -/
def ofMk (y : Year) (m : Month) (d : Day) : YearMonthDay := ⟨y, m, d⟩

/-- `constexpr year_month_day(const year_month_day_last& ymdl) noexcept`
([time.cal.ymd.members]/2): initializes `y_` with `ymdl.year()`, `m_` with
`ymdl.month()` and `d_` with `ymdl.day()`. -/
def ofYmdl (ymdl : YearMonthDayLast) : YearMonthDay := ⟨ymdl.y_, ymdl.m_, ymdl.d_⟩

/-- `constexpr year_month_day(const sys_days& dp) noexcept`
([time.cal.ymd.members]/3): constructs from the day count `dp.time_since_epoch()`
by the civil-from-days computation; the year is stored through the `year`
constructor (truncated if out of range). -/
def ofSysDays (S : Year.Storage) (dp : SysDays) : YearMonthDay :=
  let r := fromDays dp.count
  ⟨Year.ofInt S r.1, Month.ofNat r.2.1, Day.ofNat r.2.2⟩

/-- `constexpr explicit year_month_day(const local_days& dp) noexcept`
([time.cal.ymd.members]/4): equivalent to constructing from `sys_days` with
the same `time_since_epoch()` (`local_days` has the same epoch as
`sys_days`, [time.clock]). -/
def ofLocalDays (S : Year.Storage) (dp : LocalDays) : YearMonthDay :=
  ofSysDays S ⟨dp.count⟩

theorem ofLocalDays_spec (S : Year.Storage) (dp : LocalDays) :
    ofLocalDays S dp = ofSysDays S ⟨dp.count⟩ := rfl

/-- `constexpr chrono::year year() const noexcept` ([time.cal.ymd.members]/16):
returns `y_`. -/
def year (x : YearMonthDay) : Year := x.y_

/-- `constexpr chrono::month month() const noexcept` ([time.cal.ymd.members]/17):
returns `m_`. -/
def month (x : YearMonthDay) : Month := x.m_

/-- `constexpr chrono::day day() const noexcept` ([time.cal.ymd.members]/18):
returns `d_`. -/
def day (x : YearMonthDay) : Day := x.d_

/-- The `year_month` part of `x`. -/
def ym (x : YearMonthDay) : YearMonth := ⟨x.y_, x.m_⟩

/-- `constexpr bool ok() const noexcept` ([time.cal.ymd.members]/23):
`y_.ok() && m_.ok() && 1d <= d_ <= (y_/m_/last).day()`. The last day of the
month is `daysInMonth y m`. -/
def ok (x : YearMonthDay) : Bool :=
  x.y_.ok && x.m_.ok && (decide (1 ≤ x.d_.d_) && decide (x.d_.d_ ≤ daysInMonth x.y_.y_ x.m_.m_))

theorem ok_iff (x : YearMonthDay) :
    ok x = true ↔
      x.y_.ok = true ∧ x.m_.ok = true ∧ 1 ≤ x.d_.d_ ∧ x.d_.d_ ≤ daysInMonth x.y_.y_ x.m_.m_ := by
  unfold ok
  by_cases h1 : x.y_.ok = true <;> by_cases h2 : x.m_.ok = true <;>
    simp [h1, h2, Bool.and_eq_true, decide_eq_true_eq]

/-- `constexpr bool operator==(const year_month_day& x, const year_month_day& y)`
([time.cal.ymd.nonmembers]/1):
`x.year() == y.year() && x.month() == y.month() && x.day() == y.day()`. -/
def eq (x y : YearMonthDay) : Bool :=
  Year.eq (year x) (year y) && Month.eq (month x) (month y) && Day.eq (day x) (day y)

/-- Two `year_month_day` objects with equal members are equal. -/
theorem ext {x y : YearMonthDay} (h1 : x.y_ = y.y_) (h2 : x.m_ = y.m_) (h3 : x.d_ = y.d_) :
    x = y := by
  cases x with
  | mk y1 m1 d1 =>
    cases y with
    | mk y2 m2 d2 => subst h1; subst h2; subst h3; rfl

/-- `constexpr strong_ordering operator<=>(const year_month_day& x, const year_month_day& y)`
([time.cal.ymd.nonmembers]/2): lexicographic year, then month, then day. -/
def cmp (x y : YearMonthDay) : Ord :=
  (Year.cmp (year x) (year y)).then ((Month.cmp (month x) (month y)).then (Day.cmp (day x) (day y)))

/-- `year_month_day` meets the `LessThanComparable` requirements
([time.cal.ymd.overview]/1): the lexicographic order of year, month and day. -/
def swo : SWO YearMonthDay :=
  TotalOrder.int.lexSWO3 TotalOrder.int TotalOrder.int (fun x : YearMonthDay => (x.y_.y_ : Int))
    (fun x : YearMonthDay => (x.m_.m_ : Int)) (fun x : YearMonthDay => (x.d_.d_ : Int))

theorem cmp_swo (x y : YearMonthDay) : cmp x y = swo.cmp x y := by
  have e : cmp x y = TotalOrder.int.lex3 TotalOrder.int TotalOrder.int
      (fun x : YearMonthDay => (x.y_.y_ : Int)) (fun x : YearMonthDay => (x.m_.m_ : Int))
      (fun x : YearMonthDay => (x.d_.d_ : Int)) x y := by
    simp [cmp, TotalOrder.lex3, Ord.then_assoc, Year.cmp, Month.cmp, Day.cmp, year, month, day]
  rw [e, swo]
  exact (TotalOrder.lexSWO3_cmp TotalOrder.int TotalOrder.int TotalOrder.int _ _ _ x y).symm

/-- `operator==` and `operator<=>` agree: `x == y` iff `x <=> y` is `equal`. -/
theorem eq_iff_cmp_eq (x y : YearMonthDay) : eq x y = true ↔ cmp x y = .eq := by
  rw [cmp_swo x y, swo, TotalOrder.lexSWO3_eq]
  simp only [eq, year, month, day, Year.eq, Month.eq, Day.eq, Bool.and_eq_true]
  constructor
  · intro h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨of_decide_eq_true h1, Int.ofNat_inj.mpr (of_decide_eq_true h2),
      Int.ofNat_inj.mpr (of_decide_eq_true h3)⟩
  · intro h
    exact ⟨⟨decide_eq_true h.1, decide_eq_true (Int.ofNat_inj.mp h.2.1)⟩,
      decide_eq_true (Int.ofNat_inj.mp h.2.2)⟩

/-- Equality is equality of the three members. -/
theorem eq_iff (x y : YearMonthDay) : eq x y = true ↔ x.y_ = y.y_ ∧ x.m_ = y.m_ ∧ x.d_ = y.d_ := by
  constructor
  · intro h
    simp only [eq, year, month, day, Year.eq, Month.eq, Day.eq, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨congrArg Year.mk (of_decide_eq_true h1), congrArg Month.mk (of_decide_eq_true h2),
      congrArg Day.mk (of_decide_eq_true h3)⟩
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    cases x with
    | mk y1 m1 d1 =>
      cases y with
      | mk y2 m2 d2 =>
        subst h1; subst h2; subst h3
        simp only [eq, year, month, day, Year.eq_refl, Month.eq_refl, Day.eq_refl, Bool.and_true]

theorem cmp_refl (x : YearMonthDay) : cmp x x = .eq := by rw [cmp_swo]; exact SWO.cmp_refl swo x

theorem eq_refl (x : YearMonthDay) : eq x x = true := by rw [eq_iff_cmp_eq]; exact cmp_refl x

theorem cmp_trans {x y z : YearMonthDay} (h1 : cmp x y = .lt) (h2 : cmp y z = .lt) :
    cmp x z = .lt := by
  rw [cmp_swo] at h1 h2 ⊢
  exact (SWO.cmp_lt swo).mpr (swo.trans ((SWO.cmp_lt swo).mp h1) ((SWO.cmp_lt swo).mp h2))

/-- Two `year_month_day` values not ordered by `operator<=>` either way are equal. -/
theorem eq_of_incomp {x y : YearMonthDay} (h1 : cmp x y ≠ .lt) (h2 : cmp y x ≠ .lt) : x = y := by
  have e : cmp x y = .eq := (cmp_swo x y).trans ((SWO.cmp_eq swo).mpr
    ⟨fun h => h1 ((cmp_swo x y).trans ((SWO.cmp_lt swo).mpr h)),
      fun h => h2 ((cmp_swo y x).trans ((SWO.cmp_lt swo).mpr h))⟩)
  have h := (eq_iff_cmp_eq x y).mpr e
  obtain ⟨h1, h2, h3⟩ := (eq_iff x y).mp h
  exact ext h1 h2 h3

theorem eq_symm {x y : YearMonthDay} (h : eq x y = true) : eq y x = true := by
  rw [eq_iff_cmp_eq, cmp_swo x y] at h
  rw [eq_iff_cmp_eq, cmp_swo y x]
  exact SWO.cmp_eq_symm swo h

theorem eq_trans {x y z : YearMonthDay} (h1 : eq x y = true) (h2 : eq y z = true) :
    eq x z = true := by
  simp only [eq, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨Year.eq_trans h1.1.1 h2.1.1, Month.eq_trans h1.1.2 h2.1.2⟩, Day.eq_trans h1.2 h2.2⟩

/-- `constexpr year_month_day operator+(const year_month_day& ymd, const months& dm)`
([time.cal.ymd.nonmembers]/3): `(ymd.year() / ymd.month() + dm) / ymd.day()`.
The `\constraints` paragraph ([time.cal.ymd.nonmembers]/3) is the
`months`-versus-`years` constraint of [time.cal.ym.nonmembers]/4. -/
def addMonths (S : Year.Storage) (x : YearMonthDay) (dm : Months) : YearMonthDay :=
  let ym' := YearMonth.addMonths S (ym x) dm
  ⟨ym'.y_, ym'.m_, x.d_⟩

/-- `constexpr year_month_day operator+(const months& dm, const year_month_day& ymd)`
([time.cal.ymd.nonmembers]/6, /7): `ymd + dm`. -/
def addMonthsComm (S : Year.Storage) (dm : Months) (x : YearMonthDay) : YearMonthDay :=
  addMonths S x dm

/-- `constexpr year_month_day operator-(const year_month_day& ymd, const months& dm)`
([time.cal.ymd.nonmembers]/8, /9): `ymd + -dm`. -/
def subMonths (S : Year.Storage) (x : YearMonthDay) (dm : Months) : YearMonthDay :=
  addMonths S x (-dm)

/-- `constexpr year_month_day operator+(const year_month_day& ymd, const years& dy)`
([time.cal.ymd.nonmembers]/10): `(ymd.year() + dy) / ymd.month() / ymd.day()`. -/
def addYears (S : Year.Storage) (x : YearMonthDay) (dy : Years) : YearMonthDay :=
  ⟨Year.addYears S (year x) dy, month x, day x⟩

/-- [time.cal.ymd.nonmembers]/11 (note): if `ymd.month()` is February and
`ymd.day()` is not in `[1d, 28d]` (i.e. is 29th), `ok()` returns `false` for
the result of `ymd + dy` whenever the resulting year is not a leap year
(and is representable). -/
theorem addYears_feb29_not_leap (S : Year.Storage) (y : Year) (dy : Years)
    (hnl : isLeapYear (y.y_ + dy.count) = false) (hrep : -32767 ≤ y.y_ + dy.count ∧ y.y_ + dy.count ≤ 32767) :
    ok (addYears S ⟨y, february, ⟨29⟩⟩ dy) = false := by
  have hy : Year.addYears S y dy = Year.mk (y.y_ + dy.count) := Year.ofInt_inRange _ _ hrep.1 hrep.2
  rw [addYears]
  show YearMonthDay.ok ⟨Year.addYears S y dy, february, ⟨29⟩⟩ = false
  rw [hy]
  show (Year.ok (Year.mk (y.y_ + dy.count)) && Month.ok february &&
      (decide (1 ≤ (29 : Nat)) && decide ((29 : Nat) ≤ daysInMonth (y.y_ + dy.count) 2)) : Bool) = false
  rw [(Year.ok_iff _).mpr ⟨hrep.1, hrep.2⟩]
  simp only [Month.ok, Bool.true_and]
  rw [daysInMonth_feb, hnl]
  simp only [Bool.false_eq_true, ite_false]
  decide

/-- `constexpr year_month_day operator+(const years& dy, const year_month_day& ymd)`
([time.cal.ymd.nonmembers]/12): `ymd + dy`. -/
def addYearsComm (S : Year.Storage) (dy : Years) (x : YearMonthDay) : YearMonthDay :=
  addYears S x dy

/-- `constexpr year_month_day operator-(const year_month_day& ymd, const years& dy)`
([time.cal.ymd.nonmembers]/13): `ymd + -dy`. -/
def subYears (S : Year.Storage) (x : YearMonthDay) (dy : Years) : YearMonthDay :=
  addYears S x (-dy)

/-- `constexpr year_month_day& operator+=(const months& m)` ([time.cal.ymd.members]/5, /6, /7, /8):
effects `*this = *this + m`; returns `*this`. -/
def addAssignMonths (S : Year.Storage) (x : YearMonthDay) (dm : Months) : YearMonthDay :=
  addMonths S x dm

/-- `constexpr year_month_day& operator-=(const months& m)` ([time.cal.ymd.members]/9, /10, /11):
effects `*this = *this - m`; returns `*this`. -/
def subAssignMonths (S : Year.Storage) (x : YearMonthDay) (dm : Months) : YearMonthDay :=
  subMonths S x dm

/-- `constexpr year_month_day& operator+=(const years& y)` ([time.cal.ymd.members]/12, /13):
effects `*this = *this + y`; returns `*this`. -/
def addAssignYears (S : Year.Storage) (x : YearMonthDay) (dy : Years) : YearMonthDay :=
  addYears S x dy

/-- `constexpr year_month_day& operator-=(const years& y)` ([time.cal.ymd.members]/14, /15):
effects `*this = *this - y`; returns `*this`. -/
def subAssignYears (S : Year.Storage) (x : YearMonthDay) (dy : Years) : YearMonthDay :=
  subYears S x dy

/-- [time.cal.ymd.nonmembers]/5 (note): if `ymd.day()` is in `[1d, 28d]`, the
result of `ymd + dm` is `ok()`, provided the resulting year is representable
(a `year_month_day` cannot be `ok()` with an unrepresentable year). -/
theorem addMonths_ok_of_day_28 (S : Year.Storage) (x : YearMonthDay) (dm : Months)
    (hd1 : 1 ≤ x.d_.d_) (hd28 : x.d_.d_ ≤ 28)
    (hrep : -32767 ≤ (YearMonth.totalMonths (ym x) + dm.count) / 12 ∧
      (YearMonth.totalMonths (ym x) + dm.count) / 12 ≤ 32767) :
    ok (addMonths S x dm) = true := by
  have hrep' := (YearMonth.addMonths_spec S (ym x) dm hrep).1
  rw [YearMonth.ok_iff] at hrep'
  have hm := YearMonth.ofTotalMonths_month_range S (YearMonth.totalMonths (ym x) + dm.count)
  have hge := daysInMonth_ge_28 (YearMonth.addMonths S (ym x) dm).y_.y_
    (m := (YearMonth.addMonths S (ym x) dm).m_.m_) hm.1 hm.2
  have hmo : Month.ok (YearMonth.addMonths S (ym x) dm).m_ = true := by
    rw [Month.ok, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨hm.1, hm.2⟩
  show Year.ok (YearMonth.addMonths S (ym x) dm).y_ &&
      Month.ok (YearMonth.addMonths S (ym x) dm).m_ &&
      (decide (1 ≤ x.d_.d_) && decide (x.d_.d_ ≤ daysInMonth (YearMonth.addMonths S (ym x) dm).y_.y_
        (YearMonth.addMonths S (ym x) dm).m_.m_)) = true
  rw [hrep'.1, hmo]
  simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hd1, Nat.le_trans hd28 hge⟩

/-- `constexpr operator sys_days() const noexcept` ([time.cal.ymd.members]/19):
if `ok()`, a `sys_days` holding the count of days from the epoch (negative
before it); otherwise, if `y_.ok() && m_.ok()`,
`sys_days{y_/m_/1d} + (d_ - 1d)`; otherwise unspecified. The unspecified value
is a parameter of the model. -/
def toSysDays (unspec : YearMonthDay → Int) (x : YearMonthDay) : SysDays :=
  if ok x then ⟨toDays x.y_.y_ x.m_.m_ x.d_.d_⟩
  else if x.y_.ok && x.m_.ok then ⟨toDays x.y_.y_ x.m_.m_ 1 + (x.d_.d_ : Int) - 1⟩
  else ⟨unspec x⟩

theorem toSysDays_ok (unspec : YearMonthDay → Int) (x : YearMonthDay) (h : ok x = true) :
    toSysDays unspec x = ⟨toDays x.y_.y_ x.m_.m_ x.d_.d_⟩ := by
  simp [toSysDays, h]

theorem toSysDays_ym_ok (unspec : YearMonthDay → Int) (x : YearMonthDay) (h : ¬ ok x = true)
    (h2 : x.y_.ok = true) (h3 : x.m_.ok = true) :
    toSysDays unspec x = ⟨toDays x.y_.y_ x.m_.m_ 1 + (x.d_.d_ : Int) - 1⟩ := by
  unfold toSysDays
  rw [ite_eq_right h, ite_eq_left (show (x.y_.ok && x.m_.ok : Bool) = true by simp [h2, h3])]

theorem toSysDays_unspec (unspec : YearMonthDay → Int) (x : YearMonthDay) (h : ¬ ok x = true)
    (h2 : ¬ (x.y_.ok && x.m_.ok) = true) : toSysDays unspec x = ⟨unspec x⟩ := by
  unfold toSysDays
  rw [ite_eq_right h, ite_eq_right h2]

/-- `constexpr explicit operator local_days() const noexcept`
([time.cal.ymd.members]/22): `local_days{sys_days{*this}.time_since_epoch()}`. -/
def toLocalDays (unspec : YearMonthDay → Int) (x : YearMonthDay) : LocalDays :=
  ⟨(toSysDays unspec x).count⟩

theorem toLocalDays_spec (unspec : YearMonthDay → Int) (x : YearMonthDay) :
    toLocalDays unspec x = ⟨(toSysDays unspec x).count⟩ := rfl

/- [time.cal.ymd.members]/20 (remarks): the round-trip property of
`sys_days` values in `[days{-12687428}, days{11248737}]` is stated in
`Prelim.lean` as `SysDaysRoundTripRange`. It is a property of the
`fromDays`/`toDays` algorithms rather than of the class, and is not proved
here (see coverage file); sample points are checked below. -/

/-- [time.cal.ymd.members]/20 (remarks), as a theorem about the class: a
`sys_days` whose count round-trips through the civil algorithms, whose
civil date is valid and whose year is representable converts to the same
`sys_days`. The hypotheses are properties of the `fromDays` algorithm. -/
theorem roundTrip_ofSysDays (S : Year.Storage) (n : Int) (hrt : SysDaysRoundTrip n)
    (hy : -32767 ≤ (fromDays n).1 ∧ (fromDays n).1 ≤ 32767)
    (hvalid : 1 ≤ (fromDays n).2.1 ∧ (fromDays n).2.1 ≤ 12 ∧ 1 ≤ (fromDays n).2.2 ∧
      (fromDays n).2.2 ≤ daysInMonth (fromDays n).1 (fromDays n).2.1)
    (unspec : YearMonthDay → Int) :
    YearMonthDay.toSysDays unspec (ofSysDays S ⟨n⟩) = ⟨n⟩ := by
  have hy' : Year.ofInt S (fromDays n).1 = Year.mk (fromDays n).1 := Year.ofInt_inRange _ _ hy.1 hy.2
  have hok : ok (ofSysDays S ⟨n⟩) = true := by
    rw [ofSysDays, hy']
    show Year.ok (Year.mk (fromDays n).1) && Month.ok (Month.ofNat (fromDays n).2.1) &&
      (decide (1 ≤ (fromDays n).2.2) && decide ((fromDays n).2.2 ≤ daysInMonth (fromDays n).1 (fromDays n).2.1)) = true
    rw [show Year.ok (Year.mk (fromDays n).1) = true from (Year.ok_iff _).mpr ⟨hy.1, hy.2⟩,
      show Month.ok (Month.ofNat (fromDays n).2.1) = true by
        simp only [Month.ok, Bool.and_eq_true, Month.ofNat]
        exact ⟨decide_eq_true hvalid.1, decide_eq_true hvalid.2.1⟩]
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [toSysDays_ok _ _ hok]
  show SysDays.mk (toDays (Year.ofInt S (fromDays n).1).y_ (Month.ofNat (fromDays n).2.1).m_
    (Day.ofNat (fromDays n).2.2).d_) = SysDays.mk n
  have e : (Year.ofInt S (fromDays n).1).y_ = (fromDays n).1 := congrArg (fun t : Year => t.y_) hy'
  rw [e]
  exact congrArg SysDays.mk hrt

/-- `template<class charT, class traits> operator<<(basic_ostream&, const year_month_day&)`
([time.cal.ymd.nonmembers]/14): equivalent to
`os << format(os.getloc(), "{}/{}/{:L}", ymd.year(), ymd.month(), ymd.day())`. -/
def streamOut (F : Formatter3 Year Month Day) (x : YearMonthDay) : String :=
  F.format "{}/{}/{:L}" (year x) (month x) (day x)

/-- `from_stream(basic_istream&, const charT* fmt, year_month_day&, ...)` ([time.cal.ymd.nonmembers]/15 and /16):
the generic `from_stream` effects for `year_month_day`. -/
def fromStreamYearMonthDay (P : Parser YearMonthDay) := fromStream (α := YearMonthDay) P

end YearMonthDay

/- `year_month_day` is trivially copyable and standard-layout
([time.cal.ymd.overview]/3). Not modeled (see coverage file). -/

/-- `constexpr year_month_day operator/(const year_month& ym, const day& d)`
([time.cal.operators]): `{ym.year(), ym.month(), d}`. -/
def YearMonth.divDay (ym : YearMonth) (d : Day) : YearMonthDay := ⟨ym.y_, ym.m_, d⟩

/-- `constexpr year_month_day operator/(const year_month& ym, int d)`
([time.cal.operators]): `ym / day(d)`. -/
def YearMonth.divDayN (ym : YearMonth) (d : Nat) : YearMonthDay := ⟨ym.y_, ym.m_, ⟨d⟩⟩

/-- `constexpr year_month_day operator/(const year& y, const month_day& md)`
([time.cal.operators]): `y / md.month() / md.day()`. -/
def Year.divMonthDay (y : Year) (md : MonthDay) : YearMonthDay :=
  YearMonth.divDay (y.divMonth md.month) md.day

/-- `constexpr year_month_day operator/(int y, const month_day& md)`
([time.cal.operators]): `year(y) / md`. -/
def Year.divMonthDayN (y : Nat) (md : MonthDay) : YearMonthDay :=
  Year.divMonthDay ⟨(y : Int)⟩ md

/-- `constexpr year_month_day operator/(const month_day& md, const year& y)`
([time.cal.operators]): `y / md`. -/
def MonthDay.divYear (md : MonthDay) (y : Year) : YearMonthDay := Year.divMonthDay y md

/-- `constexpr year_month_day operator/(const month_day& md, int y)`
([time.cal.operators]): `year(y) / md`. -/
def MonthDay.divYearN (md : MonthDay) (y : Nat) : YearMonthDay := Year.divMonthDayN y md

/-- `constexpr year_month_day_last operator/(const year_month& ym, last_spec)`
([time.cal.operators]): `{ym.year(), month_day_last{ym.month()}}`, i.e. the
last day of the month. -/
def YearMonth.divLast (ym : YearMonth) : YearMonthDayLast := YearMonthDayLast.ofYm ym.y_ ym.m_

/-- `constexpr year_month_day_last operator/(const year& y, const month_day_last& mdl)`
([time.cal.operators]): `{y, mdl}`. -/
def Year.divMdl (y : Year) (mdl : MonthDayLast) : YearMonthDayLast :=
  YearMonthDayLast.ofYm y mdl.m_

/- `year_month_day{sys_days{2017y/January/0}} == 2016y/December/31`, etc.
([time.cal.ymd.members]/21 example), evaluated with the actual algorithms. -/
#guard YearMonthDay.ofSysDays Year.storageId ⟨toDays 2017 1 0⟩ ==
  Year.divMonthDayN 2016 (Month.divDayN december 31)
#guard YearMonthDay.ofSysDays Year.storageId ⟨toDays 2017 1 31⟩ ==
  Year.divMonthDayN 2017 (Month.divDayN january 31)
#guard YearMonthDay.ofSysDays Year.storageId ⟨toDays 2017 1 32⟩ ==
  Year.divMonthDayN 2017 (Month.divDayN february 1)
#guard YearMonthDay.ofSysDays Year.storageId ⟨0⟩ == Year.divMonthDayN 1970 (Month.divDayN january 1)

/- `toDays`/`fromDays` sanity: the round trip on sample points. -/
example : SysDaysRoundTrip 0 := by unfold SysDaysRoundTrip; decide
example : SysDaysRoundTrip (-12687428) := by unfold SysDaysRoundTrip; decide
example : SysDaysRoundTrip 11248737 := by unfold SysDaysRoundTrip; decide
example : SysDaysRoundTrip 19000 := by unfold SysDaysRoundTrip; decide

/- `ok()` for the last day of a leap-year February and not for February 30th. -/
#guard YearMonthDay.ok (Year.divMonthDayN 2020 (Month.divDayN february 29)) = true
#guard YearMonthDay.ok (Year.divMonthDayN 2019 (Month.divDayN february 29)) = false
#guard YearMonthDay.ok (Year.divMonthDayN 2020 (Month.divDayN february 30)) = false
#guard YearMonthDay.ok (Year.divMonthDayN 2020 (Month.divDayN february 0)) = false

/- Adding months keeps the day; January 31st + one month is February 31st (not ok). -/
#guard (Year.divMonthDayN 2020 (Month.divDayN january 31)).addMonths Year.storageId ⟨1⟩ ==
  Year.divMonthDayN 2020 (Month.divDayN february 31)
#guard YearMonthDay.ok ((Year.divMonthDayN 2020 (Month.divDayN february 31))) = false
#guard (Year.divMonthDayN 2020 (Month.divDayN january 15)).addMonths Year.storageId ⟨-1⟩ ==
  Year.divMonthDayN 2019 (Month.divDayN december 15)
#guard (Year.divMonthDayN 2020 (Month.divDayN february 29)).addYears Year.storageId ⟨1⟩ ==
  Year.divMonthDayN 2021 (Month.divDayN february 29)
#guard (Year.divMonthDayN 2020 (Month.divDayN february 29)).subYears Year.storageId ⟨4⟩ ==
  Year.divMonthDayN 2016 (Month.divDayN february 29)

/- `operator<=>` and `operator==`. -/
#guard YearMonthDay.cmp (Year.divMonthDayN 2020 (Month.divDayN january 31))
  (Year.divMonthDayN 2020 (Month.divDayN february 1)) = .lt
#guard YearMonthDay.cmp (Year.divMonthDayN 2020 (Month.divDayN january 31))
  (Year.divMonthDayN 2019 (Month.divDayN december 31)) = .gt
#guard YearMonthDay.eq (Year.divMonthDayN 2020 (Month.divDayN january 31))
  (Year.divMonthDayN 2020 (Month.divDayN january 31)) = true

/- `operator sys_days` for an `ok()` value: 1970-01-01 is the epoch; a date
before the epoch has a negative count; the `!ok() && y.ok() && m.ok()` case. -/
#guard YearMonthDay.toSysDays (fun _ => 0) (Year.divMonthDayN 1970 (Month.divDayN january 1)) == ⟨0⟩
#guard YearMonthDay.toSysDays (fun _ => 0) (Year.divMonthDayN 1969 (Month.divDayN december 31)) == ⟨-1⟩
#guard YearMonthDay.toSysDays (fun _ => 0)
    (Year.divMonthDayN 2020 (Month.divDayN february 30)) ==
    SysDays.mk ((YearMonthDay.toSysDays (fun _ => 0) (Year.divMonthDayN 2020 (Month.divDayN february 1))).count + 29)
#guard YearMonthDay.toLocalDays (fun _ => 0) (Year.divMonthDayN 1970 (Month.divDayN january 1)) == ⟨0⟩

/- The `year_month_day_last` constructor: February 2020 has 29 days. -/
#guard ((Year.divMonthDayN 2020 (Month.divDayN february 29)).ym.divLast).d_ == ⟨29⟩
#guard YearMonthDay.ofYmdl ((Year.divMonthDayN 2019 (Month.divDayN february 28)).ym.divLast) ==
  Year.divMonthDayN 2019 (Month.divDayN february 28)

end CppStd.Time.Part03
