import CppStd.Time.Part03.Mwd

/-!
# [time.cal.ym] Class `year_month`
-/

namespace CppStd.Time.Part03

/-- `std::chrono::year_month` ([time.cal.ym.overview]/1): a specific month of
a specific year, with an unspecified day; a field-based time point with a
resolution of `months`. -/
structure YearMonth where
  /-- exposition-only `y_` -/
  y_ : Year
  /-- exposition-only `m_` -/
  m_ : Month
  deriving Repr, DecidableEq

namespace YearMonth

/-- `constexpr year_month(const chrono::year& y, const chrono::month& m)`
([time.cal.ym.members]/1): initializes `y_` with `y` and `m_` with `m`. -/
def ofMk (y : Year) (m : Month) : YearMonth := ⟨y, m⟩

/-- `constexpr chrono::year year() const` ([time.cal.ym.members]/2):
returns `y_`. -/
def year (x : YearMonth) : Year := x.y_

/-- `constexpr chrono::month month() const` ([time.cal.ym.members]/3):
returns `m_`. -/
def month (x : YearMonth) : Month := x.m_

/-- `constexpr bool ok() const` ([time.cal.ym.members]/14):
`y_.ok() && m_.ok()`. -/
def ok (x : YearMonth) : Bool := x.y_.ok && x.m_.ok

theorem ok_iff (x : YearMonth) : ok x = true ↔ x.y_.ok = true ∧ x.m_.ok = true := by
  unfold ok
  by_cases h1 : x.y_.ok = true <;> by_cases h2 : x.m_.ok = true <;> simp [h1, h2]

/-- `constexpr bool operator==(const year_month& x, const year_month& y)`
([time.cal.ym.nonmembers]/1): `x.year() == y.year() && x.month() == y.month()`. -/
def eq (x y : YearMonth) : Bool := Year.eq (year x) (year y) && Month.eq (month x) (month y)

/-- Equality is equality of both members. -/
theorem eq_iff (x y : YearMonth) : eq x y = true ↔ x.y_ = y.y_ ∧ x.m_ = y.m_ := by
  constructor
  · intro h
    simp only [eq, year, month, Year.eq, Month.eq, Bool.and_eq_true] at h
    exact ⟨congrArg Year.mk (of_decide_eq_true h.1), congrArg Month.mk (of_decide_eq_true h.2)⟩
  · intro h
    cases x with
    | mk y1 m1 =>
      cases y with
      | mk y2 m2 =>
        obtain ⟨h1, h2⟩ := h; subst h1; subst h2; simp [eq, Year.eq, Month.eq]

/-- Two `year_month` objects with equal members are equal. -/
theorem ext {x y : YearMonth} (h1 : x.y_ = y.y_) (h2 : x.m_ = y.m_) : x = y := by
  cases x with
  | mk y1 m1 =>
    cases y with
    | mk y2 m2 => subst h1; subst h2; rfl

/-- The number of months since `January` of year 0 of `x`, i.e.
`y * 12 + (m - 1)`: the resolution-`months` time point value of `x`. -/
def totalMonths (x : YearMonth) : Int := x.y_.y_ * 12 + (x.m_.m_ : Int) - 1

theorem totalMonths_ofMk (y : Year) (m : Month) :
    totalMonths (ofMk y m) = y.y_ * 12 + (m.m_ : Int) - 1 := rfl

/-- The `year_month` of a count of months since `January` of year 0: the
quotient on division by 12 is the year, the remainder plus one the month.
The year is stored through the `year` constructor, i.e. truncated if out of
range. -/
def ofTotalMonths (S : Year.Storage) (t : Int) : YearMonth :=
  ⟨Year.ofInt S (t / 12), Month.ofNat (Int.toNat (t % 12 + 1))⟩

/-- The month produced by `ofTotalMonths` is always in `[1, 12]`. -/
theorem ofTotalMonths_month_range (S : Year.Storage) (t : Int) :
    1 ≤ (ofTotalMonths S t).m_.m_ ∧ (ofTotalMonths S t).m_.m_ ≤ 12 := by
  show 1 ≤ Int.toNat (t % 12 + 1) ∧ Int.toNat (t % 12 + 1) ≤ 12
  have h1 : (0 : Int) ≤ t % 12 := Int.emod_nonneg t (by decide)
  have h2 : t % 12 < 12 := Int.emod_lt_of_pos t (by decide)
  exact toNat_range_1_12 (by omega) (by omega)

/-- The value produced for the month is `t % 12 + 1` as an integer. -/
theorem ofTotalMonths_month_int (S : Year.Storage) (t : Int) :
    ((ofTotalMonths S t).m_.m_ : Int) = t % 12 + 1 := by
  show (Int.toNat (t % 12 + 1) : Int) = t % 12 + 1
  have h := @Int.emod_nonneg t 12 (by decide)
  exact Int.toNat_of_nonneg (by omega)

theorem ofTotalMonths_month_ok (S : Year.Storage) (t : Int) :
    Month.ok (ofTotalMonths S t).m_ = true := by
  have h := ofTotalMonths_month_range S t
  show Month.ok (Month.ofNat (Int.toNat (t % 12 + 1))) = true
  simp only [Month.ok, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h.1, h.2⟩

/-- `constexpr year_month operator+(const year_month& ym, const months& dm)`
([time.cal.ym.nonmembers]/3): `ym` shifted by `dm` months. The `\constraints`
paragraph ([time.cal.ym.nonmembers]/4) is the `months`-versus-`years`
constraint of [time.cal.ym.members]/6. -/
def addMonths (S : Year.Storage) (ym : YearMonth) (dm : Months) : YearMonth :=
  ofTotalMonths S (totalMonths ym + dm.count)

/-- `constexpr year_month operator-(const year_month& ym, const months& dm)`
([time.cal.ym.nonmembers]/8): `ym + -dm`. -/
def subMonths (S : Year.Storage) (ym : YearMonth) (dm : Months) : YearMonth :=
  addMonths S ym (-dm)

/-- `constexpr year_month operator+(const year_month& ym, const years& dy)`
([time.cal.ym.nonmembers]/11): `(ym.year() + dy) / ym.month()`. -/
def addYears (S : Year.Storage) (ym : YearMonth) (dy : Years) : YearMonth :=
  ⟨Year.addYears S (year ym) dy, month ym⟩

/-- `constexpr year_month operator-(const year_month& ym, const years& dy)`
([time.cal.ym.nonmembers]/13): `ym + -dy`. -/
def subYears (S : Year.Storage) (ym : YearMonth) (dy : Years) : YearMonth :=
  addYears S ym (-dy)

/-- `constexpr months operator-(const year_month& x, const year_month& y)`
([time.cal.ym.nonmembers]/10):
`x.year() - y.year() + months{static_cast<int>(unsigned{x.month()}) - static_cast<int>(unsigned{y.month()})}`.
The common type of `years` and `months` is `months` (one year is twelve
months, [time.duration]), so the count is `12 * (x.year() - y.year())` plus
the difference of the month numbers. -/
def diff (x y : YearMonth) : Months :=
  ⟨12 * (Year.diff (year x) (year y)).count + ((month x).m_ : Int) - (month y).m_⟩

/-- [time.cal.ym.nonmembers]/5: the returned `z` satisfies `z.ok()` and
`z - ym == dm`, provided the resulting year is representable (a `year_month`
cannot be `ok()` otherwise). -/
theorem addMonths_spec (S : Year.Storage) (ym : YearMonth) (dm : Months)
    (hrep : -32767 ≤ (totalMonths ym + dm.count) / 12 ∧ (totalMonths ym + dm.count) / 12 ≤ 32767) :
    ok (addMonths S ym dm) = true ∧ (diff (addMonths S ym dm) ym) == dm := by
  have hy : Year.ofInt S ((totalMonths ym + dm.count) / 12) =
      Year.mk ((totalMonths ym + dm.count) / 12) := Year.ofInt_inRange _ _ hrep.1 hrep.2
  have hm := ofTotalMonths_month_int S (totalMonths ym + dm.count)
  constructor
  · rw [addMonths, ofTotalMonths, hy]
    show Year.ok (Year.mk ((totalMonths ym + dm.count) / 12)) &&
        Month.ok (Month.ofNat (Int.toNat ((totalMonths ym + dm.count) % 12 + 1))) = true
    rw [Bool.and_eq_true]
    exact ⟨(Year.ok_iff _).mpr ⟨hrep.1, hrep.2⟩, ofTotalMonths_month_ok S (totalMonths ym + dm.count)⟩
  · simp only [beq_iff_eq]
    unfold diff
    simp only [Year.diff]
    rw [addMonths, ofTotalMonths, hy]
    simp only [YearMonth.year, YearMonth.month, totalMonths, Month.ofNat]
    obtain ⟨c⟩ := dm
    rw [Duration.mk.injEq]
    have hm := ofTotalMonths_month_int S (totalMonths ym + c)
    show 12 * ((ym.y_.y_ * 12 + (ym.m_.m_ : Int) - 1 + c) / 12 - ym.y_.y_) +
        (Int.toNat ((ym.y_.y_ * 12 + (ym.m_.m_ : Int) - 1 + c) % 12 + 1) : Int) -
        (ym.m_.m_ : Int) = c
    rw [show (Int.toNat ((ym.y_.y_ * 12 + (ym.m_.m_ : Int) - 1 + c) % 12 + 1) : Int) =
      (ym.y_.y_ * 12 + (ym.m_.m_ : Int) - 1 + c) % 12 + 1 from hm]
    omega

/- [time.cal.ym.nonmembers]/5 (complexity): `addMonths` performs a constant
number of arithmetic operations (two divisions by a constant, a few additions),
independent of the value of `dm`; the `\bigoh{1}` claim itself is not
formalized as a Lean statement (see coverage file). -/

/-- `constexpr year_month& operator+=(const months& dm)` ([time.cal.ym.members]/4, /5, /6):
constraints as in [time.cal.ym.nonmembers]/4; effects `*this = *this + dm`;
returns `*this`. -/
def addAssignMonths (S : Year.Storage) (ym : YearMonth) (dm : Months) : YearMonth :=
  addMonths S ym dm

/-- `constexpr year_month& operator-=(const months& dm)` ([time.cal.ym.members]/7, /8, /9):
effects `*this = *this - dm`; returns `*this`. -/
def subAssignMonths (S : Year.Storage) (ym : YearMonth) (dm : Months) : YearMonth :=
  subMonths S ym dm

/-- `constexpr year_month& operator+=(const years& dy)` ([time.cal.ym.members]/10, /11):
effects `*this = *this + dy`; returns `*this`. -/
def addAssignYears (S : Year.Storage) (ym : YearMonth) (dy : Years) : YearMonth :=
  addYears S ym dy

/-- `constexpr year_month& operator-=(const years& dy)` ([time.cal.ym.members]/12, /13):
effects `*this = *this - dy`; returns `*this`. -/
def subAssignYears (S : Year.Storage) (ym : YearMonth) (dy : Years) : YearMonth :=
  subYears S ym dy

/-- `constexpr strong_ordering operator<=>(const year_month& x, const year_month& y)`
([time.cal.ym.nonmembers]/2): `if (auto c = x.year() <=> y.year(); c != 0) return c;
return x.month() <=> y.month();`. -/
def cmp (x y : YearMonth) : Ord :=
  (Year.cmp (year x) (year y)).then (Month.cmp (month x) (month y))

/-- `year_month` meets the `LessThanComparable` requirements
([time.cal.ym.overview]/1): the lexicographic order of year then month. -/
def swo : SWO YearMonth :=
  TotalOrder.int.lexSWO2 TotalOrder.int (fun x : YearMonth => (x.y_.y_ : Int))
    (fun x : YearMonth => (x.m_.m_ : Int))

theorem cmp_swo (x y : YearMonth) : cmp x y = swo.cmp x y := by
  rw [show cmp x y = TotalOrder.int.lex2 TotalOrder.int (fun x : YearMonth => (x.y_.y_ : Int))
    (fun x : YearMonth => (x.m_.m_ : Int)) x y from rfl, swo]
  exact (TotalOrder.lexSWO2_cmp TotalOrder.int TotalOrder.int _ _ x y).symm

/-- `operator==` and `operator<=>` agree: `x == y` iff `x <=> y` is `equal`. -/
theorem eq_iff_cmp_eq (x y : YearMonth) : eq x y = true ↔ cmp x y = .eq := by
  rw [cmp_swo x y, swo, TotalOrder.lexSWO2_eq]
  simp only [eq, year, month, Year.eq, Month.eq, Bool.and_eq_true]
  constructor
  · intro h
    have h1 : x.y_.y_ = y.y_.y_ := of_decide_eq_true h.1
    have h2 : x.m_.m_ = y.m_.m_ := of_decide_eq_true h.2
    exact ⟨h1, Int.ofNat_inj.mpr h2⟩
  · intro h
    exact ⟨decide_eq_true h.1, decide_eq_true (Int.ofNat_inj.mp h.2)⟩

theorem cmp_refl (x : YearMonth) : cmp x x = .eq := by rw [cmp_swo]; exact SWO.cmp_refl swo x

theorem eq_refl (x : YearMonth) : eq x x = true := by rw [eq_iff_cmp_eq]; exact cmp_refl x

theorem cmp_trans {x y z : YearMonth} (h1 : cmp x y = .lt) (h2 : cmp y z = .lt) :
    cmp x z = .lt := by
  rw [cmp_swo] at h1 h2 ⊢
  exact (SWO.cmp_lt swo).mpr (swo.trans ((SWO.cmp_lt swo).mp h1) ((SWO.cmp_lt swo).mp h2))

/-- Two `year_month` values not ordered by `operator<=>` either way are equal. -/
theorem eq_of_incomp {x y : YearMonth} (h1 : cmp x y ≠ .lt) (h2 : cmp y x ≠ .lt) : x = y := by
  have e : cmp x y = .eq := (cmp_swo x y).trans ((SWO.cmp_eq swo).mpr
    ⟨fun h => h1 ((cmp_swo x y).trans ((SWO.cmp_lt swo).mpr h)),
      fun h => h2 ((cmp_swo y x).trans ((SWO.cmp_lt swo).mpr h))⟩)
  have h := (eq_iff_cmp_eq x y).mpr e
  exact ext (eq_iff x y |>.mp h).1 (eq_iff x y |>.mp h).2

theorem eq_symm {x y : YearMonth} (h : eq x y = true) : eq y x = true := by
  rw [eq_iff_cmp_eq, cmp_swo x y] at h
  rw [eq_iff_cmp_eq, cmp_swo y x]
  exact SWO.cmp_eq_symm swo h

theorem eq_trans {x y z : YearMonth} (h1 : eq x y = true) (h2 : eq y z = true) :
    eq x z = true := by
  simp only [eq, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨Year.eq_trans h1.1 h2.1, Month.eq_trans h1.2 h2.2⟩

/-- `template<class charT, class traits> operator<<(basic_ostream&, const year_month&)`
([time.cal.ym.nonmembers]/14): equivalent to
`os << format(os.getloc(), "{}/{:L}", ym.year(), ym.month())`. -/
def streamOut (F : Formatter2 Year Month) (ym : YearMonth) : String :=
  F.format "{}/{:L}" (year ym) (month ym)

/-- `from_stream(basic_istream&, const charT* fmt, year_month&, ...)` ([time.cal.ym.nonmembers]/15 and /16):
the generic `from_stream` effects for `year_month`. -/
def fromStreamYearMonth (P : Parser YearMonth) := fromStream (α := YearMonth) P

end YearMonth

/- `year_month` is trivially copyable and standard-layout ([time.cal.ym.overview]/2).
Not modeled (see coverage file). -/

/-- `constexpr year_month operator/(const year& y, const month& m)`
([time.cal.operators]): `{y, m}`. -/
def Year.divMonth (y : Year) (m : Month) : YearMonth := ⟨y, m⟩

/-- `constexpr year_month operator/(const year& y, int m)` ([time.cal.operators]):
`y / month(m)`. -/
def Year.divMonthN (y : Year) (m : Nat) : YearMonth := ⟨y, Month.ofNat m⟩

/- [time.cal.ym.overview]/1 and [time.cal.ym.nonmembers]/3, /10, /11: `year_month` is
a time point with a resolution of `months`; adding months and years and
subtracting `year_month` values. -/
#guard ((Year.divMonthN ⟨2019⟩ 12).addMonths Year.storageId ⟨2⟩) == Year.divMonthN ⟨2020⟩ 2
#guard ((Year.divMonthN ⟨2020⟩ 1).addMonths Year.storageId ⟨1⟩) == Year.divMonthN ⟨2020⟩ 2
#guard ((Year.divMonthN ⟨2020⟩ 1).addMonths Year.storageId ⟨-1⟩) == Year.divMonthN ⟨2019⟩ 12
#guard ((Year.divMonthN ⟨2020⟩ 1).addYears Year.storageId ⟨1⟩) == Year.divMonthN ⟨2021⟩ 1
#guard (Year.divMonthN ⟨2020⟩ 3).diff (Year.divMonthN ⟨2019⟩ 12) == ⟨3⟩
#guard ((Year.divMonthN ⟨2020⟩ 3).diff (Year.divMonthN ⟨2020⟩ 5)) == ⟨-2⟩
#guard YearMonth.ok (Year.divMonthN ⟨2020⟩ 3) = true
#guard YearMonth.ok (Year.divMonthN ⟨2020⟩ 13) = false
#guard YearMonth.cmp (Year.divMonthN ⟨2020⟩ 1) (Year.divMonthN ⟨2019⟩ 12) = .gt
#guard YearMonth.cmp (Year.divMonthN ⟨2020⟩ 1) (Year.divMonthN ⟨2020⟩ 2) = .lt

end CppStd.Time.Part03
