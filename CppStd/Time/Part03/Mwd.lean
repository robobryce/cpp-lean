import CppStd.Time.Part03.Md

/-!
# [time.cal.mwd] Class `month_weekday` and [time.cal.mwdlast] Class `month_weekday_last`
-/

namespace CppStd.Time.Part03

/-- `std::chrono::month_weekday` ([time.cal.mwd.overview]/1): the n-th
weekday of a month, of an as yet unspecified year; stores a `month` and a
`weekday_indexed`. -/
structure MonthWeekday where
  /-- exposition-only `m_` -/
  m_ : Month
  /-- exposition-only `wdi_` -/
  wdi_ : WeekdayIndexed
  deriving Repr, DecidableEq

namespace MonthWeekday

/-- `constexpr month_weekday(const chrono::month& m, const chrono::weekday_indexed& wdi)`
([time.cal.mwd.members]/1): initializes `m_` with `m` and `wdi_` with `wdi`. -/
def ofMk (m : Month) (wdi : WeekdayIndexed) : MonthWeekday := ⟨m, wdi⟩

/-- `constexpr chrono::month month() const` ([time.cal.mwd.members]/2):
returns `m_`. -/
def month (x : MonthWeekday) : Month := x.m_

/-- `constexpr chrono::weekday_indexed weekday_indexed() const`
([time.cal.mwd.members]/3): returns `wdi_`. -/
def weekdayIndexed (x : MonthWeekday) : WeekdayIndexed := x.wdi_

/-- `constexpr bool ok() const` ([time.cal.mwd.members]/4):
`m_.ok() && wdi_.ok()`. -/
def ok (x : MonthWeekday) : Bool := x.m_.ok && x.wdi_.ok

theorem ok_iff (x : MonthWeekday) : ok x = true ↔ x.m_.ok = true ∧ x.wdi_.ok = true := by
  unfold ok
  by_cases h1 : x.m_.ok = true <;> by_cases h2 : x.wdi_.ok = true <;> simp [h1, h2]

/-- `constexpr bool operator==(const month_weekday& x, const month_weekday& y)`
([time.cal.mwd.nonmembers]/1):
`x.month() == y.month() && x.weekday_indexed() == y.weekday_indexed()`. -/
def eq (x y : MonthWeekday) : Bool :=
  Month.eq (month x) (month y) && WeekdayIndexed.eq (weekdayIndexed x) (weekdayIndexed y)

/-- `month_weekday` meets the `EqualityComparable` requirements: `operator==`
is reflexive, symmetric and transitive. -/
theorem eq_refl (x : MonthWeekday) : eq x x = true := by
  simp only [eq, Bool.and_eq_true]; exact ⟨Month.eq_refl _, WeekdayIndexed.eq_refl _⟩

theorem eq_symm {x y : MonthWeekday} (h : eq x y = true) : eq y x = true := by
  simp only [eq, Bool.and_eq_true] at h ⊢
  exact ⟨Month.eq_symm h.1, WeekdayIndexed.eq_symm h.2⟩

theorem eq_trans {x y z : MonthWeekday} (h1 : eq x y = true) (h2 : eq y z = true) :
    eq x z = true := by
  simp only [eq, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨Month.eq_trans h1.1 h2.1, WeekdayIndexed.eq_trans h1.2 h2.2⟩

/-- Equality is equality of both members. -/
theorem eq_iff (x y : MonthWeekday) : eq x y = true ↔ x.m_ = y.m_ ∧ x.wdi_ = y.wdi_ := by
  constructor
  · intro h
    simp only [eq, Bool.and_eq_true] at h
    rw [WeekdayIndexed.eq_iff] at h
    have h1 : x.m_.m_ = y.m_.m_ := of_decide_eq_true h.1
    exact ⟨congrArg Month.mk h1, WeekdayIndexed.ext h.2.1 h.2.2⟩
  · intro h
    cases x with
    | mk m wdi =>
      cases y with
      | mk m' wdi' =>
        obtain ⟨h1, h2⟩ := h; subst h1; subst h2; exact eq_refl _

/-- `template<class charT, class traits> operator<<(basic_ostream&, const month_weekday&)`
([time.cal.mwd.nonmembers]/2): equivalent to
`os << format(os.getloc(), "{:L}/{:L}", mwd.month(), mwd.weekday_indexed())`. -/
def streamOut (F : Formatter2 Month WeekdayIndexed) (mwd : MonthWeekday) : String :=
  F.format "{:L}/{:L}" (month mwd) (weekdayIndexed mwd)

end MonthWeekday

/- `month_weekday` is trivially copyable and standard-layout ([time.cal.mwd.overview]/3).
Not modeled (see coverage file). -/

/-- `constexpr month_weekday operator/(const month& m, const weekday_indexed& wdi)`
([time.cal.operators]): `{m, wdi}`. -/
def Month.divWdi (m : Month) (wdi : WeekdayIndexed) : MonthWeekday := ⟨m, wdi⟩

/- [time.cal.mwd.overview]/2 (example): `mwd = February/Tuesday[3]` is the third
Tuesday of February of an as yet unspecified year. -/
#guard (february.divWdi (Weekday.index WeekdayIndexed.storageId Weekday.tuesday 3)).month == february
#guard (february.divWdi (Weekday.index WeekdayIndexed.storageId Weekday.tuesday 3)).weekdayIndexed ==
  Weekday.index WeekdayIndexed.storageId Weekday.tuesday 3
#guard MonthWeekday.ok (february.divWdi (Weekday.index WeekdayIndexed.storageId Weekday.tuesday 3)) = true
#guard MonthWeekday.ok (february.divWdi (Weekday.index WeekdayIndexed.storageId Weekday.tuesday 6)) = false

/-! ## [time.cal.mwdlast] Class `month_weekday_last` -/

/-- `std::chrono::month_weekday_last` ([time.cal.mwdlast.overview]/1): the
last weekday of a month, of an as yet unspecified year; stores a `month` and
a `weekday_last`. -/
structure MonthWeekdayLast where
  /-- exposition-only `m_` -/
  m_ : Month
  /-- exposition-only `wdl_` -/
  wdl_ : WeekdayLast
  deriving Repr, DecidableEq

namespace MonthWeekdayLast

/-- `constexpr month_weekday_last(const chrono::month& m, const chrono::weekday_last& wdl)`
([time.cal.mwdlast.members]/1): initializes `m_` with `m` and `wdl_` with `wdl`. -/
def ofMk (m : Month) (wdl : WeekdayLast) : MonthWeekdayLast := ⟨m, wdl⟩

/-- `constexpr chrono::month month() const` ([time.cal.mwdlast.members]/2):
returns `m_`. -/
def month (x : MonthWeekdayLast) : Month := x.m_

/-- `constexpr chrono::weekday_last weekday_last() const`
([time.cal.mwdlast.members]/3): returns `wdl_`. -/
def weekdayLast (x : MonthWeekdayLast) : WeekdayLast := x.wdl_

/-- `constexpr bool ok() const` ([time.cal.mwdlast.members]/4):
`m_.ok() && wdl_.ok()`. -/
def ok (x : MonthWeekdayLast) : Bool := x.m_.ok && x.wdl_.ok

theorem ok_iff (x : MonthWeekdayLast) : ok x = true ↔ x.m_.ok = true ∧ x.wdl_.ok = true := by
  unfold ok
  by_cases h1 : x.m_.ok = true <;> by_cases h2 : x.wdl_.ok = true <;> simp [h1, h2]

/-- `constexpr bool operator==(const month_weekday_last& x, const month_weekday_last& y)`
([time.cal.mwdlast.nonmembers]/1):
`x.month() == y.month() && x.weekday_last() == y.weekday_last()`. -/
def eq (x y : MonthWeekdayLast) : Bool :=
  Month.eq (month x) (month y) && WeekdayLast.eq (weekdayLast x) (weekdayLast y)

/-- `month_weekday_last` meets the `EqualityComparable` requirements. -/
theorem eq_refl (x : MonthWeekdayLast) : eq x x = true := by
  simp only [eq, Bool.and_eq_true]; exact ⟨Month.eq_refl _, WeekdayLast.eq_refl _⟩

theorem eq_symm {x y : MonthWeekdayLast} (h : eq x y = true) : eq y x = true := by
  simp only [eq, Bool.and_eq_true] at h ⊢
  exact ⟨Month.eq_symm h.1, WeekdayLast.eq_symm h.2⟩

theorem eq_trans {x y z : MonthWeekdayLast} (h1 : eq x y = true) (h2 : eq y z = true) :
    eq x z = true := by
  simp only [eq, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨Month.eq_trans h1.1 h2.1, WeekdayLast.eq_trans h1.2 h2.2⟩

/-- Equality is equality of both members. -/
theorem eq_iff (x y : MonthWeekdayLast) : eq x y = true ↔ x.m_ = y.m_ ∧ x.wdl_ = y.wdl_ := by
  constructor
  · intro h
    simp only [eq, Bool.and_eq_true] at h
    rw [WeekdayLast.eq_iff] at h
    have h1 : x.m_.m_ = y.m_.m_ := of_decide_eq_true h.1
    exact ⟨congrArg Month.mk h1, WeekdayLast.ext h.2⟩
  · intro h
    cases x with
    | mk m wdi =>
      cases y with
      | mk m' wdi' =>
        obtain ⟨h1, h2⟩ := h; subst h1; subst h2; exact eq_refl _

/-- `template<class charT, class traits> operator<<(basic_ostream&, const month_weekday_last&)`
([time.cal.mwdlast.nonmembers]/2): equivalent to
`os << format(os.getloc(), "{:L}/{:L}", mwdl.month(), mwdl.weekday_last())`. -/
def streamOut (F : Formatter2 Month WeekdayLast) (mwdl : MonthWeekdayLast) : String :=
  F.format "{:L}/{:L}" (month mwdl) (weekdayLast mwdl)

end MonthWeekdayLast

/- `month_weekday_last` is trivially copyable and standard-layout
([time.cal.mwdlast.overview]/3). Not modeled (see coverage file). -/

/-- `constexpr month_weekday_last operator/(const month& m, const weekday_last& wdl)`
([time.cal.operators]): `{m, wdl}`. -/
def Month.divWdl (m : Month) (wdl : WeekdayLast) : MonthWeekdayLast := ⟨m, wdl⟩

/- [time.cal.mwdlast.overview]/2 (example): `mwd = February/Tuesday[last]` is the
last Tuesday of February of an as yet unspecified year. -/
#guard (february.divWdl Weekday.tuesday.last).month == february
#guard (february.divWdl Weekday.tuesday.last).weekdayLast == Weekday.tuesday.last
#guard MonthWeekdayLast.ok (february.divWdl Weekday.tuesday.last) = true
#guard MonthWeekdayLast.ok (Month.ofNat 13 |>.divWdl Weekday.tuesday.last) = false

end CppStd.Time.Part03
