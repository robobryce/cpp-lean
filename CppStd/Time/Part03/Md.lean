import CppStd.Time.Part03.Wdi

/-!
# [time.cal.md] Class `month_day` and [time.cal.mdlast] Class `month_day_last`
-/

namespace CppStd.Time.Part03

/-- `std::chrono::month_day` ([time.cal.md.overview]/1): a specific day of a
specific month, with an unspecified year. -/
structure MonthDay where
  /-- exposition-only `m_` -/
  m_ : Month
  /-- exposition-only `d_` -/
  d_ : Day
  deriving Repr, DecidableEq

namespace MonthDay

/-- `constexpr month_day(const chrono::month& m, const chrono::day& d)`
([time.cal.md.members]/1): initializes `m_` with `m` and `d_` with `d`. -/
def ofMk (m : Month) (d : Day) : MonthDay := ⟨m, d⟩

/-- `constexpr chrono::month month() const` ([time.cal.md.members]/2):
returns `m_`. -/
def month (x : MonthDay) : Month := x.m_

/-- `constexpr chrono::day day() const` ([time.cal.md.members]/3):
returns `d_`. -/
def day (x : MonthDay) : Day := x.d_

/-- `constexpr bool ok() const` ([time.cal.md.members]/4): `true` if
`m_.ok()`, `1d <= d_` and `d_` is less than or equal to the number of days in
month `m_`; February is considered to have 29 days. -/
def ok (x : MonthDay) : Bool :=
  x.m_.ok && 1 ≤ x.d_.d_ && x.d_.d_ ≤ daysInMonthLeap x.m_.m_

theorem ok_iff (x : MonthDay) :
    ok x = true ↔ x.m_.ok = true ∧ 1 ≤ x.d_.d_ ∧ x.d_.d_ ≤ daysInMonthLeap x.m_.m_ := by
  unfold ok
  by_cases h1 : x.m_.ok = true <;> by_cases h2 : 1 ≤ x.d_.d_ <;>
    by_cases h3 : x.d_.d_ ≤ daysInMonthLeap x.m_.m_ <;> simp [h1, h2, h3]

/-- `constexpr bool operator==(const month_day& x, const month_day& y)`
([time.cal.md.nonmembers]/1): `x.month() == y.month() && x.day() == y.day()`. -/
def eq (x y : MonthDay) : Bool := Month.eq (month x) (month y) && Day.eq (day x) (day y)

/-- `constexpr strong_ordering operator<=>(const month_day& x, const month_day& y)`
([time.cal.md.nonmembers]/2): `if (auto c = x.month() <=> y.month(); c != 0) return c;
return x.day() <=> y.day();`. -/
def cmp (x y : MonthDay) : Ord :=
  (Month.cmp (month x) (month y)).then (Day.cmp (day x) (day y))

/-- `month_day` meets the `LessThanComparable` requirements
([time.cal.md.overview]/1): the lexicographic order of month then day. -/
def swo : SWO MonthDay :=
  TotalOrder.int.lexSWO2 TotalOrder.int (fun x : MonthDay => (x.m_.m_ : Int)) (fun x : MonthDay => (x.d_.d_ : Int))

/-- The draft's `operator<=>` is the comparison of this strict weak order. -/
theorem cmp_swo (x y : MonthDay) : cmp x y = swo.cmp x y := by
  rw [show cmp x y = TotalOrder.int.lex2 TotalOrder.int
    (fun x : MonthDay => (x.m_.m_ : Int)) (fun x : MonthDay => (x.d_.d_ : Int)) x y from rfl, swo]
  exact (TotalOrder.lexSWO2_cmp TotalOrder.int TotalOrder.int _ _ x y).symm

/-- `operator==` and `operator<=>` agree: `x == y` iff `x <=> y` is `equal`. -/
theorem eq_iff_cmp_eq (x y : MonthDay) : eq x y = true ↔ cmp x y = .eq := by
  rw [cmp_swo x y, swo, TotalOrder.lexSWO2_eq]
  simp only [eq, month, day, Month.eq, Day.eq, Bool.and_eq_true]
  refine ⟨fun h => ⟨Int.ofNat_inj.mpr (of_decide_eq_true h.1), Int.ofNat_inj.mpr (of_decide_eq_true h.2)⟩, ?_⟩
  intro h
  exact ⟨decide_eq_true (Int.ofNat_inj.mp h.1), decide_eq_true (Int.ofNat_inj.mp h.2)⟩

/-- `operator<=>` is irreflexive, transitive, and `x == y` iff `x <=> y` is
`equal`; `operator==` is reflexive, symmetric and transitive. -/
theorem cmp_refl (x : MonthDay) : cmp x x = .eq := by rw [cmp_swo]; exact SWO.cmp_refl swo x

theorem eq_refl (x : MonthDay) : eq x x = true := by rw [eq_iff_cmp_eq]; exact cmp_refl x

theorem cmp_trans {x y z : MonthDay} (h1 : cmp x y = .lt) (h2 : cmp y z = .lt) :
    cmp x z = .lt := by
  rw [cmp_swo] at h1 h2 ⊢
  exact (SWO.cmp_lt swo).mpr (swo.trans (SWO.cmp_lt swo |>.mp h1) (SWO.cmp_lt swo |>.mp h2))

theorem eq_symm {x y : MonthDay} (h : eq x y = true) : eq y x = true := by
  simp only [eq, Bool.and_eq_true] at h ⊢
  exact ⟨Month.eq_symm h.1, Day.eq_symm h.2⟩

theorem eq_trans {x y z : MonthDay} (h1 : eq x y = true) (h2 : eq y z = true) :
    eq x z = true := by
  simp only [eq, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨Month.eq_trans h1.1 h2.1, Day.eq_trans h1.2 h2.2⟩

/-- `template<class charT, class traits> operator<<(basic_ostream&, const month_day&)`
([time.cal.md.nonmembers]/3): equivalent to
`os << format(os.getloc(), "{:L}/{}", md.month(), md.day())`. -/
def streamOut (F : Formatter2 Month Day) (md : MonthDay) : String :=
  F.format "{:L}/{}" (month md) (day md)

/-- `from_stream(basic_istream&, const charT* fmt, month_day&, ...)` ([time.cal.md.nonmembers]/4 and /5):
the generic `from_stream` effects for `month_day`. -/
def fromStreamMonthDay (P : Parser MonthDay) := fromStream (α := MonthDay) P

end MonthDay

/- `month_day` is trivially copyable and standard-layout ([time.cal.md.overview]/2).
Not modeled (see coverage file). -/

/-- `constexpr month_day operator/(const month& m, const day& d)`
([time.cal.operators]): `{m, d}`. -/
def Month.divDay (m : Month) (d : Day) : MonthDay := ⟨m, d⟩

/-- `constexpr month_day operator/(int m, const day& d)`: `m / day(m)`. -/
def Month.divDayN (m : Month) (d : Nat) : MonthDay := ⟨m, Day.ofNat d⟩

/- [time.cal.md.members]/4 (the number of days of each month, February = 29). -/
#guard MonthDay.ok (february.divDayN 29) = true
#guard MonthDay.ok (february.divDayN 30) = false
#guard MonthDay.ok (april.divDayN 30) = true
#guard MonthDay.ok (april.divDayN 31) = false
#guard MonthDay.ok (january.divDayN 31) = true
#guard MonthDay.ok (january.divDayN 0) = false
#guard MonthDay.ok (Month.ofNat 13 |>.divDayN 1) = false

/-! ## [time.cal.mdlast] Class `month_day_last` -/

/-- `std::chrono::month_day_last` ([time.cal.mdlast]/1): the last day of a
month. -/
structure MonthDayLast where
  /-- exposition-only `m_` -/
  m_ : Month
  deriving Repr, DecidableEq

namespace MonthDayLast

/-- `constexpr explicit month_day_last(const chrono::month& m)` ([time.cal.mdlast]/4):
initializes `m_` with `m`. -/
def ofMk (m : Month) : MonthDayLast := ⟨m⟩

/-- `constexpr chrono::month month() const` ([time.cal.mdlast]/5): returns `m_`. -/
def month (x : MonthDayLast) : Month := x.m_

/-- `constexpr bool ok() const` ([time.cal.mdlast]/6): `m_.ok()`. -/
def ok (x : MonthDayLast) : Bool := x.m_.ok

/-- `constexpr bool operator==(const month_day_last& x, const month_day_last& y)`
([time.cal.mdlast]/7): `x.month() == y.month()`. -/
def eq (x y : MonthDayLast) : Bool := Month.eq (month x) (month y)

/-- `constexpr strong_ordering operator<=>(const month_day_last& x, const month_day_last& y)`
([time.cal.mdlast]/8): `x.month() <=> y.month()`. -/
def cmp (x y : MonthDayLast) : Ord := Month.cmp (month x) (month y)

/-- The order of `month_day_last` is the order of the stored month. -/
def swo : SWO MonthDayLast := TotalOrder.int.transport (fun x : MonthDayLast => (x.m_.m_ : Int))

theorem cmp_swo (x y : MonthDayLast) : cmp x y = swo.cmp x y := rfl

/-- `operator==` and `operator<=>` agree. -/
theorem eq_iff_cmp_eq (x y : MonthDayLast) : eq x y = true ↔ cmp x y = .eq := by
  simp only [eq, cmp, Month.eq_iff_cmp_eq]

theorem eq_refl (x : MonthDayLast) : eq x x = true := by rw [eq_iff_cmp_eq]; exact SWO.cmp_refl swo x

theorem cmp_trans {x y z : MonthDayLast} (h1 : cmp x y = .lt) (h2 : cmp y z = .lt) :
    cmp x z = .lt := (SWO.cmp_lt swo).mpr (swo.trans (SWO.cmp_lt swo |>.mp h1) (SWO.cmp_lt swo |>.mp h2))

theorem eq_symm {x y : MonthDayLast} (h : eq x y = true) : eq y x = true := Month.eq_symm h

theorem eq_trans {x y z : MonthDayLast} (h1 : eq x y = true) (h2 : eq y z = true) :
    eq x z = true := Month.eq_trans h1 h2

/-- `template<class charT, class traits> operator<<(basic_ostream&, const month_day_last&)`
([time.cal.mdlast]/9): equivalent to
`os << format(os.getloc(), "{:L}/last", mdl.month())`. -/
def streamOut (F : Formatter Month) (mdl : MonthDayLast) : String :=
  F.format "{:L}/last" (month mdl)

end MonthDayLast

/- `month_day_last` is trivially copyable and standard-layout ([time.cal.mdlast]/3).
Not modeled (see coverage file). -/

/-- `constexpr month_day_last operator/(const month& m, last_spec)`
([time.cal.operators]): `month_day_last{m}`. -/
def Month.divLast (m : Month) : MonthDayLast := ⟨m⟩

/-- `constexpr month_day_last operator/(last_spec, const month& m)`
([time.cal.operators]): `month_day_last{m}`. -/
def LastSpec.divMonth (_ : LastSpec) (m : Month) : MonthDayLast := ⟨m⟩

/- [time.cal.mdlast]/2 (note and example): `mdl = February/last` is the last
day of February of an as yet unspecified year. -/
#guard february.divLast.month == february
#guard (last.divMonth february).month == february
#guard MonthDayLast.ok (february.divLast) = true
#guard MonthDayLast.ok (Month.ofNat 13 |>.divLast) = false

end CppStd.Time.Part03
