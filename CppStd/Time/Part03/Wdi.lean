import CppStd.Time.Part03.Weekday

/-!
# [time.cal.wdidx] Class `weekday_indexed` and [time.cal.wdlast] Class `weekday_last`
-/

namespace CppStd.Time.Part03

/-- `std::chrono::weekday_indexed` ([time.cal.wdidx.overview]/1): a `weekday`
and a small index in the range 1 to 5. -/
structure WeekdayIndexed where
  /-- exposition-only `wd_` -/
  wd_ : Weekday
  /-- exposition-only `index_`, an `unsigned char` -/
  index_ : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The unspecified values of a `weekday_indexed` constructed with `!wd.ok()`
or `index` not in `[0, 7]` ([time.cal.wdidx.members]/1). -/
structure WeekdayIndexed.Storage where
  unspecified : Weekday → Nat → WeekdayIndexed

/-- A storage whose unspecified values are the arguments themselves (a legal
choice). -/
def WeekdayIndexed.storageId : WeekdayIndexed.Storage where
  unspecified := fun wd i => ⟨wd, i⟩

namespace WeekdayIndexed

/-- `constexpr weekday_indexed(const chrono::weekday& wd, unsigned index)`
([time.cal.wdidx.members]/1): initializes `wd_` with `wd` and `index_` with
`index`; the values held are unspecified if `!wd.ok()` or `index` is not in
`[0, 7]`. -/
def ofMk (S : Storage) (wd : Weekday) (index : Nat) : WeekdayIndexed :=
  if wd.ok && index ≤ 7 then ⟨wd, index⟩ else S.unspecified wd index

/-- [time.cal.wdidx.members]/1: in the specified case the values held are
`wd` and `index`. -/
theorem ofMk_inRange (S : Storage) (wd : Weekday) (index : Nat) (hw : wd.ok = true)
    (hi : index ≤ 7) : ofMk S wd index = ⟨wd, index⟩ := by
  rw [ofMk, hw]
  simp only [Bool.true_and, decide_eq_true_eq, hi, ite_true]

/-- `constexpr chrono::weekday weekday() const` ([time.cal.wdidx.members]/2):
returns `wd_`. -/
def weekday (x : WeekdayIndexed) : Weekday := x.wd_

/-- `constexpr unsigned index() const` ([time.cal.wdidx.members]/3):
returns `index_`. -/
def index (x : WeekdayIndexed) : Nat := x.index_

/-- `constexpr bool ok() const` ([time.cal.wdidx.members]/4):
`wd_.ok() && 1 <= index_ && index_ <= 5`. -/
def ok (x : WeekdayIndexed) : Bool := x.wd_.ok && 1 ≤ x.index_ && x.index_ ≤ 5

/-- [time.cal.wdidx.overview]/1: `weekday_indexed` represents the first to
fifth weekday of a month exactly when `ok()`. -/
theorem ok_iff (x : WeekdayIndexed) :
    ok x = true ↔ x.wd_.ok = true ∧ 1 ≤ x.index_ ∧ x.index_ ≤ 5 := by
  unfold ok
  by_cases h1 : x.wd_.ok = true <;> by_cases h2 : 1 ≤ x.index_ <;> by_cases h3 : x.index_ ≤ 5 <;>
    simp [h1, h2, h3]

/-- `constexpr bool operator==(const weekday_indexed& x, const weekday_indexed& y)`
([time.cal.wdidx.nonmembers]/1): `x.weekday() == y.weekday() && x.index() == y.index()`. -/
def eq (x y : WeekdayIndexed) : Bool := Weekday.eq (weekday x) (weekday y) && decide (index x = index y)

/-- `weekday_indexed` meets the `EqualityComparable` requirements: `operator==`
is reflexive, symmetric and transitive. -/
theorem eq_refl (x : WeekdayIndexed) : eq x x = true := by simp [eq, Weekday.eq]

theorem eq_symm {x y : WeekdayIndexed} (h : eq x y = true) : eq y x = true := by
  simp only [eq, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨Weekday.eq_symm h.1, h.2.symm⟩

theorem eq_trans {x y z : WeekdayIndexed} (h1 : eq x y = true) (h2 : eq y z = true) :
    eq x z = true := by
  simp only [eq, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  exact ⟨Weekday.eq_trans h1.1 h2.1, h1.2.trans h2.2⟩

/-- Two `weekday_indexed` objects with equal members are equal. -/
theorem ext {a b : WeekdayIndexed} (h : a.wd_ = b.wd_) (h' : a.index_ = b.index_) :
    a = b := by
  cases a with
  | mk wa ia => cases b with | mk wb ib => subst h; subst h'; rfl

/-- Equality of `weekday_indexed` is equality of both members. -/
theorem eq_iff (x y : WeekdayIndexed) :
    eq x y = true ↔ x.wd_ = y.wd_ ∧ x.index_ = y.index_ := by
  unfold eq weekday index Weekday.eq
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    exact ⟨Weekday.ext (of_decide_eq_true h.1), of_decide_eq_true h.2⟩
  · intro h; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨congrArg Weekday.wd_ h.1, h.2⟩

/-- `template<class charT, class traits> operator<<(basic_ostream&, const weekday_indexed&)`
([time.cal.wdidx.nonmembers]/2): equivalent to
`os << (i >= 1 && i <= 5 ? format(os.getloc(), "{:L}[{}]", wdi.weekday(), i) :
  format(os.getloc(), "{:L}[{} is not a valid index]", wdi.weekday(), i))`
where `i` is `wdi.index()`. -/
def streamOut (F : Formatter2 Weekday Nat) (wdi : WeekdayIndexed) : String :=
  let i := index wdi
  if 1 ≤ i && i ≤ 5 then F.format "{:L}[{}]" (weekday wdi) i
  else F.format "{:L}[{} is not a valid index]" (weekday wdi) i

/- `weekday_indexed` is trivially copyable and standard-layout
([time.cal.wdidx.overview]/3). Not modeled (see coverage file). -/

end WeekdayIndexed

/-- [time.cal.wdidx.overview]/2 (note): a `weekday_indexed` can be constructed
by indexing a `weekday` with an `unsigned`: `constexpr weekday_indexed
operator[](unsigned index) const` ([time.cal.wd.members]/20) returns
`{*this, index}`. -/
def Weekday.index (S : WeekdayIndexed.Storage) (x : Weekday) (i : Nat) : WeekdayIndexed :=
  WeekdayIndexed.ofMk S x i

/- [time.cal.wdidx.overview]/2 (example): `wdi = Sunday[2]` is the second
Sunday of an as yet unspecified month. -/
#guard (Weekday.index WeekdayIndexed.storageId Weekday.sunday 2 |>.weekday) == Weekday.sunday
#guard (Weekday.index WeekdayIndexed.storageId Weekday.sunday 2 |>.index) = 2
#guard WeekdayIndexed.ok (Weekday.index WeekdayIndexed.storageId Weekday.sunday 2) = true
#guard WeekdayIndexed.ok (Weekday.index WeekdayIndexed.storageId Weekday.sunday 6) = false

/-! ## [time.cal.wdlast] Class `weekday_last` -/

/-- `std::chrono::weekday_last` ([time.cal.wdlast.overview]/1): represents the
last weekday of a month. -/
structure WeekdayLast where
  /-- exposition-only `wd_` -/
  wd_ : Weekday
  deriving Repr, DecidableEq, Inhabited

/-- `constexpr weekday_last operator[](last_spec) const` ([time.cal.wd.members]/21):
returns `weekday_last{*this}`. -/
def Weekday.last (x : Weekday) : WeekdayLast := ⟨x⟩

namespace WeekdayLast

/-- `constexpr explicit weekday_last(const chrono::weekday& wd)`
([time.cal.wdlast.members]/1): initializes `wd_` with `wd`. -/
def ofWeekday (wd : Weekday) : WeekdayLast := ⟨wd⟩

/-- `constexpr chrono::weekday weekday() const` ([time.cal.wdlast.members]/2):
returns `wd_`. -/
def weekday (x : WeekdayLast) : Weekday := x.wd_

/-- `constexpr bool ok() const` ([time.cal.wdlast.members]/3): `wd_.ok()`. -/
def ok (x : WeekdayLast) : Bool := x.wd_.ok

/-- `constexpr bool operator==(const weekday_last& x, const weekday_last& y)`
([time.cal.wdlast.nonmembers]/1): `x.weekday() == y.weekday()`. -/
def eq (x y : WeekdayLast) : Bool := Weekday.eq (weekday x) (weekday y)

/-- `weekday_last` meets the `EqualityComparable` requirements. -/
theorem eq_refl (x : WeekdayLast) : eq x x = true := by simp [eq, Weekday.eq]

theorem eq_symm {x y : WeekdayLast} (h : eq x y = true) : eq y x = true := Weekday.eq_symm h

theorem eq_trans {x y z : WeekdayLast} (h1 : eq x y = true) (h2 : eq y z = true) :
    eq x z = true := Weekday.eq_trans h1 h2

/-- Equality of `weekday_last` is equality of the stored `weekday`. -/
theorem eq_iff (x y : WeekdayLast) : eq x y = true ↔ x.wd_ = y.wd_ := by
  unfold eq weekday Weekday.eq
  constructor
  · intro h; exact Weekday.ext (of_decide_eq_true h)
  · intro h; exact decide_eq_true (congrArg Weekday.wd_ h)

/-- Two `weekday_last` objects with equal `wd_` are equal. -/
theorem ext {a b : WeekdayLast} (h : a.wd_ = b.wd_) : a = b := by
  cases a with
  | mk wa => cases b with | mk wb => exact congrArg WeekdayLast.mk h

/-- `template<class charT, class traits> operator<<(basic_ostream&, const weekday_last&)`
([time.cal.wdlast.nonmembers]/2): equivalent to
`os << format(os.getloc(), "{:L}[last]", wdl.weekday())`. -/
def streamOut (F : Formatter Weekday) (wdl : WeekdayLast) : String :=
  F.format "{:L}[last]" (weekday wdl)

end WeekdayLast

/- `weekday_last` is trivially copyable and standard-layout
([time.cal.wdlast.overview]/3). Not modeled (see coverage file). -/

/- [time.cal.wdlast.overview]/2 (note and example): a `weekday_last` can be
constructed by indexing a `weekday` with `last`:
`constexpr weekday_last operator[](last_spec) const` ([time.cal.wd.members]/21)
returns `weekday_last{*this}`; `wdl = Sunday[last]` is the last Sunday of an
as yet unspecified month. -/
#guard (Weekday.sunday |>.last).weekday == Weekday.sunday

end CppStd.Time.Part03
