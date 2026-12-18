import CppStd.Time.Part02.Civil
import CppStd.Time.Part02.Parse

/-!
# [time.cal.general], [time.cal.last], [time.cal.day], [time.cal.month]

The civil calendar types `day` and `month` hold an `unsigned char` which is
"unspecified internal storage" ([time.cal.day.overview]/2): a value constructed
from an `unsigned` outside `[0, 255]` is truncated in an unspecified way. The
truncation is modelled by `ByteStore`, an implementation parameter satisfying the
draft's constraint that values in `[0, 255]` are held unchanged.
-/

namespace CppStd.Time.Part02

-- [time.cal.general]/1: the types in [time.cal] describe the civil (Gregorian) calendar
-- and its relationship to `sys_days` and `local_days`; `daysFromCivil` / `civilFromDays`
-- ([time.cal.ymd]) are that relationship in this unit (see `CppStd/Time/Part02/Civil.lean`).

/-! ## [time.cal.last] `last_spec` -/

/-- `std::strong_ordering` comparison of two naturals (`<=>`). -/
def compareNat (a b : Nat) : Ordering := if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt

/-- `last_spec` ([time.cal.last]/1): a tag type used with other calendar types
to specify the last in a sequence. -/
structure LastSpec where
  deriving Inhabited, DecidableEq, Repr

/-- `last_spec()` is explicit and default-constructible: `last_spec{}`. -/
def lastSpec : LastSpec := ⟨⟩

/-- One meaning of `last_spec` ([time.cal.last]/2): the last day of a month. -/
def lastDayOfMonth (y : Int) (m : Nat) : Nat := daysInMonth y m

/-- The other meaning of `last_spec` ([time.cal.last]/2): the last day of the
week `wd` (0 = Sunday … 6 = Saturday) of a month, as a day of the month. -/
def lastWeekdayOfMonth (y : Int) (m : Nat) (wd : Nat) : Nat :=
  let last := lastDayOfMonth y m
  let z := daysFromCivil ⟨y, m, last⟩
  -- 1970-01-01 was a Thursday (4).
  let lastWd := ((z + 4) % 7).toNat
  last - ((lastWd + 7 - wd) % 7)

#guard lastDayOfMonth 2015 2 = 28
#guard lastDayOfMonth 2000 2 = 29
#guard lastDayOfMonth 2015 4 = 30
-- the last Monday of June 2015 is the 29th (2015-06-29 was a Monday)
#guard lastWeekdayOfMonth 2015 6 1 = 29
-- the last Sunday of December 2019 is the 29th
#guard lastWeekdayOfMonth 2019 12 0 = 29
-- the last Friday of July 2015 is the 31st
#guard lastWeekdayOfMonth 2015 7 5 = 31

/-! ## The unspecified storage of `day` and `month` -/

/-- The unspecified internal storage ([time.cal.day.overview]/2,
[time.cal.month.overview]/2): a map from `unsigned` to the stored `unsigned
char` which holds every value of `[0, 255]` unchanged ([time.cal.day.members]/1,
[time.cal.month.members]/1). -/
structure ByteStore where
  /-- Truncation of an `unsigned` into the storage. -/
  store : Nat → UInt8
  /-- Values in the range of the storage are held unchanged. -/
  store_small : ∀ d, d ≤ 255 → store d = UInt8.ofNat d

/-- The natural storage: truncation modulo 256. -/
def modStore : ByteStore :=
  ⟨UInt8.ofNat, fun d _ => rfl⟩

namespace ByteStore

theorem store_le (S : ByteStore) (d : Nat) (h : d ≤ 255) : (S.store d).toNat = d := by
  rw [S.store_small d h]
  exact (UInt8.toNat_ofNat (n := d)).trans (Nat.mod_eq_of_lt (by omega))

end ByteStore

/-! ## [time.cal.day] Class `day` -/

/-- `day` ([time.cal.day.overview]/1): the exposition-only `unsigned char d_`. -/
structure Day where
  /-- `d_`. -/
  raw : UInt8
  deriving Repr, DecidableEq, Inhabited

/-- `month` ([time.cal.month.overview]/1): the exposition-only `unsigned char m_`. -/
structure Month where
  /-- `m_`. -/
  raw : UInt8
  deriving Repr, DecidableEq, Inhabited

namespace Day

/-- `day(unsigned d)` ([time.cal.day.members]/1): initializes `d_` with `d`,
truncated by the unspecified storage. -/
def ofUnsigned (S : ByteStore) (d : Nat) : Day := ⟨S.store d⟩

/-- For `d` in `[0, 255]` the value held is `d`. -/
theorem ofUnsigned_small (S : ByteStore) (d : Nat) (h : d ≤ 255) : (ofUnsigned S d).raw.toNat = d := by
  exact S.store_le d h

/-- `day::operator++` ([time.cal.day.members]/2): `++d_` on the `unsigned char`
storage, which wraps around at 255 ([expr.pre.incr] on an integer type). -/
def inc (d : Day) : Day := ⟨d.raw + 1⟩

/-- `day::operator++(int)` ([time.cal.day.members]/4): `++(*this)`, returning a
copy of the value on entry. -/
def postinc (d : Day) : Day × Day := (d, inc d)

/-- `day::operator--` ([time.cal.day.members]/4): `--d_`. -/
def dec (d : Day) : Day := ⟨d.raw - 1⟩

/-- `day::operator--(int)` ([time.cal.day.members]/8): `--(*this)`, returning a
copy of the value on entry. -/
def postdec (d : Day) : Day × Day := (d, dec d)

/-- `operator unsigned()` ([time.cal.day.members]/14): returns `d_`. -/
def toUnsigned (d : Day) : Nat := d.raw.toNat

/-- `day::ok()` ([time.cal.day.members]/15): `1 <= d_ && d_ <= 31`. -/
def ok (d : Day) : Bool := 1 ≤ d.raw.toNat && d.raw.toNat ≤ 31

/-- Conversion of an `int` count to `unsigned` ([conv.integral]): modulo 2^32. -/
def toUnsigned32 (c : Int) : Nat := (c % 4294967296).toNat

/-- `day::operator+=(const days& d)` ([time.cal.day.members]/10) and
`operator+` ([time.cal.day.nonmembers]/3): `*this = *this + d`, where
`x + y` is `day(unsigned{x} + y.count())`. -/
def addDays (S : ByteStore) (x : Day) (y : Dur) : Day :=
  ofUnsigned S ((x.toUnsigned + toUnsigned32 y.count) % 4294967296)

/-- `day::operator-=(const days& d)` ([time.cal.day.members]/12) and
`operator-` ([time.cal.day.nonmembers]/5): `x + -y`. -/
def subDays (S : ByteStore) (x : Day) (y : Dur) : Day :=
  addDays S x (Dur.neg y)

/-- `days operator-(const day& x, const day& y)`
([time.cal.day.nonmembers]/6): `days{int(unsigned{x}) - int(unsigned{y})}`. -/
def diff (x y : Day) : Dur := Dur.days ((x.toUnsigned : Int) - y.toUnsigned)

/-- `operator==` ([time.cal.day.nonmembers]/1): `unsigned{x} == unsigned{y}`. -/
def eq (x y : Day) : Bool := x.toUnsigned == y.toUnsigned

/-- `operator<=>` ([time.cal.day.nonmembers]/2): `unsigned{x} <=> unsigned{y}`,
a `strong_ordering`. -/
def compare (x y : Day) : Ordering := compareNat x.toUnsigned y.toUnsigned

/-- `operator""d(unsigned long long d)` ([time.cal.day.nonmembers]/10
paragraph): `day{static_cast<unsigned>(d)}`. -/
def literal (S : ByteStore) (d : Nat) : Day := ofUnsigned S (d % 4294967296)

/-- The `operator<<` of [time.cal.day.nonmembers]/7: `format("{:%d}", d)` when
`d.ok()`, else `format("{:%d} is not a valid day", d)`. -/
def streamOut (f : Formatter Day) (os : OStream) (d : Day) : OStream :=
  streamOutCal f Day.ok os d "{:%d}" "{:%d} is not a valid day"

/-- The `from_stream` overload of [time.cal.day.nonmembers]/8: no offset is
subtracted from a parsed `day`. -/
def fromStream (p : Parser Day) (is : IStream) (fmt : String) (d : Day)
    (abbrevArg : OutArg String) (offset : OutArg Int) : FromStreamResult Day :=
  CppStd.Time.Part02.fromStream p (fun v _ => v) is fmt d abbrevArg offset

-- `++` wraps from 31 to 32 (nothing special about `ok()` values) and from 255 to 0.
#guard (Day.mk 31 |> Day.inc).raw.toNat = 32
#guard (Day.mk 255 |> Day.inc).raw.toNat = 0
#guard (Day.mk 0 |> Day.dec).raw.toNat = 255
#guard (Day.postinc (Day.mk 5)).1.raw.toNat = 5
#guard (Day.postinc (Day.mk 5)).2.raw.toNat = 6
#guard (Day.ofUnsigned modStore 5).raw.toNat = 5
#guard (Day.ofUnsigned modStore 260).raw.toNat = 4
#guard (Day.ok (Day.mk 1)) = true
#guard (Day.ok (Day.mk 31)) = true
#guard (Day.ok (Day.mk 0)) = false
#guard (Day.ok (Day.mk 32)) = false
#guard (Day.addDays modStore (Day.mk 5) (Dur.days 3)).raw.toNat = 8
#guard (Day.subDays modStore (Day.mk 5) (Dur.days 3)).raw.toNat = 2
#guard (Day.diff (Day.mk 5) (Day.mk 2)).count = 3
#guard (Day.diff (Day.mk 2) (Day.mk 5)).count = -3
#guard (Day.eq (Day.mk 5) (Day.mk 5)) = true
#guard (Day.compare (Day.mk 5) (Day.mk 6)) = Ordering.lt
#guard (Day.literal modStore 15).raw.toNat = 15
#guard (Day.literal modStore 271).raw.toNat = 15

end Day

/-! ## [time.cal.month] Class `month` -/

namespace Month

/-- `month(unsigned m)` ([time.cal.month.members]/1): initializes `m_` with
`m`, truncated by the unspecified storage. -/
def ofUnsigned (S : ByteStore) (m : Nat) : Month := ⟨S.store m⟩

theorem ofUnsigned_small (S : ByteStore) (m : Nat) (h : m ≤ 255) : (ofUnsigned S m).raw.toNat = m := by
  exact S.store_le m h

/-- `operator unsigned()` ([time.cal.month.members]/14): returns `m_`. -/
def toUnsigned (m : Month) : Nat := m.raw.toNat

/-- `month::ok()` ([time.cal.month.members]/15): `1 <= m_ && m_ <= 12`. -/
def ok (m : Month) : Bool := 1 ≤ m.raw.toNat && m.raw.toNat ≤ 12

/-- `modulo(n, 12)` of [time.cal.month.nonmembers]/3: the remainder of Euclidean
division, always in `[0, 11]`. -/
def modulo12 (n : Int) : Int := n % 12

/-- `month::operator+=` ([time.cal.month.members]/10) and `operator+`
([time.cal.month.nonmembers]/3):
`month{modulo(static_cast<long long>(unsigned{x}) + (y.count() - 1), 12) + 1}`. -/
def addMonths (S : ByteStore) (x : Month) (y : Dur) : Month :=
  ofUnsigned S ((modulo12 ((x.toUnsigned : Int) + (y.count - 1)) + 1).toNat)

/-- `month::operator-=` ([time.cal.month.members]/12) and `operator-`
([time.cal.month.nonmembers]/5): `x + -y`. -/
def subMonths (S : ByteStore) (x : Month) (y : Dur) : Month := addMonths S x (Dur.neg y)

/-- `month::operator++` ([time.cal.month.members]/2): `*this += months{1}`. -/
def inc (S : ByteStore) (m : Month) : Month := addMonths S m (Dur.months 1)

/-- `month::operator++(int)` ([time.cal.month.members]/4): `++(*this)`,
returning a copy of the value on entry. -/
def postinc (S : ByteStore) (m : Month) : Month × Month := (m, inc S m)

/-- `month::operator--` ([time.cal.month.members]/4): `*this -= months{1}`. -/
def dec (S : ByteStore) (m : Month) : Month := subMonths S m (Dur.months 1)

/-- `month::operator--(int)` ([time.cal.month.members]/8): `--(*this)`,
returning a copy of the value on entry. -/
def postdec (S : ByteStore) (m : Month) : Month × Month := (m, dec S m)

/-- `months operator-(const month& x, const month& y)`
([time.cal.month.nonmembers]/6): when `x.ok()` and `y.ok()`, the unique `m` in
`[months{0}, months{11}]` with `y + m == x`; otherwise unspecified. -/
def diff (x y : Month) : Dur := Dur.months (modulo12 ((x.toUnsigned : Int) - y.toUnsigned))

/-- `operator==` ([time.cal.month.nonmembers]/1): `unsigned{x} == unsigned{y}`. -/
def eq (x y : Month) : Bool := x.toUnsigned == y.toUnsigned

/-- `operator<=>` ([time.cal.month.nonmembers]/2): `unsigned{x} <=> unsigned{y}`. -/
def compare (x y : Month) : Ordering := compareNat x.toUnsigned y.toUnsigned

/-- The `operator<<` of [time.cal.month.nonmembers]/7: `format(os.getloc(),
"{:L%b}", m)` when `m.ok()`, else `format(os.getloc(), "{} is not a valid
month", static_cast<unsigned>(m))`. -/
def streamOut (f : Formatter Month) (os : OStream) (m : Month) : OStream :=
  streamOutCal f Month.ok os m "{:L%b}" "{} is not a valid month"

/-- The `from_stream` overload of [time.cal.month.nonmembers]/8. -/
def fromStream (p : Parser Month) (is : IStream) (fmt : String) (m : Month)
    (abbrevArg : OutArg String) (offset : OutArg Int) : FromStreamResult Month :=
  CppStd.Time.Part02.fromStream p (fun v _ => v) is fmt m abbrevArg offset

/-- `modulo(n, 12)` is a remainder of Euclidean division: in `[0, 11]`. -/
theorem modulo12_nonneg (n : Int) : 0 ≤ modulo12 n := Int.emod_nonneg n (by decide)

theorem modulo12_lt (n : Int) : modulo12 n < 12 := Int.emod_lt n (by decide)

/-- [time.cal.month.nonmembers]/3 note: assuming no overflow in the signed
summation, `x + y` holds a value in `[1, 12]` even if `!x.ok()`. -/
theorem addMonths_ok (S : ByteStore) (x : Month) (y : Dur) :
    1 ≤ (addMonths S x y).raw.toNat ∧ (addMonths S x y).raw.toNat ≤ 12 := by
  have h1 := modulo12_nonneg ((x.toUnsigned : Int) + (y.count - 1))
  have h2 := modulo12_lt ((x.toUnsigned : Int) + (y.count - 1))
  simp only [modulo12] at h1 h2
  have hs := S.store_small (Int.toNat (((x.toUnsigned : Int) + (y.count - 1)) % 12 + 1)) (by omega)
  have h5 : (UInt8.ofNat (Int.toNat (((x.raw.toNat : Int) + (y.count - 1)) % 12 + 1))).toNat =
      Int.toNat (((x.raw.toNat : Int) + (y.count - 1)) % 12 + 1) :=
    UInt8.toNat_ofNat.trans (Nat.mod_eq_of_lt (by omega))
  simp only [addMonths, ofUnsigned, modulo12]
  rw [hs]
  simp only [toUnsigned] at h1 h2 h5 ⊢
  have h3 := Int.toNat_of_nonneg (a := ((x.raw.toNat : Int) + (y.count - 1)) % 12 + 1) (by omega)
  rw [h5]
  omega

/-- The tick count of `x + y` as an integer. -/
theorem addMonths_toUnsigned (S : ByteStore) (x : Month) (y : Dur) :
    ((addMonths S x y).toUnsigned : Int) = modulo12 ((x.toUnsigned : Int) + (y.count - 1)) + 1 := by
  have h1 := modulo12_nonneg ((x.toUnsigned : Int) + (y.count - 1))
  have h2 := modulo12_lt ((x.toUnsigned : Int) + (y.count - 1))
  simp only [modulo12] at h1 h2
  have hs := S.store_small (Int.toNat (((x.toUnsigned : Int) + (y.count - 1)) % 12 + 1)) (by omega)
  have h5 : (UInt8.ofNat (Int.toNat (((x.raw.toNat : Int) + (y.count - 1)) % 12 + 1))).toNat =
      Int.toNat (((x.raw.toNat : Int) + (y.count - 1)) % 12 + 1) :=
    UInt8.toNat_ofNat.trans (Nat.mod_eq_of_lt (by omega))
  simp only [addMonths, ofUnsigned, modulo12]
  rw [hs]
  simp only [toUnsigned] at h1 h2 h5 ⊢
  have h3 := Int.toNat_of_nonneg (a := ((x.raw.toNat : Int) + (y.count - 1)) % 12 + 1) (by omega)
  rw [h5]
  omega

/-- [time.cal.month.nonmembers]/6: for `x.ok()` and `y.ok()`, the difference is
in `[months{0}, months{11}]` and satisfies `y + m == x`. -/
theorem diff_spec {x y : Month} (hx : x.ok = true) (hy : y.ok = true) :
    0 ≤ (diff x y).count ∧ (diff x y).count ≤ 11 ∧
      (addMonths modStore y (diff x y)).toUnsigned = x.toUnsigned := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  have h0 := modulo12_nonneg ((x.toUnsigned : Int) - y.toUnsigned)
  have h1 := modulo12_lt ((x.toUnsigned : Int) - y.toUnsigned)
  have e := addMonths_toUnsigned modStore y (diff x y)
  simp only [diff, Dur.months, Dur.ofDurType, modulo12, toUnsigned] at e ⊢
  simp only [modulo12, toUnsigned] at h0 h1 hx hy ⊢
  omega

/-- Uniqueness of the `m` of [time.cal.month.nonmembers]/6: for `y.ok()` at
most one `m` in `[0, 11]` satisfies `y + m == x`. -/
theorem diff_unique {y x : Month} {m₁ m₂ : Int} (hy : y.ok = true)
    (h1 : 0 ≤ m₁ ∧ m₁ ≤ 11) (h2 : 0 ≤ m₂ ∧ m₂ ≤ 11)
    (e1 : (addMonths modStore y (Dur.months m₁)).toUnsigned = x.toUnsigned)
    (e2 : (addMonths modStore y (Dur.months m₂)).toUnsigned = x.toUnsigned) : m₁ = m₂ := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hy
  have a := addMonths_toUnsigned modStore y (Dur.months m₁)
  have b := addMonths_toUnsigned modStore y (Dur.months m₂)
  simp only [Dur.months, Dur.ofDurType, modulo12] at a b
  have a0 := modulo12_nonneg ((y.toUnsigned : Int) + (m₁ - 1))
  have a1 := modulo12_lt ((y.toUnsigned : Int) + (m₁ - 1))
  have b0 := modulo12_nonneg ((y.toUnsigned : Int) + (m₂ - 1))
  have b1 := modulo12_lt ((y.toUnsigned : Int) + (m₂ - 1))
  simp only [modulo12] at a0 a1 b0 b1
  simp only [Dur.months, Dur.ofDurType, toUnsigned] at a b e1 e2 a0 a1 b0 b1 hy ⊢
  omega

-- [time.cal.month.nonmembers]/3 example: `February + months{11} == January`.
#guard (Month.addMonths modStore (Month.mk 2) (Dur.months 11)).raw.toNat = 1
-- [time.cal.month.nonmembers]/6 example: `January - February == months{11}`.
#guard (Month.diff (Month.mk 1) (Month.mk 2)).count = 11
#guard (Month.addMonths modStore (Month.mk 1) (Dur.months 11)).raw.toNat = 12
#guard (Month.addMonths modStore (Month.mk 12) (Dur.months 1)).raw.toNat = 1
#guard (Month.subMonths modStore (Month.mk 3) (Dur.months 1)).raw.toNat = 2
#guard (Month.ok (Month.mk 12)) = true
#guard (Month.ok (Month.mk 0)) = false
#guard (Month.ok (Month.mk 13)) = false
#guard (Month.inc modStore (Month.mk 12)) = Month.mk 1
#guard (Month.dec modStore (Month.mk 1)) = Month.mk 12
#guard (Month.postinc modStore (Month.mk 5)).1 = Month.mk 5
#guard (Month.postinc modStore (Month.mk 5)).2 = Month.mk 6
#guard (Month.compare (Month.mk 3) (Month.mk 4)) = Ordering.lt
#guard (Month.eq (Month.mk 3) (Month.mk 3)) = true

end Month

end CppStd.Time.Part02

