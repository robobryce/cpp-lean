import CppStd.Time.Part03.Year

/-!
# [time.cal.wd] Class `weekday`
-/

namespace CppStd.Time.Part03

/-- `std::chrono::weekday` ([time.cal.wd.overview]/1): represents a day of
the week in the civil calendar; its exposition-only member `wd_` has type
`unsigned char`. -/
structure Weekday where
  /-- exposition-only `wd_` -/
  wd_ : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The implementation choices `weekday` depends on: how an `unsigned` is
truncated to fit into the unspecified internal storage ([time.cal.wd.overview]/1,
[time.cal.wd.members]/1), and the unspecified result of `weekday - weekday`
when either operand is not `ok()` ([time.cal.wd.nonmembers]/5). -/
structure Weekday.Storage where
  /-- Conversion of an `unsigned` to the stored `unsigned char`. -/
  trunc : Nat → Nat
  /-- [time.cal.wd.members]/1: the value held is as specified for `wd ∈ [0, 255]`. -/
  inRange : ∀ w, w ≤ 255 → trunc w = w
  /-- The unspecified value of `x - y` when `!x.ok() || !y.ok()`. -/
  diffUnspecified : Weekday → Weekday → Days

/-- A storage with identity truncation (a legal choice), used by the checks. -/
def Weekday.storageId : Weekday.Storage where
  trunc := id
  inRange := fun _ _ => rfl
  diffUnspecified := fun _ _ => ⟨0⟩

/-- The Euclidean remainder `modulo(n, 7)` of [time.cal.wd.nonmembers]/2:
the remainder of `n` divided by `m` using Euclidean division, always in
`[0, m)` for `m > 0`. -/
def euclidMod (n m : Int) : Nat := Int.toNat (n % m)

theorem euclidMod_emod (n : Int) {m : Int} (hm : m ≠ 0) : ((euclidMod n m : Int)) = n % m :=
  Int.toNat_of_nonneg (Int.emod_nonneg n hm)

theorem euclidMod_lt {m : Int} (hm : 0 < m) (n : Int) : (euclidMod n m : Int) < m := by
  rw [euclidMod_emod n (by omega)]
  exact Int.emod_lt_of_pos n hm

/-- Modulo 7, the one used by `weekday` arithmetic, as an integer remainder. -/
theorem euclidMod7_int (n : Int) : (euclidMod n 7 : Int) = n % 7 := euclidMod_emod n (by decide)

/-- The Euclidean remainder modulo 7 is in `[0, 6]`. -/
theorem euclidMod7_lt (n : Int) : euclidMod n 7 < 7 := by
  rw [← Int.ofNat_lt, euclidMod7_int]
  have := euclidMod_lt (m := 7) (by decide) n
  omega

namespace Weekday

/-- The calendrical constants `Sunday` … `Saturday` ([time.cal.general]):
`weekday{0}` … `weekday{6}`. -/
def sunday : Weekday := ⟨0⟩
def monday : Weekday := ⟨1⟩
def tuesday : Weekday := ⟨2⟩
def wednesday : Weekday := ⟨3⟩
def thursday : Weekday := ⟨4⟩
def friday : Weekday := ⟨5⟩
def saturday : Weekday := ⟨6⟩

/-- Two `weekday` objects with equal `wd_` are equal. -/
theorem ext {a b : Weekday} (h : a.wd_ = b.wd_) : a = b := by
  cases a with
  | mk wa => cases b with | mk wb => exact congrArg Weekday.mk h

/-- `constexpr explicit weekday(unsigned wd)` ([time.cal.wd.members]/1):
initializes `wd_` with `wd == 7 ? 0 : wd`, as stored. -/
def ofUnsigned (S : Storage) (wd : Nat) : Weekday := ⟨S.trunc (if wd = 7 then 0 else wd)⟩

/-- [time.cal.wd.members]/1: the value held is the specified one when `wd` is in `[0, 255]`. -/
theorem ofUnsigned_inRange (S : Storage) (wd : Nat) (h : wd ≤ 255) :
    ofUnsigned S wd = ⟨if wd = 7 then 0 else wd⟩ := by
  unfold ofUnsigned
  have h7 : (if wd = 7 then 0 else wd) ≤ 255 := by split <;> omega
  rw [S.inRange _ h7]

/-- For a value in `[0, 6]` the constructor stores it unchanged. -/
theorem ofUnsigned_small (S : Storage) (w : Nat) (h : w ≤ 6) : ofUnsigned S w = ⟨w⟩ := by
  rw [ofUnsigned_inRange S w (by omega)]
  simp [show w ≠ 7 by omega]

/-- `constexpr weekday(const sys_days& dp)` ([time.cal.wd.members]/2):
computes what day of the week corresponds to `dp`. -/
def ofSysDays (dp : SysDays) : Weekday :=
  let (y, m, d) := fromDays dp.count
  ⟨weekdayOfDate y m d⟩

/-- [time.cal.wd.members]/2 (example): `weekday{sys_days{1970y/January/1}}`
holds `4` (Thursday). -/
theorem ofSysDays_epoch : ofSysDays ⟨0⟩ = ⟨4⟩ := by decide

/-- `constexpr explicit weekday(const local_days& dp)` ([time.cal.wd.members]/3–4):
computes the weekday of `dp`; ensures the value is identical to that
constructed from `sys_days{dp.time_since_epoch()}`. -/
def ofLocalDays (dp : LocalDays) : Weekday := ofSysDays ⟨dp.count⟩

/-- [time.cal.wd.members]/4 (ensures). -/
theorem ofLocalDays_spec (dp : LocalDays) :
    ofLocalDays dp = ofSysDays ⟨dp.count⟩ := rfl

/-- `constexpr unsigned c_encoding() const` ([time.cal.wd.members]/17):
returns `wd_`. -/
def cEncoding (w : Weekday) : Nat := w.wd_

/-- `constexpr unsigned iso_encoding() const` ([time.cal.wd.members]/18):
`wd_ == 0u ? 7u : wd_`. -/
def isoEncoding (w : Weekday) : Nat := if w.wd_ = 0 then 7 else w.wd_

/-- `constexpr bool ok() const` ([time.cal.wd.members]/19):
`wd_ <= 6`. -/
def ok (w : Weekday) : Bool := w.wd_ ≤ 6

/-- `constexpr weekday operator+(const weekday& x, const days& y)`
([time.cal.wd.nonmembers]/2): `weekday{modulo(static_cast<long long>(x.wd_) + y.count(), 7)}`. -/
def addDays (S : Storage) (x : Weekday) (y : Days) : Weekday :=
  ofUnsigned S (euclidMod ((x.wd_ : Int) + y.count) 7)

/-- The constructor is applied in range, so the result's `wd_` is the
Euclidean remainder itself. -/
theorem addDays_eq (S : Storage) (x : Weekday) (y : Days) :
    addDays S x y = ⟨euclidMod ((x.wd_ : Int) + y.count) 7⟩ := by
  show Weekday.mk (addDays S x y).wd_ = _
  rw [addDays, ofUnsigned_small S _ (by
    have := euclidMod7_lt ((x.wd_ : Int) + y.count)
    omega)]

/-- [time.cal.wd.nonmembers]/2 (note): assuming no overflow in the signed
summation, the result holds a value in `[0, 6]` even if `!x.ok()`. -/
theorem addDays_ok (S : Storage) (x : Weekday) (y : Days) : ok (addDays S x y) = true := by
  rw [addDays_eq]
  simp only [ok, decide_eq_true_eq]
  have := euclidMod7_lt ((x.wd_ : Int) + y.count)
  omega

/-- [time.cal.wd.overview]/1 (note): the arithmetic treats the days of the
week as a circular range — adding `d₁` then `d₂` is adding `d₁ + d₂`. -/
theorem addDays_assoc (S : Storage) (x : Weekday) (d₁ d₂ : Days) :
    addDays S (addDays S x d₁) d₂ = addDays S x (d₁ + d₂) := by
  rw [addDays_eq, addDays_eq, addDays_eq]
  simp only [add_count]
  apply Weekday.ext
  rw [← Int.ofNat_inj, euclidMod7_int ((euclidMod ((x.wd_ : Int) + d₁.count) 7 : Int) + d₂.count),
    euclidMod7_int ((x.wd_ : Int) + d₁.count),
    euclidMod7_int ((x.wd_ : Int) + (d₁.count + d₂.count))]
  omega

/-- `constexpr weekday operator+(const days& x, const weekday& y)`
([time.cal.wd.nonmembers]/3): `y + x`. -/
def addDaysComm (S : Storage) (x : Days) (y : Weekday) : Weekday := addDays S y x

/-- `constexpr weekday operator-(const weekday& x, const days& y)`
([time.cal.wd.nonmembers]/4): `x + -y`. -/
def subDays (S : Storage) (x : Weekday) (y : Days) : Weekday := addDays S x (-y)

/-- `constexpr weekday& operator++()` ([time.cal.wd.members]/5 and /6):
effects `*this += days{1}`, returns `*this`. -/
def preInc (S : Storage) (x : Weekday) : Weekday := addDays S x ⟨1⟩

/-- `constexpr weekday operator++(int)` ([time.cal.wd.members]/7 and /8):
effects `++(*this)`, returns a copy of `*this` as it existed on entry. -/
def postInc (S : Storage) (x : Weekday) : Weekday × Weekday := (preInc S x, x)

/-- `constexpr weekday& operator--()` ([time.cal.wd.members]/9 and /10):
effects `*this -= days{1}`, returns `*this`. -/
def preDec (S : Storage) (x : Weekday) : Weekday := subDays S x ⟨1⟩

/-- `constexpr weekday operator--(int)` ([time.cal.wd.members]/11 and /12). -/
def postDec (S : Storage) (x : Weekday) : Weekday × Weekday := (preDec S x, x)

/-- `constexpr weekday& operator+=(const days& d)` ([time.cal.wd.members]/13 and /14):
effects `*this = *this + d`, returns `*this`. -/
def addAssign (S : Storage) (x : Weekday) (d : Days) : Weekday := addDays S x d

/-- `constexpr weekday& operator-=(const days& d)` ([time.cal.wd.members]/15 and /16):
effects `*this = *this - d`, returns `*this`. -/
def subAssign (S : Storage) (x : Weekday) (d : Days) : Weekday := subDays S x d

/-- `constexpr bool operator==(const weekday& x, const weekday& y)`
([time.cal.wd.nonmembers]/1): `x.wd_ == y.wd_`. -/
def eq (x y : Weekday) : Bool := decide (x.wd_ = y.wd_)

/-- `weekday` meets the `EqualityComparable` requirements ([time.cal.wd.overview]/1):
`operator==` is reflexive, symmetric and transitive. -/
theorem eq_refl (x : Weekday) : eq x x = true := by simp [eq]

theorem eq_symm {x y : Weekday} (h : eq x y = true) : eq y x = true := by
  simp [eq] at h ⊢; exact h.symm

theorem eq_trans {x y z : Weekday} (h1 : eq x y = true) (h2 : eq y z = true) :
    eq x z = true := by
  simp [eq] at h1 h2 ⊢; exact h1.trans h2

/-- `constexpr days operator-(const weekday& x, const weekday& y)`
([time.cal.wd.nonmembers]/5): if `x.ok()` and `y.ok()`, a value `d` in
`[days{0}, days{6}]` satisfying `y + d == x`; otherwise an unspecified value
given by the storage. -/
def diff (S : Storage) (x y : Weekday) : Days :=
  if x.ok && y.ok then ⟨(euclidMod ((x.wd_ : Int) - (y.wd_ : Int)) 7 : Int)⟩
  else S.diffUnspecified x y

/-- [time.cal.wd.nonmembers]/5: for valid operands the result is in `[0, 6]`
and satisfies `y + d == x`. -/
theorem diff_spec (S : Storage) {x y : Weekday} (hx : x.ok = true) (hy : y.ok = true) :
    0 ≤ (diff S x y).count ∧ (diff S x y).count ≤ 6 ∧
      eq (addDays S y (diff S x y)) x = true := by
  have h1 : (x.wd_ : Int) ≤ 6 := by
    have := of_decide_eq_true (p := x.wd_ ≤ 6) (by simpa [ok] using hx); omega
  have h2 : (y.wd_ : Int) ≤ 6 := by
    have := of_decide_eq_true (p := y.wd_ ≤ 6) (by simpa [ok] using hy); omega
  simp only [diff, hx, hy, Bool.and_true, ite_true]
  refine ⟨by rw [euclidMod7_int]; omega, by rw [euclidMod7_int]; have := euclidMod7_lt ((x.wd_ : Int) - (y.wd_ : Int)); omega, ?_⟩
  rw [addDays_eq]
  simp only [eq, decide_eq_true_eq]
  rw [← Int.ofNat_inj, euclidMod7_int ((y.wd_ : Int) + (euclidMod ((x.wd_ : Int) - (y.wd_ : Int)) 7 : Int)),
    euclidMod7_int ((x.wd_ : Int) - (y.wd_ : Int))]
  omega

/-- `template<class charT, class traits> operator<<(basic_ostream&, const weekday&)`
([time.cal.wd.nonmembers]/6): equivalent to
`os << (wd.ok() ? format(os.getloc(), "{:L%a}", wd) :
  format(os.getloc(), "{} is not a valid weekday", static_cast<unsigned>(wd.wd_)))`. -/
def streamOut (F : Formatter Weekday) (N : Formatter Nat) (wd : Weekday) : String :=
  if wd.ok then F.format "{:L%a}" wd
  else N.format "{} is not a valid weekday" wd.wd_

/-- `from_stream(basic_istream&, const charT* fmt, weekday&, ...)` ([time.cal.wd.nonmembers]/7 and /8):
the generic `from_stream` effects for `weekday`. -/
def fromStreamWeekday (P : Parser Weekday) := fromStream (α := Weekday) P

/- [time.cal.wd.overview]/1 (note): `weekday` is not `LessThanComparable`;
the synopsis declares no `operator<=>`, the only comparison is `operator==`. -/

/- [time.cal.wd.nonmembers]/2 and /5 (examples). -/
#guard addDays storageId monday ⟨6⟩ == sunday
#guard diff storageId sunday monday == ⟨6⟩
#guard ok (addDays storageId ⟨9⟩ ⟨0⟩) = true
#guard ok ⟨6⟩ = true && ok ⟨7⟩ = false
#guard cEncoding ⟨3⟩ = 3 && isoEncoding ⟨0⟩ = 7 && isoEncoding ⟨3⟩ = 3
#guard (postInc storageId ⟨5⟩).1 == ⟨6⟩ && (postInc storageId ⟨5⟩).2 == ⟨5⟩
#guard streamOut (⟨fun _ _ => "ok"⟩) (⟨fun _ _ => "bad"⟩) ⟨3⟩ = "ok"
#guard streamOut (⟨fun _ _ => "ok"⟩) (⟨fun _ _ => "bad"⟩) ⟨9⟩ = "bad"

end Weekday

end CppStd.Time.Part03
