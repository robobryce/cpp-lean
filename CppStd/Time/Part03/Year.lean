import CppStd.Time.Part03.Prelim

/-!
# [time.cal.year] Class `year`
-/

namespace CppStd.Time.Part03

/-- `std::chrono::year` ([time.cal.year.overview]/1): represents a year in
the civil calendar; its exposition-only member `y_` has type `short`. -/
structure Year where
  /-- exposition-only `y_` -/
  y_ : Int
  deriving Repr, DecidableEq, Inhabited

/-- The implementation choices that `year`'s members depend on: how an
`int` is truncated to fit into the unspecified internal storage
([time.cal.year.overview]/1, [time.cal.year.members]/1), and how an
`unsigned long long` literal is converted to `int` ([time.cal.year.nonmembers]/10,
[conv.integral]). -/
structure Year.Storage where
  /-- Conversion of an `int` to the stored `short`. -/
  trunc : Int → Int
  /-- [time.cal.year.members]/1: the value held is `y` when
  `y` is in `[-32767, 32767]`. -/
  inRange : ∀ y, -32767 ≤ y → y ≤ 32767 → trunc y = y
  /-- `static_cast<int>` of an `unsigned long long`. -/
  staticCastInt : Nat → Int
  /-- [conv.integral]/2: in-range values are preserved. -/
  staticCastInt_inRange : ∀ n : Nat, (n : Int) ≤ 2147483647 → staticCastInt n = n

/-- A storage whose truncation is the identity: a legal choice, used by the
examples below. -/
def Year.storageId : Year.Storage where
  trunc := id
  inRange := fun _ _ _ => rfl
  staticCastInt := fun n => n
  staticCastInt_inRange := fun _ _ => rfl

namespace Year

/-- [time.cal.year.members]/19: `year{-32767}`. -/
def min : Year := ⟨-32767⟩

/-- [time.cal.year.members]/20: `year{32767}`. -/
def max : Year := ⟨32767⟩

/-- `constexpr explicit year(int y)` ([time.cal.year.members]/1):
`y_` is initialized with `y`, as stored. -/
def ofInt (S : Storage) (y : Int) : Year := ⟨S.trunc y⟩

/-- [time.cal.year.members]/1: for `y` in `[-32767, 32767]` the value held is `y`. -/
theorem ofInt_inRange (S : Storage) (y : Int) (h1 : -32767 ≤ y) (h2 : y ≤ 32767) :
    ofInt S y = Year.mk y := by unfold ofInt; rw [S.inRange y h1 h2]

/-- `constexpr bool ok() const` ([time.cal.year.members]/18):
`min().y_ <= y_ && y_ <= max().y_`. -/
def ok (y : Year) : Bool := min.y_ ≤ y.y_ && y.y_ ≤ max.y_

/-- `constexpr explicit operator int() const` ([time.cal.year.members]/17):
returns `y_`. -/
def toInt (y : Year) : Int := y.y_

/-- The state after `++y_` ([time.cal.year.members]/2), i.e. the increment
stored in the internal storage. -/
def incState (S : Storage) (y : Year) : Year := ⟨S.trunc (y.y_ + 1)⟩

/-- The state after `--y_` ([time.cal.year.members]/6). -/
def decState (S : Storage) (y : Year) : Year := ⟨S.trunc (y.y_ - 1)⟩

/-- `constexpr year& operator++()` ([time.cal.year.members]/2 and /3):
effects `++y_`, returns `*this`; the result is the new state. -/
def preInc (S : Storage) (y : Year) : Year := incState S y

/-- `constexpr year operator++(int)` ([time.cal.year.members]/4 and /5):
effects `++(*this)`, returns a copy of `*this` as it existed on entry. The
result pairs the new state with the returned copy. -/
def postInc (S : Storage) (y : Year) : Year × Year := (incState S y, y)

/-- `constexpr year& operator--()` ([time.cal.year.members]/6 and /7). -/
def preDec (S : Storage) (y : Year) : Year := decState S y

/-- `constexpr year operator--(int)` ([time.cal.year.members]/8 and /9). -/
def postDec (S : Storage) (y : Year) : Year × Year := (decState S y, y)

/-- `constexpr year operator+(const year& x, const years& y)`
([time.cal.year.nonmembers]/3): `year{int{x} + static_cast<int>(y.count())}`. -/
def addYears (S : Storage) (x : Year) (y : Years) : Year := ofInt S (x.y_ + y.count)

/-- `constexpr year operator-(const year& x, const years& y)`
([time.cal.year.nonmembers]/5): `x + -y`. -/
def subYears (S : Storage) (x : Year) (y : Years) : Year := addYears S x (-y)

/-- `constexpr year& operator+=(const years& y)` ([time.cal.year.members]/10 and /11):
effects `*this = *this + y`, returns `*this`. -/
def addAssign (S : Storage) (y : Year) (dy : Years) : Year := addYears S y dy

/-- `constexpr year& operator-=(const years& y)` ([time.cal.year.members]/12 and /13):
effects `*this = *this - y`, returns `*this`. -/
def subAssign (S : Storage) (y : Year) (dy : Years) : Year := subYears S y dy

/-- `constexpr year operator+() const` ([time.cal.year.members]/14):
returns `*this`. -/
def unaryPlus (y : Year) : Year := y

/-- `constexpr year operator-() const` ([time.cal.year.members]/15):
returns `year{-y_}`. -/
def neg (S : Storage) (y : Year) : Year := ofInt S (-y.y_)

/-- `constexpr bool is_leap() const` ([time.cal.year.members]/16):
`y_ % 4 == 0 && (y_ % 100 != 0 || y_ % 400 == 0)`. -/
def isLeap (y : Year) : Bool := isLeapYear y.y_

/-- `constexpr bool operator==(const year& x, const year& y)`
([time.cal.year.nonmembers]/1): `int{x} == int{y}`. -/
def eq (x y : Year) : Bool := decide (x.y_ = y.y_)

/-- `constexpr strong_ordering operator<=>(const year& x, const year& y)`
([time.cal.year.nonmembers]/2): `int{x} <=> int{y}`. -/
def cmp (x y : Year) : Ord := TotalOrder.int.cmp x.y_ y.y_

/-- `constexpr year operator+(const years& x, const year& y)`
([time.cal.year.nonmembers]/4): `y + x`. -/
def addYearsComm (S : Storage) (x : Years) (y : Year) : Year := addYears S y x

/-- `years` is the difference type of `year`:
`constexpr years operator-(const year& x, const year& y)`
([time.cal.year.nonmembers]/6): `years{int{x} - int{y}}`. -/
def diff (x y : Year) : Years := ⟨x.y_ - y.y_⟩

/-- `year` meets the `LessThanComparable` requirements
([time.cal.year.overview]/1, [cpp17.lessthancomparable]): `int{x} <=> int{y}`
is a strict weak order. -/
def swo : SWO Year := TotalOrder.int.transport toInt

/-- The draft's `operator<=>` is the comparison of this strict weak order. -/
theorem cmp_swo (x y : Year) : cmp x y = swo.cmp x y := rfl

theorem cmp_lt {x y : Year} : cmp x y = .lt ↔ x.y_ < y.y_ := by
  rw [show cmp x y = TotalOrder.int.cmp x.y_ y.y_ from rfl]; exact SWO.cmp_lt TotalOrder.int.toSWO

theorem cmp_gt {x y : Year} : cmp x y = .gt ↔ y.y_ < x.y_ := by
  rw [show cmp x y = TotalOrder.int.cmp x.y_ y.y_ from rfl]; exact TotalOrder.int.cmp_gt_iff_lt (a := x.y_) (b := y.y_)

/-- `operator==` and `operator<=>` agree: `x == y` exactly when `x <=> y` is
`equal` (the consistency required of `EqualityComparable` with
`LessThanComparable`, [cpp17.equalitycomparable]). -/
@[simp] theorem eq_iff_cmp_eq (x y : Year) : eq x y = true ↔ cmp x y = .eq := by
  rw [show cmp x y = TotalOrder.int.cmp x.y_ y.y_ from rfl]
  simp only [eq, decide_eq_true_eq, TotalOrder.cmp_eq_iff_eq]

/-- `operator==` is reflexive, symmetric and transitive. -/
theorem eq_refl (x : Year) : eq x x = true := by simp [eq]

theorem eq_symm {x y : Year} (h : eq x y = true) : eq y x = true := by
  simp [eq] at h ⊢; exact h.symm

theorem eq_trans {x y z : Year} (h1 : eq x y = true) (h2 : eq y z = true) :
    eq x z = true := by
  simp [eq] at h1 h2 ⊢; exact h1.trans h2

/-- `operator<=>` is irreflexive. -/
theorem cmp_irrefl (x : Year) : cmp x x = .eq := by
  rw [show cmp x x = TotalOrder.int.cmp x.y_ x.y_ from rfl]; exact TotalOrder.int.cmp_refl _

/-- `operator<=>` is transitive. -/
theorem cmp_trans {x y z : Year} (h1 : cmp x y = .lt) (h2 : cmp y z = .lt) :
    cmp x z = .lt := by
  simp only [cmp_lt] at h1 h2 ⊢; exact Int.lt_trans h1 h2

/-- Values that are not ordered either way by `operator<=>` are equal. -/
theorem eq_of_incomp {x y : Year} (h1 : cmp x y ≠ .lt) (h2 : cmp y x ≠ .lt) :
    x = y := by
  have h1' : ¬ x.y_ < y.y_ := fun h => h1 (cmp_lt.mpr h)
  have h2' : ¬ y.y_ < x.y_ := fun h => h2 (cmp_lt.mpr h)
  match Int.lt_trichotomy x.y_ y.y_ with
  | Or.inl h => exact absurd h h1'
  | Or.inr (Or.inl h) => exact congrArg Year.mk h
  | Or.inr (Or.inr h) => exact absurd h h2'

/-- The range `ok()` accepts is exactly `[min(), max()]`
([time.cal.year.members]/18). -/
theorem ok_iff (y : Year) : ok y = true ↔ min.y_ ≤ y.y_ ∧ y.y_ ≤ max.y_ := by
  by_cases h1 : min.y_ ≤ y.y_ <;> by_cases h2 : y.y_ ≤ max.y_ <;> simp [Year.ok, h1, h2]

/-- `min()` and `max()` are valid ([time.cal.year.members]/19 and /20). -/
theorem min_ok : ok min = true := by decide
theorem max_ok : ok max = true := by decide

/-- `ok()` holds for every in-range value of the constructor. -/
theorem ofInt_ok (S : Storage) (y : Int) (h1 : -32767 ≤ y) (h2 : y ≤ 32767) :
    ok (ofInt S y) = true := by
  rw [ofInt_inRange S y h1 h2]
  exact (ok_iff (Year.mk y)).mpr ⟨h1, h2⟩

/-- Every value of `year` that is in range is representable ([time.cal.year.overview]/1:
"it can represent values in the range [min(), max()]"). -/
theorem exists_ofInt (S : Storage) (y : Year) (h : ok y = true) : ofInt S y.y_ = y := by
  rw [ofInt_inRange S y.y_ ((ok_iff y).mp h).1 ((ok_iff y).mp h).2]

/-- `template<class charT, class traits> operator<<(basic_ostream&, const year&)`
([time.cal.year.nonmembers]/7): equivalent to
`os << (y.ok() ? format("{:%Y}", y) : format("{:%Y} is not a valid year", y))`. -/
def streamOut (F : Formatter Year) (y : Year) : String :=
  if y.ok then F.format "{:%Y}" y else F.format "{:%Y} is not a valid year" y

/-- `from_stream(basic_istream&, const charT* fmt, year&, ...)` ([time.cal.year.nonmembers]/8 and /9):
the generic `from_stream` effects for `year`. -/
def fromStreamYear (P : Parser Year) := fromStream (α := Year) P

/-- `constexpr chrono::year operator""y(unsigned long long y)`
([time.cal.year.nonmembers]/10): `year{static_cast<int>(y)}`. -/
def ofLiteral (S : Storage) (y : Nat) : Year := ofInt S (S.staticCastInt y)

/-- [time.cal.year.nonmembers]/10 for in-range literals. -/
theorem ofLiteral_inRange (S : Storage) (y : Nat) (h : (y : Int) ≤ 32767) :
    ofLiteral S y = ⟨(y : Int)⟩ := by
  unfold ofLiteral ofInt
  rw [S.staticCastInt_inRange y (by omega), S.inRange (y : Int) (by omega) (by omega)]

end Year

/-! ## Checks for [time.cal.year] -/

namespace Year

/- [time.cal.year.members]/16 (leap years of the Gregorian rule). -/
#guard isLeap ⟨2000⟩ = true
#guard isLeap ⟨1900⟩ = false
#guard isLeap ⟨2019⟩ = false
#guard isLeap ⟨2020⟩ = true
#guard isLeap ⟨-4⟩ = true

/- [time.cal.year.overview]/1: `year` participates in basic arithmetic with
`years` objects representing a difference between two `year` objects. -/
#guard diff ⟨2020⟩ ⟨2019⟩ == ⟨1⟩
#guard addYears storageId ⟨2019⟩ ⟨1⟩ == ⟨2020⟩
#guard subYears storageId ⟨2020⟩ ⟨1⟩ == ⟨2019⟩
#guard (postInc storageId ⟨2019⟩).1 == ⟨2020⟩ && (postInc storageId ⟨2019⟩).2 == ⟨2019⟩
#guard (postDec storageId ⟨2020⟩).1 == ⟨2019⟩ && (postDec storageId ⟨2020⟩).2 == ⟨2020⟩
#guard neg storageId ⟨5⟩ == ⟨-5⟩
#guard unaryPlus ⟨5⟩ == ⟨5⟩
#guard toInt ⟨-32767⟩ = -32767
#guard ok ⟨32767⟩ = true && ok ⟨-32767⟩ = true && ok ⟨32768⟩ = false
#guard cmp ⟨2020⟩ ⟨2019⟩ = .gt && cmp ⟨2019⟩ ⟨2019⟩ = .eq && cmp ⟨2018⟩ ⟨2019⟩ = .lt
#guard eq ⟨2019⟩ ⟨2019⟩ = true && eq ⟨2019⟩ ⟨2020⟩ = false
#guard streamOut (⟨fun _ _ => "ok"⟩) ⟨2019⟩ = "ok"
#guard streamOut (⟨fun s _ => s⟩) ⟨32768⟩ = "{:%Y} is not a valid year"
#guard ofLiteral storageId 2019 == ⟨2019⟩

end Year

end CppStd.Time.Part03
