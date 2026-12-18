import CppStd.Core

/-!
# [limits.syn], [round.style]

Synopsis of `<limits>` and the rounding-style enumeration.
-/

namespace CppStd.Support.Part01

/-! ## [limits.syn] Header `<limits>` synopsis -/

/-- Declarations of the header `<limits>` ([limits.syn]). -/
inductive LimitsDecl where
  /-- `enum float_round_style` ([round.style]). -/
  | float_round_style
  /-- `template<class T> class numeric_limits;` ([numeric.limits]). -/
  | primary
  /-- `template<class T> class numeric_limits<cv T>;` -/
  | cvSpec (cv : CV)
  /-- `template<> class numeric_limits<T>;` for a fundamental type `T`. -/
  | explicitSpec (t : Fundamental)
  deriving Repr, DecidableEq

/-- The synopsis of `<limits>`: all declarations freestanding. -/
def limitsSyn : List LimitsDecl :=
  [.float_round_style, .primary, .cvSpec CV.c, .cvSpec CV.v, .cvSpec CV.cv] ++
    [.bool, .char, .signedChar, .unsignedChar, .char8T, .char16T, .char32T, .wcharT,
     .short, .int, .long, .longLong, .unsignedShort, .unsignedInt, .unsignedLong,
     .unsignedLongLong, .float, .double, .longDouble].map LimitsDecl.explicitSpec

/-- The types with an explicit specialization in the synopsis: every
standard arithmetic type ([basic.fundamental]/1–2, 11–12) except the extended
integer and floating-point types. -/
def explicitlySpecialized : Fundamental → Bool
  | .bool | .char | .signedChar | .unsignedChar | .char8T | .char16T | .char32T | .wcharT
    | .short | .int | .long | .longLong | .unsignedShort | .unsignedInt | .unsignedLong
    | .unsignedLongLong | .float | .double | .longDouble => true
  | _ => false

/-- `explicitlySpecialized` enumerates exactly the explicit specializations
of the synopsis. -/
theorem explicitlySpecialized_iff (t : Fundamental) :
    explicitlySpecialized t = true ↔ limitsSyn.contains (.explicitSpec t) = true := by
  cases t <;> first | rfl | (simp [explicitlySpecialized]; rfl)

/-- Every explicitly specialized type is arithmetic ([limits.syn],
[basic.fundamental]). -/
theorem explicitlySpecialized_arithmetic (t : Fundamental) (h : explicitlySpecialized t) :
    t.isArithmetic := by
  revert h
  cases t <;> first | decide | simp [explicitlySpecialized]

-- The synopsis declares the primary template, the cv-qualified
-- specializations and an explicit specialization for `bool` ([limits.syn]).
#guard limitsSyn.contains .primary
#guard limitsSyn.contains (.cvSpec CV.cv)
#guard limitsSyn.contains (.explicitSpec .bool)
#guard (!explicitlySpecialized (.extFloat 0)) = true

/-! ## [round.style] Enum `float_round_style` -/

/-- `std::float_round_style` ([round.style]). -/
inductive FloatRoundStyle where
  | round_indeterminate | round_toward_zero | round_to_nearest
  | round_toward_infinity | round_toward_neg_infinity
  deriving Repr, DecidableEq, Inhabited

/-- The enumerator values of the synopsis. -/
def FloatRoundStyle.toInt : FloatRoundStyle → Int
  | round_indeterminate => -1
  | round_toward_zero => 0
  | round_to_nearest => 1
  | round_toward_infinity => 2
  | round_toward_neg_infinity => 3

#guard FloatRoundStyle.toInt .round_to_nearest = 1
#guard FloatRoundStyle.toInt .round_indeterminate = -1

/-! ### Meaning of the values ([round.style]/1) -/

variable {α : Type} [LT α] [LE α]

/-- A set of representable values of a floating-point type with a total
order, as needed to state the rounding styles: the values are a predicate on
an ordered type, `dist` is the distance between two values, and the order
facts the uniqueness of results needs. -/
structure RepValues (α : Type) [LT α] [LE α] where
  /-- The representable values. -/
  rep : α → Prop
  /-- Distance `|x - y|`. -/
  dist : α → α → α
  /-- Zero is representable (every floating-point type represents zero). -/
  zero : α
  zero_rep : rep zero
  /-- Antisymmetry of the order. -/
  antisymm : ∀ a b : α, a ≤ b → b ≤ a → a = b
  /-- Irreflexivity of the strict order. -/
  lt_irrefl : ∀ a : α, ¬ a < a
  /-- `¬ a < b` implies `b ≤ a`. -/
  not_lt : ∀ a b : α, ¬ a < b → b ≤ a

/-- "The rounding style is toward zero" ([round.style]/1): the rounded value
is representable and no representable value that does not exceed the exact
value in magnitude lies strictly between the exact value and the rounded
value. -/
def RoundsTowardZero (R : RepValues α) (r : α → α) : Prop :=
  ∀ x, R.rep (r x) ∧
    ∀ y, R.rep y → R.dist y x < R.dist (r x) x → R.dist (r x) x < R.dist y (R.zero)

/-- "The rounding style is to the nearest representable value; if there are
two equally near such values, the one with an even least significant digit is
chosen" ([round.style]/1). `even` is the parity of the least significant
digit of a representable value. -/
def RoundsToNearest (R : RepValues α) (even : α → Prop) (r : α → α) : Prop :=
  ∀ x, R.rep (r x) ∧
    (∀ y, R.rep y → R.dist (r x) x < R.dist y x → False) ∧
    ∀ y, R.rep y → R.dist y x = R.dist (r x) x → y ≠ r x → even (r x)

/-- "The rounding style is toward infinity" ([round.style]/1): the rounded
value is representable, at least the exact value, and no larger
representable value is smaller. -/
def RoundsTowardInfinity (R : RepValues α) (r : α → α) : Prop :=
  ∀ x, R.rep (r x) ∧ x ≤ r x ∧ ∀ y, R.rep y → x ≤ y → r x ≤ y

/-- "The rounding style is toward negative infinity" ([round.style]/1). -/
def RoundsTowardNegInfinity (R : RepValues α) (r : α → α) : Prop :=
  ∀ x, R.rep (r x) ∧ r x ≤ x ∧ ∀ y, R.rep y → y ≤ x → y ≤ r x

/-- The meaning of each enumerator: `Meaning s R r` says `r` rounds with
style `s`. `round_indeterminate` imposes no condition ("if the rounding style
is indeterminable"). -/
def RoundingStyleMeaning (R : RepValues α) (even : α → Prop) (s : FloatRoundStyle)
    (r : α → α) : Prop :=
  match s with
  | .round_indeterminate => True
  | .round_toward_zero => RoundsTowardZero R r
  | .round_to_nearest => RoundsToNearest R even r
  | .round_toward_infinity => RoundsTowardInfinity R r
  | .round_toward_neg_infinity => RoundsTowardNegInfinity R r

/-- Rounding toward infinity determines the result uniquely. -/
theorem RoundsTowardInfinity_unique (R : RepValues α) {r r' : α → α}
    (h : RoundsTowardInfinity R r) (h' : RoundsTowardInfinity R r') (x : α) : r x = r' x :=
  R.antisymm _ _ ((h x).2.2 (r' x) (h' x).1 (h' x).2.1) ((h' x).2.2 (r x) (h x).1 (h x).2.1)

/-- Rounding toward negative infinity determines the result uniquely. -/
theorem RoundsTowardNegInfinity_unique (R : RepValues α) {r r' : α → α}
    (h : RoundsTowardNegInfinity R r) (h' : RoundsTowardNegInfinity R r') (x : α) : r x = r' x :=
  R.antisymm _ _ ((h' x).2.2 (r x) (h x).1 (h x).2.1) ((h x).2.2 (r' x) (h' x).1 (h' x).2.1)

/-- Rounding to nearest determines the result unless another representable
value is equally near (a tie). -/
theorem RoundsToNearest_unique (R : RepValues α) {even : α → Prop} {r r' : α → α}
    (h : RoundsToNearest R even r) (h' : RoundsToNearest R even r') (x : α)
    (ht : ∀ y, R.rep y → R.dist y x = R.dist (r x) x → y = r x) : r x = r' x :=
  (ht (r' x) (h' x).1 (R.antisymm _ _ (R.not_lt _ _ ((h x).2.1 (r' x) (h' x).1))
    (R.not_lt _ _ ((h' x).2.1 (r x) (h x).1)))).symm

/-! ### Concrete checks: rounding to integers -/

/-- Round a rational to the nearest integer, ties to even ([round.style]/1:
"if there are two equally near such values, the one with an even least
significant digit is chosen"). -/
def roundHalfEven (x : Rat) : Rat :=
  let f := x.floor
  let d := x - (f : Rat)
  if d < 1/2 then f
  else if d > 1/2 then f + 1
  else if f % 2 = 0 then f else f + 1

-- Half-integer values round to the even integer.
#guard roundHalfEven (5/2) = 2
#guard roundHalfEven (7/2) = 4
#guard roundHalfEven (3/2) = 2
#guard roundHalfEven (1/2) = 0
#guard roundHalfEven (-5/2) = -2
#guard roundHalfEven (-7/2) = -4
-- Values that are not ties round to the nearest integer.
#guard roundHalfEven (13/5) = 3
#guard roundHalfEven (-13/5) = -3
#guard roundHalfEven 2 = 2

/-- Round a rational toward zero. -/
def roundTowardZero (x : Rat) : Rat :=
  if 0 ≤ x then x.floor else -(-x).floor

#guard roundTowardZero (13/5) = 2
#guard roundTowardZero (-13/5) = -2
#guard roundTowardZero 2 = 2
#guard roundTowardZero (-2) = -2

/-- Round a rational toward (positive) infinity. -/
def roundUp (x : Rat) : Rat := -(-x).floor

#guard roundUp (13/5) = 3
#guard roundUp (-13/5) = -2
#guard roundUp 2 = 2

/-- Round a rational toward negative infinity. -/
def roundDown (x : Rat) : Rat := x.floor

#guard roundDown (13/5) = 2
#guard roundDown (-13/5) = -3
#guard roundDown 2 = 2

-- `round_to_nearest` lies between `round_toward_neg_infinity` and
-- `round_toward_infinity`.
#guard roundDown (13/5) ≤ roundHalfEven (13/5) ∧ roundHalfEven (13/5) ≤ roundUp (13/5)

end CppStd.Support.Part01
