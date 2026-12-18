import CppStd.Support.Part01.LimitsSyn

/-!
# [numeric.limits] Class template `numeric_limits`: general and members

`numeric_limits<T>` provides a program with information about the
implementation's representation of the arithmetic type `T`. The members
are modelled as a record over the value type `α` of `T`; each member's
"Meaningful for ..." clause is a predicate, and the specification of the
primary template and of valid specializations are predicates on records.
-/

namespace CppStd.Support.Part01

/-- The value-initialized object `T()` of a type ([dcl.init]/8) and the
value `0` ([numeric.limits.general]/3, [numeric.special]/1). -/
class ZeroSpec (α : Type) where
  /-- `T()`. -/
  zero : α
  /-- The value is `0` (or `false`). -/
  isZero : α → Prop
  zero_is : isZero zero

instance : ZeroSpec Bool := ⟨false, fun b => b = false, rfl⟩
instance : ZeroSpec Int := ⟨0, fun i => i = 0, rfl⟩

/-- Whether a value is usable as a constant expression ([expr.const]) —
`static constexpr` members shall be defined so that they are
([numeric.limits.general]/2). -/
class ConstExprSpec (α : Type) where
  isConstExpr : α → Prop

/-- [numeric.limits]: the members of `numeric_limits<T>` as a record; `α`
is the type `T`. Member functions are modelled by their result. -/
structure NumericLimits (α : Type) where
  /-- `is_specialized` -/
  is_specialized : Bool
  /-- `min()` -/
  min : α
  /-- `max()` -/
  max : α
  /-- `lowest()` -/
  lowest : α
  /-- `digits` -/
  digits : Int
  /-- `digits10` -/
  digits10 : Int
  /-- `max_digits10` -/
  max_digits10 : Int
  /-- `is_signed` -/
  is_signed : Bool
  /-- `is_integer` -/
  is_integer : Bool
  /-- `is_exact` -/
  is_exact : Bool
  /-- `radix` -/
  radix : Int
  /-- `epsilon()` -/
  epsilon : α
  /-- `round_error()` -/
  round_error : α
  /-- `min_exponent` -/
  min_exponent : Int
  /-- `min_exponent10` -/
  min_exponent10 : Int
  /-- `max_exponent` -/
  max_exponent : Int
  /-- `max_exponent10` -/
  max_exponent10 : Int
  /-- `has_infinity` -/
  has_infinity : Bool
  /-- `has_quiet_NaN` -/
  has_quiet_NaN : Bool
  /-- `has_signaling_NaN` -/
  has_signaling_NaN : Bool
  /-- `infinity()` -/
  infinity : α
  /-- `quiet_NaN()` -/
  quiet_NaN : α
  /-- `signaling_NaN()` -/
  signaling_NaN : α
  /-- `denorm_min()` -/
  denorm_min : α
  /-- `is_iec559` -/
  is_iec559 : Bool
  /-- `is_bounded` -/
  is_bounded : Bool
  /-- `is_modulo` -/
  is_modulo : Bool
  /-- `traps` -/
  traps : Bool
  /-- `tinyness_before` -/
  tinyness_before : Bool
  /-- `round_style` -/
  round_style : FloatRoundStyle

/-! ### Members -/

/-- The `static constexpr` member functions ([numeric.limits.members]). -/
inductive ValMember where
  | min | max | lowest | epsilon | round_error | infinity | quiet_NaN | signaling_NaN | denorm_min
  deriving Repr, DecidableEq, Inhabited

/-- The `static constexpr int` data members. -/
inductive IntMember where
  | digits | digits10 | max_digits10 | radix | min_exponent | min_exponent10 | max_exponent | max_exponent10
  deriving Repr, DecidableEq, Inhabited

/-- The `static constexpr bool` data members. -/
inductive BoolMember where
  | is_specialized | is_signed | is_integer | is_exact | has_infinity | has_quiet_NaN
  | has_signaling_NaN | is_iec559 | is_bounded | is_modulo | traps | tinyness_before
  deriving Repr, DecidableEq, Inhabited

/-- Every member of `numeric_limits` ([numeric.limits.general] synopsis). -/
inductive Member where
  | val (m : ValMember) | int (m : IntMember) | bool (m : BoolMember) | round_style
  deriving Repr, DecidableEq, Inhabited

/-- The value of a member. -/
inductive MemberVal (α : Type) where
  /-- A value of `T`. -/
  | val (a : α)
  /-- An `int` value. -/
  | int (i : Int)
  /-- A `bool` value. -/
  | bool (b : Bool)
  /-- A `float_round_style` value. -/
  | style (s : FloatRoundStyle)
  deriving Repr

/-- The list of member functions, each of which is signal-safe
([numeric.limits.members]/1). -/
def memberFunctions : List ValMember :=
  [.min, .max, .lowest, .epsilon, .round_error, .infinity, .quiet_NaN, .signaling_NaN, .denorm_min]

/-- [numeric.limits.members]/1: every member function is signal-safe
([support.signal]); `SignalSafe f` says that `f` may be called from a signal
handler. -/
def MemberFnsSignalSafe (SignalSafe : ValMember → Prop) : Prop := ∀ f ∈ memberFunctions, SignalSafe f

theorem MemberFnsSignalSafe_iff (SignalSafe : ValMember → Prop) :
    MemberFnsSignalSafe SignalSafe ↔ ∀ f, SignalSafe f := by
  constructor
  · intro h f; exact h f (by cases f <;> decide)
  · intro h f hf; exact h f

/-- The value of a member of a `numeric_limits` record. -/
def NumericLimits.get (L : NumericLimits α) : Member → MemberVal α
  | .val m => match m with
    | .min => .val L.min | .max => .val L.max | .lowest => .val L.lowest
    | .epsilon => .val L.epsilon | .round_error => .val L.round_error
    | .infinity => .val L.infinity | .quiet_NaN => .val L.quiet_NaN
    | .signaling_NaN => .val L.signaling_NaN | .denorm_min => .val L.denorm_min
  | .int m => match m with
    | .digits => .int L.digits | .digits10 => .int L.digits10 | .max_digits10 => .int L.max_digits10
    | .radix => .int L.radix | .min_exponent => .int L.min_exponent
    | .min_exponent10 => .int L.min_exponent10 | .max_exponent => .int L.max_exponent
    | .max_exponent10 => .int L.max_exponent10
  | .bool m => match m with
    | .is_specialized => .bool L.is_specialized | .is_signed => .bool L.is_signed
    | .is_integer => .bool L.is_integer | .is_exact => .bool L.is_exact
    | .has_infinity => .bool L.has_infinity | .has_quiet_NaN => .bool L.has_quiet_NaN
    | .has_signaling_NaN => .bool L.has_signaling_NaN | .is_iec559 => .bool L.is_iec559
    | .is_bounded => .bool L.is_bounded | .is_modulo => .bool L.is_modulo
    | .traps => .bool L.traps | .tinyness_before => .bool L.tinyness_before
  | .round_style => .style L.round_style

/-- A member value is `0` or `false` ([numeric.special]/1). -/
def MemberVal.isZeroOrFalse (Z : ZeroSpec α) : MemberVal α → Prop
  | .val a => Z.isZero a
  | .int i => i = 0
  | .bool b => b = false
  | .style s => s = .round_toward_zero

/-! ### "Meaningful for ..." ([numeric.limits.members]) -/

/-- [numeric.limits.members]: the "Meaningful for all specializations in
which ..." clauses, per member. `isFP` states that `T` is a floating-point
type. -/
def NumericLimits.meaningful (L : NumericLimits α) (isFP : Prop) : Member → Prop
  | .val .min => L.is_bounded = true ∨ (L.is_bounded = false ∧ L.is_signed = false)
  | .val .max | .val .lowest => L.is_bounded = true
  | .val .epsilon | .val .round_error | .val .denorm_min => isFP
  | .val .infinity => L.has_infinity = true
  | .val .quiet_NaN => L.has_quiet_NaN = true
  | .val .signaling_NaN => L.has_signaling_NaN = true
  | .int .digits => True
  | .int .digits10 => L.is_bounded = true
  | .int .max_digits10 => isFP
  | .int .radix => True
  | .int .min_exponent | .int .min_exponent10 | .int .max_exponent | .int .max_exponent10 => isFP
  | .bool .is_specialized => True
  | .bool .is_signed | .bool .is_integer | .bool .is_exact => True
  | .bool .has_infinity | .bool .has_quiet_NaN | .bool .has_signaling_NaN => isFP
  | .bool .is_iec559 => isFP
  | .bool .is_bounded | .bool .is_modulo | .bool .traps => True
  | .bool .tinyness_before => isFP
  | .round_style => isFP

/-! ### The primary template ([numeric.limits.general]/3) -/

/-- The primary template: all data members are value-initialized and all
member functions return a value-initialized object ([numeric.limits.general]/3).
`is_specialized` is `false`. -/
def defaultLimits (α : Type) (Z : ZeroSpec α) : NumericLimits α where
  is_specialized := false
  min := Z.zero
  max := Z.zero
  lowest := Z.zero
  digits := 0
  digits10 := 0
  max_digits10 := 0
  is_signed := false
  is_integer := false
  is_exact := false
  radix := 0
  epsilon := Z.zero
  round_error := Z.zero
  min_exponent := 0
  min_exponent10 := 0
  max_exponent := 0
  max_exponent10 := 0
  has_infinity := false
  has_quiet_NaN := false
  has_signaling_NaN := false
  infinity := Z.zero
  quiet_NaN := Z.zero
  signaling_NaN := Z.zero
  denorm_min := Z.zero
  is_iec559 := false
  is_bounded := false
  is_modulo := false
  traps := false
  tinyness_before := false
  round_style := .round_toward_zero

/-- [numeric.limits.general]/3: every member of the primary template is
value-initialized (hence zero or false, as the note says). -/
theorem defaultLimits_value_initialized (α : Type) (Z : ZeroSpec α) (m : Member) :
    (defaultLimits α Z).get m |>.isZeroOrFalse Z := by
  cases m with
  | val m => cases m <;> simp [NumericLimits.get, MemberVal.isZeroOrFalse, defaultLimits, Z.zero_is]
  | int m => cases m <;> simp [NumericLimits.get, MemberVal.isZeroOrFalse, defaultLimits]
  | bool m => cases m <;> simp [NumericLimits.get, MemberVal.isZeroOrFalse, defaultLimits]
  | round_style => rfl

/-- [numeric.limits.general]/3: `numeric_limits<T>::is_specialized` is `false`
for the primary template. -/
theorem defaultLimits_not_specialized (α : Type) (Z : ZeroSpec α) :
    (defaultLimits α Z).is_specialized = false := rfl

/-! ### Valid specializations -/

/-- [numeric.limits.general]/2, /4–6, [numeric.special]/1 and the members'
"shall" clauses: what makes a `numeric_limits` record a valid specialization
for an arithmetic type `T` with value-initialized object `Z`, with constant
expressions `C`. -/
structure ValidSpecialization (α : Type) (Z : ZeroSpec α) (C : ConstExprSpec α) (L : NumericLimits α)
    (isFP : Prop) where
  /-- [numeric.limits.general]/2: members declared `static constexpr` are
  usable as constant expressions. -/
  constexpr : ∀ m : Member, match L.get m with
    | .val a => C.isConstExpr a | .int _i => True | .bool _b => True | .style _s => True
  /-- [numeric.limits.general]/4: `is_specialized` is `true`. -/
  specialized : L.is_specialized = true
  /-- [numeric.special]/1: any value that is not meaningful is `0` or `false`. -/
  unmeaningful_zero : ∀ m : Member, ¬ L.meaningful isFP m → (L.get m).isZeroOrFalse Z
  /-- [numeric.limits.members] `has_infinity`: `true` whenever `is_iec559`. -/
  has_infinity_iec559 : L.is_iec559 = true → L.has_infinity = true
  /-- `has_quiet_NaN`: `true` whenever `is_iec559`. -/
  has_quiet_NaN_iec559 : L.is_iec559 = true → L.has_quiet_NaN = true
  /-- `has_signaling_NaN`: `true` whenever `is_iec559`. -/
  has_signaling_NaN_iec559 : L.is_iec559 = true → L.has_signaling_NaN = true
  /-- `round_style`: specializations for integer types return
  `round_toward_zero`. -/
  integer_round_style : L.is_integer = true → L.round_style = .round_toward_zero
  /-- `is_exact`: all integer types are exact. -/
  integer_is_exact : L.is_integer = true → L.is_exact = true
  /-- `infinity()`: required in specializations for which `is_iec559`. -/
  infinity_required : L.is_iec559 = true → L.meaningful isFP (.val .infinity)
  /-- `quiet_NaN()`: required in specializations for which `is_iec559`. -/
  quiet_NaN_required : L.is_iec559 = true → L.meaningful isFP (.val .quiet_NaN)
  /-- `signaling_NaN()`: required in specializations for which `is_iec559`. -/
  signaling_NaN_required : L.is_iec559 = true → L.meaningful isFP (.val .signaling_NaN)

/-- [numeric.limits.general]/5: the members of the specialization for `cv T`
equal those for `T`. -/
def cvEqualToUnqualified (Lcv L : NumericLimits α) : Prop := ∀ m : Member, Lcv.get m = L.get m

/-- [numeric.limits.general]/6: a type has no specialization. -/
def NoSpecialization (hasSpec : Prop) : Prop := ¬ hasSpec

/-- [numeric.limits.general]/4–6: the `numeric_limits` specializations of an
implementation, for every arithmetic type, its cv-qualified variants, and no
specialization for non-arithmetic standard types. -/
structure NumericLimitsImpl (hasSpec : CV → CppType → Prop) where
  /-- The value type standing for each fundamental type (`Int` for integer
  types, `Rat` for floating-point types, `Bool` for `bool`). -/
  valueType : Fundamental → Type
  /-- Value-initialized object of each value type. -/
  zeroSpec : (t : Fundamental) → ZeroSpec (valueType t)
  /-- Constant expressions of each value type. -/
  constSpec : (t : Fundamental) → ConstExprSpec (valueType t)
  /-- [numeric.limits.general]/4: a specialization for each arithmetic type. -/
  limits : (t : Fundamental) → NumericLimits (valueType t)
  /-- Each arithmetic type's specialization is valid; `valueType t` is
  floating-point iff `t` is. -/
  arith_valid : ∀ t, t.isArithmetic →
    ValidSpecialization (valueType t) (zeroSpec t) (constSpec t) (limits t) (t.isFloatingPoint = true)
  /-- [numeric.limits.general]/5: members on `cv T` equal members on `T`
  (`hasSpec (cv T)` says `Lcv` is the specialization for `cv T`). -/
  cv_equal : ∀ (cv : CV) (t : Fundamental) (Lcv : NumericLimits (valueType t)),
      hasSpec cv (.fundamental t) → cvEqualToUnqualified Lcv (limits t)
  /-- [numeric.limits.general]/6: non-arithmetic standard types such as
  `complex<T>` have no specialization. -/
  no_nonarith_spec : ∀ T, ¬ T.isArithmetic → ∀ cv, NoSpecialization (hasSpec cv T)

/-- `is_specialized` is `true` for the specialization of every arithmetic
type ([numeric.limits.general]/4). -/
theorem NumericLimitsImpl.arith_specialized (N : NumericLimitsImpl hasSpec) {t : Fundamental}
    (h : t.isArithmetic) : (N.limits t).is_specialized = true := (N.arith_valid t h).specialized

/-- Integer types round toward zero and are exact. -/
theorem NumericLimitsImpl.integer_round_toward_zero (N : NumericLimitsImpl hasSpec) {t : Fundamental}
    (h : t.isArithmetic) (hi : (N.limits t).is_integer = true) :
    (N.limits t).round_style = .round_toward_zero := (N.arith_valid t h).integer_round_style hi

/-- `is_iec559` implies the `has_*` members ([numeric.limits.members]). -/
theorem NumericLimitsImpl.iec559_has_infinity (N : NumericLimitsImpl hasSpec) {t : Fundamental}
    (h : t.isArithmetic) (hi : (N.limits t).is_iec559 = true) : (N.limits t).has_infinity = true :=
  (N.arith_valid t h).has_infinity_iec559 hi

end CppStd.Support.Part01
