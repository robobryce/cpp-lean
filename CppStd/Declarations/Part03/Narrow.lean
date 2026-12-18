import CppStd.Declarations.Part03.GeneralSem

/-!
# Narrowing conversions ([dcl.init.list]/7) and bit-field initialization

The definition of a narrowing conversion is an executable predicate on a
source expression, its type and a destination type, with the implementation's
integer widths and floating-point ranks as parameters.
-/

namespace CppStd.Declarations.Part03

/-! ## Arithmetic helpers -/

/-- Number of factors of 2 in `n` (`0` for `n = 0`). -/
def trailingZeros (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 1 then 0 else 1 + trailingZeros ((n + 1) / 2)
termination_by n
decreasing_by omega

/-- The integer `v` is exactly representable with a `p`-bit significand
(binary precision `p`): after removing trailing binary zeros, its magnitude
has at most `p` significant bits. -/
def floatRepresentable (p : Nat) (v : Int) : Bool :=
  if v = 0 then true
  else
    let m := v.natAbs / 2 ^ trailingZeros v.natAbs
    Nat.log2 m + 1 <= p

/-- Number of significant bits of `v` (after removing trailing zeros). -/
def significantBits (v : Int) : Nat :=
  if v = 0 then 0 else Nat.log2 (v.natAbs / 2 ^ trailingZeros v.natAbs) + 1

#guard significantBits 7 == 3
#guard significantBits 256 == 1
#guard significantBits 16777217 == 25
#guard significantBits 16777216 == 1
#guard floatRepresentable 24 7
#guard floatRepresentable 24 16777216
#guard !floatRepresentable 24 16777217

/-! ## The implementation parameters of [dcl.init.list]/7 -/

/-- Facts about the floating-point types that the definition of a narrowing
conversion needs; they are properties of [basic.fundamental] and
[conv.rank]. -/
structure FloatFacts where
  /-- Floating-point conversion rank ([conv.rank]). -/
  rank : Fundamental → Nat
  /-- Number of bits in the significand (`p` in [numeric.ops]). -/
  precision : Fundamental → Nat
  /-- Maximum exponent ([numeric.ops]). -/
  maxExponent : Fundamental → Nat
  /-- Ranks are strictly ordered: `float` < `double` ≤ `long double`. -/
  rank_float : rank .float < rank .double
  rank_double : rank .double <= rank .longDouble
  /-- Minimum significand sizes ([basic.fundamental]/11–13). -/
  prec_float : 6 <= precision .float
  prec_double : 10 <= precision .double
  prec_longDouble : 10 <= precision .longDouble
  /-- Non-floating types have rank 0 and no precision. -/
  rank_other : ∀ t, (!t.isFloatingPoint) → rank t = 0

/-- A strictly ordered conversion rank with extended types above the
standard ones. -/
def typicalRank : Fundamental → Nat
  | .float => 1 | .double => 2 | .longDouble => 3
  | .extFloat i => 4 + i
  | _ => 0

/-- The plausible choices of a typical implementation. -/
def typicalFloatFacts : FloatFacts where
  rank := typicalRank
  precision
    | .float => 24 | .double => 53 | .longDouble => 64
    | .extFloat _ => 64
    | _ => 0
  maxExponent
    | .float => 128 | .double => 1024 | .longDouble => 16384
    | .extFloat _ => 16384
    | _ => 0
  rank_float := by decide
  rank_double := by decide
  prec_float := by decide
  prec_double := by decide
  prec_longDouble := by decide
  rank_other t := by
    cases t <;> simp_all [Fundamental.isFloatingPoint, typicalRank]

/-- Underlying type and scoped-ness of an enumeration, supplied by the clause
that owns the enumeration's declaration ([dcl.enum]). -/
abbrev EnumTable := EntityId → Option (Fundamental × Bool)

/-- Everything the definition of a narrowing conversion depends on. -/
structure NarrowingContext extends FloatFacts where
  impl : Implementation
  /-- For each enumeration type: its underlying type and whether it is
  unscoped. `none` for an enumeration without fixed underlying type or for
  an identifier that is not an enumeration. -/
  enums : EnumTable := fun _ => none

/-! ## Source and destination kinds -/

/-- The kinds of source type the definition distinguishes. -/
inductive SrcKind where
  /-- A floating-point type. -/
  | floatT (f : Fundamental)
  /-- An integer type other than `bool`, which after integral promotion has
  unsigned type `unsigned int` or a wider one ... modelled by its type. -/
  | intT (f : Fundamental)
  /-- An unscoped enumeration type with the given underlying type. -/
  | unscopedEnum (underlying : Fundamental)
  /-- A pointer type ([dcl.ptr]). -/
  | pointer
  /-- A pointer to member type ([dcl.mptr]). -/
  | memberPointer
  /-- Anything else (a scoped enumeration, `std::nullptr_t`, class, ...). -/
  | other
  deriving Repr, DecidableEq

/-- Whether a fundamental type is an integer type for [dcl.init.list]/7:
arithmetic and not floating-point. -/
def Fundamental.isInteger (f : Fundamental) : Bool := f.isArithmetic && !f.isFloatingPoint

/-- The source kind of a scalar type. -/
def InitType.srcKind (ctx : NarrowingContext) : InitType → SrcKind
  | .scalar q =>
      match q.ty with
      | .fundamental f => if f.isFloatingPoint then .floatT f else if Fundamental.isInteger f then .intT f else .other
      | .pointer _ => .pointer
      | .memberPointer _ _ => .memberPointer
      | .enum i =>
          match ctx.enums i with
          | some (u, false) => .unscopedEnum u
          | _ => .other
      | _ => .other
  | .enum_ c i u unscoped =>
      match u with
      | some u => if unscoped then .unscopedEnum u else .other
      | none => (match ctx.enums i with
        | some (u, false) => .unscopedEnum u
        | _ => .other)
  | _ => .other

/-- The kinds of destination type the definition distinguishes. -/
inductive DstKind where
  /-- An integer type. -/
  | intT (f : Fundamental)
  /-- A floating-point type. -/
  | floatT (f : Fundamental)
  /-- `bool`. -/
  | boolT
  /-- Anything else. -/
  | other
  deriving Repr, DecidableEq

/-- The destination kind of a scalar type. -/
def InitType.dstKind : InitType → DstKind
  | .scalar q =>
      match q.ty with
      | .fundamental f => if f = .bool then .boolT else if f.isFloatingPoint then .floatT f
        else if Fundamental.isInteger f then .intT f else .other
      | _ => .other
  | .enum_ _ _ (some u) _ => .intT u
  | _ => .other

/-! ## Integral promotions ([conv.prom]) -/

/-- The result of the integral promotions for an integer type of width at most
that of `int` ([conv.prom]/1–2): a type of lesser width than `int` promotes
to `int`; an unsigned type of the same width as `int` promotes to
`unsigned int`; `bool` promotes to `int`; wider types are unchanged. -/
def promote (I : Implementation) (f : Fundamental) : Fundamental :=
  if f == .bool then .int
  else if I.width f < I.width .int then .int
  else if f.isUnsignedInteger && I.width f == I.width .int then .unsignedInt
  else f

/-- Whether an integral value `v` is representable in `f`. -/
def fits (I : Implementation) (f : Fundamental) (v : Int) : Bool :=
  if f == .bool then v = 0 || v = 1
  else if I.isSigned f then -(2 ^ (I.width f - 1) : Int) <= v && v < 2 ^ (I.width f - 1)
  else 0 <= v && v < 2 ^ I.width f

/-- Whether an integral value `v` is representable in the type `f` after
integral promotion; promotions preserve the value, so this is
representability of `v` in `f`. -/
def fitsAfterPromotion (I : Implementation) (f : Fundamental) (v : Int) : Bool := fits I f v

/-- Minimum and maximum value of an integer type of width `w` and the
signedness of `f` (a hypothetical extended integer type). -/
def rangeOfWidth (signed : Bool) (w : Nat) : Int × Int :=
  if signed then (-(2 ^ (w - 1) : Int), 2 ^ (w - 1 : Nat) - 1) else (0, 2 ^ w - 1)

/-- Whether every value of an integer type with width `w` and the signedness
of `s` is representable in `f`. -/
def representsRange (I : Implementation) (f : Fundamental) (signed : Bool) (w : Nat) : Bool :=
  let (lo, hi) := rangeOfWidth signed w
  fits I f lo && fits I f hi

/-- Whether every value of the integer type `s` is representable in `d`. -/
def representsAll (I : Implementation) (s d : Fundamental) : Bool :=
  representsRange I d (I.isSigned s) (I.width s)

/-! ## Narrowing -/

/-- Whether the constant expression `e` of floating-point type may be
converted to the floating-point type `d` although `d` has lesser rank: its
value is finite and the conversion does not overflow, or the values before
and after the conversion are not finite. -/
def floatConstOK (ctx : NarrowingContext) (d : Fundamental) (e : Expr) : Bool :=
  e.isConstant &&
    (significantBits e.val <= ctx.precision d && e.val.natAbs < 2 ^ ctx.maxExponent d)

/-- Whether a bit-field source of width `w` (less than the width of its
integer type) is excepted for target `d`: `d` can represent all the values
of a hypothetical extended integer type with width `w` and the same
signedness as the original type. -/
def bitfieldTargetOK (I : Implementation) (signed : Bool) (w : Nat) (d : Fundamental) : Bool :=
  representsRange I d signed w

/-- [dcl.init.list]/7: a narrowing conversion is an implicit conversion
- from a floating-point type to an integer type,
- from a floating-point type to a floating-point type of lesser rank, except
  where the source is a constant expression whose value is finite and whose
  conversion does not overflow, or the values before and after are not finite,
- from an integer type or unscoped enumeration type to a floating-point type,
  except where the source is a constant expression whose value after
  conversion fits into the target type and converts back to the original value,
- from an integer type or unscoped enumeration type to an integer type that
  cannot represent all the values of the original type, except where the
  source is a bit-field of lesser width whose values the target can
  represent, or a constant expression whose value after integral promotions
  fits into the target type, or
- from a pointer type or pointer-to-member type to `bool`. -/
def isNarrowing (ctx : NarrowingContext) (e : Expr) (dst : InitType) : Bool :=
  let I := ctx.impl
  match InitType.srcKind ctx (InitType.ofClassOrScalar (Expr.ty e)), dst.dstKind with
  | .floatT _, .intT _ => true
  | .floatT s, .floatT d => !(ctx.rank d >= ctx.rank s) && !floatConstOK ctx d e
  | .intT s, .floatT d => !(e.isConstant && floatRepresentable (ctx.precision d) e.val)
  | .unscopedEnum u, .floatT d => !(e.isConstant && floatRepresentable (ctx.precision d) e.val)
  | .intT s, .intT d =>
      if representsAll I s d then false
      else
        match e.bitfieldWidth? with
        | some w => if w < I.width s then !(bitfieldTargetOK I (I.isSigned s) w d) && !fits I d e.val
          else !fits I d e.val
        | none => !(e.isConstant && fitsAfterPromotion I d e.val)
  | .unscopedEnum u, .intT d =>
      if representsAll I u d then false
      else
        match e.bitfieldWidth? with
        | some w =>
            if w < I.width u then !(bitfieldTargetOK I (I.isSigned u) w d) && !fits I d e.val
            else !fits I d e.val
        | none => !(e.isConstant && fitsAfterPromotion I d e.val)
  | .pointer, .boolT => true
  | .memberPointer, .boolT => true
  | _, _ => false

/-! ## Checks on the example of [dcl.init.list]/7 -/

/-- A typical implementation with 8-bit `char`, 16-bit `short`, 32-bit `int`. -/
def implTypical : Implementation :=
  { charBit := 8, charBit_ge := by decide,
    width := fun
      | .bool => 1 | .char => 8 | .signedChar => 8 | .unsignedChar => 8
      | .short => 16 | .unsignedShort => 16 | .int => 32 | .unsignedInt => 32
      | .long => 32 | .unsignedLong => 32 | .longLong => 64 | .unsignedLongLong => 64
      | .wcharT => 32 | .char8T => 8 | .char16T => 16 | .char32T => 32 | .metaInfo => 64 | .nullptrT => 64
      | .extSigned i => 64 + i | .extUnsigned i => 64 + i | _ => 32,
    charIsSigned := true, wcharIsSigned := false,
    width_schar := by decide, width_short := by decide, width_int := by decide,
    width_long := by decide, width_llong := by decide,
    width_mono := by decide, width_unsigned := by intro t; cases t <;> rfl }

def narrowCtx : NarrowingContext := { toFloatFacts := typicalFloatFacts, impl := implTypical }

def narrow (src dst : QualType) (v : Option Int) : Bool :=
  isNarrowing narrowCtx (match v with
    | some x => .lit src x
    | none => .var "x" src .lvalue 0) (.scalar dst)

-- `int x = 999;` `x` is not a constant expression. `char c2{x}`: error,
-- potentially narrows.
#guard narrow intT charT none
-- `char c3{y}` where `const int y = 999`: narrows.
#guard narrow intT charT (some 999)
-- `char c4{z}` where `const int z = 99`: OK.
#guard !narrow intT charT (some 99)
-- `unsigned char uc1 = {5};` OK; `unsigned char uc2 = {-1};` narrows.
#guard !narrow intT ucharT (some 5)
#guard narrow intT ucharT (some (-1))
-- `unsigned int ui1 = {-1};` narrows.
#guard narrow intT uintT (some (-1))
-- `signed int si1 = { (unsigned int)-1 };` narrows.
#guard narrow uintT intT (some 4294967295)
-- `int ii = {2.0};` narrows.
#guard narrow doubleT intT (some 2)
-- `float f1 { x };` potentially narrows; `float f2 { 7 };` OK.
#guard narrow intT floatT none
#guard !narrow intT floatT (some 7)
-- A constant integer that needs more than 24 significant bits narrows to `float`.
#guard narrow intT floatT (some 16777217)
#guard !narrow doubleT floatT (some 1)
#guard narrow doubleT floatT (some 16777217)
-- `bool b = {"meow"};` narrows.
#guard narrow (ptrT (constT charT)) boolT none
-- No narrowing between unrelated non-numeric types.
#guard !narrow boolT intT (some 1)

/-! ## Initialization of a bit-field ([dcl.init.general]/15) -/

/-- The least value a bit-field of width `w` over the integer type `t` can
hold: `-2^(w-1)` for a signed integer type, `0` otherwise. -/
def bitfieldLo (t : Fundamental) (w : Nat) : Int :=
  if t.isSignedInteger then -(2 ^ (w - 1) : Int) else 0

/-- The greatest value a bit-field of width `w` over the integer type `t` can
hold: `2^(w-1) - 1` for a signed integer type, `2^w - 1` otherwise. -/
def bitfieldHi (t : Fundamental) (w : Nat) : Int :=
  if t.isSignedInteger then 2 ^ (w - 1 : Nat) - 1 else 2 ^ w - 1

/-- Whether `v` is a value that a bit-field of width `w` over the integer type
`t` can represent ([dcl.bitfield], [expr.unary] bit-field width). -/
def bitfieldRepresents (t : Fundamental) (w : Nat) (v : Int) : Bool :=
  w > 0 && (bitfieldLo t w <= v && v <= bitfieldHi t w)

/-- Clamping `v` to the interval `[lo, hi]`. -/
def clamp (lo hi v : Int) : Int := if v < lo then lo else if v > hi then hi else v

theorem lo_le_clamp (lo hi v : Int) (h : lo <= hi) : lo <= clamp lo hi v := by
  unfold clamp
  split
  · omega
  · split <;> omega

theorem clamp_le_hi (lo hi v : Int) (h : lo <= hi) : clamp lo hi v <= hi := by
  unfold clamp
  split
  · omega
  · split <;> omega

/-- The implementation-defined value of a bit-field initialized with a value
it cannot represent ([dcl.init.general]/15). -/
structure BitfieldValue where
  /-- The value of a bit-field of integer type `t` and width `w` (at least
  one) after initialization with `v` when `v` is not representable. -/
  value (t : Fundamental) (w : Nat) (v : Int) : Int
  /-- The resulting value is one the bit-field can represent. -/
  value_represents : ∀ t w v, 0 < w → ¬ bitfieldRepresents t w v → bitfieldRepresents t w (value t w v)

/-- The value of a bit-field of type `t`, width `w`, initialized with the
value `v` of a scalar initializer: `v` if it is representable, otherwise
the implementation-defined value. -/
def bitfieldInitValue (B : BitfieldValue) (t : Fundamental) (w : Nat) (v : Int) : Int :=
  if bitfieldRepresents t w v then v else B.value t w v

/-- Behaviour classification of initializing a bit-field of width at least
one with an unrepresentable value: implementation-defined; with a
representable value: defined. -/
def bitfieldInitBehavior (B : BitfieldValue) (t : Fundamental) (w : Nat) (v : Int) : BehaviorClass :=
  if bitfieldRepresents t w v then .defined else .implementationDefined

theorem bitfieldLo_le_hi (t : Fundamental) (w : Nat) (hw : 0 < w) : bitfieldLo t w <= bitfieldHi t w := by
  have hp : (0 : Int) < 2 ^ (w - 1 : Nat) := by exact_mod_cast Nat.two_pow_pos (w - 1)
  have hq : (0 : Int) < 2 ^ (w : Nat) := by exact_mod_cast Nat.two_pow_pos w
  unfold bitfieldLo bitfieldHi
  split <;> omega

/-- An implementation that clamps `v` to the nearest value the bit-field can
represent. -/
def clampingBitfieldValue : BitfieldValue where
  value t w v := clamp (bitfieldLo t w) (bitfieldHi t w) v
  value_represents t w v hw h := by
    simp only [bitfieldRepresents, hw, true_and, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    clear h
    have hh := bitfieldLo_le_hi t w hw
    exact ⟨lo_le_clamp _ _ _ hh, clamp_le_hi _ _ _ hh⟩

#guard bitfieldInitValue clampingBitfieldValue .int 3 5 == 3
#guard bitfieldInitValue clampingBitfieldValue .int 3 3 == 3
#guard bitfieldInitValue clampingBitfieldValue .int 3 (-5) == (-4)
#guard bitfieldInitValue clampingBitfieldValue .unsignedInt 3 9 == 7
#guard bitfieldInitBehavior clampingBitfieldValue .int 3 3 == .defined
#guard bitfieldInitBehavior clampingBitfieldValue .int 3 4 == .implementationDefined

/-- The value an expression initializes a scalar object of integer type `t`
with ([dcl.init.general]/15, last bullet): the converted value, or, when the
destination is a bit-field of width `w`, the representable or
implementation-defined value. -/
def scalarInitValue (B : BitfieldValue) (dstWidth : Option Nat) (t : Fundamental) (v : Int) : Int :=
  match dstWidth with
  | some w => bitfieldInitValue B t w v
  | none => v
