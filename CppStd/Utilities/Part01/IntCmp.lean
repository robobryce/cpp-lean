import CppStd.Utilities.Part01.Basic

/-!
# [utility.intcmp], [utility.underlying], [utility.undefined]
-/

namespace CppStd.Utilities.Part01

/-! ## [utility.intcmp] -/

/-- [utility.intcmp]/1, /4, /9 *Mandates*: the type is a signed or unsigned
integer type ([basic.fundamental]). -/
def isIntegerType (T : Fundamental) : Bool := T.isSignedInteger || T.isUnsignedInteger

/-- [utility.intcmp]/1, /4, /9 *Mandates*, for an arbitrary type: only
fundamental signed or unsigned integer types qualify. -/
def intcmpTypeOk (T : CppType) : Bool :=
  match T with
  | .fundamental f => isIntegerType f
  | _ => false

/-- [utility.intcmp]/1, /4: `template<class T, class U> constexpr bool
cmp_X(T t, U u) noexcept` for the six comparison functions. *Mandates*: each
of `T` and `U` is a signed or unsigned integer type. (For `cmp_not_equal`,
`cmp_greater`, `cmp_less_equal`, `cmp_greater_equal` the mandate arises from
the function their *Effects* call.) -/
def cmpSpec (T U : CppType) : TemplateSpec where
  mandates := intcmpTypeOk T && intcmpTypeOk U
  noexcept := true

/-- [utility.syn], [utility.intcmp]: signature of the comparison
functions. -/
def cmpSig (T U : CppType) : Signature where
  params := [.mk {} T, .mk {} U]
  ret := boolTy
  noexcept := true

/-- [utility.intcmp]/9: `template<class R, class T> constexpr bool
in_range(T t) noexcept`. *Mandates*: each of `T` and `R` is a signed or
unsigned integer type. -/
def inRangeSpec (R T : CppType) : TemplateSpec where
  mandates := intcmpTypeOk T && intcmpTypeOk R
  noexcept := true

/-- [utility.syn], [utility.intcmp]: signature of `in_range`. -/
def inRangeSig (T : CppType) : Signature where
  params := [.mk {} T]
  ret := boolTy
  noexcept := true

/-- [utility.intcmp]/11 (note): these function templates cannot be used to
compare `byte` (an enumeration type, here with an arbitrary identity),
`char`, `char8_t`, `char16_t`, `char32_t`, `wchar_t`, and `bool`. -/
example (byteId : EntityId) :
    [CppType.enum byteId, .fundamental .char, .fundamental .char8T, .fundamental .char16T,
     .fundamental .char32T, .fundamental .wcharT, .fundamental .bool].all
      (fun t => !intcmpTypeOk t) = true := by
  simp [intcmpTypeOk, isIntegerType, Fundamental.isSignedInteger, Fundamental.isUnsignedInteger,
    Fundamental.isStandardSigned, Fundamental.isStandardUnsigned]

#guard (cmpSpec (.fundamental .int) (.fundamental .unsignedLong)).select = some .wellFormed
#guard (cmpSpec (.fundamental .int) (.fundamental .char)).select = some .illFormed
#guard (inRangeSpec (.fundamental .bool) (.fundamental .int)).select = some .illFormed

section
variable (I : Implementation)

/-- [meta.trans.sign] `make_unsigned_t<T>` followed by the conversion
`UT(t)` ([conv.integral]/3): the unique value of the unsigned type congruent
to `t` modulo `2^N`. -/
def toUnsignedValue (T : Fundamental) (t : Int) : Int := t % 2 ^ I.width T.toUnsigned

/-- [utility.intcmp]/2 *Effects*: equivalent to
```
using UT = make_unsigned_t<T>;
using UU = make_unsigned_t<U>;
if constexpr (is_signed_v<T> == is_signed_v<U>)
  return t == u;
else if constexpr (is_signed_v<T>)
  return t < 0 ? false : UT(t) == u;
else
  return u < 0 ? false : t == UU(u);
```
In each branch the built-in comparison is between operands of equal
signedness, for which the usual arithmetic conversions preserve values. -/
def cmpEqual (T U : Fundamental) (t u : Int) : Bool :=
  if I.isSigned T = I.isSigned U then t == u
  else if I.isSigned T then (if t < 0 then false else toUnsignedValue I T t == u)
  else (if u < 0 then false else t == toUnsignedValue I U u)

/-- [utility.intcmp]/3 *Effects*: equivalent to `return !cmp_equal(t, u);`. -/
def cmpNotEqual (T U : Fundamental) (t u : Int) : Bool := !cmpEqual I T U t u

/-- [utility.intcmp]/5 *Effects*: equivalent to
```
if constexpr (is_signed_v<T> == is_signed_v<U>)
  return t < u;
else if constexpr (is_signed_v<T>)
  return t < 0 ? true : UT(t) < u;
else
  return u < 0 ? false : t < UU(u);
``` -/
def cmpLess (T U : Fundamental) (t u : Int) : Bool :=
  if I.isSigned T = I.isSigned U then decide (t < u)
  else if I.isSigned T then (if t < 0 then true else decide (toUnsignedValue I T t < u))
  else (if u < 0 then false else decide (t < toUnsignedValue I U u))

/-- [utility.intcmp]/6 *Effects*: equivalent to `return cmp_less(u, t);`. -/
def cmpGreater (T U : Fundamental) (t u : Int) : Bool := cmpLess I U T u t

/-- [utility.intcmp]/7 *Effects*: equivalent to
`return !cmp_greater(t, u);`. -/
def cmpLessEqual (T U : Fundamental) (t u : Int) : Bool := !cmpGreater I T U t u

/-- [utility.intcmp]/8 *Effects*: equivalent to `return !cmp_less(t, u);`. -/
def cmpGreaterEqual (T U : Fundamental) (t u : Int) : Bool := !cmpLess I T U t u

/-- [numeric.limits.members] `numeric_limits<R>::min()` for an integer
type: the least representable value ([basic.fundamental]/1–2). -/
def limitsMin (R : Fundamental) : Int :=
  if I.isSigned R then -(2 ^ (I.width R - 1)) else 0

/-- [numeric.limits.members] `numeric_limits<R>::max()` for an integer
type: the greatest representable value. -/
def limitsMax (R : Fundamental) : Int :=
  if I.isSigned R then 2 ^ (I.width R - 1) - 1 else 2 ^ I.width R - 1

/-- [utility.intcmp]/10 *Effects*: equivalent to
```
return cmp_greater_equal(t, numeric_limits<R>::min()) &&
       cmp_less_equal(t, numeric_limits<R>::max());
``` -/
def inRange (R T : Fundamental) (t : Int) : Bool :=
  cmpGreaterEqual I T R t (limitsMin I R) && cmpLessEqual I T R t (limitsMax I R)

/-! ### Correctness: the functions compare mathematical values -/

/-- [utility.intcmp]/1, /11: `bool` is not a signed or unsigned integer type. -/
theorem ne_bool_of_isIntegerType {T : Fundamental} (h : isIntegerType T = true) :
    T ≠ .bool := by
  intro e; subst e; exact absurd h (by decide)

/-- [basic.fundamental]: `2^n` is positive. -/
private theorem two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)

/-- [basic.fundamental]: `2^(w-1) ≤ 2^w`. -/
private theorem two_pow_pred_le (w : Nat) : (2 : Int) ^ (w - 1) ≤ 2 ^ w := by
  cases w with
  | zero => simp
  | succ n =>
    have hp := two_pow_pos n
    simp only [Nat.add_sub_cancel, Int.pow_succ]
    omega

/-- [basic.fundamental]/1: range of values of a signed integer type of width `N`. -/
private theorem rep_signed {T : Fundamental} {t : Int} (hT : T ≠ .bool)
    (hs : I.isSigned T = true) (h : I.representable T t) :
    -(2 ^ (I.width T - 1) : Int) ≤ t ∧ t < 2 ^ (I.width T - 1) := by
  simp only [Implementation.representable, hT, hs, ↓reduceIte] at h
  exact h

/-- [basic.fundamental]/2: range of values of an unsigned integer type of width `N`. -/
private theorem rep_unsigned {T : Fundamental} {t : Int} (hT : T ≠ .bool)
    (hs : I.isSigned T = false) (h : I.representable T t) :
    0 ≤ t ∧ t < 2 ^ I.width T := by
  simp only [Implementation.representable, hT, hs, ↓reduceIte, Bool.false_eq_true] at h
  exact h

/-- [conv.integral]/3: converting a non-negative value of a signed type to
the corresponding unsigned type preserves the value. -/
theorem toUnsignedValue_of_nonneg {T : Fundamental} {t : Int} (hT : T ≠ .bool)
    (hs : I.isSigned T = true) (h : I.representable T t) (h0 : 0 ≤ t) :
    toUnsignedValue I T t = t := by
  unfold toUnsignedValue
  rw [I.width_unsigned]
  exact Int.emod_eq_of_lt h0
    (Int.lt_of_lt_of_le (rep_signed I hT hs h).2 (two_pow_pred_le _))

/-- [utility.intcmp]/2: for values of signed or unsigned integer types,
`cmp_equal(t, u)` is `true` exactly when `t` and `u` are the same
mathematical integer. -/
theorem cmpEqual_eq {T U : Fundamental} {t u : Int}
    (hT : isIntegerType T = true) (hU : isIntegerType U = true)
    (ht : I.representable T t) (hu : I.representable U u) :
    cmpEqual I T U t u = decide (t = u) := by
  have hTb := ne_bool_of_isIntegerType hT
  have hUb := ne_bool_of_isIntegerType hU
  unfold cmpEqual
  split
  · rfl
  · next hne =>
    split
    · next hs =>
      have hUu : I.isSigned U = false := by
        cases h : I.isSigned U
        · rfl
        · exact absurd (hs.trans h.symm) hne
      have hu0 := (rep_unsigned I hUb hUu hu).1
      split
      · next hneg =>
        have : t ≠ u := by omega
        simp [this]
      · next hnn =>
        rw [toUnsignedValue_of_nonneg I hTb hs ht (by omega)]
        rfl
    · next hs =>
      have hTu : I.isSigned T = false := by simpa using hs
      have hUs : I.isSigned U = true := by
        cases h : I.isSigned U
        · exact absurd (hTu.trans h.symm) hne
        · rfl
      have ht0 := (rep_unsigned I hTb hTu ht).1
      split
      · next hneg =>
        have : t ≠ u := by omega
        simp [this]
      · next hnn =>
        rw [toUnsignedValue_of_nonneg I hUb hUs hu (by omega)]
        rfl

/-- [utility.intcmp]/5: `cmp_less(t, u)` is `true` exactly when `t` is
mathematically less than `u`. -/
theorem cmpLess_eq {T U : Fundamental} {t u : Int}
    (hT : isIntegerType T = true) (hU : isIntegerType U = true)
    (ht : I.representable T t) (hu : I.representable U u) :
    cmpLess I T U t u = decide (t < u) := by
  have hTb := ne_bool_of_isIntegerType hT
  have hUb := ne_bool_of_isIntegerType hU
  unfold cmpLess
  split
  · rfl
  · next hne =>
    split
    · next hs =>
      have hUu : I.isSigned U = false := by
        cases h : I.isSigned U
        · rfl
        · exact absurd (hs.trans h.symm) hne
      have hu0 := (rep_unsigned I hUb hUu hu).1
      split
      · next hneg =>
        have : t < u := by omega
        simp [this]
      · next hnn =>
        rw [toUnsignedValue_of_nonneg I hTb hs ht (by omega)]
    · next hs =>
      have hTu : I.isSigned T = false := by simpa using hs
      have hUs : I.isSigned U = true := by
        cases h : I.isSigned U
        · exact absurd (hTu.trans h.symm) hne
        · rfl
      have ht0 := (rep_unsigned I hTb hTu ht).1
      split
      · next hneg =>
        have : ¬ t < u := by omega
        simp [this]
      · next hnn =>
        rw [toUnsignedValue_of_nonneg I hUb hUs hu (by omega)]

/-- [utility.intcmp]/3. -/
theorem cmpNotEqual_eq {T U : Fundamental} {t u : Int}
    (hT : isIntegerType T = true) (hU : isIntegerType U = true)
    (ht : I.representable T t) (hu : I.representable U u) :
    cmpNotEqual I T U t u = decide (t ≠ u) := by
  simp [cmpNotEqual, cmpEqual_eq I hT hU ht hu]

/-- [utility.intcmp]/6. -/
theorem cmpGreater_eq {T U : Fundamental} {t u : Int}
    (hT : isIntegerType T = true) (hU : isIntegerType U = true)
    (ht : I.representable T t) (hu : I.representable U u) :
    cmpGreater I T U t u = decide (u < t) := cmpLess_eq I hU hT hu ht

/-- [utility.intcmp]/7. -/
theorem cmpLessEqual_eq {T U : Fundamental} {t u : Int}
    (hT : isIntegerType T = true) (hU : isIntegerType U = true)
    (ht : I.representable T t) (hu : I.representable U u) :
    cmpLessEqual I T U t u = decide (t ≤ u) := by
  unfold cmpLessEqual
  rw [cmpGreater_eq I hT hU ht hu]
  by_cases h : t ≤ u
  · have h' : ¬ u < t := by omega
    simp only [h, h', decide_true, decide_false, Bool.not_false]
  · have h' : u < t := by omega
    simp only [h, h', decide_true, decide_false, Bool.not_true]

/-- [utility.intcmp]/8. -/
theorem cmpGreaterEqual_eq {T U : Fundamental} {t u : Int}
    (hT : isIntegerType T = true) (hU : isIntegerType U = true)
    (ht : I.representable T t) (hu : I.representable U u) :
    cmpGreaterEqual I T U t u = decide (u ≤ t) := by
  unfold cmpGreaterEqual
  rw [cmpLess_eq I hT hU ht hu]
  by_cases h : u ≤ t
  · have h' : ¬ t < u := by omega
    simp only [h, h', decide_true, decide_false, Bool.not_false]
  · have h' : t < u := by omega
    simp only [h, h', decide_true, decide_false, Bool.not_true]

/-- `numeric_limits<R>::min()` is a value of `R`. -/
theorem limitsMin_representable {R : Fundamental} (hR : isIntegerType R = true) :
    I.representable R (limitsMin I R) := by
  have hRb := ne_bool_of_isIntegerType hR
  have hp := two_pow_pos (I.width R - 1)
  have hq := two_pow_pos (I.width R)
  unfold limitsMin Implementation.representable
  cases hs : I.isSigned R <;> simp only [hRb, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- `numeric_limits<R>::max()` is a value of `R`. -/
theorem limitsMax_representable {R : Fundamental} (hR : isIntegerType R = true) :
    I.representable R (limitsMax I R) := by
  have hRb := ne_bool_of_isIntegerType hR
  have hp := two_pow_pos (I.width R - 1)
  have hq := two_pow_pos (I.width R)
  unfold limitsMax Implementation.representable
  cases hs : I.isSigned R <;> simp only [hRb, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- [utility.intcmp]/10: `in_range<R>(t)` is `true` exactly when the value
of `t` is representable in `R`. -/
theorem inRange_eq {R T : Fundamental} {t : Int}
    (hT : isIntegerType T = true) (hR : isIntegerType R = true)
    (ht : I.representable T t) :
    inRange I R T t = decide (I.representable R t) := by
  have hRb := ne_bool_of_isIntegerType hR
  unfold inRange
  rw [cmpGreaterEqual_eq I hT hR ht (limitsMin_representable I hR),
    cmpLessEqual_eq I hT hR ht (limitsMax_representable I hR)]
  unfold limitsMin limitsMax Implementation.representable
  rw [Bool.eq_iff_iff]
  by_cases hs : I.isSigned R = true <;>
    simp only [hRb, hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Int.le_sub_one_iff, Bool.false_eq_true]

/-- [utility.intcmp]/2, /5: the comparison functions induce on integer
values a trichotomy: exactly one of `cmp_less(t, u)`, `cmp_equal(t, u)`,
`cmp_greater(t, u)` holds. -/
theorem cmp_trichotomy {T U : Fundamental} {t u : Int}
    (hT : isIntegerType T = true) (hU : isIntegerType U = true)
    (ht : I.representable T t) (hu : I.representable U u) :
    (cmpLess I T U t u = true ∧ cmpEqual I T U t u = false ∧ cmpGreater I T U t u = false) ∨
    (cmpLess I T U t u = false ∧ cmpEqual I T U t u = true ∧ cmpGreater I T U t u = false) ∨
    (cmpLess I T U t u = false ∧ cmpEqual I T U t u = false ∧ cmpGreater I T U t u = true) := by
  rw [cmpLess_eq I hT hU ht hu, cmpEqual_eq I hT hU ht hu, cmpGreater_eq I hT hU ht hu]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  omega

end

/-- An implementation with 8-bit `char`, 16-bit `short`, 32-bit `int` and
64-bit `long` and `long long` (and 64-bit extended integer types), used for
the checks below. -/
def lp64 : Implementation where
  charBit := 8
  charBit_ge := by decide
  width := fun
    | .bool | .char | .signedChar | .unsignedChar | .char8T => 8
    | .short | .unsignedShort | .char16T => 16
    | .int | .unsignedInt | .char32T | .wcharT => 32
    | _ => 64
  charIsSigned := true
  wcharIsSigned := true
  width_schar := by decide
  width_short := by decide
  width_int := by decide
  width_long := by decide
  width_llong := by decide
  width_mono := by decide
  width_unsigned := by intro t; cases t <;> rfl

/-- [utility.intcmp]: unlike the built-in comparison, in which `-1` is
converted to `unsigned int` (giving `4294967295`), `cmp_less(-1, 1u)` is
`true` and `cmp_equal(-1, 4294967295u)` is `false`. -/
example : cmpLess lp64 .int .unsignedInt (-1) 1 = true := by decide
#guard toUnsignedValue lp64 .int (-1) = 4294967295
#guard cmpEqual lp64 .int .unsignedInt (-1) 4294967295 = false
#guard cmpGreater lp64 .unsignedInt .int 1 (-1)
#guard cmpLessEqual lp64 .long .unsignedChar (-5) 0
#guard cmpGreaterEqual lp64 .unsignedLongLong .signedChar 0 (-128)
#guard cmpNotEqual lp64 .short .unsignedShort (-1) 65535
#guard inRange lp64 .unsignedChar .int 255
#guard !inRange lp64 .unsignedChar .int 256
#guard !inRange lp64 .unsignedInt .int (-1)
#guard inRange lp64 .signedChar .unsignedLong 127
#guard !inRange lp64 .signedChar .unsignedLong 128
#guard limitsMin lp64 .int = -2147483648 && limitsMax lp64 .unsignedShort = 65535

/-! ## [utility.underlying] -/

/-- The underlying type of each enumeration ([dcl.enum]); a parameter of the
program. -/
structure EnumEnv where
  underlying : EntityId → Fundamental
  /-- [dcl.enum]: the underlying type is an integral type. -/
  integral : ∀ e, (underlying e).isIntegral = true

/-- A value of an enumeration type ([dcl.enum]): the enumeration and its
numeric value. -/
structure EnumValue where
  enum : EntityId
  value : Int
  deriving Repr, DecidableEq

/-- [meta.trans.other] `underlying_type_t<T>`: defined only when `T` is an
enumeration type. -/
def underlyingType (E : EnumEnv) : CppType → Option Fundamental
  | .enum e => some (E.underlying e)
  | _ => none

/-- [utility.syn], [utility.underlying]: `template<class T> constexpr
underlying_type_t<T> to_underlying(T value) noexcept`. When `T` is not an
enumeration type the return type is invalid and deduction fails
([temp.deduct]), so there is no signature. -/
def toUnderlyingSig (E : EnumEnv) (T : CppType) : Option Signature :=
  (underlyingType E T).map fun u =>
    { params := [.mk {} T], ret := .mk {} (.fundamental u), noexcept := true }

/-- [utility.underlying]/1 *Returns*:
`static_cast<underlying_type_t<T>>(value)`: the result has the underlying
type and, by [expr.static.cast] and [conv.integral], the value of the
enumeration value (which is representable in the underlying type). -/
def toUnderlying (E : EnumEnv) (v : EnumValue) : Fundamental × Int :=
  (E.underlying v.enum, v.value)

/-- [utility.underlying]/1: the type of the result is
`underlying_type_t<T>`. -/
theorem toUnderlying_type (E : EnumEnv) (v : EnumValue) :
    some (toUnderlying E v).1 = underlyingType E (.enum v.enum) := rfl

/-- [utility.underlying]/1: converting the result back to the enumeration
type yields the original value (round trip through `static_cast`). -/
theorem toUnderlying_roundtrip (E : EnumEnv) (v : EnumValue) :
    (⟨v.enum, (toUnderlying E v).2⟩ : EnumValue) = v := rfl

#guard (toUnderlyingSig ⟨fun _ => .int, fun _ => rfl⟩ (.fundamental .int)).isNone
#guard (toUnderlyingSig ⟨fun _ => .int, fun _ => rfl⟩ (.enum ⟨0⟩)).isSome
#guard toUnderlying ⟨fun _ => .unsignedChar, fun _ => rfl⟩ ⟨⟨0⟩, 42⟩ = (.unsignedChar, 42)

/-! ## [utility.undefined] -/

/-- [utility.undefined]/1: `[[noreturn]] void unreachable();`
*Preconditions*: `false` is `true`. -/
def UnreachablePre : Prop := false = true

/-- [utility.undefined]/1: the precondition is decidable. -/
instance : Decidable UnreachablePre := inferInstanceAs (Decidable (false = true))

/-- [utility.undefined]/1 (and note): the precondition cannot be satisfied,
thus the behavior of calling `unreachable` is undefined. -/
def unreachableBehavior : BehaviorClass := preconditionBehavior UnreachablePre

/-- [utility.undefined]/1 (note): this precondition cannot be satisfied. -/
theorem unreachable_pre_unsatisfiable : ¬ UnreachablePre := by decide

/-- [utility.undefined]/1 (note): thus the behavior of calling `unreachable` is undefined. -/
theorem unreachable_undefined : unreachableBehavior = .undefined := by decide

/-- [utility.syn], [utility.undefined]: `[[noreturn]] void unreachable();`
(not `noexcept`, not `constexpr`). -/
def unreachableSig : Signature where
  params := []
  ret := voidTy
  noexcept := false
  constexpr := false

/-- [utility.undefined]/2 (example):
```
int f(int x) {
  switch (x) {
  case 0:
  case 1:
    return x;
  default:
    std::unreachable();
  }
}
```
The result of a call: the behavior class and, when defined, the value. -/
def unreachableExampleF (x : Int) : BehaviorClass × Option Int :=
  if x = 0 ∨ x = 1 then (.defined, some x) else (unreachableBehavior, none)

/-- [utility.undefined]/2: `int a = f(1);` is OK, `a` has value `1`;
`int b = f(3);` has undefined behavior. -/
example : unreachableExampleF 1 = (.defined, some 1) := by decide
example : unreachableExampleF 3 = (.undefined, none) := by decide

/-- Operations of a (sequential) execution, as far as [intro.abstract]
distinguishes them for the defined prefix: an observable checkpoint, an
undefined operation, or any other operation (carrying its observable
behavior, if any). -/
inductive Op (β : Type) where
  | checkpoint
  | undefined
  | other (observable : Option β)
  deriving Repr, DecidableEq

/-- An execution: the operations in the order they happen. -/
abbrev Execution (β : Type) := List (Op β)

/-- [utility.undefined]/3: `void observable_checkpoint() noexcept;`
*Effects*: establishes an observable checkpoint ([intro.abstract]). -/
def observableCheckpoint {β : Type} (e : Execution β) : Execution β := e ++ [.checkpoint]

/-- [utility.syn], [utility.undefined]/3: signature of
`observable_checkpoint`. -/
def observableCheckpointSig : Signature where
  params := []
  ret := voidTy
  noexcept := true
  constexpr := false

/-- [intro.abstract]: operation number `i` of execution `e` is in the
*defined prefix* iff for every undefined operation `U` (at index `u`) there
is an observable checkpoint `C` (at index `c`) such that the operation
happens before `C` and `C` happens before `U`. -/
def InDefinedPrefix {β : Type} (e : Execution β) (i : Nat) : Prop :=
  i < e.length ∧ ∀ u, e[u]? = some .undefined → ∃ c, e[c]? = some .checkpoint ∧ i < c ∧ c < u

/-- The operations before the first undefined operation. -/
def beforeFirstUndefined {β : Type} : Execution β → Execution β
  | [] => []
  | .undefined :: _ => []
  | o :: os => o :: beforeFirstUndefined os

/-- The operations strictly before the last observable checkpoint (none if
there is no checkpoint). -/
def beforeLastCheckpoint {β : Type} : Execution β → Execution β
  | [] => []
  | o :: os => if os.any (· matches .checkpoint) then o :: beforeLastCheckpoint os else []

/-- [intro.abstract]: the defined prefix of a sequential execution, computed:
everything if there is no undefined operation, otherwise the operations
before the last observable checkpoint that precedes the first undefined
operation. -/
def definedPrefix {β : Type} (e : Execution β) : Execution β :=
  if e.any (· matches .undefined) then beforeLastCheckpoint (beforeFirstUndefined e) else e

/-- [intro.abstract]: the operations before the first undefined operation, when it follows a prefix without undefined operations. -/
theorem beforeFirstUndefined_append {β : Type} (pre rest : Execution β)
    (h : pre.all (fun o => !(o matches .undefined)) = true) :
    beforeFirstUndefined (pre ++ .undefined :: rest) = pre := by
  induction pre with
  | nil => rfl
  | cons o os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases o with
    | undefined => simp at h
    | checkpoint => simp [beforeFirstUndefined, ih h.2]
    | other b => simp [beforeFirstUndefined, ih h.2]

/-- [utility.undefined]/3, [intro.abstract]: everything before a final checkpoint precedes the last checkpoint. -/
theorem beforeLastCheckpoint_checkpoint {β : Type} (pre : Execution β) :
    beforeLastCheckpoint (observableCheckpoint pre) = pre := by
  induction pre with
  | nil => rfl
  | cons o os ih =>
    simp only [observableCheckpoint] at ih
    simp [observableCheckpoint, beforeLastCheckpoint, ih]

/-- [utility.undefined]/3 with [intro.abstract]: if `observable_checkpoint()`
is called after the operations `pre` (none of them undefined) and an
undefined operation follows, all of `pre` is in the defined prefix, so its
observable behavior must be produced. -/
theorem definedPrefix_checkpoint_then_undefined {β : Type} (pre rest : Execution β)
    (h : pre.all (fun o => !(o matches .undefined)) = true) :
    definedPrefix (observableCheckpoint pre ++ .undefined :: rest) = pre := by
  have h' : (observableCheckpoint pre).all (fun o => !(o matches .undefined)) = true := by
    simp [observableCheckpoint, List.all_append, h]
  unfold definedPrefix
  rw [beforeFirstUndefined_append _ _ h', beforeLastCheckpoint_checkpoint]
  simp

/-- [intro.abstract]: an execution without undefined operations is its own
defined prefix. -/
theorem definedPrefix_of_no_undefined {β : Type} (e : Execution β)
    (h : e.any (· matches .undefined) = false) : definedPrefix e = e := by
  simp [definedPrefix, h]

/-- [intro.abstract]: without any checkpoint before an undefined operation,
nothing is in the defined prefix; with `observable_checkpoint()` the output
before it is preserved. -/
example : definedPrefix [Op.other (some "a"), .other (some "b"), .undefined] = [] := by decide
example : definedPrefix (observableCheckpoint [Op.other (some "a"), .other (some "b")]
    ++ [.undefined]) = [.other (some "a"), .other (some "b")] := by decide

end CppStd.Utilities.Part01
