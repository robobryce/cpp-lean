import CppStd.Utilities.Part08.BitPermute

/-!
# [stdbit.h.syn] Header `<stdbit.h>` synopsis
-/

namespace CppStd.Utilities.Part08

/-- [stdbit.h.syn] synopsis: `#define __STDC_VERSION_STDBIT_H__ 202311L`. -/
def stdcVersionStdbitH : Nat := 202311

/-- [stdbit.h.syn] synopsis: the macros `__STDC_ENDIAN_LITTLE__`,
`__STDC_ENDIAN_BIG__`, `__STDC_ENDIAN_NATIVE__` ("see below": by /3 their
meaning is that of ISO C 7.18, whose requirements on the three values are the
ones [bit.endian]/2 places on `endian`). -/
structure StdcEndianMacros (e : ScalarEnv) where
  values : Endian
  conforms : values.Conforms e

/-- [stdbit.h.syn] synopsis: the fourteen function families of the header, in
synopsis order. -/
inductive StdbitFamily where
  | leading_zeros | leading_ones | trailing_zeros | trailing_ones
  | first_leading_zero | first_leading_one | first_trailing_zero | first_trailing_one
  | count_zeros | count_ones
  | has_single_bit | bit_width | bit_floor | bit_ceil
  deriving Repr, DecidableEq

/-- [stdbit.h.syn] (auxiliary) All families, in synopsis order. -/
def StdbitFamily.all : List StdbitFamily :=
  [.leading_zeros, .leading_ones, .trailing_zeros, .trailing_ones,
   .first_leading_zero, .first_leading_one, .first_trailing_zero, .first_trailing_one,
   .count_zeros, .count_ones, .has_single_bit, .bit_width, .bit_floor, .bit_ceil]

/-- [stdbit.h.syn] Auxiliary lemma. -/
theorem StdbitFamily.mem_all (f : StdbitFamily) : f ∈ StdbitFamily.all := by
  cases f <;> decide

/-- [stdbit.h.syn] synopsis: the name of the family's function template
(`stdc_leading_zeros`, ...). -/
def StdbitFamily.name : StdbitFamily → String
  | .leading_zeros => "stdc_leading_zeros" | .leading_ones => "stdc_leading_ones"
  | .trailing_zeros => "stdc_trailing_zeros" | .trailing_ones => "stdc_trailing_ones"
  | .first_leading_zero => "stdc_first_leading_zero"
  | .first_leading_one => "stdc_first_leading_one"
  | .first_trailing_zero => "stdc_first_trailing_zero"
  | .first_trailing_one => "stdc_first_trailing_one"
  | .count_zeros => "stdc_count_zeros" | .count_ones => "stdc_count_ones"
  | .has_single_bit => "stdc_has_single_bit" | .bit_width => "stdc_bit_width"
  | .bit_floor => "stdc_bit_floor" | .bit_ceil => "stdc_bit_ceil"

/-- [stdbit.h.syn] synopsis: the five non-template overloads of each family
and their parameter types. -/
inductive StdbitSuffix where
  | uc | us | ui | ul | ull
  deriving Repr, DecidableEq

/-- [stdbit.h.syn] (auxiliary) All suffixes, in synopsis order. -/
def StdbitSuffix.all : List StdbitSuffix := [.uc, .us, .ui, .ul, .ull]

/-- [stdbit.h.syn] synopsis: the parameter type of the `_uc`, `_us`, `_ui`,
`_ul`, `_ull` functions. -/
def StdbitSuffix.paramType : StdbitSuffix → Fundamental
  | .uc => .unsignedChar | .us => .unsignedShort | .ui => .unsignedInt
  | .ul => .unsignedLong | .ull => .unsignedLongLong

/-- [stdbit.h.syn] (auxiliary) The suffix as spelled. -/
def StdbitSuffix.spelling : StdbitSuffix → String
  | .uc => "_uc" | .us => "_us" | .ui => "_ui" | .ul => "_ul" | .ull => "_ull"

/-- [stdbit.h.syn]/2 is satisfied by every non-template function: the
parameter type is an unsigned integer type. -/
theorem StdbitSuffix.paramType_unsigned (s : StdbitSuffix) :
    s.paramType.isUnsignedInteger = true := by cases s <;> rfl

/-- [stdbit.h.syn] synopsis: a return type as written in the synopsis. -/
inductive StdbitReturn where
  /-- `unsigned int`. -/
  | unsignedInt
  /-- `bool`. -/
  | bool
  /-- The parameter type (`T`, resp. the suffix's type). -/
  | sameAsParam
  /-- "see below" (/1): implementation-defined. -/
  | seeBelow
  deriving Repr, DecidableEq

/-- [stdbit.h.syn] synopsis: return type of the suffixed functions. -/
def StdbitFamily.suffixedReturn : StdbitFamily → StdbitReturn
  | .has_single_bit => .bool
  | .bit_floor | .bit_ceil => .sameAsParam
  | _ => .unsignedInt

/-- [stdbit.h.syn] synopsis: return type of the function template. -/
def StdbitFamily.templateReturn : StdbitFamily → StdbitReturn
  | .has_single_bit => .bool
  | .bit_floor | .bit_ceil => .sameAsParam
  | _ => .seeBelow

/-- [stdbit.h.syn]/1: the function templates "whose return type is not
specified above". -/
def StdbitFamily.returnUnspecified (f : StdbitFamily) : Bool := f.templateReturn == .seeBelow

/-- [stdbit.h.syn] synopsis: one declaration of the header. -/
structure StdbitDecl where
  name : String
  /-- `none` for the template parameter `T`. -/
  param : Option Fundamental
  ret : StdbitReturn
  deriving Repr, DecidableEq

/-- [stdbit.h.syn] synopsis: the six declarations of a family. -/
def StdbitFamily.decls (f : StdbitFamily) : List StdbitDecl :=
  StdbitSuffix.all.map (fun s => ⟨f.name ++ s.spelling, some s.paramType, f.suffixedReturn⟩)
    ++ [⟨f.name, none, f.templateReturn⟩]

/-- [stdbit.h.syn] synopsis: all function declarations, in order. -/
def stdbitSynopsis : List StdbitDecl := StdbitFamily.all.flatMap StdbitFamily.decls

-- The synopsis declares 14 × 6 = 84 functions; spot checks of its rows.
#guard stdbitSynopsis.length == 84
#guard stdbitSynopsis.head? == some ⟨"stdc_leading_zeros_uc", some .unsignedChar, .unsignedInt⟩
#guard stdbitSynopsis.contains ⟨"stdc_has_single_bit_ul", some .unsignedLong, .bool⟩
#guard stdbitSynopsis.contains ⟨"stdc_bit_floor_us", some .unsignedShort, .sameAsParam⟩
#guard stdbitSynopsis.contains ⟨"stdc_count_ones", none, .seeBelow⟩
#guard stdbitSynopsis.getLast? == some ⟨"stdc_bit_ceil", none, .sameAsParam⟩
#guard (StdbitFamily.all.filter (·.returnUnspecified)).length == 11
#guard (stdbitSynopsis.map (·.name)).eraseDups.length == 84

/-- [stdbit.h.syn]/2: *Mandates:* `T` is an unsigned integer type. -/
def stdbitMandate (T : CppType) : Requirement where
  holds := ∃ f, T = .fundamental f ∧ f.isUnsignedInteger = true
  onViolation := .illFormed

/-- [stdbit.h.syn]/2 as a check on a fundamental type. -/
def stdbitCheck (T : Fundamental) : Conformance :=
  if T.isUnsignedInteger then .wellFormed else .illFormed

example : stdbitCheck .unsignedLong = .wellFormed := rfl
example : stdbitCheck (.extUnsigned 3) = .wellFormed := rfl
example : stdbitCheck .int = .illFormed := rfl
example : stdbitCheck .bool = .illFormed := rfl
example : stdbitCheck .char = .illFormed := rfl

/-- [stdbit.h.syn]/1, /3: the value semantics of a family on a type of `N`
value bits, as specified by ISO C 7.18 for the type-generic function of the
same name. The draft delegates this to ISO C, so it is a parameter
(`IsoCStdbit.sem`); `isoC23` is the ISO C 2024 reading. Results are numbers;
`bool` results are 0/1. -/
abbrev StdbitSemantics := StdbitFamily → (N : Nat) → Nat → Nat

/-- ISO C 7.18.3–7.18.16 (delegated to by [stdbit.h.syn]/1 and /3), expressed
with the [bit.count] and [bit.pow.two] functions: the `first_*` functions
return the 1-based index of the first such bit, or 0 if there is none;
`bit_ceil` returns 0 if the result is not representable. -/
def isoC23 : StdbitSemantics
  | .leading_zeros, N, x => countlZero N x
  | .leading_ones, N, x => countlOne N x
  | .trailing_zeros, N, x => countrZero N x
  | .trailing_ones, N, x => countrOne N x
  | .first_leading_zero, N, x => if countlOne N x = N then 0 else countlOne N x + 1
  | .first_leading_one, N, x => if countlZero N x = N then 0 else countlZero N x + 1
  | .first_trailing_zero, N, x => if countrOne N x = N then 0 else countrOne N x + 1
  | .first_trailing_one, N, x => if countrZero N x = N then 0 else countrZero N x + 1
  | .count_zeros, N, x => N - popcount N x
  | .count_ones, N, x => popcount N x
  | .has_single_bit, _, x => (hasSingleBit x).toNat
  | .bit_width, _, x => bitWidth x
  | .bit_floor, _, x => bitFloor x
  | .bit_ceil, N, x => if bitCeilN x < 2 ^ N then bitCeilN x else 0

#guard isoC23 .leading_zeros 8 0b00010000 == 3 && isoC23 .first_leading_one 8 0b00010000 == 4
#guard isoC23 .first_leading_one 8 0 == 0 && isoC23 .first_trailing_one 8 0b1000 == 4
#guard isoC23 .first_trailing_zero 8 0xff == 0 && isoC23 .first_leading_zero 8 0b11011111 == 3
#guard isoC23 .count_zeros 16 0xff == 8 && isoC23 .count_ones 16 0xff == 8
#guard isoC23 .bit_ceil 8 129 == 0 && isoC23 .bit_ceil 8 100 == 128 && isoC23 .bit_floor 8 100 == 64
#guard isoC23 .has_single_bit 8 64 == 1 && isoC23 .bit_width 8 255 == 8

/-- For the eleven families whose template return type is "see below", every
ISO C result on an `N`-bit type is at most `N` ("all possible result
values", [stdbit.h.syn]/1). -/
theorem isoC23_le (f : StdbitFamily) (hf : f.returnUnspecified = true) (N x : Nat)
    (hx : InRange N x) : isoC23 f N x ≤ N := by
  have hc := count_le N x
  have hp : popcount N x ≤ N := by
    unfold popcount
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  cases f <;> simp only [isoC23] <;> first
    | exact absurd hf (by decide)
    | omega
    | (split <;> omega)
    | exact bitWidth_le hx

/-- [stdbit.h.syn]/1, /3: what the draft leaves to the implementation and to
ISO C. -/
structure IsoCStdbit (I : Implementation) where
  /-- /1: "the same semantics as the corresponding type-generic function with
  the same name specified in ISO C 7.18". -/
  sem : StdbitSemantics
  /-- /1: the implementation-defined return type of a function template whose
  return type is not specified in the synopsis, for argument type `T`. -/
  genericReturn : StdbitFamily → Fundamental → Fundamental
  /-- /1: it is an "unsigned integer type" ... -/
  genericReturn_unsigned : ∀ f T, f.returnUnspecified = true → T.isUnsignedInteger = true →
    (genericReturn f T).isUnsignedInteger = true
  /-- /1: ... "large enough to represent all possible result values". -/
  genericReturn_large : ∀ f T, f.returnUnspecified = true → T.isUnsignedInteger = true →
    ∀ x, InRange (I.width T) x → InRange (I.width (genericReturn f T)) (sem f (I.width T) x)

/-- [stdbit.h.syn]/1–2: the outcome of instantiating and calling the function
template of family `f` with `T`: ill-formed unless `T` is an unsigned integer
type (/2); otherwise the return type (synopsis and /1) and the value (/1). -/
def IsoCStdbit.callTemplate {I : Implementation} (C : IsoCStdbit I) (f : StdbitFamily)
    (T : Fundamental) (x : Nat) : Option (Fundamental × Nat) :=
  if T.isUnsignedInteger then
    let r := match f.templateReturn with
      | .unsignedInt => Fundamental.unsignedInt
      | .bool => Fundamental.bool
      | .sameAsParam => T
      | .seeBelow => C.genericReturn f T
    some (r, C.sem f (I.width T) x)
  else none

/-- [stdbit.h.syn] synopsis, /3: a call of a suffixed function: the return
type from the synopsis and the ISO C value. -/
def IsoCStdbit.callSuffixed {I : Implementation} (C : IsoCStdbit I) (f : StdbitFamily)
    (s : StdbitSuffix) (x : Nat) : Fundamental × Nat :=
  let r := match f.suffixedReturn with
    | .bool => Fundamental.bool
    | .sameAsParam => s.paramType
    | _ => Fundamental.unsignedInt
  (r, C.sem f (I.width s.paramType) x)

/-- [stdbit.h.syn]/2: the template can be called exactly for unsigned integer
types. -/
theorem IsoCStdbit.callTemplate_isSome {I : Implementation} (C : IsoCStdbit I)
    (f : StdbitFamily) (T : Fundamental) (x : Nat) :
    (C.callTemplate f T x).isSome = true ↔ stdbitCheck T = .wellFormed := by
  unfold IsoCStdbit.callTemplate stdbitCheck
  cases T.isUnsignedInteger <;> simp

/-- [stdbit.h.syn]/1: the function template applied to the type of a suffixed
function computes the same value as that function ("the corresponding
type-generic function"). -/
theorem IsoCStdbit.callTemplate_suffix {I : Implementation} (C : IsoCStdbit I)
    (f : StdbitFamily) (s : StdbitSuffix) (x : Nat) :
    (C.callTemplate f s.paramType x).map Prod.snd = some (C.callSuffixed f s x).2 := by
  unfold IsoCStdbit.callTemplate IsoCStdbit.callSuffixed
  simp [s.paramType_unsigned]

/-- [stdbit.h.syn]/1: choosing the argument type itself as the return type
satisfies the constraints for the ISO C semantics, on any implementation
whose types are wide enough to hold their own width (`N < 2^N`, always
true). -/
def IsoCStdbit.sameType (I : Implementation) : IsoCStdbit I where
  sem := isoC23
  genericReturn := fun _ T => T
  genericReturn_unsigned := fun _ _ _ h => h
  genericReturn_large := fun f T hf _ x hx =>
    Nat.lt_of_le_of_lt (isoC23_le f hf _ x hx) Nat.lt_two_pow_self

end CppStd.Utilities.Part08
