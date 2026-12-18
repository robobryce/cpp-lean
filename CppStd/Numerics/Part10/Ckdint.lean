import CppStd.Core
import CppStd.Lex.Integer

/-!
# [numerics.c] C compatibility: `<stdckdint.h>`
-/

namespace CppStd.Numerics.Part10

/-! ## [stdckdint.h.syn] -/

/-- [stdckdint.h.syn]: `#define __STDC_VERSION_STDCKDINT_H__ 202311L`: the
macro's replacement is the decimal *integer-literal* 202311 with suffix
`L`. -/
def stdcVersionStdckdintH : Lex.IntegerLiteral :=
  { kind := .decimal, value := 202311, suffix := { unsigned := false, length := .long } }

/-- [stdckdint.h.syn]: the three function templates of the synopsis,
`ckd_add`, `ckd_sub`, `ckd_mul`; each has the signature
`template<class type1, class type2, class type3>
bool f(type1* result, type2 a, type3 b)`. -/
inductive CkdOp where
  | add | sub | mul
  deriving Repr, DecidableEq

/-- [stdckdint.h.syn]: all function templates of the header. -/
def CkdOp.all : List CkdOp := [.add, .sub, .mul]

/-- [stdckdint.h.syn]: the synopsis lists exactly these. -/
theorem CkdOp.mem_all (op : CkdOp) : op ∈ CkdOp.all := by cases op <;> decide

/-! ## [numerics.c.ckdint] -/

/-- [numerics.c.ckdint]/1 *Mandates* (one type): a signed or unsigned
integer type ([basic.fundamental]); this excludes `bool`, the character
types `char`, `wchar_t`, `char8_t`, `char16_t`, `char32_t`, and non-integer
types. -/
def isCkdType (t : Fundamental) : Bool := t.isSignedInteger || t.isUnsignedInteger

/-- [numerics.c.ckdint]/1 *Mandates*: each of `type1`, `type2`, `type3` is a
signed or unsigned integer type; otherwise the program is ill-formed. -/
def ckdMandates (type1 type2 type3 : Fundamental) : Conformance :=
  if isCkdType type1 && isCkdType type2 && isCkdType type3 then .wellFormed else .illFormed

example : ckdMandates .int .unsignedLong .signedChar = .wellFormed := by decide
example : ckdMandates .bool .int .int = .illFormed := by decide
example : ckdMandates .int .char .int = .illFormed := by decide
example : ckdMandates .int .int .double = .illFormed := by decide
example : ckdMandates (.extSigned 0) (.extUnsigned 1) .longLong = .wellFormed := by decide

/-- [numerics.c.ckdint]/2 via ISO C 7.20.1: the mathematical result of the
operation, "as if both operands were represented in a signed integer type
with infinite range". -/
def CkdOp.exact : CkdOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- [numerics.c.ckdint]/2 via ISO C 7.20.1: conversion of the infinitely
ranged result to `type1` when it is not representable: "the computed result
... wrapped around to the width of `*result`": the unique value of the type
congruent to `v` modulo `2^width`. -/
def wrap (I : Implementation) (t : Fundamental) (v : Int) : Int :=
  if I.isSigned t then
    (v + 2 ^ (I.width t - 1)) % 2 ^ I.width t - 2 ^ (I.width t - 1)
  else v % 2 ^ I.width t

/-- Outcome of a checked operation: the value assigned to `*result` and the
`bool` returned. -/
structure CkdResult where
  /-- Value stored in `*result`. -/
  stored : Int
  /-- Return value: `false` if `stored` correctly represents the
  mathematical result, `true` otherwise. -/
  returned : Bool
  deriving Repr, DecidableEq

/-- [numerics.c.ckdint]/2 *Remarks*: each function template has the same
semantics as the type-generic macro of the same name in ISO C 7.20: compute
`a op b` exactly, store the result converted (wrapped) to `type1` in
`*result`, and return `false` iff the stored value correctly represents the
mathematical result. The operand values `a`, `b` are values of `type2`,
`type3`. -/
def ckd (I : Implementation) (op : CkdOp) (type1 : Fundamental) (a b : Int) : CkdResult :=
  let e := op.exact a b
  { stored := wrap I type1 e, returned := decide (wrap I type1 e ≠ e) }

/-- [stdckdint.h.syn]: `ckd_add`. -/
def ckdAdd (I : Implementation) := ckd I .add
/-- [stdckdint.h.syn]: `ckd_sub`. -/
def ckdSub (I : Implementation) := ckd I .sub
/-- [stdckdint.h.syn]: `ckd_mul`. -/
def ckdMul (I : Implementation) := ckd I .mul

private theorem two_pow_pred (w : Nat) (h : 0 < w) : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
  cases w with
  | zero => omega
  | succ w => rw [Nat.add_sub_cancel, Int.pow_succ, Int.mul_comm]

private theorem signed_wrap_range (P v : Int) (hP : 0 < P) :
    -P ≤ (v + P) % (2 * P) - P ∧ (v + P) % (2 * P) - P < P := by
  have h1 := Int.emod_nonneg (v + P) (by omega : 2 * P ≠ 0)
  have h2 := Int.emod_lt_of_pos (v + P) (by omega : 0 < 2 * P)
  generalize (v + P) % (2 * P) = r at *
  omega

private theorem signed_wrap_id (P v : Int) (h1 : -P ≤ v) (h2 : v < P) :
    (v + P) % (2 * P) - P = v := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- For a type satisfying the mandate, signedness is that of its integer
category and it is not `bool`. -/
theorem isCkdType_facts (I : Implementation) {t : Fundamental} (h : isCkdType t = true) :
    t ≠ .bool ∧ I.isSigned t = t.isSignedInteger := by
  cases t <;> simp_all [isCkdType, Implementation.isSigned, Fundamental.isSignedInteger,
    Fundamental.isUnsignedInteger, Fundamental.isStandardSigned, Fundamental.isStandardUnsigned]

/-- [numerics.c.ckdint]/2: the value stored in `*result` is always a value
of `type1`. -/
theorem wrap_representable (I : Implementation) {t : Fundamental} (h : isCkdType t = true)
    (hw : 0 < I.width t) (v : Int) : I.representable t (wrap I t v) := by
  have hb := (isCkdType_facts I h).1
  have hP : (0 : Int) < 2 ^ (I.width t - 1) := Int.pow_pos (by decide)
  unfold Implementation.representable wrap
  simp only [hb, ↓reduceIte]
  split
  · rw [two_pow_pred _ hw]
    exact signed_wrap_range _ v hP
  · have hM : (0 : Int) < 2 ^ I.width t := Int.pow_pos (by decide)
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM⟩

/-- [numerics.c.ckdint]/2: wrapping leaves a value unchanged exactly when it
is representable in the type. -/
theorem wrap_eq_iff (I : Implementation) {t : Fundamental} (h : isCkdType t = true)
    (hw : 0 < I.width t) (v : Int) : wrap I t v = v ↔ I.representable t v := by
  constructor
  · intro e
    have := wrap_representable I h hw v
    rwa [e] at this
  · have hb := (isCkdType_facts I h).1
    unfold Implementation.representable wrap
    simp only [hb, ↓reduceIte]
    split
    · rw [two_pow_pred _ hw]
      intro ⟨h1, h2⟩
      exact signed_wrap_id _ v h1 h2
    · intro ⟨h1, h2⟩
      exact Int.emod_eq_of_lt h1 h2

/-- [numerics.c.ckdint]/2: the stored value is congruent to the mathematical
result modulo `2^N`, `N` the width of `type1` ("wrapped around"). -/
theorem wrap_congr (I : Implementation) (t : Fundamental) (v : Int) :
    ((2 : Int) ^ I.width t) ∣ (wrap I t v - v) := by
  unfold wrap
  split
  · refine ⟨-((v + 2 ^ (I.width t - 1)) / 2 ^ I.width t), ?_⟩
    rw [Int.emod_def, Int.mul_neg]
    generalize (2 : Int) ^ I.width t * ((v + 2 ^ (I.width t - 1)) / 2 ^ I.width t) = z
    generalize (2 : Int) ^ (I.width t - 1) = P
    omega
  · refine ⟨-(v / 2 ^ I.width t), ?_⟩
    rw [Int.emod_def, Int.mul_neg]
    generalize (2 : Int) ^ I.width t * (v / 2 ^ I.width t) = z
    omega

/-- [numerics.c.ckdint]/2 (ISO C 7.20.1 *Returns*): the function returns
`false` iff the mathematical result is representable in `type1`, in which
case `*result` holds exactly that result. -/
theorem ckd_returned_false_iff (I : Implementation) (op : CkdOp) {type1 : Fundamental}
    (h : isCkdType type1 = true) (hw : 0 < I.width type1) (a b : Int) :
    (ckd I op type1 a b).returned = false ↔ I.representable type1 (op.exact a b) := by
  rw [← wrap_eq_iff I h hw]
  simp [ckd]

/-- [numerics.c.ckdint]/2: when the function returns `false`, the stored
value is the mathematical result. -/
theorem ckd_stored_of_returned_false (I : Implementation) (op : CkdOp) (type1 : Fundamental)
    (a b : Int) (h : (ckd I op type1 a b).returned = false) :
    (ckd I op type1 a b).stored = op.exact a b := by
  simpa [ckd] using h

/-- [numerics.c.ckdint]/2: the stored value is always a value of `type1`. -/
theorem ckd_stored_representable (I : Implementation) (op : CkdOp) {type1 : Fundamental}
    (h : isCkdType type1 = true) (hw : 0 < I.width type1) (a b : Int) :
    I.representable type1 (ckd I op type1 a b).stored :=
  wrap_representable I h hw _

/-- A sample implementation (LP64: 8/16/32/64/64-bit integer types, 32-bit
`wchar_t`) used to check the semantics on concrete values. -/
def lp64 : Implementation where
  charBit := 8
  charBit_ge := by decide
  width
    | .bool | .char | .signedChar | .unsignedChar | .char8T => 8
    | .short | .unsignedShort | .char16T => 16
    | .int | .unsignedInt | .char32T | .wcharT => 32
    | .long | .unsignedLong | .longLong | .unsignedLongLong => 64
    | .extSigned _ | .extUnsigned _ => 128
    | _ => 0
  charIsSigned := true
  wcharIsSigned := true
  width_schar := by decide
  width_short := by decide
  width_int := by decide
  width_long := by decide
  width_llong := by decide
  width_mono := by decide
  width_unsigned := by intro t; cases t <;> rfl

-- `INT_MAX + 1` into `int`: wraps to `INT_MIN`, reports overflow.
#guard ckdAdd lp64 .int 2147483647 1 = ⟨-2147483648, true⟩
-- The same sum into `long`: exact.
#guard ckdAdd lp64 .long 2147483647 1 = ⟨2147483648, false⟩
-- `0 - 1` into `unsigned int`.
#guard ckdSub lp64 .unsignedInt 0 1 = ⟨4294967295, true⟩
-- `-1 + 2` with mixed operand signedness into `unsigned char`.
#guard ckdAdd lp64 .unsignedChar (-1) 2 = ⟨1, false⟩
#guard ckdMul lp64 .unsignedChar 16 16 = ⟨0, true⟩
#guard ckdMul lp64 .signedChar 16 8 = ⟨-128, true⟩
#guard ckdMul lp64 .short (-128) 256 = ⟨-32768, false⟩
#guard ckdSub lp64 .signedChar (-128) 1 = ⟨127, true⟩

end CppStd.Numerics.Part10
