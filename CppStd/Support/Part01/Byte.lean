import CppStd.Support.Part01.Cstddef

/-!
# [support.types.byteops] `std::byte` type operations

`std::byte` is an enum with fixed underlying type `unsigned char`
([cstddef.syn]), so a byte is a value in `[0, 2^CHAR_BIT)`. Each operation is
the `unsigned int` operation of the draft's "Equivalent to:" clause, with the
result converted back to `byte` (a reduction modulo `2^CHAR_BIT`, [conv.int]
to an enumeration with fixed underlying type). Shifting by an amount that is
not less than the width of `unsigned int` has undefined behavior
([expr.shift]/2); it is modelled by `none`.
-/

namespace CppStd.Support.Part01

/-! ### Arithmetic facts about bits -/

theorem pow_dvd_pow (a b c : Nat) (h : b ≤ c) : a ^ b ∣ a ^ c := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  subst hk
  rw [Nat.pow_add]
  exact Nat.dvd_mul_right _ _

/-- A natural number all of whose bits from `n` on are zero is less than
`2^n` (converse of `Nat.testBit_lt_two_pow`). -/
theorem twoPowPos (n : Nat) : (0 : Nat) < 2 ^ n := Nat.pow_pos (by decide)

theorem lt_two_pow_of_testBit {x n : Nat} (h : ∀ i, n ≤ i → x.testBit i = false) : x < 2 ^ n := by
  have h2 : ∀ j, (x / 2 ^ n).testBit j = false := by
    intro j
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    exact h _ (by omega)
  have h3 : x / 2 ^ n = 0 := Nat.eq_of_testBit_eq (fun j => by rw [h2 j, Nat.zero_testBit])
  rw [Nat.div_eq_zero_iff] at h3
  rcases h3 with h4 | h4
  · exact absurd h4.symm (Nat.ne_of_lt (twoPowPos n))
  · exact h4

theorem testBit_lt_two_pow_iff {x n : Nat} : x < 2 ^ n ↔ ∀ i, n ≤ i → x.testBit i = false :=
  ⟨fun h i hi => Nat.testBit_lt_two_pow
      (lt := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi)), lt_two_pow_of_testBit⟩

theorem lor_lt_two_pow (x y n : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n) : x ||| y < 2 ^ n := by
  rw [testBit_lt_two_pow_iff]
  intro i hi
  rw [Nat.testBit_or,
    Nat.testBit_lt_two_pow (lt := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi)),
    Nat.testBit_lt_two_pow (lt := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hi))]
  rfl

theorem land_lt_two_pow (x y n : Nat) (hx : x < 2 ^ n) : x &&& y < 2 ^ n := by
  rw [testBit_lt_two_pow_iff]
  intro i hi
  rw [Nat.testBit_and,
    Nat.testBit_lt_two_pow (lt := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))]
  simp

theorem xor_lt_two_pow (x y n : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n) : x ^^^ y < 2 ^ n :=
  Nat.xor_lt_two_pow hx hy

/-! ### The operations -/

/-- `std::byte` is `enum class byte : unsigned char`: a byte is a value in
`[0, 2^CHAR_BIT)`. -/
def IsByte (I : Implementation) (b : Nat) : Prop := b < 2 ^ I.width .unsignedChar

/-- Conversion of a nonnegative integer to `byte` ([conv.int] to an
enumeration with fixed underlying type `unsigned char`). -/
def toByte (I : Implementation) (v : Nat) : Nat := v % 2 ^ I.width .unsignedChar

theorem toByte_isByte (I : Implementation) (v : Nat) : IsByte I (toByte I v) :=
  Nat.mod_lt _ (twoPowPos _)

/-- Conversion of `unsigned int` to `byte`: reduction modulo `2^CHAR_BIT`
(characters have at most the width of `unsigned int`). -/
theorem toByte_of_unsigned (I : Implementation) (h : I.width .unsignedChar ≤ I.width .unsignedInt)
    (v : Nat) : toByte I (v % 2 ^ I.width .unsignedInt) = toByte I v := by
  simp only [toByte]
  rw [Nat.mod_mod_of_dvd v (pow_dvd_pow 2 _ _ h)]

/-- `static_cast<unsigned int>(b)` ([support.types.byteops]). -/
def toUnsigned (I : Implementation) (b : Nat) : Nat := b % 2 ^ I.width .unsignedInt

/-- The implementation choices the `byte` operations depend on. -/
structure ByteImpl (I : Implementation) where
  /-- `unsigned char` is not wider than `unsigned int` ([basic.fundamental]/3–5). -/
  char_le_uint : I.width .unsignedChar ≤ I.width .unsignedInt

/-- Shift count that keeps `x << s` / `x >> s` defined ([expr.shift]/2). -/
def shiftCountValid (I : Implementation) (s : Nat) : Prop := s < I.width .unsignedInt

/-- `static_cast<unsigned int>(b) << shift` for `unsigned int`
([expr.shift]/2: multiplication by `2^shift` reduced modulo one more than the
maximum value). -/
def unsignedShl (I : Implementation) (x s : Nat) : Nat := (x * 2 ^ s) % 2 ^ I.width .unsignedInt

/-- `static_cast<unsigned int>(b) >> shift` for `unsigned int`
([expr.shift]/2: division by `2^shift`, which is exact for integers). -/
def unsignedShr (I : Implementation) (x s : Nat) : Nat := x / 2 ^ s

/-- `b << shift`: the result of `static_cast<byte>(static_cast<unsigned int>(b) << shift)`,
or `none` when the shift count makes the behavior undefined. -/
def shl (I : Implementation) (b : Nat) (s : Nat) : Option Nat :=
  if s < I.width .unsignedInt then some (toByte I (unsignedShl I (toUnsigned I b) s)) else none

/-- `b >> shift`. -/
def shr (I : Implementation) (b : Nat) (s : Nat) : Option Nat :=
  if s < I.width .unsignedInt then some (toByte I (unsignedShr I (toUnsigned I b) s)) else none

/-- `l | r`. -/
def orOp (I : Implementation) (l r : Nat) : Nat :=
  toByte I (toUnsigned I l ||| toUnsigned I r)

/-- `l & r`. -/
def andOp (I : Implementation) (l r : Nat) : Nat :=
  toByte I (toUnsigned I l &&& toUnsigned I r)

/-- `l ^ r`. -/
def xorOp (I : Implementation) (l r : Nat) : Nat :=
  toByte I (toUnsigned I l ^^^ toUnsigned I r)

/-- `~b`: `~x` for `unsigned int` is `2^N - 1 - x` ([expr.unary.op]). -/
def notOp (I : Implementation) (b : Nat) : Nat :=
  toByte I (2 ^ I.width .unsignedInt - 1 - toUnsigned I b)

/-- Every operation result is a byte ([support.types.byteops]). -/
theorem shl_isByte (I : Implementation) {b : Nat} {s : Nat} (hs : s < I.width .unsignedInt) :
    IsByte I ((shl I b s).get!) := by
  simp only [shl, hs, ite_true, Option.get!_some]
  exact toByte_isByte I _

theorem shr_isByte (I : Implementation) {b : Nat} {s : Nat} (hs : s < I.width .unsignedInt) :
    IsByte I ((shr I b s).get!) := by
  simp only [shr, hs, ite_true, Option.get!_some]
  exact toByte_isByte I _

theorem or_isByte (B : ByteImpl I) {l r : Nat} (hl : IsByte I l) (hr : IsByte I r) :
    IsByte I (orOp I l r) := by
  unfold orOp
  have h1 : toUnsigned I l = l := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) B.char_le_uint))
  have h2 : toUnsigned I r = r := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) B.char_le_uint))
  rw [toByte, h1, h2]
  unfold IsByte
  exact Nat.mod_lt _ (twoPowPos _)

theorem and_isByte (B : ByteImpl I) {l r : Nat} (hl : IsByte I l) (hr : IsByte I r) :
    IsByte I (andOp I l r) := by
  unfold andOp
  have h1 : toUnsigned I l = l := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) B.char_le_uint))
  have h2 : toUnsigned I r = r := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) B.char_le_uint))
  rw [toByte, h1, h2]
  unfold IsByte
  exact Nat.mod_lt _ (twoPowPos _)

theorem xor_isByte (B : ByteImpl I) {l r : Nat} (hl : IsByte I l) (hr : IsByte I r) :
    IsByte I (xorOp I l r) := by
  unfold xorOp
  have h1 : toUnsigned I l = l := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) B.char_le_uint))
  have h2 : toUnsigned I r = r := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) B.char_le_uint))
  rw [toByte, h1, h2]
  unfold IsByte
  exact Nat.mod_lt _ (twoPowPos _)

theorem not_isByte (I : Implementation) (b : Nat) : IsByte I (notOp I b) := by
  unfold notOp
  rw [toByte]
  exact Nat.mod_lt _ (twoPowPos _)

/-- Shift counts that make the shift undefined give `none`. -/
theorem shl_undefined (I : Implementation) (b : Nat) {s : Nat} (hs : ¬ s < I.width .unsignedInt) :
    shl I b s = none := by
  rw [shl]; simp [hs]

theorem shr_undefined (I : Implementation) (b : Nat) {s : Nat} (hs : ¬ s < I.width .unsignedInt) :
    shr I b s = none := by
  rw [shr]; simp [hs]

/-- [support.types.byteops] `operator<<`: for a byte, the result is the low
`CHAR_BIT` bits of `b * 2^shift`. -/
theorem shl_eq (B : ByteImpl I) {b : Nat} (hb : IsByte I b) {s : Nat} (hs : s < I.width .unsignedInt) :
    (shl I b s).get! = (b * 2 ^ s) % 2 ^ I.width .unsignedChar := by
  simp only [shl, hs, ite_true, Option.get!_some]
  have hmod : toUnsigned I b = b := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) B.char_le_uint))
  simp only [unsignedShl, toByte, hmod]
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 _ _ B.char_le_uint)]

/-- [support.types.byteops] `operator>>`: for a byte, the result is `b / 2^shift`. -/
theorem shr_eq (B : ByteImpl I) {b : Nat} (hb : IsByte I b) {s : Nat} (hs : s < I.width .unsignedInt) :
    (shr I b s).get! = b / 2 ^ s := by
  simp only [shr, hs, ite_true, Option.get!_some]
  have hmod : toUnsigned I b = b := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) B.char_le_uint))
  simp only [unsignedShr, toByte, hmod]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self b (2 ^ s)) hb)]

/-- [support.types.byteops] `operator~`: for a byte, the result is `2^CHAR_BIT - 1 - b`. -/
theorem not_eq (B : ByteImpl I) {b : Nat} (hb : IsByte I b) :
    notOp I b = 2 ^ I.width .unsignedChar - 1 - b := by
  have hmod : toUnsigned I b = b := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) B.char_le_uint))
  unfold notOp
  simp only [toByte, hmod]
  have hA : 2 ^ I.width .unsignedChar ∣ 2 ^ I.width .unsignedInt := pow_dvd_pow _ _ _ B.char_le_uint
  obtain ⟨k, hk⟩ := hA
  have hk1 : k ≠ 0 := by
    intro h0
    rw [h0] at hk
    exact absurd hk.symm (Nat.ne_of_lt (twoPowPos _))
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk1
  rw [hk', Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hk
  unfold IsByte at hb
  have heq : 2 ^ I.width .unsignedInt - 1 - b =
      2 ^ I.width .unsignedChar * k' + (2 ^ I.width .unsignedChar - 1 - b) := by
    omega
  rw [heq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  omega

/-- `to_integer<IntType>(b)` is `static_cast<IntType>(b)` ([conv.integral]):
the value of `b` reduced modulo `2^N`, mapped into the signed range when
`IntType` is signed. -/
def convIntegral (I : Implementation) (t : Fundamental) (v : Nat) : Int :=
  if I.isSigned t then
    let m := v % 2 ^ I.width t
    if m < 2 ^ (I.width t - 1) then m else m - 2 ^ I.width t
  else v % 2 ^ I.width t

/-- `to_integer<IntType>(b)`; the constraint `is_integral_v<IntType>` is a
separate requirement. -/
def toInteger (I : Implementation) (t : Fundamental) (b : Nat) : Int := convIntegral I t b

/-- [support.types.byteops] Constraints: `is_integral_v<IntType>` is `true`
for `operator<<`, `operator>>=`, `operator<<=`, `operator>>` and
`to_integer`; a violated constraint makes the program ill-formed
([temp.constr]). -/
def intTypeConstraint (t : Fundamental) : Requirement :=
  { holds := t.isIntegral = true, onViolation := .illFormed }

theorem intTypeConstraint_bool : (intTypeConstraint .bool).holds := by rfl
theorem intTypeConstraint_int : (intTypeConstraint .int).holds := by rfl
theorem intTypeConstraint_float : (intTypeConstraint .float).holds = false := by rfl

/-- [support.types.byteops] `operator<<=`: equivalent to `b = b << shift`
(the new value of the object `b`). -/
def shlAssign (I : Implementation) (b : Nat) (s : Nat) : Option Nat := shl I b s

/-- [support.types.byteops] `operator>>=`: equivalent to `b = b >> shift`. -/
def shrAssign (I : Implementation) (b : Nat) (s : Nat) : Option Nat := shr I b s

/-- [support.types.byteops] `operator|=`: equivalent to `l = l | r`. -/
def orAssign (I : Implementation) (l r : Nat) : Nat := orOp I l r

/-- [support.types.byteops] `operator&=`: equivalent to `l = l & r`. -/
def andAssign (I : Implementation) (l r : Nat) : Nat := andOp I l r

/-- [support.types.byteops] `operator^=`: equivalent to `l = l ^ r`. -/
def xorAssign (I : Implementation) (l r : Nat) : Nat := xorOp I l r

/-- The names of the `byte` operations and whether each is `noexcept`: all
twelve are ([cstddef.syn], [support.types.byteops]). -/
def byteOpsNoexcept : List (String × Bool) :=
  [("operator<<=", true), ("operator<<", true), ("operator>>=", true), ("operator>>", true),
   ("operator|=", true), ("operator|", true), ("operator&=", true), ("operator&", true),
   ("operator^=", true), ("operator^", true), ("operator~", true), ("to_integer", true)]

/-- Every `byte` operation is `noexcept`. -/
theorem byte_ops_all_noexcept : byteOpsNoexcept.all (fun p => p.2) = true := by decide

theorem byte_ops_all_noexcept' : ∀ p ∈ byteOpsNoexcept, p.2 = true :=
  List.all_eq_true.1 byte_ops_all_noexcept

/-! ### Checks -/

/-- A conventional implementation: 8-bit bytes, 16-bit `short`/`int`,
64-bit `long`/`long long` (LP64). -/
def lp64 : Implementation where
  charBit := 8
  charBit_ge := by decide
  width := fun t => match t with
    | .bool => 1
    | .char | .signedChar | .unsignedChar | .char8T => 8
    | .char16T | .short | .unsignedShort => 16
    | .char32T | .int | .unsignedInt => 32
    | .wcharT | .long | .unsignedLong | .longLong | .unsignedLongLong => 64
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

/-- The `byte` operations of [support.types.byteops] under `lp64`. -/
theorem lp64Byte : ByteImpl lp64 := ⟨by decide⟩

/-- `0b00001111 << 2 == 0b00111100`. -/
example : (shl lp64 15 2).get! = 60 := by decide
/-- `0b11110000 >> 4 == 0b00001111`. -/
example : (shr lp64 240 4).get! = 15 := by decide
/-- `1 << 7 == 128`; `128 << 1` loses the high bit and is `0`. -/
example : (shl lp64 1 7).get! = 128 := by decide
example : (shl lp64 128 1).get! = 0 := by decide
/-- `0xF0 | 0x0F == 0xFF`. -/
example : orOp lp64 240 15 = 255 := by decide
/-- `0xF0 & 0x0F == 0x00`. -/
example : andOp lp64 240 15 = 0 := by decide
/-- `0xFF ^ 0x0F == 0xF0`. -/
example : xorOp lp64 255 15 = 240 := by decide
/-- `~0x0F == 0xF0`. -/
example : notOp lp64 15 = 240 := by decide
/-- `to_integer<int>(0xFF) == 255`. -/
example : toInteger lp64 .int 255 = 255 := by decide
/-- `to_integer<signed char>(0xFF) == -1` ([conv.integral]). -/
example : toInteger lp64 .signedChar 255 = -1 := by decide
/-- Shifting by the width of `unsigned int` is undefined ([expr.shift]). -/
example : shl lp64 1 32 = none := by decide
example : shr lp64 1 32 = none := by decide

end CppStd.Support.Part01
