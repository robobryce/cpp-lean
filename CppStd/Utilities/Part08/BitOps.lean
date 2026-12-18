import CppStd.Utilities.Part08.BitCast

/-!
# [bit.pow.two], [bit.shift], [bit.rotate], [bit.count]

Model. A value of an unsigned integer type `T` with `N =
numeric_limits<T>::digits` is a natural number `x < 2 ^ N`. The functions
take `N` as a parameter where the draft's specification depends on it.
-/

namespace CppStd.Utilities.Part08

/-- `numeric_limits<T>::digits` for an unsigned integer type `T` under an
implementation: its width ([basic.fundamental]/2, [numeric.limits.members]). -/
def digits (I : Implementation) (t : Fundamental) : Nat := I.width t

/-- [bit.pow.two] (auxiliary) `x` is a value of an unsigned integer type with `N` digits. -/
def InRange (N x : Nat) : Prop := x < 2 ^ N

/-- [bit.pow.two] Decidability instance. -/
instance (N x : Nat) : Decidable (InRange N x) := inferInstanceAs (Decidable (_ < _))

/-! ## [bit.pow.two] -/

/-- [bit.pow.two]/2: "`x` is an integral power of two". -/
def IsPow2 (x : Nat) : Prop := ∃ k, x = 2 ^ k

/-- [bit.pow.two]/2: `has_single_bit(x)`. -/
def hasSingleBit (x : Nat) : Bool := x == 2 ^ x.log2

/-- [bit.pow.two]/2: `has_single_bit` returns `true` exactly for the integral
powers of two. -/
theorem hasSingleBit_iff (x : Nat) : hasSingleBit x = true ↔ IsPow2 x := by
  unfold hasSingleBit IsPow2
  constructor
  · intro h; exact ⟨x.log2, by simpa using h⟩
  · rintro ⟨k, rfl⟩; simp [Nat.log2_two_pow]

/-- [bit.pow.two]/2: zero has no single bit. -/
theorem hasSingleBit_zero : hasSingleBit 0 = false := by decide

/-- [bit.pow.two]/3: `N`, "the smallest power of 2 greater than or equal to
`x`". -/
def bitCeilN (x : Nat) : Nat := if x ≤ 1 then 1 else 2 ^ ((x - 1).log2 + 1)

/-- [bit.pow.two]/3: `bitCeilN x` is a power of 2 ... -/
theorem bitCeilN_isPow2 (x : Nat) : IsPow2 (bitCeilN x) := by
  unfold bitCeilN; split
  · exact ⟨0, rfl⟩
  · exact ⟨_, rfl⟩

/-- [bit.pow.two] (auxiliary) ... greater than or equal to `x` ... -/
theorem le_bitCeilN (x : Nat) : x ≤ bitCeilN x := by
  unfold bitCeilN; split
  · assumption
  · have := @Nat.lt_log2_self (x - 1); omega

/-- [bit.pow.two] (auxiliary) ... and the smallest such. -/
theorem bitCeilN_le {x y : Nat} (hy : IsPow2 y) (h : x ≤ y) : bitCeilN x ≤ y := by
  obtain ⟨k, rfl⟩ := hy
  unfold bitCeilN; split
  · exact Nat.pow_pos (by decide)
  · have h1 : x - 1 < 2 ^ k := by omega
    have h2 : (x - 1).log2 < k := (Nat.log2_lt (by omega)).2 h1
    exact Nat.pow_le_pow_right (by decide) h2

/-- [bit.pow.two]/5 (*Preconditions:*), /6 (*Returns:*), /7 (*Throws:*
Nothing), /8 (*Remarks:*): the outcome of one call of a function with a
*Preconditions:* element that is not `noexcept` (`bit_ceil`; also `bit_repeat`,
[bit.permute]/6–9). -/
structure PrecondCall where
  /-- /5: whether `N` is representable as a value of type `T`. -/
  preconditionHolds : Bool
  /-- /6: the returned value, when the precondition holds. -/
  result : Option Nat
  /-- /5: violating a precondition is undefined behavior
  ([structure.specifications]). -/
  behavior : BehaviorClass
  /-- /8: a call that violates the precondition is not a core constant
  expression. -/
  isCoreConstant : Bool
  /-- /7: *Throws:* Nothing. -/
  mayThrow : Bool
  deriving Repr, DecidableEq

/-- [bit.pow.two]/3–8: `bit_ceil(x)` for a type with `N` digits. -/
def bitCeil (N x : Nat) : PrecondCall :=
  if bitCeilN x < 2 ^ N then
    { preconditionHolds := true, result := some (bitCeilN x), behavior := .defined,
      isCoreConstant := true, mayThrow := false }
  else
    { preconditionHolds := false, result := none, behavior := .undefined,
      isCoreConstant := false, mayThrow := false }

/-- [bit.pow.two]/5: the precondition holds exactly when `x ≤ 2 ^ (N - 1)`
(for `N ≥ 1`). -/
theorem bitCeil_precondition_iff (N x : Nat) (hN : 0 < N) :
    (bitCeil N x).preconditionHolds = true ↔ x ≤ 2 ^ (N - 1) := by
  have key : bitCeilN x < 2 ^ N ↔ x ≤ 2 ^ (N - 1) := by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := bitCeilN_isPow2 x
      rw [hk] at h
      have hkN : k < N := (Nat.pow_lt_pow_iff_right (by decide)).1 h
      have : 2 ^ k ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have := le_bitCeilN x
      omega
    · intro h
      have := bitCeilN_le ⟨N - 1, rfl⟩ h
      have : 2 ^ (N - 1) < 2 ^ N := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
  unfold bitCeil
  split <;> simp_all

/-- [bit.pow.two]/10: `bit_floor(x)`: "If `x == 0`, `0`; otherwise the
maximal value `y` such that `has_single_bit(y)` is `true` and `y <= x`". -/
def bitFloor (x : Nat) : Nat := if x = 0 then 0 else 2 ^ x.log2

/-- [bit.pow.two] Auxiliary lemma. -/
theorem bitFloor_le (x : Nat) : bitFloor x ≤ x := by
  unfold bitFloor; split
  · omega
  · exact Nat.log2_self_le (by assumption)

/-- [bit.pow.two] Auxiliary lemma. -/
theorem hasSingleBit_bitFloor {x : Nat} (h : x ≠ 0) : hasSingleBit (bitFloor x) = true := by
  rw [hasSingleBit_iff]; unfold bitFloor; simp only [h, ite_false]; exact ⟨_, rfl⟩

/-- [bit.pow.two]/10: maximality. -/
theorem le_bitFloor {x y : Nat} (hy : hasSingleBit y = true) (h : y ≤ x) : y ≤ bitFloor x := by
  obtain ⟨k, rfl⟩ := (hasSingleBit_iff y).1 hy
  have hx : x ≠ 0 := by have : 0 < 2 ^ k := Nat.pow_pos (by decide); omega
  unfold bitFloor; simp only [hx, ite_false]
  exact Nat.pow_le_pow_right (by decide) ((Nat.le_log2 hx).2 h)

/-- [bit.pow.two]/10: the result is representable in `T` (so `bit_floor` can
be `noexcept` without a precondition). -/
theorem bitFloor_inRange {N x : Nat} (h : InRange N x) : InRange N (bitFloor x) :=
  Nat.lt_of_le_of_lt (bitFloor_le x) h

/-- [bit.pow.two]/12: `bit_width(x)`: "If `x == 0`, `0`; otherwise one plus
the base-2 logarithm of `x`, with any fractional part discarded." -/
def bitWidth (x : Nat) : Nat := if x = 0 then 0 else x.log2 + 1

/-- [bit.pow.two]/12: `bit_width(x)` is the least number of bits needed to
represent `x`. -/
theorem lt_two_pow_bitWidth (x : Nat) : x < 2 ^ bitWidth x := by
  unfold bitWidth; split
  · subst_vars; decide
  · exact Nat.lt_log2_self

/-- [bit.pow.two] Auxiliary lemma. -/
theorem bitWidth_le {N x : Nat} (h : x < 2 ^ N) : bitWidth x ≤ N := by
  unfold bitWidth; split
  · omega
  · have := (Nat.log2_lt (by assumption)).2 h; omega

/-- [bit.pow.two]/10, /12: `bit_floor(x) == 1 << (bit_width(x) - 1)` for
nonzero `x`. -/
theorem bitFloor_eq_bitWidth {x : Nat} (h : x ≠ 0) : bitFloor x = 2 ^ (bitWidth x - 1) := by
  simp [bitFloor, bitWidth, h]

#guard (List.range 10).map hasSingleBit ==
  [false, true, true, false, true, false, false, false, true, false]
#guard (List.range 10).map bitCeilN == [1, 1, 2, 4, 4, 8, 8, 8, 8, 16]
#guard (List.range 10).map bitFloor == [0, 1, 2, 2, 4, 4, 4, 4, 8, 8]
#guard (List.range 10).map bitWidth == [0, 1, 2, 2, 3, 3, 3, 3, 4, 4]
#guard (bitCeil 8 128).result == some 128
#guard (bitCeil 8 129).behavior == .undefined && !(bitCeil 8 129).isCoreConstant
#guard (bitCeil 8 0).result == some 1

/-! ## [bit.shift] -/

/-- A signed or unsigned integer type, as far as [bit.shift] is concerned:
signedness and width ([basic.fundamental]). -/
structure IntTy where
  signed : Bool
  width : Nat
  deriving Repr, DecidableEq

/-- [bit.shift] (auxiliary) The integer type of a fundamental type under an implementation. -/
def IntTy.of (I : Implementation) (t : Fundamental) : IntTy := ⟨I.isSigned t, I.width t⟩

/-- Values of the type ([basic.fundamental]/1–2). -/
def IntTy.Represents (T : IntTy) (v : Int) : Prop :=
  if T.signed then -(2 ^ (T.width - 1) : Int) ≤ v ∧ v < 2 ^ (T.width - 1)
  else 0 ≤ v ∧ v < 2 ^ T.width

/-- [bit.shift] Decidability instance. -/
instance (T : IntTy) (v : Int) : Decidable (T.Represents v) := by
  unfold IntTy.Represents; split <;> infer_instance

/-- [bit.shift]/1: "converted to `T` as if by `static_cast<T>(r)`":
[conv.integral]/3, the unique value congruent to `r` modulo `2 ^ width`. -/
def IntTy.convert (T : IntTy) (r : Int) : Int :=
  if T.signed then r.bmod (2 ^ T.width) else r % ((2 ^ T.width : Nat) : Int)

/-- [bit.shift]/3, /5: `x × 2^s` "rounded towards negative infinity", in a
hypothetical integer type with sufficient range ([bit.shift]/1). -/
def scaleFloor (x s : Int) : Int :=
  if 0 ≤ s then x * 2 ^ s.toNat else Int.fdiv x (2 ^ (-s).toNat)

/-- [bit.shift]/3: `shl(x, s)`. -/
def shl (T : IntTy) (x s : Int) : Int := T.convert (scaleFloor x s)

/-- [bit.shift]/5: `shr(x, s)`: `x × 2^(-s)` rounded towards negative infinity. -/
def shr (T : IntTy) (x s : Int) : Int := T.convert (scaleFloor x (-s))

/-- [bit.shift]/3, /5: shifting right by `s` is shifting left by `-s`. -/
theorem shr_eq_shl_neg (T : IntTy) (x s : Int) : shr T x s = shl T x (-s) := rfl

/-- [bit.shift] Auxiliary lemma. -/
theorem shl_eq_shr_neg (T : IntTy) (x s : Int) : shl T x s = shr T x (-s) := by
  simp [shl, shr]

/-- [bit.shift]/1: the converted result of an unsigned shift is a value of
`T`, for every shift amount (there is no precondition on `s`). -/
theorem convert_unsigned_represents (w : Nat) (r : Int) :
    (IntTy.mk false w).Represents ((IntTy.mk false w).convert r) := by
  simp only [IntTy.Represents, IntTy.convert, Bool.false_eq_true, ite_false]
  have hpos : (0 : Int) < ((2 ^ w : Nat) : Int) := by
    have : 0 < 2 ^ w := Nat.pow_pos (by decide)
    omega
  refine ⟨Int.emod_nonneg _ (by omega), ?_⟩
  have := Int.emod_lt_of_pos r hpos
  simpa using this

/-- [bit.shift]/1: a value of `T` converts to itself (unsigned case), so
`shl(x, 0) == x`. -/
theorem shl_zero_unsigned (w : Nat) (x : Int) (h : (IntTy.mk false w).Represents x) :
    shl ⟨false, w⟩ x 0 = x := by
  simp only [IntTy.Represents, Bool.false_eq_true, ite_false] at h
  simp only [shl, scaleFloor, IntTy.convert, Bool.false_eq_true, ite_false]
  simp only [Int.le_refl, ite_true, Int.toNat_zero, Int.pow_zero, Int.mul_one]
  apply Int.emod_eq_of_lt h.1
  simpa using h.2

section ShiftChecks
/-- [bit.shift] Test fixture for the checks below. -/
private def u8 : IntTy := ⟨false, 8⟩
/-- [bit.shift] Test fixture for the checks below. -/
private def i8 : IntTy := ⟨true, 8⟩

#guard shl u8 1 3 == 8
#guard shl u8 1 8 == 0            -- no undefined behavior for s ≥ width
#guard shl u8 0x81 1 == 0x02      -- conversion to T is modular
#guard shl u8 0x80 (-7) == 1      -- negative shift amounts shift the other way
#guard shr u8 0xff 4 == 0x0f
#guard shr u8 0xff 100 == 0
#guard shr u8 1 (-3) == 8
#guard shr i8 (-1) 100 == -1      -- rounding towards negative infinity
#guard shr i8 (-7) 1 == -4
#guard shl i8 (-7) (-1) == -4
#guard shl i8 1 7 == -128         -- 128 converted to an 8-bit signed type
#guard shl i8 (-1) 9 == 0
#guard shr i8 127 7 == 0
#guard shr i8 (-128) 7 == -1
end ShiftChecks

/-! ## [bit.rotate] -/

/-- [bit.rotate]/4: `(x << r) | (x >> (N - r))` for `0 < r < N`, evaluated in
the `N`-digit unsigned type `T` (so `x << r` is reduced modulo `2 ^ N`). -/
def rotlPos (N x r : Nat) : Nat := ((x <<< r) % 2 ^ N) ||| (x >>> (N - r))

/-- [bit.rotate]/7: `(x >> r) | (x << (N - r))` for `0 < r < N`. -/
def rotrPos (N x r : Nat) : Nat := (x >>> r) ||| ((x <<< (N - r)) % 2 ^ N)

/-- [bit.rotate]/3, /6: "Let `r` be `s % N`": the C++ `%` on `int`
truncates towards zero ([expr.mul]/4). -/
def rotateAmount (N : Nat) (s : Int) : Int := s.tmod N

/-- [bit.rotate]/4 as a function of `r`: "If `r` is `0`, `x`; if `r` is
positive, `(x << r) | (x >> (N - r))`; if `r` is negative, `rotr(x, -r)`" —
the last unfolded one step (`rotr(x, -r)` has rotation amount `-r > 0`, see
`rotl_neg`). -/
def rotlBy (N x : Nat) (r : Int) : Nat :=
  if r = 0 then x
  else if 0 < r then rotlPos N x r.toNat
  else rotrPos N x (-r).toNat

/-- [bit.rotate]/7 as a function of `r`: "If `r` is `0`, `x`; if `r` is
positive, `(x >> r) | (x << (N - r))`; if `r` is negative, `rotl(x, -r)`". -/
def rotrBy (N x : Nat) (r : Int) : Nat :=
  if r = 0 then x
  else if 0 < r then rotrPos N x r.toNat
  else rotlPos N x (-r).toNat

/-- [bit.rotate]/4: `rotl(x, s)`. -/
def rotl (N x : Nat) (s : Int) : Nat := rotlBy N x (rotateAmount N s)

/-- [bit.rotate]/7: `rotr(x, s)`. -/
def rotr (N x : Nat) (s : Int) : Nat := rotrBy N x (rotateAmount N s)

/-- [bit.rotate] (auxiliary) `(-s) % N == -(s % N)` for truncating `%`. -/
theorem rotateAmount_neg (N : Nat) (s : Int) : rotateAmount N (-s) = -rotateAmount N s := by
  simp [rotateAmount, Int.neg_tmod]

/-- [bit.rotate] (auxiliary) `(s % N) % N == s % N`. -/
theorem rotateAmount_idem (N : Nat) (s : Int) :
    rotateAmount N (rotateAmount N s) = rotateAmount N s := by
  simp [rotateAmount]

/-- [bit.rotate] Auxiliary lemma. -/
theorem rotrBy_eq_rotlBy_neg (N x : Nat) (r : Int) : rotrBy N x r = rotlBy N x (-r) := by
  unfold rotrBy rotlBy
  by_cases h0 : r = 0
  · subst h0; simp
  · by_cases hp : 0 < r
    · rw [if_neg h0, if_pos hp, if_neg (by omega), if_neg (by omega), Int.neg_neg]
    · rw [if_neg h0, if_neg hp, if_neg (by omega), if_pos (by omega)]

/-- [bit.rotate]/4, /7: rotating right by `s` is rotating left by `-s`. -/
theorem rotr_eq_rotl_neg (N x : Nat) (s : Int) : rotr N x s = rotl N x (-s) := by
  unfold rotr rotl
  rw [rotateAmount_neg, rotrBy_eq_rotlBy_neg]

/-- [bit.rotate]/4, third case, literally: if `r` is negative, `rotl(x, s)`
is `rotr(x, -r)` (the equation in fact holds for every `r`). -/
theorem rotl_neg (N x : Nat) (s : Int) (_h : rotateAmount N s < 0) :
    rotl N x s = rotr N x (-rotateAmount N s) := by
  rw [rotr_eq_rotl_neg, Int.neg_neg]
  unfold rotl
  rw [rotateAmount_idem]

/-- [bit.rotate]/7, third case, literally. -/
theorem rotr_neg (N x : Nat) (s : Int) (_h : rotateAmount N s < 0) :
    rotr N x s = rotl N x (-rotateAmount N s) := by
  unfold rotr rotl
  rw [rotateAmount_neg, rotateAmount_idem, rotrBy_eq_rotlBy_neg]

#guard rotl 8 0b10010001 1 == 0b00100011
#guard rotl 8 0b10010001 9 == 0b00100011
#guard rotl 8 0b10010001 (-1) == 0b11001000
#guard rotr 8 0b10010001 1 == 0b11001000
#guard rotr 8 0b10010001 (-1) == 0b00100011
#guard rotl 8 0xab 0 == 0xab && rotl 8 0xab 8 == 0xab && rotr 8 0xab (-16) == 0xab

/-- [bit.rotate]: for an 8-digit type and all shift amounts in `[-17, 17]`,
rotation stays in range, `rotr` undoes `rotl`, and rotations preserve the
number of one bits. -/
example : (List.range 256).all (fun x => (List.range 35).all (fun k =>
    let s : Int := (k : Int) - 17
    decide (rotl 8 x s < 256) && rotr 8 (rotl 8 x s) s == x && rotl 8 (rotr 8 x s) s == x)) =
    true := by decide +kernel

/-! ## [bit.count] -/

/-- The `n`-th least significant bit of the value `x` ([bit.count],
[bit.permute]/1). -/
def bitAt (x n : Nat) : Bool := x.testBit n

/-- [bit.count]/3: `countl_zero(x)`: "The number of consecutive `0` bits in
the value of `x`, starting from the most significant bit" (bit `N - 1`,
[bit.count]/1). -/
def countlZero (N x : Nat) : Nat :=
  ((List.range N).reverse.takeWhile (fun n => !bitAt x n)).length

/-- [bit.count]/5: `countl_one(x)`: consecutive `1` bits from the most
significant bit. -/
def countlOne (N x : Nat) : Nat :=
  ((List.range N).reverse.takeWhile (fun n => bitAt x n)).length

/-- [bit.count]/7: `countr_zero(x)`: consecutive `0` bits from the least
significant bit. -/
def countrZero (N x : Nat) : Nat :=
  ((List.range N).takeWhile (fun n => !bitAt x n)).length

/-- [bit.count]/9: `countr_one(x)`: consecutive `1` bits from the least
significant bit. -/
def countrOne (N x : Nat) : Nat :=
  ((List.range N).takeWhile (fun n => bitAt x n)).length

/-- [bit.count]/11: `popcount(x)`: "The number of `1` bits in the value of
`x`." -/
def popcount (N x : Nat) : Nat := ((List.range N).filter (fun n => bitAt x n)).length

/-- [bit.count] Auxiliary lemma. -/
theorem takeWhile_eq_self {α : Type} (p : α → Bool) (l : List α) (h : ∀ a ∈ l, p a = true) :
    l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.takeWhile, h a (by simp)]
    rw [ih (fun b hb => h b (by simp [hb]))]

/-- [bit.count]/3 note: `countl_zero` "returns `N` if `x == 0`". -/
theorem countlZero_zero (N : Nat) : countlZero N 0 = N := by
  unfold countlZero
  rw [takeWhile_eq_self _ _ (by simp [bitAt])]; simp

/-- [bit.count]/7 note: `countr_zero` "returns `N` if `x == 0`". -/
theorem countrZero_zero (N : Nat) : countrZero N 0 = N := by
  unfold countrZero
  rw [takeWhile_eq_self _ _ (by simp [bitAt])]; simp

/-- [bit.count]/5 note: `countl_one` "returns `N` if `x ==
numeric_limits<T>::max()`". -/
theorem countlOne_max (N : Nat) : countlOne N (2 ^ N - 1) = N := by
  unfold countlOne
  rw [takeWhile_eq_self _ _ (by
    intro a ha
    simp only [List.mem_reverse, List.mem_range] at ha
    simp [bitAt, Nat.testBit_two_pow_sub_one, ha])]
  simp

/-- [bit.count]/9 note: `countr_one` "returns `N` if `x ==
numeric_limits<T>::max()`". -/
theorem countrOne_max (N : Nat) : countrOne N (2 ^ N - 1) = N := by
  unfold countrOne
  rw [takeWhile_eq_self _ _ (by
    intro a ha
    simp only [List.mem_range] at ha
    simp [bitAt, Nat.testBit_two_pow_sub_one, ha])]
  simp

/-- [bit.count] (auxiliary) All five counts are at most `N`, hence representable in the `int` return
type. -/
theorem count_le (N x : Nat) :
    countlZero N x ≤ N ∧ countlOne N x ≤ N ∧ countrZero N x ≤ N ∧ countrOne N x ≤ N ∧
      popcount N x ≤ N := by
  have h1 : ∀ (p : Nat → Bool) (l : List Nat), (l.takeWhile p).length ≤ l.length := by
    intro p l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.takeWhile]; split <;> simp <;> omega
  have h2 : ∀ (p : Nat → Bool) (l : List Nat), (l.filter p).length ≤ l.length :=
    fun p l => List.length_filter_le p l
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h1 (fun n => !bitAt x n) (List.range N).reverse; simpa [countlZero] using this
  · have := h1 (fun n => bitAt x n) (List.range N).reverse; simpa [countlOne] using this
  · have := h1 (fun n => !bitAt x n) (List.range N); simpa [countrZero] using this
  · have := h1 (fun n => bitAt x n) (List.range N); simpa [countrOne] using this
  · have := h2 (fun n => bitAt x n) (List.range N); simpa [popcount] using this

#guard countlZero 8 0b00010100 == 3 && countlOne 8 0b11100101 == 3
#guard countrZero 8 0b00010100 == 2 && countrOne 8 0b11100111 == 3
#guard popcount 8 0b11100101 == 5 && popcount 32 0xffffffff == 32
#guard countlZero 32 1 == 31 && countrZero 32 0x80000000 == 31

/-- Relations among [bit.count] and [bit.pow.two] for every value of an
8-digit type: `countl_zero(x) == N - bit_width(x)`, `countl_one(x) ==
countl_zero(~x)`, `countr_one(x) == countr_zero(~x)`, `has_single_bit(x) ==
(popcount(x) == 1)`, `popcount(x) + popcount(~x) == N`. -/
example : (List.range 256).all (fun x =>
    countlZero 8 x == 8 - bitWidth x &&
    countlOne 8 x == countlZero 8 (255 - x) &&
    countrOne 8 x == countrZero 8 (255 - x) &&
    hasSingleBit x == (popcount 8 x == 1) &&
    popcount 8 x + popcount 8 (255 - x) == 8) = true := by decide +kernel

end CppStd.Utilities.Part08
