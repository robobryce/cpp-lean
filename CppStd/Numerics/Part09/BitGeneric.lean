import CppStd.Numerics.Part09.Bit

/-!
# [simd.bit] generic overloads: constraints, preconditions and remarks

The `Nat`-based functions in `Bit.lean` are the semantics of the scalar functions from `<bit>`.
This file lifts them to arbitrary element types with a fixed-width binary representation
(`IntRepr`), which is how the Constraints paragraphs of [simd.bit] enter the formalization,
and captures the Expects and Remarks paragraphs (preconditions, "not a core constant expression").
-/

namespace CppStd.Numerics.Part09

open SimdVec SimdMask

/-! ## The element type model -/

/-- A fixed-width integer type: `width` bits, a bijection between values and `0..<2^width`,
and its signed or unsigned interpretation ([basic.fundamental]/1-2). -/
class IntRepr (T : Type) where
  /-- The number of bits (`numeric_limits<T>::digits`, plus the sign bit for signed types). -/
  width : Nat
  width_pos : 0 < width
  /-- The unsigned bit pattern of a value. -/
  toNat : T → Nat
  /-- The value with a given bit pattern (patterns are taken modulo `2^width`). -/
  ofNat : Nat → T
  toNat_lt : ∀ x, toNat x < 2 ^ width
  ofNat_toNat : ∀ x, ofNat (toNat x) = x
  toNat_ofNat : ∀ m, m < 2 ^ width → toNat (ofNat m) = m
  /-- Whether `T` is an unsigned integer type. -/
  isUnsigned : Bool
  /-- The mathematical value of `x`. -/
  toInt : T → Int
  toInt_eq : ∀ x, toInt x = if isUnsigned then (toNat x : Int)
    else (toNat x : Int) - 2 ^ width * (if 2 ^ (width - 1) ≤ toNat x then 1 else 0)

/-- [basic.fundamental]/2: `T` is an unsigned integer type. -/
def IsUnsignedIntegerType (T : Type) [IntRepr T] : Prop := IntRepr.isUnsigned T = true

/-- [simd.bit]/1: `T` models `integral` — a type with a fixed-width representation. -/
def IsIntegerType (T : Type) : Prop := Nonempty (IntRepr T)

/-- Every unsigned integer type is integral. -/
theorem isIntegerType_of_unsigned {T : Type} [IntRepr T] : IsIntegerType T := ⟨inferInstance⟩

/-- An unsigned integer type's value is its bit pattern. -/
theorem toInt_eq_toNat {T : Type} [IntRepr T] (h : IsUnsignedIntegerType T) (x : T) :
    IntRepr.toInt x = (IntRepr.toNat x : Int) := by
  rw [IntRepr.toInt_eq, ite_eq_left (show IntRepr.isUnsigned T = true from h)]

/-- The unsigned `w`-bit type `Fin (2^w)` ([basic.fundamental]/2), for `w ≥ 1`. -/
instance finRepr (w : Nat) : IntRepr (Fin (2 ^ (w + 1))) where
  width := w + 1
  width_pos := Nat.succ_pos w
  toNat := fun x => x.val
  ofNat := fun m => ⟨m % 2 ^ (w + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  toNat_lt := fun x => x.isLt
  ofNat_toNat := fun x => Fin.ext (Nat.mod_eq_of_lt x.isLt)
  toNat_ofNat := fun _m h => Nat.mod_eq_of_lt h
  isUnsigned := true
  toInt := fun x => (x.val : Int)
  toInt_eq := fun _x => rfl

theorem finRepr_width (w : Nat) : IntRepr.width (Fin (2 ^ (w + 1))) = w + 1 := rfl

theorem fin_unsigned (w : Nat) : IsUnsignedIntegerType (Fin (2 ^ (w + 1))) := rfl

/-! ## Lifting the scalar semantics -/

variable {T R X S : Type} [IntRepr T] [IntRepr R] [IntRepr X] [IntRepr S]

/-- Apply a scalar `<bit>` function (on `Nat` semantics) element-wise through the
representation. -/
def liftNat (f : Nat → Nat) (v : SimdVec T) : SimdVec T := v.map (fun a => IntRepr.ofNat (f (IntRepr.toNat a)))

/-- Element-wise predicate returning a `basic_mask`. -/
def liftMask (f : Nat → Bool) (v : SimdVec T) : SimdMask := ⟨v.elems.map (fun a => f (IntRepr.toNat a))⟩

/-- Element-wise binary scalar function on two vectors of (possibly different) integer types. -/
def liftNat2 (f : Nat → Nat → Nat) (x : SimdVec X) (s : SimdVec S) : SimdVec X :=
  x.map2 (fun a b => IntRepr.ofNat (T := X) (f (IntRepr.toNat a) (IntRepr.toNat b))) s

/-- Element-wise scalar function with a result of another integer type (`rebind_t<R, V>`). -/
def liftTo (f : Nat → Nat) (v : SimdVec T) : SimdVec R := v.map (fun a => IntRepr.ofNat (T := R) (f (IntRepr.toNat a)))

theorem liftNat_size (f : Nat → Nat) (v : SimdVec T) : (liftNat f v).size = v.size := by simp [liftNat]

theorem liftNat2_size (f : Nat → Nat → Nat) (x : SimdVec X) (s : SimdVec S) :
    (liftNat2 f x s).size = min x.size s.size := by simp [liftNat2]

theorem liftTo_size (f : Nat → Nat) (v : SimdVec T) : (liftTo (R := R) f v).size = v.size := by
  simp [liftTo]

theorem liftMask_size (f : Nat → Bool) (v : SimdVec T) : (liftMask f v).size = v.size := by
  simp [liftMask, size_eq]

/-- [simd.bit] (Returns): the lifted function is the scalar function on the bit pattern of each
element, provided the scalar result is representable. -/
theorem liftNat_nth {f : Nat → Nat} {v : SimdVec T} {i : Nat} (h : i < v.size)
    (hf : f (IntRepr.toNat (v[i]'h)) < 2 ^ IntRepr.width T) :
    IntRepr.toNat ((liftNat f v)[i]'(by simp only [liftNat_size]; exact h)) = f (IntRepr.toNat (v[i]'h)) := by
  simp only [liftNat]
  show IntRepr.toNat ((v.map (fun a => IntRepr.ofNat (T := T) (f (IntRepr.toNat a)))).nth i _) = _
  rw [map_nth _ h]
  exact IntRepr.toNat_ofNat _ hf

theorem liftMask_nth {f : Nat → Bool} {v : SimdVec T} {i : Nat} (h : i < v.size) :
    (liftMask f v)[i]'(by rw [liftMask_size]; exact h) = f (IntRepr.toNat (v[i]'h)) := by
  show (v.elems.map (fun a => f (IntRepr.toNat a)))[i]'(by rw [List.length_map]; exact h) = _
  rw [List.getElem_map]
  rfl

theorem liftNat2_nth {f : Nat → Nat → Nat} {x : SimdVec X} {s : SimdVec S} {i : Nat} (hx : i < x.size)
    (hs : i < s.size) (hf : f (IntRepr.toNat (x[i]'hx)) (IntRepr.toNat (s[i]'hs)) < 2 ^ IntRepr.width X) :
    IntRepr.toNat ((liftNat2 f x s)[i]'(by simp only [liftNat2_size]; omega)) =
      f (IntRepr.toNat (x[i]'hx)) (IntRepr.toNat (s[i]'hs)) := by
  simp only [liftNat2]
  show IntRepr.toNat (((x.map2 (fun a b => IntRepr.ofNat (T := X) (f (IntRepr.toNat a) (IntRepr.toNat b)))) s).nth i _) = _
  rw [map2_nth _ hx hs]
  exact IntRepr.toNat_ofNat _ hf

theorem liftTo_nth {f : Nat → Nat} {v : SimdVec T} {i : Nat} (h : i < v.size)
    (hf : f (IntRepr.toNat (v[i]'h)) < 2 ^ IntRepr.width R) :
    IntRepr.toNat ((liftTo (R := R) f v)[i]'(by simp only [liftTo_size]; exact h)) = f (IntRepr.toNat (v[i]'h)) := by
  simp only [liftTo]
  show IntRepr.toNat ((v.map (fun a => IntRepr.ofNat (T := R) (f (IntRepr.toNat a)))).nth i _) = _
  rw [map_nth _ h]
  exact IntRepr.toNat_ofNat _ hf

/-! ## The overloads and their Constraints paragraphs -/

/-- [simd.bit]/1 (Constraints): `V::value_type` models `integral`. -/
def gbyteswap (v : SimdVec T) : SimdVec T := liftNat (byteSwap (IntRepr.width T)) v

/-- `byteswap` on a type whose width is a whole number of bytes. -/
theorem gbyteswap_nth {v : SimdVec T} (hw : IntRepr.width T % 8 = 0) {i : Nat} (h : i < v.size) :
    IntRepr.toNat ((gbyteswap (T := T) v)[i]'(by simp only [gbyteswap, liftNat_size]; exact h)) =
      byteSwap (IntRepr.width T) (IntRepr.toNat (v[i]'h)) := by
  refine liftNat_nth h ?_
  have h8 : 8 * (IntRepr.width T / 8) = IntRepr.width T :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hw)
  have hn : IntRepr.toNat (v[i]'h) < 2 ^ (8 * (IntRepr.width T / 8)) := by
    rw [h8]; exact IntRepr.toNat_lt _
  exact Nat.lt_of_lt_of_le (byteSwap_lt_two_pow hn)
    (Nat.pow_le_pow_right (n := 2) (i := 8 * (IntRepr.width T / 8)) (j := IntRepr.width T) (by omega) (Nat.mul_div_le _ 8))

/-- [simd.bit]/2 (Constraints): `V::value_type` is an unsigned integer type. -/
def gbitReverse (v : SimdVec T) : SimdVec T := liftNat (bitReverse (IntRepr.width T)) v

theorem gbitReverse_nth {v : SimdVec T} {i : Nat} (h : i < v.size) :
    IntRepr.toNat ((gbitReverse (T := T) v)[i]'(by simp only [gbitReverse, liftNat_size]; exact h)) =
      bitReverse (IntRepr.width T) (IntRepr.toNat (v[i]'h)) :=
  liftNat_nth h (bitReverseGo_lt_two_pow _ _ (IntRepr.toNat_lt _))

/-- [simd.bit]/3 (Expects): the smallest power of two at least `v[i]` is representable. -/
def GBitCeilRepresentable (v : SimdVec T) : Prop :=
  ∀ i (h : i < v.size), bitCeil (IntRepr.toNat (v[i]'h)) < 2 ^ IntRepr.width T

/-- [simd.bit]/3 (Constraints): unsigned; `bit_ceil(v)`. -/
def gbitCeil (v : SimdVec T) : SimdVec T := liftNat bitCeil v

theorem gbitCeil_nth {v : SimdVec T} (hp : GBitCeilRepresentable v) {i : Nat} (h : i < v.size) :
    IntRepr.toNat ((gbitCeil (T := T) v)[i]'(by simp only [gbitCeil, liftNat_size]; exact h)) = bitCeil (IntRepr.toNat (v[i]'h)) :=
  liftNat_nth h (hp i h)

/-- [simd.bit]/4 (Constraints): unsigned; `bit_floor(v)`. -/
def gbitFloor (v : SimdVec T) : SimdVec T := liftNat bitFloor v

theorem gbitFloor_nth {v : SimdVec T} {i : Nat} (h : i < v.size) :
    IntRepr.toNat ((gbitFloor (T := T) v)[i]'(by simp only [gbitFloor, liftNat_size]; exact h)) = bitFloor (IntRepr.toNat (v[i]'h)) :=
  liftNat_nth h (Nat.lt_of_le_of_lt (bitFloor_le _) (IntRepr.toNat_lt _))

/-- [simd.bit]/5 (Constraints): unsigned; `has_single_bit(v)` returns `V::mask_type`. -/
def ghasSingleBit (v : SimdVec T) : SimdMask := liftMask hasSingleBit v

theorem ghasSingleBit_nth {v : SimdVec T} {i : Nat} (h : i < v.size) :
    (ghasSingleBit (T := T) v)[i]'(by rw [ghasSingleBit, liftMask_size]; exact h) =
      hasSingleBit (IntRepr.toNat (v[i]'h)) := liftMask_nth h

/-- [simd.bit]/6 (Constraints): both value types are signed or unsigned integer types,
the vectors have the same size and the types the same width. -/
structure GShlConstraints (x : SimdVec X) (s : SimdVec S) : Prop where
  /-- `VX::size() == VS::size()`. -/
  sameSize : x.size = s.size
  /-- `sizeof(VX::value_type) == sizeof(VS::value_type)`. -/
  sameWidth : IntRepr.width X = IntRepr.width S

/-- [simd.bit]/6: `shl(x, s)` with a vector shift count; `x << s` in `T` wraps modulo `2^w`. -/
def gshl (x : SimdVec X) (s : SimdVec S) : SimdVec X :=
  liftNat2 (fun a b => (a <<< b) % 2 ^ IntRepr.width X) x s

/-- [simd.bit]/6: `shr(x, s)`. -/
def gshr (x : SimdVec X) (s : SimdVec S) : SimdVec X := liftNat2 (fun a b => a >>> b) x s

theorem gshl_nth {x : SimdVec X} {s : SimdVec S} {i : Nat} (hx : i < x.size) (hs : i < s.size) :
    IntRepr.toNat ((gshl x s)[i]'(by simp only [gshl, liftNat2_size]; omega)) =
      (IntRepr.toNat (x[i]'hx) <<< IntRepr.toNat (s[i]'hs)) % 2 ^ IntRepr.width X :=
  liftNat2_nth hx hs (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem gshr_nth {x : SimdVec X} {s : SimdVec S} {i : Nat} (hx : i < x.size) (hs : i < s.size) :
    IntRepr.toNat ((gshr x s)[i]'(by simp only [gshr, liftNat2_size]; omega)) =
      IntRepr.toNat (x[i]'hx) >>> IntRepr.toNat (s[i]'hs) :=
  liftNat2_nth hx hs (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (Nat.shiftRight_eq_div_pow _ _))
    (Nat.div_le_self _ _)) (IntRepr.toNat_lt _))

/-- When the shifted value is representable, `gshl` is the plain shift. -/
theorem gshl_nth_of_lt {x : SimdVec X} {s : SimdVec S} {i : Nat} (hx : i < x.size) (hs : i < s.size)
    (h : IntRepr.toNat (x[i]'hx) <<< IntRepr.toNat (s[i]'hs) < 2 ^ IntRepr.width X) :
    IntRepr.toNat ((gshl x s)[i]'(by simp only [gshl, liftNat2_size]; omega)) =
      IntRepr.toNat (x[i]'hx) <<< IntRepr.toNat (s[i]'hs) := by
  rw [gshl_nth hx hs, Nat.mod_eq_of_lt h]

/-- [simd.bit]/7 (Constraints): `VX::value_type` and `S` are signed or unsigned integer types;
`shl(x, s)` with a scalar shift count. -/
def gshlScalar (x : SimdVec X) (s : S) : SimdVec X :=
  liftNat (fun a => (a <<< IntRepr.toNat s) % 2 ^ IntRepr.width X) x

/-- [simd.bit]/7: `shr(x, s)`. -/
def gshrScalar (x : SimdVec X) (s : S) : SimdVec X := liftNat (fun a => a >>> IntRepr.toNat s) x

theorem gshlScalar_nth {x : SimdVec X} {s : S} {i : Nat} (h : i < x.size) :
    IntRepr.toNat ((gshlScalar x s)[i]'(by simp only [gshlScalar, liftNat_size]; exact h)) =
      (IntRepr.toNat (x[i]'h) <<< IntRepr.toNat s) % 2 ^ IntRepr.width X :=
  liftNat_nth h (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem gshrScalar_nth {x : SimdVec X} {s : S} {i : Nat} (h : i < x.size) :
    IntRepr.toNat ((gshrScalar x s)[i]'(by simp only [gshrScalar, liftNat_size]; exact h)) =
      IntRepr.toNat (x[i]'h) >>> IntRepr.toNat s :=
  liftNat_nth h (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (Nat.shiftRight_eq_div_pow _ _))
    (Nat.div_le_self _ _)) (IntRepr.toNat_lt _))

/-- [simd.bit]/8 (Expects): `v1[i] > 0` for all `i` (for `bit_repeat`). -/
def GRepeatPositive (v1 : SimdVec S) : Prop := ∀ i (h : i < v1.size), 0 < IntRepr.toNat (v1[i]'h)

/-- [simd.bit]/8 (Constraints): `V0::value_type` unsigned, `V1::value_type` integral, same
size and width; `rotl(v0, v1)` with a vector rotation count. -/
def grotl (v0 : SimdVec X) (v1 : SimdVec S) : SimdVec X := liftNat2 (rotl (IntRepr.width X)) v0 v1

/-- [simd.bit]/8: `rotr(v0, v1)`. -/
def grotr (v0 : SimdVec X) (v1 : SimdVec S) : SimdVec X := liftNat2 (rotr (IntRepr.width X)) v0 v1

/-- [simd.bit]/8: `bit_repeat(v0, v1)`. -/
def gbitRepeat (v0 : SimdVec X) (v1 : SimdVec S) : SimdVec X := liftNat2 (bitRepeat (IntRepr.width X)) v0 v1

theorem grotl_nth {v0 : SimdVec X} {v1 : SimdVec S} {i : Nat} (h0 : i < v0.size) (h1 : i < v1.size) :
    IntRepr.toNat ((grotl v0 v1)[i]'(by simp only [grotl, liftNat2_size]; omega)) =
      rotl (IntRepr.width X) (IntRepr.toNat (v0[i]'h0)) (IntRepr.toNat (v1[i]'h1)) :=
  liftNat2_nth h0 h1 (rotl_lt_two_pow (IntRepr.toNat_lt _))

theorem grotr_nth {v0 : SimdVec X} {v1 : SimdVec S} {i : Nat} (h0 : i < v0.size) (h1 : i < v1.size) :
    IntRepr.toNat ((grotr v0 v1)[i]'(by simp only [grotr, liftNat2_size]; omega)) =
      rotr (IntRepr.width X) (IntRepr.toNat (v0[i]'h0)) (IntRepr.toNat (v1[i]'h1)) :=
  liftNat2_nth h0 h1 (rotr_lt_two_pow (IntRepr.toNat_lt _))

theorem gbitRepeat_nth {v0 : SimdVec X} {v1 : SimdVec S} {i : Nat} (h0 : i < v0.size) (h1 : i < v1.size) :
    IntRepr.toNat ((gbitRepeat v0 v1)[i]'(by simp only [gbitRepeat, liftNat2_size]; omega)) =
      bitRepeat (IntRepr.width X) (IntRepr.toNat (v0[i]'h0)) (IntRepr.toNat (v1[i]'h1)) :=
  liftNat2_nth h0 h1 (bitRepeatGo_lt_two_pow _ _ _)

/-- [simd.bit]/9 (Constraints): unsigned; `rotl(v, s)` with a scalar rotation count. -/
def grotlScalar (v : SimdVec T) (s : Int) : SimdVec T :=
  liftNat (fun a => rotl (IntRepr.width T) a (Int.toNat s)) v

/-- [simd.bit]/9: `rotr(v, s)`; a negative `s` rotates by `-s` to the right ([bit.rotr]/3). -/
def grotrScalar (v : SimdVec T) (s : Int) : SimdVec T :=
  liftNat (fun a => if s < 0 then rotl (IntRepr.width T) a (Int.toNat (-s)) else rotr (IntRepr.width T) a (Int.toNat s)) v

theorem grotlScalar_nth {v : SimdVec T} {s : Int} {i : Nat} (h : i < v.size) :
    IntRepr.toNat ((grotlScalar v s)[i]'(by simp only [grotlScalar, liftNat_size]; exact h)) =
      rotl (IntRepr.width T) (IntRepr.toNat (v[i]'h)) (Int.toNat s) :=
  liftNat_nth h (rotl_lt_two_pow (IntRepr.toNat_lt _))

/-- [simd.bit]/9: `bit_repeat(v, l)`; precondition `l > 0`. -/
def gbitRepeatScalar (v : SimdVec T) (l : Int) : SimdVec T :=
  liftNat (fun a => bitRepeat (IntRepr.width T) a (Int.toNat l)) v

theorem gbitRepeatScalar_nth {v : SimdVec T} {l : Int} (_hl : 0 < l) {i : Nat} (h : i < v.size) :
    IntRepr.toNat ((gbitRepeatScalar v l)[i]'(by simp only [gbitRepeatScalar, liftNat_size]; exact h)) =
      bitRepeat (IntRepr.width T) (IntRepr.toNat (v[i]'h)) (Int.toNat l) :=
  liftNat_nth h (bitRepeatGo_lt_two_pow _ _ _)

/-- [simd.bit]/10 (Constraints): unsigned; `bit_width(v)` returns `rebind_t<make_signed_t<value_type>, V>`. -/
def gbitWidth (v : SimdVec T) : SimdVec R := liftTo bitWidth v

/-- [simd.bit]/10: `countl_zero(v)`. -/
def gcountlZero (v : SimdVec T) : SimdVec R := liftTo (fun n => IntRepr.width T - bitWidth n) v

theorem bitWidth_le_of_lt_two_pow {n w : Nat} (h : n < 2 ^ w) : bitWidth n ≤ w := by
  cases n with
  | zero => simp [bitWidth, bitWidthGo]
  | succ n =>
    have h3 : 2 ^ (bitWidth (n + 1) - 1) ≤ n + 1 := two_pow_pred_bitWidth (by omega)
    have hle : bitWidth (n + 1) - 1 < w := by
      rcases Nat.lt_or_ge (bitWidth (n + 1) - 1) w with hle | hc
      · exact hle
      · exact absurd (Nat.le_trans (Nat.pow_le_pow_right (n := 2) (i := w) (j := bitWidth (n + 1) - 1) (by omega) hc) h3)
          (Nat.not_le_of_lt h)
    have hw : 0 < bitWidth (n + 1) := bitWidth_pos (by omega)
    omega

theorem gbitWidth_nth {v : SimdVec T} {i : Nat} (h : i < v.size)
    (hr : bitWidth (IntRepr.toNat (v[i]'h)) < 2 ^ IntRepr.width R) :
    IntRepr.toNat ((gbitWidth (R := R) v)[i]'(by simp only [gbitWidth, liftTo_size]; exact h)) = bitWidth (IntRepr.toNat (v[i]'h)) :=
  liftTo_nth h hr

theorem gcountlZero_nth {v : SimdVec T} {i : Nat} (h : i < v.size)
    (hr : IntRepr.width T < 2 ^ IntRepr.width R) :
    IntRepr.toNat ((gcountlZero (R := R) v)[i]'(by simp only [gcountlZero, liftTo_size]; exact h)) =
      IntRepr.width T - bitWidth (IntRepr.toNat (v[i]'h)) :=
  liftTo_nth h (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr)

/-- [simd.bit]/11 (Constraints): unsigned; `bit_compress(v, m)` with a vector mask. -/
def gbitCompress (v m : SimdVec T) : SimdVec T := liftNat2 bitCompress v m

/-- [simd.bit]/11: `bit_expand(v, m)`. -/
def gbitExpand (v m : SimdVec T) : SimdVec T := liftNat2 bitExpand v m

theorem gbitCompress_nth {v m : SimdVec T} {i : Nat} (hv : i < v.size) (hm : i < m.size) :
    IntRepr.toNat ((gbitCompress (T := T) v m)[i]'(by simp only [gbitCompress, liftNat2_size]; omega)) =
      bitCompress (IntRepr.toNat (v[i]'hv)) (IntRepr.toNat (m[i]'hm)) := by
  refine liftNat2_nth hv hm ?_
  exact Nat.lt_of_lt_of_le (bitCompress_lt_two_pow _ _)
    (Nat.pow_le_pow_right (by omega) (bitWidth_le_of_lt_two_pow (IntRepr.toNat_lt _)))

/-- [simd.bit]/12 (Constraints): unsigned; `bit_compress(v, m)` with a scalar mask. -/
def gbitCompressScalar (v : SimdVec T) (m : T) : SimdVec T := liftNat (fun a => bitCompress a (IntRepr.toNat m)) v

/-- [simd.bit]/12: `bit_expand(v, m)`. -/
def gbitExpandScalar (v : SimdVec T) (m : T) : SimdVec T := liftNat (fun a => bitExpand a (IntRepr.toNat m)) v

theorem gbitCompressScalar_nth {v : SimdVec T} {m : T} {i : Nat} (h : i < v.size) :
    IntRepr.toNat ((gbitCompressScalar (T := T) v m)[i]'(by simp only [gbitCompressScalar, liftNat_size]; exact h)) =
      bitCompress (IntRepr.toNat (v[i]'h)) (IntRepr.toNat m) := by
  refine liftNat_nth h ?_
  exact Nat.lt_of_lt_of_le (bitCompress_lt_two_pow _ _)
    (Nat.pow_le_pow_right (by omega) (bitWidth_le_of_lt_two_pow (IntRepr.toNat_lt m)))

/-! ## The Remarks paragraphs: preconditions and core constant expressions -/

/-- [expr.const.core]/5.4: a function call expression whose precondition is not satisfied is
not a core constant expression. `isCoreConstant E` says that the call `E` is a core constant
expression; `precond E` is the disjunction of its preconditions. -/
structure CoreConstantPreconditions {E : Type} (isCoreConstant precond : E → Prop) : Prop where
  not_core_of_violated : ∀ e, ¬ precond e → ¬ isCoreConstant e

/-- [simd.bit]/3 (Remarks): `bit_ceil(v)` with a non-representable result is not a core
constant expression. -/
theorem gbitCeil_not_coreConstant (isCoreConstant precond : SimdVec T → Prop)
    (h : CoreConstantPreconditions isCoreConstant precond)
    (hpre : ∀ v : SimdVec T, precond (gbitCeil (T := T) v) ↔ GBitCeilRepresentable v)
    (v : SimdVec T) (hv : ¬ GBitCeilRepresentable v) : ¬ isCoreConstant (gbitCeil (T := T) v) :=
  h.not_core_of_violated _ (fun hp => hv ((hpre v).mp hp))

/-- [simd.bit]/8 (Remarks): `rotl`, `rotr` and `bit_repeat` are core constant expressions only
if their preconditions hold; for `bit_repeat`, `v1[i] > 0`. -/
theorem gbitRepeat_not_coreConstant (isCoreConstant precond : SimdVec X → Prop)
    (h : CoreConstantPreconditions isCoreConstant precond)
    (hpre : ∀ v0 : SimdVec X, ∀ v1 : SimdVec S, precond (gbitRepeat v0 v1) ↔ GRepeatPositive v1)
    (v0 : SimdVec X) (v1 : SimdVec S) (hv : ¬ GRepeatPositive v1) :
    ¬ isCoreConstant (gbitRepeat v0 v1) :=
  h.not_core_of_violated _ (fun hp => hv ((hpre v0 v1).mp hp))

/-- [simd.bit]/9 (Remarks): `bit_repeat(v, l)` is not a core constant expression unless `l > 0`. -/
theorem gbitRepeatScalar_not_coreConstant (isCoreConstant precond : SimdVec T → Prop)
    (h : CoreConstantPreconditions isCoreConstant precond)
    (hpre : ∀ v : SimdVec T, ∀ l : Int, precond (gbitRepeatScalar v l) ↔ 0 < l)
    (v : SimdVec T) (l : Int) (hl : ¬ 0 < l) : ¬ isCoreConstant (gbitRepeatScalar (T := T) v l) :=
  h.not_core_of_violated _ (fun hp => hl ((hpre v l).mp hp))

end CppStd.Numerics.Part09
