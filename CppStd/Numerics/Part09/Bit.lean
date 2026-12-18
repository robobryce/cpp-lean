import CppStd.Numerics.Part09.Alg

/-!
# [simd.bit] Bit manipulation

The unsigned integer element type is modelled by `Nat` (an unsigned integer type
of width `w` is a `Nat` below `2^w`).  Each scalar function from `<bit>` is
given a fuel-based implementation together with its key properties; the SIMD
overloads are element-wise applications.
-/

namespace CppStd.Numerics.Part09

open SimdVec SimdMask

/-! ## Scalar helpers -/

theorem div2_add {n : Nat} (_h : 0 < n) : 2 * (n / 2) + n % 2 = n := by
  have := Nat.div_add_mod n 2
  omega

theorem mod2_lt (n : Nat) : n % 2 < 2 := Nat.mod_lt _ (by decide)

/-- Fuel-based `bit_width`: number of bits needed to represent `n`. -/
def bitWidthGo : Nat → Nat → Nat
  | 0, _ => 0
  | _f + 1, 0 => 0
  | f + 1, n + 1 => 1 + bitWidthGo f ((n + 1) / 2)

/-- `std::bit_width`. -/
def bitWidth (n : Nat) : Nat := bitWidthGo n n

theorem bitWidthGo_pos {f n : Nat} (h : 0 < n) (hf : n ≤ f) : 0 < bitWidthGo f n := by
  match f, n, hf with
  | f+1, n+1, hf => simp only [bitWidthGo]; omega
  | 0, _, hf => omega
  | _+1, 0, _ => omega

theorem bitWidth_pos {n : Nat} (h : 0 < n) : 0 < bitWidth n := bitWidthGo_pos h (Nat.le_refl _)

/-- `n < 2 ^ bit_width(n)`: `bit_width` counts enough bits. -/
theorem lt_two_pow_bitWidthGo : ∀ (f n : Nat), n ≤ f → n < 2 ^ bitWidthGo f n := by
  intro f
  induction f with
  | zero => intro n hn; simp only [bitWidthGo]; omega
  | succ f ih =>
    intro n hn
    cases n with
    | zero => simp [bitWidthGo]
    | succ n =>
      have hdiv : (n + 1) / 2 ≤ f := by omega
      have ih' := ih ((n + 1) / 2) hdiv
      have h1 : 2 ^ (1 + bitWidthGo f ((n + 1) / 2)) = 2 * 2 ^ bitWidthGo f ((n + 1) / 2) := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      have := div2_add (n := n + 1) (by omega)
      have m2 := mod2_lt (n + 1)
      simp only [bitWidthGo, h1]
      omega

theorem lt_two_pow_bitWidth (n : Nat) : n < 2 ^ bitWidth n := lt_two_pow_bitWidthGo n n (Nat.le_refl _)

/-- `2 ^ (bit_width(n) - 1) ≤ n` for `n > 0`: `bit_width` counts no more bits than needed. -/
theorem two_pow_pred_bitWidthGo : ∀ (f n : Nat), n ≤ f → 0 < n → 2 ^ (bitWidthGo f n - 1) ≤ n := by
  intro f
  induction f with
  | zero => intro n hn h; omega
  | succ f ih =>
    intro n hn h
    cases n with
    | zero => omega
    | succ n =>
      have hdiv : (n + 1) / 2 ≤ f := by omega
      simp only [bitWidthGo]
      rcases Nat.eq_zero_or_pos ((n + 1) / 2) with h0 | h0
      · rw [h0]; cases f <;> simp [bitWidthGo]
      · have hK : 1 ≤ bitWidthGo f ((n + 1) / 2) := bitWidthGo_pos h0 hdiv
        have e : 1 + bitWidthGo f ((n + 1) / 2) - 1 = bitWidthGo f ((n + 1) / 2) - 1 + 1 := by omega
        rw [e, Nat.pow_succ]
        calc 2 ^ (bitWidthGo f ((n + 1) / 2) - 1) * 2 ≤ ((n + 1) / 2) * 2 :=
              Nat.mul_le_mul_right 2 (ih _ hdiv h0)
          _ = 2 * ((n + 1) / 2) := Nat.mul_comm _ _
          _ ≤ n + 1 := Nat.mul_div_le (n + 1) 2

theorem two_pow_pred_bitWidth {n : Nat} (h : 0 < n) : 2 ^ (bitWidth n - 1) ≤ n :=
  two_pow_pred_bitWidthGo n n (Nat.le_refl _) h

/-- Fuel-based `popcount`. -/
def popcountGo : Nat → Nat → Nat
  | 0, _ => 0
  | _f + 1, 0 => 0
  | f + 1, n + 1 => (if (n + 1) % 2 = 1 then 1 else 0) + popcountGo f ((n + 1) / 2)

/-- `std::popcount`. -/
def popcount (n : Nat) : Nat := popcountGo n n

theorem popcountGo_zero {f n : Nat} (hn : n ≤ f) : popcountGo f n = 0 → n = 0 := by
  match f, n, hn with
  | 0, _, hn => intro _; exact Nat.le_zero.1 hn
  | f+1, 0, _ => intro _; rfl
  | f+1, n+1, hn =>
    intro h
    simp only [popcountGo] at h
    have hdiv : (n + 1) / 2 ≤ f := by omega
    split at h
    · have h0 : popcountGo f ((n + 1) / 2) = 0 := by omega
      have := popcountGo_zero (f := f) hdiv h0
      omega
    · have h0 : popcountGo f ((n + 1) / 2) = 0 := by omega
      have := popcountGo_zero (f := f) hdiv h0
      omega

theorem popcount_zero {n : Nat} : popcount n = 0 → n = 0 := popcountGo_zero (Nat.le_refl _)

theorem popcountGo_pow_two : ∀ (f k : Nat), 2 ^ k ≤ f → popcountGo f (2 ^ k) = 1 := by
  intro f
  induction f with
  | zero => intro k hk; exact absurd hk (Nat.not_le.2 (Nat.pow_pos (a := 2) (by omega)))
  | succ f ih =>
    intro k hk
    cases k with
    | zero => cases f <;> simp [popcountGo, Nat.pow_zero]
    | succ k =>
      have hk' : 2 ^ k ≤ f := by
        rw [Nat.pow_succ] at hk; omega
      have hp : 0 < 2 ^ k := Nat.pow_pos (by omega)
      generalize hN : 2 ^ k = N at hp
      have e : 2 ^ (k + 1) = (2 * N - 1) + 1 := by rw [Nat.pow_succ, ← hN]; omega
      rw [e, popcountGo, ite_eq_right (by omega)]
      have hd : (2 * N - 1 + 1) / 2 = 2 ^ k := by rw [← hN]; omega
      rw [hd, ih k hk']

theorem le_two_pow (k : Nat) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have : 0 < 2 ^ k := Nat.pow_pos (by omega)
    omega

theorem popcount_pow_two (k : Nat) : popcount (2 ^ k) = 1 :=
  popcountGo_pow_two _ _ (Nat.le_refl _)

/-- A number has a single bit set iff it is a power of two. -/
theorem popcountGo_one : ∀ (f n : Nat), n ≤ f → popcountGo f n = 1 → ∃ k, n = 2 ^ k := by
  intro f
  induction f with
  | zero => intro n hn h; simp at hn; simp [popcountGo] at h
  | succ f ih =>
    intro n hn h
    cases n with
    | zero => simp [popcountGo] at h
    | succ n =>
      have hdiv : (n + 1) / 2 ≤ f := by omega
      simp only [popcountGo] at h
      split at h
      · have h0 : popcountGo f ((n + 1) / 2) = 0 := by omega
        have := popcountGo_zero (f := f) hdiv h0
        exact ⟨0, by omega⟩
      · rename_i hodd
        have h1 : popcountGo f ((n + 1) / 2) = 1 := by omega
        obtain ⟨k, hk⟩ := ih _ hdiv h1
        have hdm := div2_add (n := n + 1) (by omega)
        have hodd0 : (n + 1) % 2 = 0 := by omega
        rw [hodd0] at hdm
        refine ⟨k + 1, ?_⟩
        rw [Nat.pow_succ]
        rw [hk] at hdm
        omega

theorem popcount_one {n : Nat} (h : popcount n = 1) : ∃ k, n = 2 ^ k := popcountGo_one _ _ (Nat.le_refl _) h

/-- `std::has_single_bit`. -/
def hasSingleBit (n : Nat) : Bool := popcount n == 1

theorem hasSingleBit_pow_two (k : Nat) : hasSingleBit (2 ^ k) = true := by
  simp [hasSingleBit, popcount_pow_two]

theorem hasSingleBit_iff {n : Nat} : hasSingleBit n = true ↔ ∃ k, n = 2 ^ k := by
  simp only [hasSingleBit, beq_iff_eq]
  constructor
  · intro h; exact popcount_one h
  · rintro ⟨k, rfl⟩; exact popcount_pow_two k

/-- Fuel-based `bit_floor`: largest power of two not exceeding `n`. -/
def bitFloorGo : Nat → Nat → Nat
  | 0, _ => 0
  | _f + 1, 0 => 0
  | _f + 1, 1 => 1
  | f + 1, n + 2 => 2 * bitFloorGo f ((n + 2) / 2)

/-- `std::bit_floor`. -/
def bitFloor (n : Nat) : Nat := bitFloorGo n n

/-- Fuel-based `bit_ceil`: smallest power of two at least `n`. -/
def bitCeilGo : Nat → Nat → Nat
  | 0, _ => 1
  | _f + 1, 0 => 1
  | _f + 1, 1 => 1
  | f + 1, n + 2 => 2 * bitCeilGo f ((n + 3) / 2)

/-- `std::bit_ceil`. -/
def bitCeil (n : Nat) : Nat := bitCeilGo n n

theorem bitCeilGo_pos : ∀ (f n : Nat), n ≤ f → 0 < bitCeilGo f n := by
  intro f
  induction f with
  | zero => intro n _; simp [bitCeilGo]
  | succ f ih =>
    intro n hn
    cases n with
    | zero => simp [bitCeilGo]
    | succ n =>
      cases n with
      | zero => simp [bitCeilGo]
      | succ n =>
      have hdiv : (n + 3) / 2 ≤ f := by omega
      simp only [bitCeilGo]
      have := ih _ hdiv
      omega

/-- `n ≤ bit_ceil(n)`. -/
theorem le_bitCeilGo : ∀ (f n : Nat), n ≤ f → n ≤ bitCeilGo f n := by
  intro f
  induction f with
  | zero => intro n hn; omega
  | succ f ih =>
    intro n hn
    cases n with
    | zero => simp [bitCeilGo]
    | succ n =>
      cases n with
      | zero => simp [bitCeilGo]
      | succ n =>
      have hdiv : (n + 3) / 2 ≤ f := by omega
      simp only [bitCeilGo]
      have h := ih _ hdiv
      have h2 : n + 2 ≤ 2 * ((n + 3) / 2) := by
        have := Nat.div_add_mod (n + 3) 2
        have := mod2_lt (n + 3)
        omega
      exact Nat.le_trans h2 (Nat.mul_le_mul_left 2 h)

theorem le_bitCeil (n : Nat) : n ≤ bitCeil n := le_bitCeilGo n n (Nat.le_refl _)

/-- Fuel-based `countr_zero`. -/
def countrZeroGo : Nat → Nat → Nat
  | 0, _ => 0
  | _f + 1, 0 => 0
  | f + 1, n + 1 => if (n + 1) % 2 = 1 then 0 else 1 + countrZeroGo f ((n + 1) / 2)

/-- `std::countr_zero` (for `n = 0` the result is the width, handled by the caller). -/
def countrZero (n : Nat) : Nat := countrZeroGo n n

theorem countrZeroGo_odd : ∀ (f n : Nat), n ≤ f → countrZeroGo f (2 * n + 1) = 0 := by
  intro f
  induction f with
  | zero => intro n hn; rfl
  | succ f ih =>
    intro n hn
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    rw [countrZeroGo]
    rw [ite_eq_left h1]

/-- `countr_zero` of an odd number is `0`. -/
theorem countrZero_odd (n : Nat) : countrZero (2 * n + 1) = 0 := countrZeroGo_odd _ _ (by omega)

theorem countrZeroGo_even : ∀ (f n : Nat), n + 1 ≤ f → countrZeroGo (f + 1) (2 * n + 2) = 1 + countrZeroGo f (n + 1) := by
  intro f
  induction f with
  | zero => intro n hn; omega
  | succ f ih =>
    intro n hn
    have h1 : (2 * n + 2) % 2 = 0 := by omega
    have h2 : (2 * n + 2) / 2 = n + 1 := by omega
    rw [countrZeroGo, ite_eq_right (by simp [h1])]
    have h2' : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    rw [h2']

/-- Fuel-based `countl_one` (count leading ones within width `w`). -/
def countlOneGo : Nat → Nat → Nat
  | 0, _ => 0
  | _f + 1, 0 => 0
  | f + 1, n + 1 => if (n + 1) % 2 = 0 then 0 else 1 + countlOneGo f ((n + 1) / 2)

/-- `bit_width(2^w - 1) = w`: the all-ones `w`-bit value has width `w`. -/
theorem bitWidth_two_pow_sub_one_go : ∀ (w f : Nat), 2 ^ w - 1 ≤ f → bitWidthGo f (2 ^ w - 1) = w := by
  intro w
  induction w with
  | zero =>
    intro f hf
    cases f with
    | zero => rfl
    | succ f => simp [bitWidthGo]
  | succ w ih =>
    intro f hf
    have hpow : 1 ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (n := 2) (i := 0) (j := w + 1) (by omega) (by omega)
    cases f with
    | zero => exact absurd hf (by omega)
    | succ f =>
      have hpw : 1 ≤ 2 ^ w := Nat.two_pow_pos w
      have heq : 2 ^ (w + 1) - 1 = 2 * (2 ^ w - 1) + 1 := by rw [Nat.pow_succ]; omega
      rw [heq]
      simp only [bitWidthGo]
      have hdiv : (2 * (2 ^ w - 1) + 1) / 2 = 2 ^ w - 1 := by
        rw [Nat.add_comm]
        rw [Nat.add_mul_div_left 1 (2 ^ w - 1) (y := 2) (by decide)]
        omega
      rw [hdiv]
      have hle : 2 ^ w - 1 ≤ f := by omega
      rw [ih f hle]
      omega

/-- `bit_width(2^w - 1) = w`. -/
theorem bitWidth_two_pow_sub_one (w : Nat) : bitWidth (2 ^ w - 1) = w :=
  bitWidth_two_pow_sub_one_go w _ (Nat.le_refl _)

def countlOne (w n : Nat) : Nat := w - bitWidth (2 ^ w - 1 - n)

/-- [bit.countl.one]: `countl_one` of the all-ones `w`-bit value is `w`. -/
theorem countlOne_allOnes (w : Nat) : countlOne w (2 ^ w - 1) = w := by
  show w - bitWidth (2 ^ w - 1 - (2 ^ w - 1)) = w
  rw [Nat.sub_self]
  simp [bitWidth, bitWidthGo]

/-- [bit.countl.one]: `countl_one(0)` is `0`. -/
theorem countlOne_zero (w : Nat) : countlOne w 0 = 0 := by
  show w - bitWidth (2 ^ w - 1 - 0) = 0
  rw [Nat.sub_zero, bitWidth_two_pow_sub_one]
  omega

/-! ## Shifts, rotations, repetition, byte swap and bit reversal -/

/-- `std::shl(x, s)`: `x << s` on an unbounded unsigned model. -/
def shl (x s : Nat) : Nat := x <<< s

/-- `std::shr(x, s)`: `x >> s`. -/
def shr (x s : Nat) : Nat := x >>> s

@[simp] theorem shl_zero (x : Nat) : shl x 0 = x := by simp [shl]
@[simp] theorem shr_zero (x : Nat) : shr x 0 = x := by simp [shr]

theorem shl_add (x s t : Nat) : shl x (s + t) = shl (shl x s) t := Nat.shiftLeft_add x s t

theorem shr_add (x s t : Nat) : shr x (s + t) = shr (shr x s) t := Nat.shiftRight_add x s t

/-- `std::rotl(x, s)` on a `w`-bit unsigned type: rotate left by `s % w` bits. -/
def rotl (w x s : Nat) : Nat :=
  let s' := s % w
  Nat.lor ((x <<< s') % 2 ^ w) (x >>> (w - s'))

/-- `std::rotr(x, s)`. -/
def rotr (w x s : Nat) : Nat :=
  let s' := s % w
  Nat.lor (x >>> s') ((x <<< (w - s')) % 2 ^ w)

/-- [bit.rotl]/3: rotating a `w`-bit value stays within `w` bits. -/
theorem rotl_lt_two_pow {w x s : Nat} (hx : x < 2 ^ w) : rotl w x s < 2 ^ w := by
  simp only [rotl]
  have hsh : x >>> (w - s % w) ≤ x := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self x (2 ^ (w - s % w))
  exact Nat.or_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.lt_of_le_of_lt hsh hx)

theorem rotr_lt_two_pow {w x s : Nat} (hx : x < 2 ^ w) : rotr w x s < 2 ^ w := by
  simp only [rotr]
  have hsh : x >>> (s % w) ≤ x := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self x (2 ^ (s % w))
  exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt hsh hx) (Nat.mod_lt _ (Nat.two_pow_pos w))

/-- Rotating by a multiple of the width is the identity on values below `2^w`. -/
theorem rotl_mod_zero {w x s : Nat} (_hw : 0 < w) (hs : s % w = 0) (hx : x < 2 ^ w) : rotl w x s = x := by
  simp only [rotl, hs, Nat.sub_zero]
  have h0 : (x <<< 0) % 2 ^ w = x := by
    rw [Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one]
    exact Nat.mod_eq_of_lt hx
  have h2 : x >>> w = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hx
  rw [h0, h2]
  exact Nat.or_zero x

/-- `repeat(x, l)` restricted to the lowest `k` bits: bit `n` of the result is bit `n % l`
of `x` ([bit.bit], formula {bit.permute.repeat}); `l = 0` (a precondition violation)
yields 0. -/
def bitRepeatGo : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | k + 1, v, l + 1 =>
      if k + 1 ≤ l + 1 then v % 2 ^ (k + 1)
      else Nat.lor (bitRepeatGo (k + 1 - (l + 1)) v (l + 1) <<< (l + 1)) (v % 2 ^ (l + 1))

/-- `std::bit_repeat(v, l)` for a `w`-bit type (`l > 0`). -/
def bitRepeat (w v l : Nat) : Nat := bitRepeatGo w v l

theorem bitRepeatGo_zero (v l : Nat) : bitRepeatGo 0 v l = 0 := by simp only [bitRepeatGo]

theorem bitRepeat_zero_l (k v : Nat) : bitRepeatGo k v 0 = 0 := by
  cases k with
  | zero => simp only [bitRepeatGo]
  | succ k => simp only [bitRepeatGo]

/-- The repeated pattern fits into the `k` bits it fills. -/
theorem bitRepeatGo_lt_two_pow : ∀ (k v l : Nat), bitRepeatGo k v l < 2 ^ k := fun k =>
  Nat.strongRecOn (motive := fun k => ∀ v l, bitRepeatGo k v l < 2 ^ k) k fun k ih v l => by
    cases k with
    | zero => rw [bitRepeatGo_zero]; exact Nat.two_pow_pos _
    | succ k =>
      cases l with
      | zero => rw [bitRepeat_zero_l]; exact Nat.two_pow_pos _
      | succ l =>
        simp only [bitRepeatGo]
        split
        next _ => exact Nat.mod_lt _ (Nat.two_pow_pos _)
        next hl =>
          rw [Nat.shiftLeft_eq]
          have hj : k + 1 - (l + 1) + (l + 1) = k + 1 := by omega
          have hA : bitRepeatGo (k + 1 - (l + 1)) v (l + 1) * 2 ^ (l + 1) < 2 ^ (k + 1) := by
            have h1 : bitRepeatGo (k + 1 - (l + 1)) v (l + 1) * 2 ^ (l + 1) <
                2 ^ (k + 1 - (l + 1)) * 2 ^ (l + 1) :=
              (Nat.mul_lt_mul_right (Nat.two_pow_pos (l + 1))).mpr (ih _ (by omega) v (l + 1))
            rw [← Nat.pow_add, hj] at h1
            exact h1
          have hB : v % 2 ^ (l + 1) < 2 ^ (k + 1) :=
            Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (n := 2) (i := l + 1) (j := k + 1) (by omega) (by omega))
          exact Nat.or_lt_two_pow hA hB

/-- Byte swap within `w` bits (`w` a multiple of 8): reverses the byte order. -/
def byteSwapGo : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => Nat.lor (byteSwapGo k (n >>> 8)) ((n % 256) <<< (8 * k))

/-- `std::byteswap` on a `w`-bit type. -/
def byteSwap (w n : Nat) : Nat := byteSwapGo (w / 8 - 1) n

/-- A byte-swapped value stays within its bytes. -/
theorem byteSwapGo_lt_two_pow : ∀ (k n : Nat), n < 2 ^ (8 * (k + 1)) → byteSwapGo k n < 2 ^ (8 * (k + 1)) := by
  intro k
  induction k with
  | zero => intro n h; exact h
  | succ k ih =>
    have h8 : 8 * (k + 1 + 1) = 8 * (k + 1) + 8 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    intro n h
    rw [byteSwapGo, Nat.shiftLeft_eq]
    have e : 2 ^ (8 * (k + 1)) * 2 ^ 8 = 2 ^ (8 * (k + 1 + 1)) := by
      rw [← Nat.pow_add, h8]
    have hn0 : n / 2 ^ 8 < 2 ^ (8 * (k + 1)) ↔ n < 2 ^ (8 * (k + 1)) * 2 ^ 8 :=
      Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 8)
    have hn : n >>> 8 < 2 ^ (8 * (k + 1)) := by
      rw [Nat.shiftRight_eq_div_pow, hn0, e]
      exact h
    have hm : n % 256 < 2 ^ 8 := Nat.mod_lt n (y := 256) (by decide)
    have h1 : n % 256 * 2 ^ (8 * k) < 2 ^ 8 * 2 ^ (8 * k) :=
      Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos (8 * k))
    have e2 : 2 ^ 8 * 2 ^ (8 * k) = 2 ^ (8 * (k + 1)) := by
      rw [← Nat.pow_add]
      congr 1
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 8 (8 * k)]
    rw [e2] at h1
    have hle : 2 ^ (8 * (k + 1)) ≤ 2 ^ (8 * (k + 1 + 1)) :=
      Nat.pow_le_pow_right (n := 2) (i := 8 * (k + 1)) (j := 8 * (k + 1 + 1)) (by omega) (Nat.mul_le_mul_left 8 (by omega))
    exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (ih _ hn) hle) (Nat.lt_of_lt_of_le h1 hle)

/-- [bit.byteswap]: the result of `byteswap` on a `w`-bit value fits into `w` bits. -/
theorem byteSwap_lt_two_pow {w n : Nat} (h : n < 2 ^ (8 * (w / 8))) : byteSwap w n < 2 ^ (8 * (w / 8)) := by
  unfold byteSwap
  cases hw : w / 8 with
  | zero =>
    rw [hw] at h
    simp only [Nat.mul_zero, Nat.pow_zero] at h
    cases n with
    | zero => simp [byteSwapGo]
    | succ n => omega
  | succ k =>
    rw [hw] at h
    exact byteSwapGo_lt_two_pow k n h

/-- Bit reversal within `w` bits. -/
def bitReverseGo : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (bitReverseGo k (n >>> 1) <<< 1) ||| (n % 2)

/-- `std::bit_reverse` on a `w`-bit type. -/
def bitReverse (w n : Nat) : Nat := bitReverseGo w n

/-- [bit.bitrev]: bit reversal stays within `w` bits. -/
theorem bitReverseGo_lt_two_pow : ∀ (k n : Nat), n < 2 ^ k → bitReverseGo k n < 2 ^ k := by
  intro k
  induction k with
  | zero => intro n h; simp [bitReverseGo] at h ⊢
  | succ k ih =>
    intro n h
    rw [bitReverseGo, Nat.shiftLeft_eq]
    have hn : n >>> 1 < 2 ^ k := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 1), Nat.pow_one, ← Nat.pow_succ]
      exact h
    have hlt : bitReverseGo k (n >>> 1) * 2 ^ 1 < 2 ^ (k + 1) := by
      have h1 : bitReverseGo k (n >>> 1) * 2 ^ 1 < 2 ^ k * 2 ^ 1 :=
        (Nat.mul_lt_mul_right (Nat.two_pow_pos 1)).mpr (ih _ hn)
      rw [← Nat.pow_add] at h1
      exact h1
    refine Nat.or_lt_two_pow hlt ?_
    exact Nat.lt_of_lt_of_le (Nat.mod_lt n (y := 2) (by decide)) (Nat.pow_le_pow_right (n := 2) (i := 1) (j := k + 1) (by omega) (by omega))

/-! ## bit_compress / bit_expand -/

/-- One step of `bit_compress` / `bit_expand`: process the least significant bit. -/
def bitCompressGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k + 1, v, m, dst =>
      if m % 2 = 1 then
        Nat.lor ((v % 2) <<< dst) (bitCompressGo k (v >>> 1) (m >>> 1) (dst + 1))
      else bitCompressGo k (v >>> 1) (m >>> 1) dst

/-- `std::bit_compress(v, m)`: keep the bits of `v` whose mask bit is set, compressing
them towards the least significant end. -/
def bitCompress (v m : Nat) : Nat := bitCompressGo (bitWidth m) v m 0

/-- `std::bit_expand(v, m)`: inverse of `bit_compress`: the `popcount(m)` bits of `v`
are spread to the positions selected by `m`. -/
def bitExpandGo : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k + 1, v, m, pos =>
      if m % 2 = 1 then
        Nat.lor ((v % 2) <<< pos) (bitExpandGo k (v >>> 1) (m >>> 1) (pos + 1))
      else bitExpandGo k v (m >>> 1) (pos + 1)

/-- `std::bit_expand(v, m)`. -/
def bitExpand (v m : Nat) : Nat := bitExpandGo (bitWidth m) v m 0

/-- The destination positions used by `bit_compress` are bounded by the number of
mask bits processed. -/
theorem bitCompressGo_lt_two_pow : ∀ (k v m dst : Nat), bitCompressGo k v m dst < 2 ^ (dst + k) := by
  intro k
  induction k with
  | zero => intro v m dst; simp only [bitCompressGo]; exact Nat.two_pow_pos dst
  | succ k ih =>
    intro v m dst
    rw [bitCompressGo]
    split
    next _ =>
      rw [Nat.shiftLeft_eq]
      have e : dst + 1 + k = dst + (k + 1) := by omega
      have hB : bitCompressGo k (v >>> 1) (m >>> 1) (dst + 1) < 2 ^ (dst + (k + 1)) := by
        rw [← e]; exact ih (v >>> 1) (m >>> 1) (dst + 1)
      have hA : v % 2 * 2 ^ dst < 2 ^ (dst + (k + 1)) := by
        have h1 : v % 2 * 2 ^ dst < 2 * 2 ^ dst :=
          (Nat.mul_lt_mul_right (a := 2 ^ dst) (Nat.two_pow_pos dst)).mpr (Nat.mod_lt v (y := 2) (by decide))
        rw [Nat.mul_comm 2 (2 ^ dst), ← Nat.pow_succ] at h1
        exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (n := 2) (i := dst + 1) (j := dst + (k + 1)) (by omega) (by omega))
      exact Nat.or_lt_two_pow hA hB
    next _ =>
      have h2 := ih (v >>> 1) (m >>> 1) dst
      exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (n := 2) (i := dst + k) (j := dst + (k + 1)) (by omega) (by omega))

/-- [bit.bit.compress]: the compressed value needs at most `bit_width(m)` bits. -/
theorem bitCompress_lt_two_pow (v m : Nat) : bitCompress v m < 2 ^ bitWidth m := by
  unfold bitCompress
  have := bitCompressGo_lt_two_pow (bitWidth m) v m 0
  simpa using this

/-! ## SIMD overloads -/

/-- [simd.bit]/1: `byteswap(v)`: element-wise `std::byteswap`. -/
def byteswapVec (w : Nat) (v : SimdVec Nat) : SimdVec Nat := v.map (byteSwap w)

/-- [simd.bit]/2: `bit_reverse(v)`. -/
def bitReverseVec (w : Nat) (v : SimdVec Nat) : SimdVec Nat := v.map (bitReverse w)

/-- [simd.bit]/3: `bit_ceil(v)`. -/
def bitCeilVec (v : SimdVec Nat) : SimdVec Nat := v.map bitCeil

/-- [simd.bit]/4: `bit_floor(v)`. -/
def bitFloorVec (v : SimdVec Nat) : SimdVec Nat := v.map bitFloor

/-- [simd.bit]/5: `has_single_bit(v)`. -/
def hasSingleBitVec (v : SimdVec Nat) : SimdMask :=
  ⟨v.elems.map hasSingleBit⟩

/-- [simd.bit]/6: `shl(x, s)` with a vector shift count. -/
def shlVec (x s : SimdVec Nat) : SimdVec Nat := x.map2 shl s

/-- [simd.bit]/7: `shr(x, s)`. -/
def shrVec (x s : SimdVec Nat) : SimdVec Nat := x.map2 shr s

/-- [simd.bit]/8: `rotl(v0, v1)` with a vector rotation count. -/
def rotlVec (w : Nat) (v0 v1 : SimdVec Nat) : SimdVec Nat := v0.map2 (rotl w) v1

/-- [simd.bit]/9: `rotr(v0, v1)`. -/
def rotrVec (w : Nat) (v0 v1 : SimdVec Nat) : SimdVec Nat := v0.map2 (rotr w) v1

/-- [simd.bit]/10: `bit_repeat(v0, v1)`. -/
def bitRepeatVec (w : Nat) (v0 v1 : SimdVec Nat) : SimdVec Nat := v0.map2 (bitRepeat w) v1

/-- [simd.bit]/11: `bit_width(v)`. -/
def bitWidthVec (v : SimdVec Nat) : SimdVec Nat := v.map bitWidth

/-- [simd.bit]/12: `countl_zero(v)` within width `w`. -/
def countlZeroVec (w : Nat) (v : SimdVec Nat) : SimdVec Nat := v.map (fun n => w - bitWidth n)

/-- [simd.bit]/13: `countl_one(v)`. -/
def countlOneVec (w : Nat) (v : SimdVec Nat) : SimdVec Nat := v.map (countlOne w)

/-- [bit.countr.zero]/1: `countr_zero(0)` is the width `w`. -/
def countrZeroW (w n : Nat) : Nat := if n = 0 then w else countrZero n

theorem countrZeroW_zero (w : Nat) : countrZeroW w 0 = w := by simp [countrZeroW]

/-- [simd.bit]/14: `countr_zero(v)` on a `w`-bit type. -/
def countrZeroVec (w : Nat) (v : SimdVec Nat) : SimdVec Nat := v.map (countrZeroW w)

/-- [simd.bit]/15: `countr_one(v)`: `countr_zero` of the bitwise complement within `w` bits. -/
def countrOneVec (w : Nat) (v : SimdVec Nat) : SimdVec Nat := v.map (fun n => countrZeroW w (2 ^ w - 1 - n))

/-- [simd.bit]/16: `popcount(v)`. -/
def popcountVec (v : SimdVec Nat) : SimdVec Nat := v.map popcount

/-- [simd.bit]/17: `bit_compress(v, m)`. -/
def bitCompressVec (v m : SimdVec Nat) : SimdVec Nat := v.map2 bitCompress m

/-- [simd.bit]/18: `bit_expand(v, m)`. -/
def bitExpandVec (v m : SimdVec Nat) : SimdVec Nat := v.map2 bitExpand m

/-- [simd.bit]/19: `bit_compress(v, m)` with scalar mask. -/
def bitCompressScalarVec (v : SimdVec Nat) (m : Nat) : SimdVec Nat := v.map (fun x => bitCompress x m)

/-- [simd.bit]/20: `bit_expand(v, m)` with scalar mask. -/
def bitExpandScalarVec (v : SimdVec Nat) (m : Nat) : SimdVec Nat := v.map (fun x => bitExpand x m)

/-- Element access: every SIMD overload is the element-wise scalar application. -/
theorem map_nth' {T U : Type} (f : T → U) (x : SimdVec T) {i : Nat} (h : i < x.size) :
    (x.map f)[i]'(by rw [size_map]; exact h) = f (x[i]'h) := map_nth f h

theorem map2_nth' {T U V : Type} (f : T → U → V) (x : SimdVec T) (y : SimdVec U) {i : Nat}
    (hx : i < x.size) (hy : i < y.size) :
    (x.map2 f y)[i]'(by rw [size_map2]; omega) = f (x[i]'hx) (y[i]'hy) := map2_nth f hx hy

theorem byteswapVec_nth {w : Nat} {v : SimdVec Nat} {i : Nat} (h : i < v.size) :
    (byteswapVec w v)[i]'(by simp only [byteswapVec, size_map]; exact h) = byteSwap w (v[i]'h) := map_nth' _ v h

theorem bitReverseVec_nth {w : Nat} {v : SimdVec Nat} {i : Nat} (h : i < v.size) :
    (bitReverseVec w v)[i]'(by simp only [bitReverseVec, size_map]; exact h) = bitReverse w (v[i]'h) := map_nth' _ v h

theorem bitCeilVec_nth {v : SimdVec Nat} {i : Nat} (h : i < v.size) :
    (bitCeilVec v)[i]'(by simp only [bitCeilVec, size_map]; exact h) = bitCeil (v[i]'h) := map_nth' _ v h

theorem bitFloorVec_nth {v : SimdVec Nat} {i : Nat} (h : i < v.size) :
    (bitFloorVec v)[i]'(by simp only [bitFloorVec, size_map]; exact h) = bitFloor (v[i]'h) := map_nth' _ v h

theorem hasSingleBitVec_nth {v : SimdVec Nat} {i : Nat} (h : i < v.size) :
    (hasSingleBitVec v)[i]'(by rw [hasSingleBitVec, size_mk, List.length_map]; exact h) = hasSingleBit (v[i]'h) :=
  map_nth' _ v h

theorem shlVec_nth {x s : SimdVec Nat} {i : Nat} (hx : i < x.size) (hy : i < s.size) :
    (shlVec x s)[i]'(by simp only [shlVec, size_map2]; omega) = shl (x[i]'hx) (s[i]'hy) := map2_nth' _ x s hx hy

theorem shrVec_nth {x s : SimdVec Nat} {i : Nat} (hx : i < x.size) (hy : i < s.size) :
    (shrVec x s)[i]'(by simp only [shrVec, size_map2]; omega) = shr (x[i]'hx) (s[i]'hy) := map2_nth' _ x s hx hy

theorem rotlVec_nth {w : Nat} {x s : SimdVec Nat} {i : Nat} (hx : i < x.size) (hy : i < s.size) :
    (rotlVec w x s)[i]'(by simp only [rotlVec, size_map2]; omega) = rotl w (x[i]'hx) (s[i]'hy) := map2_nth' _ x s hx hy

theorem rotrVec_nth {w : Nat} {x s : SimdVec Nat} {i : Nat} (hx : i < x.size) (hy : i < s.size) :
    (rotrVec w x s)[i]'(by simp only [rotrVec, size_map2]; omega) = rotr w (x[i]'hx) (s[i]'hy) := map2_nth' _ x s hx hy

theorem bitRepeatVec_nth {w : Nat} {x s : SimdVec Nat} {i : Nat} (hx : i < x.size) (hy : i < s.size) :
    (bitRepeatVec w x s)[i]'(by simp only [bitRepeatVec, size_map2]; omega) = bitRepeat w (x[i]'hx) (s[i]'hy) := map2_nth' _ x s hx hy

theorem bitWidthVec_nth {v : SimdVec Nat} {i : Nat} (h : i < v.size) :
    (bitWidthVec v)[i]'(by simp only [bitWidthVec, size_map]; exact h) = bitWidth (v[i]'h) := map_nth' _ v h

theorem countlZeroVec_nth {w : Nat} {v : SimdVec Nat} {i : Nat} (h : i < v.size) :
    (countlZeroVec w v)[i]'(by simp only [countlZeroVec, size_map]; exact h) = w - bitWidth (v[i]'h) := map_nth' _ v h

theorem countlOneVec_nth {w : Nat} {v : SimdVec Nat} {i : Nat} (h : i < v.size) :
    (countlOneVec w v)[i]'(by simp only [countlOneVec, size_map]; exact h) = countlOne w (v[i]'h) := map_nth' _ v h

theorem countrZeroVec_nth {w : Nat} {v : SimdVec Nat} {i : Nat} (h : i < v.size) :
    (countrZeroVec w v)[i]'(by simp only [countrZeroVec, size_map]; exact h) = countrZeroW w (v[i]'h) :=
  map_nth' _ v h

theorem countrOneVec_nth {w : Nat} {v : SimdVec Nat} {i : Nat} (h : i < v.size) :
    (countrOneVec w v)[i]'(by simp only [countrOneVec, size_map]; exact h) = countrZeroW w (2 ^ w - 1 - (v[i]'h)) :=
  map_nth' _ v h

theorem popcountVec_nth {v : SimdVec Nat} {i : Nat} (h : i < v.size) :
    (popcountVec v)[i]'(by simp only [popcountVec, size_map]; exact h) = popcount (v[i]'h) := map_nth' _ v h

theorem bitCompressVec_nth {x s : SimdVec Nat} {i : Nat} (hx : i < x.size) (hy : i < s.size) :
    (bitCompressVec x s)[i]'(by simp only [bitCompressVec, size_map2]; omega) = bitCompress (x[i]'hx) (s[i]'hy) := map2_nth' _ x s hx hy

theorem bitExpandVec_nth {x s : SimdVec Nat} {i : Nat} (hx : i < x.size) (hy : i < s.size) :
    (bitExpandVec x s)[i]'(by simp only [bitExpandVec, size_map2]; omega) = bitExpand (x[i]'hx) (s[i]'hy) := map2_nth' _ x s hx hy

theorem bitCompressScalarVec_nth {v : SimdVec Nat} {m : Nat} {i : Nat} (h : i < v.size) :
    (bitCompressScalarVec v m)[i]'(by simp only [bitCompressScalarVec, size_map]; exact h) = bitCompress (v[i]'h) m :=
  map_nth' _ v h

theorem bitExpandScalarVec_nth {v : SimdVec Nat} {m : Nat} {i : Nat} (h : i < v.size) :
    (bitExpandScalarVec v m)[i]'(by simp only [bitExpandScalarVec, size_map]; exact h) = bitExpand (v[i]'h) m :=
  map_nth' _ v h

/-- [simd.bit]/3 (Expects): `bit_ceil` is representable in `w` bits iff the result is below
`2^w`; the precondition of the SIMD overload. -/
def BitCeilRepresentable (w : Nat) (v : SimdVec Nat) : Prop :=
  ∀ i (h : i < v.size), bitCeil (v[i]'h) < 2 ^ w

/-- [simd.bit]/4 (Returns): `bit_floor(n) ≤ n`. -/
theorem bitFloorGo_le : ∀ (f n : Nat), n ≤ f → bitFloorGo f n ≤ n := by
  intro f
  induction f with
  | zero => intro n hn; simp [bitFloorGo]
  | succ f ih =>
    intro n hn
    cases n with
    | zero => simp [bitFloorGo]
    | succ n =>
      cases n with
      | zero => simp [bitFloorGo]
      | succ n =>
        have hdiv : (n + 2) / 2 ≤ f := by omega
        simp only [bitFloorGo]
        have h := ih _ hdiv
        have h2 : 2 * ((n + 2) / 2) ≤ n + 2 := by
          have := Nat.div_add_mod (n + 2) 2
          have := mod2_lt (n + 2)
          omega
        omega

/-- [simd.bit]/4 (Returns): `bit_floor(n) ≤ n`. -/
theorem bitFloor_le (n : Nat) : bitFloor n ≤ n := bitFloorGo_le n n (Nat.le_refl _)

/-- [simd.bit]/4 (Returns): `bit_floor(n)` is a power of two. -/
theorem bitFloorGo_pow_two : ∀ (f n : Nat), n ≤ f → 0 < n → ∃ k, bitFloorGo f n = 2 ^ k := by
  intro f
  induction f with
  | zero => intro n hn h; omega
  | succ f ih =>
    intro n hn h
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => exact ⟨0, by simp [bitFloorGo]⟩
      | succ n =>
        have hdiv : (n + 2) / 2 ≤ f := by omega
        simp only [bitFloorGo]
        obtain ⟨k, hk⟩ := ih ((n + 2) / 2) hdiv (by omega)
        exact ⟨k + 1, by rw [hk, Nat.pow_succ, Nat.mul_comm]⟩

/-- [simd.bit]/4 (Returns): for `n > 0`, `bit_floor(n)` is a power of two. -/
theorem bitFloor_pow_two {n : Nat} (h : 0 < n) : ∃ k, bitFloor n = 2 ^ k :=
  bitFloorGo_pow_two n n (Nat.le_refl _) h

/-- [simd.bit]/3 (Returns): `bit_ceil(n)` is a power of two and at least `n`. -/
theorem bitCeilGo_pow_two : ∀ (f n : Nat), n ≤ f → ∃ k, bitCeilGo f n = 2 ^ k := by
  intro f
  induction f with
  | zero => intro n _; exact ⟨0, by simp [bitCeilGo]⟩
  | succ f ih =>
    intro n hn
    cases n with
    | zero => exact ⟨0, by simp [bitCeilGo]⟩
    | succ n =>
      cases n with
      | zero => exact ⟨0, by simp [bitCeilGo]⟩
      | succ n =>
        have hdiv : (n + 3) / 2 ≤ f := by omega
        simp only [bitCeilGo]
        obtain ⟨k, hk⟩ := ih ((n + 3) / 2) hdiv
        exact ⟨k + 1, by rw [hk, Nat.pow_succ, Nat.mul_comm]⟩

theorem bitCeil_pow_two (n : Nat) : ∃ k, bitCeil n = 2 ^ k := bitCeilGo_pow_two n n (Nat.le_refl _)

/-- [simd.bit]/3: `bit_ceil(2^k) = 2^k`. -/
theorem bitCeilGo_pow_two_id : ∀ (f k : Nat), 2 ^ k ≤ f → bitCeilGo f (2 ^ k) = 2 ^ k := by
  intro f
  induction f with
  | zero => intro k hk; exact absurd hk (Nat.not_le.2 (Nat.pow_pos (a := 2) (by omega)))
  | succ f ih =>
    intro k hk
    cases k with
    | zero => cases f <;> simp [bitCeilGo, Nat.pow_zero]
    | succ k =>
      have hk' : 2 ^ k ≤ f := by
        rw [Nat.pow_succ] at hk; omega
      have hp : 0 < 2 ^ k := Nat.pow_pos (by omega)
      have e : 2 ^ (k + 1) = (2 * 2 ^ k - 2) + 2 := by rw [Nat.pow_succ]; omega
      rw [e, bitCeilGo]
      generalize hN : 2 ^ k = N at hp
      have hd : (2 * N - 2 + 3) / 2 = 2 ^ k := by rw [← hN]; omega
      rw [hd, ih k hk', hN]
      omega

theorem bitCeil_pow_two_id (k : Nat) : bitCeil (2 ^ k) = 2 ^ k :=
  bitCeilGo_pow_two_id _ _ (Nat.le_refl _)

end CppStd.Numerics.Part09
