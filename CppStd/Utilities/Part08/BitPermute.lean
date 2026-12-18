import CppStd.Utilities.Part08.BitOps

/-!
# [bit.permute], [bit.endian]
-/

namespace CppStd.Utilities.Part08

/-! ## [bit.permute]/1: notation -/

/-- [bit.permute] (auxiliary) `Σ_{n=0}^{N-1} g(n)`. -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | N + 1, g => sumN N g + g N

/-- [bit.permute]/1: `α_n`, "the value of the `n`-th least significant bit
in the base-2 representation of an integer `α`", as a number (0 or 1). -/
def bitVal (a n : Nat) : Nat := (bitAt a n).toNat

/-- [bit.permute]/1: `σ(α, n) = Σ_{k=0}^{n-1} α_k`, "the count of one-bits
among the lowest `n` bits of `α`". -/
def sigma (a n : Nat) : Nat := sumN n (bitVal a)

/-- [bit.permute] Auxiliary lemma. -/
theorem sumN_congr {N : Nat} {g h : Nat → Nat} (H : ∀ n, n < N → g n = h n) :
    sumN N g = sumN N h := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumN]
    rw [ih (fun n hn => H n (by omega)), H N (by omega)]

/-- [bit.permute] Auxiliary lemma. -/
theorem sumN_succ' (N : Nat) (g : Nat → Nat) :
    sumN (N + 1) g = g 0 + sumN N (fun n => g (n + 1)) := by
  induction N with
  | zero => simp [sumN]
  | succ N ih =>
    rw [sumN, ih]; simp only [sumN]; omega

/-- [bit.permute] (auxiliary) Reversing the order of summation. -/
theorem sumN_reverse (N : Nat) (g : Nat → Nat) : sumN N (fun n => g (N - 1 - n)) = sumN N g := by
  induction N generalizing g with
  | zero => rfl
  | succ N ih =>
    rw [sumN_succ']
    simp only [sumN]
    have h1 : sumN N (fun n => g (N + 1 - 1 - (n + 1))) = sumN N (fun n => g (N - 1 - n)) :=
      sumN_congr (fun n _ => by congr 1; omega)
    rw [h1, ih]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]; omega

/-- [bit.permute] (auxiliary) The number whose bits `0 … N-1` are `f 0 … f (N-1)`:
`Σ_{n=0}^{N-1} f(n) 2^n`. -/
def ofBits (N : Nat) (f : Nat → Bool) : Nat := sumN N (fun n => (f n).toNat * 2 ^ n)

/-- [bit.permute] Auxiliary lemma. -/
theorem ofBits_lt (N : Nat) (f : Nat → Bool) : ofBits N f < 2 ^ N := by
  induction N with
  | zero => simp [ofBits, sumN]
  | succ N ih =>
    simp only [ofBits, sumN] at ih ⊢
    rw [Nat.pow_succ]
    cases f N <;> simp <;> omega

/-- [bit.permute] Auxiliary lemma. -/
theorem testBit_ofBits (N : Nat) (f : Nat → Bool) (i : Nat) :
    (ofBits N f).testBit i = (decide (i < N) && f i) := by
  induction N with
  | zero => simp [ofBits, sumN]
  | succ N ih =>
    have hlt := ofBits_lt N f
    have hstep : ofBits (N + 1) f = ofBits N f + (f N).toNat * 2 ^ N := rfl
    rw [hstep]
    cases hf : f N with
    | false =>
      simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero, ih]
      by_cases hi : i < N
      · simp [hi, Nat.lt_succ_of_lt hi]
      · by_cases hiN : i = N
        · subst hiN; simp [hf]
        · have : ¬ i < N + 1 := by omega
          simp [hi, this]
    | true =>
      simp only [Bool.toNat_true, Nat.one_mul]
      rw [Nat.add_comm]
      rcases Nat.lt_trichotomy i N with hi | hi | hi
      · rw [Nat.testBit_two_pow_add_gt hi, ih]; simp [hi, Nat.lt_succ_of_lt hi]
      · subst hi
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; simp [hf]
      · have h2 : 2 ^ N + ofBits N f < 2 ^ i := by
          have : 2 ^ (N + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
          rw [Nat.pow_succ] at this; omega
        rw [Nat.testBit_lt_two_pow h2]
        have : ¬ i < N + 1 := by omega
        simp [this]

/-- [bit.permute] Auxiliary lemma. -/
theorem ofBits_congr {N : Nat} {f g : Nat → Bool} (H : ∀ n, n < N → f n = g n) :
    ofBits N f = ofBits N g :=
  sumN_congr (fun n hn => by rw [H n hn])

/-- [bit.permute]/1: "so that `α` equals `Σ_{n=0}^{N-1} α_n 2^n`" for every
value `α` of a type with `N` digits. -/
theorem ofBits_bitAt {N a : Nat} (h : InRange N a) : ofBits N (bitAt a) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_ofBits]
  by_cases hi : i < N
  · simp [hi, bitAt]
  · have : a < 2 ^ i :=
      Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, Nat.testBit_lt_two_pow this]

/-- [bit.permute]/1: `σ(α, n) ≤ n`. -/
theorem sigma_le (a n : Nat) : sigma a n ≤ n := by
  induction n with
  | zero => simp [sigma, sumN]
  | succ n ih =>
    simp only [sigma, sumN] at ih ⊢
    have : bitVal a n ≤ 1 := by unfold bitVal; cases bitAt a n <;> simp
    omega

/-- [bit.permute]/1 with [bit.count]/11: `σ(α, N)` is `popcount(α)`. -/
theorem sigma_eq_popcount (a N : Nat) : sigma a N = popcount N a := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sigma, sumN] at ih ⊢
    rw [ih]
    simp only [popcount, List.range_succ, List.filter_append, List.length_append, bitVal]
    cases h : bitAt a N <;> simp [List.filter, h]

/-! ## [bit.permute]: the four functions -/

/-- [bit.permute]/3, formula (bit.permute.reverse):
`reverse(x) = Σ_{n=0}^{N-1} x_n 2^{N-n-1}`. -/
def bitReverse (N x : Nat) : Nat := sumN N (fun n => bitVal x n * 2 ^ (N - n - 1))

/-- [bit.permute]/8, formula (bit.permute.repeat):
`repeat(x, l) = Σ_{n=0}^{N-1} x_{(n mod l)} 2^n`. -/
def bitRepeatN (N x l : Nat) : Nat := sumN N (fun n => bitVal x (n % l) * 2 ^ n)

/-- [bit.permute]/12, formula (bit.permute.compress):
`compress(x, m) = Σ_{n=0}^{N-1} m_n x_n 2^{σ(m, n)}`. -/
def bitCompress (N x m : Nat) : Nat :=
  sumN N (fun n => bitVal m n * bitVal x n * 2 ^ sigma m n)

/-- [bit.permute]/15, formula (bit.permute.expand):
`expand(x, m) = Σ_{n=0}^{N-1} m_n x_{σ(m, n)} 2^n`. -/
def bitExpand (N x m : Nat) : Nat :=
  sumN N (fun n => bitVal m n * bitVal x (sigma m n) * 2 ^ n)

/-- [bit.permute]/6 (*Preconditions:* `l` is greater than zero), /8
(*Returns:*), /9 (*Throws:* Nothing), /10 (*Remarks:* a call violating the
precondition is not a core constant expression): `bit_repeat(x, l)` with `l`
an `int`. -/
def bitRepeat (N x : Nat) (l : Int) : PrecondCall :=
  if 0 < l then
    { preconditionHolds := true, result := some (bitRepeatN N x l.toNat), behavior := .defined,
      isCoreConstant := true, mayThrow := false }
  else
    { preconditionHolds := false, result := none, behavior := .undefined,
      isCoreConstant := false, mayThrow := false }

/-! ### Bitwise characterizations -/

/-- [bit.permute] Auxiliary lemma. -/
theorem bitReverse_eq_ofBits (N x : Nat) :
    bitReverse N x = ofBits N (fun n => bitAt x (N - 1 - n)) := by
  unfold bitReverse ofBits
  rw [← sumN_reverse]
  apply sumN_congr
  intro n hn
  have : N - (N - 1 - n) - 1 = n := by omega
  simp only [bitVal, this]

/-- [bit.permute]/3: bit `i` of `bit_reverse(x)` is bit `N - 1 - i` of `x`. -/
theorem testBit_bitReverse (N x i : Nat) :
    (bitReverse N x).testBit i = (decide (i < N) && x.testBit (N - 1 - i)) := by
  rw [bitReverse_eq_ofBits, testBit_ofBits]; rfl

/-- [bit.permute]/3: the result is a value of `T`. -/
theorem bitReverse_inRange (N x : Nat) : InRange N (bitReverse N x) := by
  rw [bitReverse_eq_ofBits]; exact ofBits_lt _ _

/-- [bit.permute]/4 (note): `bit_reverse(bit_reverse(x))` equals `x`. -/
theorem bitReverse_involutive {N x : Nat} (h : InRange N x) :
    bitReverse N (bitReverse N x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_bitReverse, testBit_bitReverse]
  by_cases hi : i < N
  · have h1 : N - 1 - i < N := by omega
    have h2 : N - 1 - (N - 1 - i) = i := by omega
    simp [hi, h1, h2]
  · have : x < 2 ^ i :=
      Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, Nat.testBit_lt_two_pow this]

/-- [bit.permute]/8: bit `i` of `bit_repeat(x, l)` is bit `i mod l` of `x`. -/
theorem testBit_bitRepeatN (N x l i : Nat) :
    (bitRepeatN N x l).testBit i = (decide (i < N) && x.testBit (i % l)) := by
  have : bitRepeatN N x l = ofBits N (fun n => bitAt x (n % l)) := rfl
  rw [this, testBit_ofBits]; rfl

/-- [bit.permute]/8: the result is a value of `T`. -/
theorem bitRepeatN_inRange (N x l : Nat) : InRange N (bitRepeatN N x l) :=
  ofBits_lt N (fun n => bitAt x (n % l))

/-- [bit.permute]/8: repeating with a period of at least `N` leaves a value of
`T` unchanged. -/
theorem bitRepeatN_of_le {N x l : Nat} (h : InRange N x) (hl : N ≤ l) :
    bitRepeatN N x l = x := by
  have h1 : bitRepeatN N x l = ofBits N (bitAt x) :=
    sumN_congr (fun n hn => by rw [Nat.mod_eq_of_lt (by omega)]; rfl)
  rw [h1, ofBits_bitAt h]

/-- [bit.permute] Auxiliary lemma. -/
theorem bitExpand_eq_ofBits (N x m : Nat) :
    bitExpand N x m = ofBits N (fun n => bitAt m n && bitAt x (sigma m n)) := by
  unfold bitExpand ofBits
  apply sumN_congr
  intro n _
  simp only [bitVal]
  cases bitAt m n <;> cases bitAt x (sigma m n) <;> simp

/-- [bit.permute]/15: bit `i` of `bit_expand(x, m)` is set iff bit `i` of `m`
is set and bit `σ(m, i)` of `x` is set. -/
theorem testBit_bitExpand (N x m i : Nat) :
    (bitExpand N x m).testBit i =
      (decide (i < N) && (m.testBit i && x.testBit (sigma m i))) := by
  rw [bitExpand_eq_ofBits, testBit_ofBits]; rfl

/-- [bit.permute]/15: the result is a value of `T` ... -/
theorem bitExpand_inRange (N x m : Nat) : InRange N (bitExpand N x m) := by
  rw [bitExpand_eq_ofBits]; exact ofBits_lt _ _

/-- [bit.permute] (auxiliary) ... and only has bits of the mask set: `bit_expand(x, m) & m ==
bit_expand(x, m)`. -/
theorem bitExpand_and_mask (N x m : Nat) : bitExpand N x m &&& m = bitExpand N x m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_bitExpand]
  cases decide (i < N) <;> cases m.testBit i <;> simp

/-- [bit.permute]/12: `bit_compress(x, m)` only depends on `x & m`. -/
theorem bitCompress_and_mask (N x m : Nat) : bitCompress N (x &&& m) m = bitCompress N x m := by
  unfold bitCompress
  apply sumN_congr
  intro n _
  simp only [bitVal, bitAt, Nat.testBit_and]
  cases m.testBit n <;> cases x.testBit n <;> simp

/-! ### Examples and checks -/

-- [bit.permute]/10 (example): `bit_repeat(uint32_t{0xc}, 4)` equals `0xcccccccc`.
#guard (bitRepeat 32 0xc 4).result == some 0xcccccccc
#guard (bitRepeat 32 0xc 0).behavior == .undefined && !(bitRepeat 32 0xc (-1)).isCoreConstant
#guard bitReverse 8 0b00000001 == 0b10000000 && bitReverse 8 0b11010000 == 0b00001011
#guard bitReverse 32 0x00000001 == 0x80000000
#guard bitCompress 8 0b10110101 0b11110000 == 0b1011
#guard bitExpand 8 0b1011 0b11110000 == 0b10110000

/-- [bit.permute]/13 (example): `bit_compress(0bABCD, 0b0101)` equals `0b00BD`
for any bits `A`, `B`, `C`, `D` (in a type of 4, 8 or 16 digits). -/
example : [4, 8, 16].all (fun N => [false, true].all fun A => [false, true].all fun B =>
    [false, true].all fun C => [false, true].all fun D =>
      bitCompress N (A.toNat * 8 + B.toNat * 4 + C.toNat * 2 + D.toNat) 0b0101
        == B.toNat * 2 + D.toNat) = true := by decide +kernel

/-- [bit.permute]/16 (example): `bit_expand(0bABCD, 0b0101)` equals `0b0C0D`
for any bits `A`, `B`, `C`, `D`. -/
example : [4, 8, 16].all (fun N => [false, true].all fun A => [false, true].all fun B =>
    [false, true].all fun C => [false, true].all fun D =>
      bitExpand N (A.toNat * 8 + B.toNat * 4 + C.toNat * 2 + D.toNat) 0b0101
        == C.toNat * 4 + D.toNat) = true := by decide +kernel

/-- [bit.permute]/12, /15: for every `x`, `m` of a 5-digit type, compress and
expand are mutually inverse on the masked bits: `expand(compress(x, m), m) ==
x & m` and `compress(expand(x, m), m) == x & ((1 << popcount(m)) - 1)`. -/
example : (List.range 32).all (fun x => (List.range 32).all fun m =>
    bitExpand 5 (bitCompress 5 x m) m == x &&& m &&
    bitCompress 5 (bitExpand 5 x m) m == x &&& (2 ^ popcount 5 m - 1) &&
    decide (bitCompress 5 x m < 2 ^ popcount 5 m)) = true := by decide +kernel

/-! ## [bit.endian] -/

/-- [bit.endian]/1: byte ordering of a multibyte scalar type. -/
inductive ByteOrder where
  /-- "the most significant byte is placed first, with the rest in descending
  order". -/
  | big
  /-- "the least significant byte is placed first, with the rest in ascending
  order". -/
  | little
  /-- Any other ordering. -/
  | other
  deriving Repr, DecidableEq

/-- [bit.endian]/1: the storage format of the `n`-byte binary datum `x` in
big- or little-endian order (`none` for an ordering the draft does not
describe). -/
def ByteOrder.store (o : ByteOrder) (charBit n x : Nat) : Option (List Nat) :=
  match o with
  | .little => some (toBytesLE charBit n x)
  | .big => some (toBytesLE charBit n x).reverse
  | .other => none

-- [bit.endian]/1: most significant byte first, resp. least significant byte first.
#guard ByteOrder.big.store 8 4 0x12345678 == some [0x12, 0x34, 0x56, 0x78]
#guard ByteOrder.little.store 8 4 0x12345678 == some [0x78, 0x56, 0x34, 0x12]

/-- [bit.endian]/1: the two formats are byte-reversals of each other
([bit.byteswap]/3). -/
theorem ByteOrder.store_big (charBit n x : Nat) :
    ByteOrder.big.store charBit n x = (ByteOrder.little.store charBit n x).map byteswapR := rfl

/-- [bit.endian]/1: a one-byte datum is stored identically in both formats. -/
theorem ByteOrder.store_one (charBit x : Nat) :
    ByteOrder.big.store charBit 1 x = ByteOrder.little.store charBit 1 x := rfl

/-- A scalar type of the execution environment: its size in bytes and the
byte ordering it uses ([bit.endian]/1: "the endianness of the scalar types of
the execution environment"). -/
structure ScalarLayout where
  sizeBytes : Nat
  order : ByteOrder
  deriving Repr, DecidableEq

/-- [bit.endian] (auxiliary) A scalar type is big-endian if it occupies one byte or stores its most
significant byte first. -/
def ScalarLayout.isBig (s : ScalarLayout) : Bool := s.sizeBytes == 1 || s.order == .big

/-- [bit.endian] (auxiliary) A scalar type is little-endian if it occupies one byte or stores its
least significant byte first. -/
def ScalarLayout.isLittle (s : ScalarLayout) : Bool := s.sizeBytes == 1 || s.order == .little

/-- [bit.endian] (auxiliary) The scalar types of an execution environment. -/
abbrev ScalarEnv := List ScalarLayout

/-- [bit.endian]/2: "all scalar types have size 1 byte". -/
def ScalarEnv.allSizeOne (e : ScalarEnv) : Bool := e.all (·.sizeBytes == 1)
/-- [bit.endian]/2: "all scalar types are big-endian". -/
def ScalarEnv.allBig (e : ScalarEnv) : Bool := e.all (·.isBig)
/-- [bit.endian]/2: "all scalar types are little-endian". -/
def ScalarEnv.allLittle (e : ScalarEnv) : Bool := e.all (·.isLittle)

/-- [bit.syn], [bit.endian]: the (implementation-chosen) values of the
enumerators of `enum class endian`. -/
structure Endian where
  little : Int
  big : Int
  native : Int
  deriving Repr, DecidableEq

/-- [bit.endian]/2: the constraints on the enumerator values. -/
def Endian.Conforms (v : Endian) (e : ScalarEnv) : Prop :=
  (if e.allSizeOne then v.little = v.big ∧ v.big = v.native else v.little ≠ v.big) ∧
  (if e.allBig then v.native = v.big
   else if e.allLittle then v.native = v.little
   else v.native ≠ v.big ∧ v.native ≠ v.little)

/-- [bit.endian] Decidability instance. -/
instance (v : Endian) (e : ScalarEnv) : Decidable (v.Conforms e) := by
  unfold Endian.Conforms; infer_instance

/-- All scalar types are both big- and little-endian exactly when all have
size 1 byte: the clauses of [bit.endian]/2 do not conflict. -/
theorem ScalarEnv.allSizeOne_iff (e : ScalarEnv) :
    e.allSizeOne = true ↔ e.allBig = true ∧ e.allLittle = true := by
  simp only [ScalarEnv.allSizeOne, ScalarEnv.allBig, ScalarEnv.allLittle, List.all_eq_true,
    ScalarLayout.isBig, ScalarLayout.isLittle, Bool.or_eq_true]
  constructor
  · intro h; exact ⟨fun s hs => Or.inl (h s hs), fun s hs => Or.inl (h s hs)⟩
  · rintro ⟨hb, hl⟩ s hs
    rcases hb s hs with h | h
    · exact h
    · rcases hl s hs with h' | h'
      · exact h'
      · simp only [beq_iff_eq] at h h'
        rw [h] at h'; cases h'

/-- [bit.endian]/2: a conforming choice of values for a given environment
(the common `little = 1234`, `big = 4321` scheme). -/
def Endian.choose (e : ScalarEnv) : Endian :=
  if e.allSizeOne then ⟨0, 0, 0⟩
  else if e.allBig then ⟨1234, 4321, 4321⟩
  else if e.allLittle then ⟨1234, 4321, 1234⟩
  else ⟨1234, 4321, 0⟩

/-- [bit.endian]/2: the constraints are satisfiable in every environment. -/
theorem Endian.choose_conforms (e : ScalarEnv) : (Endian.choose e).Conforms e := by
  have key := e.allSizeOne_iff
  unfold Endian.choose Endian.Conforms
  cases h1 : e.allSizeOne <;> cases hb : e.allBig <;> cases hl : e.allLittle <;>
    simp_all <;> decide

/-- [bit.endian]/2: `endian::native == endian::little` and `endian::native ==
endian::big` both hold iff all scalar types have size 1 byte. -/
theorem Endian.native_both_iff {v : Endian} {e : ScalarEnv} (h : v.Conforms e) :
    (v.native = v.little ∧ v.native = v.big) ↔ e.allSizeOne = true := by
  have key := e.allSizeOne_iff
  unfold Endian.Conforms at h
  cases h1 : e.allSizeOne <;> cases hb : e.allBig <;> cases hl : e.allLittle <;>
    simp only [h1, hb, hl, Bool.false_eq_true, ↓reduceIte, and_self, and_false, false_and,
      false_iff, iff_false, iff_true, true_iff] at key h ⊢ <;> omega

/-- [bit.endian]/2: in an environment with a multibyte scalar type,
`native == big` exactly when all scalar types are big-endian, and `native ==
little` exactly when all are little-endian. -/
theorem Endian.native_iff {v : Endian} {e : ScalarEnv} (h : v.Conforms e)
    (hm : e.allSizeOne = false) :
    (v.native = v.big ↔ e.allBig = true) ∧ (v.native = v.little ↔ e.allLittle = true) := by
  have key := e.allSizeOne_iff
  unfold Endian.Conforms at h
  rw [hm] at key h
  cases hb : e.allBig <;> cases hl : e.allLittle <;>
    simp only [hb, hl, Bool.false_eq_true, ↓reduceIte, and_self, and_false, false_and,
      false_iff, iff_false, iff_true] at key h ⊢ <;> omega

section EndianChecks
/-- [bit.endian] Test fixture for the checks below. -/
private def x86 : ScalarEnv := [⟨1, .little⟩, ⟨2, .little⟩, ⟨4, .little⟩, ⟨8, .little⟩]
/-- [bit.endian] Test fixture for the checks below. -/
private def s390 : ScalarEnv := [⟨1, .big⟩, ⟨2, .big⟩, ⟨4, .big⟩, ⟨8, .big⟩]
/-- [bit.endian] Test fixture for the checks below. -/
private def pdp : ScalarEnv := [⟨1, .little⟩, ⟨2, .little⟩, ⟨4, .other⟩]
/-- [bit.endian] Test fixture for the checks below. -/
private def mixed : ScalarEnv := [⟨2, .little⟩, ⟨8, .big⟩]
/-- [bit.endian] Test fixture for the checks below. -/
private def bytesOnly : ScalarEnv := [⟨1, .big⟩, ⟨1, .little⟩, ⟨1, .other⟩]

example : (Endian.mk 1234 4321 1234).Conforms x86 := by decide
example : ¬ (Endian.mk 1234 4321 4321).Conforms x86 := by decide
example : (Endian.mk 1234 4321 4321).Conforms s390 := by decide
example : (Endian.mk 1234 4321 3412).Conforms pdp := by decide
example : ¬ (Endian.mk 1234 4321 1234).Conforms mixed := by decide
example : (Endian.mk 7 7 7).Conforms bytesOnly := by decide
example : ¬ (Endian.mk 1234 4321 1234).Conforms bytesOnly := by decide
example : ¬ (Endian.mk 1 1 1).Conforms x86 := by decide
end EndianChecks

end CppStd.Utilities.Part08
