import CppStd.Core
import CppStd.LibIntro.Part01.Conventions

/-!
# [bitmask.types]: Bitmask types

Draft: `source/lib-intro.tex`, subclause [bitmask.types].
-/

namespace CppStd.LibIntro.Part01

/-- [bitmask.types]/1: each bitmask type can be implemented as an enumerated
type that overloads certain operators, as an integer type, or as a
`bitset` ([template.bitset]). -/
inductive BitmaskRepresentation where
  /-- An enumerated type with overloaded operators. -/
  | enumeratedWithOperators : BitmaskRepresentation
  /-- An integer type. -/
  | integerType : BitmaskRepresentation
  /-- A `bitset` specialization. -/
  | bitset : BitmaskRepresentation
  deriving Repr, DecidableEq, Inhabited

/-- [bitmask.types]/2: a bitmask type with `n` elements `C_i = 1 << i`, for
which `int_type` is an integral type capable of representing all `2^n`
values of the bitmask type. -/
structure BitmaskType where
  /-- Number of bitmask elements. -/
  n : Nat
  /-- `int_type` represents every value of the bitmask type. -/
  intWidth : Nat
  intWidth_ge : n ≤ intWidth
  deriving Repr, DecidableEq

instance : Inhabited BitmaskType := ⟨⟨0, 0, Nat.le_refl 0⟩⟩

/-- A bitmask element `C_i`, `1 << i` (i.e. `2^i`). -/
def BitmaskType.element (B : BitmaskType) (i : Nat) : Nat := 2 ^ i

/-- The number of values of the bitmask type: subsets of the `n` elements. -/
def BitmaskType.numValues (B : BitmaskType) : Nat := 2 ^ B.n

/-- `2^n - 1 < 2^n`: the complement of a value stays in range. -/
theorem two_pow_sub_one_lt (n : Nat) : 2 ^ n - 1 < 2 ^ n := by
  rw [Nat.sub_one]
  exact Nat.pred_lt (Nat.ne_of_gt (Nat.two_pow_pos n))

/-- A value of a bitmask type: a subset of the elements, encoded as an
`n`-bit integer. -/
structure Bitmask (B : BitmaskType) where
  /-- The encoding. -/
  val : Nat
  /-- Only the `n` element bits are set. -/
  lt : val < 2 ^ B.n
  deriving Repr

instance (B : BitmaskType) : DecidableEq (Bitmask B) := fun X Y =>
  if h : X.val = Y.val then isTrue (by cases X; cases Y; simp only [Bitmask.val] at h; simp [Bitmask.mk.injEq, h])
  else isFalse fun e => h (congrArg Bitmask.val e)

/-- [bitmask.types]/3: the empty bitmask, `0`, in which no elements are set. -/
def Bitmask.empty (B : BitmaskType) : Bitmask B :=
  ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) Nat.one_le_two_pow⟩

#guard (default : BitmaskType).n = 0
#guard (BitmaskType.mk 3 3 (Nat.le_refl 3)).element 2 = 4

/-! ## The operators of [bitmask.types]/2 -/

/-- `operator&`: bitwise AND of the encodings. -/
def Bitmask.opAnd (X Y : Bitmask B) : Bitmask B :=
  ⟨X.val &&& Y.val, Nat.and_lt_two_pow X.val Y.lt⟩

/-- `operator|`. -/
def Bitmask.opOr (X Y : Bitmask B) : Bitmask B :=
  ⟨X.val ||| Y.val, Nat.or_lt_two_pow X.lt Y.lt⟩

/-- `operator^`. -/
def Bitmask.opXor (X Y : Bitmask B) : Bitmask B :=
  ⟨X.val ^^^ Y.val, Nat.xor_lt_two_pow X.lt Y.lt⟩

/-- `operator~`: complement within the `n` bits. -/
def Bitmask.opNot (X : Bitmask B) : Bitmask B :=
  ⟨(2 ^ B.n - 1) ^^^ X.val, Nat.xor_lt_two_pow (two_pow_sub_one_lt B.n) X.lt⟩

/-- The compound assignments return `X` with its new value. -/
def Bitmask.opAndAssign (X Y : Bitmask B) : Bitmask B := X.opAnd Y
/-- See `Bitmask.opAndAssign`. -/
def Bitmask.opOrAssign (X Y : Bitmask B) : Bitmask B := X.opOr Y
/-- See `Bitmask.opAndAssign`. -/
def Bitmask.opXorAssign (X Y : Bitmask B) : Bitmask B := X.opXor Y

#guard ((Bitmask.empty (BitmaskType.mk 3 3 (Nat.le_refl 3))).opNot).val = 7
#guard ({ val := 5, lt := by decide } : Bitmask (BitmaskType.mk 3 3 (Nat.le_refl 3))).opNot.val = 2

/-- The operators are characterized by their action on individual bits. -/
theorem Bitmask.opAnd_testBit (X Y : Bitmask B) (i : Nat) :
    (X.opAnd Y).val.testBit i = (X.val.testBit i && Y.val.testBit i) := Nat.testBit_and _ _ _

theorem Bitmask.opOr_testBit (X Y : Bitmask B) (i : Nat) :
    (X.opOr Y).val.testBit i = (X.val.testBit i || Y.val.testBit i) := Nat.testBit_or _ _ _

theorem Bitmask.opXor_testBit (X Y : Bitmask B) (i : Nat) :
    (X.opXor Y).val.testBit i = (X.val.testBit i ^^ Y.val.testBit i) := Nat.testBit_xor _ _ _

/-! ## [bitmask.types]/3: properties of the elements -/

/-- A bitmask element is nonzero. -/
theorem BitmaskType.element_ne_zero (B : BitmaskType) (i : Nat) : B.element i ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos i)

/-- Bitmask elements are pairwise distinct: `2^i = 2^j` implies `i = j`. -/
theorem BitmaskType.element_inj {B : BitmaskType} {i j : Nat} (h : B.element i = B.element j) : i = j := by
  simp only [BitmaskType.element] at h
  have hi := congrArg (fun x => Nat.testBit x i) h
  simp only [Nat.testBit_two_pow, decide_eq_true rfl] at hi
  exact (of_decide_eq_true hi.symm).symm

/-- `C_i & C_i` is nonzero. -/
theorem BitmaskType.element_and_self (B : BitmaskType) (i : Nat) :
    (B.element i &&& B.element i) = B.element i := Nat.and_self _

/-- For `i ≠ j`, `C_i & C_j` is zero. -/
theorem BitmaskType.element_and_other (B : BitmaskType) {i j : Nat} (h : i ≠ j) :
    (B.element i &&& B.element j) = 0 := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  simp only [BitmaskType.element, Nat.testBit_and, Nat.testBit_two_pow]
  cases hik : decide (i = k) with
  | true =>
    cases hjk : decide (j = k) with
    | true => exact absurd ((of_decide_eq_true hik).trans (of_decide_eq_true hjk).symm) h
    | false => simp
  | false => simp

/-- Every element bit is within the range of values. -/
theorem BitmaskType.element_lt (B : BitmaskType) (i : Nat) (h : i < B.n) :
    B.element i < 2 ^ B.n := by
  simp only [BitmaskType.element]
  exact Nat.pow_lt_pow_right (by decide) h

/-- The empty bitmask is the identity of `operator|` and absorbs `operator&`. -/
theorem Bitmask.empty_or (X : Bitmask B) : X.opOr (Bitmask.empty B) = X := by
  cases X with | mk v hv =>
  simp only [Bitmask.opOr, Bitmask.empty]
  simp [Nat.or_zero]

theorem Bitmask.empty_and (X : Bitmask B) : X.opAnd (Bitmask.empty B) = Bitmask.empty B := by
  cases X with | mk v hv =>
  simp only [Bitmask.opAnd, Bitmask.empty]
  simp [Nat.zero_and]

/-! ## [bitmask.types]/4: set, clear and is set -/

/-- To *set* a value `Y` in an object `X` is to evaluate `X |= Y`. -/
def Bitmask.set (X Y : Bitmask B) : Bitmask B := X.opOr Y

/-- To *clear* a value `Y` in an object `X` is to evaluate `X &= ~Y`. -/
def Bitmask.clear (X Y : Bitmask B) : Bitmask B := X.opAnd Y.opNot

/-- The value `Y` *is set* in the object `X` if `X & Y` is nonzero. -/
def Bitmask.isSet (X Y : Bitmask B) : Bool := (X.val &&& Y.val) != 0

/-- Setting `Y` makes `Y` set (if `Y` is non-empty). -/
theorem Bitmask.isSet_set (X Y : Bitmask B) (h : Y.val ≠ 0) : (X.set Y).isSet Y = true := by
  simp only [Bitmask.isSet, Bitmask.set, Bitmask.opOr, Bitmask.opAnd]
  have : ((X.val ||| Y.val) &&& Y.val) = Y.val := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases X.val.testBit i <;> cases Y.val.testBit i <;> rfl
  simp only [this]
  simp [h]

/-- Clearing `Y` makes `Y` not set. -/
theorem Bitmask.not_isSet_clear (X Y : Bitmask B) : (X.clear Y).isSet Y = false := by
  simp only [Bitmask.isSet, Bitmask.clear, Bitmask.opAnd, Bitmask.opNot]
  have clear_zero : (X.val &&& ((2 ^ B.n - 1) ^^^ Y.val) &&& Y.val) = 0 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hy : Y.val.testBit i with
    | false => simp [hy]
    | true =>
      have hin : i < B.n := by
        refine Classical.byContradiction fun hin => ?_
        have hni : B.n ≤ i := Nat.not_lt.mp hin
        have h2 : Y.val < 2 ^ i := Nat.lt_of_lt_of_le Y.lt (Nat.pow_le_pow_right (by decide) hni)
        rw [Nat.testBit_lt_two_pow h2] at hy
        exact Bool.noConfusion hy
      simp only [Nat.testBit_two_pow_sub_one, decide_eq_true hin]
      cases X.val.testBit i <;> simp [hy]
  simp only [clear_zero]
  rfl

/-- A value is set in the empty bitmask never. -/
theorem Bitmask.not_isSet_empty (Y : Bitmask B) : (Bitmask.empty B).isSet Y = false := by
  simp only [Bitmask.isSet, Bitmask.empty, Nat.zero_and]
  rfl

/-- Example of [bitmask.types]/2: a three-element bitmask type. -/
def iosBase : BitmaskType := ⟨3, 32, by decide⟩

/-- `ios_base::in`, `1 << 0`. -/
def iosIn : Bitmask iosBase := ⟨1, by decide⟩
/-- `ios_base::out`, `1 << 1`. -/
def iosOut : Bitmask iosBase := ⟨2, by decide⟩
/-- `ios_base::binary`, `1 << 2`. -/
def iosBinary : Bitmask iosBase := ⟨4, by decide⟩

#guard (iosIn.opOr iosOut).val = 3
#guard (iosIn.opAnd iosOut).val = 0
#guard ((iosIn.opOr iosOut).clear iosIn).val = 2
#guard ((iosIn.opOr iosOut).isSet iosOut) = true
#guard ((iosIn.opOr iosOut).clear iosOut).isSet iosOut = false
#guard iosIn.isSet iosOut = false
#guard (iosIn.opXor iosIn).val = 0

end CppStd.LibIntro.Part01
