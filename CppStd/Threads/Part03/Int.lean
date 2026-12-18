import CppStd.Threads.Part03.Generic

/-!
# [atomics.types.int] Specializations for integers

The arithmetic of the integral specializations is made executable on the
implementation's integral types ([basic.fundamental], via `CppStd.Implementation`):
a value of type `t` is an `Int` in the range `I.representable t`, and
`fetch_key` computes "as if the object value and parameters were converted to
their corresponding unsigned types, the computation performed on those types,
and the result converted back to the signed type".
-/

namespace CppStd.Threads.Part03

/-! ## [atomics.types.int]/1: which types have the specializations -/

/-- The types for which the integral specializations are provided
([atomics.types.int]/1): "each character type, each standard integer type, and
any other types needed by the typedefs in the header `<cstdint>`". -/
inductive IntegralSpecType where
  /-- A character type or a standard integer type ([basic.fundamental]). -/
  | fundamental (t : Fundamental)
  /-- Another type needed by the typedefs in `<cstdint>` ([cstdint.syn]). -/
  | cstdint (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [atomics.types.int]/1: the fundamental types for which a specialization
`atomic<T>` with the integral operations exists. -/
def Fundamental.hasIntSpecialization (t : Fundamental) : Bool :=
  t.isCharacter || t.isStandardSigned || t.isStandardUnsigned

/-- Note of [atomics.types.int]/1: "The specialization `atomic<bool>` uses the
primary template", since `bool` is neither a character type nor a standard
integer type. -/
theorem bool_not_hasIntSpecialization : Fundamental.hasIntSpecialization .bool = false := by decide

/-- Every standard integer type has the specialization. -/
theorem hasIntSpecialization_of_standard (t : Fundamental)
    (h : t.isStandardSigned = true ∨ t.isStandardUnsigned = true) :
    Fundamental.hasIntSpecialization t = true := by
  unfold Fundamental.hasIntSpecialization
  rcases h with h | h <;> rw [h] <;> simp

/-- [atomics.types.int]/1: "The atomic integral specializations are
standard-layout structs. They each have a trivial destructor." -/
def atomicIntegralProps : ClassProps := ClassProps.standardLayoutStruct

/-! ## Table [atomic.types.int.comp] -/

/-- The `key` of `fetch_key` / `store_key` / `operator op=` for integers
(Table [atomic.types.int.comp]). -/
inductive ArithKey where
  /-- `add`, operator `+`, addition. -/
  | add
  /-- `sub`, operator `-`, subtraction. -/
  | sub
  /-- `max`, no operator, maximum. -/
  | max
  /-- `min`, no operator, minimum. -/
  | min
  /-- `and`, operator `&`, bitwise and. -/
  | and
  /-- `or`, operator `|`, bitwise inclusive or. -/
  | or
  /-- `xor`, operator `^`, bitwise exclusive or. -/
  | xor
  deriving Repr, DecidableEq, Inhabited

/-- The keys of Table [atomic.types.int.comp], in table order. -/
def ArithKey.all : List ArithKey := [.add, .sub, .max, .min, .and, .or, .xor]

/-- Spelling of the `key` in member names (`fetch_add`, `store_max`, ...). -/
def ArithKey.name : ArithKey → String
  | .add => "add" | .sub => "sub" | .max => "max" | .min => "min"
  | .and => "and" | .or => "or" | .xor => "xor"

/-- The computations of Table [atomic.types.int.comp]. -/
inductive Computation where
  | addition | subtraction | maximum | minimum
  | bitwiseAnd | bitwiseInclusiveOr | bitwiseExclusiveOr
  deriving Repr, DecidableEq, Inhabited

/-- Table [atomic.types.int.comp] "Atomic arithmetic computations": the
correspondence among key, operator, and computation. `none` in the `Op`
column means the key has no operator (hence no `operator op=`). -/
def tableAtomicTypesIntComp : List (ArithKey × Option String × Computation) :=
  [(.add, some "+", .addition), (.sub, some "-", .subtraction),
   (.max, none, .maximum), (.min, none, .minimum),
   (.and, some "&", .bitwiseAnd), (.or, some "|", .bitwiseInclusiveOr),
   (.xor, some "^", .bitwiseExclusiveOr)]

/-- Every key of `ArithKey.all` has exactly one row in the table. -/
theorem tableAtomicTypesIntComp_complete (k : ArithKey) :
    tableAtomicTypesIntComp.countP (·.1 == k) = 1 := by cases k <;> decide

/-- The keys that have an operator, and so an `operator op=`: `+=`, `-=`,
`&=`, `|=`, `^=` ([atomics.types.int], `operator op=`). -/
def ArithKey.compoundKeys : List ArithKey := [.add, .sub, .and, .or, .xor]

theorem ArithKey.mem_compoundKeys_iff (k : ArithKey) : k ∈ ArithKey.compoundKeys ↔ k ≠ .max ∧ k ≠ .min := by
  cases k <;> decide

/-- [atomics.types.int]/1: the synopsis of the integral specializations, which
differ from the primary template ([atomics.types.generic]) by `difference_type`
and by the arithmetic, increment and compound-assignment members. All members
are `noexcept`, the operations have a `volatile` and a `constexpr` overload,
and both constructors are `constexpr` and `noexcept`. -/
def integralOperations : List Member :=
  [Member.isLockFree, .store, .assign, .load, .conv, .exchange, .casWeak, .casStrong, .wait,
    .notifyOne, .notifyAll] ++
  (ArithKey.all.map (Member.fetch ·.name) ++
   ArithKey.all.map (Member.storeKey ·.name) ++
   ArithKey.compoundKeys.map (Member.opAssign ·.name) ++
  [Member.postInc, .postDec, .preInc, .preDec])

/-- The synopsis of [atomics.types.int]. -/
def integralSynopsis : List (Member × List Overload) :=
  [(.ctorDefault, Overload.ctor true), (.ctorValue, Overload.ctor true),
   (.copyCtor, [⟨false, false, false, true⟩]),
   (.copyAssign, [⟨false, false, false, true⟩, ⟨true, false, false, true⟩])] ++
  integralOperations.map (fun m => (m, Overload.pair))

/-- Every overload in the synopsis of the integral specializations is
`noexcept` unless it is a deleted copy operation. -/
theorem integralSynopsis_noexcept :
    ∀ m ∈ integralSynopsis, ∀ o ∈ m.2, o.deleted = true ∨ o.noexcept = true := by
  intro m hm o ho
  rcases List.mem_append.1 hm with hm | hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · rcases List.mem_singleton.1 ho with rfl; exact Or.inr rfl
    · rcases List.mem_singleton.1 ho with rfl; exact Or.inr rfl
    · rcases List.mem_singleton.1 ho with rfl; exact Or.inl rfl
    · rcases List.mem_cons.1 ho with rfl | ho
      · exact Or.inl rfl
      · rcases List.mem_cons.1 ho with rfl | ho
        · exact Or.inl rfl
        · exact absurd ho (by simp)
  · obtain ⟨m', _, rfl⟩ := List.mem_map.1 hm
    rcases List.mem_cons.1 ho with rfl | ho
    · exact Or.inr rfl
    · rcases List.mem_cons.1 ho with rfl | ho
      · exact Or.inr rfl
      · exact absurd ho (by simp)

/-- Every member of the integral synopsis other than the constructors and the
copy operations is an operation declared as the `volatile` and the `constexpr`
overloads of `Overload.pair`. -/
theorem integralSynopsis_lookup :
    integralOperations.all
      (fun m => integralSynopsis.lookup m == some (Overload.pair false)) := by
  decide

/-- In the synopsis of the integral specializations, an overload of an
operation is `constexpr` if and only if it is not the `volatile` overload. -/
theorem integralSynopsis_constexpr_iff_not_volatile (m : Member) (o : Overload)
    (hm : m ∈ integralOperations) (ho : o ∈ ((integralSynopsis.lookup m).getD [])) :
    o.constexpr = !o.volatile := by
  have h := List.all_eq_true.1 integralSynopsis_lookup m hm
  rw [beq_iff_eq] at h
  rw [h] at ho
  exact Overload.mem_pair ho

/-- The `Op` of a key with an operator, as a function on values: `+` and `-`
are ordinary arithmetic (with the ordinary semantics of [expr.add], which are
parameters here), `&`, `|`, `^` are the bitwise operations on the values. -/
def ArithKey.op (k : ArithKey) (a b : Int) : Int :=
  match k with
  | .add => a + b
  | .sub => a - b
  | .and => ((a.toNat &&& b.toNat : Nat) : Int)
  | .or => ((a.toNat ||| b.toNat : Nat) : Int)
  | .xor => ((a.toNat ^^^ b.toNat : Nat) : Int)
  | .max | .min => a

/-! ## The computation ([atomics.types.int], `fetch_key` Remarks) -/

/-- The modulus `2^N` of an integral type of width `N`, as an integer. -/
def modulus (N : Nat) : Int := 2 ^ N

/-- Half the modulus `2^(N-1)`: the bound of the signed range. -/
def halfModulus (N : Nat) : Int := 2 ^ (N - 1)

/-- `2^N = 2 * 2^(N-1)` for `N ≥ 1`. -/
theorem modulus_eq_two_half (N : Nat) (h : 1 ≤ N) : modulus N = 2 * halfModulus N := by
  unfold modulus halfModulus
  have e : N - 1 + 1 = N := by omega
  have h : ((2 : Nat) ^ (N - 1 + 1) : Int) = ((2 : Nat) ^ (N - 1) : Int) * 2 := by
    exact_mod_cast Nat.pow_succ _ _
  rw [e, Int.mul_comm] at h
  exact h

/-- The modulus is positive. -/
theorem modulus_pos (N : Nat) : 0 < modulus N := by
  unfold modulus
  exact_mod_cast Nat.two_pow_pos N

theorem modulus_eq (N : Nat) : modulus N = 2 ^ N := rfl
theorem halfModulus_eq (N : Nat) : halfModulus N = 2 ^ (N - 1) := rfl

/-- The value of an integral type converted to the corresponding unsigned type
of width `N`: the representative in `[0, 2^N)`. -/
def unsignedImage (N : Nat) (x : Int) : Nat := (x % modulus N).toNat

/-- A quantity of the unsigned type converted back to the signed type of
width `N`: values at least `2^(N-1)` are negative. -/
def toSignedRep (N : Nat) (u : Nat) : Int :=
  if (u : Int) < halfModulus N then (u : Int) else (u : Int) - modulus N

theorem unsignedImage_lt (N : Nat) (x : Int) : unsignedImage N x < 2 ^ N := by
  unfold unsignedImage
  rw [Int.toNat_lt (Int.emod_nonneg _ (Int.ne_of_gt (modulus_pos N)))]
  exact Int.emod_lt_of_pos _ (modulus_pos N)

/-- The computation of a key with an operator performed on unsigned values in
`[0, 2^N)`: addition and subtraction wrap around modulo `2^N`, the bitwise
operations are performed bit by bit. -/
def ArithKey.computeUnsigned (N : Nat) : ArithKey → Nat → Nat → Nat
  | .add, a, b => (a + b) % 2 ^ N
  | .sub, a, b => (a + 2 ^ N - b) % 2 ^ N
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .max, _, _ | .min, _, _ => 0

/-- The unsigned computation of a key with an operator yields a value in
`[0, 2^N)`. -/
theorem ArithKey.computeUnsigned_lt (N : Nat) {k : ArithKey} (hk : k ∈ ArithKey.compoundKeys)
    {a b : Nat} (ha : a < 2 ^ N) (hb : b < 2 ^ N) : k.computeUnsigned N a b < 2 ^ N := by
  simp only [ArithKey.compoundKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.and_lt_two_pow _ hb
  · exact Nat.or_lt_two_pow ha hb
  · exact Nat.xor_lt_two_pow ha hb

/-- A value in `[0, 2^N)` converted back to the signed type lies in the
signed range `[-2^(N-1), 2^(N-1))`. -/
theorem toSignedRep_range (N : Nat) (hN : 1 ≤ N) {u : Nat} (hu : u < 2 ^ N) :
    -halfModulus N ≤ toSignedRep N u ∧ toSignedRep N u < halfModulus N := by
  have h2 := modulus_eq_two_half N hN
  unfold toSignedRep
  have hu' : (u : Int) < modulus N := by rw [modulus_eq]; exact_mod_cast hu
  split
  · omega
  · omega

/-- [atomics.types.int], Remarks of `fetch_key`: "Except for `fetch_max` and
`fetch_min`, for signed integer types the result is as if the object value and
parameters were converted to their corresponding unsigned types, the
computation performed on those types, and the result converted back to the
signed type." For unsigned types the unsigned result is the result.
`fetch_max` and `fetch_min` compute the maximum and minimum of the values. -/
def arithResult (N : Nat) (signed : Bool) (k : ArithKey) (a b : Int) : Int :=
  match k with
  | .max => max a b
  | .min => min a b
  | .add | .sub | .and | .or | .xor =>
    let r := k.computeUnsigned N (unsignedImage N a) (unsignedImage N b)
    if signed then toSignedRep N r else (r : Int)

theorem arithResult_compound (N : Nat) (signed : Bool) {k : ArithKey}
    (hk : k ∈ ArithKey.compoundKeys) (a b : Int) :
    arithResult N signed k a b =
      if signed then toSignedRep N (k.computeUnsigned N (unsignedImage N a) (unsignedImage N b))
      else ((k.computeUnsigned N (unsignedImage N a) (unsignedImage N b) : Nat) : Int) := by
  simp only [ArithKey.compoundKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The maximum and the minimum of two representable values is representable. -/
theorem representable_max_min (I : CppStd.Implementation) (t : Fundamental) (ht : t ≠ .bool)
    (hN : 1 ≤ I.width t) {a b : Int} (ha : I.representable t a) (hb : I.representable t b) :
    I.representable t (max a b) ∧ I.representable t (min a b) := by
  have h2 := modulus_eq_two_half (I.width t) hN
  rw [modulus_eq, halfModulus_eq] at h2
  push_cast at h2
  unfold CppStd.Implementation.representable at ha hb ⊢
  simp only [ht, reduceIte] at ha hb ⊢
  by_cases hs : I.isSigned t = true
  · simp only [hs, reduceIte] at ha hb ⊢
    rcases Int.le_total a b with hab | hab
    · rw [Int.max_eq_right hab, Int.min_eq_left hab]; omega
    · rw [Int.max_eq_left hab, Int.min_eq_right hab]; omega
  · have hs' : I.isSigned t = false := Bool.eq_false_iff.2 hs
    simp only [hs', Bool.false_eq_true, reduceIte] at ha hb ⊢
    rcases Int.le_total a b with hab | hab
    · rw [Int.max_eq_right hab, Int.min_eq_left hab]; omega
    · rw [Int.max_eq_left hab, Int.min_eq_right hab]; omega

/-- [atomics.types.int], Note: "There are no undefined results arising from the
computation": for a key with an operator, the result of the computation is a
representable value of the type for every operand values. -/
theorem arithResult_compound_representable (I : CppStd.Implementation) (t : Fundamental)
    (ht : t ≠ .bool) (hN : 1 ≤ I.width t) {k : ArithKey} (hk : k ∈ ArithKey.compoundKeys) (a b : Int) :
    I.representable t (arithResult (I.width t) (I.isSigned t) k a b) := by
  rw [arithResult_compound _ _ hk]
  have hc := ArithKey.computeUnsigned_lt (I.width t) hk (unsignedImage_lt _ a) (unsignedImage_lt _ b)
  have hs := toSignedRep_range (I.width t) hN hc
  unfold CppStd.Implementation.representable
  simp only [ht, reduceIte]
  by_cases hst : I.isSigned t = true
  · simp only [hst, reduceIte]
    exact hs
  · rw [if_neg hst, if_neg hst]
    exact ⟨by exact_mod_cast Nat.zero_le _, by exact_mod_cast hc⟩
/-- The result of `fetch_key` is a representable value of the type: for keys
with an operator for every operands, for `max` and `min` when the operands are
representable (as the object value always is). -/
theorem arithResult_representable (I : CppStd.Implementation) (t : Fundamental) (ht : t ≠ .bool)
    (hN : 1 ≤ I.width t) (k : ArithKey) (a b : Int)
    (hab : k ∈ ArithKey.compoundKeys ∨ (I.representable t a ∧ I.representable t b)) :
    I.representable t (arithResult (I.width t) (I.isSigned t) k a b) := by
  rcases hab with hk | hk
  · exact arithResult_compound_representable I t ht hN hk a b
  · obtain ⟨ha, hb⟩ := hk
    have hm := representable_max_min I t ht hN ha hb
    cases k with
    | max => exact hm.1
    | min => exact hm.2
    | add | sub | and | or | xor => exact arithResult_compound_representable I t ht hN (by decide) a b

/-- Round trip for unsigned types: converting a representable value to the
unsigned type is the identity. -/
theorem unsignedImage_roundtrip (N : Nat) {v : Int} (h : 0 ≤ v ∧ v < modulus N) :
    unsignedImage N v = v.toNat := by
  unfold unsignedImage
  rw [Int.emod_eq_of_lt h.1 h.2]

/-- Round trip for signed types: converting a representable value to the
corresponding unsigned type and back is the identity. -/
theorem toSignedRep_roundtrip (N : Nat) (hN : 1 ≤ N) {v : Int}
    (h : -halfModulus N ≤ v ∧ v < halfModulus N) : toSignedRep N (unsignedImage N v) = v := by
  have h2 := modulus_eq_two_half N hN
  unfold toSignedRep unsignedImage
  have hm := modulus_pos N
  by_cases hv : 0 ≤ v
  · rw [Int.emod_eq_of_lt hv (by omega), Int.toNat_of_nonneg hv]
    split
    · omega
    · omega
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega),
      Int.toNat_of_nonneg (by omega)]
    split
    · omega
    · omega

/-! ## The members of the integral specializations -/

/-- The integral specialization `atomic<T>` for the fundamental type `t` of
width `I.width t`: the primary operations plus the arithmetic, modify-write and
compound-assignment members of [atomics.types.int]. A value of the atomic
object is an `Int` in the range of `t`. -/
structure IntegralAtomicOps (I : CppStd.Implementation) (t : Fundamental) (ht : t ≠ .bool)
    extends AtomicOps Int (ValueReprEq.ofDecidableEq Int) where
  /-- `fetch_key(operand, order)`: the returned value and the post-state. -/
  fetch : MemoryOrder → ArithKey → Int → Int → Int × Int
  /-- Effects: "Atomically replaces the value pointed to by `this` with the
  result of the computation applied to the value pointed to by `this` and the
  given `operand`." Returns: "Atomically, the value pointed to by `this`
  immediately before the effects." -/
  fetch_spec : ∀ o k operand v, fetch o k operand v = (v, arithResult (I.width t) (I.isSigned t) k v operand)
  /-- `store_key(operand, order)`: the post-state. -/
  storeKey : MemoryOrder → ArithKey → Int → Int → Int
  /-- Effects of the atomic modify-write operations ([atomics.types.int],
  `store_key`). -/
  storeKey_spec : ∀ o k operand v, storeKey o k operand v = arithResult (I.width t) (I.isSigned t) k v operand
  /-- `operator op=(operand)`: "Equivalent to: `return fetch_key(operand) op
  operand;`" with the operator of Table [atomic.types.int.comp]. -/
  opAssign : MemoryOrder → ArithKey → Int → Int → Int × Int
  opAssign_spec : ∀ o k operand v, k ∈ ArithKey.compoundKeys →
    opAssign o k operand v =
      (k.op (arithResult (I.width t) (I.isSigned t) k v operand) operand,
        arithResult (I.width t) (I.isSigned t) k v operand)

/-- Preconditions of the `store_key` operations: "`order` is
`memory_order::relaxed`, `memory_order::release`, or `memory_order::seq_cst`". -/
def storeKeyPrecondition (o : MemoryOrder) : Precondition := storePrecondition o

/-- [atomics.types.int], `fetch_key`: the result is a representable value of
the type, so the computation has no undefined result. -/
theorem IntegralAtomicOps.fetch_result_representable (a : IntegralAtomicOps I t ht) (hN : 1 ≤ I.width t)
    (o : MemoryOrder) (k : ArithKey) (operand v : Int)
    (hab : k ∈ ArithKey.compoundKeys ∨ (I.representable t v ∧ I.representable t operand)) :
    I.representable t (a.fetch o k operand v).2 := by
  rw [a.fetch_spec]
  exact arithResult_representable I t ht hN k v operand hab

/-! ## Checks -/

/-- An implementation in which every integral type has width `w ≥ 64`;
`char` and `wchar_t` are unsigned. -/
def flatImpl (w : Nat) (hw : 64 ≤ w) : CppStd.Implementation where
  charBit := 8
  charBit_ge := Nat.le_refl _
  width := fun _ => w
  charIsSigned := false
  wcharIsSigned := false
  width_schar := by omega
  width_short := by omega
  width_int := by omega
  width_long := by omega
  width_llong := by omega
  width_mono := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  width_unsigned := fun _ => rfl

/-- Signed 8-bit arithmetic: `127 + 1` wraps to `-128`, `-128 - 1` wraps to
`127`, and the bitwise operations act on the unsigned images. -/
example : arithResult 8 true .add 127 1 = -128 := by decide
example : arithResult 8 true .sub (-128) 1 = 127 := by decide
example : arithResult 8 true .and (-1) 0x0F = 15 := by decide
example : arithResult 8 true .xor 0x55 0x0F = 0x5A := by decide
example : arithResult 8 false .add 255 1 = 0 := by decide
example : arithResult 8 true .max 3 (-5) = 3 := by decide
example : arithResult 8 true .min 3 (-5) = -5 := by decide

/-- The canonical integral specialization: `fetch_key` and `store_key` compute
`arithResult`, and `operator op=` is `fetch_key(operand) op operand`. -/
def integralOps (I : CppStd.Implementation) (t : Fundamental) (ht : t ≠ .bool)
    (isAlwaysLockFree : Bool) : IntegralAtomicOps I t ht :=
  let g := genericOps (ValueReprEq.ofDecidableEq Int) 0 isAlwaysLockFree (fun _ _ _ => false)
  { g with
    fetch := fun _ k operand v => (v, arithResult (I.width t) (I.isSigned t) k v operand)
    fetch_spec := fun _ _ _ _ => rfl
    storeKey := fun _ k operand v => arithResult (I.width t) (I.isSigned t) k v operand
    storeKey_spec := fun _ _ _ _ => rfl
    opAssign := fun _ k operand v =>
      (k.op (arithResult (I.width t) (I.isSigned t) k v operand) operand,
        arithResult (I.width t) (I.isSigned t) k v operand)
    opAssign_spec := fun _ _ _ _ _ => rfl }

end CppStd.Threads.Part03
