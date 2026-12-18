import CppStd.Core

/-!
# Shared vocabulary of unit containers-10 ([views.contiguous], [views.multidim])

Everything in this unit is built on `size_t` values modelled as naturals,
`dynamic_extent` as a distinguished value, abstract C++ types with the
type-traits the clause consults as oracles, and a flat memory model in which
a pointer is an optional address.
-/

namespace CppStd.Containers.Part10

/-! ## Constants and index types -/

/-- `std::dynamic_extent` ([span.syn]/1): `numeric_limits<size_t>::max()`.
The width of `size_t` is implementation-defined ([basic.fundamental]/6,
[support.limits]); this formalization fixes the common 64-bit choice, so
`dynamic_extent` is `2^64 - 1`. -/
def dynamicExtent : Nat := 2 ^ 64 - 1

/-- Width of `size_t` underlying `dynamicExtent`. -/
def sizeTBits : Nat := 64

theorem dynamicExtent_eq : dynamicExtent = 2 ^ sizeTBits - 1 := rfl

theorem dynamicExtent_pos : 0 < dynamicExtent := by
  show 0 < 2 ^ 64 - 1
  omega


theorem sizeTMax : dynamicExtent + 1 = 2 ^ sizeTBits := by
  simp [dynamicExtent, sizeTBits]

/-- An integer type used as `IndexType` of `extents` ([mdspan.extents.overview]/1
requires a signed or unsigned integer type). Its width and signedness are
implementation-defined quantities ([basic.fundamental]); they are recorded
here explicitly. `max` is `numeric_limits<IndexType>::max()` and `modulus`
is `2^width`, the modulus of a conversion to the type ([conv.integral]). -/
structure IndexType where
  /-- The fundamental type. -/
  fund : Fundamental
  /-- Signed or unsigned integer type, not `bool`. -/
  isInteger : fund.isSignedInteger || fund.isUnsignedInteger = true
  /-- Width in bits. -/
  bits : Nat
  bits_pos : 0 < bits
  /-- `true` for a signed type. -/
  signed : Bool
  /-- `numeric_limits<IndexType>::max()`. -/
  max : Nat
  /-- `2^bits`. -/
  modulus : Nat
  max_eq : max = if signed then 2 ^ (bits - 1) - 1 else 2 ^ bits - 1
  modulus_eq : modulus = 2 ^ bits
  deriving Repr, DecidableEq

/-- A value is representable as a nonnegative value of the index type. -/
def IndexType.Representable (t : IndexType) (v : Nat) : Prop := v ≤ t.max

instance (t : IndexType) (v : Nat) : Decidable (t.Representable v) := by
  unfold IndexType.Representable; infer_instance

/-- Conversion of a nonnegative integer to the index type
(`static_cast<index_type>`): reduction modulo `2^bits` ([conv.integral]). -/
def IndexType.staticCast (t : IndexType) (v : Nat) : Nat := v % t.modulus

theorem IndexType.max_lt_modulus (t : IndexType) : t.max < t.modulus := by
  have hpow : 2 ^ (t.bits - 1) ≤ 2 ^ t.bits := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ (t.bits - 1) := Nat.pow_pos (by decide)
  have hpos' : 1 ≤ 2 ^ (t.bits - 1) := hpos
  rw [t.max_eq, t.modulus_eq]
  cases t.signed
  · show 2 ^ t.bits - 1 < 2 ^ t.bits
    have := Nat.lt_of_lt_of_le hpos hpow
    omega
  · show 2 ^ (t.bits - 1) - 1 < 2 ^ t.bits
    omega


theorem IndexType.staticCast_of_le_max (t : IndexType) {v : Nat} (h : v ≤ t.max) :
    t.staticCast v = v := by
  unfold staticCast
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (t.max_lt_modulus))

/-- `size_t` as an `IndexType` (64-bit, unsigned), matching `dynamicExtent`. -/
def sizeTIndex : IndexType where
  fund := .unsignedLongLong
  isInteger := rfl
  bits := 64
  bits_pos := by decide
  signed := false
  max := dynamicExtent
  modulus := 2 ^ 64
  max_eq := by simp [dynamicExtent]
  modulus_eq := rfl

theorem sizeTIndex_max : sizeTIndex.max = dynamicExtent := rfl

/-! ## Qualification conversions -/

/-- `is_convertible_v<U(*)[], T(*)[]>` ([conv.qual]): the draft's note in
[span.cons] says the intent is "to allow only qualification conversions".
`U(*)[]` converts to `T(*)[]` exactly when `U` and `T` are the same type and
`T` is at least as cv-qualified as `U` ([basic.type.qualifier]/5 ordering). -/
def QualArrayConvertible (U T : QualType) : Prop := U.ty = T.ty ∧ U.cv ≤ T.cv

/-! Decidable equality of the core types is not derived in `CppStd.Core`;
we supply it here for the predicates of this unit. -/
/-- `decEqCV` from `CppStd.Core`. -/
abbrev decEqCV := (inferInstance : DecidableEq CV)
/-- Decider for `RefKind`. -/
abbrev decEqRefKind := (inferInstance : DecidableEq RefKind)
/-- Decider for `EntityId`. -/
abbrev decEqEntityId := (inferInstance : DecidableEq EntityId)
/-- Decider for `Fundamental`. -/
abbrev decEqFundamental := (inferInstance : DecidableEq Fundamental)
/-- Decider for `Option Nat`. -/
abbrev decEqOptionNat := (inferInstance : DecidableEq (Option Nat))
/-- Decider for `Bool`. -/
abbrev decEqBool := (inferInstance : DecidableEq Bool)
/-- Decider for `RefQualifier`. -/
abbrev decEqRefQualifier := (inferInstance : DecidableEq RefQualifier)

mutual
  /-- Decider for `QualType`. -/
  def decQualType : (a b : QualType) → Decidable (a = b)
    | ⟨c₁, t₁⟩, ⟨c₂, t₂⟩ =>
      match decEqCV c₁ c₂ with
      | isTrue h1 => match decCppType t₁ t₂ with
        | isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h2 => isFalse fun he => h2 (QualType.mk.injEq _ _ _ _ ▸ he).2
      | isFalse h1 => isFalse fun he => h1 (QualType.mk.injEq _ _ _ _ ▸ he).1

  /-- Decider for `CppType`. -/
  def decCppType : (a b : CppType) → Decidable (a = b)
    | CppType.fundamental f₁, CppType.fundamental f₂ =>
      match decEqFundamental f₁ f₂ with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse fun he => by injection he with h'; exact h h'
    | CppType.pointer q₁, CppType.pointer q₂ =>
      match decQualType q₁ q₂ with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse fun he => by injection he with h'; exact h h'
    | CppType.reference k₁ q₁, CppType.reference k₂ q₂ =>
      match decEqRefKind k₁ k₂ with
      | isTrue h => match decQualType q₁ q₂ with
        | isTrue h2 => isTrue (by rw [h, h2])
        | isFalse h2 => isFalse fun he => by injection he with i1 i2; exact h2 i2
      | isFalse h => isFalse fun he => by injection he with i1 i2; exact h i1
    | CppType.array e₁ n₁, CppType.array e₂ n₂ =>
      match decQualType e₁ e₂ with
      | isTrue h => match decEqOptionNat n₁ n₂ with
        | isTrue h2 => isTrue (by rw [h, h2])
        | isFalse h2 => isFalse fun he => by injection he with i1 i2; exact h2 i2
      | isFalse h => isFalse fun he => by injection he with i1 i2; exact h i1
    | CppType.function r₁ p₁ v₁ c₁ rf₁ n₁, CppType.function r₂ p₂ v₂ c₂ rf₂ n₂ =>
      match decQualType r₁ r₂ with
      | isTrue h => match decEqListQualType p₁ p₂ with
        | isTrue h2 => match decEqBool v₁ v₂ with
          | isTrue h3 => match decEqCV c₁ c₂ with
            | isTrue h4 => match decEqRefQualifier rf₁ rf₂ with
              | isTrue h5 => match decEqBool n₁ n₂ with
                | isTrue h6 => isTrue (by rw [h, h2, h3, h4, h5, h6])
                | isFalse h6 => isFalse fun he => by injection he with i1 i2 i3 i4 i5 i6; exact h6 i6
              | isFalse h5 => isFalse fun he => by injection he with i1 i2 i3 i4 i5 i6; exact h5 i5
            | isFalse h4 => isFalse fun he => by injection he with i1 i2 i3 i4 i5 i6; exact h4 i4
          | isFalse h3 => isFalse fun he => by injection he with i1 i2 i3 i4 i5 i6; exact h3 i3
        | isFalse h2 => isFalse fun he => by injection he with i1 i2 i3 i4 i5 i6; exact h2 i2
      | isFalse h => isFalse fun he => by injection he with i1 i2 i3 i4 i5 i6; exact h i1
    | CppType.class_ i₁, CppType.class_ i₂ =>
      match decEqEntityId i₁ i₂ with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse fun he => by injection he with h'; exact h h'
    | CppType.enum i₁, CppType.enum i₂ =>
      match decEqEntityId i₁ i₂ with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse fun he => by injection he with h'; exact h h'
    | CppType.memberPointer c₁ m₁, CppType.memberPointer c₂ m₂ =>
      match decEqEntityId c₁ c₂ with
      | isTrue h => match decQualType m₁ m₂ with
        | isTrue h2 => isTrue (by rw [h, h2])
        | isFalse h2 => isFalse fun he => by injection he with i1 i2; exact h2 i2
      | isFalse h => isFalse fun he => by injection he with i1 i2; exact h i1
    | CppType.fundamental f₁, CppType.pointer q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.fundamental f₁, CppType.reference k₂ q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.fundamental f₁, CppType.array e₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.fundamental f₁, CppType.function r₂ p₂ v₂ c₂ rf₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.fundamental f₁, CppType.class_ i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.fundamental f₁, CppType.enum i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.fundamental f₁, CppType.memberPointer c₂ m₂ => isFalse fun he => CppType.noConfusion he
    | CppType.pointer q₁, CppType.fundamental f₂ => isFalse fun he => CppType.noConfusion he
    | CppType.pointer q₁, CppType.reference k₂ q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.pointer q₁, CppType.array e₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.pointer q₁, CppType.function r₂ p₂ v₂ c₂ rf₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.pointer q₁, CppType.class_ i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.pointer q₁, CppType.enum i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.pointer q₁, CppType.memberPointer c₂ m₂ => isFalse fun he => CppType.noConfusion he
    | CppType.reference k₁ q₁, CppType.fundamental f₂ => isFalse fun he => CppType.noConfusion he
    | CppType.reference k₁ q₁, CppType.pointer q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.reference k₁ q₁, CppType.array e₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.reference k₁ q₁, CppType.function r₂ p₂ v₂ c₂ rf₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.reference k₁ q₁, CppType.class_ i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.reference k₁ q₁, CppType.enum i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.reference k₁ q₁, CppType.memberPointer c₂ m₂ => isFalse fun he => CppType.noConfusion he
    | CppType.array e₁ n₁, CppType.fundamental f₂ => isFalse fun he => CppType.noConfusion he
    | CppType.array e₁ n₁, CppType.pointer q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.array e₁ n₁, CppType.reference k₂ q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.array e₁ n₁, CppType.function r₂ p₂ v₂ c₂ rf₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.array e₁ n₁, CppType.class_ i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.array e₁ n₁, CppType.enum i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.array e₁ n₁, CppType.memberPointer c₂ m₂ => isFalse fun he => CppType.noConfusion he
    | CppType.function r₁ p₁ v₁ c₁ rf₁ n₁, CppType.fundamental f₂ => isFalse fun he => CppType.noConfusion he
    | CppType.function r₁ p₁ v₁ c₁ rf₁ n₁, CppType.pointer q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.function r₁ p₁ v₁ c₁ rf₁ n₁, CppType.reference k₂ q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.function r₁ p₁ v₁ c₁ rf₁ n₁, CppType.array e₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.function r₁ p₁ v₁ c₁ rf₁ n₁, CppType.class_ i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.function r₁ p₁ v₁ c₁ rf₁ n₁, CppType.enum i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.function r₁ p₁ v₁ c₁ rf₁ n₁, CppType.memberPointer c₂ m₂ => isFalse fun he => CppType.noConfusion he
    | CppType.class_ i₁, CppType.fundamental f₂ => isFalse fun he => CppType.noConfusion he
    | CppType.class_ i₁, CppType.pointer q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.class_ i₁, CppType.reference k₂ q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.class_ i₁, CppType.array e₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.class_ i₁, CppType.function r₂ p₂ v₂ c₂ rf₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.class_ i₁, CppType.enum i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.class_ i₁, CppType.memberPointer c₂ m₂ => isFalse fun he => CppType.noConfusion he
    | CppType.enum i₁, CppType.fundamental f₂ => isFalse fun he => CppType.noConfusion he
    | CppType.enum i₁, CppType.pointer q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.enum i₁, CppType.reference k₂ q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.enum i₁, CppType.array e₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.enum i₁, CppType.function r₂ p₂ v₂ c₂ rf₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.enum i₁, CppType.class_ i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.enum i₁, CppType.memberPointer c₂ m₂ => isFalse fun he => CppType.noConfusion he
    | CppType.memberPointer c₁ m₁, CppType.fundamental f₂ => isFalse fun he => CppType.noConfusion he
    | CppType.memberPointer c₁ m₁, CppType.pointer q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.memberPointer c₁ m₁, CppType.reference k₂ q₂ => isFalse fun he => CppType.noConfusion he
    | CppType.memberPointer c₁ m₁, CppType.array e₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.memberPointer c₁ m₁, CppType.function r₂ p₂ v₂ c₂ rf₂ n₂ => isFalse fun he => CppType.noConfusion he
    | CppType.memberPointer c₁ m₁, CppType.class_ i₂ => isFalse fun he => CppType.noConfusion he
    | CppType.memberPointer c₁ m₁, CppType.enum i₂ => isFalse fun he => CppType.noConfusion he

  /-- Decider for `List QualType`. -/
  def decEqListQualType : (a b : List QualType) → Decidable (a = b)
    | [], [] => isTrue rfl
    | _ :: _, [] => isFalse fun he => nomatch he
    | [], _ :: _ => isFalse fun he => nomatch he
    | x :: xs, y :: ys =>
      match decQualType x y with
      | isTrue h1 => match decEqListQualType xs ys with
        | isTrue h2 => isTrue (by rw [h1, h2])
        | isFalse h2 => isFalse fun he => by injection he with _ h'; exact h2 h'
      | isFalse h1 => isFalse fun he => by injection he with h' _; exact h1 h'
end

instance : DecidableEq QualType := decQualType
instance : DecidableEq CppType := decCppType

instance (U T : QualType) : Decidable (QualArrayConvertible U T) := by
  unfold QualArrayConvertible; infer_instance

/-- No conversion from a more cv-qualified element type to a less qualified one. -/
theorem qualArrayConvertible_antisymm {U T : QualType} (h₁ : QualArrayConvertible U T)
    (h₂ : QualArrayConvertible T U) : U = T := by
  cases U with | mk cu u => cases T with | mk ct t =>
  simp only [QualArrayConvertible, QualType.ty, QualType.cv] at h₁ h₂
  have := CV.le_antisymm h₁.2 h₂.2
  cases h₁.1
  cases this
  rfl

/-! ## Multidimensional index spaces ([mdspan.overview]) -/

/-- A multidimensional index space ([mdspan.overview]/1): a Cartesian product of
half-open intervals `[L_i, U_i)`, one per dimension. -/
structure IndexSpace where
  /-- Lower bound `L_i` of each interval. -/
  lower : List Nat
  /-- Upper bound `U_i` of each interval. -/
  upper : List Nat
  /-- One interval per dimension. -/
  shape : lower.length = upper.length
  deriving Repr

/-- The rank of an index space: its number of intervals. -/
def IndexSpace.rank (s : IndexSpace) : Nat := s.lower.length

/-- The size of a multidimensional index space: the product of `U_i - L_i` if the
rank is greater than 0, and 1 otherwise. -/
def IndexSpace.size (s : IndexSpace) : Nat :=
  if 0 < s.rank then (s.upper.zip s.lower).map (fun p => p.1 - p.2) |>.prod else 1

/-- The `i`th interval. -/
def IndexSpace.interval (s : IndexSpace) (i : Nat) : Nat × Nat :=
  (s.lower.getD i 0, s.upper.getD i 0)

/-- `r` is a rank index of `s` if it is in `[0, rank of s)`. -/
def IndexSpace.IsRankIndex (s : IndexSpace) (r : Nat) : Prop := r < s.rank

instance (s : IndexSpace) (r : Nat) : Decidable (s.IsRankIndex r) := by
  unfold IndexSpace.IsRankIndex; infer_instance

/-- Decision procedure for [mdspan.overview]/3. -/
def IndexSpace.isIndex (s : IndexSpace) (idx : List Nat) : Bool :=
  idx.length == s.rank && (List.range s.rank).all fun i =>
    decide (s.lower.getD i 0 ≤ idx.getD i 0) && decide (idx.getD i 0 < s.upper.getD i 0)

/-- A pack of integers `idx` is a multidimensional index in `s`
([mdspan.overview]/3): its length is the rank of `s` and, for every rank index
`i`, its `i`th value lies in `[L_i, U_i)`. -/
def IndexSpace.IsIndex (s : IndexSpace) (idx : List Nat) : Prop := s.isIndex idx = true

instance (s : IndexSpace) (idx : List Nat) : Decidable (s.IsIndex idx) := by
  unfold IndexSpace.IsIndex; infer_instance

theorem IndexSpace.isIndex_iff (s : IndexSpace) (idx : List Nat) : s.IsIndex idx ↔
    idx.length = s.rank ∧ ∀ i, s.IsRankIndex i →
      s.lower.getD i 0 ≤ idx.getD i 0 ∧ idx.getD i 0 < s.upper.getD i 0 := by
  unfold IsIndex isIndex IsRankIndex
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]

/-- Every index of a space of rank zero is the empty pack. -/
theorem IndexSpace.isIndex_rank_zero {s : IndexSpace} (h : s.rank = 0) (idx : List Nat)
    (hi : s.IsIndex idx) : idx = [] := by
  have hw := (s.isIndex_iff idx).1 hi
  rw [h] at hw
  match idx with
  | [] => rfl
  | _ :: _ => rw [List.length_cons] at hw; exact absurd hw.1 (by simp)

/-- A space of rank zero has size 1 and a single (empty) index. -/
theorem IndexSpace.size_rank_zero {s : IndexSpace} (h : s.rank = 0) : s.size = 1 := by
  unfold IndexSpace.size; rw [h]; simp

/-- The index space `[0, U)` of a single dimension. -/
def IndexSpace.linear (U : Nat) : IndexSpace := ⟨[0], [U], rfl⟩

@[simp] theorem IndexSpace.linear_rank (U : Nat) : (linear U).rank = 1 := rfl

@[simp] theorem IndexSpace.linear_size (U : Nat) : (linear U).size = U := by
  unfold IndexSpace.size linear rank
  simp [List.prod]

/-- Indices of a linear space `[0, U)` are `[k]` with `k < U`. -/
theorem IndexSpace.linear_isIndex {U k : Nat} : (linear U).IsIndex [k] ↔ k < U := by
  rw [(linear U).isIndex_iff [k]]
  simp [linear, rank, IsRankIndex]
/-- A two-dimensional space `[0,3) × [0,2)` has size 6 and indices `[i,j]` with
`i < 3`, `j < 2` (example check for [mdspan.overview]/1, /3). -/
def space32 : IndexSpace := ⟨[0, 0], [3, 2], rfl⟩

#guard space32.rank = 2
#guard space32.size = 6
#guard space32.isIndex [2, 1] = true
#guard space32.isIndex [3, 0] = false
#guard space32.isIndex [1] = false
#guard (⟨[], [], rfl⟩ : IndexSpace).size = 1

/-! ## Abstract C++ types and type-trait oracles -/

/-- The library clauses of this unit talk about types that are not modelled in
`CppStd.Core` (iterator types, ranges, `std::array`, `std::span`
specializations, integer-class types). They are elements of an abstract type
universe `Ty`; every type trait the draft consults is an oracle on it. -/
structure Lang (Ty : Type) where
  /-- `remove_reference_t<iter_reference_t<It>>` ([iterator.concepts]). -/
  iterReference : Ty → QualType
  /-- `It` satisfies `contiguous_iterator` ([iterator.concept.contiguous]). -/
  satisfiesContiguousIterator : Ty → Bool
  /-- `It` models `contiguous_iterator`. -/
  modelsContiguousIterator : Ty → Bool
  /-- `End` satisfies `sized_sentinel_for<It>` ([iterator.concepts.sizedsentinel]). -/
  satisfiesSizedSentinelFor : Ty → Ty → Bool
  /-- `End` models `sized_sentinel_for<It>`. -/
  modelsSizedSentinelFor : Ty → Ty → Bool
  /-- `is_convertible_v<End, size_t>` ([conv.integral]). -/
  convertibleToSizeT : Ty → Bool
  /-- `remove_reference_t<ranges::range_reference_t<R>>` ([range.range]. -/
  rangeReference : Ty → QualType
  /-- `R` satisfies `ranges::contiguous_range`, `sized_range`, `borrowed_range`. -/
  satisfiesContiguousRange : Ty → Bool
  satisfiesSizedRange : Ty → Bool
  satisfiesBorrowedRange : Ty → Bool
  /-- `R` models `ranges::contiguous_range`, `sized_range`, `borrowed_range`. -/
  modelsContiguousRange : Ty → Bool
  modelsSizedRange : Ty → Bool
  modelsBorrowedRange : Ty → Bool
  /-- `remove_cvref_t<R>` is a specialization of `span` / of `array`. -/
  removeCvrefIsSpan : Ty → Bool
  removeCvrefIsArray : Ty → Bool
  /-- `is_array_v<remove_cvref_t<R>>` ([meta.trans.arr]). -/
  isArray : Ty → Bool
  /-- `decltype(T::value)` for an exposition-only `integral-constant-like`
  candidate. -/
  valueType : Ty → QualType
  /-- `constexpr-wrapper-like<T>` ([span.syn]/1, exposition-only). -/
  constexprWrapperLike : Ty → Bool
  /-- `T::value` as a `size_t`. -/
  staticValue : Ty → Nat
  /-- `is_convertible_v<Integrals, size_t>`, used by deduction guides. -/
  convertibleToSizeTFrom : Ty → Bool
  /-- `It` meets the Cpp17RandomAccessIterator requirements ([random.access.iterators]). -/
  modelsRandomAccessIterator : Ty → Bool
  /-- `It` meets the constexpr iterator requirements ([iterator.requirements.general]). -/
  isConstexprIterator : Ty → Bool
  /-- Whether a class type is abstract ([class.abstract]). -/
  isAbstract : EntityId → Bool
  /-- `sizeof(T)` for an object type ([expr.sizeof]); a positive number of bytes. -/
  sizeof : QualType → Nat
  sizeof_pos : ∀ q, 0 < sizeof q
  /-- `is_constructible_v<extents_type, OtherExtents>` for two `extents`
  specializations, identified by their static extent lists and index types. -/
  extentsConstructible : IndexType → List Nat → IndexType → List Nat → Bool
  /-- `is_convertible_v<OtherExtents, extents_type>` (implicit conversion
  between `extents` specializations). -/
  extentsConvertible : IndexType → List Nat → IndexType → List Nat → Bool

/-- [span.syn]/1: `integral-constant-like<T>` holds if `decltype(T::value)` is
an integral type other than `bool` and `T` is `constexpr-wrapper-like`. -/
def Lang.integralConstantLike (L : Lang Ty) (T : Ty) : Bool :=
  (L.valueType T).ty.isIntegral && !((L.valueType T).ty = CppType.fundamental .bool) && L.constexprWrapperLike T

/-- `maybe-static-ext<T>` ([span.syn]/1): `T::value` for an
`integral-constant-like` type, otherwise `dynamic_extent`. -/
def Lang.maybeStaticExt (L : Lang Ty) (T : Ty) : Nat :=
  if L.integralConstantLike T then L.staticValue T else dynamicExtent

/-- [span.overview]/5: `ElementType` is a complete object type that is not an
abstract class type. -/
def Lang.validElementType (L : Lang Ty) (ET : QualType) : Prop :=
  ET.ty.isObjectType ∧ (match ET.ty with
    | .class_ id => !L.isAbstract id
    | _ => True)

instance (L : Lang Ty) (ET : QualType) : Decidable (L.validElementType ET) := by
  unfold Lang.validElementType
  split <;> infer_instance

/-! ## Memory and pointers -/

/-- A pointer value: an address in a flat byte-addressed store, or `nullptr`.
The address is the index of the first element of the pointed-to object
sequence ([basic.compound]/3 "points to"). -/
abbrev Addr : Type := Option Nat

instance : Inhabited Addr := ⟨none⟩
instance : DecidableEq Addr := fun a b => inferInstanceAs (Decidable (a = b))

/-- `nullptr`. -/
def nullAddr : Addr := none

/-- Pointer arithmetic `p + n` ([expr.add]); on `nullptr` the result is
`nullptr` (the draft gives such arithmetic no defined meaning). -/
def Addr.add (p : Addr) (n : Nat) : Addr := p.map (· + n)

/-- `p - q` ([expr.add]) when both are non-null; 0 otherwise. -/
def Addr.sub (p q : Addr) : Nat := (p.getD 0) - (q.getD 0)

/-- Difference of two non-null pointers, as an integer offset. -/
def Addr.offset (p q : Addr) : Int := (p.getD 0) - (q.getD 0)

/-- The object sequence a span views: a partial map from element addresses to
element values. -/
structure Mem (α : Type) where
  read : Nat → Option α


/-- `*p` for a non-null pointer into the memory. -/
def Mem.deref (m : Mem α) (p : Addr) : Option α := p.bind m.read

/-- `*(p + k)`. -/
def Mem.derefAdd (m : Mem α) (p : Addr) (k : Nat) : Option α := m.deref (p.add k)

/-- `ranges::data`-style validity: `[p, p + n)` is a valid range of elements of
`α` ([term.valid.range], modeled as readability of every element). -/
def Mem.ValidRange (m : Mem α) (p : Addr) (n : Nat) : Prop :=
  p.isSome ∧ ∀ k, k < n → (m.derefAdd p k).isSome

/-! ## Exceptions -/

/-- The exceptions the draft names in this unit. -/
inductive Exception where
  /-- `std::out_of_range` ([out.of.range]). -/
  | outOfRange
  deriving Repr, DecidableEq, Inhabited

/-- The source of an exception propagated by a span operation. -/
inductive ThrowSource where
  /-- `last - first`. -/
  | lastMinusFirst
  /-- `ranges::data(r)`. -/
  | rangesData
  /-- `ranges::size(r)`. -/
  | rangesSize
  deriving Repr, DecidableEq, Inhabited

/-- Exception specification of an operation ([except.spec]): throws nothing, or
propagates whatever the given expression throws. -/
inductive Throws where
  /-- "Throws: Nothing." -/
  | nothing
  /-- "Throws: When and what `e` throws." -/
  | propagates (src : ThrowSource)
  deriving Repr, DecidableEq, Inhabited

/-! ## Span representation -/

/-- The abstract state of a `span`: the exposition-only members `data_` and
`size_` ([span.overview]/2). -/
structure SpanRep where
  /-- `data_`: pointer to the first element, `nullptr` for an empty span. -/
  data : Addr := nullAddr
  /-- `size_`. -/
  size : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A span over the memory `m` is a valid view if every element is readable. -/
def SpanRep.ValidIn (m : Mem α) (s : SpanRep) : Prop := m.ValidRange s.data s.size

/-- The span `R(p, n)` used in the draft's "Effects: Equivalent to" clauses. -/
def SpanRep.make (p : Addr) (n : Nat) : SpanRep := ⟨p, n⟩

/-- `template-argument-equivalent` ([temp.type]) for spans ([span.overview]/4):
equal sizes and equal `data()` pointers. -/
def SpanRep.TAEq (s₁ s₂ : SpanRep) : Prop := s₁.size = s₂.size ∧ s₁.data = s₂.data

/-- Any operation that invalidates a pointer in `[data, data + size)` invalidates
pointers, iterators and references to elements of the span ([span.overview]/6):
modeled as a relation between the memory before and after the operation. -/
def SpanRep.InvalidatedBy (m m' : Mem α) (s : SpanRep) : Prop :=
  ∃ k, k < s.size ∧ (m.derefAdd s.data k).isSome ∧ (m'.derefAdd s.data k).isNone

/-- The effect of invalidation: the span no longer denotes readable elements. -/
theorem SpanRep.invalidated_not_valid {m m' : Mem α} {s : SpanRep}
    (h : s.InvalidatedBy m m') : ¬ s.ValidIn m' := by
  obtain ⟨k, hk, _, hnone⟩ := h
  intro v
  unfold ValidIn Mem.ValidRange at v
  have hsome := v.2 k hk
  unfold Mem.derefAdd Mem.deref at hsome hnone
  simp only [Option.isNone_iff_eq_none, Option.isSome_iff_exists] at hnone hsome
  obtain ⟨v, hv⟩ := hsome
  rw [hnone] at hv
  cases hv


end CppStd.Containers.Part10
