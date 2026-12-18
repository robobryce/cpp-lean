import CppStd.Numerics.Part08.Basic

/-!
# [simd.flags]: Load and store flags

`flags<Flags...>` is a type-level bit-flag: its template parameter pack is a
set of flag types. The class has no state beyond its type, so a `flags` object
is modelled by the set of its flag types (a Boolean predicate on `Flag`), and
`operator|` by the union of the two sets.
-/

namespace CppStd.Numerics.Part08

/-- [simd.expos]: the three load/store flag types `convert-flag`,
`aligned-flag` and `overaligned-flag<N>`. -/
inductive Flag where
  /-- `convert-flag`: the load/store may convert element values. -/
  | convert
  /-- `aligned-flag`: storage is aligned by `alignment_v<V, value_type>`. -/
  | aligned
  /-- `overaligned-flag<N>`: storage is aligned by `N`. -/
  | overaligned (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [bit.pow.two] (local minimal definition): `std::has_single_bit(n)` holds
iff `n` is a power of two. The search range suffices because `k < 2 ^ k`. -/
def hasSingleBit (n : Nat) : Bool := (List.range (n + 1)).any (fun k => 2 ^ k == n)

theorem hasSingleBit_iff (n : Nat) : hasSingleBit n = true ↔ ∃ k, n = 2 ^ k := by
  simp only [hasSingleBit, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, hk.symm⟩
    rw [hk]
    simp only [List.mem_range]
    exact Nat.lt_succ_of_lt (Nat.lt_two_pow_self (n := k))

theorem hasSingleBit_two_pow (k : Nat) : hasSingleBit (2 ^ k) = true :=
  (hasSingleBit_iff _).2 ⟨k, rfl⟩

/-! ## [simd.flags.overview]: class template `flags` -/

/-- [simd.flags.overview]: the class template `flags<Flags...>`. An object of
the class carries no state beyond the set of its flag types, modelled as a
Boolean predicate. The constraint of [simd.flags.overview]/2 (every type in
the pack is one of `convert-flag`, `aligned-flag` or `overaligned-flag<N>`)
holds by construction: `Flag` has exactly these constructors. -/
structure Flags where
  /-- The types in the template parameter pack `Flags...`. -/
  types : Flag → Bool

/-- [simd.flags.overview]: two `flags` objects with the same types are equal. -/
theorem Flags.ext_iff {a b : Flags} : a = b ↔ ∀ x, a.types x = b.types x := by
  constructor
  · intro h x; rw [h]
  · intro h
    cases a; cases b
    exact congrArg _ (funext h)

instance : Inhabited Flags := ⟨⟨fun _ => false⟩⟩

/-- [simd.flags.overview]/1 (note): "the class template `flags` acts like an
integer bit-flag for types": one `flags` type is contained in another when
its pack is a subset of the other's. -/
instance : LE Flags := ⟨fun a b => ∀ x, a.types x = true → b.types x = true⟩

theorem Flags.le_iff (a b : Flags) : a ≤ b ↔ ∀ x, a.types x = true → b.types x = true := Iff.rfl

/-- [simd.syn]: `flag_default` is `flags<>`. -/
def flagDefault : Flags := ⟨fun _ => false⟩

/-- [simd.syn]: `flag_convert` is `flags<convert-flag>`. -/
def flagConvert : Flags := ⟨fun x => x == .convert⟩

/-- [simd.syn]: `flag_aligned` is `flags<aligned-flag>`. -/
def flagAligned : Flags := ⟨fun x => x == .aligned⟩

/-- [simd.syn]: `flag_overaligned<N>` is `flags<overaligned-flag<N>>`; the
declaration is constrained by `has_single_bit(N)`, so it exists only for
powers of two. -/
def flagOveraligned? (n : Nat) : Option Flags :=
  if hasSingleBit n then some ⟨fun x => x == .overaligned n⟩ else none

theorem flagOveraligned?_isSome_iff (n : Nat) : (flagOveraligned? n).isSome ↔ hasSingleBit n := by
  simp [flagOveraligned?]

/-- The packs of the synopsis constants. -/
@[simp] theorem flagDefault_types (x : Flag) : flagDefault.types x = false := rfl
@[simp] theorem flagConvert_types (x : Flag) : flagConvert.types x = (x == .convert) := rfl
@[simp] theorem flagAligned_types (x : Flag) : flagAligned.types x = (x == .aligned) := rfl

/-! ## [simd.flags.oper]: `flags` operators -/

/-- [simd.flags.oper]/1: the specification of `operator|(a, b)`: the result
is a default-initialized `flags<Flags2...>` object where every type of
`Flags2` is in `Flags` or in `Other`, and every type of `Flags` and `Other`
is in `Flags2`. -/
structure Flags.OrSpec (a b r : Flags) : Prop where
  /-- Every type of `Flags` is in `Flags2`. -/
  left : ∀ x, a.types x = true → r.types x = true
  /-- Every type of `Other` is in `Flags2`. -/
  right : ∀ x, b.types x = true → r.types x = true
  /-- Every type of `Flags2` is in `Flags` or in `Other`. -/
  sub : ∀ x, r.types x = true → a.types x = true ∨ b.types x = true

/-- [simd.flags.oper]/1: `operator|`. It is `consteval`, so it is a
compile-time function on the two packs; the result is their union. -/
def Flags.or (a b : Flags) : Flags := ⟨fun x => a.types x || b.types x⟩

/-- The union satisfies the specification of `operator|`. -/
theorem Flags.or_spec (a b : Flags) : Flags.OrSpec a b (a.or b) :=
  ⟨fun x hx => by simp [Flags.or, hx], fun x hx => by simp [Flags.or, hx],
   fun x hx => by simpa [Flags.or] using Bool.or_eq_true_iff.mp hx⟩

/-- [simd.flags.oper]/1: any two results satisfying the specification are
equal, so the result of `operator|` is determined. -/
theorem Flags.OrSpec.eq {a b r₁ r₂ : Flags} (h₁ : Flags.OrSpec a b r₁)
    (h₂ : Flags.OrSpec a b r₂) : r₁ = r₂ := by
  refine Flags.ext_iff.mpr fun x => ?_
  cases hx : r₁.types x with
  | false =>
    cases hy : r₂.types x with
    | true =>
      rcases h₂.sub x hy with h | h
      · have := h₁.left x h; rw [hx] at this; simp at this
      · have := h₁.right x h; rw [hx] at this; simp at this
    | false => rfl
  | true =>
    cases hy : r₂.types x with
    | true => rfl
    | false =>
      rcases h₁.sub x hx with h | h
      · have := h₂.left x h; rw [hy] at this; simp at this
      · have := h₂.right x h; rw [hy] at this; simp at this

/-- [simd.flags.overview]/1 (note): under the subset order, `operator|` is
the least upper bound: the result contains both operands, and any `flags` type
containing both operands contains the result. -/
theorem Flags.le_or_left (a b : Flags) : a ≤ a.or b := fun x hx => (Flags.or_spec a b).left x hx

theorem Flags.le_or_right (a b : Flags) : b ≤ a.or b := fun x hx => (Flags.or_spec a b).right x hx

theorem Flags.or_le {a b r : Flags} (h₁ : a ≤ r) (h₂ : b ≤ r) : a.or b ≤ r := fun x hx => by
  rcases (Flags.or_spec a b).sub x hx with h | h
  · exact h₁ x h
  · exact h₂ x h

/-- [simd.flags.oper]/1 (Remarks): if `Flags` and `Other` contain two
different specializations `overaligned-flag<N1>` and `overaligned-flag<N2>`,
`Flags2` need not contain `overaligned-flag<min(N1, N2)>`: the union keeps
both, and no result of `operator|` can be forced to merge them, since every
permitted `Flags2` contains both. -/
theorem flagOveraligned?_types (n : Nat) :
    ((flagOveraligned? n).getD flagDefault).types (.overaligned n) = hasSingleBit n := by
  simp only [flagOveraligned?]
  cases h : hasSingleBit n with
  | true => simp
  | false => simp

theorem flagOveraligned?_types_other (n₁ n₂ : Nat) (h : n₁ ≠ n₂) :
    ((flagOveraligned? n₂).getD flagDefault).types (.overaligned n₁) = false := by
  simp only [flagOveraligned?]
  cases hasSingleBit n₂ <;> simp [h]

theorem Flags.or_overaligned (n₁ n₂ : Nat) (h : n₁ ≠ n₂) :
    (((flagOveraligned? n₁).getD flagDefault).or ((flagOveraligned? n₂).getD flagDefault)).types
      (.overaligned n₁) = hasSingleBit n₁ ∧
    (((flagOveraligned? n₁).getD flagDefault).or ((flagOveraligned? n₂).getD flagDefault)).types
      (.overaligned n₂) = hasSingleBit n₂ := by
  simp only [Flags.or, flagOveraligned?_types, flagOveraligned?_types_other n₁ n₂ h,
    flagOveraligned?_types_other n₂ n₁ (fun e => h e.symm)]
  cases hasSingleBit n₁ <;> cases hasSingleBit n₂ <;> simp

/-- `flags` acts like a bit-flag: `operator|` is commutative, associative and
has `flag_default` as identity. -/
theorem Flags.or_comm (a b : Flags) : a.or b = b.or a := by
  apply Flags.ext_iff.mpr
  intro x; simp [Flags.or, Bool.or_comm]

theorem Flags.or_assoc (a b c : Flags) : (a.or b).or c = a.or (b.or c) := by
  apply Flags.ext_iff.mpr
  intro x; simp [Flags.or, Bool.or_assoc]

theorem Flags.or_default (a : Flags) : a.or flagDefault = a := by
  apply Flags.ext_iff.mpr
  intro x; simp [Flags.or]

/-- `flag_default` is the unique object whose pack is empty. -/
theorem eq_flagDefault_of_types {f : Flags} (h : ∀ x, f.types x = false) : f = flagDefault :=
  Flags.ext_iff.2 (fun x => by simp [h x, flagDefault])

/-- Every `flags` object is a superset of `flag_default`. -/
theorem flagDefault_le (f : Flags) : flagDefault ≤ f := fun x h => absurd h (by simp)

-- `flag_aligned | flag_overaligned<16>` has the types of both and nothing else.
#guard (flagAligned.or ((flagOveraligned? 16).getD flagDefault)).types .aligned
#guard (flagAligned.or ((flagOveraligned? 16).getD flagDefault)).types (.overaligned 16)
#guard !((flagAligned.or ((flagOveraligned? 16).getD flagDefault)).types .convert)
#guard hasSingleBit 16
#guard !hasSingleBit 12
#guard !hasSingleBit 0
#guard (flagOveraligned? 12).isNone
#guard (flagConvert.or flagAligned).types .convert
#guard (flagConvert.or flagAligned).types .aligned

end CppStd.Numerics.Part08
