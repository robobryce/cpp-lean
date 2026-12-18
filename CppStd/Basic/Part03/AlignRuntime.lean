/-
  Copyright (c) 2026 The C++ Standard Draft Formalization Contributors

  SPDX-License-Identifier: MIT OR Apache-2.0 WITH LLVM-exception

  Unit basic-03: the note of [basic.align]/7 — the runtime pointer alignment
  function ([ptr.align]) and the alignment-specifier ([dcl.align]) — and
  their relation to the alignment model.
-/

import CppStd.Core
import CppStd.Basic.Part03.Memory
import CppStd.Basic.Part03.Object
import CppStd.Basic.Part03.Align

/-!
# Aligning storage explicitly and within a buffer ([basic.align]/7)

The note of [basic.align]/7 records two tools that make storage aligned:

* the runtime pointer alignment function `std::align` ([ptr.align]) obtains an
  aligned pointer within a buffer; it is modeled here as the executable
  function `alignInBuffer`, with the specification of [ptr.align] proved
  about it;
* an alignment-specifier `alignas(...)` ([dcl.align]) aligns storage
  explicitly; the alignment it requests is `effectiveAlignment`, the rule
  of [dcl.align]/5 that it may not be weaker than the natural alignment is
  `AlignasNotWeaker`, and a buffer aligned by it also satisfies the natural
  alignment requirement of the type, so the object is not created in
  misaligned storage ([basic.align]/1).
-/

namespace CppStd.Basic.Part03

/-! ## The runtime pointer alignment function [ptr.align] -/

/-- The first address at or after `a` that is aligned by `n`: `a` itself if
it is aligned, otherwise the next multiple of `n`. -/
def alignUp (a n : Nat) : Nat := if a % n = 0 then a else a + (n - a % n)

theorem alignUp_of_aligned {a n : Nat} (h : a % n = 0) : alignUp a n = a := by
  simp [alignUp, h]

theorem alignUp_aligned (a n : Nat) (hn : 0 < n) : alignUp a n % n = 0 := by
  by_cases h : a % n = 0
  · simp [alignUp, h]
  · have hlt : a % n < n := Nat.mod_lt a hn
    have hdiv := Nat.div_add_mod a n
    have hmul : n * (a / n + 1) = n * (a / n) + n := by rw [Nat.mul_add, Nat.mul_one]
    simp only [alignUp, h, ↓reduceIte]
    rw [show a + (n - a % n) = n * (a / n + 1) by omega]
    exact Nat.mul_mod_right n (a / n + 1)

theorem alignUp_ge (a n : Nat) (hn : 0 < n) : a ≤ alignUp a n := by
  by_cases h : a % n = 0
  · simp [alignUp, h]
  · have hlt : a % n < n := Nat.mod_lt a hn
    simp only [alignUp, h, ↓reduceIte]
    omega

/-- `alignUp a n` is the *first* address at or after `a` aligned by `n`. -/
theorem alignUp_first (a b n : Nat) (hn : 0 < n) (hab : a ≤ b) (hb : b % n = 0) :
    alignUp a n ≤ b := by
  by_cases h : a % n = 0
  · simp [alignUp, h, hab]
  · have hlt : a % n < n := Nat.mod_lt a hn
    have hr : 0 < a % n := Nat.pos_of_ne_zero h
    have hdiv := Nat.div_add_mod a n
    have hsub : n * (a / n) = a - a % n := by omega
    have hdvd : n ∣ b - n * (a / n) := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hb) (Nat.dvd_mul_right n (a / n))
    have hpos : 0 < b - n * (a / n) := by omega
    have hle : n ≤ b - n * (a / n) := Nat.le_of_dvd hpos hdvd
    simp only [alignUp, h, ↓reduceIte]
    omega

/-- The runtime pointer alignment function `std::align(alignment, size, ptr,
space)` ([ptr.align]) on a buffer starting at address `ptr` that represents
contiguous storage of `space` bytes. If `size` bytes aligned by `alignment`
fit into the buffer, the result is the first possible address of such storage
and the space remaining after it; otherwise nothing is done and a null
pointer is returned (`none`). -/
def alignInBuffer (alignment size ptr space : Nat) : Option (Nat × Nat) :=
  let a := alignUp ptr alignment
  if a + size ≤ ptr + space then some (a, ptr + space - a) else none

theorem alignInBuffer_eq_alignUp (alignment size ptr space : Nat) :
    (alignInBuffer alignment size ptr space).map Prod.fst = (if alignUp ptr alignment + size ≤ ptr + space then some (alignUp ptr alignment) else none) := by
  simp [alignInBuffer]

namespace AlignResult

/-- Properties the result of `std::align` has when it is non-null
([ptr.align]/2–3): `ptr` is updated to represent the first possible address
of the storage, and `space` is decreased by the number of bytes used for
alignment. -/
structure Spec (alignment size ptr space p' s' : Nat) : Prop where
  /-- The adjusted pointer is aligned by `alignment`. -/
  aligned : p' % alignment = 0
  /-- The adjusted pointer is within the buffer. -/
  within : ptr ≤ p'
  /-- The `size` bytes fit into the buffer at the adjusted pointer. -/
  fits : p' + size ≤ ptr + space
  /-- The adjusted pointer is the first possible address. -/
  first : ∀ b, ptr ≤ b → b % alignment = 0 → b + size ≤ ptr + space → p' ≤ b
  /-- The space is decreased by the number of bytes used for alignment. -/
  space_decreased : s' = space - (p' - ptr)
  /-- The end of the buffer is unchanged, so the function can be called
  repeatedly on the same buffer ([ptr.align]/4 note). -/
  sameEnd : p' + s' = ptr + space

end AlignResult

/-- The specification of `std::align` holds of every non-null result. -/
theorem alignInBuffer_spec (alignment size ptr space : Nat) (hn : 0 < alignment)
    {p' s' : Nat} (h : alignInBuffer alignment size ptr space = some (p', s')) :
    AlignResult.Spec alignment size ptr space p' s' := by
  have hw := alignUp_ge ptr alignment hn
  simp only [alignInBuffer] at h
  split at h
  · next hle =>
    have := Option.some.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    exact ⟨alignUp_aligned ptr alignment hn, hw, hle,
      fun b hb1 hb2 hb3 => alignUp_first ptr b alignment hn hb1 hb2, by omega, by omega⟩
  · exact absurd h (by simp)

/-- The region of `size` bytes at the adjusted pointer fits in the buffer. -/
theorem alignInBuffer_fits (alignment size ptr space : Nat) (hn : 0 < alignment)
    {p' s' : Nat} (h : alignInBuffer alignment size ptr space = some (p', s')) :
    ({ start := p', len := size } : Region).Fits { start := ptr, len := space } := by
  have := alignInBuffer_spec alignment size ptr space hn h
  exact ⟨this.within, this.fits⟩

/-- The note of [basic.align]/7: the aligned pointer obtained by the runtime
pointer alignment function within a buffer `buf` addresses storage that
meets the alignment requirement of `t`, so an object of type `t` created
there, filling the `size` bytes requested, is not created in misaligned
storage ([basic.align]/1). -/
theorem not_misaligned_of_alignInBuffer (A : AlignmentModel I) (t : ObjectType) (o : Object)
    (buf : Region) {p' s' : Nat}
    (h : alignInBuffer (A.alignof t) o.storage.len buf.start buf.len = some (p', s'))
    (hty : o.ty = t.val) (hstart : o.storage.start = p') :
    ¬ CreatedInMisalignedStorage A o := by
  intro hmis
  have hs := (alignInBuffer_spec _ _ _ _ ((A.valid_powerOfTwo _ (A.alignof_valid t)).positive) h).aligned
  rw [← hstart] at hs
  have hm : SatisfiesAlignment o.storage.start (A.alignOfCppType o.ty) := by
    rw [hty, AlignmentModel.alignOfCppType_of_isObjectType A t.val t.2]
    exact hs
  exact hmis.2 hm

/-- A null result means that the requested aligned buffer does not fit into
the available space ([ptr.align]/3). -/
theorem alignInBuffer_of_not_fits (alignment size ptr space : Nat) (_hn : 0 < alignment)
    (h : ¬ alignUp ptr alignment + size ≤ ptr + space) :
    alignInBuffer alignment size ptr space = none := by
  simp [alignInBuffer, h]

/-- `std::align` returns a null pointer iff no address in the buffer is both
aligned by `alignment` and followed by `size` bytes within the buffer
([ptr.align]/2–3). -/
theorem alignInBuffer_eq_none_iff (alignment size ptr space : Nat) (hn : 0 < alignment) :
    alignInBuffer alignment size ptr space = none ↔
      ∀ b, ptr ≤ b → b % alignment = 0 → ¬ b + size ≤ ptr + space := by
  constructor
  · intro hnone b hb1 hb2 hb3
    have hup := alignUp_first ptr b alignment hn hb1 hb2
    rw [alignInBuffer] at hnone
    by_cases hle : alignUp ptr alignment + size ≤ ptr + space
    · rw [if_pos hle] at hnone
      exact absurd hnone (by simp)
    · exact hle (Nat.le_trans (Nat.add_le_add hup (Nat.le_refl size)) hb3)
  · intro h
    have hne : ¬ alignUp ptr alignment + size ≤ ptr + space :=
      h _ (alignUp_ge ptr alignment hn) (alignUp_aligned ptr alignment hn)
    exact alignInBuffer_of_not_fits alignment size ptr space hn hne

/-- Repeated calls on the same buffer: the end of the buffer is unchanged by a
non-null result ([ptr.align]/4 note). -/
theorem alignInBuffer_sameEnd (alignment size ptr space : Nat) (hn : 0 < alignment)
    {p' s' : Nat} (h : alignInBuffer alignment size ptr space = some (p', s')) :
    p' + s' = ptr + space :=
  (alignInBuffer_spec alignment size ptr space hn h).sameEnd

/-- A second alignment performed on the adjusted pointer and remaining space
yields an address that lies in the original buffer. -/
theorem alignInBuffer_repeated (al₁ al₂ size₁ size₂ ptr space : Nat)
    (h₁ : 0 < al₁) (h₂ : 0 < al₂) {p₁ s₁ p₂ s₂ : Nat}
    (h : alignInBuffer al₁ size₁ ptr space = some (p₁, s₁))
    (h' : alignInBuffer al₂ size₂ p₁ s₁ = some (p₂, s₂)) :
    ptr ≤ p₂ ∧ p₂ + size₂ ≤ ptr + space ∧ p₂ % al₂ = 0 := by
  have e1 := alignInBuffer_sameEnd al₁ size₁ ptr space h₁ h
  have sp := alignInBuffer_spec al₂ size₂ p₁ s₁ h₂ h'
  have hw := alignInBuffer_spec al₁ size₁ ptr space h₁ h
  have hw1 := hw.within
  have sp2 := sp.within
  have sp3 := sp.fits
  exact ⟨Nat.le_trans hw1 sp2, by omega, sp.aligned⟩

-- A buffer of 32 bytes at address 100: an 8-byte object aligned by 16 fits
-- at address 112 with 20 bytes left (12 bytes used for alignment).
#guard alignInBuffer 16 8 100 32 = some (112, 20)
#guard alignInBuffer 16 24 100 32 = none
#guard alignInBuffer 64 8 100 32 = none
-- An already aligned pointer is not moved.
#guard alignInBuffer 8 8 104 16 = some (104, 16)
-- Repeating on the adjusted buffer: the first possible address is unchanged
-- for the same alignment.
#guard alignInBuffer 16 4 112 20 = some (112, 20)

/-! ## Aligning storage explicitly with an alignment-specifier [dcl.align] -/

/-- The strictest nonzero alignment specified by the alignment-specifiers of a
declaration ([dcl.align]/4), or `none` if every specifier is zero or there
is no specifier. -/
def strictestSpecified : List Nat → Option Nat
  | [] => none
  | n :: specs =>
      match strictestSpecified specs with
      | none => if n = 0 then none else some n
      | some m => some (max (if n = 0 then 0 else n) m)

/-- The alignment requirement of an entity is the strictest nonzero alignment
specified by its alignment-specifiers, if any; otherwise the specifiers have
no effect and the natural alignment requirement applies ([dcl.align]/4). -/
def effectiveAlignment (natural : Nat) (specs : List Nat) : Nat :=
  match strictestSpecified specs with
  | none => natural
  | some m => max m natural

/-- [dcl.align]/5: the combined effect of all alignment-specifiers in a
declaration shall not specify an alignment that is less strict than the
alignment that would be required for the entity being declared if all
alignment-specifiers appertaining to that entity were omitted. -/
def AlignasNotWeaker (natural : Nat) (specs : List Nat) : Prop :=
  ∀ n ∈ specs, n ≠ 0 → natural ≤ n

/-- Decidable form of `AlignasNotWeaker`. -/
def alignasNotWeakerB (natural : Nat) (specs : List Nat) : Bool :=
  specs.all (fun n => n == 0 || natural <= n)

theorem alignasNotWeakerB_iff (natural : Nat) (specs : List Nat) :
    alignasNotWeakerB natural specs = true ↔ AlignasNotWeaker natural specs := by
  constructor
  · intro h n hn h0
    have hb : (n == 0 || decide (natural ≤ n)) = true := List.all_eq_true.1 h n hn
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    rcases hb with h1 | h2
    · exact (h0 h1).elim
    · exact h2
  · intro h
    refine List.all_eq_true.2 (fun n hn => ?_)
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, h0, false_or]
      exact h n hn h0

theorem alignasNotWeakerB_false_iff (natural : Nat) (specs : List Nat) :
    alignasNotWeakerB natural specs = false ↔ ∃ n ∈ specs, n ≠ 0 ∧ n < natural := by
  constructor
  · intro h
    refine Classical.byContradiction (fun hcon => ?_)
    have ha : AlignasNotWeaker natural specs :=
      fun n hn h0 => Nat.le_of_not_lt (fun hlt => hcon ⟨n, hn, h0, hlt⟩)
    rw [(alignasNotWeakerB_iff natural specs).2 ha] at h
    exact Bool.noConfusion h
  · rintro ⟨n, hn, h0, hlt⟩
    cases hxb : alignasNotWeakerB natural specs with
    | true =>
      have ha := (alignasNotWeakerB_iff natural specs).1 hxb
      exact absurd (ha n hn h0) (Nat.not_le_of_lt hlt)
    | false => rfl

/-- A nonzero alignment that `strictestSpecified` returns is one of the
specified alignments. -/
theorem strictestSpecified_mem : ∀ {specs : List Nat} {m : Nat},
    strictestSpecified specs = some m → m ∈ specs ∧ m ≠ 0 := by
  intro specs
  induction specs with
  | nil => intro m he; simp [strictestSpecified] at he
  | cons n specs ih =>
      intro m he
      cases hs : strictestSpecified specs with
      | none =>
          rw [strictestSpecified, hs] at he
          by_cases h0 : n = 0
          · simp only [h0, ↓reduceIte] at he
            exact absurd he (by simp)
          · simp only [h0, ↓reduceIte] at he
            have hn' : n = m := Option.some.inj he
            subst hn'
            exact ⟨List.mem_cons_self .., h0⟩
      | some m' =>
          have hm := ih hs
          rw [strictestSpecified, hs] at he
          have hmax : max (if n = 0 then 0 else n) m' = m := Option.some.inj he
          rw [← hmax]
          by_cases hn : n = 0
          · simp only [if_pos hn]
            exact ⟨List.mem_cons_of_mem _ hm.1, hm.2⟩
          · simp only [if_neg hn]
            rcases Nat.le_total n m' with hle | hle
            · rw [Nat.max_eq_right hle]
              exact ⟨List.mem_cons_of_mem _ hm.1, hm.2⟩
            · rw [Nat.max_eq_left hle]
              exact ⟨List.mem_cons_self .., hn⟩

theorem strictestSpecified_cons (n : Nat) (specs : List Nat) :
    strictestSpecified (n :: specs) =
      match strictestSpecified specs with
      | none => if n = 0 then none else some n
      | some m => some (max (if n = 0 then 0 else n) m) := rfl

theorem effectiveAlignment_cons (natural n : Nat) (specs : List Nat) :
    effectiveAlignment natural (n :: specs) =
      match strictestSpecified specs with
      | none => if n = 0 then natural else max n natural
      | some m => max (max (if n = 0 then 0 else n) m) natural := by
  cases hs : strictestSpecified specs with
  | none =>
    simp only [effectiveAlignment, strictestSpecified_cons, hs]
    by_cases h0 : n = 0 <;> simp only [h0, ↓reduceIte]
  | some m =>
    simp only [effectiveAlignment, strictestSpecified_cons, hs]

/-- The effective alignment is at least the natural one whenever the rule of
[dcl.align]/5 holds. -/
theorem le_effectiveAlignment (natural : Nat) (specs : List Nat) (h : AlignasNotWeaker natural specs) :
    natural ≤ effectiveAlignment natural specs := by
  induction specs with
  | nil => exact Nat.le_refl _
  | cons n specs ih =>
      have h' : AlignasNotWeaker natural specs := fun m hm => h m (List.mem_cons_of_mem _ hm)
      rw [effectiveAlignment_cons]
      split
      · next hs =>
        by_cases h0 : n = 0
        · simp only [h0, ↓reduceIte]
          exact Nat.le_refl _
        · simp only [h0, ↓reduceIte]
          exact Nat.le_max_right n natural
      · next m hs =>
        have hm := strictestSpecified_mem hs
        by_cases h0 : n = 0
        · simp only [h0, ↓reduceIte]
          exact Nat.le_max_right (max 0 m) natural
        · simp only [h0, ↓reduceIte]
          exact Nat.le_max_right (max n m) natural

/-- If the single alignment-specifier is nonzero and weaker than the natural
alignment, it is the effective alignment's specified part and the rule of
[dcl.align]/5 is violated. -/
theorem effectiveAlignment_of_weaker (natural n : Nat) (hn0 : n ≠ 0) (hlt : n < natural) :
    effectiveAlignment natural [n] = natural ∧ ¬ AlignasNotWeaker natural [n] := by
  refine ⟨?_, fun h => Nat.not_le_of_lt hlt (h n (List.mem_cons_self ..) hn0)⟩
  rw [effectiveAlignment_cons]
  simp only [strictestSpecified, ↓reduceIte, hn0]
  exact Nat.max_eq_right (Nat.le_of_lt hlt)

/-- [dcl.align]/5 is a constraint: a declaration whose alignment-specifiers
specify an alignment less strict than the natural alignment is ill-formed. -/
def alignasConformanceB (natural : Nat) (specs : List Nat) : Conformance :=
  if alignasNotWeakerB natural specs then Conformance.wellFormed else Conformance.illFormed

theorem alignasConformanceB_of_weaker (natural : Nat) (specs : List Nat)
    (h : ∃ n ∈ specs, n ≠ 0 ∧ n < natural) :
    alignasConformanceB natural specs = Conformance.illFormed := by
  simp [alignasConformanceB, (alignasNotWeakerB_false_iff natural specs).2 h]

theorem alignasConformanceB_of_notWeaker (natural : Nat) (specs : List Nat)
    (h : AlignasNotWeaker natural specs) :
    alignasConformanceB natural specs = Conformance.wellFormed := by
  simp [alignasConformanceB, (alignasNotWeakerB_iff natural specs).2 h]

#guard alignasNotWeakerB 8 [1] = false
#guard alignasNotWeakerB 8 [8] = true
#guard alignasNotWeakerB 8 [16] = true
#guard alignasNotWeakerB 8 [0, 1] = false
#guard effectiveAlignment 8 [1] = 8
#guard effectiveAlignment 8 [16] = 16
#guard effectiveAlignment 8 [0] = 8
#guard effectiveAlignment 8 [] = 8
#guard alignasConformanceB 8 [1] = Conformance.illFormed
#guard alignasConformanceB 8 [16] = Conformance.wellFormed

/-! ## Powers of two are comparable by divisibility -/

theorem pow_two_dvd_pow_two (a b : Nat) (h : a ≤ b) : 2 ^ a ∣ 2 ^ b := by
  induction b with
  | zero =>
      have : a = 0 := Nat.le_zero.mp h
      subst this
      exact Nat.dvd_refl 1
  | succ b ih =>
      rcases Nat.lt_or_ge a (b + 1) with h1 | h1
      · have : a ≤ b := Nat.le_of_lt_succ h1
        exact Nat.dvd_trans (ih this) (Nat.dvd_mul_right (2 ^ b) 2)
      · have : a = b + 1 := Nat.le_antisymm h h1
        subst this
        exact Nat.dvd_refl _

/-- Two alignments, both powers of two, are comparable: one divides the
other. -/
theorem IsPowerOfTwo.dvd_or_dvd {m n : Nat} (hm : IsPowerOfTwo m) (hn : IsPowerOfTwo n) :
    m ∣ n ∨ n ∣ m := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hn
  rcases Nat.le_total a b with h | h
  · exact Or.inl (pow_two_dvd_pow_two a b h)
  · exact Or.inr (pow_two_dvd_pow_two b a h)

theorem powerOfTwo_max {a b : Nat} (ha : IsPowerOfTwo a) (hb : IsPowerOfTwo b) :
    IsPowerOfTwo (max a b) := by
  rcases IsPowerOfTwo.dvd_or_dvd ha hb with h | h
  · rw [Nat.max_eq_right (Nat.le_of_dvd hb.positive h)]
    exact hb
  · rw [Nat.max_eq_left (Nat.le_of_dvd ha.positive h)]
    exact ha

/-- An address that satisfies a stricter power-of-two alignment satisfies every
weaker power-of-two alignment requirement ([basic.align]/5). -/
theorem SatisfiesAlignment.of_powerOfTwo {a m n : Nat} (h : SatisfiesAlignment a m)
    (hm : IsPowerOfTwo m) (hn : IsPowerOfTwo n) (hmn : n ≤ m) : SatisfiesAlignment a n := by
  have hdvd : n ∣ m := by
    rcases IsPowerOfTwo.dvd_or_dvd hn hm with h1 | h1
    · exact h1
    · have hle : m ≤ n := Nat.le_of_dvd hn.positive h1
      have heq : m = n := Nat.le_antisymm hle hmn
      subst heq
      exact Nat.dvd_refl _
  exact h.weaker (Nat.mod_eq_zero_of_dvd hdvd)

/-- Every nonzero alignment specified by an alignment-specifier is a power of
two, as is the natural alignment ([basic.align]/4). -/
def SpecPowersOfTwo (natural : Nat) (specs : List Nat) : Prop :=
  IsPowerOfTwo natural ∧ ∀ n ∈ specs, n ≠ 0 → IsPowerOfTwo n

theorem powerOfTwo_of_strictestSpecified {natural : Nat} : ∀ {specs : List Nat} {m : Nat},
    SpecPowersOfTwo natural specs → strictestSpecified specs = some m → IsPowerOfTwo m := by
  intro specs
  induction specs with
  | nil => intro m _ he; simp [strictestSpecified] at he
  | cons n specs ih =>
      intro m h he
      have h' : SpecPowersOfTwo natural specs := ⟨h.1, fun k hk => h.2 k (List.mem_cons_of_mem _ hk)⟩
      rw [strictestSpecified] at he
      split at he
      · next hs =>
        by_cases h0 : n = 0
        · simp only [h0, ↓reduceIte] at he
          exact absurd he (by simp)
        · simp only [h0, ↓reduceIte] at he
          have hn' : n = m := Option.some.inj he
          subst hn'
          exact h.2 _ (List.mem_cons_self ..) h0
      · next m' hs =>
          have hm := ih h' hs
          have hmax : max (if n = 0 then 0 else n) m' = m := Option.some.inj he
          rw [← hmax]
          by_cases hn : n = 0
          · simp only [hn, ↓reduceIte]
            exact hm
          · simp only [hn, ↓reduceIte]
            exact powerOfTwo_max (h.2 n (List.mem_cons_self ..) hn) hm

theorem powerOfTwo_effectiveAlignment {natural : Nat} {specs : List Nat}
    (h : SpecPowersOfTwo natural specs) : IsPowerOfTwo (effectiveAlignment natural specs) := by
  induction specs with
  | nil => exact h.1
  | cons n specs ih =>
      have h' : SpecPowersOfTwo natural specs := ⟨h.1, fun k hk => h.2 k (List.mem_cons_of_mem _ hk)⟩
      rw [effectiveAlignment_cons]
      split
      · next hs =>
        by_cases h0 : n = 0
        · simp only [h0, ↓reduceIte]
          exact h.1
        · simp only [h0, ↓reduceIte]
          exact powerOfTwo_max (h.2 n (List.mem_cons_self ..) h0) h.1
      · next m hs =>
        have hm := powerOfTwo_of_strictestSpecified h' hs
        by_cases h0 : n = 0
        · simp only [h0, ↓reduceIte]
          exact powerOfTwo_max hm h.1
        · simp only [h0, ↓reduceIte]
          exact powerOfTwo_max (powerOfTwo_max (h.2 n (List.mem_cons_self ..) h0) hm) h.1

/-! ## Explicitly aligned storage and the rule of [basic.align]/1 -/

/-- Storage aligned explicitly by an alignment-specifier ([basic.align]/7,
[dcl.align]): its starting address satisfies the effective alignment of the
declaration. -/
def ExplicitlyAligned (natural : Nat) (specs : List Nat) (o : Object) : Prop :=
  SatisfiesAlignment o.storage.start (effectiveAlignment natural specs)

/-- An object declared with alignment-specifiers that obey [dcl.align]/5 is
created in storage that also meets the natural alignment requirement of its
type, because valid alignments are powers of two and the effective alignment
is a stricter one; so it is not created in misaligned storage
([basic.align]/1). -/
theorem ExplicitlyAligned.natural (A : AlignmentModel I) (t : ObjectType) (specs : List Nat)
    (h : AlignasNotWeaker (A.alignof t) specs)
    (hspec : SpecPowersOfTwo (A.alignof t) specs)
    {o : Object} (he : ExplicitlyAligned (A.alignof t) specs o) :
    SatisfiesAlignment o.storage.start (A.alignof t) :=
  SatisfiesAlignment.of_powerOfTwo he (powerOfTwo_effectiveAlignment hspec) hspec.1
    (le_effectiveAlignment _ _ h)

/-- The natural alignment of an object type and every supported request for an
alignment are valid alignments, hence powers of two. -/
theorem SpecPowersOfTwo.of_valid (A : AlignmentModel I) (S : AlignmentSupport A) (ctx : AlignmentContext)
    (t : ObjectType) (specs : List Nat) (hs : ∀ n ∈ specs, n ≠ 0 → S.supported ctx n) :
    SpecPowersOfTwo (A.alignof t) specs :=
  ⟨A.valid_powerOfTwo _ (A.alignof_valid t),
    fun n hn h0 => A.valid_powerOfTwo n (S.supported_valid ctx n (hs n hn h0))⟩

/-- Under these hypotheses an object created in explicitly aligned storage of
nonzero size is not created in misaligned storage. -/
theorem not_misaligned_of_explicitlyAligned (A : AlignmentModel I) (t : ObjectType) (specs : List Nat)
    (h : AlignasNotWeaker (A.alignof t) specs)
    (hspec : SpecPowersOfTwo (A.alignof t) specs)
    {o : Object} (hty : o.ty = t.val) (he : ExplicitlyAligned (A.alignof t) specs o) :
    ¬ CreatedInMisalignedStorage A o := by
  intro hmis
  have hn := ExplicitlyAligned.natural A t specs h hspec he
  have hm : SatisfiesAlignment o.storage.start (A.alignOfCppType o.ty) := by
    rw [hty, AlignmentModel.alignOfCppType_of_isObjectType A t.val t.2]
    exact hn
  exact hmis.2 hm


open Classical in
/-- [dcl.align]/2: an alignment-specifier whose constant expression is not an
alignment value, or is an extended alignment the implementation does not
support in the context of the declaration, makes the program ill-formed. -/
noncomputable def alignasConformance (A : AlignmentModel I) (S : AlignmentSupport A) (ctx : AlignmentContext) (n : Nat) :
    Conformance :=
  if A.valid n ∧ S.supported ctx n then Conformance.wellFormed else Conformance.illFormed

theorem alignasConformance_of_valid_supported (A : AlignmentModel I) (S : AlignmentSupport A)
    (ctx : AlignmentContext) (n : Nat) (h : A.valid n) (hs : S.supported ctx n) :
    alignasConformance A S ctx n = Conformance.wellFormed := by
  simp [alignasConformance, h, hs]

theorem alignasConformance_of_unsupported (A : AlignmentModel I) (S : AlignmentSupport A)
    (ctx : AlignmentContext) (n : Nat) (h : ¬ S.supported ctx n) :
    alignasConformance A S ctx n = Conformance.illFormed := by
  simp [alignasConformance, h]

end CppStd.Basic.Part03
