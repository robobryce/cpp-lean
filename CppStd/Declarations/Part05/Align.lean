import CppStd.Declarations.Part05.Attributes

/-!
# [dcl.align] Alignment specifier

Draft: `source/declarations.tex`, subclause [dcl.align]. Paragraph 1 (to what
an alignment-specifier may be applied) is `alignasAppliesTo` in
`CppStd.Declarations.Part05.Attributes`.
-/

namespace CppStd.Declarations.Part05

open CppStd

/-! ## Alignments ([basic.align]) -/

/-- [basic.align]/4 (owned by [basic.align]): "Every alignment value shall be
a non-negative integral power of two." -/
def isAlignmentValue (n : Nat) : Bool := n == 2 ^ n.log2

theorem isAlignmentValue_iff (n : Nat) : isAlignmentValue n = true ↔ ∃ k, n = 2 ^ k := by
  unfold isAlignmentValue
  constructor
  · intro h; exact ⟨n.log2, by simpa using h⟩
  · rintro ⟨k, rfl⟩; simp [Nat.log2_two_pow]

theorem isAlignmentValue_ne_zero {n : Nat} (h : isAlignmentValue n = true) : n ≠ 0 := by
  obtain ⟨k, rfl⟩ := (isAlignmentValue_iff n).mp h
  exact Nat.ne_of_gt (Nat.two_pow_pos k)

#guard [1, 2, 4, 8, 16, 4096].all isAlignmentValue
#guard [0, 3, 6, 12, 100].all (!isAlignmentValue ·)

/-- What [dcl.align] takes from elsewhere and from the implementation.
`T` is the type of type-ids. -/
structure AlignmentImplementation (T : Type) where
  /-- `alignof(std::max_align_t)`: the greatest fundamental alignment
  ([basic.align]/2). -/
  maxFundamental : Nat
  maxFundamental_valid : isAlignmentValue maxFundamental = true
  /-- [dcl.align]/2: whether the implementation supports an extended
  alignment "in the context of the declaration" (implementation-defined,
  [basic.align]/3). -/
  supportsExtended : Nat → Target → Bool
  /-- `alignof(type-id)` ([expr.alignof]); `none` where that expression is
  ill-formed (e.g. an incomplete type). -/
  alignof : T → Option Nat
  alignof_valid : ∀ t a, alignof t = some a → isAlignmentValue a = true

/-- [basic.align]/3: an extended alignment is one greater than
`alignof(std::max_align_t)`. -/
def AlignmentImplementation.isExtended {T : Type} (I : AlignmentImplementation T) (a : Nat) :
    Bool :=
  I.maxFundamental < a

/-- The `constant-expression` operand of `alignas`, as far as [dcl.align]/2
looks at it: whether it is an integral constant expression ([expr.const]) and
its value. -/
structure ConstantOperand where
  isIntegralConstantExpression : Bool
  value : Int
  deriving Repr, DecidableEq

/-- An alignment-specifier whose constant-expression has been evaluated. -/
abbrev Alignas (T : Type) := AlignmentSpecifier T ConstantOperand

/-! ## [dcl.align]/2, /3 -/

/-- [dcl.align]/2: for `alignas( constant-expression )`: "the
constant-expression shall be an integral constant expression; if the constant
expression does not evaluate to an alignment value, or evaluates to an
extended alignment and the implementation does not support that alignment in
the context of the declaration, the program is ill-formed." -/
def constantOperandConformance {T : Type} (I : AlignmentImplementation T) (tgt : Target)
    (e : ConstantOperand) : Conformance :=
  if !e.isIntegralConstantExpression then .illFormed
  else if e.value < 0 || !isAlignmentValue e.value.toNat then .illFormed
  else if I.isExtended e.value.toNat && !I.supportsExtended e.value.toNat tgt then .illFormed
  else .wellFormed

/-- [dcl.align]/3: "An alignment-specifier of the form `alignas(
nofun-type-id )` has the same effect as `alignas(alignof( nofun-type-id ))`":
the constant-expression form of a specifier. `alignof(T)` is an integral
constant expression of type `std::size_t` ([expr.alignof]); the result is
`none` when `alignof(T)` is itself ill-formed. -/
def Alignas.constantForm {T : Type} (I : AlignmentImplementation T) (s : Alignas T) :
    Option ConstantOperand :=
  match s.operand with
  | .constantExpression e => some e
  | .typeId t => (I.alignof t).map fun a => ⟨true, a⟩

/-- [dcl.align]/2–3: verdict for one alignment-specifier in the context of a
declaration (the target must also satisfy [dcl.align]/1). -/
def Alignas.conformance {T : Type} (I : AlignmentImplementation T) (tgt : Target)
    (s : Alignas T) : Conformance :=
  if !alignasAppliesTo tgt then .illFormed
  else match s.constantForm I with
    | none => .illFormed
    | some e => constantOperandConformance I tgt e

/-- [dcl.align]/2–4: the alignment a specifier specifies (`0` when it has no
well-formed value). -/
def Alignas.specified {T : Type} (I : AlignmentImplementation T) (s : Alignas T) : Nat :=
  match s.constantForm I with
  | some e => e.value.toNat
  | none => 0

/-- [dcl.align]/3: the type-id form and the `alignof` form are
interchangeable: same verdict, same specified alignment. -/
theorem Alignas.typeId_same_effect {T : Type} (I : AlignmentImplementation T) (tgt : Target)
    (t : T) (a : Nat) (ell : Bool) (h : I.alignof t = some a) :
    Alignas.conformance I tgt ⟨.typeId t, ell⟩ =
        Alignas.conformance I tgt ⟨.constantExpression ⟨true, a⟩, ell⟩ ∧
    Alignas.specified I ⟨.typeId t, ell⟩ =
        Alignas.specified I ⟨.constantExpression ⟨true, a⟩, ell⟩ := by
  simp [Alignas.conformance, Alignas.specified, Alignas.constantForm, h]

/-- A well-formed alignment-specifier specifies an alignment value. -/
theorem Alignas.specified_valid {T : Type} (I : AlignmentImplementation T) (tgt : Target)
    (s : Alignas T) (h : s.conformance I tgt = .wellFormed) :
    isAlignmentValue (s.specified I) = true := by
  unfold Alignas.conformance at h
  unfold Alignas.specified
  split at h
  · cases h
  · cases hc : s.constantForm I with
    | none => simp [hc] at h
    | some e =>
      simp only [hc, constantOperandConformance] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i h2
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h2
          exact h2.2

/-- [dcl.align]/2 for a `nofun-type-id` whose alignment is fundamental: always
well-formed on an allowed target. -/
theorem Alignas.typeId_wellFormed {T : Type} (I : AlignmentImplementation T) (tgt : Target)
    (t : T) (a : Nat) (ell : Bool) (ht : alignasAppliesTo tgt = true)
    (h : I.alignof t = some a) (hf : I.isExtended a = false) :
    Alignas.conformance I tgt ⟨.typeId t, ell⟩ = .wellFormed := by
  have hv := I.alignof_valid t a h
  simp [Alignas.conformance, Alignas.constantForm, h, ht, constantOperandConformance, hv, hf]

/-! ## [dcl.align]/4: the alignment requirement of an entity -/

/-- [dcl.align]/4: "the strictest nonzero alignment specified by its
alignment-specifiers, if any" — stricter alignments have larger values
([basic.align]/5). `none` when no specifier specifies a nonzero alignment. -/
def strictest : List Nat → Option Nat
  | [] => none
  | a :: as =>
    match strictest as with
    | none => if a = 0 then none else some a
    | some b => some (max a b)

/-- [dcl.align]/4: "The alignment requirement of an entity is the strictest
nonzero alignment specified by its alignment-specifiers, if any; otherwise,
the alignment-specifiers have no effect" — the entity keeps the alignment
`natural` it would have without them. -/
def alignmentRequirement (natural : Nat) (specified : List Nat) : Nat :=
  (strictest specified).getD natural

theorem strictest_spec : ∀ (l : List Nat),
    match strictest l with
    | none => ∀ s ∈ l, s = 0
    | some a => a ≠ 0 ∧ a ∈ l ∧ ∀ s ∈ l, s ≤ a
  | [] => by simp [strictest]
  | x :: xs => by
    have ih := strictest_spec xs
    unfold strictest
    cases h : strictest xs with
    | none =>
      rw [h] at ih
      by_cases hx : x = 0
      · simp only [hx, ↓reduceIte]
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · rfl
        · exact ih s hs
      · simp only [hx, ↓reduceIte]
        refine ⟨hx, List.mem_cons_self, ?_⟩
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Nat.le_refl _
        · simp [ih s hs]
    | some b =>
      rw [h] at ih
      obtain ⟨hb, hmem, hle⟩ := ih
      refine ⟨by omega, ?_, ?_⟩
      · rcases Nat.le_total x b with hxb | hxb
        · rw [Nat.max_eq_right hxb]; exact List.mem_cons_of_mem _ hmem
        · rw [Nat.max_eq_left hxb]; exact List.mem_cons_self
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (hle s hs) (Nat.le_max_right _ _)

/-- [dcl.align]/4: the strictest alignment is one of the specified ones, is
nonzero, and is at least as strict as every specified one. -/
theorem strictest_some {l : List Nat} {a : Nat} (h : strictest l = some a) :
    a ≠ 0 ∧ a ∈ l ∧ ∀ s ∈ l, s ≤ a := by
  have := strictest_spec l; rw [h] at this; exact this

/-- [dcl.align]/4: there is no strictest nonzero alignment exactly when every
specifier specifies zero (or there is none). -/
theorem strictest_none {l : List Nat} (h : strictest l = none) : ∀ s ∈ l, s = 0 := by
  have := strictest_spec l; rw [h] at this; exact this

/-- [dcl.align]/4: without (effective) alignment-specifiers the entity's
alignment is unchanged. -/
theorem alignmentRequirement_nil (natural : Nat) : alignmentRequirement natural [] = natural := rfl

/-- [dcl.align]/4: the order of the alignment-specifiers does not matter. -/
theorem strictest_ge_of_mem {l : List Nat} {s : Nat} (hs : s ∈ l) (h0 : s ≠ 0) :
    ∃ a, strictest l = some a ∧ s ≤ a := by
  cases h : strictest l with
  | none => exact absurd (strictest_none h s hs) h0
  | some a => exact ⟨a, rfl, (strictest_some h).2.2 s hs⟩

#guard strictest [] == none
#guard strictest [0, 0] == none
#guard strictest [4, 0, 16, 8] == some 16
#guard alignmentRequirement 4 [0] == 4
#guard alignmentRequirement 4 [8, 16] == 16

/-! ## [dcl.align]/5: no weakening -/

/-- [dcl.align]/5: "The combined effect of all alignment-specifiers in a
declaration shall not specify an alignment that is less strict than the
alignment that would be required for the entity being declared if all
alignment-specifiers appertaining to that entity were omitted." -/
def combinedEffectConformance (natural : Nat) (specified : List Nat) : Conformance :=
  match strictest specified with
  | none => .wellFormed
  | some a => if a < natural then .illFormed else .wellFormed

/-- In a declaration that satisfies [dcl.align]/5, the alignment requirement
is at least the one the entity would have without alignment-specifiers. -/
theorem natural_le_alignmentRequirement {natural : Nat} {specified : List Nat}
    (h : combinedEffectConformance natural specified = .wellFormed) :
    natural ≤ alignmentRequirement natural specified := by
  unfold combinedEffectConformance at h
  unfold alignmentRequirement
  cases hs : strictest specified with
  | none => simp
  | some a =>
    simp only [hs] at h
    split at h
    · cases h
    · simp; omega

/- [dcl.align]/5, example: `struct alignas(8) S {}; struct alignas(1) U { S s; };`
— error: `U` would require alignment 8 without the `alignas(1)`. -/
#guard combinedEffectConformance 1 [8] == .wellFormed      -- S
#guard combinedEffectConformance 8 [1] == .illFormed       -- U
#guard alignmentRequirement 1 [8] == 8

/-- [dcl.align]/7, example: `alignas(T) alignas(A) T buffer[N];` — "Specifying
`alignas(T)` ensures that the final requested alignment will not be weaker
than `alignof(T)`, and therefore the program will not be ill-formed", for
every `A`. (The alignment of an array of `T` is that of `T`.) -/
theorem aligned_buffer_wellFormed (alignofT A : Nat) (hT : alignofT ≠ 0) :
    combinedEffectConformance alignofT [alignofT, A] = .wellFormed ∧
    alignofT ≤ alignmentRequirement alignofT [alignofT, A] ∧
    A ≤ alignmentRequirement alignofT [alignofT, A] := by
  obtain ⟨a, ha, hle⟩ := strictest_ge_of_mem (l := [alignofT, A]) (s := alignofT) (by simp) hT
  have hA : A ≤ a := (strictest_some ha).2.2 A (by simp)
  refine ⟨?_, ?_, ?_⟩
  · simp only [combinedEffectConformance, ha]
    split
    · omega
    · rfl
  · simpa [alignmentRequirement, ha] using hle
  · simpa [alignmentRequirement, ha] using hA

/-- Without the `alignas(T)`, a weaker `A` makes the declaration ill-formed. -/
example : combinedEffectConformance 8 [4] = .illFormed := by decide

/-! ## [dcl.align]/6: consistency across declarations -/

/-- One declaration of an entity, as [dcl.align]/6 sees it. -/
structure AlignedDeclaration where
  /-- The translation unit the declaration is in. -/
  tu : Nat
  isDefinition : Bool
  /-- The alignment its alignment-specifiers specify; `none` if it has no
  alignment-specifier. -/
  alignment : Option Nat
  deriving Repr, DecidableEq

/-- [dcl.align]/6: the pair (`x`, `y`) breaks the rule when `y` has an
alignment-specifier and `x` is a defining declaration that does not specify
an equivalent alignment. This covers both sentences: "If the defining
declaration of an entity has an alignment-specifier, any non-defining
declaration of that entity shall either specify equivalent alignment or have
no alignment-specifier. Conversely, if any declaration of an entity has an
alignment-specifier, every defining declaration of that entity shall specify
an equivalent alignment." -/
def alignmentMismatch (x y : AlignedDeclaration) : Bool :=
  y.alignment.isSome && x.isDefinition && x.alignment != y.alignment

/-- [dcl.align]/6: verdict for the declarations of one entity; "No diagnostic
is required if declarations of an entity have different alignment-specifiers
in different translation units." -/
def declarationsConformance (ds : List AlignedDeclaration) : Conformance :=
  if ds.any fun x => ds.any fun y => alignmentMismatch x y && x.tu == y.tu then .illFormed
  else if ds.any fun x => ds.any fun y => alignmentMismatch x y then .illFormedNDR
  else .wellFormed

/-- [dcl.align]/6, first sentence, as a consequence of well-formedness. -/
theorem nondefining_agrees {ds : List AlignedDeclaration}
    (h : declarationsConformance ds = .wellFormed) {d n : AlignedDeclaration}
    (hd : d ∈ ds) (hn : n ∈ ds) (hdef : d.isDefinition = true) :
    n.alignment = none ∨ n.alignment = d.alignment := by
  unfold declarationsConformance at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i _ h2
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at h2
      have := h2 d hd n hn
      simp only [alignmentMismatch, hdef, Bool.and_true, Bool.and_eq_false_iff] at this
      rcases this with h3 | h3
      · left; cases hx : n.alignment <;> simp_all
      · right; have h4 : d.alignment = n.alignment := by simpa using h3
        exact h4.symm

/-- [dcl.align]/6, second sentence, as a consequence of well-formedness: if
any declaration has an alignment-specifier, every defining declaration
specifies an equivalent alignment. -/
theorem defining_agrees {ds : List AlignedDeclaration}
    (h : declarationsConformance ds = .wellFormed) {d y : AlignedDeclaration} {a : Nat}
    (hd : d ∈ ds) (hy : y ∈ ds) (hdef : d.isDefinition = true) (ha : y.alignment = some a) :
    d.alignment = some a := by
  rcases nondefining_agrees h hd hy hdef with h1 | h1
  · rw [ha] at h1; cases h1
  · rw [← h1, ha]

/- [dcl.align]/6, example: TU 1 `struct S { int x; } s, *p = &s;`, TU 2
`struct alignas(16) S;` — ill-formed, no diagnostic required: the definition
of `S` lacks alignment. -/
#guard declarationsConformance [⟨1, true, none⟩, ⟨2, false, some 16⟩] == .illFormedNDR

/- [dcl.align]/8, example, with `alignof(double) = 8` and `alignof(float) = 4`:
`alignas(double) unsigned char c[sizeof(double)];` then
`extern unsigned char c[sizeof(double)];` — no `alignas` necessary; then
`alignas(float) extern unsigned char c[sizeof(double)];` — error: different
alignment in declaration. -/
#guard declarationsConformance [⟨1, true, some 8⟩, ⟨1, false, none⟩] == .wellFormed
#guard declarationsConformance [⟨1, true, some 8⟩, ⟨1, false, none⟩, ⟨1, false, some 4⟩]
  == .illFormed
#guard declarationsConformance [⟨1, true, some 8⟩, ⟨1, false, some 8⟩, ⟨2, false, some 8⟩]
  == .wellFormed

/-! ## Examples of paragraphs 2, 3 and 8 on a sample implementation -/

/-- Sample type-ids for the examples. -/
inductive SampleType where
  | char | float | double | incomplete
  deriving Repr, DecidableEq

/-- A sample implementation: `alignof(std::max_align_t) = 16`, extended
alignments supported up to 4096 on variables only. -/
def sampleAlignment : AlignmentImplementation SampleType where
  maxFundamental := 16
  maxFundamental_valid := by decide
  supportsExtended a t := a ≤ 4096 && t.isVariable
  alignof
    | .char => some 1 | .float => some 4 | .double => some 8 | .incomplete => none
  alignof_valid := by
    intro t a h
    cases t <;> simp at h <;> subst h <;> decide

/- `alignas(double) void f();` — error: alignment applied to function. -/
#guard Alignas.conformance sampleAlignment .function ⟨.typeId .double, false⟩ == .illFormed
/- `alignas(double) unsigned char c[sizeof(double)];` -/
#guard Alignas.conformance sampleAlignment (.variable_ false .static true) ⟨.typeId .double, false⟩
  == .wellFormed
#guard Alignas.specified sampleAlignment ⟨.typeId .double, false⟩ == 8
/- `alignas(8)`, `alignas(3)`, `alignas(-8)`, `alignas(0)`, a non-constant operand. -/
#guard Alignas.conformance sampleAlignment .class_ ⟨.constantExpression ⟨true, 8⟩, false⟩ == .wellFormed
#guard Alignas.conformance sampleAlignment .class_ ⟨.constantExpression ⟨true, 3⟩, false⟩ == .illFormed
#guard Alignas.conformance sampleAlignment .class_ ⟨.constantExpression ⟨true, -8⟩, false⟩ == .illFormed
#guard Alignas.conformance sampleAlignment .class_ ⟨.constantExpression ⟨true, 0⟩, false⟩ == .illFormed
#guard Alignas.conformance sampleAlignment .class_ ⟨.constantExpression ⟨false, 8⟩, false⟩ == .illFormed
/- Extended alignments: supported in some contexts only. -/
#guard Alignas.conformance sampleAlignment (.variable_ false .static true)
  ⟨.constantExpression ⟨true, 64⟩, false⟩ == .wellFormed
#guard Alignas.conformance sampleAlignment .class_ ⟨.constantExpression ⟨true, 64⟩, false⟩ == .illFormed
#guard Alignas.conformance sampleAlignment (.variable_ false .static true)
  ⟨.constantExpression ⟨true, 8192⟩, false⟩ == .illFormed
/- `alignas` of an incomplete type. -/
#guard Alignas.conformance sampleAlignment .class_ ⟨.typeId .incomplete, false⟩ == .illFormed

end CppStd.Declarations.Part05
