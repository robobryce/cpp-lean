import CppStd.Basic.Part04.ExtendedFP

/-!
# [basic.extended.fp]/6 and /7: the note on precision and ISO/IEC 60559
names, and the recommendation on additional names

[basic.extended.fp]/6 (note): the precision `p` includes the implicit 1 bit at
the beginning of the significand, so the storage used for the significand is
`p - 1` bits; ISO/IEC 60559 does not assign a name for a type having the
parameters specified for `std::bfloat16_t`. [basic.extended.fp]/7 (Recommended):
additional names should be chosen to increase compatibility and
interoperability with the interchange types `_Float16`, `_Float32`, `_Float64`
and `_Float128` of ISO C H.2.2.
-/

namespace CppStd.Basic.Part04

set_option linter.unusedVariables false

/-! ## The implicit leading significand bit ([basic.extended.fp]/6) -/

/-- A subnormal value of a format ([basic.extended.fp]/6, ISO/IEC 60559): a
nonzero finite value with the most negative exponent whose significand is
below `2^(p-1)`; its leading bit is not implicit, so it is stored in the
`p - 1` significand bits alone. -/
def IsoFloatFormat.isSubnormalValue (F : IsoFloatFormat) (v : FloatValue) : Prop :=
  0 < v.significand ∧ v.significand < 2 ^ F.significandBits ∧
    v.exponent = F.minExponent ∧ F.isFiniteValue v

/-- A subnormal value fits in the `p - 1` stored significand bits. -/
theorem IsoFloatFormat.subnormal_significand_stored (F : IsoFloatFormat) {v : FloatValue}
    (h : F.isSubnormalValue v) : v.significand < 2 ^ F.significandBits := h.2.1

/-- Every normal value has a leading significand bit at position `p - 1`: it
needs `p` bits of precision, the first of which is implicit in the storage. -/
theorem IsoFloatFormat.normal_needs_precision (F : IsoFloatFormat) {v : FloatValue}
    (h : F.isNormalValue v) : 2 ^ F.significandBits ≤ v.significand ∧ v.significand < 2 ^ F.precision :=
  ⟨h.1, h.2.1⟩

/-- A value is subnormal or normal, never both: the implicit bit separates them. -/
theorem IsoFloatFormat.not_subnormal_normal (F : IsoFloatFormat) {v : FloatValue}
    (h₁ : F.isSubnormalValue v) (h₂ : F.isNormalValue v) : False :=
  absurd h₂.1 (Nat.not_le.mpr h₁.2.1)

/-- The normal and the subnormal finite values together are exactly the finite
values with a nonzero significand: a finite nonzero significand is at least
`2^(p-1)` (normal) or below it; if it is below, its exponent is the minimum
exponent, which makes it subnormal. -/
theorem IsoFloatFormat.finite_nonzero_classify (F : IsoFloatFormat) {v : FloatValue}
    (h : F.isFiniteValue v) (hn : 0 < v.significand) (hmin : v.significand < 2 ^ F.significandBits →
      v.exponent = F.minExponent) :
    F.isNormalValue v ∨ F.isSubnormalValue v := by
  by_cases hb : 2 ^ F.significandBits ≤ v.significand
  · exact Or.inl ⟨hb, h⟩
  · exact Or.inr ⟨hn, Nat.lt_of_not_le hb, hmin (Nat.lt_of_not_le hb), h⟩

/-- Each column of Table [basic.extended.fp] spends one sign bit, `w`
exponent bits and `p - 1` explicitly stored significand bits of its storage
width `k`; the `p`-th significand bit is implicit ([basic.extended.fp]/6). -/
theorem table_storage_partition_signed (n : NamedFormat) :
    1 + (NamedFormat.params n).exponentWidth + (NamedFormat.params n).precision =
      (NamedFormat.params n).storageWidth + 1 := by
  have h := table_storage_partition n
  have hb : (NamedFormat.params n).significandBits = (NamedFormat.params n).precision - 1 := rfl
  have hp := params_precision_ge n
  omega

/-! ## The names ISO/IEC 60559 assigns to interchange formats
([basic.extended.fp]/6) -/

/-- The binary interchange formats to which ISO/IEC 60559 assigns names, with
their parameters `k`, `p`, `emax`, `w`: binary16, binary32, binary64, binary128
and binary256. -/
def isoNamedFormat : String → Option IsoFloatFormat
  | "binary16" => some ⟨2, 16, 11, 15, 5⟩
  | "binary32" => some ⟨2, 32, 24, 127, 8⟩
  | "binary64" => some ⟨2, 64, 53, 1023, 11⟩
  | "binary128" => some ⟨2, 128, 113, 16383, 15⟩
  | "binary256" => some ⟨2, 256, 237, 262143, 19⟩
  | _ => none

/-- The name ISO/IEC 60559 assigns to a binary interchange format with these
parameters, if any. -/
def isoInterchangeName (F : IsoFloatFormat) : Option String :=
  if F = ⟨2, 16, 11, 15, 5⟩ then some "binary16"
  else if F = ⟨2, 32, 24, 127, 8⟩ then some "binary32"
  else if F = ⟨2, 64, 53, 1023, 11⟩ then some "binary64"
  else if F = ⟨2, 128, 113, 16383, 15⟩ then some "binary128"
  else if F = ⟨2, 256, 237, 262143, 19⟩ then some "binary256"
  else none

/-- ISO/IEC 60559 names the four formats of `std::float16_t`, `std::float32_t`,
`std::float64_t` and `std::float128_t` as Table [basic.extended.fp] records. -/
theorem isoInterchangeName_params (n : NamedFormat) :
    isoInterchangeName (NamedFormat.params n) = NamedFormat.isoName n := by
  cases n <;> simp [isoInterchangeName, NamedFormat.isoName, NamedFormat.params]

/-- [basic.extended.fp]/6 (note): ISO/IEC 60559 does not assign a name for a
type having the parameters specified for `std::bfloat16_t` (radix 2, `k` = 16,
`p` = 8, `emax` = 127, `w` = 8). -/
theorem bfloat16_has_no_isoName : isoInterchangeName (NamedFormat.params .bfloat16) = none := by
  simp [isoInterchangeName, NamedFormat.params]

/-- Each name of Table [basic.extended.fp] picks out the parameters of its
named format: the names determine the parameters. -/
theorem isoNamedFormat_params (n : NamedFormat) (nm : String) (h : NamedFormat.isoName n = some nm) :
    isoNamedFormat nm = some (NamedFormat.params n) := by
  cases n <;> simp_all [NamedFormat.isoName, isoNamedFormat, NamedFormat.params] <;>
    rw [← h] <;> rfl

/-- The names of two different named formats are different. -/
theorem isoName_injective (n m : NamedFormat) (nm : String)
    (hn : NamedFormat.isoName n = some nm) (hm : NamedFormat.isoName m = some nm) : n = m := by
  cases n <;> cases m <;> simp_all [NamedFormat.isoName, Option.some.injEq] <;>
    exact absurd (hn.trans hm.symm) (by decide)

/-- The names declared in the header `<stdfloat>` for the named extended
floating-point types ([stdfloat.syn]); any other name is additional. -/
def stdfloatAliasNames : List String :=
  (List.map NamedFormat.alias [NamedFormat.binary16, .binary32, .binary64, .binary128, .bfloat16])

/-- An additional name `nm` for an extended floating-point type `f` of the
implementation interoperates with the interchange types of ISO C H.2.2
(`_Float16`, `_Float32`, `_Float64`, `_Float128`) if it is the name of the
interchange type whose format has exactly the properties of `f`. -/
def InteroperableName (S : ExtFPSupport) (f : Fundamental) (nm : String) : Prop :=
  ∃ n, NamedFormat.isoCName n = some nm ∧ S.format f = some (NamedFormat.params n)

/-- An interoperable name belongs to an extended floating-point type. -/
theorem InteroperableName_isExtFloat (S : ExtFPSupport) {f : Fundamental} {nm : String}
    (h : InteroperableName S f nm) : ∃ i, f = .extFloat i := by
  obtain ⟨n, _, hn⟩ := h
  exact S.format_only_extFloat f _ hn

/-- An interoperable name is uniquely determined by the type's parameters: two
types with the same interoperable name have the same format, since each ISO C
name identifies one set of parameters. -/
theorem interoperableName_unique (S : ExtFPSupport) {f g : Fundamental} {nm : String}
    (hf : InteroperableName S f nm) (hg : InteroperableName S g nm) :
    S.format f = S.format g := by
  obtain ⟨n, hn, hfn⟩ := hf
  obtain ⟨m, hm, hgm⟩ := hg
  have hnm : n = m := by
    cases n <;> cases m <;>
      simp_all [NamedFormat.isoCName, Option.some.injEq] <;>
      exact absurd (hn.trans hm.symm) (by decide)
  cases hnm
  rw [hfn, hgm]

/-- The ISO C interchange names are not names declared in `<stdfloat>`. -/
theorem isoCName_not_stdfloat (n : NamedFormat) (nm : String) (hn : NamedFormat.isoCName n = some nm) :
    nm ∉ stdfloatAliasNames := by
  cases n with
  | bfloat16 => cases hn
  | _ => simp only [NamedFormat.isoCName, Option.some.injEq] at hn <;>
      rw [← hn] <;> simp [stdfloatAliasNames, NamedFormat.alias]

/-- All the named formats, in table order. -/
def namedFormats : List NamedFormat :=
  [.binary16, .binary32, .binary64, .binary128, .bfloat16]


/-- The additional names `add` on the named types, attached to the types the
aliases name: `f` gets `add n` for the first named type `n` (in table order)
whose alias names `f`. -/
def ExtFPSupport.additionalOf (S : ExtFPSupport) (add : NamedFormat → Option String) :
    List NamedFormat → Fundamental → Option String
  | [], _ => none
  | n :: r, f => if S.alias n = some f then add n else S.additionalOf add r f

/-- The additional names of the implementation: `add` on the named types. -/
def ExtFPSupport.additional (S : ExtFPSupport) (add : NamedFormat → Option String) :
    Fundamental → Option String := S.additionalOf add namedFormats

/-- An additional name comes from a named type whose alias names the type. -/
theorem additionalOf_eq_some (S : ExtFPSupport) (add : NamedFormat → Option String) :
    ∀ l f nm, S.additionalOf add l f = some nm →
      ∃ n, n ∈ l ∧ S.alias n = some f ∧ add n = some nm := by
  intro l
  induction l with
  | nil => intro f nm h; cases h
  | cons n r ih =>
      intro f nm h
      simp only [ExtFPSupport.additionalOf] at h
      by_cases hn : S.alias n = some f
      · rw [if_pos hn] at h
        exact ⟨n, List.mem_cons_self, hn, h⟩
      · rw [if_neg hn] at h
        obtain ⟨m, hm, hal, hadd⟩ := ih f nm h
        exact ⟨m, List.mem_cons_of_mem _ hm, hal, hadd⟩

/-- The type named by the alias of the first named type in the list gets that
type's additional name. -/
theorem additionalOf_first (S : ExtFPSupport) (add : NamedFormat → Option String) (n : NamedFormat)
    (r : List NamedFormat) {f : Fundamental} (h : S.alias n = some f) :
    S.additionalOf add (n :: r) f = add n := by
      simp only [ExtFPSupport.additionalOf, if_pos h]

/-- [basic.extended.fp]/7 (Recommended): any names the implementation provides
for the extended floating-point types in addition to those in `<stdfloat>`
should be chosen to increase compatibility and interoperability with the ISO C
interchange types: every additional name is interoperable and is not one of
the `<stdfloat>` names. -/
def NamesIncreaseInteroperability (S : ExtFPSupport) (additional : Fundamental → Option String) : Prop :=
  ∀ f nm, additional f = some nm →
    InteroperableName S f nm ∧ S.format f ≠ none ∧ nm ∉ stdfloatAliasNames

/-- Using the ISO C interchange names as additional names increases
interoperability: each additional name is the interchange name of a format
with exactly the properties of the type it names. -/
theorem additional_isoCNames_increase (S : ExtFPSupport) :
    NamesIncreaseInteroperability S (S.additional NamedFormat.isoCName) := by
  intro f nm hf
  obtain ⟨n, _, halias, hadd⟩ := additionalOf_eq_some S _ _ f nm hf
  refine ⟨⟨n, hadd, S.alias_format n f halias⟩, ?_, isoCName_not_stdfloat n nm hadd⟩
  rw [S.alias_format n f halias]
  exact fun h => by simp at h

/-- Distinct named types name distinct types, so the type an alias names has
exactly one named type. -/
theorem alias_ne (S : ExtFPSupport) {n m : NamedFormat} (hne : n ≠ m) {f : Fundamental}
    (h : S.alias n = some f) : S.alias m ≠ some f :=
  fun hm => S.alias_injective n m hne f f h hm rfl

/-- The additional names `add` give the type named by the alias of `n`
exactly the name `add n`: distinct named types name distinct types, so the
named types before `n` in table order do not name the type. -/
theorem additional_recommended (S : ExtFPSupport) (n : NamedFormat) (f : Fundamental)
    (h : S.alias n = some f) (add : NamedFormat → Option String) :
    S.additional add f = add n := by
  have hne : ∀ m, m ≠ n → S.alias m ≠ some f := fun m hm => alias_ne S hm.symm h
  show S.additionalOf add [.binary16, .binary32, .binary64, .binary128, .bfloat16] f = add n
  have step (n' : NamedFormat) (r : List NamedFormat) (hn' : n' ≠ n) :
      S.additionalOf add (n' :: r) f = S.additionalOf add r f := by
    simp only [ExtFPSupport.additionalOf, if_neg (hne n' hn')]
  cases n with
  | binary16 => exact additionalOf_first S add _ _ h
  | binary32 => rw [step .binary16 _ (by decide)]; exact additionalOf_first S add _ _ h
  | binary64 =>
      rw [step .binary16 _ (by decide), step .binary32 _ (by decide)]
      exact additionalOf_first S add _ _ h
  | binary128 =>
      rw [step .binary16 _ (by decide), step .binary32 _ (by decide), step .binary64 _ (by decide)]
      exact additionalOf_first S add _ _ h
  | bfloat16 =>
      rw [step .binary16 _ (by decide), step .binary32 _ (by decide), step .binary64 _ (by decide),
        step .binary128 _ (by decide)]
      exact additionalOf_first S add _ _ h

end CppStd.Basic.Part04
