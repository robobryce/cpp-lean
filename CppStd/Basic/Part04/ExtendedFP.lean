import CppStd.Core
import CppStd.Basic.Part04.Fundamental

/-!
# [basic.extended.fp] Optional extended floating-point types

The optional named extended floating-point types `std::float16_t`,
`std::float32_t`, `std::float64_t`, `std::float128_t` and `std::bfloat16_t`
whose properties are specified by the ISO/IEC 60559 interchange formats, the
table of their parameters, and the recommendation on additional names.
-/

namespace CppStd.Basic.Part04

/-! ## Interchange formats ([basic.extended.fp]/1–6) -/

/-- The parameters of an ISO/IEC 60559 floating-point interchange format, as
listed in Table [basic.extended.fp]: radix `b`, storage width in bits `k`,
precision in bits `p`, maximum exponent `emax`, exponent field width in bits
`w`. -/
structure IsoFloatFormat where
  /-- Radix `b` of the format. -/
  radix : Nat
  /-- Storage width in bits `k`. -/
  storageWidth : Nat
  /-- Precision in bits `p`; it includes the implicit leading significand bit,
  so the stored significand occupies `p - 1` bits ([basic.extended.fp]/6). -/
  precision : Nat
  /-- Maximum exponent `emax`. -/
  maxExponent : Nat
  /-- Exponent field width in bits `w`. -/
  exponentWidth : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Storage used for the significand: `p - 1` bits ([basic.extended.fp]/6). -/
def IsoFloatFormat.significandBits (F : IsoFloatFormat) : Nat := F.precision - 1

/-- Minimum exponent of the format: `1 - emax - (p - 1)` (ISO/IEC 60559). -/
def IsoFloatFormat.minExponent (F : IsoFloatFormat) : Int :=
  1 - F.maxExponent - F.significandBits

/-- The set of finite values of a format: significands of at most `p` bits and
exponents in the representable range `[emin, emax]` (ISO/IEC 60559). -/
def IsoFloatFormat.isFiniteValue (F : IsoFloatFormat) (v : FloatValue) : Prop :=
  v.significand < 2 ^ F.precision ∧ F.minExponent ≤ v.exponent ∧ v.exponent ≤ F.maxExponent

/-- The finite values with full precision (`p` bits) are the normal values. -/
def IsoFloatFormat.isNormalValue (F : IsoFloatFormat) (v : FloatValue) : Prop :=
  2 ^ F.significandBits ≤ v.significand ∧ F.isFiniteValue v

/-- Every normal value is finite. -/
theorem IsoFloatFormat.normal_finite (F : IsoFloatFormat) {v : FloatValue}
    (h : F.isNormalValue v) : F.isFiniteValue v := h.2

/-- The normal values have at least one bit of significand range: for `p ≥ 1`,
`2^(p-1) < 2^p`, so a nonzero normal significand exists. -/
theorem IsoFloatFormat.normal_significand_range (F : IsoFloatFormat) (h : 1 ≤ F.precision) :
    2 ^ F.significandBits < 2 ^ F.precision := by
  unfold significandBits
  have e : F.precision = (F.precision - 1) + 1 := (Nat.sub_add_cancel h).symm
  rw [e, Nat.pow_succ, Nat.add_sub_cancel]
  have := Nat.two_pow_pos (F.precision - 1)
  omega

/-- The named formats of Table [basic.extended.fp]. -/
inductive NamedFormat where
  /-- ISO/IEC 60559 `binary16`: `std::float16_t` ([basic.extended.fp]/1). -/
  | binary16
  /-- ISO/IEC 60559 `binary32`: `std::float32_t` ([basic.extended.fp]/2). -/
  | binary32
  /-- ISO/IEC 60559 `binary64`: `std::float64_t` ([basic.extended.fp]/3). -/
  | binary64
  /-- ISO/IEC 60559 `binary128`: `std::float128_t` ([basic.extended.fp]/4). -/
  | binary128
  /-- The parameters of [basic.extended.fp]/5: `std::bfloat16_t`; ISO/IEC
  60559 assigns no name to a format with these parameters ([basic.extended.fp]/6). -/
  | bfloat16
  deriving Repr, DecidableEq, Inhabited

/-- The parameters of each named format, Table [basic.extended.fp]. -/
def NamedFormat.params : NamedFormat → IsoFloatFormat
  | .binary16 => ⟨2, 16, 11, 15, 5⟩
  | .binary32 => ⟨2, 32, 24, 127, 8⟩
  | .binary64 => ⟨2, 64, 53, 1023, 11⟩
  | .binary128 => ⟨2, 128, 113, 16383, 15⟩
  | .bfloat16 => ⟨2, 16, 8, 127, 8⟩

/-- The ISO/IEC 60559 name of a format, absent for `bfloat16`
([basic.extended.fp]/6, Table [basic.extended.fp]). -/
def NamedFormat.isoName : NamedFormat → Option String
  | .binary16 => some "binary16"
  | .binary32 => some "binary32"
  | .binary64 => some "binary64"
  | .binary128 => some "binary128"
  | .bfloat16 => none

/-- The column index of a named format in Table [basic.extended.fp]:
`float16_t`, `float32_t`, `float64_t`, `float128_t`, `bfloat16_t`. -/
def NamedFormat.column : NamedFormat → Nat
  | .binary16 => 0 | .binary32 => 1 | .binary64 => 2 | .binary128 => 3 | .bfloat16 => 4

/-- Table [basic.extended.fp]: one row per parameter; the five columns are the
named formats in column order. -/
def parameterTable : List (String × Nat × Nat × Nat × Nat × Nat) :=
  [("k, storage width in bits", 16, 32, 64, 128, 16),
   ("p, precision in bits", 11, 24, 53, 113, 8),
   ("emax, maximum exponent", 15, 127, 1023, 16383, 127),
   ("w, exponent field width in bits", 5, 8, 11, 15, 8)]

/-- The `c`-th column of a row of the parameter table. -/
def parameterColumn (row : String × Nat × Nat × Nat × Nat × Nat) : Nat → Option Nat
  | 0 => some row.2.1
  | 1 => some row.2.2.1
  | 2 => some row.2.2.2.1
  | 3 => some row.2.2.2.2.1
  | 4 => some row.2.2.2.2.2
  | _ => none

/-- Table [basic.extended.fp], row `k`: the storage width of each named format. -/
theorem table_storageWidth (n : NamedFormat) :
    parameterColumn parameterTable[0] n.column = some (NamedFormat.params n).storageWidth := by
  cases n <;> simp [parameterColumn, NamedFormat.column, NamedFormat.params, parameterTable]

/-- Table [basic.extended.fp], row `p`: the precision of each named format. -/
theorem table_precision (n : NamedFormat) :
    parameterColumn parameterTable[1] n.column = some (NamedFormat.params n).precision := by
  cases n <;> simp [parameterColumn, NamedFormat.column, NamedFormat.params, parameterTable]

/-- Table [basic.extended.fp], row `emax`: the maximum exponent. -/
theorem table_maxExponent (n : NamedFormat) :
    parameterColumn parameterTable[2] n.column = some (NamedFormat.params n).maxExponent := by
  cases n <;> simp [parameterColumn, NamedFormat.column, NamedFormat.params, parameterTable]

/-- Table [basic.extended.fp], row `w`: the exponent field width. -/
theorem table_exponentWidth (n : NamedFormat) :
    parameterColumn parameterTable[3] n.column = some (NamedFormat.params n).exponentWidth := by
  cases n <;> simp [parameterColumn, NamedFormat.column, NamedFormat.params, parameterTable]

/-- The note of [basic.extended.fp]/6: `p` includes the implicit leading bit,
so the stored significand occupies `p - 1` bits, and every column of the table
splits the storage width `k` into one sign bit, `w` exponent bits and `p - 1`
significand bits. -/
theorem table_storage_partition (n : NamedFormat) :
    (NamedFormat.params n).storageWidth =
      1 + (NamedFormat.params n).exponentWidth + (NamedFormat.params n).significandBits := by
  cases n <;> decide

/-- The parameters given in [basic.extended.fp]/5 for `std::bfloat16_t`:
radix 2, storage width 16, precision 8, maximum exponent 127, exponent field
width 8. -/
theorem bfloat16_params : NamedFormat.params .bfloat16 = ⟨2, 16, 8, 127, 8⟩ := rfl

/-- The parameters given in [basic.extended.fp]/1–4 are those of the
interchange formats binary16, binary32, binary64 and binary128. -/
theorem binary_params :
    NamedFormat.params .binary16 = ⟨2, 16, 11, 15, 5⟩ ∧
      NamedFormat.params .binary32 = ⟨2, 32, 24, 127, 8⟩ ∧
      NamedFormat.params .binary64 = ⟨2, 64, 53, 1023, 11⟩ ∧
      NamedFormat.params .binary128 = ⟨2, 128, 113, 16383, 15⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- All named formats have radix 2 ([basic.extended.fp]/1–5). -/
theorem params_radix (n : NamedFormat) : (NamedFormat.params n).radix = 2 := by
  cases n <;> rfl

/-- Every named format has at least 8 bits of precision and 16 bits of
storage (Table [basic.extended.fp]). -/
theorem params_precision_ge (n : NamedFormat) : 8 ≤ (NamedFormat.params n).precision := by
  cases n <;> decide

theorem params_storageWidth_ge (n : NamedFormat) : 16 ≤ (NamedFormat.params n).storageWidth := by
  cases n <;> decide

/-- The five parameter tuples are pairwise distinct, so the named types are
distinct types. -/
theorem params_injective (n m : NamedFormat) (h : NamedFormat.params n = NamedFormat.params m) :
    n = m := by
  cases n <;> cases m <;> simp_all [NamedFormat.params]

/-! ## Support for the named types ([basic.extended.fp]/1–5) -/

/-- The floating-point literal suffixes of [basic.extended.fp]/1–5. -/
inductive FPSuffix where
  /-- `f16`, `F16` ([basic.extended.fp]/1). -/
  | f16 | F16
  /-- `f32`, `F32` ([basic.extended.fp]/2). -/
  | f32 | F32
  /-- `f64`, `F64` ([basic.extended.fp]/3). -/
  | f64 | F64
  /-- `f128`, `F128` ([basic.extended.fp]/4). -/
  | f128 | F128
  /-- `bf16`, `BF16` ([basic.extended.fp]/5). -/
  | bf16 | BF16
  deriving Repr, DecidableEq, Inhabited

/-- The suffixes whose support is tied to a named type. -/
def NamedFormat.suffixes : NamedFormat → List FPSuffix
  | .binary16 => [.f16, .F16]
  | .binary32 => [.f32, .F32]
  | .binary64 => [.f64, .F64]
  | .binary128 => [.f128, .F128]
  | .bfloat16 => [.bf16, .BF16]

/-- Every named type has exactly the two suffixes of its clause. -/
theorem suffixes_two (n : NamedFormat) : ∃ a b, a ≠ b ∧ NamedFormat.suffixes n = [a, b] := by
  cases n <;> exact ⟨_, _, by decide, rfl⟩

/-- The predefined macro name tied to a named type ([cpp.predefined]). -/
def NamedFormat.macro : NamedFormat → String
  | .binary16 => "STDCPP_FLOAT16_T"
  | .binary32 => "STDCPP_FLOAT32_T"
  | .binary64 => "STDCPP_FLOAT64_T"
  | .binary128 => "STDCPP_FLOAT128_T"
  | .bfloat16 => "STDCPP_BFLOAT16_T"

/-- The type alias declared in header `<stdfloat>` for a named type
([stdfloat.syn]). -/
def NamedFormat.alias : NamedFormat → String
  | .binary16 => "std::float16_t"
  | .binary32 => "std::float32_t"
  | .binary64 => "std::float64_t"
  | .binary128 => "std::float128_t"
  | .bfloat16 => "std::bfloat16_t"

/-- The ISO C interchange type name corresponding to a named format
([basic.extended.fp]/7); `bfloat16` has none. -/
def NamedFormat.isoCName : NamedFormat → Option String
  | .binary16 => some "_Float16"
  | .binary32 => some "_Float32"
  | .binary64 => some "_Float64"
  | .binary128 => some "_Float128"
  | .bfloat16 => none

/-- [basic.extended.fp]/1–5: an implementation's support of the named
extended floating-point types. Each of the five clauses has the shape "if the
implementation supports an extended floating-point type whose properties are
specified by <format>, then the alias names such a type, the macro is defined
and the suffixes are supported". -/
structure ExtFPSupport where
  /-- The properties (format parameters) of each extended floating-point type
  the implementation supports ([basic.fundamental]). -/
  format : Fundamental → Option IsoFloatFormat
  /-- Every extended floating-point type has some format. -/
  format_extFloat : ∀ i, ∃ F, format (.extFloat i) = some F
  /-- Only extended floating-point types carry a format. -/
  format_only_extFloat : ∀ f F, format f = some F → ∃ i, f = .extFloat i
  /-- The type named by the alias `std::floatNN_t` in `<stdfloat>`, if the
  implementation supports a type with the format's properties. -/
  alias : NamedFormat → Option Fundamental
  /-- The alias names an extended floating-point type with exactly the
  properties of the named format ([basic.extended.fp]/1–5). -/
  alias_format : ∀ n f, alias n = some f → format f = some (NamedFormat.params n)
  /-- The alias is declared exactly when such a type is supported: if any
  supported type has the format's properties, the alias names one such. -/
  alias_complete : ∀ n f, format f = some (NamedFormat.params n) → (alias n).isSome
  /-- The macro `STDCPP_FLOATNN_T` is defined ([cpp.predefined]). -/
  macroDefined : NamedFormat → Prop
  /-- The macro is defined exactly when the alias is declared. -/
  macro_iff : ∀ n, macroDefined n ↔ (alias n).isSome
  /-- The floating-point literal suffixes supported by the implementation
  ([lex.fcon]). -/
  suffixSupported : FPSuffix → Prop
  /-- Exactly the suffixes of the named types that are supported are
  supported. -/
  suffix_iff : ∀ n s, s ∈ NamedFormat.suffixes n → (suffixSupported s ↔ (alias n).isSome)

/-- The implementation supports the named type `n`: the alias is declared. -/
def ExtFPSupport.supports (S : ExtFPSupport) (n : NamedFormat) : Prop := (S.alias n).isSome = true

/-- [basic.extended.fp]/1–5: the alias, the macro and both suffixes of a
named type go hand in hand. -/
theorem ExtFPSupport.supports_iff_macro (S : ExtFPSupport) (n : NamedFormat) :
    S.supports n ↔ S.macroDefined n := (S.macro_iff n).symm.trans (Iff.rfl)

theorem ExtFPSupport.supports_iff_suffix (S : ExtFPSupport) (n : NamedFormat) :
    S.supports n ↔ ∀ s ∈ NamedFormat.suffixes n, S.suffixSupported s := by
  unfold ExtFPSupport.supports
  constructor
  · intro h s hs; exact (S.suffix_iff n s hs).mpr h
  · intro h
    obtain ⟨a, b, hab, hl⟩ := suffixes_two n
    have ha : a ∈ NamedFormat.suffixes n := by rw [hl]; exact List.mem_cons_self
    have : (S.alias n).isSome = true := (S.suffix_iff n a ha).mp (h a ha)
    exact this

/-- The suffixes of two different named types are different, so support of
one named type says nothing about the suffixes of another. -/
theorem suffixes_disjoint (n m : NamedFormat) (h : n ≠ m) :
    ∀ s ∈ NamedFormat.suffixes n, s ∉ NamedFormat.suffixes m := by
  cases n <;> cases m <;> simp_all [NamedFormat.suffixes]

/-- Distinct named formats have distinct parameters. -/
theorem params_ne (n m : NamedFormat) (h : n ≠ m) :
    NamedFormat.params n ≠ NamedFormat.params m := fun he => h (params_injective n m he)

/-- Two named types with different parameters name different types. -/
theorem ExtFPSupport.alias_injective (S : ExtFPSupport) (n m : NamedFormat) (hne : n ≠ m) :
    ∀ f g, S.alias n = some f → S.alias m = some g → f ≠ g := by
  intro f g hf hg hfg
  have h1 := S.alias_format n f hf
  have h2 := S.alias_format m g hg
  rw [← hfg] at h2
  exact params_ne n m hne (Option.some.inj (h1.symm.trans h2))

/-- A supported named type is an extended floating-point type. -/
theorem ExtFPSupport.alias_isExtFloat (S : ExtFPSupport) (n : NamedFormat) (f : Fundamental)
    (h : S.alias n = some f) : ∃ i, f = .extFloat i :=
  S.format_only_extFloat f _ (S.alias_format n f h)

/-- The parameters of a supported named type are those of its format and
its storage splits as the note of [basic.extended.fp]/6 says. -/
theorem ExtFPSupport.alias_storage_partition (S : ExtFPSupport) (n : NamedFormat)
    (f : Fundamental) (h : S.alias n = some f) :
    ∃ F, S.format f = some F ∧ F.storageWidth = 1 + F.exponentWidth + F.significandBits := by
  refine ⟨NamedFormat.params n, S.alias_format n f h, ?_⟩
  exact table_storage_partition n

/-- [basic.extended.fp]/7 (Recommended): any names the implementation provides
for the extended floating-point types in addition to those in `<stdfloat>`
should be chosen to increase compatibility and the interoperability with the
interchange types `_Float16`, `_Float32`, `_Float64` and `_Float128` of
ISO C H.2.2. `additional n` is the extra name (if any) for the type named by
`n`. -/
def RecommendedExtFPNames (additional : NamedFormat → Option String) : Prop :=
  ∀ n, additional n = NamedFormat.isoCName n

/-- Using exactly the ISO C interchange names as the additional names
satisfies the recommendation. -/
theorem isoCNames_recommended : RecommendedExtFPNames NamedFormat.isoCName := fun _ => rfl

/-- The recommendation constrains only the ISO-named formats; `bfloat16` has
no ISO C counterpart, so any additional name for it is compatible with the
recommendation in the weak sense that it is unconstrained. -/
theorem recommended_bfloat16_unconstrained (additional : NamedFormat → Option String)
    (h : RecommendedExtFPNames additional) : additional .bfloat16 = none := h .bfloat16

/-- [basic.fundamental]/13: since negative and positive infinity are representable
in ISO/IEC 60559 formats, a named extended floating-point type supported by
the implementation represents both infinities, so all real numbers (but not
infinity or NaN) lie within its range of representable values. -/
structure NamedTypesHaveInfinities (S : ExtFPSupport) (F : FloatValueSets) (R : FloatRange F O) where
  /-- Every supported named type represents both infinities. -/
  named_infinities : ∀ n t, S.alias n = some t → R.negInf t = true ∧ R.posInf t = true

/-- A supported named type represents both infinities and they are values of
the type. -/
theorem NamedTypesHaveInfinities.named_values (S : ExtFPSupport) (F : FloatValueSets)
    (R : FloatRange F O) (H : NamedTypesHaveInfinities S F R) (n : NamedFormat) (t : Fundamental)
    (h : S.alias n = some t) : F.values t .negInf ∧ F.values t .posInf :=
  ⟨R.inf_values t (H.named_infinities n t h).1, R.posInf_values t (H.named_infinities n t h).2⟩

end CppStd.Basic.Part04
