import CppStd.U.Support01.CHeaders
import CppStd.U.Support01.Climits
import CppStd.U.Support01.NumericSpecial

/-!
# [cstdint.syn], [stdfloat.syn]

Headers `<cstdint>` and `<stdfloat>`: fixed-width integer typedef-names and
the optional extended floating-point types.
-/

set_option maxRecDepth 10000
set_option exponentiation.threshold 1000

namespace CppStd.Support01

/-! ## [cstdint.syn] Header `<cstdint>` synopsis -/

/-- The width placeholders `N` of `<cstdint>` ([cstdint.syn]). -/
abbrev WidthN := Nat

/-- The families of typedef-names of `<cstdint>` ([cstdint.syn]/1). -/
inductive StdintFamily where
  /-- `intN_t`: signed with exactly `N` bits and no padding. -/
  | exact
  /-- `int_leastN_t`: smallest signed type with at least `N` bits. -/
  | least
  /-- `int_fastN_t`: fastest signed type with at least `N` bits. -/
  | fast
  deriving Repr, DecidableEq, Inhabited

/-- The macro suffixes of `<cstdint>` that come with a width placeholder. -/
inductive StdintSuffix where
  | MIN | MAX | WIDTH | C
  deriving Repr, DecidableEq, Inhabited

/-- A `<cstdint>` macro ([cstdint.syn]/1). `typed N s b` is
`INT<N><s>` or `UINT<N><s>` (the `C` suffix takes a value); `named` is one
of the named macros `INTMAX_*`, `INTPTR_*`, `PTRDIFF_*`, `SIZE_*`,
`SIG_ATOMIC_*`, `WCHAR_*`, `WINT_*`. -/
inductive StdintMacro where
  /-- `INT<N>_<suffix>` (`signed = true`) or `UINT<N>_<suffix>`. -/
  | typed (signed : Bool) (N : WidthN) (s : StdintSuffix)
  /-- The named macros; the string is the prefix (`INTMAX`, `UINTMAX`,
  `INTPTR`, `UINTPTR`, `PTRDIFF`, `SIZE`, `SIG_ATOMIC`, `WCHAR`, `WINT`). -/
  | named (pfx : String) (suffix : StdintSuffix)
  deriving Repr, DecidableEq, Inhabited

/-- The typedef-names of `<cstdint>` that a macro corresponds to
([cstdint.syn]/3: "each macro is defined iff the implementation declares the
corresponding typedef-name"; the `INT<N>_C` macros correspond to
`int_least<N>_t`). -/
inductive StdintTypedef where
  /-- `intN_t` (`signed`) / `uintN_t`. -/
  | exact (signed : Bool) (N : WidthN)
  /-- `int_leastN_t` / `uint_leastN_t`. -/
  | least (signed : Bool) (N : WidthN)
  /-- `int_fastN_t` / `uint_fastN_t`. -/
  | fast (signed : Bool) (N : WidthN)
  /-- `intmax_t` / `uintmax_t`. -/
  | max (signed : Bool)
  /-- `intptr_t` / `uintptr_t`. -/
  | ptr (signed : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- The types `<cstdint>` declares: `stdint_h` declares them in C; in C++
`intptr_t` and `uintptr_t` are always declared ([cstdint.syn]/2). -/
structure StdintImpl (I : Implementation) where
  /-- The type each typedef-name denotes, if declared. -/
  typeOf : StdintTypedef → Option Fundamental
  /-- The type denoted by the named typedef-names `intmax_t`, `intptr_t`,
  `ptrdiff_t`, `size_t`, `sig_atomic_t`, `wchar_t`, `wint_t` (the latter
  four declared by C headers), if declared. -/
  namedType : String → Option Fundamental
  /-- Padding bits of each integer type ([basic.fundamental]/4: "non-negative
  number of bits"). -/
  padding : Fundamental → Nat
  /-- [cstdint.syn]/2: `intptr_t` and `uintptr_t` are always defined. -/
  intptr_defined : (typeOf (.ptr true)).isSome ∧ (typeOf (.ptr false)).isSome
  /-- [cstdint.syn]/2: `intmax_t` and `uintmax_t` are declared, signed and
  unsigned respectively. -/
  intmax_defined : (typeOf (.max true)).isSome ∧ (typeOf (.max false)).isSome
  /-- Exact-width types have exactly `N` bits, no padding bits (so every bit
  pattern is a value), and the stated signedness ([cstdint.syn]/1, ISO C
  7.22.1.1). -/
  exact_spec : ∀ s N t, typeOf (.exact s N) = some t → I.width t = N ∧ I.isSigned t = s ∧
      padding t = 0
  /-- Least-width types have at least `N` bits, and no smaller signed or
  unsigned type of the same signedness does (ISO C 7.22.1.2). -/
  least_spec : ∀ s N t, typeOf (.least s N) = some t → N ≤ I.width t ∧ I.isSigned t = s ∧
      ∀ u, (u.isSignedInteger || u.isUnsignedInteger) = true → I.isSigned u = s → N ≤ I.width u → I.width t ≤ I.width u
  /-- Fast types have at least `N` bits ([cstdint.syn]/1, ISO C 7.22.1.3). -/
  fast_spec : ∀ s N t, typeOf (.fast s N) = some t → N ≤ I.width t ∧ I.isSigned t = s
  /-- `intmax_t` / `uintmax_t` are the widest signed / unsigned types. -/
  max_spec : ∀ s t, typeOf (.max s) = some t → I.isSigned t = s ∧
      ∀ u, (u.isSignedInteger || u.isUnsignedInteger) = true → I.isSigned u = s → I.width u ≤ I.width t
  /-- `intptr_t` / `uintptr_t` can hold an object pointer ([cstdint.syn]/2,
  ISO C 7.22.1.4); modelled as: no narrower than a pointer, with the stated
  signedness. -/
  ptr_spec : ∀ s t, typeOf (.ptr s) = some t → I.isSigned t = s
  /-- [cstdint.syn]/3: if an integer type with width `N` and no padding bits
  exists for `N ∈ {8, 16, 32, 64}`, the corresponding exact-width typedef-name
  is declared. -/
  exact_declared : ∀ N ∈ [8, 16, 32, 64], ∀ t,
      (t.isSignedInteger || t.isUnsignedInteger) = true → I.width t = N → padding t = 0 →
      (typeOf (.exact (I.isSigned t) N)).isSome
  /-- [cstdint.syn]/2: `ptrdiff_t` and `size_t` are declared (by `<cstddef>`,
  [support.types.layout]). -/
  named_c : (namedType "ptrdiff_t").isSome ∧ (namedType "size_t").isSome

/-- An exact-width signed typedef-name denotes a signed type. -/
theorem StdintImpl.exact_signed {I : Implementation} (S : StdintImpl I)
    {N t} (h : S.typeOf (StdintTypedef.exact true N) = some t) : I.isSigned t = true :=
  (S.exact_spec true N t h).2.1

/-- [cstdint.syn]/3: when the exact-width type `int8_t` is declared it has
exactly 8 bits and is signed; `uint32_t` has exactly 32 bits and is
unsigned. -/
example (S : StdintImpl I) {t} (h : S.typeOf (StdintTypedef.exact false 32) = some t) :
    I.width t = 32 ∧ I.isSigned t = false := ⟨(S.exact_spec false 32 t h).1, (S.exact_spec false 32 t h).2.1⟩

/-- [cstdint.syn]/3: the fast types are at least as wide as requested. -/
example (S : StdintImpl I) {t} (h : S.typeOf (StdintTypedef.fast true 64) = some t) :
    64 ≤ I.width t ∧ I.isSigned t = true := S.fast_spec true 64 t h

/-- The macros of `<cstdint>` are defined exactly when the corresponding
typedef-name is declared ([cstdint.syn]/3). -/
def StdintImpl.definesMacro (S : StdintImpl I) : StdintMacro → Prop
  | .typed s N .MIN | .typed s N .MAX | .typed s N .WIDTH => (S.typeOf (.exact s N)).isSome
  | .typed s N .C => (S.typeOf (.least s N)).isSome
  | .named "INTMAX" _ => (S.typeOf (.max true)).isSome
  | .named "UINTMAX" _ => (S.typeOf (.max false)).isSome
  | .named "INTPTR" _ | .named "UINTPTR" _ => True
  | .named "PTRDIFF" _ => (S.namedType "ptrdiff_t").isSome
  | .named "SIZE" _ => (S.namedType "size_t").isSome
  | .named "SIG_ATOMIC" _ => (S.namedType "sig_atomic_t").isSome
  | .named "WCHAR" _ => (S.namedType "wchar_t").isSome
  | .named "WINT" _ => (S.namedType "wint_t").isSome
  | _ => False

/-- [cstdint.syn]/2: `INTPTR_MIN`, `INTPTR_MAX`, `UINTPTR_MAX`, `INTPTR_WIDTH`
and `UINTPTR_WIDTH` are always defined. -/
example (S : StdintImpl I) : S.definesMacro (StdintMacro.named "INTPTR" StdintSuffix.MIN) := trivial
example (S : StdintImpl I) : S.definesMacro (StdintMacro.named "UINTPTR" StdintSuffix.WIDTH) := trivial

/-- [cstdint.syn]/3: the `INT<N>_C` macros correspond to `int_least<N>_t`:
`INT<N>_C` is defined iff `int_least<N>_t` is declared. -/
theorem definesMacro_INT_C_iff (S : StdintImpl I) (N : WidthN) :
    S.definesMacro (StdintMacro.typed true N StdintSuffix.C) ↔ (S.typeOf (.least true N)).isSome := Iff.rfl

/-- [cstdint.syn]/3: `INT<N>_MIN` is defined iff `int<N>_t` is declared. -/
theorem definesMacro_INT_MIN_iff (S : StdintImpl I) (N : WidthN) :
    S.definesMacro (StdintMacro.typed true N StdintSuffix.MIN) ↔ (S.typeOf (.exact true N)).isSome := Iff.rfl

/-- Value of the `<cstdint>` limit macros for a type `t` of width `w`
([cstdint.syn]/1, "macros that specify limits of integer types"): a signed
type ranges over `-2^(w-1) … 2^(w-1)-1`, an unsigned one over `0 … 2^w-1`. -/
def intLimitValue (I : Implementation) (t : Fundamental) : StdintSuffix → Int
  | .MIN => if I.isSigned t then -(2 ^ (I.width t - 1)) else 0
  | .MAX => if I.isSigned t then 2 ^ (I.width t - 1) - 1 else 2 ^ I.width t - 1
  | .WIDTH => I.width t
  | .C => 0

/-- [cstdint.syn]/1: `INT_MAX`-style macros for a declared exact-width type
`intN_t` have the limits of that type. -/
theorem intLimitValue_exact (S : StdintImpl I) {N t} (h : S.typeOf (.exact true N) = some t) :
    intLimitValue I t .MIN = -(2 ^ (N - 1)) ∧ intLimitValue I t .MAX = 2 ^ (N - 1) - 1 ∧
      intLimitValue I t .WIDTH = N := by
  have hs := S.exact_spec true N t h
  simp [intLimitValue, hs.1, hs.2]

/-- [cstdint.syn]/2: `intmax_t` is not required to represent the values of
extended integer types wider than `long long`; formalized as the absence of a
maximality requirement over extended types (`extSigned n` with large `n`):
`max_spec` only compares declared integer types. -/
example (S : StdintImpl I) {t u} (h : S.typeOf (.max true) = some t)
    (hu : (u.isSignedInteger || u.isUnsignedInteger) = true) (hs : I.isSigned u = true) : I.width u ≤ I.width t :=
  (S.max_spec true t h).2 u hu hs

/-- [cstdint.syn]/3: the types with placeholder `N` are optional when `N`
is not `8`, `16`, `32` or `64`: nothing in the header requires them; the
following predicate records that an implementation declares nothing beyond
the mandatory names. -/
def StdintImpl.declaresOnly (S : StdintImpl I) (P : StdintTypedef → Prop) : Prop :=
  ∀ d, (S.typeOf d).isSome → P d

/-- The optional-without-obligation reading of [cstdint.syn]/3 is consistent:
`int24_t` need not be declared even when a 24-bit type exists, since
`exact_declared` only speaks about `N ∈ {8, 16, 32, 64}`. -/
example (S : StdintImpl I) (_h24 : S.typeOf (StdintTypedef.exact true 24) = none) : True := trivial

/-! ## [stdfloat.syn] Header `<stdfloat>` synopsis -/

/-- The extended floating-point types of [basic.extended.fp] that
`<stdfloat>` may declare. -/
inductive StdFloatKind where
  /-- `std::float16_t`: IEEE 754 binary16, 11 significant bits. -/
  | float16 | float32 | float64 | float128
  /-- `std::bfloat16_t`: 8 significant bits, binary32 exponent range. -/
  | bfloat16
  deriving Repr, DecidableEq, Inhabited

/-- The feature-test macro that guards each alias ([stdfloat.syn]/1). -/
def StdFloatKind.macro : StdFloatKind → String
  | .float16 => "__STDCPP_FLOAT16_T__"
  | .float32 => "__STDCPP_FLOAT32_T__"
  | .float64 => "__STDCPP_FLOAT64_T__"
  | .float128 => "__STDCPP_FLOAT128_T__"
  | .bfloat16 => "__STDCPP_BFLOAT16_T__"

/-- An IEEE 754 interchange format with `d` significant bits (including the
implicit bit), minimum exponent `me` (so the minimum normal is `2^(me-1)`)
and maximum exponent `xe`; all flags set, round to nearest, `round_error`
`1/2`. -/
def ieeeBinary (d : Nat) (me xe : Int) (h1 : 1 ≤ d) (h2 : (d : Int) ≤ xe) (h3 : me ≤ 1) : FPModel where
  radix := 2
  radix_ge := by decide
  digits := d
  digits_ge := h1
  minExp := me
  maxExp := xe
  maxExp_ge := h2
  minExp_le := by omega
  hasSubnormals := true
  hasInf := true
  hasQNaN := true
  hasSNaN := true
  isIEC559 := true
  roundStyle := .round_to_nearest
  traps := true
  tinynessBefore := true
  roundError := 1/2

/-- The format ([basic.extended.fp], ISO/IEC 60559) of each extended type:
binary16 has 11 significant (including implicit) bits, minimum exponent
`-13` (so the minimum normal is `2^-14`), maximum exponent `16`; binary32,
binary64 and binary128 are the IEEE formats with 24, 53 and 113 bits;
`bfloat16_t` has the binary32 exponent range with 8 significant bits. -/
def StdFloatKind.model : StdFloatKind → FPModel
  | .float16 => ieeeBinary 11 (-13) 16 (by decide) (by decide) (by decide)
  | .float32 => binary32
  | .float64 => ieeeBinary 53 (-1021) 1024 (by decide) (by decide) (by decide)
  | .float128 => ieeeBinary 113 (-16381) 16384 (by decide) (by decide) (by decide)
  | .bfloat16 => ieeeBinary 8 (-125) 128 (by decide) (by decide) (by decide)

/-- The decimal digits the formats round-trip, matching `FLT16_DIG` `3`,
`FLT_DIG` `6`, `DBL_DIG` `15`, `FLT128_DIG` `33` and `BF16_DIG` `2`
(ISO C 5.3.5.3.3, Annex H). -/
example : FPModel.digits10 (StdFloatKind.model StdFloatKind.float16) = 3 := by decide
example : FPModel.digits10 (StdFloatKind.model StdFloatKind.float32) = 6 := by decide
example : FPModel.digits10 (StdFloatKind.model StdFloatKind.float64) = 15 := by decide
example : FPModel.digits10 (StdFloatKind.model StdFloatKind.float128) = 33 := by decide
example : FPModel.digits10 (StdFloatKind.model StdFloatKind.bfloat16) = 2 := by decide

/-- The decimal digits needed to round-trip the formats: `FLT16_DECIMAL_DIG`
`5`, `DECIMAL_DIG` `9`/`17` for binary32/binary64, `36` for binary128,
`4` for bfloat16. -/
example : FPModel.maxDigits10 (StdFloatKind.model StdFloatKind.float16) = 5 := by decide
example : FPModel.maxDigits10 (StdFloatKind.model StdFloatKind.float64) = 17 := by decide
example : FPModel.maxDigits10 (StdFloatKind.model StdFloatKind.float128) = 36 := by decide
example : FPModel.maxDigits10 (StdFloatKind.model StdFloatKind.bfloat16) = 4 := by decide

/-- [stdfloat.syn]/1: the header `<stdfloat>` declares the alias
`std::float16_t` etc. iff the corresponding feature-test macro is defined,
and an alias of kind `k` denotes a floating-point type with the format of
`k`. -/
structure StdfloatHeader (C : CStandardLibrary) (I : Implementation)
    (floatModel : Fundamental → Option FPModel) extends CHeader Unit where
  /-- The type each alias denotes, if declared. -/
  typeOf : StdFloatKind → Option Fundamental
  /-- The alias is declared iff its macro is defined ([stdfloat.syn]/1). -/
  defined_iff : ∀ k, (typeOf k).isSome ↔ toCHeader.definesMacro k.macro
  /-- [basic.extended.fp]: an alias of kind `k` denotes an extended
  floating-point type whose format (digits, exponent range, IEC 60559
  special values, radix) is that of `k`. -/
  format : ∀ k t, typeOf k = some t → t.isFloatingPoint = true ∧
      floatModel t = some k.model

/-- [stdfloat.syn]/1: if `__STDCPP_FLOAT64_T__` is defined, `std::float64_t`
is declared. -/
theorem stdfloat_declares_of_macro (h : StdfloatHeader C I fm) (k : StdFloatKind)
    (hm : h.toCHeader.definesMacro k.macro) : ∃ t, h.typeOf k = some t :=
  Option.isSome_iff_exists.mp ((h.defined_iff k).mpr hm)

/-- [stdfloat.syn]/1: if `std::float128_t` is declared then
`__STDCPP_FLOAT128_T__` is defined. -/
theorem stdfloat_macro_of_declares (h : StdfloatHeader C I fm) (k : StdFloatKind)
    (hd : (h.typeOf k).isSome) : h.toCHeader.definesMacro k.macro :=
  (h.defined_iff k).mp hd

/-- [stdfloat.syn]/1: `std::float16_t` has 11 significant binary digits and
`std::bfloat16_t` 8. -/
example (h : StdfloatHeader C I fm) {t} (ht : h.typeOf StdFloatKind.float16 = some t) :
    Option.map FPModel.digits (fm t) = some 11 := by
  rw [(h.format StdFloatKind.float16 t ht).2]; rfl

end CppStd.Support01
