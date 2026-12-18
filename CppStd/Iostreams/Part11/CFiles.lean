/-
  Copyright (c) 2026 The C++ Standard Formalization Contributors.
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-/
/-
  # C library files: [c.files] — [cinttypes.syn], [cinttypes]

  Source: [iostreams.tex] lines 19000–19158 (the end of the `iostreams` clause).

  The header `<cinttypes>` has the contents of the C header `inttypes.h`
  with the changes listed in [cinttypes]: it includes `<cstdint>` instead of
  `stdint.h`, and, if and only if `intmax_t` is an extended integer type, the
  signatures `abs(intmax_t)` and `div(intmax_t, intmax_t)` are added with the
  semantics of `imaxabs` and `imaxdiv` respectively.

  This model uses `Int` for `intmax_t` and `Nat` for `uintmax_t`. The C
  `PRI`/`SCN`/`PRIB` format macros are declarations guarded by the existence of
  the corresponding `cstdint` typedef-names; they carry no computational content
  and are recorded as a list of names.
-/
import CppStd.Core

namespace CppStd.Iostreams.Part11

/-! ## [cinttypes.syn] Header `<cinttypes>` synopsis -/

/-- `struct imaxdiv_t` ([cinttypes.syn]): the type of the result of the
`imaxdiv` function, a structure with members `quot` and `rem`. -/
structure ImaxdivT where
  quot : Int
  rem : Int
  deriving Repr, DecidableEq, Inhabited

/-- `constexpr intmax_t imaxabs(intmax_t j);` — computes the absolute value
of `j`. Returns `|j|`. -/
def imaxabs (j : Int) : Int := if j < 0 then -j else j

/-- `constexpr imaxdiv_t imaxdiv(intmax_t numer, intmax_t denom);` — computes
`numer / denom` and `numer % denom` simultaneously. If `denom` is zero the
behavior is undefined; this model returns `⟨0, numer⟩`. -/
def imaxdiv (numer denom : Int) : ImaxdivT :=
  if denom = 0 then ⟨0, numer⟩ else ⟨numer / denom, numer % denom⟩

/-- The leading decimal digits of a string, together with their count: the
maximal prefix consumed by `strtoimax` / `strtoumax` in base 10 (an optional
sign is not modelled). -/
def leadingDigits (s : String) : String × Nat :=
  let cs := s.toList.takeWhile (fun c => c.isDigit)
  (String.mk cs, cs.length)

/-- `intmax_t strtoimax(const char* nptr, char** endptr, int base);` —
converts the initial portion of the string `nptr` to an `intmax_t`. The
`endptr` argument, if not null, is set to point past the converted characters;
this model returns the value and the number of consumed characters.
Characters are modelled by strings; an empty prefix means no conversion, in
which case the value is `0` and no characters are consumed. Only base 10
digits are consumed by this model; `base` is accepted for signature
conformance. -/
def strtoimax (nptr : String) (_base : Int) : Int × Nat :=
  let digits := leadingDigits nptr
  if digits.2 = 0 then (0, 0) else (Int.ofNat (digits.1.toNat? |>.getD 0), digits.2)

/-- `uintmax_t strtoumax(const char* nptr, char** endptr, int base);` —
converts the initial portion of the string `nptr` to a `uintmax_t`. -/
def strtoumax (nptr : String) (_base : Int) : Nat × Nat :=
  let digits := leadingDigits nptr
  if digits.2 = 0 then (0, 0) else (digits.1.toNat? |>.getD 0, digits.2)

/-- `intmax_t wcstoimax(const wchar_t* nptr, wchar_t** endptr, int base);` —
wide-character version of `strtoimax`. Wide strings are modelled by `String`
(as in [support.runtime] / [strings]). -/
def wcstoimax (nptr : String) (base : Int) : Int × Nat := strtoimax nptr base

/-- `uintmax_t wcstoumax(const wchar_t* nptr, wchar_t** endptr, int base);` -/
def wcstoumax (nptr : String) (base : Int) : Nat × Nat := strtoumax nptr base

/-! ## [cinttypes] Changes relative to the C header -/

/-- The header `<cinttypes>` includes `<cstdint>` rather than `stdint.h`
([cinttypes]/1). -/
def cinttypesIncludes : List String := ["<cstdint>"]

/-- Whether `intmax_t` designates an extended integer type. When true, the
signatures `abs(intmax_t)` and `div(intmax_t, intmax_t)` are added with the
semantics of `imaxabs` and `imaxdiv` respectively ([cinttypes]/2). -/
def intmaxIsExtended : Bool := false

/-- `constexpr intmax_t abs(intmax_t);` — present if and only if
`intmaxIsExtended`; same semantics as `imaxabs`. -/
def intmaxAbs (j : Int) : Int := imaxabs j

/-- `constexpr imaxdiv_t div(intmax_t, intmax_t);` — present if and only if
`intmaxIsExtended`; same semantics as `imaxdiv`. -/
def intmaxDiv (a b : Int) : ImaxdivT := imaxdiv a b

/-- [cinttypes]/2: the added signatures have the same semantics as `imaxabs`
and `imaxdiv`. -/
theorem intmaxAbs_eq_imaxabs (j : Int) : intmaxAbs j = imaxabs j := rfl

theorem intmaxDiv_eq_imaxdiv (a b : Int) : intmaxDiv a b = imaxdiv a b := rfl

/-- The `PRI`, `SCN` and `PRIB` format macro names listed in [cinttypes]
(the `N` is a placeholder for the width). Each `PRI` macro is defined if and
only if the implementation defines the corresponding `cstdint` typedef-name;
each `SCN` macro additionally requires a suitable `fscanf` length modifier;
each `PRIB` macro is defined if and only if `fprintf` supports the `B`
conversion specifier. -/
def priMacros : List String :=
  (List.range 6).flatMap fun n =>
    let s := toString (8 * 2 ^ n)
    ["PRI", "SCN"].flatMap fun p =>
      ["d", "i", "o", "u", "x", "X"].map fun c => p ++ s ++ c

/-- `imaxdiv` on a nonzero denominator computes quotient and remainder as the
`/` and `%` operators. -/
theorem imaxdiv_eq (numer denom : Int) (h : denom ≠ 0) :
    imaxdiv numer denom = ⟨numer / denom, numer % denom⟩ := by
  simp [imaxdiv, h]

/-- `imaxabs` is nonnegative ([cinttypes.syn] semantics of `imaxabs`). -/
theorem imaxabs_nonneg (j : Int) : 0 ≤ imaxabs j := by
  unfold imaxabs
  split
  · rename_i h; exact Int.neg_nonneg_of_nonpos (Int.le_of_lt h)
  · rename_i h; omega

/-- `imaxabs` is the identity on nonnegative arguments. -/
theorem imaxabs_of_nonneg (j : Int) (h : 0 ≤ j) : imaxabs j = j := by
  unfold imaxabs
  rw [if_neg (by omega)]

/-- `imaxabs` negates negative arguments. -/
theorem imaxabs_of_neg (j : Int) (h : j < 0) : imaxabs j = -j := by
  unfold imaxabs
  rw [ite_eq_left h]

end CppStd.Iostreams.Part11
