import CppStd.Strings.Part03.Basic

/-!
# [basic.string.hash] Hash support and [basic.string.literals] the `s`
suffix for `basic_string` literals
-/

namespace CppStd.Strings.Part03

/-! ### Hash support -/

/-- The character types whose `basic_string` specializations have a
`hash` specialization ([basic.string.hash]). -/
inductive StringKind where
  /-- `basic_string<char, char_traits<char>, A>` (`string`) -/
  | char
  /-- `basic_string<char8_t, char_traits<char8_t>, A>` (`u8string`) -/
  | char8
  /-- `basic_string<char16_t, char_traits<char16_t>, A>` (`u16string`) -/
  | char16
  /-- `basic_string<char32_t, char_traits<char32_t>, A>` (`u32string`) -/
  | char32
  /-- `basic_string<wchar_t, char_traits<wchar_t>, A>` (`wstring`) -/
  | wchar
  deriving Repr, DecidableEq, Inhabited

/-- The `basic_string` typedef name for each kind. -/
def StringKind.name : StringKind → String
  | .char => "string"
  | .char8 => "u8string"
  | .char16 => "u16string"
  | .char32 => "u32string"
  | .wchar => "wstring"

/-- The five `hash` specializations of [basic.string.hash]. -/
def hashSpecializations : List StringKind := [.char, .char8, .char16, .char32, .wchar]

#guard hashSpecializations.length = 5
#guard hashSpecializations.map StringKind.name = ["string", "u8string", "u16string", "u32string", "wstring"]

/-- A hash function: the value `hash<T>()(t)` depends only on the value. -/
def HashFn (α : Type u) := List α → Nat

/-- [basic.string.hash]/1: if `S` is one of these string types, `SV` is
the corresponding string view type and `s` is an object of type `S`, then
`hash<S>()(s) == hash<SV>()(SV(s))`. -/
theorem hash_string_eq_hash_view (_k : StringKind) (h : HashFn α) (s : BasicString α) :
    h s.chars = h s.toView := rfl

/-- Hashing is compatible with equality of strings. -/
theorem hash_congr (h : HashFn α) (s t : BasicString α) (hst : s = t) : h s.chars = h t.chars := by
  rw [hst]

/-! ### The `s` suffix -/

/-- The literal operator `operator""s` ([basic.string.literals]) is
declared for each of the five character types. -/
inductive LiteralKind where
  /-- `constexpr string operator""s(const char* str, size_t len);` -/
  | char
  /-- `constexpr u8string operator""s(const char8_t* str, size_t len);` -/
  | char8
  /-- `constexpr u16string operator""s(const char16_t* str, size_t len);` -/
  | char16
  /-- `constexpr u32string operator""s(const char32_t* str, size_t len);` -/
  | char32
  /-- `constexpr wstring operator""s(const wchar_t* str, size_t len);` -/
  | wchar
  deriving Repr, DecidableEq, Inhabited

/-- Returns: `string{str, len}` — the first `len` characters of `str`. -/
def literalS (str : List α) (len : Nat) : BasicString α := ⟨str.take len⟩

theorem literalS_chars (str : List α) (len : Nat) : (literalS str len).chars = str.take len := rfl

theorem literalS_size_le (str : List α) (len : Nat) : (literalS str len).size ≤ len := by
  simp only [literalS_chars, BasicString.size]
  exact List.length_take_le _ _

theorem literalS_eq (str : List α) (h : str.length ≤ len) : literalS str len = ⟨str⟩ :=
  congrArg _ (List.take_of_length_le h)

/-- The five `operator""s` declarations. -/
def literalDeclarations : List (LiteralKind × String) :=
  [ (.char, "string"), (.char8, "u8string"), (.char16, "u16string"), (.char32, "u32string"), (.wchar, "wstring") ]

#guard literalDeclarations.length = 5

/-- [basic.string.literals]/6 (note): the suffix `s` is also used for
`chrono::duration` literals denoting seconds; there is no conflict because
duration suffixes apply to numeric literals and string suffixes to string
literals. -/
inductive LiteralOperand where
  /-- A numeric literal (`1s` is `chrono::seconds`). -/
  | number
  /-- A string literal (`"ab"s` is a `string`). -/
  | string
  deriving Repr, DecidableEq, Inhabited

/-- Which overload set the suffix `s` selects: durations for numbers,
`basic_string` for strings. -/
def suffixSTarget : LiteralOperand → String
  | .number => "chrono::duration"
  | .string => "basic_string"

#guard suffixSTarget .number ≠ suffixSTarget .string

/-! ### Examples -/

#guard (literalS "abc".toList 3).chars = "abc".toList
#guard (literalS "abcdef".toList 2).chars = "ab".toList
#guard (literalS "abc".toList 10) = ⟨"abc".toList⟩

end CppStd.Strings.Part03
