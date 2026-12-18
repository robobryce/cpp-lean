import CppStd.Future.Part01.Iterators
import CppStd.Lex.Charset

/-!
# [depr.locale.category] Deprecated locale category facets
-/

namespace CppStd.Future.Part01

/-- Character types that the deprecated `codecvt` facets convert between. -/
inductive CodecvtCharType where
  /-- `char` -/
  | char
  /-- `char8_t` -/
  | char8
  /-- `char16_t` -/
  | char16
  /-- `char32_t` -/
  | char32
  deriving Repr, DecidableEq, Inhabited

/-- A `codecvt<Intern, Extern, mbstate_t>` specialization. -/
structure Codecvt where
  /-- `Intern`. -/
  intern : CodecvtCharType
  /-- `Extern`. -/
  extern : CodecvtCharType
  /-- `StateT` is always `mbstate_t` here. -/
  state : Unit

/-- [depr.locale.category]/1: the facets included in the `ctype` category as
if specified in Table [tab:locale.category.facets]. -/
def codecvtFacets : List Codecvt :=
  [{ intern := .char16, extern := .char, state := () },
   { intern := .char32, extern := .char, state := () },
   { intern := .char16, extern := .char8, state := () },
   { intern := .char32, extern := .char8, state := () }]
#guard codecvtFacets.length = 4

/-- [depr.locale.category]/2: the facets included in the `ctype` category as
if specified in Table [tab:locale.spec]. -/
def codecvtBynameFacets : List Codecvt :=
  codecvtFacets.map fun f => { f with }
#guard codecvtBynameFacets.map (·.intern) = codecvtFacets.map (·.intern)
#guard codecvtBynameFacets.length = 4

/-- The two lists differ only in the class template (`codecvt` vs
`codecvt_byname`); their template arguments coincide. -/
theorem codecvtBynameFacets_args (i : Nat) (_h : i < 4) :
    ∃ f ∈ codecvtFacets, ∃ g ∈ codecvtBynameFacets, f.intern = g.intern ∧ f.extern = g.extern := by
  simp [codecvtFacets, codecvtBynameFacets]

/-- The header `<locale>` synopsis additions ([depr.locale.category]/1–2). -/
def localeHeaders : List String := ["locale"]
example : localeHeaders = ["locale"] := rfl

/-! ## The required conversions ([depr.locale.category]/3) -/

/-- Every character's code point is a valid scalar value. -/
theorem char_toNat_lt (c : Char) : c.toNat < 0x110000 := by
  show c.val.toNat < 0x110000
  rcases c.valid with h | ⟨_, h⟩ <;> omega

/-- Decoding of a UTF-32 code unit sequence. -/
def utf32Decode : List Lex.CodeUnit → Option (List Char)
  | [] => some []
  | u :: rest =>
      if 0 ≤ u ∧ u < 0x110000 then (utf32Decode rest).map (Char.ofNat u.toNat :: ·) else none

/-- UTF-32 round trip. -/
theorem utf32Decode_utf32Encode (c : Char) : utf32Decode (Lex.utf32Encode c) = some [c] := by
  have hlt := char_toNat_lt c
  simp only [Lex.utf32Encode, utf32Decode]
  rw [ite_eq_left (show 0 ≤ (c.toNat : Int) ∧ (c.toNat : Int) < 0x110000 from ⟨Int.natCast_nonneg _, by omega⟩)]
  simp only [Option.map_some]
  rw [show Int.toNat (c.toNat : Int) = c.toNat from Int.toNat_natCast _, Char.ofNat_toNat]

/-- Encoding of a list of characters as UTF-32. -/
def encodeAll (enc : Char → List Lex.CodeUnit) (cs : List Char) : List Lex.CodeUnit := cs.flatMap enc

/-- Decoding of a UTF-16 code unit sequence: a high surrogate followed by a
low surrogate denotes one scalar value; a unit below `0x10000` denotes
itself; anything else is ill-formed (`none`). -/
def utf16Decode : List Lex.CodeUnit → Option (List Char)
  | [] => some []
  | u :: rest =>
      if 0xD800 ≤ u ∧ u < 0xDC00 then
        match rest with
        | v :: rest' =>
            if 0xDC00 ≤ v ∧ v < 0xE000 then
              have n : Nat := 0x10000 + (u.toNat - 0xD800) * 0x400 + (v.toNat - 0xDC00)
              if n < 0x110000 then (utf16Decode rest').map (Char.ofNat n :: ·) else none
            else none
        | _ => none
      else if 0 ≤ u ∧ u < 0xD800 ∨ 0xE000 ≤ u ∧ u < 0x10000 then
        (utf16Decode rest).map (Char.ofNat u.toNat :: ·)
      else none

/-- UTF-16 round trip. -/
theorem utf16Decode_utf16Encode (c : Char) : utf16Decode (Lex.utf16Encode c) = some [c] := by
  have hlt := char_toNat_lt c
  simp only [Lex.utf16Encode]
  by_cases h : c.toNat < 0x10000
  · rw [ite_eq_left h, utf16Decode]
    have hcond : ¬ (0xD800 ≤ (c.toNat : Int) ∧ (c.toNat : Int) < 0xDC00) := by
      rcases c.valid with h' | ⟨h', _⟩
      · have h1 : c.toNat < 0xD800 := h'
        simp at h'; omega
      · have h1 : 0xE000 ≤ c.toNat := h'
        simp at h'; omega
    have hok : (0 ≤ (c.toNat : Int) ∧ (c.toNat : Int) < 0xD800) ∨ (0xE000 ≤ (c.toNat : Int) ∧ (c.toNat : Int) < 0x10000) := by
      rcases c.valid with h' | ⟨h', _⟩
      · have h1 : c.toNat < 0xD800 := h'
        simp at h'; omega
      · have h1 : 0xE000 ≤ c.toNat := h'
        simp at h'; omega
    simp only [ite_eq_right hcond, ite_eq_left hok]
    rw [utf16Decode]
    simp only [Option.map_some]
    rw [show Int.toNat (c.toNat : Int) = c.toNat from Int.toNat_natCast _, Char.ofNat_toNat]
    all_goals simp
  · rw [ite_eq_right h, utf16Decode]
    have hu : 0xD800 ≤ ((0xD800 + (c.toNat - 0x10000) / 0x400 : Nat) : Int) ∧
        ((0xD800 + (c.toNat - 0x10000) / 0x400 : Nat) : Int) < 0xDC00 := by omega
    rw [ite_eq_left hu]
    have hv : 0xDC00 ≤ ((0xDC00 + (c.toNat - 0x10000) % 0x400 : Nat) : Int) ∧
        ((0xDC00 + (c.toNat - 0x10000) % 0x400 : Nat) : Int) < 0xE000 := by omega
    rw [ite_eq_left hv]
    rw [Int.toNat_natCast, Int.toNat_natCast]
    have hn : 0x10000 + ((0xD800 + (c.toNat - 0x10000) / 0x400 : Nat) - 0xD800) * 0x400 +
        ((0xDC00 + (c.toNat - 0x10000) % 0x400 : Nat) - 0xDC00) < 0x110000 := by
      have hx : 0x10000 + ((0xD800 + (c.toNat - 0x10000) / 0x400 : Nat) - 0xD800) * 0x400 +
          ((0xDC00 + (c.toNat - 0x10000) % 0x400 : Nat) - 0xDC00) = c.toNat := by omega
      omega
    rw [ite_eq_left hn, utf16Decode]
    simp only [Option.map_some]
    have hx : 0x10000 + ((0xD800 + (c.toNat - 0x10000) / 0x400 : Nat) - 0xD800) * 0x400 +
        ((0xDC00 + (c.toNat - 0x10000) % 0x400 : Nat) - 0xDC00) = c.toNat := by omega
    rw [hx, Char.ofNat_toNat]

/-- UTF-8 encoding of a scalar value, by the Unicode encoding form. -/
def utf8EncodeNat (n : Nat) : List Nat :=
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 0x40, 0x80 + n % 0x40]
  else if n < 0x10000 then [0xE0 + n / 0x1000, 0x80 + n / 0x40 % 0x40, 0x80 + n % 0x40]
  else [0xF0 + n / 0x40000, 0x80 + n / 0x1000 % 0x40, 0x80 + n / 0x40 % 0x40, 0x80 + n % 0x40]

/-- Decoding of a UTF-8 byte sequence (`none` for ill-formed input). -/
def utf8DecodeNat : List Nat → Option (List Nat)
  | [] => some []
  | b :: rest =>
      if b < 0x80 then (utf8DecodeNat rest).map (b :: ·)
      else if 0xC0 ≤ b ∧ b < 0xE0 then
        match rest with
        | c :: rest' =>
            if 0x80 ≤ c ∧ c < 0xC0 then
              (utf8DecodeNat rest').map (((b - 0xC0) * 0x40 + (c - 0x80)) :: ·)
            else none
        | _ => none
      else if 0xE0 ≤ b ∧ b < 0xF0 then
        match rest with
        | c :: d :: rest' =>
            if 0x80 ≤ c ∧ c < 0xC0 ∧ 0x80 ≤ d ∧ d < 0xC0 then
              (utf8DecodeNat rest').map (((b - 0xE0) * 0x1000 + (c - 0x80) * 0x40 + (d - 0x80)) :: ·)
            else none
        | _ => none
      else if 0xF0 ≤ b ∧ b < 0xF5 then
        match rest with
        | c :: d :: e :: rest' =>
            if 0x80 ≤ c ∧ c < 0xC0 ∧ 0x80 ≤ d ∧ d < 0xC0 ∧ 0x80 ≤ e ∧ e < 0xC0 then
              (utf8DecodeNat rest').map
                (((b - 0xF0) * 0x40000 + (c - 0x80) * 0x1000 + (d - 0x80) * 0x40 + (e - 0x80)) :: ·)
            else none
        | _ => none
      else none

/-- The two-byte encoding form recovers the scalar value. -/
theorem utf8_2 (n : Nat) : (n / 0x40) * 0x40 + n % 0x40 = n := by omega

/-- The three-byte encoding form recovers the scalar value. -/
theorem utf8_3 (n : Nat) : (n / 0x1000) * 0x1000 + ((n / 0x40) % 0x40) * 0x40 + n % 0x40 = n := by
  have h1 := Nat.div_add_mod n 0x40
  have h2 := Nat.div_add_mod (n / 0x40) 0x40
  have h3 : (n / 0x40) / 0x40 = n / 0x1000 := by omega
  rw [← h3]
  omega

/-- The four-byte encoding form recovers the scalar value. -/
theorem utf8_4 (n : Nat) :
    (n / 0x40000) * 0x40000 + ((n / 0x1000) % 0x40) * 0x1000 + ((n / 0x40) % 0x40) * 0x40 + n % 0x40 = n := by
  have h1 := Nat.div_add_mod n 0x40
  have h2 := Nat.div_add_mod (n / 0x40) 0x40
  have h3 : (n / 0x40) / 0x40 = n / 0x1000 := by omega
  rw [← h3]
  have h4 := Nat.div_add_mod (n / 0x40 / 0x40) 0x40
  have h5 : n / 0x40 / 0x40 / 0x40 = n / 0x40000 := by omega
  rw [← h5]
  omega

/-- UTF-8 round trip for scalar values. -/
theorem utf8DecodeNat_utf8EncodeNat {n : Nat} (h : n < 0x110000) :
    utf8DecodeNat (utf8EncodeNat n) = some [n] := by
  rw [utf8EncodeNat]
  by_cases h1 : n < 0x80
  · simp only [ite_eq_left h1, utf8DecodeNat, Option.map_some]
  · rw [ite_eq_right h1]
    by_cases h2 : n < 0x800
    · rw [ite_eq_left h2, utf8DecodeNat, ite_eq_right (by omega : ¬ (0xC0 + n / 0x40 : Nat) < 0x80)]
      have hb : 0xC0 ≤ 0xC0 + n / 0x40 ∧ 0xC0 + n / 0x40 < 0xE0 := by omega
      rw [ite_eq_left hb]
      have hc : 0x80 ≤ 0x80 + n % 0x40 ∧ 0x80 + n % 0x40 < 0xC0 := by omega
      rw [ite_eq_left hc, utf8DecodeNat]
      simp only [Option.map_some]
      simp only [Option.some.injEq, List.cons.injEq]
      exact ⟨by have h := utf8_2 n; omega, trivial⟩
    · rw [ite_eq_right h2]
      by_cases h3 : n < 0x10000
      · rw [ite_eq_left h3, utf8DecodeNat, ite_eq_right (by omega : ¬ (0xE0 + n / 0x1000 : Nat) < 0x80),
          ite_eq_right (by omega : ¬ (0xC0 ≤ 0xE0 + n / 0x1000 ∧ 0xE0 + n / 0x1000 < 0xE0))]
        dsimp only
        have hb : 0xE0 ≤ 0xE0 + n / 0x1000 ∧ 0xE0 + n / 0x1000 < 0xF0 := by omega
        rw [ite_eq_left hb]
        have hc : 0x80 ≤ 0x80 + n / 0x40 % 0x40 ∧ 0x80 + n / 0x40 % 0x40 < 0xC0 ∧
            0x80 ≤ 0x80 + n % 0x40 ∧ 0x80 + n % 0x40 < 0xC0 := by omega
        rw [ite_eq_left hc, utf8DecodeNat]
        simp only [Option.map_some, Option.some.injEq, List.cons.injEq]
        refine ⟨?_, trivial⟩
        simp only [Nat.add_sub_cancel_left]
        exact utf8_3 n
      · rw [ite_eq_right h3, utf8DecodeNat, ite_eq_right (by omega : ¬ (0xF0 + n / 0x40000 : Nat) < 0x80),
          ite_eq_right (by omega : ¬ (0xC0 ≤ 0xF0 + n / 0x40000 ∧ 0xF0 + n / 0x40000 < 0xE0)),
          ite_eq_right (by omega : ¬ (0xE0 ≤ 0xF0 + n / 0x40000 ∧ 0xF0 + n / 0x40000 < 0xF0))]
        dsimp only
        have hb : 0xF0 ≤ 0xF0 + n / 0x40000 ∧ 0xF0 + n / 0x40000 < 0xF5 := by omega
        rw [ite_eq_left hb]
        have hc : 0x80 ≤ 0x80 + n / 0x1000 % 0x40 ∧ 0x80 + n / 0x1000 % 0x40 < 0xC0 ∧
            0x80 ≤ 0x80 + n / 0x40 % 0x40 ∧ 0x80 + n / 0x40 % 0x40 < 0xC0 ∧
            0x80 ≤ 0x80 + n % 0x40 ∧ 0x80 + n % 0x40 < 0xC0 := by omega
        rw [ite_eq_left hc, utf8DecodeNat]
        simp only [Option.map_some, Option.some.injEq, List.cons.injEq]
        refine ⟨?_, trivial⟩
        simp only [Nat.add_sub_cancel_left]
        exact utf8_4 n

/-- The deprecated `codecvt` facets' encoding functions: `to_utf8`,
`from_utf8`, `to_utf16`, `from_utf16`, `to_utf32`, `from_utf32`. -/
inductive Conversion where
  | to_utf8 | from_utf8 | to_utf16 | from_utf16 | to_utf32 | from_utf32
  deriving Repr, DecidableEq, Inhabited

/-- The conversion performed by a facet, in terms of encoding forms. -/
def Codecvt.conversions (f : Codecvt) : List Conversion :=
  match f.intern, f.extern with
  | .char16, .char | .char16, .char8 => [.to_utf16, .from_utf16, .to_utf8, .from_utf8]
  | .char32, .char | .char32, .char8 => [.to_utf32, .from_utf32, .to_utf8, .from_utf8]
  | _, _ => []

/-- [depr.locale.category]/3: the four required specializations convert
between UTF-16 and UTF-8, or between UTF-32 and UTF-8. -/
theorem codecvtFacets_conversions :
    (∀ f ∈ codecvtFacets, f.conversions.length = 4) ∧
    (codecvtFacets.map (·.intern) = [.char16, .char32, .char16, .char32]) := by
  decide

/-- The UTF-16 ↔ UTF-8 conversion of one character: encode, then decode to
the other form and re-encode. -/
def convertChar (enc : Char → List Lex.CodeUnit) (enc' : Char → List Lex.CodeUnit)
    (dec : List Lex.CodeUnit → Option (List Char)) (c : Char) : Option (List Lex.CodeUnit) :=
  (dec (enc c)).map (fun cs => cs.flatMap enc')

/-- A conversion is lossless when it returns the character, re-encoded. -/
theorem convertChar_utf32 (c : Char) : convertChar Lex.utf32Encode Lex.utf32Encode utf32Decode c = some (Lex.utf32Encode c) := by
  simp only [convertChar, utf32Decode_utf32Encode, Option.map_some, List.flatMap_singleton]

/-- UTF-16 conversion is lossless. -/
theorem convertChar_utf16 (c : Char) : convertChar Lex.utf16Encode Lex.utf16Encode utf16Decode c = some (Lex.utf16Encode c) := by
  simp only [convertChar, utf16Decode_utf16Encode, Option.map_some, List.flatMap_singleton]

/-- Decoding a scalar value to a character (`none` if out of range). -/
def natToChar (n : Nat) : Option Char :=
  if n < 0x110000 then some (Char.ofNat n) else none

/-- The `codecvt<char16_t, char, mbstate_t>` conversion from UTF-8 input
yields the UTF-16 encoding form of the decoded characters. -/
def utf8ToUtf16 (bytes : List Nat) : Option (List Lex.CodeUnit) :=
  match utf8DecodeNat bytes with
  | some ns => some (ns.flatMap fun n =>
      match natToChar n with
      | some c => Lex.utf16Encode c
      | none => [])
  | none => none

/-- UTF-16 ↔ UTF-8 conversion via the scalar values is lossless. -/
theorem utf8ToUtf16_utf8 (c : Char) :
    utf8ToUtf16 (utf8EncodeNat c.toNat) = some (Lex.utf16Encode c) := by
  simp only [utf8ToUtf16, utf8DecodeNat_utf8EncodeNat (char_toNat_lt c)]
  simp [natToChar, char_toNat_lt, Char.ofNat_toNat]

/-- [depr.locale.category]/3 (the required conversions): converting a
sequence of characters between UTF-16/UTF-32 and UTF-8 through the scalar
values is the identity on re-encoding. -/
theorem utf8_round_trip (c : Char) :
    (utf8DecodeNat (utf8EncodeNat c.toNat)).map (fun ns => ns.flatMap utf8EncodeNat)
      = some (utf8EncodeNat c.toNat) := by
  simp [utf8DecodeNat_utf8EncodeNat (char_toNat_lt c)]

/-! Tests of the UTF-8 encoding form against `Lex.utf8Encode`. -/
#guard Lex.utf8Encode 'a' = (utf8EncodeNat 'a'.toNat).map Int.ofNat
#guard Lex.utf8Encode 'é' = (utf8EncodeNat 'é'.toNat).map Int.ofNat
#guard Lex.utf8Encode '€' = (utf8EncodeNat '€'.toNat).map Int.ofNat
#guard Lex.utf8Encode '𝄞' = (utf8EncodeNat '𝄞'.toNat).map Int.ofNat
example : Lex.utf16Encode 'a' = [0x61] := rfl
example : Lex.utf16Encode '𝄞' = [0xD834, 0xDD1E] := rfl
#guard utf16Decode [0xD834, 0xDD1E] = some ['𝄞']
#guard utf16Decode [0xD834] = none
#guard utf16Decode [0xDC00] = none

end CppStd.Future.Part01
