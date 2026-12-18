import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Part01.Separate

/-!
# [lex.char], [lex.charset] Characters and character sets

The tables of [lex.charset] as data, the Unicode encoding forms as literal
encodings satisfying [lex.charset]/5, and the implementation's choice of
literal encodings.
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-! ## [lex.charset]/2: Table [lex.charset.basic] -/

/-- One row of Table [lex.charset.basic]: a single character (code point and
Unicode short name), or a contiguous range of code points written
`U+0041 .. U+005a`. The glyph column is determined by the code point. -/
inductive CharsetRow where
  /-- A single character. -/
  | char (code : Nat) (name : String)
  /-- A range of characters `lo` to `hi`, with the glyphs listed in order. -/
  | range (lo hi : Nat) (name : String)
  deriving Repr, DecidableEq

/-- The characters denoted by a row. -/
def CharsetRow.chars : CharsetRow → List TChar
  | .char c _ => [Char.ofNat c]
  | .range lo hi _ => (List.range (hi - lo + 1)).map fun i => Char.ofNat (lo + i)

/-- Table [lex.charset.basic]: the basic character set. -/
def basicCharsetTable : List CharsetRow :=
  [.char 0x0009 "character tabulation", .char 0x000b "line tabulation",
   .char 0x000c "form feed", .char 0x0020 "space", .char 0x000a "line feed",
   .char 0x0021 "exclamation mark", .char 0x0022 "quotation mark",
   .char 0x0023 "number sign", .char 0x0024 "dollar sign",
   .char 0x0025 "percent sign", .char 0x0026 "ampersand",
   .char 0x0027 "apostrophe", .char 0x0028 "left parenthesis",
   .char 0x0029 "right parenthesis", .char 0x002a "asterisk",
   .char 0x002b "plus sign", .char 0x002c "comma", .char 0x002d "hyphen-minus",
   .char 0x002e "full stop", .char 0x002f "solidus",
   .range 0x0030 0x0039 "digit zero .. nine",
   .char 0x003a "colon", .char 0x003b "semicolon", .char 0x003c "less-than sign",
   .char 0x003d "equals sign", .char 0x003e "greater-than sign",
   .char 0x003f "question mark", .char 0x0040 "commercial at",
   .range 0x0041 0x005a "latin capital letter a .. z",
   .char 0x005b "left square bracket", .char 0x005c "reverse solidus",
   .char 0x005d "right square bracket", .char 0x005e "circumflex accent",
   .char 0x005f "low line", .char 0x0060 "grave accent",
   .range 0x0061 0x007a "latin small letter a .. z",
   .char 0x007b "left curly bracket", .char 0x007c "vertical line",
   .char 0x007d "right curly bracket", .char 0x007e "tilde"]

/-- [lex.charset]/2: the table specifies exactly the 99 characters of the
basic character set. -/
theorem basicCharsetTable_chars :
    basicCharsetTable.flatMap CharsetRow.chars = basicCharset := by
  unfold basicCharsetTable basicCharset
  decide

/-- Table [lex.charset.literal]: additional control characters. -/
def literalControlTable : List (Nat × String) :=
  [(0x0000, "null"), (0x0007, "alert"), (0x0008, "backspace"),
   (0x000d, "carriage return")]

/-- The characters of Table [lex.charset.literal]. -/
def literalControlTable.chars : List TChar := literalControlTable.map fun (c, _) => Char.ofNat c

/-- [lex.charset]/3: the table's characters are the additional control
characters. -/
theorem literalControlTable_chars : literalControlTable.chars = literalControlChars := by
  simp only [literalControlTable.chars, literalControlTable, literalControlChars]
  decide

/-! ## [lex.charset]/4–5: literal encodings -/

/-- [lex.charset]/4: the type of a code unit is an integer value of a
character type. -/
structure CodeUnitType where
  /-- The character type. -/
  type : Fundamental
  is_char : type.isCharacter
  /-- The underlying integer type of the character type
  ([basic.fundamental]/11: its underlying type is an integer type). -/
  underlying : Fundamental
  underlying_int : underlying.isIntegral

/-- The kind of literal an encoding applies to. -/
inductive EncodingPrefix where
  /-- No encoding prefix: ordinary literal. -/
  | none
  /-- `L`: wide literal. -/
  | L
  /-- `u8`: UTF-8 literal. -/
  | u8
  /-- `u`: UTF-16 literal. -/
  | u
  /-- `U`: UTF-32 literal. -/
  | U
  deriving Repr, DecidableEq, Inhabited

/-- The character type of a string or character literal with the prefix. -/
def EncodingPrefix.charType : EncodingPrefix → Fundamental
  | .none => .char | .L => .wcharT | .u8 => .char8T | .u => .char16T | .U => .char32T

theorem EncodingPrefix.charType_isCharacter (p : EncodingPrefix) : p.charType.isCharacter := by
  cases p <;> decide

/-- [lex.charset]/4: the *ordinary literal encoding* applies to ordinary
character and string literals, the *wide literal encoding* to wide ones. -/
def EncodingPrefix.isOrdinary : EncodingPrefix → Bool | .none => true | _ => false
def EncodingPrefix.isWide : EncodingPrefix → Bool | .L => true | _ => false

/-! ### The Unicode encoding forms as literal encodings -/

theorem charOfNat_toNat_valid (n : Nat) (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  simp only [Char.ofNat, dite_eq_left h]
  rfl

theorem charOfNat_toNat (n : Nat) (h : n < 0xD800) : (Char.ofNat n).toNat = n :=
  charOfNat_toNat_valid n (Or.inl h)

theorem zero_toNat : ('\x00' : TChar).toNat = 0 := rfl

theorem toNat_eq_zero {c : TChar} (h : c.toNat = 0) : c = '\x00' := by
  have := Char.toNat_inj.mp (h.trans zero_toNat.symm)
  exact this

/-- The characters `0` to `9` are consecutive scalar values. -/
theorem digit_ofNat_toNat (i : Nat) (h : i < 10) :
    (Char.ofNat ('0'.toNat + i)).toNat = '0'.toNat + i := by
  refine charOfNat_toNat _ ?_
  have h0 : '0'.toNat = 48 := by decide
  omega

theorem digit_succ_toNat (i : Nat) (h : i < 9) :
    (Char.ofNat ('0'.toNat + i + 1)).toNat = '0'.toNat + i + 1 := by
  show (Char.ofNat ('0'.toNat + (i + 1))).toNat = _
  rw [digit_ofNat_toNat (i + 1) (by omega)]
  omega

/-- Injectivity of `some [_]`. -/
theorem some_singleton_inj {α} {a b : α} (h : (some [a] : Option (List α)) = some [b]) : a = b := by
  simp only [Option.some.injEq, List.cons.injEq, and_true] at h
  exact h

theorem mem_singleton_eq {α} {a b : α} (h : a ∈ [b]) : a = b := by
  simpa using h

/-- [lex.charset]/5, UTF-32: each Unicode scalar value is encoded as itself. -/
def utf32Encode (c : TChar) : Option (List CodeUnit) := some [c.toNat]

/-- [lex.charset]/5, UTF-32, as a literal encoding. -/
def utf32LiteralEncoding : LiteralEncoding where
  encode := utf32Encode
  basic_single c _ := ⟨c.toNat, rfl, Int.natCast_nonneg _⟩
  basic_injective c _ d _ h := by
    simp only [utf32Encode] at h
    exact Char.toNat_inj.mp (Int.natCast_inj.mp (some_singleton_inj (α := Int) h))
  null_zero := rfl
  zero_only_null c us h h0 := by
    simp only [utf32Encode, Option.some.injEq] at h
    subst h
    simp only [List.mem_singleton] at h0
    exact toNat_eq_zero (Int.natCast_inj.mp h0.symm)
  digits_consecutive i hi :=
    ⟨((('0'.toNat + i : Nat)) : Int), by
      simp only [utf32Encode]
      rw [digit_ofNat_toNat i (by omega)], by
      simp only [utf32Encode]
      rw [digit_succ_toNat i (by omega)]
      rfl⟩

instance : Inhabited LiteralEncoding := ⟨utf32LiteralEncoding⟩

/-- [lex.charset]/5: a locale-specific encoding of an execution character set
([character.seq]) is subject to the same constraints as a literal encoding. -/
structure ExecutionCharsets where
  /-- The implementation-defined set of locales. -/
  Locale : Type
  /-- The encoding of the execution character set in a locale. -/
  encoding : Locale → LiteralEncoding

instance : Inhabited ExecutionCharsets where default := ⟨Unit, fun _ => default⟩

/-- `(x.toNat ||| c.toNat) ≠ 0` when `c.toNat ≠ 0`. -/
theorem byte_or_nonzero (x c : UInt8) (h : c.toNat ≠ 0) : (x ||| c).toNat ≠ 0 := by
  intro hh
  have hh' : (x.toNat : Nat) ||| c.toNat = 0 := BitVec.toNat_or .. ▸ hh
  rw [Nat.or_eq_zero_iff] at hh'
  exact h hh'.2

/-- The UTF-8 encoding form of the Unicode Standard: the code units (bytes)
of `String.utf8EncodeChar`, as integers. -/
def utf8Units (c : TChar) : List CodeUnit :=
  (String.utf8EncodeChar c).map fun b => (b.toNat : CodeUnit)

theorem toUInt8_toNat_lt (v : UInt32) (h : v ≤ 127) : v.toUInt8.toNat = v.toNat := by
  have h' : v.toNat < 256 := by
    simp only [UInt32.le_iff_toNat_le, show (127 : UInt32).toNat = 127 from rfl] at h
    omega
  have e : v.toNat = v.toBitVec.toNat := rfl
  rw [show v.toUInt8.toNat = (BitVec.setWidth 8 v.toBitVec).toNat from rfl, BitVec.toNat_setWidth]
  rw [e] at h'
  simp only [Nat.reducePow, Nat.mod_eq_of_lt h']
  rfl

theorem utf8Units_ascii (c : TChar) (h : c.toNat < 0x80) : utf8Units c = [(c.toNat : CodeUnit)] := by
  have h2 : c.val ≤ 127 := by
    simp only [UInt32.le_iff_toNat_le, show (127 : UInt32).toNat = 127 from rfl, Char.toNat_val]
    omega
  simp only [utf8Units, String.utf8EncodeChar_eq_singleton (Char.utf8Size_eq_one_iff.mpr h2)]
  rw [List.map_cons, List.map_nil, toUInt8_toNat_lt _ h2]
  rfl

theorem basicLiteralCharset_ascii (c : TChar) (h : c ∈ basicLiteralCharset) : c.toNat < 0x80 := by
  have hlt : ∀ d ∈ basicLiteralCharset, d.toNat < 0x80 := by decide
  exact hlt c h

/-- Every byte of a multi-byte UTF-8 sequence is non-zero. -/
theorem utf8Units_nonnull (c : TChar) (h : 0x80 ≤ c.toNat) :
    ∀ u ∈ utf8Units c, u ≠ 0 := by
  have hsize1 : c.utf8Size ≠ 1 := by
    intro hs
    have := Char.utf8Size_eq_one_iff.mp hs
    simp only [UInt32.le_iff_toNat_le, show (127 : UInt32).toNat = 127 from rfl, Char.toNat_val] at this
    omega
  have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
  have hle := Char.utf8Size_le_four c
  have h2 : 2 ≤ c.utf8Size := by omega
  have cast_ne (b : UInt8) (hb : b.toNat ≠ 0) : (b.toNat : CodeUnit) ≠ 0 :=
    fun hh => hb (Int.natCast_inj.mp hh)
  have cont : ((c.val.toUInt8 &&& 63 ||| 128).toNat : CodeUnit) ≠ 0 :=
    cast_ne _ (byte_or_nonzero _ _ (by decide))
  have lead2 : ((c.val >>> 6).toUInt8 &&& 31 ||| 192).toNat ≠ 0 := byte_or_nonzero _ _ (by decide)
  have lead3 : ((c.val >>> 12).toUInt8 &&& 15 ||| 224).toNat ≠ 0 := byte_or_nonzero _ _ (by decide)
  have lead4 : ((c.val >>> 18).toUInt8 &&& 7 ||| 240).toNat ≠ 0 := byte_or_nonzero _ _ (by decide)
  have cont6 : ((c.val >>> 6).toUInt8 &&& 63 ||| 128).toNat ≠ 0 := byte_or_nonzero _ _ (by decide)
  have cont12 : ((c.val >>> 12).toUInt8 &&& 63 ||| 128).toNat ≠ 0 := byte_or_nonzero _ _ (by decide)
  intro u hu
  rcases Nat.lt_or_ge c.utf8Size 3 with h3 | h3
  · rw [utf8Units, String.utf8EncodeChar_eq_cons_cons (c := c) (by omega)] at hu
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil] at hu
    rcases hu with h | h | h
    · rw [h]; exact cast_ne _ lead2
    · rw [h]; exact cont
    · exact h.elim
  · rcases Nat.lt_or_ge c.utf8Size 4 with h4 | h4
    · rw [utf8Units, String.utf8EncodeChar_eq_cons_cons_cons (c := c) (by omega)] at hu
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil] at hu
      rcases hu with h | h | h | h
      · rw [h]; exact cast_ne _ lead3
      · rw [h]; exact cast_ne _ cont6
      · rw [h]; exact cont
      · exact h.elim
    · rw [utf8Units, String.utf8EncodeChar_eq_cons_cons_cons_cons (c := c) (by omega)] at hu
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil] at hu
      rcases hu with h | h | h | h | h
      · rw [h]; exact cast_ne _ lead4
      · rw [h]; exact cast_ne _ cont12
      · rw [h]; exact cast_ne _ cont6
      · rw [h]; exact cont
      · exact h.elim

theorem basic_nonneg (c : TChar) : (0 : CodeUnit) ≤ c.toNat := Int.natCast_nonneg _

/-- [lex.charset]/5, UTF-16: the UTF-16 encoding form of the Unicode
Standard, as an encoding function. -/
def utf16Encode' (c : TChar) : Option (List CodeUnit) := some (utf16Encode c)

def utf16LiteralEncoding : LiteralEncoding where
  encode := utf16Encode'
  basic_single c hc := ⟨c.toNat, by
    have h1 : c.toNat < 0x10000 := by have := basicLiteralCharset_ascii c hc; omega
    show some (utf16Encode c) = some [↑(Char.toNat c)]
    rw [utf16Encode]
    simp only [h1, ite_true], basic_nonneg _⟩
  basic_injective c hc d hd h := by
    have h1 : c.toNat < 0x10000 := by have := basicLiteralCharset_ascii c hc; omega
    have h2 : d.toNat < 0x10000 := by have := basicLiteralCharset_ascii d hd; omega
    simp only [utf16Encode', Option.some.injEq, utf16Encode, h1, h2, ite_true, List.cons.injEq, and_true,
      Int.natCast_inj] at h
    exact Char.toNat_inj.mp h
  null_zero := rfl
  zero_only_null c us h h0 := by
    rw [utf16Encode'] at h
    simp only [Option.some.injEq] at h
    subst h
    rw [utf16Encode] at h0
    split at h0
    · exact toNat_eq_zero (by
        have h2 := mem_singleton_eq (α := Int) h0
        have := Int.natCast_inj.mp h2.symm
        omega)
    · simp only [List.mem_cons, List.not_mem_nil] at h0
      rcases h0 with h0 | h0
      · exact absurd (Int.natCast_inj.mp h0.symm) (by simp)
      · rcases h0 with h0 | h0
        · exact absurd (Int.natCast_inj.mp h0.symm) (by simp)
        · exact h0.elim
  digits_consecutive i _ :=
    ⟨((('0'.toNat + i : Nat)) : Int), by
      show some (utf16Encode (Char.ofNat ('0'.toNat + i))) = some [↑(('0'.toNat + i : Nat) : Int)]
      rw [utf16Encode]
      rw [digit_ofNat_toNat i (by omega)]
      have h1 : (('0'.toNat + i : Nat)) < 0x10000 := by
        have h0 : '0'.toNat = 48 := by decide
        omega
      simp only [h1, ite_true], by
      show some (utf16Encode (Char.ofNat ('0'.toNat + i + 1))) = some [↑(('0'.toNat + i : Nat) : Int) + 1]
      rw [utf16Encode]
      rw [digit_succ_toNat i (by omega)]
      have h1 : (('0'.toNat + i + 1 : Nat)) < 0x10000 := by
        have h0 : '0'.toNat = 48 := by decide
        omega
      simp only [h1, ite_true]
      rw [Int.natCast_add, Int.natCast_one]⟩

/-- [lex.charset]/5, UTF-8: the UTF-8 encoding form of the Unicode
Standard, as an encoding function. -/
def utf8Encode' (c : TChar) : Option (List CodeUnit) := some (utf8Units c)

def utf8LiteralEncoding : LiteralEncoding where
  encode := utf8Encode'
  basic_single c hc := ⟨c.toNat, by
    show some (utf8Units c) = some [↑(Char.toNat c)]
    rw [utf8Units_ascii c (basicLiteralCharset_ascii c hc)], basic_nonneg _⟩
  basic_injective c hc d hd h := by
    rw [show utf8Encode' c = some (utf8Units c) from rfl,
      show utf8Encode' d = some (utf8Units d) from rfl] at h
    rw [utf8Units_ascii c (basicLiteralCharset_ascii c hc),
      utf8Units_ascii d (basicLiteralCharset_ascii d hd)] at h
    exact Char.toNat_inj.mp (Int.natCast_inj.mp (some_singleton_inj (α := Int) h))
  null_zero := by
    show some (utf8Units '\x00') = some [0]
    rw [utf8Units_ascii '\x00' (by decide)]
    rfl
  zero_only_null c us h h0 := by
    rw [show utf8Encode' c = some (utf8Units c) from rfl] at h
    simp only [Option.some.injEq] at h
    subst h
    by_cases hlt : c.toNat < 0x80
    · rw [utf8Units_ascii c hlt] at h0
      exact toNat_eq_zero (by
        have h2 := mem_singleton_eq (α := Int) h0
        have := Int.natCast_inj.mp h2.symm
        omega)
    · exact absurd rfl (utf8Units_nonnull c (by omega) (0 : CodeUnit) h0)
  digits_consecutive i _ :=
    ⟨((('0'.toNat + i : Nat)) : Int), by
      show some (utf8Units (Char.ofNat ('0'.toNat + i))) = some [↑(('0'.toNat + i : Nat) : Int)]
      have h1 := digit_ofNat_toNat i (by omega)
      have h2 : '0'.toNat = 48 := by decide
      have h3 : (Char.ofNat ('0'.toNat + i)).toNat < 128 := by rw [h1]; omega
      rw [utf8Units_ascii _ h3]
      rw [h1], by
      have h1 := digit_succ_toNat i (by omega)
      have h2 : '0'.toNat = 48 := by decide
      have h3 : (Char.ofNat ('0'.toNat + i + 1)).toNat < 128 := by rw [h1]; omega
      show some (utf8Units (Char.ofNat ('0'.toNat + i + 1))) = some [↑(('0'.toNat + i : Nat) : Int) + 1]
      rw [utf8Units_ascii _ h3]
      rw [h1, Int.natCast_add, Int.natCast_one]⟩

/-! ### The implementation's literal encodings -/

/-- [lex.charset]/5: the implementation-defined literal encodings and the
constraints on them. -/
structure CharsetImpl where
  /-- The ordinary literal encoding. -/
  ordinary : LiteralEncoding
  /-- The wide literal encoding. -/
  wide : LiteralEncoding
  /-- Whether the macro `__STDC_MB_MIGHT_NEQ_WC__` is defined
  ([cpp.predefined]). -/
  stdcMbMightNeqWc : Bool
  /-- Unless the macro is defined, the basic character set has the same code
  unit values in the ordinary and wide literal encodings. -/
  agree : stdcMbMightNeqWc = false → OrdinaryWideAgree ordinary wide
  /-- Locale-specific encodings of the execution character sets. -/
  execution : ExecutionCharsets
  /-- The implementation's encodings of UTF-8, UTF-16 and UTF-32 literals. -/
  utf8 : LiteralEncoding
  utf16 : LiteralEncoding
  utf32 : LiteralEncoding
  /-- A UTF-8 literal encodes each character as the Unicode Standard's UTF-8
  encoding form; likewise UTF-16 and UTF-32. -/
  utf8_standard : ∀ c, utf8.encode c = some (utf8Units c)
  utf16_standard : ∀ c, utf16.encode c = some (utf16Encode c)
  utf32_standard : ∀ c, utf32.encode c = some [(c.toNat : CodeUnit)]

instance : Inhabited CharsetImpl where
  default :=
    { ordinary := default
      wide := default
      stdcMbMightNeqWc := true
      agree := by intro h; simp at h
      execution := default
      utf8 := utf8LiteralEncoding
      utf16 := utf16LiteralEncoding
      utf32 := utf32LiteralEncoding
      utf8_standard := fun _ => rfl
      utf16_standard := fun _ => rfl
      utf32_standard := fun _ => rfl }

/-- The literal encoding associated with an encoding prefix under the
implementation's choices. -/
def CharsetImpl.letterEncoding (I : CharsetImpl) : EncodingPrefix → LiteralEncoding
  | .none => I.ordinary
  | .L => I.wide
  | .u8 => I.utf8
  | .u => I.utf16
  | .U => I.utf32

/-- Every literal encoding of the implementation encodes each element of the
basic literal character set as a single non-negative code unit, distinct
from the code unit of any other such element. -/
theorem CharsetImpl.letterEncoding_basic (I : CharsetImpl) (p : EncodingPrefix) :
    ∀ c ∈ basicLiteralCharset, ∃ u, (I.letterEncoding p).encode c = some [u] ∧ 0 ≤ u :=
  (I.letterEncoding p).basic_single

/-- UTF-8, UTF-16 and UTF-32 encode every character (no character lacks
representation in any Unicode encoding form, [lex.string]/11 note). -/
theorem CharsetImpl.unicode_total (I : CharsetImpl) :
    ∀ c, (I.letterEncoding .u8).encode c = some (utf8Units c) ∧
      (I.letterEncoding .u).encode c = some (utf16Encode c) ∧
      (I.letterEncoding .U).encode c = some [(c.toNat : CodeUnit)] :=
  fun c => ⟨I.utf8_standard c, I.utf16_standard c, I.utf32_standard c⟩

/-- [lex.charset]/5: the null character has code unit value 0 and no other
character does, in every literal encoding. -/
theorem CharsetImpl.null_zero (I : CharsetImpl) (p : EncodingPrefix) :
    (I.letterEncoding p).encode '\x00' = some [(0 : CodeUnit)] :=
  (I.letterEncoding p).null_zero

theorem CharsetImpl.zero_only_null (I : CharsetImpl) (p : EncodingPrefix) (c : TChar) (us : List CodeUnit)
    (h : (I.letterEncoding p).encode c = some us) (h0 : (0 : CodeUnit) ∈ us) : c = '\x00' :=
  (I.letterEncoding p).zero_only_null c us h h0

/-- [lex.charset]/1: the translation character set has one element per
Unicode scalar value; the basic character set is a subset of it. -/
theorem basicCharset_subset_translation (c : TChar) (h : c ∈ basicCharset) :
    c.toNat ≤ 0x10FFFF ∧ (c.toNat < 0xD800 ∨ 0xDFFF < c.toNat) := by
  have hlt : ∀ d ∈ basicCharset, d.toNat ≤ 0x10FFFF ∧ (d.toNat < 0xD800 ∨ 0xDFFF < d.toNat) := by
    decide
  exact hlt c h

end CppStd.Lex.Part01
