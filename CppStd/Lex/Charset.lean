/-!
# [lex.charset] Character sets

Draft: `source/lex.tex`, subclause [lex.charset].
-/

namespace CppStd.Lex

/-- [lex.charset]/1. An element of the *translation character set*: one
element per Unicode scalar value (an assigned abstract character, or a
distinct character for an unassigned scalar value). Lean's `Char` is exactly
a Unicode scalar value. -/
abbrev TChar := Char

/-- New-line: U+000A, per Table [lex.charset.basic]. -/
def newline : TChar := '\n'

/-- Table [lex.charset.basic]: the basic character set. -/
def basicCharset : List TChar :=
  ['\t', '\x0b', '\x0c', ' ', '\n'] ++
  "!\"#$%&'()*+,-./0123456789:;<=>?@".toList ++
  "ABCDEFGHIJKLMNOPQRSTUVWXYZ".toList ++
  "[\\]^_`".toList ++
  "abcdefghijklmnopqrstuvwxyz".toList ++
  "{|}~".toList

/-- [lex.charset]/2: "consisting of 99 characters". -/
theorem basicCharset_length : basicCharset.length = 99 := by decide

theorem basicCharset_nodup : basicCharset.Nodup := by decide

def isBasic (c : TChar) : Bool := basicCharset.contains c

/-- Table [lex.charset.literal]: additional control characters. -/
def literalControlChars : List TChar := ['\x00', '\x07', '\x08', '\r']

/-- [lex.charset]/3: the basic literal character set. -/
def basicLiteralCharset : List TChar := basicCharset ++ literalControlChars

theorem basicLiteralCharset_nodup : basicLiteralCharset.Nodup := by decide

/-- [lex.charset]/4: a code unit is an integer value of character type. -/
abbrev CodeUnit := Int

/-- [lex.charset]/5: the requirements on a literal encoding (or a
locale-specific encoding of an execution character set). An encoding maps a
character to a sequence of code units, or fails if it is not encodable. -/
structure LiteralEncoding where
  encode : TChar → Option (List CodeUnit)
  /-- Each basic literal character is a single non-negative code unit. -/
  basic_single : ∀ c ∈ basicLiteralCharset, ∃ u, encode c = some [u] ∧ 0 ≤ u
  /-- …distinct from the code unit for any other such element. -/
  basic_injective : ∀ c ∈ basicLiteralCharset, ∀ d ∈ basicLiteralCharset,
    encode c = encode d → c = d
  /-- U+0000 null is encoded as the value 0. -/
  null_zero : encode '\x00' = some [0]
  /-- No other element is encoded with a code unit of value 0. -/
  zero_only_null : ∀ c us, encode c = some us → (0 : CodeUnit) ∈ us → c = '\x00'
  /-- Each decimal digit after `0` is one greater than the previous. -/
  digits_consecutive : ∀ i : Nat, i < 9 → ∃ u,
    encode (Char.ofNat ('0'.toNat + i)) = some [u] ∧
    encode (Char.ofNat ('0'.toNat + i + 1)) = some [u + 1]

/-- [lex.charset]/5: unless `__STDC_MB_MIGHT_NEQ_WC__` is defined, the
ordinary and wide literal encodings agree on the basic character set. -/
def OrdinaryWideAgree (ordinary wide : LiteralEncoding) : Prop :=
  ∀ c ∈ basicCharset, ordinary.encode c = wide.encode c

/-- [lex.charset]/5, last sentence: UTF-32 encodes each scalar value as
itself. -/
def utf32Encode (c : TChar) : List CodeUnit := [c.toNat]

/-- UTF-16 encoding form of the Unicode Standard. -/
def utf16Encode (c : TChar) : List CodeUnit :=
  let n := c.toNat
  if n < 0x10000 then [n]
  else
    let m := n - 0x10000
    [(0xD800 + m / 0x400 : Nat), (0xDC00 + m % 0x400 : Nat)]

/-- UTF-8 encoding form of the Unicode Standard. -/
def utf8Encode (c : TChar) : List CodeUnit :=
  (String.singleton c).toUTF8.toList.map fun b => (b.toNat : Int)

/-- [lex.pptoken]/2: whitespace characters. -/
def isWhitespace (c : TChar) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\x0b' || c == '\x0c'

/-- Whitespace other than new-line. -/
def isHSpace (c : TChar) : Bool := isWhitespace c && c != '\n'

end CppStd.Lex
