import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Token
import CppStd.Lex.Integer
import CppStd.Lex.Part01.Charset

/-!
# [lex.universal.char] Universal character names
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- `universal-character-name`. -/
inductive UCN where
  /-- `\u` hex-quad -/
  | u (hex : Nat)
  /-- `\U` hex-quad hex-quad -/
  | U (hex : Nat)
  /-- `\u{` simple-hexadecimal-digit-sequence `}` -/
  | ubraced (hex : Nat)
  /-- `\N{` n-char-sequence `}` -/
  | named (name : List TChar)
  deriving Repr, DecidableEq

/-- [lex.charset]/1: whether a number is a Unicode scalar value. -/
def IsScalarValue (n : Nat) : Bool := decide (n ≤ 0x10FFFF ∧ ¬(0xD800 ≤ n ∧ n ≤ 0xDFFF))

theorem IsScalarValue.validChar (n : Nat) (h : IsScalarValue n = true) : n.isValidChar := by
  simp only [IsScalarValue, decide_eq_true_eq] at h
  omega

/-- `n-char`: any member of the translation character set except `}` or
new-line. -/
def isNChar (c : TChar) : Bool := c ≠ '}' && c ≠ '\n'

/-- The value of a sequence of hexadecimal digits, most significant first. -/
def digitsValue (ds : List Nat) : Nat := ds.foldl (fun a d => a * 16 + d) 0

theorem foldl_hex_eq (ds : List Nat) : ∀ a : Nat,
    ds.foldl (fun a d => a * 16 + d) a = a * 16 ^ ds.length + digitsValue ds := by
  induction ds with
  | nil => intro a; simp only [digitsValue, List.foldl_nil, List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
  | cons d ds ih =>
    intro a
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    rw [digitsValue, List.foldl_cons, ih (a * 16 + d), ih (0 * 16 + d),
      Nat.add_mul, Nat.mul_comm (16 ^ ds.length) 16, Nat.mul_assoc]
    simp only [Nat.zero_mul, Nat.zero_add]
    omega

theorem digitsValue_cons (d : Nat) (ds : List Nat) :
    digitsValue (d :: ds) = d * 16 ^ ds.length + digitsValue ds := by
  rw [digitsValue, List.foldl_cons, foldl_hex_eq ds]
  simp only [Nat.zero_mul, Nat.zero_add]

/-- Read exactly `n` hexadecimal digits. -/
def readHexN : Nat → List TChar → Option (List Nat × List TChar)
  | 0, cs => some ([], cs)
  | n + 1, c :: cs =>
    match digitValue c with
    | some d => (readHexN n cs).map fun (ds, r) => (d :: ds, r)
    | none => none
  | _ + 1, [] => none

/-- Take the longest prefix of hexadecimal digits. -/
def takeHexDigits : List TChar → List Nat × List TChar
  | c :: cs =>
    match digitValue c with
    | some d => let (ds, r) := takeHexDigits cs; (d :: ds, r)
    | none => ([], c :: cs)
  | [] => ([], [])

/-- Read a nonempty `simple-hexadecimal-digit-sequence`. -/
def readHexSeq (cs : List TChar) : Option (Nat × List TChar) :=
  let (ds, r) := takeHexDigits cs
  if ds.isEmpty then none else some (digitsValue ds, r)

/-- Read a `n-char-sequence`: characters up to `}`. -/
def readNCharSeq : List TChar → Option (List TChar × List TChar)
  | '}' :: r => some ([], r)
  | c :: r => if isNChar c then (readNCharSeq r).map fun (cs, rest) => (c :: cs, rest) else none
  | [] => none

theorem readHexN_cons (n : Nat) (c : TChar) (cs : List TChar) (d : Nat) (h : digitValue c = some d) :
    readHexN (n + 1) (c :: cs) = (readHexN n cs).map fun (ds, r) => (d :: ds, r) := by
  simp only [readHexN, h]

/-- [lex.universal.char]/2–3: parse a `universal-character-name` at the head
of a character sequence. -/
def parseUCN : List TChar → Option (UCN × List TChar)
  | '\\' :: 'u' :: '{' :: cs => (readHexSeq cs).bind fun (v, r) =>
      match r with
      | '}' :: r' => some (.ubraced v, r')
      | _ => none
  | '\\' :: 'N' :: '{' :: cs => (readNCharSeq cs).map fun (name, r) => (.named name, r)
  | '\\' :: 'u' :: cs => (readHexN 4 cs).map fun (ds, r) => (.u (digitsValue ds), r)
  | '\\' :: 'U' :: cs => (readHexN 8 cs).map fun (ds, r) => (.U (digitsValue ds), r)
  | _ => none

/-- The hexadecimal number designated by a `\u`, `\U` or `\u{}` name. -/
def UCN.hex : UCN → Option Nat
  | .u h => some h
  | .U h => some h
  | .ubraced h => some h
  | .named _ => none

-- [lex.universal.char]/3: the number represented by the hexadecimal digits.
#guard (parseUCN "\\u00e9".toList).map (·.1.hex) = some (some 0xe9)
#guard (parseUCN "\\U0001F600".toList).map (·.1.hex) = some (some 0x1F600)
#guard (parseUCN "\\u{7f}".toList).map (·.1.hex) = some (some 0x7f)
#guard (parseUCN "\\u{}".toList) = none
#guard (parseUCN "\\u123".toList) = none
#guard (parseUCN "\\N{LATIN SMALL LETTER A}".toList).map (·.1) = some (.named "LATIN SMALL LETTER A".toList)
#guard (parseUCN "\\N{a}".toList).map (·.2) = some ([] : List TChar)
#guard (parseUCN "\\N{a\nb}".toList) = none

/-- [lex.universal.char]/3: a `\u`, `\U` or `\u{}` name designates the
character whose Unicode scalar value is the hexadecimal number; ill-formed
if the number is not a Unicode scalar value. -/
def UCN.designateNumeric (u : UCN) : Option TChar :=
  match u.hex with
  | some n => if IsScalarValue n then some (Char.ofNat n) else none
  | none => none

theorem UCN.designateNumeric_toNat (u : UCN) (c : TChar) (h : u.designateNumeric = some c) :
    ∃ n, u.hex = some n ∧ IsScalarValue n = true ∧ c.toNat = n := by
  have numeric (n : Nat) (c : TChar) (h : (if IsScalarValue n then some (Char.ofNat n) else none) = some c) :
      ∃ m, some n = some m ∧ IsScalarValue m = true ∧ c.toNat = m := by
    split at h
    · rename_i hn; cases h; exact ⟨n, rfl, hn, charOfNat_toNat_valid n (IsScalarValue.validChar n hn)⟩
    · simp at h
  cases u with
  | named _ => simp [designateNumeric, UCN.hex] at h
  | u n => simpa only [designateNumeric, UCN.hex, Option.bind_some] using numeric n c h
  | U n => simpa only [designateNumeric, UCN.hex, Option.bind_some] using numeric n c h
  | ubraced n => simpa only [designateNumeric, UCN.hex, Option.bind_some] using numeric n c h

/-- [lex.universal.char]/4: a `named-universal-character` designates the
character with that name or name alias in the Unicode Standard. -/
def UCN.designateNamed (U : UnicodeData) : UCN → Option TChar
  | .named name => U.named (String.mk name)
  | _ => none

/-- [lex.universal.char]/1: a universal-character-name provides a way to name
any element in the translation character set using just the basic character
set. -/
def UCN.designate (U : UnicodeData) : UCN → Option TChar
  | .named name => UCN.designateNamed U (.named name)
  | uc => uc.designateNumeric

/-- [lex.universal.char]/1: a universal-character-name outside the
`c-char-sequence` or `s-char-sequence` of a character or string literal
that corresponds to a control character or to a character in the basic
character set makes the program ill-formed. -/
def UCN.validOutsideLiteral (U : UnicodeData) (u : UCN) : Conformance :=
  match u.designate U with
  | some c => if U.isControl c || isBasic c then .illFormed else .wellFormed
  | none => .illFormed

/-- Inside a literal, a universal-character-name is valid as soon as it
designates a character. -/
def UCN.conformanceInLiteral (U : UnicodeData) (u : UCN) : Conformance :=
  if (u.designate U).isSome then .wellFormed else .illFormed

/-- A named universal character whose name is not a character name or alias
is ill-formed. -/
theorem UCN.named_not_found_illFormed (U : UnicodeData) (name : List TChar)
    (h : U.named (String.mk name) = none) :
    UCN.conformanceInLiteral U (.named name) = .illFormed := by
  simp only [conformanceInLiteral, designate, designateNamed, h, Option.isSome_none]
  rfl

/-- A numeric universal character for a surrogate is ill-formed. -/
theorem UCN.surrogate_illFormed (U : UnicodeData) (n : Nat) (h : 0xD800 ≤ n ∧ n ≤ 0xDFFF) :
    UCN.conformanceInLiteral U (.u n) = .illFormed := by
  have hs : IsScalarValue n = false := by
    simp only [IsScalarValue, h.1, h.2, and_true, not_true, and_false, decide_false]
  simp only [conformanceInLiteral, designate, designateNumeric, UCN.hex, Option.bind_some, hs,
    Bool.false_eq_true, if_false, Option.isSome_none]

-- A `\u{}` name for `é` (the [lex.phases]/2 note: line splicing can form a
-- universal-character-name) designates U+00E9.
#guard UCN.designateNumeric (.ubraced 0xe9) = some 'é'
#guard UCN.designateNumeric (.u 0xD800) = none
#guard UCN.designateNumeric (.U 0x110000) = none

end CppStd.Lex.Part01
