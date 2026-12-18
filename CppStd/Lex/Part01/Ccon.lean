import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Token
import CppStd.Lex.Part01.Charset
import CppStd.Lex.Part01.UniversalChar

/-!
# [lex.ccon] Character literals
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.ccon]/2: `escape-sequence`, with `simple-escape-sequence` resolved
to its designated character (Table [lex.ccon.esc]). -/
inductive Escape where
  /-- `\'`, `\"`, `\?`, `\\`, `\a`, `\b`, `\f`, `\n`, `\r`, `\t`, `\v`: the
  character designated by the row. -/
  | simple (c : TChar)
  /-- `\` octal digits: the value. -/
  | octal (v : Nat)
  /-- `\x` hex digits: the value. -/
  | hex (v : Nat)
  /-- A conditional escape sequence `\` followed by a member of the
  translation character set. -/
  | conditional (c : TChar)
  deriving Repr, DecidableEq

/-- [lex.ccon]/1: `c-char`. -/
inductive CChar where
  /-- Any member of the translation character set except the `'`, `\`, or
  new-line characters. -/
  | basic (c : TChar)
  /-- An escape sequence. -/
  | escape (e : Escape)
  /-- A universal-character-name. -/
  | ucn (u : UCN)
  deriving Repr, DecidableEq

/-- Table [lex.ccon.esc]: the character designated by each simple escape
sequence, as pairs (spelling character, designated character). -/
def simpleEscapeTable : List (TChar × TChar) :=
  [('\'', '\''), ('"', '"'), ('?', '?'), ('\\', '\\'), ('a', '\x07'), ('b', '\x08'),
   ('f', '\x0c'), ('n', '\n'), ('r', '\x0d'), ('t', '\t'), ('v', '\x0b')]

def simpleEscapeDesignated (c : TChar) : Option TChar := (simpleEscapeTable.lookup c)

#guard simpleEscapeDesignated 'n' = some '\n'
#guard simpleEscapeDesignated 'x' = none

/-- [lex.ccon]/1: `character-literal`. -/
structure CharLiteral where
  /-- The encoding-prefix. -/
  encPrefix : EncodingPrefix
  /-- The `c-char-sequence`. -/
  chars : List CChar
  /-- A `user-defined-character-literal` ([lex.ext]). -/
  udSuffix : Option String
  deriving Repr, DecidableEq

/-- Parse an escape sequence at the head of a character sequence. -/
def parseEscape : List TChar → Option (Escape × List TChar)
  | '\\' :: c :: cs =>
    if let some d := simpleEscapeDesignated c then some (.simple d, cs)
    else if c == 'x' then
      let (ds, rest) := takeHexDigits cs
      if ds.isEmpty then none else some (.hex (digitsValue ds), rest)
    else if isDigit c && c < '8' then
      let (oct, rest) := takeOctal (c.toNat - '0'.toNat) cs
      some (.octal oct, rest)
    else some (.conditional c, cs)
  | _ => none
where
  /-- Consume up to three octal digits in total. -/
  takeOctal (acc : Nat) : List TChar → Nat × List TChar
    | d :: ds =>
      if isDigit d && d < '8' && digitsBefore acc < 3 then
        takeOctal (acc * 8 + (d.toNat - '0'.toNat)) ds
      else (acc, d :: ds)
    | [] => (acc, [])
  digitsBefore : Nat → Nat
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | n => 3

/-- Parse a `c-char-sequence` up to the closing quote; `fuel` bounds
the number of characters consumed. -/
def parseCChars : Nat → List TChar → Option (List CChar × List TChar)
  | _, [] => none
  | 0, _ => none
  | fuel + 1, c :: cs =>
    if c == '\'' then some ([], cs)
    else if c == '\\' then
      match parseEscape (c :: cs) with
      | some (e, rest) => (parseCChars fuel rest).map fun (cc, r) => (.escape e :: cc, r)
      | none => none
    else if c == '\\' then
      match parseUCN (c :: cs) with
      | some (u, rest) => (parseCChars fuel rest).map fun (cc, r) => (.ucn u :: cc, r)
      | none => none
    else if c == '\n' then none
    else (parseCChars fuel cs).map fun (cc, r) => (.basic c :: cc, r)

/-- Parse a character literal, optionally with a user-defined suffix. -/
def parseCharLiteral : List TChar → Option (CharLiteral × List TChar)
  | '\'' :: cs => parseBody EncodingPrefix.none cs
  | 'u' :: '\'' :: cs => parseBody .u cs
  | 'U' :: '\'' :: cs => parseBody .U cs
  | 'L' :: '\'' :: cs => parseBody .L cs
  | 'u' :: '8' :: '\'' :: cs => parseBody .u8 cs
  | _ => none
where
  parseBody (p : EncodingPrefix) : List TChar → Option (CharLiteral × List TChar)
    | cs =>
      match parseCChars cs.length cs with
      | some ([], _) => none
      | some (cc, rest) =>
        let (suf, rest') := takeIdentifier rest
        some (⟨p, cc, if suf.isEmpty then none else some (String.mk suf)⟩, rest')
      | none => none
  takeIdentifier : List TChar → List TChar × List TChar
    | c :: cs =>
      if isNondigit c then
        let (r, t) := takeIdentifier cs
        (c :: r, t)
      else ([], c :: cs)
    | [] => ([], [])

#guard parseCharLiteral "u'\\n'".toList = some (⟨.u, [.escape (.simple '\n')], none⟩, [])
#guard parseCharLiteral "'a'".toList = some (⟨.none, [.basic 'a'], none⟩, [])
#guard parseCharLiteral "'\\x41'".toList = some (⟨.none, [.escape (.hex 0x41)], none⟩, [])
#guard parseCharLiteral "'\\0'".toList = some (⟨.none, [.escape (.octal 0)], none⟩, [])
#guard parseCharLiteral "'\\7'".toList = some (⟨.none, [.escape (.octal 7)], none⟩, [])
#guard parseCharLiteral "'ab'_x".toList = some (⟨.none, [.basic 'a', .basic 'b'], some "_x"⟩, [])
#guard parseCharLiteral "''".toList = none
#guard parseCharLiteral "'\n'".toList = none

/-- The literal encoding selected by an encoding-prefix. -/
def CharsetImpl.encodeWith (I : CharsetImpl) : EncodingPrefix → LiteralEncoding
  | .none => I.ordinary | .L => I.wide | .u8 => I.utf8 | .u => I.utf16 | .U => I.utf32

/-- The number of code units the literal's encoding produces for `c`, if
encodable. -/
def CharsetImpl.unitCount (I : CharsetImpl) (p : EncodingPrefix) (c : TChar) : Option Nat :=
  (I.encodeWith p).encode c |>.map (·.length)

/-- [lex.ccon]/2: the kind of value a character literal has. -/
inductive CharValueResult where
  /-- The character's encoded value in the literal's encoding. -/
  | char (v : Nat)
  /-- An implementation-defined value for a multi-character literal or a
  single character not encodable in a single code unit. -/
  | implementationDefined (v : Option Nat)
  /-- Conditionally-supported: `\` followed by a character with no
  designated meaning; the implementation defines the value. -/
  | conditional (c : TChar)
  deriving Repr, DecidableEq

/-- [lex.ccon]/2: whether a character literal has more than one `c-char`. -/
def CharLiteral.isMulti (l : CharLiteral) : Bool := l.chars.length > 1

/-- [lex.ccon]/2: the value of a character literal is implementation-defined
if it has more than one `c-char`, or if the single `c-char` does not encode
to a single code unit. -/
def CharLiteral.hasSingleUnitValue (I : CharsetImpl) (l : CharLiteral) : Bool :=
  match l.chars with
  | [.basic c] => I.unitCount l.encPrefix c == some 1
  | [.escape (.simple c)] => I.unitCount l.encPrefix c == some 1
  | [.escape (.octal _)] => true
  | [.escape (.hex _)] => true
  | [.escape (.conditional _)] => false
  | [.ucn _] => true
  | _ => false

/-- [lex.ccon]/2: a numeric escape sequence's value shall be representable
in the corresponding unsigned type. -/
def numericEscapeConformance (I : Implementation) (p : EncodingPrefix) (v : Nat) : Conformance :=
  if I.representable (p.charType) (Int.ofNat v) then .wellFormed else .illFormed

/-- [lex.ccon]/2: a universal-character-name designating a scalar value
whose value is not a single code unit in the literal's encoding is
ill-formed. -/
def ucnConformance (I : CharsetImpl) (p : EncodingPrefix) (u : UCN) (U : UnicodeData) : Conformance :=
  match u.designate U with
  | some c => if I.unitCount p c == some 1 then .wellFormed else .illFormed
  | none => .illFormed

/-- The conformance of a character literal ([lex.ccon]/2). -/
def CharLiteral.conformance (I : Implementation) (C : CharsetImpl) (U : UnicodeData) (l : CharLiteral) :
    Conformance :=
  match l.chars with
  | [] => .illFormed
  | [.escape (.conditional _)] => .wellFormed
  | _ =>
    if l.chars.any (fun c => match c with
        | .escape (.octal v) => numericEscapeConformance I l.encPrefix v == .illFormed
        | .escape (.hex v) => numericEscapeConformance I l.encPrefix v == .illFormed
        | .ucn u => ucnConformance C l.encPrefix u U == .illFormed
        | _ => false)
    then .illFormed
    else .wellFormed

/-- [lex.ccon]/2 note: whether a multi-character literal is enclosed by `L'`,
`u'`, `U'` or `'` determines its type ([lex.ccon]/2 Table). -/
def CharLiteral.type (l : CharLiteral) : Fundamental :=
  if l.isMulti || l.encPrefix == .none then .int
  else match l.encPrefix with
    | .u => .char16T | .U => .char32T | .L => .wcharT | .u8 => .char8T | .none => .int

#guard (parseCharLiteral "L'a'".toList).map (fun (l, _) => l.type) = some .wcharT
#guard (parseCharLiteral "'ab'".toList).map (fun (l, _) => l.type) = some .int
#guard (parseCharLiteral "u8'a'".toList).map (fun (l, _) => l.type) = some .char8T

/-- [lex.ccon]/2: a character literal composed of a single `c-char` has
type `char` if the `c-char` is a basic character; otherwise its type is the
type determined by the prefix (Table [lex.ccon]). -/
def CharLiteral.isOrdinary (l : CharLiteral) : Bool := l.encPrefix == .none && !l.isMulti

theorem ordinary_type (l : CharLiteral) (h : l.isOrdinary) : l.type = .int := by
  cases l with | mk p cs s =>
  simp only [CharLiteral.type, CharLiteral.isOrdinary] at *
  cases p <;> simp_all

end CppStd.Lex.Part01
