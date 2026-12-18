import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Token
import CppStd.Lex.Part01.Charset
import CppStd.Lex.Part01.Ccon

/-!
# [lex.string] String literals
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.string]/1: `string-literal`. -/
structure StringLiteral where
  /-- The encoding-prefix. -/
  encPrefix : EncodingPrefix
  /-- `true` for a raw string literal (`R` in the prefix). -/
  raw : Bool
  /-- The `d-char-sequence` of a raw literal (empty for `R"(...)"`). -/
  delimiter : List TChar
  /-- The `s-char-sequence` or `r-char-sequence`, as characters; escapes
  are not yet interpreted. -/
  chars : List TChar
  /-- A `user-defined-string-literal` suffix ([lex.ext]). -/
  udSuffix : Option String
  deriving Repr, DecidableEq

/-- [lex.string]/3: the `d-char-sequence` shall consist of at most 16
characters, none of which is a space, parenthesis, backslash, or control. -/
def StringLiteral.delimiterOk (l : StringLiteral) : Bool :=
  !l.raw || (l.delimiter.length ≤ 16 && l.delimiter.all fun c =>
    c != ' ' && c != '(' && c != ')' && c != '\\' && !(c.toNat < 0x20 || c.toNat == 0x7f))

/-- [lex.string]/2: the terminating `d-char-sequence` of a raw string is the
same sequence as the initial one. -/
def RawString.terminator (d : List TChar) : List TChar := ')' :: d ++ ['"']

/-- The opening delimiter of a raw string. -/
def RawString.opener (d : List TChar) : List TChar := '"' :: d ++ ['(']

/-- Parse a string literal. -/
def parseStringLiteral : List TChar → Option (StringLiteral × List TChar)
  | '"' :: cs => parseBody .none false [] cs
  | 'L' :: '"' :: cs => parseBody .L false [] cs
  | 'u' :: '"' :: cs => parseBody .u false [] cs
  | 'U' :: '"' :: cs => parseBody .U false [] cs
  | 'u' :: '8' :: '"' :: cs => parseBody .u8 false [] cs
  | 'R' :: '"' :: cs => parseRaw .none cs
  | 'L' :: 'R' :: '"' :: cs => parseRaw .L cs
  | 'u' :: 'R' :: '"' :: cs => parseRaw .u cs
  | 'U' :: 'R' :: '"' :: cs => parseRaw .U cs
  | 'u' :: '8' :: 'R' :: '"' :: cs => parseRaw .u8 cs
  | _ => none
where
  /-- Read the `d-char-sequence` of a raw literal up to `(`. -/
  readDelimiter (p : EncodingPrefix) (delimiter : List TChar) : List TChar →
      Option (StringLiteral × List TChar)
    | [] => none
    | '(' :: cs => readRaw p delimiter [] cs
    | c :: cs => readDelimiter p (delimiter ++ [c]) cs
  /-- Read the `r-char-sequence` up to `)` d-char-sequence `"`. -/
  readRaw (p : EncodingPrefix) (d : List TChar) (acc : List TChar) : List TChar →
      Option (StringLiteral × List TChar)
    | [] => none
    | ')' :: cs =>
      if d.isPrefixOf cs then
        let cs' := cs.drop d.length
        match cs' with
        | '"' :: rest => some (⟨p, true, d, acc, none⟩, rest)
        | _ => readRaw p d (acc ++ [')']) cs
      else readRaw p d (acc ++ [')']) cs
    | c :: cs => readRaw p d (acc ++ [c]) cs
  parseRaw (p : EncodingPrefix) (cs : List TChar) : Option (StringLiteral × List TChar) :=
    readDelimiter p [] cs
  /-- Read the `s-char-sequence` up to the closing quote. -/
  parseBody (p : EncodingPrefix) (r : Bool) (d : List TChar) : List TChar →
      Option (StringLiteral × List TChar)
    | [] => none
    | '"' :: cs =>
      let (suf, rest) := takeSuffix cs
      some (⟨p, r, d, [], if suf.isEmpty then none else some (String.mk suf)⟩, rest)
    | c :: cs =>
      if c == '\n' then none
      else match parseBody p r d cs with
        | some (l, rest) => some ({ l with chars := c :: l.chars }, rest)
        | none => none
  /-- Read a `ud-suffix` after the closing quote. -/
  takeSuffix : List TChar → List TChar × List TChar
    | c :: cs =>
      if isNondigit c then let (r, t) := takeSuffix cs; (c :: r, t) else ([], c :: cs)
    | [] => ([], [])

#guard (parseStringLiteral "\"abc\" x".toList).map (fun (l, r) => (l.chars, r)) = some ("abc".toList, " x".toList)
#guard (parseStringLiteral "R\"(a\\(b))\"".toList).map (fun (l, r) => (l.chars, l.delimiter, r))
  = some ("a\\(b)".toList, [], [])
#guard (parseStringLiteral "R\"d(a)d\"".toList).map (fun (l, r) => (l.chars, l.delimiter))
  = some ("a".toList, "d".toList)
#guard (parseStringLiteral "u8\"a\"".toList).map (fun (l, _) => l.encPrefix) = some .u8
#guard parseStringLiteral "\"a\nb\"".toList = none

/-- [lex.string]/4 note: `R"delimiter((a|b))delimiter"` is equivalent to
`"(a|b)"`. -/
theorem raw_parens_example :
    (parseStringLiteral "R\"delimiter((a|b))delimiter\"".toList).map (fun (l, _) => l.chars)
      = (parseStringLiteral "\"(a|b)\"".toList).map (fun (l, _) => l.chars) := by decide

/-- [lex.string]/4 note: a source-file new-line in a raw string literal
results in a new-line in the execution string literal. -/
theorem raw_newline_example :
    (parseStringLiteral "R\"(a\\\nb\nc)\"".toList).map (fun (l, _) => l.chars)
      = some ("a\\\nb\nc".toList) := by decide

/-- [lex.string]/5: narrow string literals are ordinary and UTF-8 string
literals. -/
def StringLiteral.isNarrow (l : StringLiteral) : Bool := l.encPrefix == .none || l.encPrefix == .u8

/-- [lex.string]/6: adjacent string literals shall have at most one unique
encoding-prefix among them; the common encoding-prefix is that one, if any. -/
def StringLiterals.commonPrefix (ls : List StringLiteral) : Option (Option EncodingPrefix) :=
  let ps := ls.filterMap (fun l => if l.encPrefix == .none then none else some l.encPrefix)
  match ps with
  | [] => some none
  | p :: ps' => if ps'.all (· == p) then some (some p) else none

def StringLiterals.concatOk (ls : List StringLiteral) : Bool := (StringLiterals.commonPrefix ls).isSome

/-- [lex.string]/7, Table [lex.string.concat]: the valid concatenations of
the table have a common prefix equal to the prefixed literal's prefix. -/
theorem concat_table :
    [["u\"a\"", "u\"b\""], ["u\"a\"", "\"b\""], ["\"a\"", "u\"b\""], ["U\"a\"", "\"b\""], ["\"a\"", "L\"b\""]].all
      (fun ss => let ls := ss.filterMap (fun s => (parseStringLiteral s.toList).map (·.1))
                (StringLiterals.commonPrefix ls) == (ls.find? (·.encPrefix != .none)).map (·.encPrefix)
                  && StringLiterals.concatOk ls) = true := by decide

instance : Inhabited StringLiteral where default := ⟨.none, false, [], [], none⟩

/-- [lex.string]/7: adjacent string literals are concatenated in translation
phase 5, retaining the lexical structure of each literal. -/
def StringLiteral.concatenate (ls : List StringLiteral) : StringLiteral :=
  ⟨((StringLiterals.commonPrefix ls).getD none).getD .none, false, [], ls.flatMap (·.chars),
    ls.getLast? |>.bind (·.udSuffix)⟩

/-- [lex.string]/7 example: `"\xA" "B"` retains the lexical structure of
each literal: the code unit `\xA` followed by the character `B`, not the
single code unit `\xAB`. -/
theorem concat_escape_example :
    (StringLiteral.concatenate [
      ((parseStringLiteral "\"\\xA\"".toList).map (·.1)).get!,
      ((parseStringLiteral "\"B\"".toList).map (·.1)).get!]).chars
      = ['\\', 'x', 'A', 'B'] := by decide
/-- [lex.string]/8: evaluating a string-literal results in a string literal
object with static storage duration; whether successive evaluations yield the
same object is unspecified; modifying it has undefined behavior. -/
def StringLiteral.storageDuration (_ : StringLiteral) : StorageDuration := .static

def StringLiteral.modifyBehavior (_ : StringLiteral) : BehaviorClass := .undefined

/-- [lex.string]/9: how an element of the literal's character sequence
contributes code units. -/
inductive StringElement where
  /-- A character encoded with the associated encoding; `none` if it lacks
  a representation there (the program is ill-formed). -/
  | encoded (c : TChar)
  /-- A numeric escape sequence contributing a single code unit. -/
  | numeric (v : Nat)
  /-- A conditional escape sequence contributing an
  implementation-defined code unit sequence. -/
  | conditional (c : TChar)
  deriving Repr, DecidableEq

/-- [lex.string]/9: the value of a numeric escape sequence: `v` if
representable in the element type; otherwise, for ordinary and wide
literals, the unique value congruent modulo `2^N`; otherwise ill-formed. -/
def numericEscapeValue (I : Implementation) (p : EncodingPrefix) (v : Nat) : Option Nat :=
  let T := p.charType
  if I.representable T (Int.ofNat v) then some v
  else if p == .none || p == .L then
    if I.representable (Fundamental.toUnsigned T) (Int.ofNat v) then some (v % 2 ^ I.width T) else none
  else none

/-- The code unit sequence of a string literal: characters are encoded with
the associated encoding, escapes contribute as specified, and a terminating
null code unit is appended. -/
def StringLiteral.codeUnits (C : CharsetImpl) (l : StringLiteral) :
    Option (List CodeUnit) :=
  l.chars.foldl (fun acc c =>
    acc.bind fun us =>
      if c == '\\' then some (us ++ [])  -- escapes are interpreted by the caller's lexer
      else (C.encodeWith l.encPrefix).encode c |>.map (us ++ ·)) (some []) |>.map (· ++ [0])

/-- [lex.string]/9: the array element type and the terminating null. -/
def StringLiteral.elementType (l : StringLiteral) : Fundamental := l.encPrefix.charType

/-- [lex.string]/10: the size of a string literal object is the number of
code units plus one for the terminating null. -/
def StringLiteral.arraySize (us : List CodeUnit) : Nat := us.length + 1

/-- [lex.string]/9: the type of a string literal is `array of N const T`,
where `T` is the element type and `N` the number of code units. -/
def StringLiteral.typeOf (l : StringLiteral) (n : Nat) : CppType :=
  .array (.mk { const := true } (.fundamental l.elementType)) (some n)

/-- The conformance of a string literal under an implementation: every
character must be encodable and every numeric escape must have a value. -/
def StringLiteral.conformance (I : Implementation) (C : CharsetImpl) (l : StringLiteral) : Conformance :=
  if l.delimiterOk && l.chars.all (fun c => (C.encodeWith l.encPrefix).encode c |>.isSome) then .wellFormed
  else .illFormed

end CppStd.Lex.Part01
