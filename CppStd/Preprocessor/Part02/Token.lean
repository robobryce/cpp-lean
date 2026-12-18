import CppStd.Lex.Token
import CppStd.Lex.Charset

/-!
# Preprocessing tokens — local model for the pragma operator

[cpp.pragma.op]/1 processes the destringized operand "through translation
phase 3 to produce preprocessing tokens". The categories of preprocessing
token are owned by [lex.pptoken] and translation phase 3 by [lex.phases]; the
unit that owns them is formalized separately, so this file gives a minimal
executable model of a preprocessing token and of phase 3 (lexing a character
sequence into preprocessing tokens), sufficient for the pragma operator.
-/

namespace CppStd.Preprocessor.Part02

open CppStd.Lex

/-! ## String literals -/

/-- `encoding-encPrefix` ([lex.ccon], [lex.string]): the optional encPrefix of a
string or character literal. -/
inductive EncodingPrefix where
  | none | u8 | u | U | L
  deriving Repr, DecidableEq, Inhabited

/-- Spelling of an `encoding-encPrefix`. -/
def EncodingPrefix.spelling : EncodingPrefix → String
  | .none => "" | .u8 => "u8" | .u => "u" | .U => "U" | .L => "L"

/-- A `string-literal` preprocessing token ([lex.string]) with its spelling:
an optional `encoding-encPrefix`, then a `plain-string-literal` or a
`raw-string` ([lex.string]). -/
structure StringLiteral where
  encPrefix : EncodingPrefix := .none
  /-- Whether the literal is a `raw-string` (`R"`). -/
  raw : Bool := false
  /-- The characters between the delimiting double-quotes, as spelled. For a
  plain string literal this is the `s-char-sequence` as written (escape
  sequences uninterpreted); for a raw string it is
  `d-char-sequence ( r-char-sequence ) d-char-sequence`. -/
  chars : List Char := []
  deriving Repr, DecidableEq, Inhabited

/-- The spelling of a string-literal token, delimiting quotes included. -/
def StringLiteral.spelling (sl : StringLiteral) : String :=
  sl.encPrefix.spelling ++ (if sl.raw then "R" else "") ++ "\"" ++ String.ofList sl.chars ++ "\""

/-- The string-literal with no encPrefix and spelling `"` ++ `chars` ++ `"`. -/
def StringLiteral.plain (chars : List Char) : StringLiteral := { chars := chars }

/-! ## Preprocessing tokens -/

/-- Minimal local model of `preprocessing-token` ([lex.pptoken]/1). The
categories `header-name`, `import-keyword`, `module-keyword` and
`export-keyword` are not modelled: a `header-name` is only recognized in
contexts owned by [lex.header]/[cpp.include], and the keyword tokens are
classified by [lex.pptoken] from identifiers. `user-defined-string-literal`
and `user-defined-character-literal` are kept distinct because the grammar of
the pragma operator requires a plain `string-literal`. -/
inductive PPTok where
  /-- `identifier`. -/
  | identifier (s : String)
  /-- `pp-number`. -/
  | ppNumber (s : String)
  /-- `character-literal`, with its spelling between the quotes. -/
  | characterLiteral (encPrefix : EncodingPrefix) (chars : List Char)
  /-- `user-defined-character-literal`. -/
  | userDefinedCharacterLiteral (encPrefix : EncodingPrefix) (chars : List Char) (suffix : String)
  /-- `string-literal`. -/
  | stringLiteral (sl : StringLiteral)
  /-- `user-defined-string-literal`. -/
  | userDefinedStringLiteral (sl : StringLiteral) (suffix : String)
  /-- `preprocessing-op-or-punc`, by spelling. -/
  | opOrPunc (s : String)
  /-- "each non-whitespace character that cannot be one of the above". -/
  | other (c : TChar)
  deriving Repr, DecidableEq, Inhabited

/-- The spelling of a preprocessing token. -/
def PPTok.spelling : PPTok → String
  | .identifier s => s
  | .ppNumber s => s
  | .characterLiteral p cs => p.spelling ++ "'" ++ String.ofList cs ++ "'"
  | .userDefinedCharacterLiteral p cs sfx =>
      p.spelling ++ "'" ++ String.ofList cs ++ "'" ++ sfx
  | .stringLiteral sl => sl.spelling
  | .userDefinedStringLiteral sl sfx => sl.spelling ++ sfx
  | .opOrPunc s => s
  | .other c => String.singleton c

instance : Coe String (List Char) := ⟨String.toList⟩

/-! ## A local model of translation phase 3 -/

/-- Characters that continue an `identifier` ([lex.name]): ASCII digits,
nondigits and underscore. -/
def isIdentifierChar (c : TChar) : Bool := isNondigit c || isDigit c

/-- Scan a delimited sequence in which a backslash escapes the next
character (an `s-char-sequence` or `c-char-sequence`). Returns the content
and the rest after the closing delimiter; `none` if the delimiter is never
reached. -/
def scanQuoted (q : TChar) : List Char → Option (List Char × List Char)
  | '\\' :: c :: rest => do
      let (body, r) ← scanQuoted q rest
      return ('\\' :: c :: body, r)
  | c :: rest =>
      if c = q then some ([], rest) else
        do
          let (body, r) ← scanQuoted q rest
          return (c :: body, r)
  | [] => none

/-- Split at the first occurrence of `c`: (before, from `c`). -/
def takeUntil (c : TChar) : List Char → List Char × List Char
  | [] => ([], [])
  | d :: rest =>
      if d = c then ([], d :: rest) else
        let (a, b) := takeUntil c rest
        (d :: a, b)

/-- Scan for a closing sequence (`closer`), returning the content before it
and the rest after it. -/
def scanCloser (closer : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
      if (c :: rest).take closer.length = closer then
        some ([], (c :: rest).drop closer.length)
      else
        do
          let (body, r) ← scanCloser closer rest
          return (c :: body, r)

/-- The head of a literal: an optional `encoding-prefix`, an optional `R`
(raw string), and the opening delimiter ([lex.string], [lex.ccon]).
Returns the prefix, whether the string is raw, the delimiter and the
remaining characters. -/
def literalHead? : List Char → Option (EncodingPrefix × Bool × Char × List Char)
  | '"' :: rest => some (.none, false, '"', rest)
  | 'u' :: '8' :: '"' :: rest => some (.u8, false, '"', rest)
  | 'u' :: '"' :: rest => some (.u, false, '"', rest)
  | 'U' :: '"' :: rest => some (.U, false, '"', rest)
  | 'L' :: '"' :: rest => some (.L, false, '"', rest)
  | '\'' :: rest => some (.none, false, '\'', rest)
  | 'u' :: '8' :: '\'' :: rest => some (.u8, false, '\'', rest)
  | 'u' :: '\'' :: rest => some (.u, false, '\'', rest)
  | 'U' :: '\'' :: rest => some (.U, false, '\'', rest)
  | 'L' :: '\'' :: rest => some (.L, false, '\'', rest)
  | 'R' :: '"' :: rest => some (.none, true, '"', rest)
  | 'u' :: '8' :: 'R' :: '"' :: rest => some (.u8, true, '"', rest)
  | 'u' :: 'R' :: '"' :: rest => some (.u, true, '"', rest)
  | 'U' :: 'R' :: '"' :: rest => some (.U, true, '"', rest)
  | 'L' :: 'R' :: '"' :: rest => some (.L, true, '"', rest)
  | _ => none

/-- After `R"` of a raw string: the `d-char-sequence` up to `(`, then the
`r-char-sequence` up to `) d-char-sequence "` ([lex.string]). -/
def rawStringBody? (cs : List Char) : Option (List Char × List Char) :=
  let (d, r) := takeUntil '(' cs
  match r with
  | '(' :: r' =>
      let closer := ')' :: d ++ ['"']
      do
        let (body, rest) ← scanCloser closer r'
        return (d ++ '(' :: body ++ closer, rest)
  | _ => none

/-- Recognize a string or character literal at the start of a character
sequence; `none` if the closing delimiter is never reached (an incomplete
preprocessing token). -/
def literal? (cs : List Char) : Option (EncodingPrefix × Bool × Char × List Char × List Char) :=
  do
    let (p, raw, q, r) ← literalHead? cs
    if raw then
      if q = '"' then
        do
          let (body, rest) ← rawStringBody? r
          return (p, raw, q, body, rest)
      else none
    else
      do
        let (body, rest) ← scanQuoted q r
        return (p, raw, q, body, rest)

/-- Continue a `pp-number` ([lex.pptoken]) after its first character `prev`:
digits, nondigits, `'`, `.`, and `+`/`-` immediately following `e`, `E`,
`p` or `P`. -/
def scanPpNumber : TChar → List Char → List Char × List Char
  | _, [] => ([], [])
  | prev, c :: rest =>
      if isDigit c || isNondigit c || c == '.' || c == '\'' ||
          ((prev == 'e' || prev == 'E' || prev == 'p' || prev == 'P') &&
            (c == '+' || c == '-')) then
        let (body, r) := scanPpNumber c rest
        (c :: body, r)
      else ([], c :: rest)

/-- Recognize a `pp-number` at the start of a character sequence. -/
def ppNumber? (cs : List Char) : Option (String × List Char) :=
  match cs with
  | '.' :: d :: rest =>
      if isDigit d then
        let (body, r) := scanPpNumber d rest
        some (String.ofList ('.' :: d :: body), r)
      else none
  | d :: rest =>
      if isDigit d then
        let (body, r) := scanPpNumber d rest
        some (String.ofList (d :: body), r)
      else none
  | [] => none

/-- The `preprocessing-operator`s and `operator-or-punctuator`s of [lex.operators]. -/
def opSpellings : List String := preprocessingOperators ++ operatorsAndPunctuators

/-- Longest element of `opSpellings` of length at most `n` at the start of
`cs`. -/
def opOfLength : Nat → List Char → Option (String × List Char)
  | 0, _ => none
  | n + 1, cs =>
      if cs.length ≥ n + 1 then
        let s := String.ofList (cs.take (n + 1))
        if s ∈ opSpellings then some (s, cs.drop (n + 1)) else opOfLength n cs
      else opOfLength n cs

/-- The longest operator spelling (at most 4 characters), if any. -/
def longestOp? (cs : List Char) : Option (String × List Char) := opOfLength 4 cs

/-- `preprocessing-op-or-punc` at the start of a character sequence, if the
next token is one: the longest sequence that could constitute a
preprocessing token, with the exceptions of [lex.pptoken]/3 for `<::` and
`[::`/`[:>`. -/
def opOrPunc? (cs : List Char) : Option (String × List Char) :=
  match cs with
  | '<' :: ':' :: ':' :: d :: _ => if d != ':' && d != '>' then some ("<", cs.drop 1) else longestOp? cs
  | '[' :: ':' :: ':' :: d :: _ => if d != ':' then some ("[", cs.drop 1) else longestOp? cs
  | '[' :: ':' :: '>' :: _ => some ("[", cs.drop 1)
  | _ => longestOp? cs

/-- Lexing mode: code, inside a `/* ... */` comment, or inside a `// ...`
comment. Comments are whitespace in translation phase 3. -/
inductive Mode where
  | code | blockComment | lineComment
  deriving Repr, DecidableEq

/-- Lex one preprocessing token from `c :: rest` (in code mode); `none` if
the sequence ends in a incomplete preprocessing token. -/
def lexToken (c : Char) (rest : List Char) : Option (PPTok × List Char) :=
  match literal? (c :: rest) with
  | some (p, raw, q, body, r) =>
      let sfx := r.takeWhile isNondigit
      let sfxRest := r.drop sfx.length
      if q = '"' then
        let sl : StringLiteral := { encPrefix := p, raw := raw, chars := body }
        if sfx.isEmpty then some (.stringLiteral sl, r) else
          some (.userDefinedStringLiteral sl (String.ofList sfx), sfxRest)
      else
        if sfx.isEmpty then some (.characterLiteral p body, r) else
          some (.userDefinedCharacterLiteral p body (String.ofList sfx), sfxRest)
  | none =>
      if literalHead? (c :: rest) |>.isSome then none
      else
        match ppNumber? (c :: rest) with
        | some (s, r) => some (.ppNumber s, r)
        | none =>
            let id := rest.takeWhile isIdentifierChar
            if isIdentifierChar c then
              some (.identifier (String.ofList (c :: id)), rest.drop id.length)
            else
              match opOrPunc? (c :: rest) with
              | some (s, r) => some (.opOrPunc s, r)
              | none => some (.other c, rest)

/-- Translation phase 3 ([lex.phases]/3) for a character sequence, as a local
model: decompose into preprocessing tokens, treating each comment and each
whitespace character as a separator. Universal-character-names are not
replaced (that is done before lexing by the owning unit). The result is
`none` if the sequence ends in an incomplete preprocessing token or an incomplete
comment. `fuel` bounds the number of tokens; it suffices that `fuel` is at
least the length of the sequence. -/
def phase3Aux : Nat → Mode → List Char → Option (List PPTok)
  | 0, _, _ => none
  | fuel + 1, .blockComment, '*' :: '/' :: rest => phase3Aux fuel .code rest
  | fuel + 1, .blockComment, _ :: rest => phase3Aux fuel .blockComment rest
  | _ + 1, .blockComment, [] => none
  | fuel + 1, .lineComment, '
' :: rest => phase3Aux fuel .code rest
  | fuel + 1, .lineComment, _ :: rest => phase3Aux fuel .lineComment rest
  | _ + 1, .lineComment, [] => some []
  | _ + 1, .code, [] => some []
  | fuel + 1, .code, c :: rest =>
      if isWhitespace c then phase3Aux fuel .code rest
      else
        match c, rest with
        | '/', '*' :: r => phase3Aux fuel .blockComment r
        | '/', '/' :: r => phase3Aux fuel .lineComment r
        | _, _ =>
            match lexToken c rest with
            | some (t, r) => (phase3Aux fuel .code r).map (t :: ·)
            | none => none

/-- Translation phase 3 of a character sequence ([lex.phases]/3). -/
def phase3 (cs : List Char) : Option (List PPTok) :=
  phase3Aux (cs.length + 1) .code cs

/-! ### Checks -/

-- comments are whitespace; new-lines separate tokens
#guard phase3 "a/* x */b // c\nd".toList = some [.identifier "a", .identifier "b", .identifier "d"]
#guard phase3 "x 1 1.5e+3 0x1p+2 .5".toList =
  some [.identifier "x", .ppNumber "1", .ppNumber "1.5e+3", .ppNumber "0x1p+2", .ppNumber ".5"]
#guard phase3 "u8\"a\\\"b\" \"c\"suf 'c' L'x' R\"d(..)d\"".toList =
  some [.stringLiteral { encPrefix := .u8, chars := "a\\\"b".toList },
        .userDefinedStringLiteral (StringLiteral.plain "c".toList) "suf",
        .characterLiteral .none "c".toList,
        .characterLiteral .L "x".toList,
        .stringLiteral { raw := true, chars := "d(..)d\"".toList }]
#guard phase3 "<:>".toList = some [.opOrPunc "<:", .opOrPunc ">"]
#guard phase3 "[:>a".toList = some [.opOrPunc "[", .opOrPunc ":>", .identifier "a"]
-- incomplete tokens and incomplete comments
#guard phase3 "\"abc".toList = none
#guard phase3 "/* abc".toList = none
#guard phase3 "R\"x(y".toList = none
-- a backslash is not an operator: it is a lone non-whitespace character
#guard phase3 "x\\".toList = some [.identifier "x", .other '\\']
#guard phase3 "".toList = some []

end CppStd.Preprocessor.Part02
