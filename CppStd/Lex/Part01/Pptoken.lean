import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Integer
import CppStd.Lex.Token
import CppStd.Grammar
import CppStd.Lex.Part01.Ppnumber
import CppStd.Lex.Part01.Header
import CppStd.Lex.Part01.Operators
import CppStd.Lex.Part01.Digraph
import CppStd.Lex.Part01.Token
import CppStd.Lex.Part01.Name
import CppStd.Lex.Part01.Ccon
import CppStd.Lex.Part01.Fcon
import CppStd.Lex.Part01.String
import CppStd.Lex.Part01.Literal
import CppStd.Lex.Part01.Key

/-!
# [lex.pptoken] Preprocessing tokens
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.pptoken]/1: the kinds of preprocessing tokens. -/
inductive PpToken where
  /-- A `header-name` ([lex.header]). -/
  | headerName (h : HeaderName)
  /-- An `identifier` (including keywords, which have the lexical form of
  an identifier in phases 4–6). -/
  | identifier (s : String)
  /-- A `pp-number`. -/
  | ppNumber (s : String)
  /-- A `character-literal`, including a user-defined one. -/
  | charLiteral (s : String)
  /-- A `string-literal`, including a user-defined one. -/
  | stringLiteral (s : String)
  /-- An `operator-or-punctuator`, including the preprocessing operators
  `#` and `##` and alternative tokens. -/
  | opOrPunctuator (s : String)
  /-- Each non-whitespace character that cannot be one of the above. -/
  | other (c : TChar)
  /-- `import`, `module`, `export`: keywords with special handling in
  phase 4. -/
  | importKeyword | moduleKeyword | exportKeyword
  deriving Repr, DecidableEq

/-- The context in which a header-name may be formed ([lex.pptoken]/4). -/
inductive HeaderContext where
  /-- Not immediately after a token that allows a header-name. -/
  | none
  /-- Immediately after the `include` or `embed` preprocessing token. -/
  | afterIncludeOrEmbed
  /-- Immediately after an `import` preprocessing token at the start of a
  logical source line. -/
  | afterImport
  /-- Immediately after `__has_include(` or `__has_embed(`. -/
  | afterHasParen
  deriving Repr, DecidableEq, Inhabited

/-- Whether a header-name may be formed in this context. -/
def HeaderContext.allowsHeader : HeaderContext → Bool
  | .none => false
  | _ => true

/-- [lex.pptoken]/4: if the input begins with `'` or `"` (and a header-name
is not formed), the longest valid character-literal or string-literal is
formed; otherwise the single character `'` or `"` is a preprocessing token
by itself and the program is ill-formed. -/
def PpToken.unterminated (t : PpToken) : Bool :=
  match t with
  | .other c => c == '\'' || c == '"'
  | _ => false

/-- Scan one preprocessing token, taking the maximal munch, and return the
token and the remaining input. -/
def scanPpToken (U : UnicodeData) (ctx : HeaderContext) : List TChar →
    Option (PpToken × List TChar) := fun cs =>
  if ctx.allowsHeader then
    match parseHeaderName cs with
    | some (h, rest) => some (.headerName h, rest)
    | none => scanOther U cs
  else scanOther U cs
where
  /-- The non-header cases. -/
  scanOther (U : UnicodeData) : List TChar → Option (PpToken × List TChar)
    | [] => none
    | c :: cs =>
      if isIdentifierStart U c then
        let (id, rest) := takeIdentifier U (c :: cs)
        if rawPrefix id && rest.head? == some '"' then
          -- a raw string literal begins; if it cannot be formed the program
          -- is ill-formed ([lex.pptoken]/5 example)
          match parseStringLiteral (c :: cs) with
          | some (l, r) => some (.stringLiteral (String.ofList ((c :: cs).take ((c :: cs).length - r.length))), r)
          | none => some (.other c, rest)
        else some (keywordOrIdentifier id, rest)
      else if isDigit c || (c == '.' && (cs.head?.map (isDigit ·)).getD false) then
        (scanPpNumber U (c :: cs)).map fun (n, r) => (.ppNumber (String.ofList n), r)
      else if c == '\'' then
        some (literalOrOther (c :: cs) parseCharLiteral
          (fun _ r => String.ofList ((c :: cs).take ((c :: cs).length - r.length))) .charLiteral)
      else if c == '"' then
        some (literalOrOther (c :: cs) parseStringLiteral
          (fun _ r => String.ofList ((c :: cs).take ((c :: cs).length - r.length))) .stringLiteral)
      else match matchOperator (c :: cs) with
        | some (s, r) => some (.opOrPunctuator s, r)
        | none => some (.other c, cs)
  /-- Read an identifier: an identifier-start followed by identifier-
  continues. -/
  takeIdentifier (U : UnicodeData) : List TChar → String × List TChar
    | c :: cs =>
      if isIdentifierStart U c then
        let (s, r) := takeCont U cs
        (String.ofList (c :: s), r)
      else ("", c :: cs)
    | [] => ("", [])
  takeCont (U : UnicodeData) : List TChar → List TChar × List TChar
    | c :: cs =>
      if isIdentifierContinue U c then let (s, r) := takeCont U cs; (c :: s, r) else ([], c :: cs)
    | [] => ([], [])
  /-- The identifier spellings that can begin a raw string literal. -/
  rawPrefix (id : String) : Bool := id ∈ ["R", "LR", "uR", "UR", "u8R"]
  /-- `import`, `module`, `export` are special keywords; other keywords are
  identifiers at this phase. -/
  keywordOrIdentifier (s : String) : PpToken :=
    if s == "import" then .importKeyword else if s == "module" then .moduleKeyword
    else if s == "export" then .exportKeyword else .identifier s
  /-- Parse a literal; if it cannot be formed, the single quote character
  is a preprocessing token by itself (the program is ill-formed). -/
  literalOrOther {α : Type} (cs : List TChar) (parse : List TChar → Option (α × List TChar))
      (spelling : α → List TChar → String) (mk : String → PpToken) : PpToken × List TChar :=
    match parse cs with
    | some (l, r) => (mk (spelling l r), r)
    | none => match cs with | q :: r => (.other q, r) | [] => (.other '"', cs)

#guard scanPpToken asciiUnicode .none "abc x".toList = some (.identifier "abc", " x".toList)
#guard scanPpToken asciiUnicode .none "import x".toList = some (.importKeyword, " x".toList)
#guard scanPpToken asciiUnicode .none "0xe+foo".toList = some (.ppNumber "0xe+foo", [])
#guard scanPpToken asciiUnicode .none "1E1".toList = some (.ppNumber "1E1", [])
#guard scanPpToken asciiUnicode .none "x+++++y".toList = some (.identifier "x", "+++++y".toList)
#guard scanPpToken asciiUnicode .afterIncludeOrEmbed "<a.h>x".toList = some (.headerName (.angle "a.h".toList), "x".toList)
#guard scanPpToken asciiUnicode .none "<a.h>x".toList = some (.opOrPunctuator "<", "a.h>x".toList)
#guard scanPpToken asciiUnicode .none "'a'+1".toList = some (.charLiteral "'a'", "+1".toList)
#guard scanPpToken asciiUnicode .none "'a".toList = some (.other '\'', "a".toList)
#guard scanPpToken asciiUnicode .none "and".toList = some (.identifier "and", [])
#guard scanPpToken asciiUnicode .none "%:%:".toList = some (.opOrPunctuator "%:%:", [])
#guard scanPpToken asciiUnicode .none "@x".toList = some (.other '@', "x".toList)

/-- Whitespace between tokens ([lex.pptoken]/1) is not a preprocessing token. -/
def isSpace (c : TChar) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\x0b' || c == '\x0c'

/-- Tokenize a whole sequence, updating the header context. -/
def tokenize (U : UnicodeData) (cs : List TChar) : List PpToken :=
  go .none cs.length cs
where
  go (ctx : HeaderContext) : Nat → List TChar → List PpToken
    | _, [] => []
    | 0, _ => []
    | fuel + 1, cs =>
      let cs := cs.dropWhile isSpace
      match scanPpToken U ctx cs with
      | some (t, rest) => t :: go (nextContext t) fuel rest
      | none => []
  nextContext : PpToken → HeaderContext
    | .identifier "include" => .afterIncludeOrEmbed
    | .identifier "embed" => .afterIncludeOrEmbed
    | .identifier "__has_include" => .afterHasParen
    | .identifier "__has_embed" => .afterHasParen
    | .importKeyword => .afterImport
    | _ => .none

#guard tokenize asciiUnicode "#include <a.h>\nx".toList
  = [.opOrPunctuator "#", .identifier "include", .headerName (.angle "a.h".toList), .identifier "x"]
#guard tokenize asciiUnicode "R\"y\"".toList = [.other 'R', .stringLiteral "\"y\""]
#guard tokenize asciiUnicode "0xe+foo".toList = [.ppNumber "0xe+foo"]
#guard tokenize asciiUnicode "x+++++y".toList
  = [.identifier "x", .opOrPunctuator "++", .opOrPunctuator "++", .opOrPunctuator "+", .identifier "y"]

/-- [lex.pptoken]/5 example: `R"y"` with `R` defined as `"x"` is an
ill-formed raw string, not `"x" "y"`. -/
theorem example_R_y :
    tokenize asciiUnicode "R\"y\"".toList = [.other 'R', .stringLiteral "\"y\""] := by
  decide

/-- [lex.pptoken]/6: `0xe+foo` is one pp-number token that is not a valid
integer or floating literal; `1E1` is a valid floating literal. -/
theorem example_ppnumbers :
    parseIntegerLiteral "0xe+foo" = none ∧ parseFloatLiteral "0xe+foo".toList = none
    ∧ (parseFloatLiteral "1E1".toList).isSome := by decide

/-- [lex.pptoken]/7: `x+++++y` is parsed as `x ++ ++ + y`. -/
theorem example_max_munch :
    (tokenize asciiUnicode "x+++++y".toList).map (fun t => match t with
      | .opOrPunctuator s => s | .identifier s => s | _ => "") = ["x", "++", "++", "+", "y"] := by
  decide

/-- [lex.pptoken]/4: if a header-name can be formed, a different kind of
preprocessing token is never formed. -/
theorem header_preferred (U : UnicodeData) (ctx : HeaderContext) (h : HeaderName) (cs rest : List TChar)
    (hp : parseHeaderName cs = some (h, rest)) (hc : ctx.allowsHeader = true) :
    scanPpToken U ctx cs = some (.headerName h, rest) := by
  simp only [scanPpToken, hc, hp, if_true]

/-- Phase 6: convert a preprocessing token to a token. -/
def PpToken.toToken (U : UnicodeData) (t : PpToken) : Option Token := match t with
  | .headerName h => some (.headerName h)
  | .opOrPunctuator s => some (.operatorOrPunctuator s)
  | .importKeyword => some (.keyword "import")
  | .moduleKeyword => some (.keyword "module")
  | .exportKeyword => some (.keyword "export")
  | .identifier s =>
      if s == "true" || s == "false" then some (.literal (.boolean (s == "true")))
      else if s == "nullptr" then some (.literal .pointer)
      else if isKeyword s then some (.keyword s)
      else some (.identifier s)
  | .ppNumber s =>
      match parseIntegerLiteral s with
      | some l => some (.literal (.integer s))
      | none =>
        if match parseFloatLiteral s.toList with
          | some (_, []) => true
          | _ => false
        then some (.literal (.floating s))
        else if (scanPpNumber U s.toList) == some (s.toList, []) then
          (takeUdSuffix U s).map (fun _ => .literal (.userDefined s))
        else none
  | .charLiteral s => some (.literal (.character s))
  | .stringLiteral s => some (.literal (.string s))
  | .other c => if c == '\'' || c == '"' then none else some (.operatorOrPunctuator (String.ofList [c]))
where
  /-- Whether a prefix parses as a floating-point literal consuming all of it. -/
  isFullFloat (a : List TChar) : Bool :=
    match parseFloatLiteral a with
    | some (_, []) => true
    | _ => false
  /-- A user-defined literal: a literal followed by a `ud-suffix`. The
  longest prefix that is an integer or floating-point literal is the
  literal; the rest must be a nonempty suffix. -/
  takeUdSuffix (U : UnicodeData) (s : String) : Option String :=
    let cs := s.toList
    let rec go : Nat → Option String
      | 0 => none
      | n + 1 =>
        let (a, b) := cs.splitAt n
        if b.isEmpty then go n
        else if ((parseIntegerLiteral (String.ofList a)).isSome || isFullFloat a)
            && b.all (isIdentifierContinue U) then some (String.ofList b)
        else go n
    go cs.length

#guard (PpToken.identifier "true").toToken asciiUnicode = some (.literal (.boolean true))
#guard (PpToken.identifier "nullptr").toToken asciiUnicode = some (.literal .pointer)
#guard (PpToken.identifier "int").toToken asciiUnicode = some (.keyword "int")
#guard (PpToken.identifier "x").toToken asciiUnicode = some (.identifier "x")
#guard (PpToken.ppNumber "12").toToken asciiUnicode = some (.literal (.integer "12"))
#guard (PpToken.ppNumber "1.5").toToken asciiUnicode = some (.literal (.floating "1.5"))
#guard (PpToken.ppNumber "12_km").toToken asciiUnicode = some (.literal (.userDefined "12_km"))
#guard (PpToken.ppNumber "0xe+foo").toToken asciiUnicode = none
#guard (PpToken.other '\'').toToken asciiUnicode = none
#guard (PpToken.opOrPunctuator "and").toToken asciiUnicode = some (.operatorOrPunctuator "and")

/-- [lex.pptoken]/4: a `'` or `"` that does not begin a literal, a
non-basic character that cannot be one of the other tokens, and a
pp-number that is not a literal all make the program ill-formed. -/
def PpToken.conformance (U : UnicodeData) (t : PpToken) : Conformance :=
  if (t.toToken U).isSome then .wellFormed else .illFormed

/-- The preprocessing tokens of a source line are converted to tokens in
phase 6; every preprocessing token that is not an operator or punctuator
shall have the lexical form of a keyword, identifier, literal, or header
name. -/
def phase6 (U : UnicodeData) (ts : List PpToken) : Option (List Token) :=
  ts.mapM (·.toToken U)

#guard phase6 asciiUnicode (tokenize asciiUnicode "int x = 1;".toList)
  = some [.keyword "int", .identifier "x", .operatorOrPunctuator "=", .literal (.integer "1"), .operatorOrPunctuator ";"]

end CppStd.Lex.Part01
