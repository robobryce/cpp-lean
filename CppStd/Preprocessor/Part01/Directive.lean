import CppStd.Preprocessor.Part01.Macro

/-!
# Preprocessing directives ([cpp.pre]), module and import directives, and
the simple directives

This module models the phrase structure of [cpp.pre]: logical source lines,
the directive-introducing token, control lines, if-sections and groups, the
grammar of [cpp.module] and [cpp.import], and the directives whose meaning is
not macro- or condition-related ([cpp.include], [cpp.line], [cpp.error],
[cpp.pragma], [cpp.null]). Conditional inclusion and resource inclusion are in
`CppStd.Preprocessor.Part01.Cond`.
-/

namespace CppStd.Preprocessor.Part01

/-! ### Logical source lines -/

/-- Group tokens into lines: `cur` is the current line, reversed. -/
def splitLinesAux (cur : List Tok) : List Tok → List (List Tok)
  | [] => [cur.reverse]
  | t :: rest =>
    match t.ws with
    | .newline => cur.reverse :: splitLinesAux [t] rest
    | _ => splitLinesAux (t :: cur) rest

/-- The logical source lines of a token sequence: a new line starts at every
token preceded by whitespace containing a new-line character. Empty lines are
not represented. -/
def splitLines (toks : List Tok) : List (List Tok) :=
  match toks with
  | [] => []
  | t :: rest => splitLinesAux [t] rest

@[simp] theorem splitLines_nil : splitLines [] = [] := rfl

theorem splitLinesAux_flatten (cur : List Tok) (toks : List Tok) :
    (splitLinesAux cur toks).flatten = cur.reverse ++ toks := by
  induction toks generalizing cur with
  | nil => simp [splitLinesAux]
  | cons t rest ih =>
    simp only [splitLinesAux]
    by_cases h : t.ws = Ws.newline
    · simp [h, ih, List.flatten_cons]
    · simp [h, ih, List.flatten_cons]

/-- Every token is in some line, and the lines concatenate back to the input. -/
theorem splitLines_flatten (toks : List Tok) : (splitLines toks).flatten = toks := by
  cases toks with
  | nil => simp
  | cons t rest => simpa [splitLines] using splitLinesAux_flatten [t] rest

/-- No line is empty. -/
theorem splitLines_ne_nil (cur : List Tok) (hcur : cur ≠ []) (toks : List Tok) :
    ∀ l ∈ splitLinesAux cur toks, l ≠ [] := by
  induction toks generalizing cur with
  | nil => simp [splitLinesAux, hcur]
  | cons t rest ih =>
    simp only [splitLinesAux]
    by_cases h : t.ws = Ws.newline
    · simp only [splitLinesAux, h, List.mem_cons]
      intro l hl
      cases hl with
      | inl e => exact fun h => hcur (List.reverse_eq_nil_iff.1 (e ▸ h))
      | inr m => exact ih [t] (by simp) l m
    · simpa [h] using ih (t :: cur) (by simp)

theorem splitLines_ne_nil' (toks : List Tok) : ∀ l ∈ splitLines toks, l ≠ [] := by
  cases toks with
  | nil => simp
  | cons t rest => simpa [splitLines] using splitLines_ne_nil [t] (List.cons_ne_nil _ _) rest

/-- The lines after the first do not depend on the first token of the current line. -/
theorem splitLinesAux_tail (toks : List Tok) : ∀ (a : Tok) (cur : List Tok),
    (splitLinesAux (a :: cur) toks).tail = (splitLinesAux cur toks).tail := by
  induction toks with
  | nil => intro a cur; simp [splitLinesAux]
  | cons b rest ih =>
    intro a cur
    cases hb : b.ws with
    | newline => simp [splitLinesAux, hb, List.tail_cons]
    | _ =>
      simp only [splitLinesAux, hb]
      rw [ih b (a :: cur), ih a cur]
      exact (ih b cur).symm

/-- The first line of `splitLinesAux (xs ++ [a]) toks` starts with `a`. -/
theorem splitLinesAux_head (toks : List Tok) : ∀ (xs : List Tok) (a : Tok),
    ∃ l r, splitLinesAux (xs ++ [a]) toks = l :: r ∧ l.head? = some a := by
  induction toks with
  | nil =>
    intro xs a
    refine ⟨(xs ++ [a]).reverse, [], rfl, ?_⟩
    cases xs <;> simp
  | cons b rest ih =>
    intro xs a
    cases hb : b.ws with
    | newline =>
      simp only [splitLinesAux, hb]
      refine ⟨(xs ++ [a]).reverse, splitLinesAux [b] rest, rfl, ?_⟩
      cases xs <;> simp
    | _ => simpa [splitLinesAux, hb] using ih (b :: xs) a

/-- Every line of `splitLinesAux [a] toks` starts with a token preceded by a
new-line, provided `a` is. -/
theorem splitLinesAux_all_ws (toks : List Tok) : ∀ (a : Tok) (ha : a.ws = Ws.newline),
    ∀ l ∈ splitLinesAux [a] toks, l.head?.map (·.ws) = some .newline := by
  induction toks with
  | nil =>
    intro a ha l hl
    rw [List.mem_singleton.mp hl]
    simp [ha]
  | cons b rest ih =>
    intro a ha l hl
    cases hb : b.ws with
    | newline =>
      simp only [splitLinesAux, hb, List.mem_cons] at hl
      rcases hl with rfl | hm
      · simp [ha]
      · exact ih b hb l hm
    | _ =>
      obtain ⟨l₀, r, he, hh⟩ := splitLinesAux_head rest [b] a
      simp only [splitLinesAux, hb] at hl
      have he' : splitLinesAux [b, a] rest = l₀ :: r := he
      rw [he'] at hl
      rcases List.mem_cons.mp hl with rfl | hm
      · rw [hh]
        simp [ha]
      · have hm' : l ∈ (splitLinesAux [b, a] rest).tail := by rw [he']; exact hm
        have htl : (splitLinesAux [b, a] rest).tail = (splitLinesAux [a] rest).tail :=
          splitLinesAux_tail rest b [a]
        rw [htl] at hm'
        match h : splitLinesAux [a] rest with
        | [] => simp [h] at hm'
        | x :: xs =>
          rw [h] at hm'
          simp only [List.tail_cons] at hm'
          have ih' := ih a ha
          rw [h] at ih'
          exact ih' l (List.mem_cons_of_mem _ hm')

/-- The first token of every line but the first starts with new-line whitespace. -/
theorem splitLines_ws (t : Tok) (rest : List Tok) :
    ∀ l ∈ (splitLinesAux [t] rest).tail, l.head?.map (·.ws) = some .newline := by
  induction rest generalizing t with
  | nil => simp [splitLinesAux]
  | cons a rest ih =>
    cases ha : a.ws with
    | newline =>
      simp only [splitLinesAux, ha, List.tail_cons]
      exact splitLinesAux_all_ws rest a ha
    | _ =>
      have htl := splitLinesAux_tail rest a [t]
      simp only [splitLinesAux, ha] at htl ⊢
      exact fun l hl => ih t l (htl ▸ hl)

/-! ### The directive-introducing token ([cpp.pre]/2) -/

/-- The tokens that may immediately follow `import` on the same logical source
line for it to introduce a directive: a header-name (a `<`, or a string-literal,
which is what a `"..."` header-name is lexed as), an identifier or `:`. -/
def afterImportOK (t : Tok) : Bool :=
  match t.tok with
  | .headerName _ _ => true
  | .stringLiteral _ => true
  | .identifier _ => true
  | .operator "<" | .operator ":" => true
  | _ => false

/-- The tokens that may immediately follow `module`. -/
def afterModuleOK (t : Tok) : Bool :=
  match t.tok with
  | .identifier _ => true
  | .operator ":" | .operator ";" => true
  | _ => false

/-- [cpp.pre]/2: the line begins with a directive-introducing token: `#`, or
`import` (resp. `module`) immediately followed by a header-name, `<`,
identifier or `:` (resp. identifier, `:` or `;`), or `export` immediately
followed by one of those two forms. -/
def introducesDirective (line : List Tok) : Bool :=
  -- `k` followed by a token accepted by `ok`
  let startsWithKeyword (k : String) (ok : Tok → Bool) (l : List Tok) : Bool :=
    match l with
    | t :: n :: _ => t.isIdent k && ok n
    | _ => false
  match line with
  | [] => false
  | t :: rest =>
    if t.isOp "#" then true
    else if t.isIdent "export" then
      startsWithKeyword "import" afterImportOK rest || startsWithKeyword "module" afterModuleOK rest
    else startsWithKeyword "import" afterImportOK (t :: rest)
      || startsWithKeyword "module" afterModuleOK (t :: rest)

#guard introducesDirective (tokList ["#", "define", "X", "1"])
#guard introducesDirective (tokList ["import", "<", "a.h", ">"])
-- (a string-literal after `import` is not a header-name token)
#guard introducesDirective (tokList ["module", ";"])
#guard introducesDirective (tokList ["export", "module", "M", ";"])
#guard introducesDirective (tokList ["export", "module", "a", ".", "b", ":part"])
#guard !introducesDirective (tokList ["export", "import"])
#guard !introducesDirective (tokList ["import", "5"])
#guard !introducesDirective (tokList ["using", "module", "=", "int", ";"])
#guard !introducesDirective (tokList ["module", "+", "1"])
#guard !introducesDirective (tokList ["export", "import", "5", ";"])
#guard introducesDirective (tokList ["export", "import", ":", "x"])
#guard introducesDirective (tokList ["import", "\"a.h\"", ";"])

/-- [cpp.pre]/7: the only whitespace between the preprocessing tokens of a
directive, from just after the directive-introducing token to the end of the
line, is space and character tabulation (including spaces that replaced
comments); other whitespace characters (form feed, vertical tabulation) make
the line ill-formed. The whitespace before the first token is not part of the
directive. -/
def directiveWsOK (line : List Tok) : Bool :=
  line.drop 1 |>.all (fun t => t.ws == .none || t.ws == .blank)

/-- Tokens without whitespace, as in `tokList`, satisfy the whitespace rule. -/
theorem directiveWsOK_tokList (ss : List String) : directiveWsOK (tokList ss) = true := by
  rw [directiveWsOK, tokList]
  refine List.all_eq_true.mpr ?_
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hx)
  simp

/-- A form feed between the directive name and its tokens violates the rule. -/
theorem directiveWsOK_formFeed :
    directiveWsOK (tokList ["#", "define"] ++ [{ ws := .other, tok := .identifier "X" }]) = false := by
  simp [directiveWsOK, tokList]

/-! ### Control lines -/

/-- The names that may follow `#` in a control-line. -/
def directiveNames : List String :=
  ["include", "embed", "define", "undef", "line", "error", "warning", "pragma", "if", "ifdef",
   "ifndef", "elif", "elifdef", "elifndef", "else", "endif"]

/-- The kinds of directive whose condition selects a group. -/
inductive CondKind where
  /-- `# if` -/
  | if_
  /-- `# ifdef` -/
  | ifdef
  /-- `# ifndef` -/
  | ifndef
  /-- `# elif` -/
  | elif
  /-- `# elifdef` -/
  | elifdef
  /-- `# elifndef` -/
  | elifndef
  deriving Repr, DecidableEq, Inhabited

/-- The condition kinds that begin an if-section. -/
def CondKind.isIf : CondKind → Bool
  | .if_ | .ifdef | .ifndef => true
  | _ => false

/-- A preprocessing directive, with its preprocessing tokens before any macro
replacement. -/
inductive Directive where
  /-- `# include pp-tokens` ([cpp.include]). -/
  | include (toks : List Tok)
  /-- `# embed pp-tokens` ([cpp.embed]). -/
  | embed (toks : List Tok)
  /-- `# define ...` ([cpp.replace]); the tokens after `define`. -/
  | define (toks : List Tok)
  /-- `# undef identifier` ([cpp.scope]). -/
  | undef (name : String)
  /-- `# line pp-tokens` ([cpp.line]). -/
  | line (toks : List Tok)
  /-- `# error pp-tokens` ([cpp.error]). -/
  | error (toks : List Tok)
  /-- `# warning pp-tokens` ([cpp.error]). -/
  | warning (toks : List Tok)
  /-- `# pragma pp-tokens` ([cpp.pragma]). -/
  | pragma (toks : List Tok)
  /-- `# new-line` ([cpp.null]). -/
  | null
  /-- `# if constant-expression` ([cpp.cond]). -/
  | cond (kind : CondKind) (toks : List Tok)
  /-- `# else`, `# endif`. -/
  | else
  | endif
  /-- `pp-import`: `export`? `import` pp-tokens `;` ([cpp.import]). -/
  | import (exported : Bool) (toks : List Tok)
  /-- `pp-module`, `pp-global-module-fragment` or `pp-private-module-fragment`:
  `export`? `module` pp-tokens ([cpp.module]). -/
  | module (exported : Bool) (toks : List Tok)
  deriving Repr, DecidableEq, Inhabited

/-- The condition kinds that begin an elif-group. -/
def CondKind.isElif : CondKind → Bool
  | .elif | .elifdef | .elifndef => true
  | _ => false

/-- The directive's tokens, for the kinds that carry a token sequence. -/
def Directive.toks : Directive → List Tok
  | .include t | .embed t | .define t | .line t | .error t | .warning t | .pragma t | .cond _ t
  | .import _ t | .module _ t => t
  | .undef _ | .null | .else | .endif => []

/-- A line of the source, classified ([cpp.pre] grammar). -/
inductive LineKind where
  /-- A text-line: not beginning with a directive-introducing token. -/
  | text (toks : List Tok)
  /-- A control-line. -/
  | control (d : Directive)
  /-- `# conditionally-supported-directive`. -/
  | conditionallySupported (toks : List Tok)
  deriving Repr, DecidableEq, Inhabited

/-- [cpp.pre] grammar, control-line: the tokens after `#`. -/
def afterHash (toks : List Tok) : LineKind :=
  match toks with
  | [] => .control .null
  | t :: rest =>
    if !t.isIdentifier then .conditionallySupported toks
    else if t.spelling == "include" then .control (.include rest)
    else if t.spelling == "embed" then .control (.embed rest)
    else if t.spelling == "define" then .control (.define rest)
    else if t.spelling == "undef" then
      match rest with
      | [n] => if n.isIdentifier then .control (.undef n.spelling) else .conditionallySupported toks
      | _ => .conditionallySupported toks
    else if t.spelling == "line" then .control (.line rest)
    else if t.spelling == "error" then .control (.error rest)
    else if t.spelling == "warning" then .control (.warning rest)
    else if t.spelling == "pragma" then .control (.pragma rest)
    else if t.spelling == "if" then .control (.cond .if_ rest)
    else if t.spelling == "ifdef" then
      match rest with
      | [n] => if n.isIdentifier then .control (.cond .ifdef rest) else .conditionallySupported toks
      | _ => .conditionallySupported toks
    else if t.spelling == "ifndef" then
      match rest with
      | [n] => if n.isIdentifier then .control (.cond .ifndef rest) else .conditionallySupported toks
      | _ => .conditionallySupported toks
    else if t.spelling == "elif" then .control (.cond .elif rest)
    else if t.spelling == "elifdef" then
      match rest with
      | [n] => if n.isIdentifier then .control (.cond .elifdef rest) else .conditionallySupported toks
      | _ => .conditionallySupported toks
    else if t.spelling == "elifndef" then
      match rest with
      | [n] => if n.isIdentifier then .control (.cond .elifndef rest) else .conditionallySupported toks
      | _ => .conditionallySupported toks
    else if t.spelling == "else" then
      if rest.isEmpty then .control .else else .conditionallySupported toks
    else if t.spelling == "endif" then
      if rest.isEmpty then .control .endif else .conditionallySupported toks
    else .conditionallySupported toks

/-- Classify a logical source line ([cpp.pre]/3): a sequence of preprocessing
tokens is only a text-line if it does not begin with a directive-introducing
token, and only a conditionally-supported-directive if it does not begin with
any of the directive names appearing after a `#`. -/
def classifyLine (line : List Tok) : LineKind :=
  if !introducesDirective line then .text line
  else
    match line with
    | [] => .text []
    | t :: rest =>
      if t.isOp "#" then afterHash rest
      else if t.isIdent "export" then
        match rest with
        | e :: rest' => if e.isIdent "import" then .control (.import true rest')
          else .control (.module true rest')
        | [] => .text line
      else if t.isIdent "import" then .control (.import false rest)
      else .control (.module false rest)

/-! ### Well-formedness of the token sequences of directives -/

/- [cpp.pre] grammar: `# undef identifier new-line`, `# ifdef identifier
new-line`, `# else new-line`, `# endif new-line` and `# new-line`; a `#`
followed by anything else is a conditionally-supported directive. -/
#guard classifyLine (tokList ["#", "undef", "X"]) == .control (.undef "X")
#guard classifyLine (tokList ["#", "undef", "X", "Y"]) == .conditionallySupported (tokList ["undef", "X", "Y"])
#guard classifyLine (tokList ["#", "ifdef", "X"]) == .control (.cond .ifdef (tokList ["X"]))
#guard classifyLine (tokList ["#", "else"]) == .control .else
#guard classifyLine (tokList ["#", "endif", "x"]) == .conditionallySupported (tokList ["endif", "x"])
#guard classifyLine (tokList ["#"]) == .control .null
#guard classifyLine (tokList ["#", "include", "<", "a.h", ">"]) == .control (.include (tokList ["<", "a.h", ">"]))
#guard classifyLine (tokList ["#", "foo", "bar"]) == .conditionallySupported (tokList ["foo", "bar"])

/-- [cpp.import] grammar: a `pp-import` ends with `;` before the new-line. -/
def importWellFormed (toks : List Tok) : Bool := toks.getLast?.map (·.isOp ";") == some true

/-- The tokens of an `import` directive before the terminating `;`. -/
def importBody (toks : List Tok) : List Tok :=
  if importWellFormed toks then toks.dropLast else toks

/-- A header-name ([lex.header]): the `<h-char-sequence>` form or the
`"q-char-sequence"` form. -/
structure HeaderName where
  /-- True for `<...>`. -/
  angle : Bool
  /-- The characters between the delimiters. -/
  chars : String
  deriving Repr, DecidableEq, Inhabited

/-- The spelling of a header-name. -/
def HeaderName.spelling (h : HeaderName) : String :=
  if h.angle then "<" ++ h.chars ++ ">" else "\"" ++ h.chars ++ "\""

/-- [cpp.include]/8: form a header-name from a `header-name-tokens` sequence: a
plain string-literal, or `<` h-pp-tokens `>` whose spellings (with a single
space where there was whitespace) are concatenated. Fails (the program is
ill-formed, no diagnostic required) for anything else, including two
string-literals. -/
def formHeaderName (toks : List Tok) : Option HeaderName :=
  match toks with
  | [] => none
  | [t] =>
    match t.tok with
    | .headerName a c => some ⟨a, c⟩
    | .stringLiteral s =>
      if t.tok.isCharacterStringLiteral then (stringLiteralChars s).map (⟨false, ·⟩) else none
    | _ => none
  | t :: rest =>
    if t.isOp "<" then
      match rest.getLast? with
      | some l =>
        let middle := rest.dropLast
        if l.isOp ">" && !(middle.any (·.isOp ">")) then
          some ⟨true, String.join (middle.map (fun x => (if x.ws == .none then "" else " ") ++ x.spelling))⟩
        else none
      | none => none
    else none

/-- A single header-name token, as in the first form of `#include`. -/
def headerNameTok (h : HeaderName) : Tok :=
  { tok := if h.angle then .headerName true h.chars else .stringLiteral (h.spelling) }


inductive ImportForm where
  /-- `import header-name pp-tokens? ;` -/
  | headerName (h : HeaderName)
  /-- `import header-name-tokens pp-tokens? ;` -/
  | headerNameTokens (h : HeaderName)
  /-- `import pp-tokens ;`: no point of macro import. -/
  | tokens (toks : List Tok)
  deriving Repr, DecidableEq, Inhabited

/-- [cpp.import]/1: the first two forms are considered first; the last only if,
after macro replacement, they do not match. -/
def importForm (toks : List Tok) : ImportForm :=
  let body := importBody toks
  match body with
  | t :: rest =>
    match t.tok with
    | .headerName a c => if rest.all (fun x => !x.isOp ";") then .headerName ⟨a, c⟩ else .tokens body
    | _ =>
      match formHeaderName body with
      | some h => .headerNameTokens h
      | none => .tokens body
  | [] => .tokens []

/-- The form of an import directive has a point of macro import for the first two forms. -/
def ImportForm.hasMacroImport : ImportForm → Bool
  | .headerName _ | .headerNameTokens _ => true
  | .tokens _ => false

/-! ### Header names and `#include` ([cpp.include]) -/


/-- The forms of a `#include` directive ([cpp.include]/3, /8). -/
inductive IncludeForm where
  /-- `# include header-name new-line` -/
  | headerName (h : HeaderName)
  /-- `# include pp-tokens new-line`: the tokens are processed as in normal text. -/
  | tokens (toks : List Tok)
  deriving Repr, DecidableEq, Inhabited

/-- Classify the tokens after `# include`. -/
def includeForm (toks : List Tok) : IncludeForm :=
  if toks.length == 1 then
    match toks.head?.bind (fun t => t.tok.headerChars) with
    | some (a, c) => .headerName ⟨a, c⟩
    | none => .tokens toks
  else .tokens toks

/-- A header search ([cpp.include]/1) is determined by the implementation. -/
abbrev HeaderSearch := String → Option String

/-- A source file search ([cpp.include]/2): the named source file, if the
implementation supports the search; otherwise the result of a header search. -/
def sourceFileSearch (supportsQuote : Bool) (quote : HeaderSearch) (bracket : HeaderSearch)
    (chars : String) : Option String :=
  if supportsQuote then
    match quote chars with
    | some f => some f
    | none => bracket chars
  else bracket chars

/-- [cpp.include]/11: an implementation may make arbitrary source files
available to the `< >` search; a quoted name is then found by the header
search when the implementation does not support the source file search. -/
theorem sourceFileSearch_unsupported (quote bracket : HeaderSearch) (chars : String) :
    sourceFileSearch false quote bracket chars = bracket chars := by
  simp [sourceFileSearch]

/-- A source file found by the source file search is used in preference to the
result of the header search. -/
theorem sourceFileSearch_supported (quote bracket : HeaderSearch) (chars : String) (f : String)
    (h : quote chars = some f) : sourceFileSearch true quote bracket chars = some f := by
  simp [sourceFileSearch, h]

/-- [cpp.include]/6: a failed search makes the program ill-formed. -/
def search (h : HeaderName) (quote bracket : HeaderSearch) : Option String :=
  if h.angle then bracket h.chars else sourceFileSearch true quote bracket h.chars

/-- [cpp.include]/3: the directive is replaced by the contents of the header or
source file; here: the tokens of the file, or an error if the search fails or
the file cannot be processed (lexed). -/
def includeContents (quote bracket : HeaderSearch) (lexFile : String → Option (List Tok))
    (h : HeaderName) : Except String (List Tok) :=
  match search h quote bracket with
  | none => .error ("header not found: " ++ h.spelling)
  | some f =>
    match lexFile f with
    | some toks => .ok toks
    | none => .error ("cannot process: " ++ f)

/-- The `#include` directive after macro replacement of its tokens
([cpp.include]/8). -/
def resolveInclude (quote bracket : HeaderSearch) (toks : List Tok) :
    Except String HeaderName :=
  match includeForm toks with
  | .headerName h => .ok h
  | .tokens t =>
    match formHeaderName t with
    | some h => .ok h
    | none => .error "cannot form a header-name"

/-- [cpp.include]/9: names of the form `nondigit-or-digit-sequence . nondigit`,
not starting with a digit. -/
def isIncludeMappedName (s : String) : Bool :=
  match s.toList.splitOn '.' with
  | [stem, [e]] =>
    CppStd.Lex.isNondigit e && !stem.isEmpty &&
      (match stem.head? with | some c => CppStd.Lex.isNondigit c | none => false) &&
      stem.all (fun c => CppStd.Lex.isDigit c || CppStd.Lex.isNondigit c)
  | _ => false

/-- [cpp.include]/9: an implementation provides a unique mapping for each such name. -/
def UniqueHeaderMappings (m : String → Option String) : Prop :=
  ∀ a b : String, isIncludeMappedName a → isIncludeMappedName b → ¬ (a = b) → ¬ (m a = m b)

/-- [cpp.include]/10: the nesting limit is implementation-defined. -/
structure IncludeLimits where
  /-- The maximum nesting of `#include` directives. -/
  nesting : Nat := 15
  /-- Whether a header is importable ([cpp.include]/11). -/
  importable : String → Bool := fun _ => false
  deriving Inhabited

/-- [cpp.include]/11: inclusion of an importable header may be replaced by an
`import` directive. -/
def replaceWithImport (lim : IncludeLimits) (h : HeaderName) : Bool :=
  lim.importable h.chars

/-- The `import` directive replacing `#include h`. -/
def importDirectiveFor (h : HeaderName) : Directive :=
  .import false [headerNameTok h, { tok := .operator ";" }]

/-! ### Module directives ([cpp.module]) -/

/-- A `pp-module-name` or `pp-module-partition`: a sequence of components. -/
abbrev ModuleName := List String
instance : Repr ModuleName := inferInstanceAs (Repr (List String))
instance : Repr (Option ModuleName) := inferInstanceAs (Repr (Option (List String)))

/-- Parse `pp-module-name`: `pp-module-name-qualifier? identifier`, where a
qualifier is `identifier .` repeated. Returns the name and the rest. -/
def parseModuleQualifiedName (toks : List Tok) : Option (ModuleName × List Tok) :=
  let rec go (acc : List String) : List Tok → Option (ModuleName × List Tok)
    | t :: rest =>
      if !t.isIdentifier then none
      else match rest with
        | d :: rest' => if d.isOp "." then go (t.spelling :: acc) rest' else some (acc.reverse ++ [t.spelling], rest)
        | [] => some (acc.reverse ++ [t.spelling], [])
    | [] => none
  go [] toks

/-- The shape of the tokens after `module`. -/
inductive ModuleLine where
  /-- `module ;`: a `pp-global-module-fragment` starts. -/
  | globalFragment
  /-- `module : private ;`: a `pp-private-module-fragment` starts. -/
  | privateFragment
  /-- `pp-module-name pp-module-partition? pp-tokens` -/
  | declaration (name : ModuleName) (partition : Option ModuleName) (rest : List Tok)
  /-- Does not match the grammar. -/
  | illFormed
  deriving Repr, DecidableEq, Inhabited

/-- [cpp.module]/1: the tokens after `module`, if any, shall have the form
`pp-module-name pp-module-partition? pp-tokens`. -/
def moduleLine (toks : List Tok) : ModuleLine :=
  match toks with
  | [] => .globalFragment
  | [t] => if t.isOp ";" then .globalFragment
    else if t.isIdentifier then .declaration [t.spelling] none [] else .illFormed
  | t :: rest =>
    if t.isOp ":" then
      match rest with
      | p :: s :: s' => if p.isIdent "private" && s.isOp ";" && s'.isEmpty then .privateFragment
        else .illFormed
      | _ => .illFormed
    else match parseModuleQualifiedName toks with
      | some (n, r) =>
        match r with
        | c :: r' =>
          if c.isOp ":" then
            match parseModuleQualifiedName r' with
            | some (p, r'') => .declaration n (some p) r''
            | none => .illFormed
          else .declaration n none r
        | [] => .declaration n none []
      | none => .illFormed

/-- [cpp.module]/1: no identifier in the module name or partition is currently
defined as an object-like macro or followed by `(`. -/
def moduleNameOK (m : MacroTable) (toks : List Tok) : Bool :=
  match toks with
  | [] => true
  | t :: rest =>
    if !t.isIdentifier then true
    else
      let objectLike := (m.lookup? t.spelling).map (fun d => d.functionLike) == some false
      let followedByParen := rest.head?.map (fun x => x.isOp "(") == some true
      !objectLike && !followedByParen && moduleNameOK m rest

/-- [cpp.module]/2: after the directive is turned into a text-line and
processed as normal text, a `;` or `[` must follow the module name and
optional partition. -/
def moduleTerminatorOK (l : ModuleLine) : Bool :=
  match l with
  | .globalFragment | .privateFragment => true
  | .declaration _ _ rest => rest.head?.map (fun t => t.isOp ";" || t.isOp "[") == some true
  | .illFormed => false

/-- The three kinds of `module` control-line. -/
inductive ModuleDirective where
  /-- `export? module ;` `new-line` `group?`: the global module fragment. -/
  | globalFragment (exported : Bool)
  /-- `export? module : private ;` `new-line` `group?`: the private module fragment. -/
  | privateFragment (exported : Bool)
  /-- `export? module pp-tokens?`: the module declaration. -/
  | declaration (exported : Bool) (l : ModuleLine)
  deriving Repr, DecidableEq, Inhabited

/-- Classify the tokens after `export? module`. -/
def moduleDirective (exported : Bool) (toks : List Tok) : ModuleDirective :=
  match moduleLine toks with
  | .globalFragment => .globalFragment exported
  | .privateFragment => .privateFragment exported
  | l => .declaration exported l

/-- [cpp.pre]/5: the group of a `pp-global-module-fragment` shall contain
neither a text-line nor a `pp-import`. -/
def globalFragmentGroupOK (parts : List LineKind) : Bool :=
  parts.all (fun p => match p with
    | .text _ => false
    | .control (.import _ _) => false
    | _ => true)

/-! ### Line control ([cpp.line]) -/

/-- A `#line` directive. -/
inductive LineDirective where
  /-- `# line digit-sequence` -/
  | number (n : Nat)
  /-- `# line digit-sequence "s-char-sequence"` -/
  | file (n : Nat) (name : String)
  /-- Any other form: its tokens are macro-replaced first. -/
  | tokens (toks : List Tok)
  deriving Repr, DecidableEq, Inhabited

/-- [cpp.line]/1: a string-literal in a `#line` directive is a character string literal. -/
def lineDirective (toks : List Tok) : LineDirective :=
  match toks with
  | [t] =>
    match t.tok with
    | .ppNumber d => if d.all Char.isDigit then .number ((String.toNat? d).getD 0) else .tokens toks
    | _ => .tokens toks
  | [t, s] =>
    match t.tok, s.tok with
    | .ppNumber d, .stringLiteral str =>
      if d.all Char.isDigit && s.tok.isCharacterStringLiteral then
        .file ((String.toNat? d).getD 0) ((stringLiteralChars str).getD "")
      else .tokens toks
    | _, _ => .tokens toks
  | _ => .tokens toks

/-- The presumed line number and file name. -/
structure LineState where
  /-- The presumed name of the current source file ([cpp.predefined]). -/
  file : String := "<source>"
  /-- The presumed line number of the current line. -/
  line : Nat := 1
  deriving Repr, DecidableEq, Inhabited

/-- [cpp.line]/3: digit sequences outside `1..2147483647` are conditionally supported. -/
def lineNumberSupported (n : Nat) : Bool := 1 ≤ n && n ≤ 2147483647

/-- [cpp.line]/3, /4: set the presumed line number for the following line and
the presumed file name. -/
def applyLineDirective (s : LineState) (d : LineDirective) : Except String LineState :=
  match d with
  | .number n =>
    if lineNumberSupported n then .ok { s with line := n }
    else .error "line number out of range"
  | .file n name =>
    if lineNumberSupported n then .ok { s with line := n, file := name }
    else .error "line number out of range"
  | .tokens _ => .error "#line does not match either form"

/-- [cpp.line]/2: the line number of the next physical source line. -/
def LineState.next (s : LineState) : LineState := { s with line := s.line + 1 }

/-- [cpp.line]/5: the tokens after `line` are macro-replaced; the result must
match one of the first two forms. -/
def resolveLineDirective (expanded : List Tok) : Except String LineDirective :=
  match lineDirective expanded with
  | .tokens _ => .error "#line does not match either form"
  | d => .ok d

/-! ### Diagnostic, pragma and null directives -/

/-- A diagnostic required by a directive ([cpp.error]). -/
structure Diagnostic where
  /-- Whether the program is ill-formed (`#error`) or a message is required
  (`#warning`). -/
  isError : Bool
  /-- The message, which should include the tokens. -/
  message : String
  deriving Repr, DecidableEq, Inhabited

/-- [cpp.error]/1: `#error` renders the program ill-formed; `#warning`
requires at least one diagnostic message. -/
def diagnosticOf : Directive → Option Diagnostic
  | .error toks => some ⟨true, "error: " ++ String.intercalate " " (toks.map (·.spelling))⟩
  | .warning toks => some ⟨false, "warning: " ++ String.intercalate " " (toks.map (·.spelling))⟩
  | _ => none

/-- [cpp.pragma]/1: the behaviour is implementation-defined; an unrecognized
pragma is ignored. -/
inductive PragmaEffect where
  /-- The pragma is not recognized: it is ignored. -/
  | ignored
  /-- The pragma is recognized; what it does is implementation-defined. -/
  | recognized (impl : String)
  deriving Repr, DecidableEq, Inhabited

/-- [cpp.null]/1: `# new-line` has no effect. -/
def nullDirective (d : Directive) : Bool :=
  match d with
  | .null => true
  | _ => false

end CppStd.Preprocessor.Part01
