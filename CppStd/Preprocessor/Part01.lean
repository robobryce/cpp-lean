/-
Copyright (c) 2026 the CppStd project. See CONTRIBUTING.md for terms of use.
SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-/
/-
# Preprocessing directives ([cpp.pre])

This module assembles the preprocessor of a translation unit from its parts:

* `Preprocessor.Part01.Token`: preprocessing tokens ([lex.pptoken]), the lexer and
  the token-level operations ([lex.string], [lex.header], [lex.digraph], ...);
* `Preprocessor.Part01.Macro`: macro definition and replacement
  ([cpp.replace], [cpp.scope]);
* `Preprocessor.Part01.Directive`: logical source lines, the forms of each
  directive ([cpp.include], [cpp.embed], [cpp.module], [cpp.import],
  [cpp.line], [cpp.error], [cpp.pragma], [cpp.null]);
* `Preprocessor.Part01.Cond`: conditional inclusion ([cpp.cond]), embed parameters
  ([cpp.embed.param]) and predefined macros ([cpp.predefined]).

Here, translation phase 4 ([lex.phases]/4) is modelled as a line-by-line
process over a state: conditional-inclusion groups are tracked on a stack
([cpp.cond]/1–/6), directives in active groups act on the state, and text
lines in active groups are macro-replaced and copied to the output.

References are to the C++ working draft; paragraph numbers are those of the
draft source this unit formalizes.
-/

import CppStd.Preprocessor.Part01.Token
import CppStd.Preprocessor.Part01.Macro
import CppStd.Preprocessor.Part01.Directive
import CppStd.Preprocessor.Part01.Cond
import CppStd.Preprocessor.Part01.Predefined
import CppStd.Preprocessor.Part01.Import

namespace CppStd.Preprocessor.Part01

/-! ### Conditional inclusion groups -/

/-- One conditional-inclusion group ([cpp.cond]/1): the region between a
`#if`, `#ifdef` or `#ifndef` directive and the matching `#endif`. -/
structure CondGroup where
  /-- Whether the directives of the current alternative are skipped. -/
  skipping : Bool
  /-- Whether an alternative of the group has already been taken: once a
  `#if` or `#elif` condition was true (or `#else` without a previous
  alternative), all later alternatives are skipped. -/
  taken : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [cpp.cond]/2, /4: a directive is processed as normal text only if it is
in an alternative that is not skipped; the current alternative is skipped
exactly when the innermost group (and hence every enclosing group) skips. -/
def CondGroup.currentlySkipping (stack : List CondGroup) : Bool :=
  stack.any (·.skipping)

/-- [cpp.cond]/1: `#if` starts a group. In a skipped alternative no condition
is evaluated and the new group skips every alternative; otherwise the
condition selects the alternative. -/
def CondGroup.pushIf (skipping : Bool) (c : Bool) : CondGroup :=
  if skipping then ⟨true, true⟩ else ⟨!c, c⟩

/-- [cpp.cond]/2, /4: `#elif`, `#elifdef`, `#elifndef` and `#else` select the
next alternative of the innermost group; the condition of `#elif` is only
evaluated if no alternative has yet been taken and the group is not skipped. -/
def CondGroup.nextAlternative (g : CondGroup) (hasCondition : Bool) (c : Bool) : CondGroup :=
  if g.taken || (hasCondition && !c) then ⟨true, g.taken⟩
  else ⟨false, true⟩

/-! ### State and results of the line processor -/

/-- The implementation-defined parts of preprocessing that the line processor
needs. -/
structure PpEnv where
  /-- The searches for `"` and `<` header-names ([cpp.include]/1, /2). -/
  quote : HeaderSearch := fun _ => none
  bracket : HeaderSearch := fun _ => none
  /-- Lexing of a header or source file ([lex.phases]/1–/3). -/
  lexFile : String → Option (List Tok) := fun _ => none
  /-- Whether a source file search is supported ([cpp.include]/2). -/
  supportsQuote : Bool := true
  /-- The limits of `#include` nesting and importable headers ([cpp.include]/9–/11). -/
  includeLimits : IncludeLimits := {}
  /-- The environment of controlling expressions ([cpp.cond]/3–/6). -/
  cond : CondEnv := {}
  deriving Inhabited

/-- The state of translation phase 4. -/
structure PpState where
  /-- The macros currently defined ([cpp.scope]/1). -/
  macros : MacroTable := []
  /-- The presumed location of the next line ([cpp.line], [cpp.predefined]). -/
  location : LineState := {}
  /-- The stack of open conditional-inclusion groups ([cpp.cond]/1). -/
  groups : List CondGroup := []
  /-- The nesting depth of `#include` ([cpp.include]/9). -/
  includeDepth : Nat := 0
  /-- Whether the lines being processed are in the group of a `pp-global-module-fragment`,
  which shall contain neither a text-line nor a `pp-import` ([cpp.pre]/5). -/
  inGlobalFragment : Bool := false
  deriving Repr, Inhabited

/-- The result of preprocessing: the output lines and the diagnostics. -/
structure PpOutput where
  /-- The lines of the output, as preprocessing tokens. -/
  lines : List (List Tok) := []
  /-- The diagnostics, in order; one with `isError` makes the program ill-formed. -/
  diagnostics : List Diagnostic := []
  deriving Repr, Inhabited

/-- A message of an ill-formed `#define` ([cpp.replace]). -/
def DefineError.message : DefineError → String
  | .noName => "#define: no identifier"
  | .noWhitespace => "#define: no whitespace between the identifier and ("
  | .badParams => "#define: malformed parameter list"
  | .duplicateParam => "#define: duplicate parameter"
  | .vaArgsMisuse => "#define: __VA_ARGS__ or __VA_OPT__ misuse"
  | .badOperators => "#define: badly placed # or ##"

/-- Compute `Except` from an `Option`, with the message if it is `none`. -/
def toExceptMsg {α : Type} (o : Option α) (msg : String) : Except String α :=
  match o with
  | some a => .ok a
  | none => .error msg

/-- [cpp.replace]/1, /2, [cpp.predefined]/1: a macro definition may be
redefined only by a definition that is identical in tokens and whitespace
and parameter usage; its name shall not be a keyword, a predefined macro
name, `defined`, or a name with a reserved form, and `likely` and
`unlikely` shall be function-like. -/
def defineDirective (m : MacroTable) (toks : List Tok) : Except String MacroTable :=
  match parseDefine toks with
  | .inl e => .error e.message
  | .inr d =>
    if !directiveNameAllowed d.name then
      .error ("#define: " ++ d.name ++ " shall not be the name of a macro")
    else if !canDefine d then
      .error ("#define: " ++ d.name ++ " cannot be defined as this kind of macro")
    else match m.lookup? d.name with
      | none => .ok (d :: m)
      | some old =>
        if validRedefinition old d then .ok (d :: m.undef d.name)
        else .error ("#define: " ++ d.name ++ " is redefined with a different token sequence")

/-- [cpp.scope]/2: `#undef` removes the definition of a macro name; the name
shall not be a predefined macro name or `defined`. -/
def undefDirective (m : MacroTable) (n : String) : Except String MacroTable :=
  if directiveNameAllowed n then .ok (m.undef n)
  else .error ("#undef: " ++ n ++ " shall not be the name of a macro")

/-- [cpp.include]/9: an `#include` nested too deeply is an error, as is a
header that cannot be found or processed ([cpp.include]/6). -/
def includeDirective (env : PpEnv) (st : PpState) (toks : List Tok) :
    Except String (List (List Tok) × PpState) := do
  let expanded ← toExceptMsg (expand (toks.length * 20 + 100) st.macros toks) "cannot macro-replace #include"
  let h ← resolveInclude env.quote env.bracket expanded
  if st.includeDepth ≥ env.includeLimits.nesting then
    .error "#include nested too deeply"
  else
    let contents ← includeContents env.quote env.bracket env.lexFile h
    let lines := splitLines contents
    if env.includeLimits.importable h.chars && replaceWithImport env.includeLimits h then
      .ok ([[headerNameTok h, { tok := .operator "import" }, { tok := .operator ";" }]], st)
    else .ok (lines, { st with includeDepth := st.includeDepth + 1 })

/-- [cpp.embed]/2, /6: an `#embed` directive is replaced by the
comma-separated list of integer literals; the resource must exist ([cpp.embed.gen]/9). -/
def embedDirectiveTokens (env : PpEnv) (m : MacroTable) (toks : List Tok) : Except String (List Tok) := do
  let d ← toExceptMsg (embedDirective m toks) "#embed: cannot form the header-name or the embed-parameter-seq"
  if embedNamesDefined m toks then .error "#embed: an embed parameter name is defined as a macro"
  else
    match env.cond.resource d.header with
    | none => .error ("#embed: resource not found: " ++ d.header.spelling)
    | some r =>
      if r.count.isNone then
        .error "#embed: the implementation-resource-width is not a multiple of CHAR_BIT"
      else toExceptMsg (expandEmbed (toks.length * 40 + 400) env.cond m d.params r) "#embed: ill-formed"

/-- [cpp.embed.gen]/7: the search for resources is a mechanism distinct from the
searches for headers and source files: the result of an `#embed` directive
depends only on the resources and the controlling-expression environment. -/
theorem embedDirectiveTokens_search_indep (env : PpEnv) (quote bracket : HeaderSearch)
    (lexFile : String → Option (List Tok)) (m : MacroTable) (toks : List Tok) :
    embedDirectiveTokens { env with quote := quote, bracket := bracket, lexFile := lexFile } m toks =
      embedDirectiveTokens env m toks := rfl

/-- The header-name of an `#include` directive, if it has the first form. -/
def lineDirectiveTokens (env : PpEnv) (st : PpState) (toks : List Tok) : Except String PpState := do
  let expanded ← toExceptMsg (expand (toks.length * 20 + 100) st.macros toks) "cannot macro-replace #line"
  let d ← resolveLineDirective expanded
  let loc ← applyLineDirective st.location d
  .ok { st with location := loc }

/-- The state after a directive line: the presumed line number of the next
line is one greater ([cpp.line]/2). -/
def PpState.next (st : PpState) : PpState := { st with location := st.location.next }

/-- [cpp.module]/2, [cpp.import]/3: the `export`, `module` and `import` tokens
are replaced by keyword tokens, which are not identifiers and are never
macro-replaced; the remaining tokens of the line are processed as in normal
text. Here the keyword tokens are kept as the spellings of the keywords. -/
def keywordTokens (exported : Bool) (kw : String) : List Tok :=
  (if exported then [{ tok := .identifier "export" }] else []) ++ [{ tok := .identifier kw }]

/-- The number of tokens of the `pp-module-name` and optional
`pp-module-partition` of a module declaration ([cpp.module]/1): each
component contributes an identifier, and each `.` one token. -/
def ModuleLine.nameLength : ModuleLine → Nat
  | .declaration n (some p) _ => 2 * n.length - 1 + 1 + (2 * p.length - 1)
  | .declaration n none _ => 2 * n.length - 1
  | _ => 0

/-- [cpp.module]/1, /2: process a module directive. The `pp-module-name` and
`pp-module-partition` are determined before macro replacement; none of their
identifiers may be defined as an object-like macro or followed by `(`. After
the rest of the line is processed as normal text, a `;` or `[` shall follow
the name and optional partition at the position they occupied. -/
def moduleDirectiveTokens (m : MacroTable) (exported : Bool) (toks : List Tok) :
    Except String (List Tok) := do
  let line := moduleLine toks
  match line with
  | .illFormed => .error "module: the tokens after module shall be a module name, an optional partition and pp-tokens"
  | .globalFragment | .privateFragment =>
    let expanded ← toExceptMsg (expand (toks.length * 20 + 100) m toks) "module: cannot macro-replace"
    .ok (keywordTokens exported "module" ++ expanded)
  | .declaration _ _ _ =>
    let nameLen := line.nameLength
    if !moduleNameOK m (toks.take nameLen) then
      .error "module: an identifier of the module name is defined as a macro or followed by ("
    else
      let expanded ← toExceptMsg (expand (toks.length * 20 + 100) m toks) "module: cannot macro-replace"
      if (expanded.drop nameLen).head?.map (fun t => t.isOp ";" || t.isOp "[") == some true then
        .ok (keywordTokens exported "module" ++ expanded)
      else .error "module: no ; or [ follows the module name after macro replacement"

/-- [cpp.import]/1, /3: process an `import` directive. The tokens after
`import` are processed as in normal text; in the second form of `pp-import`
the `header-name-tokens` are then replaced by a single header-name token; the
first form is unchanged and the last form imports no header unit. -/
def importDirectiveTokens (m : MacroTable) (exported : Bool) (toks : List Tok) :
    Except String (List Tok) := do
  if !importWellFormed toks then .error "import: the directive does not end with ;"
  let body := importBody toks
  let expanded ← toExceptMsg (expand (toks.length * 20 + 100) m body) "import: cannot macro-replace"
  let rest ← match importForm expanded with
    | .headerName _ => .ok expanded
    | .headerNameTokens h =>
      match splitHeaderTokens expanded with
      | some (_, rest) => .ok (headerNameTok h :: rest)
      | none => .error "import: cannot form the header-name"
    | .tokens t => .ok t
  .ok (keywordTokens exported "import" ++ rest ++ [{ tok := .operator ";" }])

/-- The environment of controlling expressions of a preprocessing: the value of
`__has_include` is whether the searches of [cpp.include] find the header. -/
def envCond (env : PpEnv) : CondEnv :=
  { env.cond with hasInclude := fun h => (search h env.quote env.bracket).isSome }

/-- Process one logical source line ([cpp.pre]/3). Conditional-inclusion
directives are always processed so that groups are tracked; every other
directive or text line is processed only in a non-skipped alternative
([cpp.cond]/2). The work list is extended with the lines of an included
file ([cpp.include]/3). -/
def stepLine (env : PpEnv) (st : PpState) (line : List Tok) :
    PpOutput × List (List Tok) × PpState :=
  -- the predefined macros ([cpp.predefined]/1) are defined in every expansion
  let m := predefinedMacros (envCond env) st.location ++ st.macros
  let skipping := CondGroup.currentlySkipping st.groups
  let diag (isError : Bool) (msg : String) : PpOutput := { diagnostics := [⟨isError, msg⟩] }
  match classifyLine line with
  | .text toks =>
    if skipping then ({}, [], st)
    else if st.inGlobalFragment then
      -- [cpp.pre]/5: the group of a global module fragment has no text-lines
      (diag true "text-line in the global module fragment", [], st.next)
    else
      (match expand (toks.length * 20 + 100) m toks with
      | some out => ({ lines := [out] }, [], st.next)
      | none => (diag true "macro replacement failed", [], st.next))
  | .conditionallySupported toks =>
    if skipping then ({}, [], st) else ({ lines := [toks] }, [], st.next)
  | .control d =>
    -- [cpp.pre]/7: only space and horizontal tabulation may separate the tokens of a
    -- directive; in a skipped group the syntax is relaxed ([cpp.pre]/6)
    if !skipping && !directiveWsOK line then
      (diag true "whitespace other than space or tab in a directive", [], st.next)
    else
      match d with
      | .cond k toks =>
        match k with
        | .if_ | .ifdef | .ifndef =>
          let c := match directiveCondition (envCond env) m (.cond k toks) with
            | some v => v ≠ 0
            | none => false
          let msg := if !skipping && (directiveCondition (envCond env) m (.cond k toks)).isNone then
            [⟨true, "controlling constant expression is ill-formed"⟩] else []
          ({ diagnostics := msg }, [], { st with groups := CondGroup.pushIf skipping c :: st.groups, location := st.location.next })
        | .elif | .elifdef | .elifndef =>
          match st.groups with
          | [] => (diag true "#elif without #if", [], st.next)
          | g :: rest =>
            let hasCondition := k == .elif
            -- the condition is evaluated only if no alternative was taken and no
            -- enclosing group is skipped; the group itself skips by construction
            let outerSkipping := CondGroup.currentlySkipping rest
            let c := if g.taken || outerSkipping then false
              else match directiveCondition (envCond env) m (.cond k toks) with
                | some v => v ≠ 0 | none => false
            let msg := if !g.taken && !outerSkipping && hasCondition &&
                (directiveCondition (envCond env) m (.cond k toks)).isNone then
              [⟨true, "controlling constant expression is ill-formed"⟩] else []
            ({ diagnostics := msg }, [], { st with groups := g.nextAlternative hasCondition c :: rest, location := st.location.next })
      | .else =>
        match st.groups with
        | [] => (diag true "#else without #if", [], st.next)
        | g :: rest =>
          ({}, [], { st with groups := g.nextAlternative false true :: rest, location := st.location.next })
      | .endif =>
        match st.groups with
        | [] => (diag true "#endif without #if", [], st.next)
        | _ :: rest => ({}, [], { st with groups := rest, location := st.location.next })
      | d =>
        if skipping then ({}, [], st.next)
        else
          match d with
          | .define toks =>
            (match defineDirective st.macros toks with
            | .ok m => ({}, [], { st with macros := m, location := st.location.next })
            | .error e => (diag true e, [], st.next))
          | .undef n =>
            (match undefDirective st.macros n with
            | .ok m => ({}, [], { st with macros := m, location := st.location.next })
            | .error e => (diag true e, [], st.next))
          | .include toks =>
            (match includeDirective env { st with macros := m } toks with
            | .ok (lines, st') =>
              ({}, lines, { st with includeDepth := st'.includeDepth }.next)
            | .error e => (diag true e, [], st.next))
          | .embed toks =>
            (match embedDirectiveTokens env m toks with
            | .ok out => ({ lines := [out] }, [], st.next)
            | .error e => (diag true e, [], st.next))
          | .line toks =>
            (match lineDirectiveTokens env { st with macros := m } toks with
            | .ok st' => ({}, [], { st with location := st'.location })
            | .error e => (diag true e, [], st.next))
          | .error toks | .warning toks =>
            (match diagnosticOf d with
            | some g => ({ diagnostics := [g] }, [], st.next)
            | none => ({}, [], st.next))
          | .pragma _ => ({}, [], st.next)
          | .null => ({}, [], st.next)
          | .import exported toks =>
            -- [cpp.pre]/5: no `pp-import` in the global module fragment;
            -- [cpp.import]/1, /3: the line becomes a text-line ([cpp.import]/4)
            if st.inGlobalFragment then (diag true "import in the global module fragment", [], st.next)
            else
              (match importDirectiveTokens m exported toks with
              | .ok out => ({ lines := [out] }, [], st.next)
              | .error e => (diag true e, [], st.next))
          | .module exported toks =>
            -- [cpp.module]/1, /2: the line becomes a text-line; a global module
            -- fragment starts with `module ;` and ends with the next module directive
            let fragment := match moduleLine toks with
              | .globalFragment => true
              | .privateFragment | .declaration _ _ _ => false
              | .illFormed => st.inGlobalFragment
            (match moduleDirectiveTokens m exported toks with
            | .ok out => ({ lines := [out] }, [], { st with inGlobalFragment := fragment }.next)
            | .error e => (diag true e, [], { st with inGlobalFragment := fragment }.next))
          | .cond _ _ | .else | .endif => ({}, [], st.next)

/-- [lex.phases]/4: process the logical source lines, in order, with a fuel.
At the end, every conditional-inclusion group shall have been closed
([cpp.cond]/6). -/
def processLines (env : PpEnv) (fuel : Nat) (st : PpState) (lines : List (List Tok)) :
    PpOutput × PpState :=
  match fuel, lines with
  | 0, _ => ({}, st)
  | fuel' + 1, [] =>
    if st.groups.isEmpty then ({}, st)
    else ({ diagnostics := [⟨true, "unterminated conditional-inclusion directive"⟩] }, st)
  | fuel' + 1, l :: rest =>
    let (out, extra, st') := stepLine env st l
    let (out', st'') := processLines env fuel' st' (extra ++ rest)
    ({ lines := out.lines ++ out'.lines, diagnostics := out.diagnostics ++ out'.diagnostics }, st'')
  termination_by fuel

/-- Preprocess a source file: lex it, split it into logical source lines and
process the lines ([lex.phases]/1–/4). -/
def preprocess (env : PpEnv) (st : PpState) (src : String) : Option (PpOutput × PpState) :=
  (lexText src).map (fun toks => processLines env (toks.length * 8 + 100) st (splitLines toks))

/-- The spellings of the output lines of a preprocessing. -/
def outputSpellings (env : PpEnv) (st : PpState) (src : String) : Option (List (List String) × List String) :=
  (preprocess env st src).map (fun (o, _) =>
    (o.lines.map Tok.spellings, o.diagnostics.map (·.message)))

/-! ### Properties -/

/-- With no fuel, nothing is processed. -/
theorem processLines_zero (env : PpEnv) (st : PpState) (lines : List (List Tok)) :
    processLines env 0 st lines = ({}, st) := by cases lines <;> simp [processLines]

/-- An empty file with no open group produces no output and no diagnostics. -/
theorem processLines_nil (env : PpEnv) (fuel : Nat) (st : PpState) (h : st.groups = []) :
    processLines env (fuel + 1) st [] = ({}, st) := by
  simp [processLines, h, List.isEmpty_iff]

/-- [cpp.cond]/6: an unclosed group at the end of the file is an error. -/
theorem processLines_unterminated (env : PpEnv) (fuel : Nat) (st : PpState) (g : CondGroup) :
    processLines env (fuel + 1) { st with groups := [g] } [] =
      ({ diagnostics := [⟨true, "unterminated conditional-inclusion directive"⟩] },
        { st with groups := [g] }) := by
  simp [processLines]

/-- Processing a non-empty list of lines with positive fuel processes the
first line and continues with the remaining lines, preceded by the lines of
an included file. -/
theorem processLines_cons (env : PpEnv) (fuel : Nat) (st : PpState) (l : List Tok) (rest : List (List Tok)) :
    processLines env (fuel + 1) st (l :: rest) =
      (match stepLine env st l with
      | (out, extra, st') =>
        match processLines env fuel st' (extra ++ rest) with
        | (out', st'') =>
          ({ lines := out.lines ++ out'.lines, diagnostics := out.diagnostics ++ out'.diagnostics }, st'')) := by
  simp only [processLines]

/-- An empty line is a text line with no tokens: it produces an empty output
line and no diagnostics when its group is active. -/
theorem stepLine_nil (env : PpEnv) (st : PpState) (h : !CondGroup.currentlySkipping st.groups)
    (hf : st.inGlobalFragment = false) :
    stepLine env st [] = ({ lines := [[]] }, [], st.next) := by
  cases hb : CondGroup.currentlySkipping st.groups with
  | true => simp [hb] at h
  | false => simp [stepLine, PpState.next, classifyLine, expand, hb, hf]

/-! ### Checks: the draft's examples -/

/-- Header searches finding the given files, each file being lexed from its
text. -/
def searchOf (files : List (String × String)) : HeaderSearch := fun n => files.lookup n
def lexOf (files : List (String × String)) : String → Option (List Tok) := fun f =>
  (files.lookup f).map (fun src => (lexText src).getD [])

/-- The output lines, the messages of the diagnostics, and the user macro
table of a preprocessing. -/
def view (p : PpOutput × PpState) : List (List String) × List String × List String :=
  (p.1.lines.map Tok.spellings, p.1.diagnostics.map Diagnostic.message, p.2.macros.map (·.name))

/-- Run the line processor on a source text and view the result. -/
def run (env : PpEnv) (src : String) : Option (List (List String) × List String × List String) :=
  (preprocess env {} src).map view

/-- The macro table produced by a preprocessing. -/
def runMacros (env : PpEnv) (src : String) : Option MacroTable :=
  (preprocess env {} src).map (·.2.macros)

-- [cpp.pre]/7: a form feed in a directive makes it ill-formed; the directive
-- is not processed.
#eval check ((run {} "#\x0cdefine X 1\nX\n") == some ([["X"]], ["whitespace other than space or tab in a directive"], []))
-- [cpp.pre]/5: the group of a global module fragment has no text-line and no
-- `pp-import`; it ends with the module declaration.
#eval check ((run {} "module;\nint x;\n").map (fun v => (v.1, v.2.1)) == some ([["module", ";"]], ["text-line in the global module fragment"]))
#eval check ((run {} "module;\nimport \"a.h\";\n").map (fun v => v.2.1) == some ["import in the global module fragment"])
#eval check ((run {} "module;\nexport module M;\nint x;\n") == some ([["module", ";"], ["export", "module", "M", ";"], ["int", "x", ";"]], [], []))

-- [cpp.cond]/13: a library `optional` facility is used only if available.
def optionalEnv : PpEnv :=
  { bracket := searchOf [("optional", "optional"), ("experimental/optional", "experimental/optional")],
    lexFile := lexOf [("optional", ""), ("experimental/optional", "")] }
/-- The headers of the example without `<optional>`: the `#elif` alternative is
then taken. -/
def experimentalEnv : PpEnv :=
  { bracket := searchOf [("experimental/optional", "experimental/optional")],
    lexFile := lexOf [("experimental/optional", "")] }
def optionalExample : String :=
  "#if __has_include(<optional>)\n#  include <optional>\n#  if __cpp_lib_optional >= 201603\n#    define have_optional 1\n#  endif\n#elif __has_include(<experimental/optional>)\n#  include <experimental/optional>\n#  if __cpp_lib_experimental_optional >= 201411\n#    define have_optional 1\n#    define experimental_optional 1\n#  endif\n#endif\n#ifndef have_optional\n#  define have_optional 0\n#endif\n"
#eval check ((preprocess optionalEnv { macros := macroTableOf ["#define __cpp_lib_optional 201603"] } optionalExample).map view
    == some ([], [], ["have_optional", "__cpp_lib_optional"]))
-- Without the `__cpp_lib_optional` macro the first alternative defines nothing
-- and `have_optional` is `0`; without `<optional>` the `#elif` alternative is taken.
#eval check ((preprocess optionalEnv { macros := macroTableOf ["#define __cpp_lib_experimental_optional 201411"] } optionalExample).map (fun p => p.2.macros.lookup? "have_optional" |>.map (·.replacement.map Tok.spelling)) == some (some ["0"]))
#eval check ((preprocess experimentalEnv { macros := macroTableOf ["#define __cpp_lib_experimental_optional 201411"] } optionalExample).map view
    == some ([], [], ["experimental_optional", "have_optional", "__cpp_lib_experimental_optional"]))
#eval check ((preprocess optionalEnv {} optionalExample).map (fun p => p.2.macros.lookup? "have_optional" |>.map (·.replacement.map Tok.spelling)) == some (some ["0"]))

-- [cpp.cond]/15: a vendor attribute is used only if available.
def attributeExample : String :=
  "#if __has_cpp_attribute(acme::deprecated)\n#  define ATTR_DEPRECATED(msg) [[acme::deprecated(msg)]]\n#else\n#  define ATTR_DEPRECATED(msg) [[deprecated(msg)]]\n#endif\nATTR_DEPRECATED(\"This function is deprecated\") void anvil();\n"
#eval check ((run {} attributeExample).map (fun v => v.1) == some
    [[ "[", "[", "deprecated", "(", "\"This function is deprecated\"", ")", "]", "]", "void", "anvil", "(", ")", ";" ]])
#eval check ((run { cond := { hasAttribute := fun _ => some 201803 } } attributeExample).map (fun v => v.1) == some
    [[ "[", "[", "acme", "::", "deprecated", "(", "\"This function is deprecated\"", ")", "]", "]", "void", "anvil", "(", ")", ";" ]])

-- [cpp.include]/11: without a source file search, the `" "` form uses the
-- `< >` search (theorem `sourceFileSearch_unsupported`).
#eval check (sourceFileSearch false (fun _ => none) (fun n => some n) "a.h" == some "a.h")

-- [cpp.embed.gen]/10: a resource whose implementation-resource-width is not a
-- multiple of `CHAR_BIT` makes the directive ill-formed, even with `limit(0)`.
def sixBitEnv : PpEnv := { cond := { resource := fun _ => some { width := 6, bytes := [1] } } }
#eval check ((run sixBitEnv "#embed \"6_bits.bin\"\n").map (fun v => v.2.1.length) == some 1)
#eval check ((run sixBitEnv "#embed \"6_bits.bin\" limit(0)\n").map (fun v => v.2.1.length) == some 1)

-- [cpp.module]/1: no identifier of the module name is defined as an
-- object-like macro.
#eval check ((run {} "#define X 1\nexport module X;\n").map (fun v => v.2.1.length) == some 1)
#eval check ((run {} "#define M int\nexport module M : part;\n").map (fun v => v.2.1.length) == some 1)
-- [cpp.module]/2, /3: the example of the importable header "common.h".
def commonEnv : PpEnv :=
  { quote := searchOf [("common.h", "common.h")],
    lexFile := lexOf [("common.h", "#define DOT_BAR .bar\n#define MOD_ATTR [[vendor::shiny_module]]\n")] }
#eval check ((run commonEnv "module;\n#include \"common.h\"\n\nexport module foo DOT_BAR;\n") == some
    ([["module", ";"]], ["module: no ; or [ follows the module name after macro replacement"], ["MOD_ATTR", "DOT_BAR"]))
#eval check ((run commonEnv "module;\n#include \"common.h\"\n\nexport module M MOD_ATTR ;\n") == some
    ([["module", ";"], ["export", "module", "M", "[", "[", "vendor", "::", "shiny_module", "]", "]", ";"]], [], ["MOD_ATTR", "DOT_BAR"]))
#eval check ((run {} "export module a\n.b;\n") == some ([[".", "b", ";"]], ["module: no ; or [ follows the module name after macro replacement"], []))
#eval check ((run {} "export module M [[\nattr1,\nattr2 ]] ;\n").map (fun v => v.1) == some
    [["export", "module", "M", "[", "["], ["attr1", ","], ["attr2", "]", "]", ";"]])

-- [cpp.import]/1, /3: the tokens after `import` are macro-replaced and the
-- `header-name-tokens` of the second form become a header-name token.
#eval check ((run {} "#define H <a.h>\nimport H;\n") == some ([["import", "<a.h>", ";"]], [], ["H"]))
#eval check ((run {} "#define H <a.h>\nimport H attr;\nexport import H;\n") == some
    ([["import", "<", "a", ".", "h", ">", "attr", ";"], ["export", "import", "<a.h>", ";"]], [], ["H"]))
#eval check ((run {} "import a.b ;\n").map (fun v => v.1) == some [["import", "a", ".", "b", ";"]])
-- `import` alone is not a directive-introducing token sequence: a text-line.
#eval check ((run {} "import\n") == some ([["import"]], [], []))
#eval check ((run {} "import x\n").map (fun v => v.2.1.length) == some 1)

/-- [cpp.include]/6: macro-replaced `#include` directives. -/
def includeExampleEnv : PpEnv :=
  { bracket := searchOf [("vers1.h", "vers1.h"), ("vers2.h", "vers2.h")],
    lexFile := lexOf [("vers1.h", "int vers1;"), ("vers2.h", "int vers2;")] }
#eval check ((run includeExampleEnv "#define VERSION 1\n#if VERSION == 1\n#define INCFILE \"vers1.h\"\n#elif VERSION == 2\n#define INCFILE \"vers2.h\"\n#endif\n#include INCFILE\n")
    == some ([["int", "vers1", ";"]], [], ["INCFILE", "VERSION"]))
#eval check ((runMacros includeExampleEnv "#define VERSION 1\n#if VERSION == 1\n#define INCFILE \"vers1.h\"\n#elif VERSION == 2\n#define INCFILE \"vers2.h\"\n#endif\n#include INCFILE\n").map (fun v => (v.lookup? "INCFILE").map (·.replacement.map Tok.spelling))
    == some (some ["\"vers1.h\""]))
#eval check ((run includeExampleEnv "#define VERSION 2\n#if VERSION == 1\n#define INCFILE \"vers1.h\"\n#elif VERSION == 2\n#define INCFILE \"vers2.h\"\n#endif\n#include INCFILE\n")
    == some ([["int", "vers2", ";"]], [], ["INCFILE", "VERSION"]))

-- [cpp.cond]/2: directives in a skipped alternative are not processed.
#eval check ((run {} "#if 0\n#define X 1\n#error never\n#else\nint x;\n#endif\nX")
    == some ([["int", "x", ";"], ["X"]], [], []))

-- [cpp.cond]/1, /4, /6: nested groups and `#elif`.
#eval check ((run {} "#if 1\n#if 0\n#elif 1\nint a;\n#else\nint b;\n#endif\n#else\nint c;\n#endif")
    == some ([["int", "a", ";"]], [], []))

-- [cpp.cond]/6: an unclosed group is an error; `#endif` without `#if` too.
#eval check ((run {} "#if 1\nint x;\n").map (fun v => (v.1, v.2.1.length)) == some ([["int", "x", ";"]], 1))
#eval check ((run {} "#endif\n#else\n").map (fun v => v.2.1.length) == some 2)

-- [cpp.cond]/9: a non-constant controlling expression is ill-formed when it
-- is evaluated (`#elif` after a false `#if`), but not when an earlier
-- alternative was taken.
#eval check ((run {} "#if 0\n#elif 1/0\n#endif\nok\n").map (fun v => (v.1, v.2.1.length)) == some ([["ok"]], 1))
#eval check ((run {} "#if 0\n#elif 1\n#elif 1/0\n#endif\nok\n") == some ([["ok"]], [], []))
#eval check ((run {} "#if 1/0\n#endif\nok\n").map (fun v => (v.1, v.2.1.length)) == some ([["ok"]], 1))

-- [cpp.replace]/1: a manifest constant; [cpp.scope]/2: `#undef` removes it.
#eval check ((run {} "#define TABSIZE 100\nint table[TABSIZE];\n#undef TABSIZE\nTABSIZE\n")
    == some ([["int", "table", "[", "100", "]", ";"], ["TABSIZE"]], [], []))

-- [cpp.replace.general]/3: invalid redefinitions are errors, identical ones
-- (even with different whitespace or comments) are not.
#eval check ((run {} "#define OBJ_LIKE (1-1)\n#define OBJ_LIKE (0)\n").map (fun v => v.2.1.length) == some 1)
#eval check ((run {} "#define OBJ_LIKE (1-1)\n#define OBJ_LIKE /* whitespace */ (1-1) /* other */\n").map (fun v => v.2.1.length) == some 0)
#eval check ((run {} "#define FUNC_LIKE(a)  ( a )\n#define FUNC_LIKE( a )( /* note the whitespace */ a /* other stuff on this line */ )\n").map (fun v => v.2.1.length) == some 0)
#eval check ((run {} "#define FUNC_LIKE(b) ( a )\n#define FUNC_LIKE(b) ( b )\n").map (fun v => v.2.1.length) == some 1)
#eval check ((runMacros {} "#define OBJ_LIKE (1-1)\n#define OBJ_LIKE (0)\n").map (fun v => (v.lookup? "OBJ_LIKE").map (·.replacement.map Tok.spelling))
    == some (some ["(", "1", "-", "1", ")"]))

-- [cpp.replace]/4: the draft's `max` and `F` examples.
#eval check ((run {} "#define max(a, b) ((a) > (b) ? (a) : (b))\nint x = max(1, 2);\n")
    == some ([["int", "x", "=", "(", "(", "1", ")", ">", "(", "2", ")", "?", "(", "1", ")", ":", "(", "2", ")", ")", ";"]], [], ["max"]))
#eval check ((run {} "#define LPAREN() (\n#define G(Q) 42\n#define F(R, X, ...)  __VA_OPT__(G R X) )\nint x = F(LPAREN(), 0, <:-);\n").map (fun v => v.1)
    == some [["int", "x", "=", "42", ";"]])

-- [cpp.line]/2, /4: `#line 100 "foo.c"` sets the presumed line number and
-- file name of the following line.
#eval check ((run {} "#line 100 \"foo.c\"\nint l = __LINE__;\nchar f[] = __FILE__;\n")
    == some ([["int", "l", "=", "100", ";"], ["char", "f", "[", "]", "=", "\"foo.c\"", ";"]], [], []))
#eval check ((run {} "#line 0\n").map (fun v => v.2.1.length) == some 1)

-- [cpp.error]/1: `#error` makes the program ill-formed; `#warning` does not.
#eval check ((run {} "#error some thing\n#warning other\n").map (fun v => v.2.1)
    == some ["error: some thing", "warning: other"])

-- [cpp.embed]/2: `#embed` is replaced by a comma-separated list of integer
-- literals, modified by embed parameters.
def embedEnv : PpEnv :=
  { cond := { resource := fun h => if h.chars == "data.dat" then some { width := 16, bytes := [1, 2] } else none } }
#eval check ((run embedEnv "int a[] = {\n#embed <data.dat>\n};\n")
    == some ([["int", "a", "[", "]", "=", "{"], ["1", ",", "2"], ["}", ";"]], [], []))
#eval check ((run embedEnv "#embed \"data.dat\" limit(1) prefix(0,)\n").map (fun v => v.1) == some [["0", ",", "1"]])
#eval check ((run embedEnv "#embed <data.dat> limit(-1)\n").map (fun v => v.2.1.length) == some 1)
#eval check ((run {} "#embed <data.dat>\n").map (fun v => v.2.1.length) == some 1)

-- [cpp.predefined]/1: `__cplusplus` has the value `202603L`.
#eval check ((run {} "__cplusplus\n").map (fun v => v.1) == some [["202603L"]])

-- [cpp.include]/9: too deeply nested `#include` is an error.
def recursiveEnv : PpEnv :=
  { bracket := searchOf [("a.h", "a.h")], lexFile := lexOf [("a.h", "#include <a.h>\n")] }
#eval check ((run recursiveEnv "#include <a.h>\n").map (fun v => v.2.1.length) == some 1)

-- [cpp.include]/3: the contents of the header replace the directive.
def simpleEnv : PpEnv :=
  { bracket := searchOf [("a.h", "a.h")], lexFile := lexOf [("a.h", "int a;")] }
#eval check ((run simpleEnv "#include <a.h>\nint b;\n") == some ([["int", "a", ";"], ["int", "b", ";"]], [], []))
end CppStd.Preprocessor.Part01
