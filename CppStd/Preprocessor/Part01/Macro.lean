import CppStd.Preprocessor.Part01.Token
import CppStd.Grammar.Basic

/-!
# Macro replacement ([cpp.replace]) — the executable model

Macro definitions, invocations, argument substitution ([cpp.subst]), the `#`
([cpp.stringize]) and `##` ([cpp.concat]) operators, rescanning and further
replacement ([cpp.rescan]) and the scope of definitions ([cpp.scope]) are
defined executably over the preprocessing tokens of
`CppStd.Preprocessor.Part01.Token`. Ill-formed programs are modelled by `none`.
-/

namespace CppStd.Preprocessor.Part01

/-! ## Standard attributes -/

/-- Table [cpp.cond.ha]: the values of `__has_cpp_attribute` for the
attributes of this document. The first component is also the list of
`attribute-token`s of [dcl.attr] for [cpp.replace.general]/9. -/
def hasAttributeTable : List (String × String) :=
  [("assume", "202207L"), ("deprecated", "201309L"), ("fallthrough", "201603L"),
   ("indeterminate", "202403L"), ("likely", "201803L"), ("maybe_unused", "201603L"),
   ("no_unique_address", "201803L"), ("nodiscard", "201907L"), ("noreturn", "200809L"),
   ("unlikely", "201803L")]

/-- The `attribute-token`s of [dcl.attr]. -/
def standardAttributes : List String := hasAttributeTable.map Prod.fst

theorem hasAttributeTable_nodup : (hasAttributeTable.map Prod.fst).Nodup := by decide

theorem standardAttributes_nodup : standardAttributes.Nodup := hasAttributeTable_nodup

#guard hasAttributeTable.map Prod.snd ==
  ["202207L", "201309L", "201603L", "202403L", "201803L", "201603L", "201803L", "201907L",
   "200809L", "201803L"]

/-! ## [cpp.replace.general] Macro definitions -/

/-- A macro definition ([cpp.replace.general]/9, /11): an object-like or
function-like macro with its replacement list. -/
structure MacroDef where
  /-- The macro name ([cpp.replace.general]/8). -/
  name : String
  /-- True if the definition has a parameter list (`lparen` immediately
  follows the name). -/
  functionLike : Bool
  /-- The parameters before the ellipsis. -/
  params : List String
  /-- True if the parameter list ends with `...`. -/
  variadic : Bool
  /-- The replacement-list. -/
  replacement : List Tok
  deriving Repr, DecidableEq, Inhabited

/-- A set of macro definitions; at most one is active per name. -/
abbrev MacroTable := List MacroDef

namespace MacroTable

def lookup? (m : MacroTable) (n : String) : Option MacroDef := m.find? (·.name == n)

/-- [cpp.cond]/2: the identifier is currently defined as a macro name. -/
def isDefined (m : MacroTable) (n : String) : Bool := (m.lookup? n).isSome

/-- [cpp.scope]/2: `#undef` removes the definition; ignored if absent. -/
def undef (m : MacroTable) (n : String) : MacroTable := m.filter (·.name != n)

theorem find?_property {α : Type} {p : α → Bool} {a : α} : ∀ {l : List α},
    l.find? p = some a → p a = true := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x l ih =>
    simp only [List.find?_cons]
    split
    · rename_i _ heq
      intro heq'
      simp only [Option.some.injEq] at heq'
      subst heq'
      exact heq
    · intro h
      exact ih h

theorem nodup_name_of_mem {m : MacroTable} (hnd : (m.map MacroDef.name).Nodup) {d : MacroDef}
    (h : d ∈ m) : m.lookup? d.name = some d := by
  unfold lookup?
  induction m with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst h
      simp [List.find?_cons]
    · obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      have hf : ¬ (fun x => x.name == d.name) a = true := by
        intro heq
        have hmem : d.name ∈ l.map MacroDef.name := List.mem_map_of_mem h
        rw [← beq_iff_eq.mp heq] at hmem
        exact hnot hmem
      simp only [List.find?_cons]
      split
      · rename_i _ heq
        exact absurd heq hf
      · exact ih hnd' h

theorem undef_ignored (m : MacroTable) (n : String) (h : ∀ d ∈ m, d.name ≠ n) : m.undef n = m := by
  unfold undef
  exact List.filter_eq_self.mpr fun a ha => by simp [h a ha]

theorem undef_not_defined (m : MacroTable) (n : String) : ¬ (m.undef n).isDefined n := by
  unfold undef isDefined lookup?
  simp only [Option.isSome_iff_exists]
  rintro ⟨a, ha⟩
  have hp := find?_property ha
  have hmem := List.mem_of_find?_eq_some ha
  simp only [List.mem_filter] at hmem
  skip
  rw [beq_iff_eq] at hp
  exact (bne_iff_ne.mp hmem.2) hp

theorem undef_defined (m : MacroTable) (n : String) (d : MacroDef) (_hd : m.lookup? n = some d) :
    (m.undef n).lookup? n = none := by
  unfold undef lookup?
  rw [List.find?_eq_none]
  intro a ha
  simp only [List.mem_filter] at ha
  exact bne_iff_ne.mp ha.2

end MacroTable

/-- Errors of a `#define` directive. -/
inductive DefineError where
  /-- No identifier follows `define`. -/
  | noName
  /-- [cpp.replace.general]/4: no whitespace between the identifier and the
  replacement list of an object-like macro. -/
  | noWhitespace
  /-- The parameter list has no closing `)`, a parameter is not an
  identifier, or `...` is not last. -/
  | badParams
  /-- [cpp.replace.general]/7: a parameter is declared twice. -/
  | duplicateParam
  /-- [cpp.replace.general]/6: `__VA_ARGS__` or `__VA_OPT__` outside the
  replacement list of a variadic function-like macro. -/
  | vaArgsMisuse
  /-- [cpp.concat]/1, [cpp.stringize]/1: `##` at an end of the replacement
  list, or `#` not followed by a parameter. -/
  | badOperators
  deriving Repr, DecidableEq

/-- [cpp.replace.general]/6. -/
def vaNames : List String := ["__VA_ARGS__", "__VA_OPT__"]

/-- True if `toks` mention `__VA_ARGS__` or `__VA_OPT__`. -/
def usesVaNames (toks : List Tok) : Bool := toks.any (fun t => vaNames.any t.isIdent)

/-- Parse the parameter list of a function-like macro: the tokens from the
`(` to the `)` that closes it ([cpp.replace.general]/11). Returns the
parameters (before `...`), whether `...` is present, and the rest. -/
def parseParams (toks : List Tok) : Option (List String × Bool × List Tok) :=
  go toks [] false
where
  go (toks : List Tok) (acc : List String) (v : Bool) : Option (List String × Bool × List Tok) :=
    match toks with
    | [] => none
    | t :: rest =>
      if t.isOp ")" then some (acc.reverse, v, rest)
      else if v then none
      else if t.isOp "..." then go rest acc true
      else if t.isIdentifier then
        match rest with
        | c :: rest' =>
          if c.isOp "," then go rest' (t.spelling :: acc) false
          else if c.isOp ")" then some ((t.spelling :: acc).reverse, false, rest')
          else none
        | [] => none
      else none

/-- [cpp.concat]/1 and [cpp.stringize]/1: `##` at the beginning or end of a
replacement list, and (for a function-like macro) `#` not followed by a
parameter. -/
def badlyPlacedOperators (repl : List Tok) (functionLike : Bool) (params : List String) : Bool :=
  repl.head?.map (·.isOp "##") == some true || repl.getLast?.map (·.isOp "##") == some true ||
    (functionLike && (repl.zip repl.tail).any (fun (a, b) =>
      a.isOp "#" && !(b.isIdentifier && (b.spelling ∈ params ∨ b.spelling == "__VA_ARGS__"
        ∨ b.spelling == "__VA_OPT__")))) ||
    (functionLike && repl.getLast?.map (·.isOp "#") == some true)

/-- Parse the preprocessing tokens after `# define` ([cpp.replace.general]/9,
/11). -/
def parseDefine (toks : List Tok) : DefineError ⊕ MacroDef :=
  match toks with
  | [] => .inl .noName
  | t :: rest =>
    if !t.isIdentifier then .inl .noName
    else
      match rest with
      | [] => .inr ⟨t.spelling, false, [], false, []⟩
      | p :: rest' =>
        if p.isOp "(" && p.ws == .none then
          match parseParams rest' with
          | none => .inl .badParams
          | some (ps, v, repl) =>
            if ps.eraseDups.length != ps.length then .inl .duplicateParam
            else if !v && usesVaNames repl then .inl .vaArgsMisuse
            else if badlyPlacedOperators repl true ps then .inl .badOperators
            else .inr ⟨t.spelling, true, ps, v, repl⟩
        else if p.ws == .none then .inl .noWhitespace
        else if usesVaNames rest then .inl .vaArgsMisuse
        else if badlyPlacedOperators rest false [] then .inl .badOperators
        else .inr ⟨t.spelling, false, [], false, rest⟩

/-- [cpp.replace.general]/9: a macro name that may be the subject of a
`#define` or `#undef` directive: not a keyword [lex.key], not one of the
identifiers with special meaning [lex.name.special], and not an
`attribute-token` of [dcl.attr], except that `likely` and `unlikely` may be
defined as function-like macros. -/
def canDefine (d : MacroDef) : Bool :=
  if d.name == "likely" || d.name == "unlikely" then d.functionLike
  else !(d.name ∈ CppStd.Lex.keywords || d.name ∈ CppStd.Lex.specialIdentifiers ||
         d.name ∈ standardAttributes)

/-- The replacement list with whitespace before its first token removed. -/
def dropLeadingWs (l : List Tok) : List Tok :=
  match l with
  | [] => []
  | t :: r => ⟨.none, t.tok, t.hide⟩ :: r

/-- Two macro definitions are the same ([cpp.replace.general]/3): same
object-like or function-like kind, same parameter spellings, replacement lists
with the same tokens separated by whitespace the same way (whitespace before
the first token does not matter). -/
def validRedefinition (d1 d2 : MacroDef) : Prop :=
  d1.functionLike = d2.functionLike ∧ d1.variadic = d2.variadic ∧ d1.params = d2.params ∧
    Tok.identical (dropLeadingWs d1.replacement) (dropLeadingWs d2.replacement)

instance (d1 d2 : MacroDef) : Decidable (validRedefinition d1 d2) := by
  unfold validRedefinition
  infer_instance

theorem validRedefinition_refl (d : MacroDef) : validRedefinition d d :=
  ⟨rfl, rfl, rfl, Tok.identical_refl _⟩

theorem validRedefinition_symm {d1 d2} (h : validRedefinition d1 d2) :
    validRedefinition d2 d1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, Tok.identical_symm h.2.2.2⟩

theorem validRedefinition_trans {d1 d2 d3} (h1 : validRedefinition d1 d2)
    (h2 : validRedefinition d2 d3) : validRedefinition d1 d3 :=
  ⟨h1.1.trans h2.1, ⟨h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
    Tok.identical_trans h1.2.2.2 h2.2.2.2⟩⟩

/-- [cpp.replace.general]/5: the number of arguments of an invocation. The
example in [cpp.rescan]/1 (`p()` for a macro without parameters) shows that a
single empty argument counts as matching an empty parameter list. -/
def argCountOK (d : MacroDef) (nargs : Nat) : Bool :=
  if !d.variadic then nargs == d.params.length || (nargs == 1 && d.params.isEmpty)
  else nargs ≥ d.params.length

/-! ## Invocations -/

/-- Result of looking for a function-like macro invocation. -/
inductive InvocationResult where
  /-- The next token is not a `(`: not an invocation. -/
  | notInvocation
  /-- No matching `)` ([cpp.replace.general]/5). -/
  | unterminated
  /-- The arguments, the tokens after the `)`, and whether the argument list
  contained a directive-introducing token ([cpp.replace.general]/12). -/
  | ok (args : List (List Tok)) (rest : List Tok) (hasDirective : Bool)
  deriving Repr, DecidableEq

/-- [cpp.pre]/2: a token that begins a directive is preceded by whitespace
containing a new-line character. -/
def couldIntroduceDirective (t : Tok) : Bool := t.ws == .newline

/-- Split the tokens after the `(` of an invocation into arguments: commas at
parenthesis depth zero separate arguments, the matching `)` ends the
invocation ([cpp.replace.general]/11, /12). `cur` is the current argument
(reversed), `acc` the earlier arguments (reversed), `hd` whether a
directive-introducing token was seen so far. -/
def splitArgs (toks : List Tok) (depth : Nat) (cur : List Tok) (acc : List (List Tok))
    (hd : Bool) : Option (List (List Tok) × List Tok × Bool) :=
  match toks with
  | [] => none
  | t :: rest =>
    if t.isOp ")" && depth == 0 then some ((cur.reverse :: acc).reverse, rest, hd)
    else if t.isOp "," && depth == 0 then
      splitArgs rest depth [] (cur.reverse :: acc) (hd || couldIntroduceDirective t)
    else if t.isOp "(" then
      splitArgs rest (depth + 1) (t :: cur) acc (hd || couldIntroduceDirective t)
    else if t.isOp ")" then
      splitArgs rest (depth - 1) (t :: cur) acc (hd || couldIntroduceDirective t)
    else splitArgs rest depth (t :: cur) acc (hd || couldIntroduceDirective t)
termination_by toks.length
decreasing_by
  all_goals simp_wf
  all_goals simp only [List.length_cons]
  all_goals omega

/-- Look for an invocation of a function-like macro whose name token is
`toks[0]` ([cpp.replace.general]/11): the `(` must be the next preprocessing
token; new-line is a normal whitespace character within an invocation. -/
def parseInvocation (toks : List Tok) : InvocationResult :=
  match toks with
  | [] => .notInvocation
  | _ :: rest =>
    match rest with
    | p :: rest' =>
      if p.isOp "(" then
        match splitArgs rest' 0 [] [] false with
        | some (args, r, hd) => .ok args r hd
        | none => .unterminated
      else .notInvocation
    | [] => .notInvocation

/-- The comma preprocessing token. -/
def commaTok : Tok := { ws := .none, tok := .operator "," }

/-- [cpp.replace.general]/12: the trailing arguments, including the separating
commas, merged into the variable arguments. -/
def mergeVarArgs (d : MacroDef) (args : List (List Tok)) : List (List Tok) :=
  let fixed := args.take d.params.length
  let trailing := args.drop d.params.length
  if trailing.isEmpty then fixed ++ [[]]
  else fixed ++ [(trailing.flatMap (fun a => a ++ [commaTok])).dropLast]

/-! ## [cpp.stringize] The `#` operator -/

/-- Escape the spelling of a token for stringization ([cpp.stringize]/2): a
reverse solidus is inserted before each `"` and `\` of a header-name,
character-literal or string-literal, and each new-line character becomes
`\n`. -/
def stringizedSpelling (t : Tok) : String :=
  let escape := t.tok.isCharacterStringLiteral || t.tok.headerChars.isSome
  String.ofList ((t.spelling.toList.flatMap (fun c =>
    (if escape && (c == '"' || c == '\\') then ['\\'] else []) ++
    (if c == '\n' then ['\\', 'n'] else [c]))))

/-- [cpp.stringize]/2: the character string literal for a stringizing
argument: each whitespace between tokens becomes one space, leading and
trailing whitespace is deleted, placemarkers are excluded. -/
def stringize (arg : List Tok) : String :=
  let ts := arg.filter (fun t => !t.isPlacemarker)
  let parts := (ts.head?.map stringizedSpelling).toList ++
    (ts.tail.map (fun t => (if t.ws != .none then " " else "") ++ stringizedSpelling t))
  "\"" ++ parts.foldl (· ++ ·) "" ++ "\""

/-- The string-literal token produced by stringizing. -/
def stringizeTok (arg : List Tok) : Tok :=
  { ws := .none, tok := .stringLiteral (stringize arg) }

/-! ## [cpp.concat] The `##` operator -/

/-- [cpp.concat]/3: concatenate two preprocessing tokens; `none` if the
result is not a valid preprocessing token. -/
def paste (a b : PToken) : Option PToken :=
  match a, b with
  | .placemarker, .placemarker => some .placemarker
  | .placemarker, x => some x
  | x, .placemarker => some x
  | x, y =>
    match classify (x.spelling ++ y.spelling) with
    | some r => if r.isPlacemarker then none else some r
    | none => none

#guard paste (.identifier "x") (.ppNumber "1") = some (.identifier "x1")
#guard paste (.ppNumber "1") (.ppNumber ".5") = some (.ppNumber "1.5")
#guard (paste (.operator "/") (.operator "/") = none)
#guard paste (.identifier "vers") (.ppNumber "2") = some (.identifier "vers2")
#guard paste (.operator "#") (.operator "#") = some (.operator "##")
#guard paste .placemarker (.identifier "a") = some (.identifier "a")
#guard (paste .placemarker .placemarker = some .placemarker)

/-! ## [cpp.subst] Argument substitution -/

/-- A token under substitution, recording whether it came from an argument:
then a `##` in it is not the paste operator ([cpp.concat]/3). -/
structure STok where
  tok : Tok
  fromArg : Bool
  deriving Repr, DecidableEq

/-- The placemarker preprocessing token. -/
def placemarkerTok : Tok := { ws := .none, tok := .placemarker }

/-- The index of the parameter named by `t`, or `params.length` for
`__VA_ARGS__` in a variadic macro ([cpp.subst]/2). -/
def paramIndex (d : MacroDef) (t : Tok) : Option Nat :=
  if t.isIdent "__VA_ARGS__" && d.variadic then some d.params.length
  else d.params.idxOf? t.spelling

/-- The argument for parameter `i` (the variable arguments for
`params.length`). -/
def argument (d : MacroDef) (args : List (List Tok)) (i : Nat) : List Tok :=
  (mergeVarArgs d args)[i]!

/-- True if `t` is `__VA_OPT__` immediately followed by `(`; then `some`
holds the tokens of the va-opt-replacement and the rest after its `)`
([cpp.subst]/4). -/
def vaOpt? (t : Tok) (rest : List Tok) : Option (List Tok × List Tok) :=
  if t.isIdent "__VA_OPT__" then
    match rest with
    | p :: rest' =>
      if p.isOp "(" && p.ws == .none then
        match splitArgs rest' 0 [] [] false with
        | some (args, r, _) => some (args.flatMap id, r)
        | none => none
      else none
    | [] => none
  else none

/-- The token following `t` in `rest` is the `##` operator of the
replacement list. -/
def followedByPaste (rest : List Tok) : Bool := rest.head?.map (·.isOp "##") == some true

/-- An argument substituted adjacent to `##`: a placemarker if it consists of
no preprocessing tokens ([cpp.concat]/2). -/
def rawArg (n : String) (a : List Tok) : List STok :=
  if a.isEmpty then [⟨placemarkerTok, true⟩] else a.map (fun x => ⟨x.hide' n, true⟩)

/-- Argument tokens substituted into the replacement list of macro `n`: the
name of the macro being replaced is no longer available for them
([cpp.rescan]/2). -/
def argTok (n : String) (x : Tok) : STok := ⟨x.hide' n, true⟩

/-- [cpp.concat]/3: each `##` of the replacement list (not from an argument)
is deleted and its neighbours are concatenated. -/
def processPaste : List STok → Option (List STok)
  | a :: p :: b :: rest =>
    if p.tok.isOp "##" && !p.fromArg then
      match paste a.tok.tok b.tok.tok with
      | some r => processPaste (⟨{ a.tok with tok := r }, false⟩ :: rest)
      | none => none
    else (processPaste (p :: b :: rest)).map (a :: ·)
  | l => some l
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals simp only [List.length_cons]
  all_goals omega

/-! Mutual block: macro expansion ([cpp.rescan]), argument substitution
([cpp.subst]) and the argument of `__VA_OPT__`. Tokens adjacent to `#` or
`##` take the raw argument (a placemarker for an empty argument), the others
take the expanded argument. `fuel` bounds the recursion. -/

mutual

def expand (fuel : Nat) (m : MacroTable) (toks : List Tok) : Option (List Tok) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match toks with
    | [] => some []
    | t :: rest =>
      if t.isIdentifier && !(t.hide.contains t.spelling) then
        match m.lookup? t.spelling with
        | none => (expand fuel' m rest).map (t :: ·)
        | some d =>
          if !d.functionLike then
            match substitute fuel' m d [] d.replacement with
            | none => none
            | some sub =>
              expand fuel' m ((sub.filter (fun s => !s.tok.isPlacemarker)).map (·.tok) ++ rest)
          else
            match parseInvocation (t :: rest) with
            | .notInvocation => (expand fuel' m rest).map (t :: ·)
            | .unterminated => none
            | .ok args rest' hd =>
              if hd || !(argCountOK d args.length) then none
              else
                match substitute fuel' m d args d.replacement with
                | none => none
                | some sub =>
                  expand fuel' m ((sub.filter (fun s => !s.tok.isPlacemarker)).map (·.tok) ++ rest')
      else (expand fuel' m rest).map (t :: ·)

/-- [cpp.subst] and [cpp.concat]/3 for the replacement list `repl` of `d`
invoked with `args`: substitution, then pasting. -/
def substitute (fuel : Nat) (m : MacroTable) (d : MacroDef) (args : List (List Tok))
    (repl : List Tok) : Option (List STok) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match substituteGo fuel' m d args repl false [] with
    | none => none
    | some s => processPaste s

/-- Substitution step ([cpp.subst]/1): parameters adjacent to `#` or `##`
take the raw argument, the others the expanded argument. -/
def substituteGo (fuel : Nat) (m : MacroTable) (d : MacroDef) (args : List (List Tok))
    (repl : List Tok) (afterPaste : Bool) (acc : List STok) : Option (List STok) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match repl with
    | [] => some acc.reverse
    | t :: rest =>
      if d.functionLike && t.isOp "#" then
        match rest with
        | p :: rest' =>
          match vaOpt? p rest' with
          | some (contents, rest'') =>
            match vaOptArg fuel' m d args contents with
            | some a => substituteGo fuel' m d args rest'' false (⟨stringizeTok a, false⟩ :: acc)
            | none => none
          | none =>
            match paramIndex d p with
            | some i =>
              substituteGo fuel' m d args rest' false (⟨stringizeTok (argument d args i), false⟩ :: acc)
            | none => none
        | [] => none
      else
        match vaOpt? t rest with
        | some (contents, rest') =>
          match vaOptArg fuel' m d args contents with
          | some a =>
            if afterPaste || followedByPaste rest' then
              substituteGo fuel' m d args rest' false ((rawArg d.name a).reverse ++ acc)
            else substituteGo fuel' m d args rest' false ((a.map (argTok d.name)).reverse ++ acc)
          | none => none
        | none =>
          match paramIndex d t with
          | some i =>
            if afterPaste || followedByPaste rest then
              substituteGo fuel' m d args rest false ((rawArg d.name (argument d args i)).reverse ++ acc)
            else
              match expand fuel' m (argument d args i) with
              | some a =>
                substituteGo fuel' m d args rest false ((a.map (argTok d.name)).reverse ++ acc)
              | none => none
          | none =>
            if t.isOp "##" then substituteGo fuel' m d args rest true (⟨t.hide' d.name, false⟩ :: acc)
            else substituteGo fuel' m d args rest false (⟨t.hide' d.name, false⟩ :: acc)

/-- The argument of a `va-opt-replacement` ([cpp.subst]/4): a single
placemarker if the variable arguments are empty, otherwise the expansion of
the contained tokens as replacement list of the current macro, before
removal of placemarker tokens, rescanning and further replacement. -/
def vaOptArg (fuel : Nat) (m : MacroTable) (d : MacroDef) (args : List (List Tok))
    (contents : List Tok) : Option (List Tok) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match vaArgsEmpty fuel' m d args with
    | some true => some [placemarkerTok]
    | some false => (substitute fuel' m d args contents).map (fun s => s.map (·.tok))
    | none => none

/-- Whether the variable arguments, substituted as neither operand of `#` nor
`##`, consist of no preprocessing tokens ([cpp.subst]/4). -/
def vaArgsEmpty (fuel : Nat) (m : MacroTable) (d : MacroDef) (args : List (List Tok)) :
    Option Bool :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if !d.variadic then some true
    else (expand fuel' m (argument d args d.params.length)).map (fun ts => ts.isEmpty)

end

/-- Tokens that are not identifiers, whose name is hidden, or that are not
defined are kept unchanged by macro replacement. -/
theorem expand_keep (m : MacroTable) (toks : List Tok)
    (h : ∀ t ∈ toks, !t.isIdentifier ∨ t.hide.contains t.spelling ∨ m.lookup? t.spelling = none) :
    expand (toks.length + 1) m toks = some toks := by
  induction toks with
  | nil => simp [expand]
  | cons t rest ih =>
    have hrest := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [expand]
    cases hc : t.isIdentifier && !t.hide.contains t.spelling with
    | true =>
      have hn : m.lookup? t.spelling = none := by
        rcases h t (List.mem_cons_self ..) with h1 | h2 | h3
        · have h1' : t.isIdentifier = false := by simpa using h1
          simp [h1'] at hc
        · rw [h2] at hc
          simp at hc
        · exact h3
      simp only [reduceIte, hn]
      show Option.map (fun x => t :: x) (expand (rest.length + 1) m rest) = some (t :: rest)
      rw [hrest]
      rfl
    | false =>
      show Option.map (fun x => t :: x) (expand (rest.length + 1) m rest) = some (t :: rest)
      rw [hrest]
      rfl

/-! ### Checks: the draft's examples -/

/-- A runtime check: `#eval check b` fails the build if `b` is `false`; used for
the draft's examples, whose evaluation is too long for the kernel's `decide`. -/
def check (b : Bool) : IO Unit :=
  if b then pure () else throw (IO.Error.userError "check failed")

/-- The macro definitions of a list of `#define` lines. -/
def macroTableOf (lines : List String) : MacroTable :=
  lines.flatMap (fun l => match parseDefine ((lexText l).get!.drop 2) with
    | .inr d => [d]
    | .inl _ => [])

/-- Expand a source line with the macro table given as `#define` lines;
`["?"]` if the expansion fails (the program is ill-formed). -/
def expandedSpellings (defines : List String) (src : String) : List String :=
  ((expand 60 (macroTableOf defines) ((lexText src).get!)).map Tok.spellings).getD ["?"]

/-- Parse a `#define` line; `none` if ill-formed. -/
def defineOf (l : String) : Option MacroDef :=
  match parseDefine ((lexText l).get!.drop 2) with
  | .inr d => some d
  | .inl _ => none

/-- The error of an ill-formed `#define` line, if any. -/
def errorOf (l : String) : Option DefineError :=
  match parseDefine ((lexText l).get!.drop 2) with
  | .inl e => some e
  | .inr _ => none

/-- Apply `f` to the definitions of two `#define` lines. -/
def both (a b : String) (f : MacroDef → MacroDef → Bool) : Bool :=
  match defineOf a, defineOf b with
  | some d1, some d2 => f d1 d2
  | _, _ => false

/-- The macro definitions of the example in [cpp.rescan]/1, after the
`#undef x` and the second `#define x`. -/
def rescanDefines : List String :=
  ["#define f(a) f(x * (a))", "#define x 2", "#define g f", "#define z z[0]", "#define h g(~",
   "#define m(a) a(w)", "#define w 0,1", "#define t(a) a", "#define p() int", "#define q(x) x",
   "#define r(x,y) x ## y", "#define str(x) # x"]

/-- [cpp.rescan]/1, example: the first two lines of output. -/
def rescanExpected1 : List String :=
  ["f", "(", "2", "*", "(", "y", "+", "1", ")", ")", "+", "f", "(", "2", "*", "(", "f", "(",
   "2", "*", "(", "z", "[", "0", "]", ")", ")", ")", ")", "%", "f", "(", "2", "*", "(", "0",
   ")", ")", "+", "t", "(", "1", ")", ";"]
#eval check (expandedSpellings rescanDefines "f(y+1) + f(f(z)) % t(t(g)(0) + t)(1);" == rescanExpected1)

def rescanExpected2 : List String :=
  ["f", "(", "2", "*", "(", "2", "+", "(", "3", ",", "4", ")", "-", "0", ",", "1", ")",
   ")", "|", "f", "(", "2", "*", "(", "~", "5", ")", ")", "&", "f", "(", "2", "*", "(",
   "0", ",", "1", ")", ")", "^", "m", "(", "0", ",", "1", ")", ";"]
#eval check (expandedSpellings rescanDefines "g(x+(3,4)-w) | h 5) & m (f)^m(m);" == rescanExpected2)
#eval check (expandedSpellings rescanDefines "p() i[q()] = { q(1), r(2,3), r(4,), r(,5), r(,) };" ==
    ["int", "i", "[", "]", "=", "{", "1", ",", "23", ",", "4", ",", "5", ",", "}", ";"])
#eval check (expandedSpellings rescanDefines "char c[2][6] = { str(hello), str() };" ==
    ["char", "c", "[", "2", "]", "[", "6", "]", "=", "{", "\"hello\"", ",", "\"\"", "}", ";"])

/-- [cpp.subst]/1, example. -/
def substDefines : List String :=
  ["#define LPAREN() (", "#define G(Q) 42", "#define F(R, X, ...)  __VA_OPT__(G R X) )"]
#eval check (expandedSpellings substDefines "int x = F(LPAREN(), 0, <:-);" == ["int", "x", "=", "42", ";"])

/-- [cpp.subst]/4, example. -/
def vaDefines : List String :=
  ["#define F(...) f(0 __VA_OPT__(,) __VA_ARGS__)", "#define EMP",
   "#define G(X, ...) f(0, X __VA_OPT__(,) __VA_ARGS__)",
   "#define SDEF(sname, ...) S sname __VA_OPT__(= { __VA_ARGS__ })"]
#eval check (expandedSpellings vaDefines "F(a, b, c)" == ["f", "(", "0", "a", ",", "b", ",", "c", ")"])
#eval check (expandedSpellings vaDefines "F()" == ["f", "(", "0", ")"])
#eval check (expandedSpellings vaDefines "F(EMP)" == ["f", "(", "0", ")"])
#eval check (expandedSpellings vaDefines "G(a, b, c)" == ["f", "(", "0", ",", "a", "b", ",", "c", ")"])
#eval check (expandedSpellings vaDefines "G(a, )" == ["f", "(", "0", ",", "a", ")"])
#eval check (expandedSpellings vaDefines "G(a)" == ["f", "(", "0", ",", "a", ")"])
#eval check (expandedSpellings vaDefines "SDEF(foo);" == ["S", "foo", ";"])
#eval check (expandedSpellings vaDefines "SDEF(bar, 1, 2);" == ["S", "bar", "=", "{", "1", ",", "2", "}", ";"])
#eval check (expandedSpellings ["#define H2(X, Y, ...) __VA_OPT__(X ## Y,) __VA_ARGS__"] "H2(a, b, c, d)" ==
    ["ab", "c", ",", "d"])
#eval check (expandedSpellings ["#define H3(X, ...) #__VA_OPT__(X##X X##X)"] "H3(, 0)" == ["\"\""])
#eval check (expandedSpellings ["#define H4(X, ...) __VA_OPT__(a X ## X) ## b"] "H4(, 1)" == ["a", "b"])
#eval check (expandedSpellings ["#define H5A(...) __VA_OPT__() __VA_OPT__()", "#define H5B(X) a ## X ## b",
    "#define H5C(X) H5B(X)"] "H5C(H5A())" == ["ab"])

/-- [cpp.concat]/4, example. -/
def debugDefines : List String :=
  ["#define str(s) # s", "#define xstr(s) str(s)",
   "#define debug(s, t) printf(\"x\" # s \"= %d, x\" # t \"= %s\", x ## s, x ## t)"]
#eval check (expandedSpellings debugDefines "debug(1, 2);" ==
    ["printf", "(", "\"x\"", "\"1\"", "\"= %d, x\"", "\"2\"", "\"= %s\"", ",", "x1", ",", "x2", ")", ";"])
#eval check (expandedSpellings ["#define INCFILE(n)  vers ## n", "#define xstr(s) str(s)", "#define str(s) # s"]
    "#include xstr(INCFILE(2).h)" == ["#", "include", "\"vers2.h\""])
#eval check (expandedSpellings ["#define glue(a, b)  a ## b", "#define xglue(a, b) glue(a, b)",
    "#define HIGHLOW     \"hello\"", "#define LOW         LOW \", world\""]
    "glue(HIGH, LOW); xglue(HIGH, LOW)" == ["\"hello\"", ";", "\"hello\"", "\", world\""])
/- [cpp.concat]/5: a `##` produced by expansion is not the paste operator. -/
#eval check (expandedSpellings ["#define hash_hash # ## #", "#define mkstr(a) # a",
    "#define in_between(a) mkstr(a)", "#define join(c, d) in_between(c hash_hash d)"]
    "join(x, y);" == ["\"x ## y\"", ";"])
/- [cpp.concat]/6: placemarkers. -/
#eval check (expandedSpellings ["#define t(x,y,z) x ## y ## z"]
    "{ t(1,2,3), t(,4,5), t(6,,7), t(8,9,), t(10,,), t(,11,), t(,,12), t(,,) }" ==
    ["{", "123", ",", "45", ",", "67", ",", "89", ",", "10", ",", "11", ",", "12", ",", "}"])

/- [cpp.replace.general]/3, example: valid redefinitions (whitespace and
comments between tokens need only be present, not identical in amount). -/
#guard both "#define OBJ_LIKE      (1-1)" "#define OBJ_LIKE      (1-1)" (fun d1 d2 => decide (validRedefinition d1 d2))
#guard both "#define FUNC_LIKE(a)   ( a )" "#define FUNC_LIKE( a )(     a /* note the whitespace */ )" (fun d1 d2 => decide (validRedefinition d1 d2))
/- The invalid ones: different token sequence, different whitespace separation,
different parameter spelling. -/
#guard both "#define OBJ_LIKE    (1-1)" "#define OBJ_LIKE    (0)" (fun d1 d2 => !decide (validRedefinition d1 d2))
#guard both "#define OBJ_LIKE    (1-1)" "#define OBJ_LIKE    (1 - 1)" (fun d1 d2 => !decide (validRedefinition d1 d2))
#guard both "#define FUNC_LIKE(a) ( a )" "#define FUNC_LIKE(b) ( b )" (fun d1 d2 => !decide (validRedefinition d1 d2))
/- Ill-formed definitions ([cpp.replace]/2). -/
#guard defineOf "#define X" = some ⟨"X", false, [], false, []⟩
#guard errorOf "#define BAD(x,x) x" = some .duplicateParam
#guard errorOf "#define BAD(x x) x" = some .badParams
#guard errorOf "#define BAD __VA_ARGS__" = some .vaArgsMisuse
#guard errorOf "#define X(1) 1" = some .badParams
#guard errorOf "#define X ## a" = some .badOperators
#guard errorOf "#define X(a) # a ## # b" = some .badOperators
#guard errorOf "#define X(a) # a ##" = some .badOperators
#guard errorOf "#define X(a) ## a" = some .badOperators
/- [cpp.replace.general]/9. -/
#guard (defineOf "#define likely(x) [[likely]] x").map canDefine = some true
#guard (defineOf "#define int 1").map canDefine = some false
#guard (defineOf "#define likely").map canDefine = some false
#guard (defineOf "#define import 1").map canDefine = some false
#guard (defineOf "#define nodiscard 1").map canDefine = some false
#guard (defineOf "#define x 1").map canDefine = some true
/- [cpp.scope]/2. -/
#guard (macroTableOf ["#define x 3"]).undef "x" = []
#guard (macroTableOf ["#define x 3", "#define x 4"]).map (·.name) = ["x", "x"]
#guard ((macroTableOf ["#define x 3"]).lookup? "x").map (·.name) = some "x"
#guard !((macroTableOf ["#define x 3"]).undef "x").isDefined "x"

end CppStd.Preprocessor.Part01
