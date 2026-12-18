import CppStd.Core
import CppStd.Preprocessor.Part02.Token

/-!
# [cpp.pragma.op] Pragma operator
-/

namespace CppStd.Preprocessor.Part02

open CppStd.Lex

/-! ## Destringization ([cpp.pragma.op]/1) -/

/-- [cpp.pragma.op]/1: "replacing each escape sequence `\"` by a double-quote,
and replacing each escape sequence `\\` by a single backslash", read left to
right; every other character is retained. -/
def replaceEscapeSequences : List Char → List Char
  | '\\' :: '\\' :: cs => '\\' :: replaceEscapeSequences cs
  | '\\' :: '"' :: cs => '"' :: replaceEscapeSequences cs
  | c :: cs => c :: replaceEscapeSequences cs
  | [] => []

/-- "deleting any `encoding-prefix`": the `encoding-prefix` of a
string-literal spelling ([lex.string]) is removed. -/
def dropEncodingPrefix : List Char → List Char
  | 'u' :: '8' :: '"' :: rest => '"' :: rest
  | 'u' :: '8' :: 'R' :: '"' :: rest => 'R' :: '"' :: rest
  | 'u' :: '"' :: rest => '"' :: rest
  | 'U' :: '"' :: rest => '"' :: rest
  | 'L' :: '"' :: rest => '"' :: rest
  | 'u' :: 'R' :: '"' :: rest => 'R' :: '"' :: rest
  | 'U' :: 'R' :: '"' :: rest => 'R' :: '"' :: rest
  | 'L' :: 'R' :: '"' :: rest => 'R' :: '"' :: rest
  | cs => cs

/-- "deleting the leading and trailing double-quotes". -/
def dropQuotes (cs : List Char) : List Char :=
  match takeUntil '"' cs with
  | (before, _ :: after) => before ++ after.dropLast
  | _ => cs

/-- [cpp.pragma.op]/1: a `string-literal` is *destringized* by deleting any
`encoding-prefix`, deleting the leading and trailing double-quotes, replacing
each escape sequence `\"` by a double-quote, and replacing each escape
sequence `\\` by a single backslash. -/
def destringize (sl : StringLiteral) : List Char :=
  replaceEscapeSequences (dropQuotes (dropEncodingPrefix sl.spelling.toList))

/-- For a plain (non-raw) string-literal, destringization is the escape
replacement applied to the characters between the quotes. -/
theorem destringize_plain (sl : StringLiteral) (h : sl.raw = false) :
    destringize sl = replaceEscapeSequences sl.chars := by
  have hp : sl.spelling.toList =
      sl.encPrefix.spelling.toList ++ ['"'] ++ sl.chars ++ ['"'] := by
    simp [StringLiteral.spelling, h]
  unfold destringize
  rw [hp]
  cases sl.encPrefix <;>
    simp [dropEncodingPrefix, dropQuotes, takeUntil, EncodingPrefix.spelling] <;> rfl

/-! ## Pragma directives ([cpp.pragma]) -/

/-- The implementation-defined behavior of a `#pragma` directive
([cpp.pragma]/1), as explicit implementation choices: "causes the
implementation to behave in an implementation-defined manner. The behavior may
cause translation to fail or cause the translator or the resulting program to
behave in a non-conforming manner. Any pragma that is not recognized by the
implementation is ignored." -/
structure PragmaImpl where
  /-- The implementation's own description of the behavior of a pragma. -/
  Effect : Type
  /-- The behavior of an ignored pragma. -/
  ignored : Effect
  /-- The pragmas, by their `pp-tokens`, that the implementation recognizes. -/
  recognizes : List PPTok → Bool
  /-- The implementation-defined manner of behavior for each pragma. -/
  effect : List PPTok → Effect
  /-- Any pragma that is not recognized by the implementation is ignored. -/
  unrecognized_ignored : ∀ ts, recognizes ts = false → effect ts = ignored
  /-- Whether a behavior causes translation to fail. -/
  failsTranslation : Effect → Bool
  /-- Whether a behavior causes the translator or the resulting program to
  behave in a non-conforming manner. -/
  nonConforming : Effect → Bool

/-- [cpp.pragma]/1: executing `# pragma pp-tokens` causes the implementation
to behave in its implementation-defined manner for those `pp-tokens`. -/
def execPragmaDirective (impl : PragmaImpl) (ts : List PPTok) : impl.Effect :=
  impl.effect ts

/-- An unrecognized pragma is ignored: its behavior is the ignored one. -/
theorem execPragmaDirective_ignored (impl : PragmaImpl) {ts : List PPTok}
    (h : impl.recognizes ts = false) :
    execPragmaDirective impl ts = impl.ignored := impl.unrecognized_ignored ts h

/-- [cpp.pragma]/1: the class of the behavior of a pragma directive:
implementation-defined for a pragma the implementation recognizes, defined
(ignored) for one it does not. -/
def execPragmaDirective_class (impl : PragmaImpl) (ts : List PPTok) : BehaviorClass :=
  if impl.recognizes ts then .implementationDefined else .defined

theorem execPragmaDirective_class_of_unrecognized (impl : PragmaImpl) {ts : List PPTok}
    (h : impl.recognizes ts = false) : execPragmaDirective_class impl ts = .defined := by
  simp [execPragmaDirective_class, h]

/-- The behavior of a pragma directive is implementation-defined exactly for the
pragmas the implementation recognizes; all others are ignored. The ways a
recognized pragma may make translation fail or the program non-conforming are
recorded by `failsTranslation` and `nonConforming`. -/
theorem execPragmaDirective_conformance (impl : PragmaImpl) (ts : List PPTok) :
    execPragmaDirective_class impl ts = .implementationDefined ↔ impl.recognizes ts = true := by
  simp [execPragmaDirective_class]

/-! ## The pragma operator ([cpp.pragma.op]/1) -/

/-- A unary operator expression of the form `_Pragma ( string-literal )`
([cpp.pragma.op]/1), by its `string-literal` operand. -/
structure PragmaOperator where
  /-- The `string-literal` operand, as spelled. -/
  literal : StringLiteral
  deriving Repr, DecidableEq, Inhabited

/-- The four preprocessing tokens of the unary operator expression. -/
def PragmaOperator.tokens (p : PragmaOperator) : List PPTok :=
  [.identifier "_Pragma", .opOrPunc "(", .stringLiteral p.literal, .opOrPunc ")"]

theorem PragmaOperator.tokens_length (p : PragmaOperator) : p.tokens.length = 4 := rfl

/-- [cpp.pragma.op]/1: "The resulting sequence of characters is processed
through translation phase 3 to produce preprocessing tokens". -/
def PragmaOperator.ppTokens (p : PragmaOperator) : Option (List PPTok) :=
  phase3 (destringize p.literal)

/-- [lex.phases]/3: the destringized operand shall not end in an incomplete
preprocessing token or an incomplete comment. -/
def PragmaOperator.WellFormed (p : PragmaOperator) : Prop := p.ppTokens.isSome = true

instance (p : PragmaOperator) : Decidable p.WellFormed := by
  unfold PragmaOperator.WellFormed; infer_instance

/-- The preprocessing tokens executed by a well-formed pragma operator. -/
def PragmaOperator.executedTokens (p : PragmaOperator) : List PPTok := p.ppTokens.getD []

theorem PragmaOperator.executedTokens_spec (p : PragmaOperator) (h : p.WellFormed) :
    p.ppTokens = some (p.executedTokens) := by
  unfold executedTokens
  unfold PragmaOperator.WellFormed at h
  cases h'' : p.ppTokens with
  | none => rw [h''] at h; simp at h
  | some ts => simp

/-- [cpp.pragma.op]/1: processing a pragma operator expression: the operand is
destringized, lexed by phase 3 and the resulting preprocessing tokens are
executed as if they were the `pp-tokens` in a pragma directive. -/
def PragmaOperator.process (impl : PragmaImpl) (p : PragmaOperator) :
    Option impl.Effect :=
  p.ppTokens.map (execPragmaDirective impl)

/-- The effect of processing a well-formed pragma operator is that of executing
a pragma directive whose `pp-tokens` are its executed tokens: "executed as if
they were the `pp-tokens` in a pragma directive". -/
theorem PragmaOperator.process_spec (impl : PragmaImpl) (p : PragmaOperator)
    (h : p.WellFormed) :
    p.process impl = some (execPragmaDirective impl (p.executedTokens)) := by
  unfold process
  rw [executedTokens_spec p h]; rfl

/-- [lex.phases]/3 (a sequence that ends in a incomplete preprocessing token is
ill-formed) applied to the destringized operand, as a requirement whose
violation makes the program ill-formed. -/
def PragmaOperator.wellFormedRequirement (p : PragmaOperator) : Requirement :=
  ⟨p.WellFormed, .illFormed⟩

/-- The conformance of a pragma operator expression: well-formed when its
destringized operand lexes completely, ill-formed otherwise. -/
def PragmaOperator.conformance (p : PragmaOperator) : Conformance :=
  if p.WellFormed then .wellFormed else .illFormed

theorem PragmaOperator.conformance_iff (p : PragmaOperator) :
    p.conformance = .wellFormed ↔ p.WellFormed := by
  by_cases h : p.WellFormed <;> simp [conformance, h]

/-- A pragma operator expression whose operand names no pragma the
implementation recognizes is ignored, just like an unrecognized pragma
directive. -/
theorem PragmaOperator.process_unrecognized (impl : PragmaImpl) (p : PragmaOperator)
    (h : p.WellFormed) (h' : impl.recognizes p.executedTokens = false) :
    p.process impl = some impl.ignored := by
  rw [process_spec impl p h, execPragmaDirective_ignored impl h']

/-- The destringized operand ends in a incomplete preprocessing token iff the
pragma operator has no effect. -/
theorem PragmaOperator.process_eq_none_iff (impl : PragmaImpl) (p : PragmaOperator) :
    p.process impl = none ↔ ¬ p.WellFormed := by
  simp [process, PragmaOperator.WellFormed]

/-- [cpp.pragma.op]/2: the pragma operator is processed in the same way whether
it appears literally or results from macro replacement: processing depends only
on the `string-literal` operand token. -/
theorem PragmaOperator.process_congr (impl : PragmaImpl) {p q : PragmaOperator}
    (h : p.literal = q.literal) : p.process impl = q.process impl := by
  cases p; cases q; simp_all [process, ppTokens]

/-! ### Removal of the four preprocessing tokens -/

/-- [cpp.pragma.op]/1 last sentence: "The original four preprocessing tokens
in the unary operator expression are removed." A single left-to-right pass over
a `pp-tokens` sequence: each pragma operator expression is replaced by nothing
and its operand is recorded. -/
def PragmaOperator.scan : List PPTok → List PPTok × List StringLiteral
  | .identifier "_Pragma" :: .opOrPunc "(" :: .stringLiteral sl :: .opOrPunc ")" :: rest =>
      let (remaining, operands) := PragmaOperator.scan rest
      (remaining, sl :: operands)
  | t :: rest =>
      let (remaining, operands) := PragmaOperator.scan rest
      (t :: remaining, operands)
  | [] => ([], [])

/-- The `pp-token` sequence after every pragma operator expression has been
executed and its four tokens removed. -/
def removePragmaOperators (ts : List PPTok) : List PPTok := (PragmaOperator.scan ts).1

/-- The operands of the pragma operator expressions of a `pp-token` sequence,
in order. -/
def pragmaOperands (ts : List PPTok) : List StringLiteral := (PragmaOperator.scan ts).2

/-- Exactly four preprocessing tokens are removed per pragma operator
expression; no other token is removed or added. -/
theorem removePragmaOperators_length (ts : List PPTok) :
    (removePragmaOperators ts).length + 4 * (pragmaOperands ts).length = ts.length := by
  unfold removePragmaOperators pragmaOperands
  fun_induction PragmaOperator.scan ts
  all_goals simp_all <;> omega

/-- If a `pp-token` sequence contains no pragma operator expression, it is
left unchanged. -/
theorem removePragmaOperators_of_no_operands {ts : List PPTok}
    (h : pragmaOperands ts = []) : removePragmaOperators ts = ts := by
  unfold removePragmaOperators pragmaOperands at *
  fun_induction PragmaOperator.scan ts
  all_goals simp_all

/-- No tokens are added: the result is a sublist of the original sequence. -/
theorem removePragmaOperators_sublist (ts : List PPTok) :
    (removePragmaOperators ts).Sublist ts := by
  unfold removePragmaOperators
  fun_induction PragmaOperator.scan ts
  · rename_i sl rest remaining operands h ih
    rw [h] at ih
    simp only at ih ⊢
    exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons _ ih)))
  · rename_i h ih
    rw [h] at ih
    simp only at ih ⊢
    exact List.Sublist.cons_cons _ ih
  · simp

/-- A pragma operator expression's own four tokens are all removed, leaving
nothing; its operand is recorded. -/
theorem removePragmaOperators_tokens (p : PragmaOperator) :
    removePragmaOperators p.tokens = [] ∧ pragmaOperands p.tokens = [p.literal] := by
  simp [PragmaOperator.tokens, removePragmaOperators, pragmaOperands, PragmaOperator.scan]

/-- The pragma operator expressions of a `pp-token` sequence are processed in
order by a sequence that begins with a well-formed pragma operator expression. -/
theorem removePragmaOperators_cons (p : PragmaOperator) (ts : List PPTok) :
    removePragmaOperators (p.tokens ++ ts) = removePragmaOperators ts ∧
      pragmaOperands (p.tokens ++ ts) = p.literal :: pragmaOperands ts := by
  simp [PragmaOperator.tokens, removePragmaOperators, pragmaOperands, PragmaOperator.scan]

/-! ### Execution in a token sequence ([lex.phases]/4) -/

/-- The effects of executing every pragma operator expression of a
`pp-token` sequence, in order; `none` for an operand whose destringized
characters end in a incomplete preprocessing token. -/
def pragmaOperatorEffects (impl : PragmaImpl) (ts : List PPTok) : List (Option impl.Effect) :=
  (pragmaOperands ts).map (PragmaOperator.process impl ∘ PragmaOperator.mk)

/-- The result of translation phase 4 on a `pp-token` sequence as far as pragma
operator expressions are concerned: the effects of each expression and the
sequence with the four tokens of each expression removed. -/
def executePragmaOperators (impl : PragmaImpl) (ts : List PPTok) :
    List (Option impl.Effect) × List PPTok :=
  (pragmaOperatorEffects impl ts, removePragmaOperators ts)

/-! ### Stringizing (local model) -/

/-- Whether a preprocessing token is a `header-name`, `character-literal`,
`string-literal`, `user-defined-character-literal` or `user-defined-string-literal`
(header-names are not modelled). -/
def isLiteralTok : PPTok → Bool
  | .stringLiteral _ | .characterLiteral _ _ | .userDefinedStringLiteral _ _ |
    .userDefinedCharacterLiteral _ _ _ => true
  | _ => false

/-- [cpp.replace] (the `#` operator), local model: in the stringized spelling
of a literal token, a `\` is inserted before each `"` and `\` character
(including the delimiting quotes); other tokens keep their spelling. -/
def stringizedSpelling (t : PPTok) : List Char :=
  let cs := t.spelling.toList
  if isLiteralTok t then
    cs.flatMap fun c => if c = '"' || c = '\\' then ['\\', c] else [c]
  else cs

/-- [cpp.replace] (the `#` operator), local model: each occurrence of white
space between the argument's preprocessing tokens becomes a single space
character (`seps` records, between consecutive argument tokens, whether white
space occurred); whitespace before the first and after the last token is
deleted; the result is enclosed in double quotes. -/
def stringizeTokens (seps : List Bool) (ts : List PPTok) : StringLiteral :=
  StringLiteral.plain (stringizeAux seps ts)
where
  stringizeAux : List Bool → List PPTok → List Char
    | _, [] => []
    | [], [t] => stringizedSpelling t
    | [], t :: ts => stringizedSpelling t ++ stringizeAux [] ts
    | _ :: _, [t] => stringizedSpelling t
    | s :: seps, t :: ts =>
        stringizedSpelling t ++ (if s then [' '] else []) ++ stringizeAux seps ts

/-! ### Example ([cpp.pragma.op]/2) -/

/-- The `#pragma` directive of the example: `#pragma listing on "..\listing.dir"`. -/
def listingPragmaTokens : List PPTok :=
  [.identifier "listing", .identifier "on",
    .stringLiteral (StringLiteral.plain "..\\listing.dir".toList)]

-- the pp-tokens of the directive
#guard phase3 "listing on \"..\\listing.dir\"".toList = some listingPragmaTokens

/-- The pragma operator expression of the example,
`_Pragma ( "listing on \"..\\listing.dir\"" )`. -/
def listingOperator : PragmaOperator :=
  { literal := StringLiteral.plain "listing on \\\"..\\\\listing.dir\\\"".toList }

-- lexing the expression as written yields the four tokens
#guard pragmaOperands
    (phase3 "_Pragma ( \"listing on \\\"..\\\\listing.dir\\\"\" )" |>.getD []) = [listingOperator.literal]
#guard pragmaOperands (listingOperator.tokens ++ [.identifier "x"]) = [listingOperator.literal]
#guard removePragmaOperators (listingOperator.tokens ++ [.identifier "x"]) = [.identifier "x"]

-- the operand is destringized to the text of the `#pragma` directive ...
#guard destringize listingOperator.literal = "listing on \"..\\listing.dir\"".toList
#guard listingOperator.ppTokens = some listingPragmaTokens

-- ... so both forms are executed as the same pragma directive
example (impl : PragmaImpl) :
    listingOperator.process impl = some (execPragmaDirective impl listingPragmaTokens) := by
  rw [PragmaOperator.process_spec _ _ (by decide)]
  rfl

/-- The argument of `LISTING` in the example, `..\listing.dir`, as
preprocessing tokens (no white space between them). -/
def listingArgTokens : List PPTok :=
  [.opOrPunc ".", .opOrPunc ".", .other '\\', .identifier "listing", .opOrPunc ".", .identifier "dir"]

#guard phase3 "..\\listing.dir".toList = some listingArgTokens

/-- The argument of `PRAGMA` after the expansion of `LISTING( ..\listing.dir )`:
`listing on #x` with `x` stringized. -/
def listingPragmaArgTokens : List PPTok :=
  [.identifier "listing", .identifier "on",
    .stringLiteral (stringizeTokens (List.replicate 5 false) listingArgTokens)]

-- `_Pragma(#x)` with that argument produces the string-literal of the example
#guard stringizeTokens [true, true] listingPragmaArgTokens = listingOperator.literal

-- Hence the form resulting from macro replacement is processed in the same
-- way as the literal form.
example (impl : PragmaImpl) :
    ({ literal := stringizeTokens [true, true] listingPragmaArgTokens } : PragmaOperator).process impl =
      listingOperator.process impl :=
  PragmaOperator.process_congr impl (by decide)

end CppStd.Preprocessor.Part02
