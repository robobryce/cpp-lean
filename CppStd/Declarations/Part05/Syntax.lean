import CppStd.Core
import CppStd.Grammar
import CppStd.Lex.Token

/-!
# [dcl.attr.grammar] Attribute syntax and semantics — syntax part

Draft: `source/declarations.tex`, subclause [dcl.attr.grammar], paragraphs 1–6
and 9. The appertainment rules (paragraphs 7 and 8) are in
`CppStd.Declarations.Part05.Attributes`.
-/

namespace CppStd.Declarations.Part05

open CppStd

/-! ## The grammar of [dcl.attr.grammar] -/

/-- [dcl.attr.grammar]/1: the fourteen productions of the subclause
(`attribute-specifier-seq` … `balanced-token`), as extracted into
`CppStd.Grammar`. -/
def attributeGrammar : Grammar.Grammar :=
  [Grammar.rule_declarations_107, Grammar.rule_declarations_108,
   Grammar.rule_declarations_109, Grammar.rule_declarations_110,
   Grammar.rule_declarations_111, Grammar.rule_declarations_112,
   Grammar.rule_declarations_113, Grammar.rule_declarations_114,
   Grammar.rule_declarations_115, Grammar.rule_declarations_116,
   Grammar.rule_declarations_117, Grammar.rule_declarations_118,
   Grammar.rule_declarations_119, Grammar.rule_declarations_120]

#guard attributeGrammar.all (Grammar.rules.contains ·)
#guard attributeGrammar.all (·.label == "dcl.attr.grammar")
#guard attributeGrammar.map (·.name) ==
  ["attribute-specifier-seq", "attribute-specifier", "alignment-specifier",
   "attribute-using-prefix", "attribute-list", "annotation-list", "attribute",
   "annotation", "attribute-token", "attribute-scoped-token", "attribute-namespace",
   "attribute-argument-clause", "balanced-token-seq", "balanced-token"]
/- Every rule of the draft's grammar that is owned by [dcl.attr.grammar] is listed. -/
#guard (Grammar.rules.filter (·.label == "dcl.attr.grammar")).length == attributeGrammar.length

/-- [dcl.attr.grammar]/1 and /4: `[[]]` is an `attribute-specifier` — the
`attribute-list` alternative `attributeₒₚₜ` with the attribute absent. -/
theorem empty_attribute_specifier_derives (interp : String → List String → Prop) :
    Grammar.Language attributeGrammar interp "attribute-specifier" ["[", "[", "]", "]"] := by
  have hlist : Grammar.Derives attributeGrammar interp (.nt "attribute-list") [] :=
    .nt (r := Grammar.rule_declarations_111) (alt := [.opt (.nt "attribute")])
      (by simp [attributeGrammar]) rfl (by simp [Grammar.rule_declarations_111])
      (.cons (.optNone _) .nil)
  exact .nt (r := Grammar.rule_declarations_108)
    (alt := [.t "[", .t "[", .opt (.nt "attribute-using-prefix"), .nt "attribute-list",
             .t "]", .t "]"])
    (by simp [attributeGrammar]) rfl (by simp [Grammar.rule_declarations_108])
    (.cons (.t "[") (.cons (.t "[") (.cons (.optNone _) (.cons hlist
      (.cons (.t "]") (.cons (.t "]") .nil))))))

/-! ## Balanced tokens -/

/-- [dcl.attr.grammar]/1, `balanced-token`: the four kinds of bracket pair
`( )`, `[ ]`, `{ }`, `[: :]`. -/
inductive Bracket where
  | paren | square | brace | splice
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.attr.grammar]/1: spelling of the opening token of a bracket pair. -/
def Bracket.openSpelling : Bracket → String
  | .paren => "(" | .square => "[" | .brace => "{" | .splice => "[:"

/-- [dcl.attr.grammar]/1: spelling of the closing token of a bracket pair. -/
def Bracket.closeSpelling : Bracket → String
  | .paren => ")" | .square => "]" | .brace => "}" | .splice => ":]"

/-- [dcl.attr.grammar]/1: a token as `balanced-token` sees it: one of the
eight bracket tokens, or "any token other than `(`, `)`, `[`, `]`, `{`, `}`,
`[:`, or `:]`", carried by its spelling. -/
inductive Tok where
  | open (b : Bracket)
  | close (b : Bracket)
  | other (spelling : String)
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.attr.grammar]/1: spelling of a token. -/
def Tok.spelling : Tok → String
  | .open b => b.openSpelling
  | .close b => b.closeSpelling
  | .other s => s

/-- [dcl.attr.grammar]/1: classify a token spelling for `balanced-token`. -/
def Tok.ofSpelling (s : String) : Tok :=
  if s == "(" then .open .paren else if s == ")" then .close .paren
  else if s == "[" then .open .square else if s == "]" then .close .square
  else if s == "{" then .open .brace else if s == "}" then .close .brace
  else if s == "[:" then .open .splice else if s == ":]" then .close .splice
  else .other s

/-- [dcl.attr.grammar]/1: an `other` token is well formed when its spelling is
not one of the eight bracket spellings. -/
def Tok.WellFormed (t : Tok) : Prop := Tok.ofSpelling t.spelling = t

instance (t : Tok) : Decidable t.WellFormed := inferInstanceAs (Decidable (_ = _))

#guard [Bracket.paren, .square, .brace, .splice].all fun b =>
  Tok.ofSpelling (Tok.open b).spelling == .open b &&
  Tok.ofSpelling (Tok.close b).spelling == .close b
#guard decide (Tok.other "x").WellFormed && !decide (Tok.other "[:").WellFormed

/-- Tokenize a list of spellings. -/
def toks (ss : List String) : List Tok := ss.map Tok.ofSpelling

/-- [dcl.attr.grammar]/1: `balanced-token-seqₒₚₜ` as a predicate on token
sequences. `nil` is the absent sequence; `other` is the last alternative of
`balanced-token`; `group` is one of the four bracketed alternatives, followed
by the rest of the sequence. -/
inductive BalancedSeq : List Tok → Prop where
  | nil : BalancedSeq []
  | other (s : String) {w : List Tok} : BalancedSeq w → BalancedSeq (.other s :: w)
  | group (b : Bracket) {u w : List Tok} :
      BalancedSeq u → BalancedSeq w → BalancedSeq (.open b :: (u ++ .close b :: w))

/-- Stack machine recognizing `balanced-token-seqₒₚₜ`: the stack holds the
brackets that are open. -/
def balancedGo : List Bracket → List Tok → Bool
  | st, [] => st.isEmpty
  | st, .open b :: ts => balancedGo (b :: st) ts
  | [], .close _ :: _ => false
  | b' :: st, .close b :: ts => b == b' && balancedGo st ts
  | st, .other _ :: ts => balancedGo st ts

/-- [dcl.attr.grammar]/1: executable recognizer of `balanced-token-seqₒₚₜ`. -/
def isBalanced (ts : List Tok) : Bool := balancedGo [] ts

theorem balancedGo_append {w : List Tok} (h : BalancedSeq w) :
    ∀ (st : List Bracket) (rest : List Tok), balancedGo st (w ++ rest) = balancedGo st rest := by
  induction h with
  | nil => intro st rest; rfl
  | other s _ ih => intro st rest; simp [balancedGo, ih]
  | group b _ _ ihu ihw =>
    intro st rest
    simp [balancedGo, List.append_assoc, ihu, ihw]

/-- The recognizer accepts every sequence generated by the grammar. -/
theorem isBalanced_of_balancedSeq {w : List Tok} (h : BalancedSeq w) : isBalanced w = true := by
  have := balancedGo_append h [] []
  simpa [isBalanced, balancedGo] using this

theorem balancedGo_complete : ∀ (n : Nat) (w : List Tok), w.length ≤ n →
    (balancedGo [] w = true → BalancedSeq w) ∧
    (∀ b st, balancedGo (b :: st) w = true →
      ∃ u v, w = u ++ .close b :: v ∧ BalancedSeq u ∧ balancedGo st v = true ∧
        v.length < w.length) := by
  intro n
  induction n with
  | zero =>
    intro w hw
    have : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    subst this
    exact ⟨fun _ => .nil, fun b st h => by simp [balancedGo] at h⟩
  | succ n ih =>
    intro w hw
    cases w with
    | nil => exact ⟨fun _ => .nil, fun b st h => by simp [balancedGo] at h⟩
    | cons t w =>
      have hw' : w.length ≤ n := by simpa using hw
      cases t with
      | other s =>
        refine ⟨fun h => .other s ((ih w hw').1 (by simpa [balancedGo] using h)), ?_⟩
        intro b st h
        obtain ⟨u, v, rfl, hu, hv, hl⟩ := (ih w hw').2 b st (by simpa [balancedGo] using h)
        exact ⟨.other s :: u, v, by simp, .other s hu, hv, by simp at hl ⊢; omega⟩
      | close b0 =>
        refine ⟨fun h => by simp [balancedGo] at h, ?_⟩
        intro b st h
        simp [balancedGo] at h
        obtain ⟨rfl, h⟩ := h
        exact ⟨[], w, by simp, .nil, h, by simp⟩
      | «open» b0 =>
        constructor
        · intro h
          obtain ⟨u, v, rfl, hu, hv, hl⟩ := (ih w hw').2 b0 [] (by simpa [balancedGo] using h)
          have hvn : v.length ≤ n := by omega
          exact .group b0 hu ((ih v hvn).1 hv)
        · intro b st h
          obtain ⟨u, v, rfl, hu, hv, hl⟩ :=
            (ih w hw').2 b0 (b :: st) (by simpa [balancedGo] using h)
          have hvn : v.length ≤ n := by omega
          obtain ⟨u', v', rfl, hu', hv', hl'⟩ := (ih v hvn).2 b st hv
          exact ⟨.open b0 :: (u ++ .close b0 :: u'), v', by simp, .group b0 hu hu', hv',
            by simp at hl hl' ⊢; omega⟩

/-- [dcl.attr.grammar]/1: the recognizer decides `balanced-token-seqₒₚₜ`. -/
theorem isBalanced_iff (w : List Tok) : isBalanced w = true ↔ BalancedSeq w :=
  ⟨(balancedGo_complete w.length w (Nat.le_refl _)).1, isBalanced_of_balancedSeq⟩

instance (w : List Tok) : Decidable (BalancedSeq w) :=
  decidable_of_iff _ (isBalanced_iff w)

#guard isBalanced (toks ["1"])
#guard isBalanced (toks ["[", "[", "]", "]"])
#guard isBalanced (toks ["(", "a", "[", "{", "}", "]", ")", "[:", "x", ":]"])
#guard !isBalanced (toks ["(", "]"])
#guard !isBalanced (toks ["(", "a"])
#guard !isBalanced (toks [")"])

/-- Split `inner ) rest` at the bracket closing the innermost bracket of the
stack `st`, where the stack is expected to be the singleton holding the
bracket that was just opened. Returns `(inner, rest)`. -/
def splitGroup : List Bracket → List Tok → Option (List Tok × List Tok)
  | _, [] => none
  | st, .open b :: ts => (splitGroup (b :: st) ts).map fun (i, r) => (.open b :: i, r)
  | [], .close _ :: _ => none
  | [b'], .close b :: ts => if b == b' then some ([], ts) else none
  | b' :: st, .close b :: ts =>
    if b == b' then (splitGroup st ts).map fun (i, r) => (.close b :: i, r) else none
  | st, .other s :: ts => (splitGroup st ts).map fun (i, r) => (.other s :: i, r)

#guard splitGroup [.paren] (toks ["1", "(", "2", ")", ")", ",", "x"]) ==
  some (toks ["1", "(", "2", ")"], toks [",", "x"])

/-! ## Abstract syntax -/

/-- [dcl.attr.grammar]/1: `attribute-token` — an `identifier`, or an
`attribute-scoped-token` `attribute-namespace :: identifier`.
[dcl.attr.grammar]/4: the identifiers are plain spellings; no name lookup is
performed on them, so nothing but the spelling is recorded. -/
structure AttributeToken where
  /-- The `attribute-namespace` of an `attribute-scoped-token`. -/
  ns : Option String := none
  name : String
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.attr.grammar]/1: is this an `attribute-scoped-token`? -/
def AttributeToken.isScoped (t : AttributeToken) : Bool := t.ns.isSome

/-- [dcl.attr.grammar]/1: `attribute`, with the ellipsis that may follow it
in an `attribute-list`. `args = some ts` is the `attribute-argument-clause`
`( ts )`. -/
structure Attribute where
  token : AttributeToken
  args : Option (List Tok) := none
  ellipsis : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.attr.grammar]/1: the `attribute-argument-clause`, if present, holds a
`balanced-token-seqₒₚₜ`. -/
def Attribute.Grammatical (a : Attribute) : Prop :=
  ∀ ts, a.args = some ts → BalancedSeq ts

instance (a : Attribute) : Decidable a.Grammatical :=
  match h : a.args with
  | none => isTrue (by intro ts h'; rw [h] at h'; cases h')
  | some ts =>
    if hb : BalancedSeq ts then isTrue (by intro ts' h'; rw [h] at h'; cases h'; exact hb)
    else isFalse (fun hg => hb (hg ts h))

/-- [dcl.attr.grammar]/1: `annotation` (`= constant-expression`), with the
ellipsis that may follow it in an `annotation-list`. `E` is the type of
constant-expressions ([expr.const]). -/
structure Annotation (E : Type) where
  expr : E
  ellipsis : Bool := false
  deriving Repr, DecidableEq

/-- [dcl.attr.grammar]/1: operand of an `alignment-specifier`: a
`nofun-type-id` (`T`) or a `constant-expression` (`E`). -/
inductive AlignmentOperand (T E : Type) where
  | typeId (t : T)
  | constantExpression (e : E)
  deriving Repr, DecidableEq

/-- [dcl.attr.grammar]/1: `alignment-specifier`. -/
structure AlignmentSpecifier (T E : Type) where
  operand : AlignmentOperand T E
  ellipsis : Bool := false
  deriving Repr, DecidableEq

/-- [dcl.attr.grammar]/1: `attribute-specifier`. An `attribute-list` is a
comma-separated sequence of slots, each holding an optional attribute
(`none` is an omitted `attributeₒₚₜ`). -/
inductive AttributeSpecifier (T E : Type) where
  | attributes (usingPrefix : Option String) (list : List (Option Attribute))
  | annotations (list : List (Annotation E))
  | alignment (a : AlignmentSpecifier T E)
  deriving Repr, DecidableEq

/-- [dcl.attr.grammar]/1: `attribute-specifier-seq` (non-empty in the
grammar; the empty list stands for an absent `attribute-specifier-seqₒₚₜ`). -/
abbrev AttributeSpecifierSeq (T E : Type) := List (AttributeSpecifier T E)

/-- [dcl.attr.grammar]/1: the shape constraints of the grammar that the
abstract syntax does not enforce by construction: an `attribute-list` has at
least one slot, an `annotation-list` at least one annotation, and argument
clauses are balanced. -/
def AttributeSpecifier.Grammatical {T E : Type} : AttributeSpecifier T E → Prop
  | .attributes _ list => list ≠ [] ∧ ∀ a, some a ∈ list → a.Grammatical
  | .annotations list => list ≠ []
  | .alignment _ => True

/-! ### Concrete syntax of the attribute-list form -/

/-- [dcl.attr.grammar]/1: tokens of an `attribute-token`. -/
def AttributeToken.render (t : AttributeToken) : List Tok :=
  match t.ns with
  | some n => [.other n, .other "::", .other t.name]
  | none => [.other t.name]

/-- [dcl.attr.grammar]/1: tokens of an `attribute` and its ellipsis. -/
def Attribute.render (a : Attribute) : List Tok :=
  a.token.render ++
  (match a.args with
   | some ts => .open .paren :: (ts ++ [.close .paren])
   | none => []) ++
  (if a.ellipsis then [.other "..."] else [])

/-- [dcl.attr.grammar]/1: tokens of an `attribute-list`. -/
def renderAttributeList : List (Option Attribute) → List Tok
  | [] => []
  | [e] => (e.map Attribute.render).getD []
  | e :: es => (e.map Attribute.render).getD [] ++ .other "," :: renderAttributeList es

/-- [dcl.attr.grammar]/1: tokens of
`[ [ attribute-using-prefixₒₚₜ attribute-list ] ]`. -/
def renderAttributeSpecifier (usingPrefix : Option String) (list : List (Option Attribute)) :
    List Tok :=
  [.open .square, .open .square] ++
  (match usingPrefix with
   | some n => [.other "using", .other n, .other ":"]
   | none => []) ++
  renderAttributeList list ++ [.close .square, .close .square]

/-- [dcl.attr.grammar]/1: parse `attribute-token attribute-argument-clauseₒₚₜ`
and a following ellipsis. `isId` recognizes identifiers. -/
def parseAttribute (isId : String → Bool) : List Tok → Option (Attribute × List Tok)
  | .other a :: ts =>
    if !isId a then none else
    let tokRest : Option (AttributeToken × List Tok) :=
      match ts with
      | .other "::" :: .other b :: ts' => if isId b then some (⟨some a, b⟩, ts') else none
      | .other "::" :: _ => none
      | _ => some (⟨none, a⟩, ts)
    match tokRest with
    | none => none
    | some (tok, ts) =>
      let argsRest : Option (Option (List Tok) × List Tok) :=
        match ts with
        | .open .paren :: ts' => (splitGroup [.paren] ts').map fun (i, r) => (some i, r)
        | _ => some (none, ts)
      match argsRest with
      | none => none
      | some (args, ts) =>
        match ts with
        | .other "..." :: ts' => some (⟨tok, args, true⟩, ts')
        | _ => some (⟨tok, args, false⟩, ts)
  | _ => none

/-- [dcl.attr.grammar]/1: parse an `attribute-list`; stops before the first
token that cannot continue the list. `fuel` bounds the number of slots. -/
def parseAttributeList (isId : String → Bool) :
    Nat → List Tok → Option (List (Option Attribute) × List Tok)
  | 0, _ => none
  | fuel + 1, ts =>
    let entry : Option (Option Attribute × List Tok) :=
      match ts with
      | .other "," :: _ => some (none, ts)
      | .close .square :: _ => some (none, ts)
      | _ => (parseAttribute isId ts).map fun (a, r) => (some a, r)
    match entry with
    | none => none
    | some (e, rest) =>
      match rest with
      | .other "," :: rest' =>
        (parseAttributeList isId fuel rest').map fun (es, r) => (e :: es, r)
      | _ => some ([e], rest)

/-- [dcl.attr.grammar]/1: parse
`[ [ attribute-using-prefixₒₚₜ attribute-list ] ]`, returning the
`attribute-namespace` of the prefix and the slots of the list. -/
def parseAttributeSpecifier (isId : String → Bool) (ts : List Tok) :
    Option (Option String × List (Option Attribute)) :=
  match ts with
  | .open .square :: .open .square :: ts =>
    let (pre, ts) : Option String × List Tok :=
      match ts with
      | .other "using" :: .other n :: .other ":" :: ts' =>
        if isId n then (some n, ts') else (none, ts)
      | _ => (none, ts)
    match parseAttributeList isId (ts.length + 1) ts with
    | some (l, [.close .square, .close .square]) => some (pre, l)
    | _ => none
  | _ => none

/-! ## [dcl.attr.grammar]/4: identifiers in attribute-tokens -/

/-- [dcl.attr.grammar]/4: "If a keyword or an alternative token that satisfies
the syntactic requirements of an identifier is contained in an
attribute-token, it is considered an identifier": the only test applied to
the spelling is the syntax of `identifier` ([lex.name]); whether the spelling
is in Table [lex.key] or is an alternative token is irrelevant. -/
def isAttributeIdentifier (U : Lex.UnicodeData) (s : String) : Bool :=
  Lex.isIdentifierSyntax U s.toList

/-- Unicode data that knows no character outside the basic character set;
enough for the draft's examples. -/
def asciiUnicodeData : Lex.UnicodeData where
  idStart _ := false
  idContinue _ := false
  isNFC _ := true
  named _ := none
  isControl c := c.toNat < 32

/-- Identifier test used by the examples. -/
def isAsciiId : String → Bool := isAttributeIdentifier asciiUnicodeData

/- Keywords and alternative tokens are identifiers inside an attribute-token. -/
#guard Lex.keywords.all isAsciiId
#guard ["and", "or", "not", "xor", "bitand", "compl"].all isAsciiId
#guard !isAsciiId "<%" && !isAsciiId "1x" && !isAsciiId ""

/-- Parse an attribute-specifier from spellings, for examples. -/
def parseSpec (ss : List String) : Option (Option String × List (Option Attribute)) :=
  parseAttributeSpecifier isAsciiId (toks ss)

#guard parseSpec ["[", "[", "]", "]"] == some (none, [none])
#guard parseSpec ["[", "[", "noreturn", "]", "]"] == some (none, [some ⟨⟨none, "noreturn"⟩, none, false⟩])
#guard parseSpec ["[", "[", "using", "]", "]"] == some (none, [some ⟨⟨none, "using"⟩, none, false⟩])
#guard parseSpec ["[", "[", "a", ",", ",", "b", "...", "]", "]"] ==
  some (none, [some ⟨⟨none, "a"⟩, none, false⟩, none, some ⟨⟨none, "b"⟩, none, true⟩])
#guard parseSpec ["[", "[", "vendor", "::", "attr", "(", "[", "[", "]", "]", ")", "]", "]"] ==
  some (none, [some ⟨⟨some "vendor", "attr"⟩, some (toks ["[", "[", "]", "]"]), false⟩])
#guard parseSpec ["[", "[", "a", "(", "]", "]"] == none
#guard parseSpec ["[", "[", "a", "b", "]", "]"] == none
/- Rendering and parsing are inverse on the examples. -/
#guard [["[", "[", "]", "]"],
        ["[", "[", "using", "CC", ":", "opt", "(", "1", ")", ",", "debug", "]", "]"],
        ["[", "[", "CC", "::", "opt", "(", "1", ")", ",", "CC", "::", "debug", "]", "]"],
        ["[", "[", "a", ",", ",", "b", "...", "]", "]"]].all fun ss =>
  match parseSpec ss with
  | some (p, l) => renderAttributeSpecifier p l == toks ss
  | none => false

/-! ## [dcl.attr.grammar]/2: attribute-using-prefix -/

/-- [dcl.attr.grammar]/2: prefix the identifier of an attribute-token with
`N::`. -/
def AttributeToken.prefixed (n : String) (t : AttributeToken) : AttributeToken :=
  { t with ns := some n }

/-- [dcl.attr.grammar]/2: "the attribute-list following that
attribute-using-prefix shall not contain an attribute-scoped-token". -/
def usingPrefixViolated (usingPrefix : Option String) (list : List (Option Attribute)) : Bool :=
  usingPrefix.isSome && list.any fun
    | some a => a.token.isScoped
    | none => false

/-- [dcl.attr.grammar]/2: the attribute-list as it is treated: with a prefix
`using N:`, every attribute-token has its identifier prefixed with `N::`;
`none` if the rule of the first sentence is violated. Argument clauses are
left alone (the note). -/
def expandUsing (usingPrefix : Option String) (list : List (Option Attribute)) :
    Option (List (Option Attribute)) :=
  if usingPrefixViolated usingPrefix list then none
  else match usingPrefix with
    | none => some list
    | some n => some (list.map (Option.map fun a => { a with token := a.token.prefixed n }))

/-- [dcl.attr.grammar]/2: conformance consequence of the using-prefix rule. -/
def usingPrefixConformance (usingPrefix : Option String) (list : List (Option Attribute)) :
    Conformance :=
  if usingPrefixViolated usingPrefix list then .illFormed else .wellFormed

/-- Without a prefix the list is unchanged. -/
theorem expandUsing_none (list : List (Option Attribute)) : expandUsing none list = some list := by
  simp [expandUsing, usingPrefixViolated]

/-- [dcl.attr.grammar]/2: after expansion every attribute-token is scoped
with the namespace of the prefix. -/
theorem expandUsing_scoped {n : String} {list out : List (Option Attribute)}
    (h : expandUsing (some n) list = some out) :
    ∀ a, some a ∈ out → a.token.ns = some n := by
  unfold expandUsing at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    subst h
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨x, _, hx⟩ := ha
    cases x with
    | none => cases hx
    | some b => simp only [Option.map_some, Option.some.injEq] at hx; subst hx; rfl

/-- [dcl.attr.grammar]/2, note: the prefix imposes nothing on the tokens of
attribute-argument-clauses; names, ellipses and the slot structure are
unchanged as well. -/
theorem expandUsing_args {p : Option String} {list out : List (Option Attribute)}
    (h : expandUsing p list = some out) :
    out.map (Option.map fun a => (a.token.name, a.args, a.ellipsis)) =
      list.map (Option.map fun a => (a.token.name, a.args, a.ellipsis)) := by
  unfold expandUsing at h
  split at h
  · cases h
  · cases p with
    | none => simp only [Option.some.injEq] at h; subst h; rfl
    | some n =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.map_map]
      apply List.map_congr_left
      intro x _
      cases x <;> rfl

/-- [dcl.attr.grammar]/2: the expansion succeeds exactly when the rule is not
violated. -/
theorem expandUsing_isSome (p : Option String) (list : List (Option Attribute)) :
    (expandUsing p list).isSome = !usingPrefixViolated p list := by
  unfold expandUsing
  split
  · simp [*]
  · cases p <;> simp [*]

/-- The expanded list of an attribute-specifier given by spellings. -/
def expandSpec (ss : List String) : Option (List (Option Attribute)) :=
  (parseSpec ss).bind fun (p, l) => expandUsing p l

/- [dcl.attr.grammar]/2, example:
`[[using CC: opt(1), debug]]` is the same as `[[CC::opt(1), CC::debug]]`. -/
#guard expandSpec ["[", "[", "using", "CC", ":", "opt", "(", "1", ")", ",", "debug", "]", "]"] ==
  expandSpec ["[", "[", "CC", "::", "opt", "(", "1", ")", ",", "CC", "::", "debug", "]", "]"]
#guard (expandSpec ["[", "[", "CC", "::", "opt", "(", "1", ")", ",", "CC", "::", "debug", "]", "]"]).isSome
/- `[[using CC: opt(1)]] [[CC::debug]]` is the same as `[[CC::opt(1)]] [[CC::debug]]`. -/
#guard expandSpec ["[", "[", "using", "CC", ":", "opt", "(", "1", ")", "]", "]"] ==
  expandSpec ["[", "[", "CC", "::", "opt", "(", "1", ")", "]", "]"]
/- `[[using CC: CC::opt(1)]]`: error, cannot combine `using` and a scoped attribute token. -/
#guard (parseSpec ["[", "[", "using", "CC", ":", "CC", "::", "opt", "(", "1", ")", "]", "]"]).isSome
#guard expandSpec ["[", "[", "using", "CC", ":", "CC", "::", "opt", "(", "1", ")", "]", "]"] == none
#guard usingPrefixConformance (some "CC") [some ⟨⟨some "CC", "opt"⟩, some (toks ["1"]), false⟩]
  == .illFormed

/-! ## [dcl.attr.grammar]/4 and /6: ellipses, empty lists, order -/

/-- [dcl.attr.grammar]/4: "An attribute followed by an ellipsis is a pack
expansion" ([temp.variadic]). -/
def Attribute.isPackExpansion (a : Attribute) : Bool := a.ellipsis

/-- [dcl.attr.grammar]/6: "An annotation followed by an ellipsis is a pack
expansion" ([temp.variadic]). -/
def Annotation.isPackExpansion {E : Type} (a : Annotation E) : Bool := a.ellipsis

/-- [dcl.attr.grammar]/4: "In an attribute-list, an ellipsis may appear only
if that attribute's specification permits it." `permits` is the per-attribute
specification. -/
def ellipsisConformance (permits : AttributeToken → Bool) (a : Attribute) : Conformance :=
  if a.ellipsis && !permits a.token then .illFormed else .wellFormed

/-- The attributes actually present in an attribute-list. -/
def presentAttributes (list : List (Option Attribute)) : List Attribute :=
  list.filterMap id

/-- [dcl.attr.grammar]/4: an attribute-specifier "that contains an
attribute-list with no attributes". -/
def AttributeSpecifier.hasNoAttributes {T E : Type} : AttributeSpecifier T E → Bool
  | .attributes _ list => list.all Option.isNone
  | _ => false

/-- [dcl.attr.grammar]/2 and /4: the attributes an attribute-specifier
contributes, after applying its using-prefix (nothing if the using-prefix
rule is violated; that case is ill-formed by `usingPrefixConformance`). -/
def AttributeSpecifier.attributeList {T E : Type} : AttributeSpecifier T E → List Attribute
  | .attributes p list => presentAttributes ((expandUsing p list).getD [])
  | _ => []

/-- [dcl.attr.grammar]/4: all attributes of an attribute-specifier-seq. -/
def attributesOfSeq {T E : Type} (s : AttributeSpecifierSeq T E) : List Attribute :=
  s.flatMap AttributeSpecifier.attributeList

theorem presentAttributes_eq_nil {list : List (Option Attribute)}
    (h : list.all Option.isNone = true) : presentAttributes list = [] := by
  induction list with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases x with
    | none => simpa [presentAttributes] using ih h.2
    | some a => simp at h

/-- [dcl.attr.grammar]/4: "An attribute-specifier that contains an
attribute-list with no attributes has no effect": it contributes no
attribute, with or without a using-prefix. -/
theorem AttributeSpecifier.attributeList_of_hasNoAttributes {T E : Type}
    (s : AttributeSpecifier T E) (h : s.hasNoAttributes = true) : s.attributeList = [] := by
  cases s with
  | attributes p list =>
    simp only [hasNoAttributes] at h
    have hv : usingPrefixViolated p list = false := by
      simp only [usingPrefixViolated, Bool.and_eq_false_iff]
      right
      rw [List.any_eq_false]
      intro x hx
      have := List.all_eq_true.mp h x hx
      cases x <;> simp_all
    simp only [attributeList, expandUsing, hv]
    cases p with
    | none => simpa using presentAttributes_eq_nil h
    | some n =>
      apply presentAttributes_eq_nil
      simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some, List.all_map]
      rw [List.all_eq_true] at h ⊢
      intro x hx
      have := h x hx
      cases x <;> simp_all
  | annotations l => simp [hasNoAttributes] at h
  | alignment a => simp [hasNoAttributes] at h

/-- Removing such a specifier from a sequence does not change the attributes
of the sequence. -/
theorem attributesOfSeq_cons_of_hasNoAttributes {T E : Type}
    (s : AttributeSpecifier T E) (rest : AttributeSpecifierSeq T E)
    (h : s.hasNoAttributes = true) : attributesOfSeq (s :: rest) = attributesOfSeq rest := by
  simp [attributesOfSeq, s.attributeList_of_hasNoAttributes h]

/-- [dcl.attr.grammar]/4: "The order in which the attribute-tokens appear in
an attribute-list is not significant": two attribute-lists are the same when
their attributes are a permutation of each other. -/
def SameAttributeList (l₁ l₂ : List (Option Attribute)) : Prop :=
  (presentAttributes l₁).Perm (presentAttributes l₂)

theorem SameAttributeList.refl (l : List (Option Attribute)) : SameAttributeList l l :=
  List.Perm.refl _
theorem SameAttributeList.symm {l₁ l₂ : List (Option Attribute)}
    (h : SameAttributeList l₁ l₂) : SameAttributeList l₂ l₁ := List.Perm.symm h
theorem SameAttributeList.trans {l₁ l₂ l₃ : List (Option Attribute)}
    (h₁ : SameAttributeList l₁ l₂) (h₂ : SameAttributeList l₂ l₃) : SameAttributeList l₁ l₃ :=
  List.Perm.trans h₁ h₂

/-- Swapping two attributes, and dropping or adding empty slots, yields the
same attribute-list. -/
theorem sameAttributeList_swap (a b : Attribute) :
    SameAttributeList [some a, some b] [none, some b, none, some a] := by
  simpa [SameAttributeList, presentAttributes] using List.Perm.swap b a []

/-- Whether an attribute-token occurs in a list of attributes. -/
def hasToken (as : List Attribute) (t : AttributeToken) : Bool := as.any (·.token == t)

/-- Order-independent properties, such as the presence of an attribute-token,
agree on lists that are the same in the sense of [dcl.attr.grammar]/4. -/
theorem hasToken_congr {l₁ l₂ : List (Option Attribute)} (h : SameAttributeList l₁ l₂)
    (t : AttributeToken) :
    hasToken (presentAttributes l₁) t = hasToken (presentAttributes l₂) t := by
  unfold hasToken
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  exact ⟨fun ⟨a, ha, hx⟩ => ⟨a, (List.Perm.mem_iff h).mp ha, hx⟩,
         fun ⟨a, ha, hx⟩ => ⟨a, (List.Perm.mem_iff h).mpr ha, hx⟩⟩

/-! ## [dcl.attr.grammar]/9: two consecutive left square brackets -/

/-- [dcl.attr.grammar]/9: where a `[` token sits. -/
inductive BracketContext where
  /-- It is the first token of an attribute-specifier of the `[[ … ]]` forms. -/
  | introducesAttributeSpecifier
  /-- It is within the balanced-token-seq of an attribute-argument-clause. -/
  | inAttributeArgumentClause
  | elsewhere
  deriving Repr, DecidableEq

/-- [dcl.attr.grammar]/9: "Two consecutive left square bracket tokens shall
appear only when introducing an attribute-specifier or within the
balanced-token-seq of an attribute-argument-clause." Counts the offending
pairs in a token sequence whose tokens are tagged with their context. -/
def doubleBracketViolations : List (Tok × BracketContext) → Nat
  | [] => 0
  | [_] => 0
  | (t₁, c) :: (t₂, c₂) :: rest =>
    (if t₁ == .open .square && t₂ == .open .square && c == .elsewhere then 1 else 0) +
      doubleBracketViolations ((t₂, c₂) :: rest)

/-- [dcl.attr.grammar]/9: the consequence — ill-formed "even if the brackets
match an alternative grammar production" (note). -/
def doubleBracketConformance (ts : List (Tok × BracketContext)) : Conformance :=
  if doubleBracketViolations ts = 0 then .wellFormed else .illFormed

/-- Tag a run of spellings with one context. -/
def tagged (c : BracketContext) (ss : List String) : List (Tok × BracketContext) :=
  (toks ss).map (·, c)

/- [dcl.attr.grammar]/9, example: `y[[] { return 2; }()] = 2;` — error even
though attributes are not allowed in this context: the `[[` is a subscript
followed by a lambda-introducer. -/
#guard doubleBracketConformance
  (tagged .elsewhere ["y", "[", "[", "]", "{", "return", "2", ";", "}", "(", ")", "]", "=", "2", ";"])
  == .illFormed
/- `int(p[[x] { return x; }()]);` — error likewise. -/
#guard doubleBracketConformance
  (tagged .elsewhere ["int", "(", "p", "[", "[", "x", "]", "{", "return", "x", ";", "}", "(", ")",
    "]", ")", ";"]) == .illFormed
/- `int i [[vendor::attr([[]])]];` — well-formed: the first `[[` introduces an
attribute-specifier, the second is inside an attribute-argument-clause. -/
#guard doubleBracketConformance
  (tagged .elsewhere ["int", "i"] ++ tagged .introducesAttributeSpecifier ["["] ++
   tagged .elsewhere ["[", "vendor", "::", "attr", "("] ++
   tagged .inAttributeArgumentClause ["[", "[", "]", "]"] ++
   tagged .elsewhere [")", "]", "]", ";"]) == .wellFormed
/- Ordinary nested subscripts `a[b[0]]` are unaffected. -/
#guard doubleBracketConformance (tagged .elsewhere ["a", "[", "b", "[", "0", "]", "]"]) == .wellFormed

end CppStd.Declarations.Part05
