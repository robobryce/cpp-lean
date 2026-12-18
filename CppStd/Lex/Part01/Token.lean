import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Part01.Header
import CppStd.Lex.Part01.Literal
import CppStd.Lex.Part01.Digraph
import CppStd.Grammar

/-!
# [lex.token] Tokens
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.token]/1: the six kinds of tokens of the grammar. -/
inductive Token where
  /-- `identifier` -/
  | identifier (name : String)
  /-- `keyword`: any identifier listed in Table [lex.key]. -/
  | keyword (name : String)
  /-- `literal` -/
  | literal (kind : LiteralKind)
  /-- `header-name` -/
  | headerName (h : HeaderName)
  /-- `operator-or-punctuator`, by spelling. -/
  | operatorOrPunctuator (spelling : String)
  deriving Repr, DecidableEq

/-- The six kinds of tokens. -/
inductive TokenKind where
  | identifier | keyword | literal | headerName | operator | otherSeparators
  deriving Repr, DecidableEq, Inhabited

/-- [lex.token]/1: identifiers, keywords, literals, header names, operators
and other separators. -/
def Token.kind : Token → TokenKind
  | .identifier _ => .identifier
  | .keyword _ => .keyword
  | .literal _ => .literal
  | .headerName _ => .headerName
  | .operatorOrPunctuator s => if preprocessingOperators.contains s then .operator else .otherSeparators

/-- The spelling of a token. -/
def Token.spelling : Token → String
  | .identifier s => s
  | .keyword s => s
  | .literal k => k.spelling
  | .headerName h => match h with
    | .angle cs => "<" ++ String.mk cs ++ ">"
    | .quote cs => "\"" ++ String.mk cs ++ "\""
  | .operatorOrPunctuator s => s

#guard (Token.operatorOrPunctuator "+").kind = .otherSeparators
#guard (Token.identifier "x").kind = .identifier

/-- [lex.digraph]/2: two tokens with the same primary spelling behave the
same in all respects of the language. -/
def Token.sameBehavior (t u : Token) : Prop := t.spelling == u.spelling ∨
  ∃ s s', t = .operatorOrPunctuator s ∧ u = .operatorOrPunctuator s' ∧ primary s = primary s'

/-- An alternative token and its primary behave the same. -/
theorem Token.sameBehavior_alternative (s : String) (h : s ∈ alternativeTokens.map (·.1)) :
    (Token.operatorOrPunctuator s).sameBehavior (.operatorOrPunctuator (primary s)) :=
  Or.inr ⟨s, primary s, rfl, rfl, (primarySpelling_idem s (by simpa [alternativeTokens] using h)).symm⟩

end CppStd.Lex.Part01
