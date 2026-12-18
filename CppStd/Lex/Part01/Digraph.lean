import CppStd.Core
import CppStd.Lex.Token

/-!
# [lex.digraph] Alternative tokens
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.digraph]/2: the primary token of an alternative token; a token
that is not an alternative token is its own primary. -/
abbrev primary := primarySpelling

/-- Table [lex.digraph]: alternative tokens and their primary tokens, in
the table's column order. -/
def digraphTable : List (String × String) := alternativeTokens

/-- [lex.digraph]/2: in all respects of the language, each alternative token
behaves the same as its primary token, except for its spelling: the
behavior-relevant identity of a token spelling is its primary spelling. -/
def TokenEq (s t : String) : Prop := primary s = primary t

theorem TokenEq.refl (s : String) : TokenEq s s := Eq.refl _
theorem TokenEq.symm {s t : String} (h : TokenEq s t) : TokenEq t s := Eq.symm h
theorem TokenEq.trans {s t u : String} (h₁ : TokenEq s t) (h₂ : TokenEq t u) : TokenEq s u :=
  Eq.trans h₁ h₂

#guard primary "<:" = "["
#guard primary "and" = "&&"
#guard primary "+" = "+"

end CppStd.Lex.Part01
