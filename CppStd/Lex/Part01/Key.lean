import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Token
import CppStd.Grammar
import CppStd.Lex.Part01.Name
import CppStd.Lex.Part01.Ppnumber

/-!
# [lex.key] Keywords
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.key]/1, Table [lex.key]: the keywords, in table order. -/
def keywordTable : List String := keywords

/-- The keyword table equals the grammar's `keyword` prose alternative. -/
theorem keywordTable_nodup : keywordTable.Nodup := keywords_nodup

/-- [lex.key]/1: the identifiers of Table [lex.key] are reserved for use as
keywords (unconditionally treated as keywords in phases 6 and 7), except
in an `attribute-token`. -/
def isKeyword (s : String) : Bool := s ∈ keywordTable

-- [lex.key]/1 note: `register` is unused but reserved for future use.
#guard isKeyword "register"

/-- [lex.key]/1: in an `attribute-token`, the keyword is not treated as a
keyword. -/
def treatedAsKeyword (inAttributeToken : Bool) (s : String) : Bool :=
  !inAttributeToken && isKeyword s

#guard treatedAsKeyword false "int"
#guard !treatedAsKeyword true "int"
#guard !treatedAsKeyword false "intx"

/-- [lex.key]/2 note: keywords cannot be used as macro names. -/
def Keyword.canBeMacroName (s : String) : Prop := !isKeyword s

/-- [lex.key]/3, Table [lex.key.digraph]: alternative representations,
which are reserved and shall not be used otherwise. -/
def alternativeRepresentationTable : List String := alternativeRepresentations

theorem alternativeRepresentationTable_nodup : alternativeRepresentationTable.Nodup := by decide

/-- [lex.key]/3: the alternative representations are reserved and shall
not be used otherwise. -/
def alternativeRepresentationConformance (s : String) : Conformance :=
  if s ∈ alternativeRepresentationTable then .illFormed else .wellFormed

/-- Every alternative representation is an identifier and an
operator-or-punctuator but not a keyword. -/
theorem alternativeRepresentation_isIdentifier :
    ∀ s ∈ alternativeRepresentationTable, isIdentifierSyntax asciiUnicode s.toList = true := by
  decide

theorem alternativeRepresentation_not_keyword :
    ∀ s ∈ alternativeRepresentationTable, !isKeyword s := by
  intro s hs
  have h2 : s ∈ alternativeRepresentations := hs
  simp only [isKeyword, keywordTable, Bool.not_eq_true']
  exact decide_eq_false (fun hk => keywords_disjoint_alternatives s hk h2)

theorem alternativeRepresentation_isOperator (s : String) (h : s ∈ alternativeRepresentationTable) :
    s ∈ operatorsAndPunctuators := by
  have : ∀ s ∈ alternativeRepresentationTable, s ∈ operatorsAndPunctuators := by decide
  exact this s h

end CppStd.Lex.Part01
