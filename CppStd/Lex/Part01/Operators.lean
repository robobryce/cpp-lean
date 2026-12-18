import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Token
import CppStd.Grammar

/-!
# [lex.operators] Operators and punctuators
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.operators]/1, Table of `preprocessing-operator`: `#`, `##`, `%:`,
`%:%:`. -/
def preprocessingOperatorTable : List String := ["#", "##", "%:", "%:%:"]

/-- [lex.operators]/1, Table of `operator-or-punctuator`. -/
def operatorOrPunctuatorTable : List String := operatorsAndPunctuators

/-- The table of the draft equals the grammar's `operator-or-punctuator`
rule and the hand-written list of [lex.operators]. -/
theorem operatorOrPunctuatorTable_eq_rule :
    operatorOrPunctuatorTable = (CppStd.Grammar.rule_lex_15).alts.map fun alt =>
      match alt with | [.t s] => s | _ => "" := by decide

theorem preprocessingOperatorTable_eq_rule :
    preprocessingOperatorTable = (CppStd.Grammar.rule_lex_14).alts.map fun alt =>
      match alt with | [.t s] => s | _ => "" := by decide

-- `[:` and `:]` are listed but never formed from digraphs ([lex.pptoken]/4).
#guard operatorsAndPunctuators.contains "[:"
#guard operatorsAndPunctuators.contains "^^"
#guard !operatorsAndPunctuators.contains "@"

/-- Longest-match: the longest operator or punctuator (or preprocessing
operator) that is a prefix of the sequence. -/
def matchOperator : List TChar → Option (String × List TChar) :=
  fun cs =>
    let cands := (preprocessingOperators ++ operatorsAndPunctuators).filter fun s => s.toList.isPrefixOf cs
    let best := cands.foldl (fun a s => if s.length > a.length then s else a) ""
    if best == "" then none
    else let rest := cs.drop best.length
      some (best, rest)

#guard matchOperator "<<=".toList = some ("<<=", [])
#guard matchOperator "<=<".toList = some ("<=", "<".toList)
#guard matchOperator "->*x".toList = some ("->*", "x".toList)
#guard matchOperator "x".toList = none
#guard matchOperator "##".toList = some ("##", [])
#guard matchOperator "%:%:".toList = some ("%:%:", [])

/-- [lex.operators]/1: each operator-or-punctuator is converted to a single
token in translation phase 6: its spelling is the token's spelling. -/
def operatorTokenSpelling (s : String) : String := s

theorem operatorTokenSpelling_idem (s : String) : operatorTokenSpelling (operatorTokenSpelling s) = s := rfl

end CppStd.Lex.Part01
