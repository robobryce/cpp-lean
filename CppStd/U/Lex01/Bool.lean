import CppStd.Core
import CppStd.U.Lex01.Literal
import CppStd.U.Lex01.Key

/-!
# [lex.bool] Boolean literals
-/

namespace CppStd.Lex01

/-- [lex.bool]/1: the Boolean literals are the keywords `false` and `true`;
such literals have type `bool`. -/
def BooleanLiteral.type (_ : Bool) : Fundamental := .bool

theorem BooleanLiteral.spelling : (LiteralKind.boolean false).spelling = "false"
    ∧ (LiteralKind.boolean true).spelling = "true" := by decide

theorem BooleanLiteral.isKeyword : "false" ∈ keywordTable ∧ "true" ∈ keywordTable := by decide

/-- [lex.bool]/1: their values are `false` and `true`; they are prvalues of
type `bool`. -/
theorem BooleanLiteral.typeKind (b : Bool) : (LiteralKind.boolean b).typeKind = .boolean := by
  cases b <;> rfl

end CppStd.Lex01
