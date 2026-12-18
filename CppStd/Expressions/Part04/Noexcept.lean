import CppStd.Expressions.Part04.Common

/-!
# The `noexcept` operator ([expr.unary.noexcept])
-/

namespace CppStd.Expressions.Part04

/-- [expr.unary.noexcept]/1: the operand of the `noexcept` operator is an
unevaluated operand; if the operand is a prvalue, the temporary materialization
conversion is applied. -/
structure NoexceptExpr where
  /-- The operand. -/
  operand : TypedExpr

/-- [expr.unary.noexcept]/2: whether the full-expression of the operand is
potentially-throwing ([except.spec]); a parameter owned by [except.spec]. -/
structure NoexceptModel where
  /-- Whether the full-expression of an expression is potentially-throwing. -/
  potentiallyThrowing : TypedExpr → Bool
  /-- [expr.unary.noexcept]/1: the operand is an unevaluated operand: the
  evaluation of the operand (if any) is not performed. -/
  operandEvaluated : Bool
  /-- Unevaluated operands are not evaluated. -/
  operandEvaluated_eq_false : operandEvaluated = false

/-- [expr.unary.noexcept]/2: the result of the `noexcept` operator is a prvalue
of type `bool`; it is `false` if the full-expression of the operand is
potentially-throwing, and `true` otherwise. -/
def noexceptResult (_potentiallyThrowing : Bool) : TypedExpr :=
  ⟨.unqual (.fundamental .bool), .prvalue⟩

def noexceptValue (potentiallyThrowing : Bool) : Bool := !potentiallyThrowing

theorem noexceptResult_prvalue (b : Bool) : (noexceptResult b).isPrvalue := rfl

theorem noexceptResult_bool (b : Bool) :
    (noexceptResult b).ty = .unqual (.fundamental .bool) := rfl

theorem noexcept_throws_false (b : Bool) : noexceptValue (!b) = b := by
  cases b <;> rfl

/-- [expr.unary.noexcept]/1–2: evaluation of a `noexcept` expression: the
operand's evaluation (if it would produce a value) is not performed, and the
result depends only on whether the operand's full-expression is
potentially-throwing. -/
def noexceptEval (M : NoexceptModel) (e : TypedExpr) (_operandValue : Option Value) : Bool :=
  noexceptValue (M.potentiallyThrowing e)

theorem noexceptEval_unevaluated (M : NoexceptModel) (e : TypedExpr) (v w : Option Value) :
    noexceptEval M e v = noexceptEval M e w := rfl

theorem noexceptEval_spec (M : NoexceptModel) (e : TypedExpr) (v : Option Value)
    (h : M.potentiallyThrowing e = false) : noexceptEval M e v = true := by
  simp [noexceptEval, noexceptValue, h]

theorem noexceptEval_throws (M : NoexceptModel) (e : TypedExpr) (v : Option Value)
    (h : M.potentiallyThrowing e = true) : noexceptEval M e v = false := by
  simp [noexceptEval, noexceptValue, h]

end CppStd.Expressions.Part04
