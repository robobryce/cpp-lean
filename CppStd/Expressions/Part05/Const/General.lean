import CppStd.Expressions.Part05.Common

/-!
# [expr.const], [expr.const.general] Constant evaluation — general
-/

namespace CppStd.Expressions.Part05

open Grammar

/-- [expr.const] grammar: a constant-expression is a
conditional-expression. -/
example : (rules.find? "constant-expression").get!.alts = [[.nt "conditional-expression"]] := by
  decide

/-- Modes of evaluation for deciding whether an expression is a constant
expression. The draft's definition assumes that copy elision
([class.copy.elision]) is *not* performed; a real evaluation may perform
it. -/
structure EvalMode where
  /-- Whether copy elision is performed in this evaluation. -/
  copyElision : Bool
  /-- Whether the evaluation happens during translation ([lex.phases]). -/
  duringTranslation : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.general]/1: an expression is a constant expression if it
satisfies the requirements of [expr.const], evaluated assuming that copy
elision is not performed. -/
def isConstantExpression (m : EvalMode) (satisfiesRequirements : Bool) : Bool :=
  satisfiesRequirements && !m.copyElision

/-- [expr.const.general]/1: satisfying the requirements with copy elision
performed does not make an expression a constant expression. -/
example : isConstantExpression ⟨true, false⟩ true = false := by decide
example : isConstantExpression ⟨false, false⟩ true = true := by decide
example : isConstantExpression ⟨false, false⟩ false = false := by decide

/-- [expr.const.general]/1 note: certain constant expressions are evaluated
during translation. -/
theorem isConstantExpression_translation (m : EvalMode) (h : isConstantExpression m true = true) :
    isConstantExpression { m with duringTranslation := true } true = true := by
  simp [isConstantExpression] at h ⊢
  exact h

/-- [expr.const.general]/2 (Recommended): implementations should provide
consistent results of floating-point evaluations, irrespective of whether
the evaluation is performed during translation or during program execution. -/
structure FPConsistency where
  /-- The value of a floating-point expression evaluated during translation. -/
  atTranslation : Rat
  /-- The value of the same expression evaluated during program execution. -/
  atRuntime : Rat
  /-- The recommended property. -/
  consistent : Bool := atTranslation == atRuntime

/-- [expr.const.general]/2 note: since the draft imposes no restrictions on
the accuracy of floating-point operations, it is unspecified whether the
evaluation of a floating-point expression during translation yields the same
result as during program execution. -/
def fpAgreement : BehaviorClass := .unspecified

/-- [expr.const.general]/2 example: `1 + int(1 + 0.2 - 0.1 - 0.1)` must be
evaluated during translation for the array bound, and may be evaluated at
runtime for `size`; whether `f()` returns `true` or `false` is unspecified. -/
def exampleFP : FPConsistency where
  atTranslation := 2
  atRuntime := 2

/-- The value of `f()` in the example is unspecified: the behavior class of
its result is `unspecified`. -/
example : fpAgreement = .unspecified := rfl

end CppStd.Expressions.Part05
