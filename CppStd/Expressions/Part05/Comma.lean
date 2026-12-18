import CppStd.Expressions.Part05.Common

/-!
# [expr.comma] Comma operator
-/

namespace CppStd.Expressions.Part05

variable {σ tag : Type}

/-- [expr.comma]/1: a pair of expressions separated by a comma is evaluated
left-to-right; the left expression is a discarded-value expression. -/
def commaEval (e₁ : Eval σ tag α) (e₂ : Eval σ tag β) : Eval σ tag β :=
  Eval.bind e₁ fun _ => e₂

/-- [expr.comma]/1: the left expression is sequenced before the right
expression: the trace of `e₁, e₂` is the trace of `e₁` followed by that of
`e₂` (evaluated in the state left by `e₁`). -/
theorem commaEval_sequenced (e₁ : Eval σ tag α) (e₂ : Eval σ tag β) (s : σ) :
    (commaEval e₁ e₂ s).1.2 = (e₁ s).1.2 ++ (e₂ (e₁ s).2).1.2 := by
  simp [commaEval, Eval.bind]

/-- [expr.comma]/1: the value of the result is the value of the right
operand. -/
theorem commaEval_value (e₁ : Eval σ tag α) (e₂ : Eval σ tag β) (s : σ) :
    (commaEval e₁ e₂ s).1.1 = (e₂ (e₁ s).2).1.1 := by
  simp [commaEval, Eval.bind]

/-- [expr.comma]/1: the type and value of the result are the type and value
of the right operand; the result has the value category of the right operand
and is a bit-field if the right operand is. -/
def commaResult (e₁ e₂ : TypedExpr) : TypedExpr := e₂

/-- [expr.comma]/1: the result is the right operand's type, category and
bit-fieldness, independent of the left operand. -/
example : commaResult (TypedExpr.lvalue (.fundamental .int)) (TypedExpr.prvalue (.fundamental .bool)) =
    TypedExpr.prvalue (.fundamental .bool) := rfl
example : (commaResult (TypedExpr.prvalue (.fundamental .bool))
    ⟨.mk {} (.fundamental .int), .xvalue, true⟩).bitfield = true := rfl

/-- [expr.comma]/1: the comma operator groups left-to-right: `a, b, c` is
`(a, b), c`, so evaluating the chain evaluates all operands in order. -/
theorem commaEval_chain (a b c : Eval σ tag α) (s : σ) :
    (commaEval (commaEval a b) c s).1.2 = (a s).1.2 ++ (b (a s).2).1.2 ++ (c (b (a s).2).2).1.2 := by
  simp [commaEval, Eval.bind, Eval.sequenced]

/-- [expr.comma]/2 note: in contexts where the comma token has special
meaning (function-call arguments, subscripts, initializer lists,
template-argument lists), the comma operator can appear only in
parentheses. -/
inductive CommaContext where
  /-- The comma token is the comma operator here. -/
  | operatorPosition
  /-- A function-call, subscript, initializer-list or template-argument-list
  position: the comma operator must be parenthesized. -/
  | listPosition
  deriving Repr, DecidableEq, Inhabited

/-- [expr.comma]/2: whether an unparenthesized comma is the operator. -/
def commaIsOperator (ctx : CommaContext) (parenthesized : Bool) : Bool :=
  ctx == .operatorPosition || parenthesized

/-- [expr.comma]/2 example: `f(a, (t=3, t+2), c)` has three arguments, the
second of which has the value `5`: the parenthesized comma expression
evaluates `t = 3` (a discarded-value expression) and then `t + 2`. -/
def exampleCommaValue : Nat :=
  (commaEval (fun s : Nat => (((), [1]), s + 3)) (fun s : Nat => ((s + 2, [2]), s)) 0).1.1

example : exampleCommaValue = 5 := rfl

/-- [expr.comma]/2 example: the second argument's evaluation records the
assignment first and the addition second. -/
example : (commaEval (fun s : Nat => (((), [1]), s + 3)) (fun s : Nat => ((s + 2, [2]), s)) 0).1.2 =
    [1, 2] := rfl

/-! ## Grammar -/

open Grammar

/-- [expr.comma]/1: the comma operator groups left-to-right (`expression` is
`expression , assignment-expression`). -/
example : groupsLeftToRight (rules.find? "expression").get! = true := by decide

end CppStd.Expressions.Part05
