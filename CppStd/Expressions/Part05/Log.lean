import CppStd.Expressions.Part05.Common

/-!
# [expr.log.and], [expr.log.or] Logical AND and logical OR operators
-/

namespace CppStd.Expressions.Part05

/-! ## Operators -/

/-- The two logical operators. -/
inductive LogicalOp where
  /-- `&&` ([expr.log.and]). -/
  | and_
  /-- `||` ([expr.log.or]). -/
  | or_
  deriving Repr, DecidableEq, Inhabited

/-- The spelling of a logical operator. -/
def LogicalOp.spelling : LogicalOp → String
  | .and_ => "&&"
  | .or_ => "||"

/-- [expr.log.and]/1, [expr.log.or]/1: the result is `true` if both (resp.
either) operands are `true` and `false` otherwise. -/
def LogicalOp.combine : LogicalOp → Bool → Bool → Bool
  | .and_, a, b => a && b
  | .or_, a, b => a || b

/-- [expr.log.and]/2, [expr.log.or]/2: the result has type `bool`. -/
def logicalResultType : QualType := .mk {} (.fundamental .bool)

/-- [expr.log.and]/1, [expr.log.or]/1: whether the second operand is
evaluated, given the value of the first. `&&` skips the second operand when
the first is `false`; `||` skips it when the first is `true`. -/
def LogicalOp.evaluateSecond : LogicalOp → Bool → Bool
  | .and_, a => a
  | .or_, a => !a

theorem LogicalOp.combine_of_not_second (op : LogicalOp) (a : Bool)
    (h : ¬op.evaluateSecond a) : op.combine a false = a := by
  cases op <;> cases a <;> simp_all [LogicalOp.combine, LogicalOp.evaluateSecond]

/-! ## Contextual conversion to `bool` -/

variable (P : ConvParams)

/-- [expr.log.and]/1, [expr.log.or]/1: the operands are contextually converted
to `bool` ([conv]); an operand that cannot be so converted makes the program
ill-formed. -/
def logicalOperand (P : ConvParams) (e : TypedExpr) : Option Bool :=
  P.contextualBool (P.lvalueToRvalue e)

/-- [expr.log.and]/1, [expr.log.or]/1 stated as a requirement. -/
def logicalOperandRequirement (P : ConvParams) (e : TypedExpr) : Requirement :=
  ⟨(logicalOperand P e).isSome, .illFormed⟩

/-- [expr.log.and]/2, [expr.log.or]/2: the result is a `bool` prvalue. -/
def logicalResult : TypedExpr := .prvalue (.fundamental .bool)

/-! ## Evaluation: short-circuit and sequencing -/

variable {σ tag : Type}

/-- Evaluation of `e₁ && e₂` / `e₁ || e₂` ([expr.log.and]/1, [expr.log.or]/1):
the operands, after contextual conversion to `bool`, are evaluated left to
right; the second operand is not evaluated unless the first operand's value
requires it. -/
def logicalEval (op : LogicalOp) (e₁ e₂ : Eval σ tag Bool) : Eval σ tag Bool :=
  Eval.bind e₁ fun a =>
    if op.evaluateSecond a then Eval.map (op.combine a) e₂ else Eval.pure (op.combine a false)

/-- [expr.log.and]/1: if the first operand of `&&` is `false`, the second
operand is not evaluated at all: the trace of the whole expression is the
trace of the first operand. -/
theorem logAnd_false_short (e₁ e₂ : Eval σ tag Bool) (s : σ) (h : (e₁ s).1.1 = false) :
    (logicalEval .and_ e₁ e₂ s) = ((false, Eval.trace e₁ s), Eval.state e₁ s) := by
  simp [logicalEval, Eval.bind, Eval.trace, Eval.state, Eval.pure, h, LogicalOp.evaluateSecond,
    LogicalOp.combine]

/-- [expr.log.or]/1: if the first operand of `||` is `true`, the second operand
is not evaluated at all. -/
theorem logOr_true_short (e₁ e₂ : Eval σ tag Bool) (s : σ) (h : (e₁ s).1.1 = true) :
    (logicalEval .or_ e₁ e₂ s) = ((true, Eval.trace e₁ s), Eval.state e₁ s) := by
  simp [logicalEval, Eval.bind, Eval.trace, Eval.state, Eval.pure, h, LogicalOp.evaluateSecond,
    LogicalOp.combine]

/-- [expr.log.and]/2, [expr.log.or]/2: if the second expression is evaluated,
the first expression is sequenced before the second expression: the trace of
the whole is the trace of the first followed by the trace of the second,
evaluated in the state left by the first. -/
theorem logicalEval_sequenced (op : LogicalOp) (e₁ e₂ : Eval σ tag Bool) (s : σ)
    (h : op.evaluateSecond (e₁ s).1.1 = true) :
    (logicalEval op e₁ e₂ s).1.2 = (e₁ s).1.2 ++ (e₂ (e₁ s).2).1.2 := by
  simp [logicalEval, Eval.bind, Eval.trace, Eval.map, Eval.state, h, Eval.sequenced]

/-- [expr.log.and]/1, [expr.log.or]/1: the value of the expression is the
combination of the operand values when both are evaluated. -/
theorem logicalEval_value (op : LogicalOp) (e₁ e₂ : Eval σ tag Bool) (s : σ)
    (h : op.evaluateSecond (e₁ s).1.1 = true) :
    (logicalEval op e₁ e₂ s).1.1 = op.combine (e₁ s).1.1 (e₂ (e₁ s).2).1.1 := by
  simp [logicalEval, Eval.bind, Eval.value, Eval.map, Eval.state, h, Eval.value_bind]

/-- Left-to-right grouping: a chain `a op b op c` ([expr.log.and]/1,
[expr.log.or]/1: the operators group left-to-right) evaluates as
`(a op b) op c`. -/
def logicalChain (op : LogicalOp) (a : Bool) (rest : List Bool) : Bool :=
  rest.foldl op.combine a

theorem logicalChain_two (op : LogicalOp) (a b c : Bool) :
    logicalChain op a [b, c] = op.combine (op.combine a b) c := rfl

/-- `&&` and `||` are associative and commutative on values, so the
left-to-right grouping does not change the value, only the evaluation order. -/
theorem LogicalOp.and_assoc (a b c : Bool) : (a && (b && c)) = ((a && b) && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem LogicalOp.or_assoc (a b c : Bool) : (a || (b || c)) = ((a || b) || c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## Requirements -/

/-- [expr.log.and]/1, [expr.log.or]/1: both operands are contextually
convertible to `bool`; otherwise the program is ill-formed. -/
def logicalRequirement (P : ConvParams) (lhs rhs : TypedExpr) : Requirement :=
  ⟨(logicalOperand P lhs).isSome && (logicalOperand P rhs).isSome, .illFormed⟩

/-! ## Checks on the draft's grammar and examples -/

open Grammar

/-- [expr.log.and]/1: `logical-and-expression` groups left-to-right. -/
example : groupsLeftToRight (rules.find? "logical-and-expression").get! = true := by decide
/-- [expr.log.or]/1: `logical-or-expression` groups left-to-right. -/
example : groupsLeftToRight (rules.find? "logical-or-expression").get! = true := by decide
example : groupsRightToLeft rules (rules.find? "logical-or-expression").get! = false := by decide

/-- An operand whose evaluation records a tag and yields a fixed value. -/
def constEval (t : tag) (b : Bool) : Eval σ tag Bool := fun s => ((b, [t]), s)

/-- [expr.log.and]/1: `false && x` does not evaluate `x`. -/
example : Eval.trace (logicalEval .and_ (constEval () false) (constEval () true)) () = [()] := by
  decide
/-- [expr.log.and]/1: `true && x` evaluates both, in order. -/
example : Eval.trace (logicalEval .and_ (constEval 1 true) (constEval 2 true)) () = [1, 2] := by
  decide
example : Eval.value (logicalEval .and_ (constEval 1 true) (constEval 2 false)) () = false := by
  decide
/-- [expr.log.or]/1: `true || x` does not evaluate `x`. -/
example : Eval.trace (logicalEval .or_ (constEval () true) (constEval () false)) () = [()] := by
  decide
example : Eval.value (logicalEval .or_ (constEval 1 false) (constEval 2 true)) () = true := by
  decide

end CppStd.Expressions.Part05
