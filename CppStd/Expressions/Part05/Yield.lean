import CppStd.Expressions.Part05.Common

/-!
# [expr.yield] Yielding a value
-/

namespace CppStd.Expressions.Part05

/-- The form of a yield-expression ([expr.yield] grammar). -/
inductive YieldForm where
  /-- `co_yield assignment-expression` -/
  | operand
  /-- `co_yield braced-init-list` -/
  | bracedInitList
  deriving Repr, DecidableEq, Inhabited

/-- The operand of a yield-expression: either an assignment-expression or a
braced-init-list. -/
structure YieldExpr where
  /-- Which grammatical alternative was used. -/
  form : YieldForm
  /-- The operand `e`. -/
  operand : String
  deriving Repr, DecidableEq, Inhabited

/-- Kinds of enclosing context that the examples of [expr.yield]/1
distinguish. -/
inductive ExprContext where
  /-- The body of a coroutine function: a suspension context ([expr.await]). -/
  | functionBody
  /-- A default argument, which is not within a function suspension context. -/
  | defaultArgument
  /-- An initializer (e.g. of an array), also not a suspension context. -/
  | initializer
  deriving Repr, DecidableEq, Inhabited

/-- [expr.yield]/1: whether an expression appears within a suspension context
of a (coroutine) function ([expr.await]). -/
def inSuspensionContext : ExprContext → Bool
  | .functionBody => true
  | .defaultArgument => false
  | .initializer => false

/-- [expr.yield]/1: a yield-expression shall appear only within a suspension
context of a function. -/
def yieldContextRequirement (e : YieldExpr) (ctx : ExprContext) : Requirement :=
  ⟨inSuspensionContext ctx = true, .illFormed⟩

/-- [expr.yield]/1: with `p` an lvalue naming the promise object of the
enclosing coroutine ([dcl.fct.def.coroutine]), `co_yield e` is equivalent to
`co_await p.yield_value(e)`. -/
def yieldDesugar (p : String) (e : YieldExpr) : String :=
  "co_await " ++ p ++ ".yield_value(" ++ e.operand ++ ")"

/-- [expr.yield]/1: the rewrite is a function of the promise name and the
operand only. -/
example : yieldDesugar "p" ⟨.operand, "i"⟩ = "co_await p.yield_value(i)" := rfl
/-- [expr.yield]/1 example: `co_yield {i,i}` yields the braced-init-list. -/
example : yieldDesugar "p" ⟨.bracedInitList, "{i,i}"⟩ = "co_await p.yield_value({i,i})" := rfl

/-- [expr.yield]/1 example: `auto f(int x = co_yield 5)` and
`int a[] = { co_yield 1 };` are ill-formed; `co_yield {i,i}` inside the body
of `g1` is fine. -/
example : (yieldContextRequirement ⟨.operand, "5"⟩ .defaultArgument).holds = false ∧
    (yieldContextRequirement ⟨.operand, "1"⟩ .initializer).holds = false ∧
    (yieldContextRequirement ⟨.bracedInitList, "{i,i}"⟩ .functionBody).holds = true := by
  simp [yieldContextRequirement, inSuspensionContext]

/-- [expr.yield]/1 example: `g1` and `g2` produce the same sequence, since
`co_yield {i,i}` and `co_yield make_pair(i,i)` both call
`promise_type::yield_value` with the same value. -/
example : yieldDesugar "p" ⟨.bracedInitList, "{i,i}"⟩ ≠
    yieldDesugar "p" ⟨.operand, "make_pair(i,i)"⟩ := by decide

end CppStd.Expressions.Part05
