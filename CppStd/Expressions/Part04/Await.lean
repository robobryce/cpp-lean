import CppStd.Expressions.Part04.Common

/-!
# Await expressions ([expr.await])
-/

namespace CppStd.Expressions.Part04

/-! ### [expr.await] Await -/

/-- [expr.await]/1: the contexts of a function body in which an
`await-expression` may appear. -/
inductive AwaitContext where
  /-- In the compound-statement of a function-body or lambda-expression,
  outside of a handler. -/
  | suspension
  /-- In an initializer of a declaration-statement or of the
  simple-declaration of an init-statement. -/
  | initializer
  /-- In a default argument. -/
  | defaultArgument
  /-- In the initializer of a block variable with static or thread storage
  duration. -/
  | staticLocalInitializer
  /-- A potentially-evaluated subexpression of the predicate of a contract
  assertion. -/
  | contractPredicate
  /-- Outside of a function-body or lambda-expression. -/
  | outside
  deriving DecidableEq, Repr

/-- [expr.await]/2: an `await-expression` shall appear only in a suspension
context of a function: in a potentially-evaluated position within the
compound-statement of a function-body or lambda-expression (outside a handler)
or in an initializer of a declaration-statement / init-statement. -/
def AwaitContext.isSuspensionContext : AwaitContext → Bool
  | .suspension => true
  | .initializer => true
  | _ => false

/-- [expr.await]/2: an `await-expression` shall not appear in a default
argument, in the initializer of a block variable with static or thread storage
duration, or as a potentially-evaluated subexpression of a contract predicate. -/
theorem await_not_in_default_argument :
    ¬ AwaitContext.defaultArgument.isSuspensionContext := by decide

/-- [expr.await]/1: the `await-expression` grammar: `co_await cast-expression`. -/
structure AwaitExpr where
  /-- The cast-expression operand. -/
  operand : TypedExpr

/-- [expr.await]/3: the result type of `await_suspend`. -/
inductive AwaitSuspendResult where
  /-- `void`. -/
  | void
  /-- `bool`. -/
  | bool
  /-- `std::coroutine_handle<Z>` for some type `Z`. -/
  | handle (Z : QualType)

/-- [expr.await]/3: the auxiliary expressions and objects of an await
expression, relative to the promise object `p` of type `P`. -/
structure AwaitAux (P : QualType) where
  /-- `a`: `p.await_transform(cast-expression)` if a member named
  `await_transform` is found in the scope of `P` (and the expression was not
  implicitly produced), otherwise the cast-expression itself. -/
  a : TypedExpr
  /-- Whether `o` is a call to a selected `operator co_await` (overload
  resolution was unambiguous and found a viable function). -/
  hasOperatorCoAwait : Bool
  /-- `o`: the result of overload resolution over the `operator co_await`
  functions, or `a` if no viable function was found. -/
  o : TypedExpr
  /-- `e`: an lvalue referring to the result of evaluating `o`. -/
  e : TypedExpr
  /-- `h`: an object of type `std::coroutine_handle<P>` referring to the
  enclosing coroutine. -/
  h : QualType
  /-- `await-ready`: `e.await_ready()`, contextually converted to `bool`. -/
  awaitReady : Bool
  /-- `await-suspend`: `e.await_suspend(h)`. -/
  awaitSuspend : AwaitSuspendResult
  /-- `await-resume`: `e.await_resume()`. -/
  awaitResume : TypedExpr
  /-- `e` is an lvalue. -/
  e_isLvalue : e.isLvalue = true

/-- [expr.await]/4: the `await-expression` has the same type and value
category as the `await-resume` expression. -/
def awaitResult (aux : AwaitAux P) : TypedExpr := aux.awaitResume

theorem await_result_type (aux : AwaitAux P) :
    (awaitResult (P := P) aux).ty = aux.awaitResume.ty := rfl

theorem await_result_category (aux : AwaitAux P) :
    (awaitResult (P := P) aux).cat = aux.awaitResume.cat := rfl

/-- [expr.await]/5: the control flow after `await-ready` evaluates to `false`:
the coroutine is considered suspended. -/
inductive SuspendAction where
  /-- If the type of `await-suspend` is `std::coroutine_handle<Z>`,
  `await-suspend.resume()` is evaluated. -/
  | resumeHandle
  /-- If the type of `await-suspend` is `bool`, `await-suspend` is evaluated
  and the coroutine is resumed if the result is `false`. -/
  | resumeIfFalse
  /-- Otherwise, `await-suspend` is evaluated. -/
  | evaluate
  deriving DecidableEq, Repr

/-- [expr.await]/5: the action taken depending on the type of `await-suspend`. -/
def suspendAction : AwaitSuspendResult → SuspendAction
  | .handle _ => .resumeHandle
  | .bool => .resumeIfFalse
  | .void => .evaluate

/-- [expr.await]/5: what happens when the evaluation of `await-suspend` exits
via an exception: the exception is caught, the coroutine is resumed, and the
exception is immediately rethrown. -/
inductive AwaitOutcome where
  /-- `await-ready` was `true` or the coroutine was resumed: `await-resume` is
  evaluated and its result is the result of the `await-expression`. -/
  | resumed (result : Value)
  /-- `await-suspend` exited via an exception: the coroutine is resumed and
  the exception is immediately rethrown. -/
  | rethrown
  /-- Control flow returned to the caller or resumer at a suspend point. -/
  | suspended

/-- [expr.await]/5: evaluation of an `await-expression`. The inputs are the
value of `await-ready`, what the evaluation of `await-suspend` did and the
result of `await-resume` (when evaluated). -/
def awaitStep (ready : Bool) (action : SuspendAction)
    (suspendResult : Option (Σ _ : Bool, Bool)) (resume : Bool → Option Value) :
    AwaitOutcome :=
  if ready then
    match resume true with
    | some v => .resumed v
    | none => .suspended
  else
    match action, suspendResult with
    | .resumeHandle, some _ => .suspended
    | .resumeIfFalse, some ⟨_, false⟩ => .suspended
    | _, none => .rethrown
    | _, some _ => .suspended

theorem awaitStep_ready_true (action) (s) (resume) (v : Value)
    (h : resume true = some v) : awaitStep true action s resume = .resumed v := by
  simp [awaitStep, h]

theorem awaitStep_ready_false_rethrown (action) (resume) :
    awaitStep false action none resume = .rethrown := by
  cases action <;> simp [awaitStep]

/-- [expr.await]/5 (note): with respect to sequencing, an `await-expression`
is indivisible: no sequencing relation holds between its subexpressions and
expressions outside of it. -/
def awaitIndivisible (before after : TypedExpr → TypedExpr → Bool) : Prop :=
  ∀ e o, ¬ before o e ∧ ¬ after o e

end CppStd.Expressions.Part04
