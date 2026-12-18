import CppStd.Expressions.Part05.Common

/-!
# [expr.const.defns] Further definitions
-/

namespace CppStd.Expressions.Part05

/-- [expr.const.defns]/1: an expression or conversion is manifestly
constant-evaluated if it is one of the following. -/
inductive ManifestlyConstantEvaluated where
  /-- A constant-expression. -/
  | constantExpression
  /-- The condition of a constexpr if statement ([stmt.if]). -/
  | constexprIfCondition
  /-- The expression corresponding to a consteval-block-declaration
  ([dcl.pre]). -/
  | constevalBlock
  /-- An immediate invocation ([expr.const.imm]). -/
  | immediateInvocation
  /-- The result of substitution into an atomic constraint expression to
  determine whether it is satisfied ([temp.constr.atomic]). -/
  | atomicConstraint
  /-- The initializer of a variable that is usable in constant expressions
  or has constant initialization ([basic.start.static]). -/
  | initializerOfUsableOrConstantInitialized
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.defns]/1 note: except for a static_assert-message, a
manifestly constant-evaluated expression is evaluated even in an unevaluated
operand. -/
def isEvaluatedInUnevaluatedOperand (isStaticAssertMessage : Bool) : Bool :=
  !isStaticAssertMessage

/-- [expr.const.defns]/2: an expression or conversion is potentially
constant-evaluated if it is one of the following. -/
inductive PotentiallyConstantEvaluated where
  /-- A manifestly constant-evaluated expression. -/
  | manifestly (m : ManifestlyConstantEvaluated)
  /-- A potentially evaluated expression ([basic.def.odr]). -/
  | potentiallyEvaluated
  /-- An immediate subexpression of a braced-init-list (constant evaluation
  may be needed to determine whether a narrowing conversion is performed). -/
  | bracedInitListElement
  /-- An expression of the form `&` cast-expression within a templated
  entity (needed to determine whether it is value-dependent). -/
  | addressInTemplatedEntity
  /-- A potentially-evaluated subexpression of one of the above. -/
  | subexpression (e : PotentiallyConstantEvaluated)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.defns]/2: a function or variable is needed for constant
evaluation if it is a constexpr function named by a potentially
constant-evaluated expression, or a potentially-constant variable
([expr.const.init]/6) named by one. -/
inductive NeededForConstantEvaluation where
  /-- A constexpr function named by an expression that is potentially
  constant-evaluated. -/
  | constexprFunction (isConstexpr : Bool) (named : Bool) (potentiallyEvaluated : Bool)
  /-- A potentially-constant variable named by a potentially constant-evalued
  expression. -/
  | potentiallyConstantVariable (isPotentiallyConstant : Bool) (named : Bool)
      (potentiallyEvaluated : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.defns]/2: whether a function or variable is needed for
constant evaluation. -/
def neededForConstantEvaluation : NeededForConstantEvaluation → Bool
  | .constexprFunction c n p => c && n && p
  | .potentiallyConstantVariable pc n p => pc && n && p

/-- A constexpr function named by a potentially constant-evaluated expression
is needed for constant evaluation. -/
example : neededForConstantEvaluation (.constexprFunction true true true) = true := by decide
/-- A non-constexpr function is not. -/
example : neededForConstantEvaluation (.constexprFunction false true true) = false := by decide
/-- A variable named in an evaluation that is not potentially constant-evaluated
is not. -/
example : neededForConstantEvaluation (.potentiallyConstantVariable true true false) = false := by
  decide

/-- [expr.const.defns]/3: an object `a` has constant destruction if it is
not of class type (or array thereof), or its class type has a constexpr
destructor and a hypothetical expression `E` whose only effect is to destroy
`a` would be a core constant expression if the lifetime of `a` and its
non-mutable subobjects (but not its mutable subobjects) were considered to
start within `E`. -/
def constantDestruction (isClassTypeOrArray : Bool) (hasConstexprDestructor : Bool)
    (destructionIsCoreConstant : Bool) : Bool :=
  !isClassTypeOrArray || (hasConstexprDestructor && destructionIsCoreConstant)

/-- An `int` has constant destruction. -/
example : constantDestruction false false false = true := by decide
/-- A class with a constexpr destructor whose destruction is a core constant
expression has constant destruction. -/
example : constantDestruction true true true = true := by decide
/-- A class without a constexpr destructor does not. -/
example : constantDestruction true false true = false := by decide
/-- A class whose destruction is not a core constant expression does not. -/
example : constantDestruction true true false = false := by decide

end CppStd.Expressions.Part05
