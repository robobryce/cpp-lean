import CppStd.Expressions.Part05.Common

/-!
# [expr.throw] Throwing an exception
-/

namespace CppStd.Expressions.Part05

/-- A throw-expression ([expr.throw] grammar): `throw` with or without an
operand. -/
inductive ThrowExpr where
  /-- `throw assignment-expression`: throws an exception. -/
  | throwOperand (operand : TypedExpr)
  /-- `throw` with no operand: rethrows the currently handled exception. -/
  | rethrow
  deriving Inhabited

/-- [expr.throw]/1: a throw-expression is of type `void`. -/
def throwExprType : QualType := .mk {} (.fundamental .void)

/-- [expr.throw]/1: the type is `void`, a non-scalar, non-arithmetic type. -/
example : throwExprType.ty = .fundamental .void := rfl
example : throwExprType.ty.isArithmetic = false := by
  simp [throwExprType, CppType.isArithmetic, Fundamental.isArithmetic, Fundamental.isIntegral,
    Fundamental.isFloatingPoint, Fundamental.isCharacter, Fundamental.isSignedInteger,
    Fundamental.isUnsignedInteger, Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, QualType.ty]

/-- The exception object constructed by a throw. -/
structure ExceptionObject where
  /-- The type of the exception object. -/
  ty : QualType
  /-- The value, identified by an index into the evaluation's storage. -/
  value : Nat
  deriving Inhabited

/-- The evaluation state for throws: the exception currently being handled,
if any, and the exception objects thrown so far (in order). -/
structure ThrowState where
  /-- The currently handled exception ([except.handle]), if any. -/
  handled : Option ExceptionObject
  /-- Whether `std::terminate` has been invoked ([except.terminate]). -/
  terminated : Bool
  deriving Inhabited

variable (P : ConvParams)

/-- [expr.throw]/2: the array-to-pointer and function-to-pointer standard
conversions are performed on the operand; the type of the exception object is
obtained by removing any top-level cv-qualifiers from the type of the
(possibly converted) operand. -/
def exceptionObjectType (P : ConvParams) (e : TypedExpr) : QualType :=
  (P.arrayFuncConvert e).ty.removeCV

/-- [expr.throw]/2: throwing `e` copy-initializes the exception object from
the (possibly converted) operand. -/
def throwStep (P : ConvParams) (e : TypedExpr) (value : Nat) : ThrowState → ThrowState :=
  fun s => { s with handled := some ⟨exceptionObjectType P e, value⟩ }

/-- [expr.throw]/3: a throw-expression with no operand rethrows the currently
handled exception; if no exception is presently being handled, `std::terminate`
is invoked. Otherwise the exception is reactivated with the existing
exception object; no new exception object is created. -/
def rethrowStep : ThrowState → ThrowState
  | ⟨none, _⟩ => ⟨none, true⟩
  | ⟨some ex, t⟩ => ⟨some ex, t⟩

/-- [expr.throw]/3: rethrowing with no handled exception terminates. -/
example : rethrowStep ⟨none, false⟩ = ⟨none, true⟩ := rfl
/-- [expr.throw]/3: rethrowing with a handled exception keeps the same
exception object (no new object is created). -/
example : (rethrowStep ⟨some ⟨.mk {} (.fundamental .int), 7⟩, false⟩).handled =
    some ⟨.mk {} (.fundamental .int), 7⟩ := rfl

/-- [expr.throw]/3: after a rethrow the exception is no longer considered to
be caught: the handled slot is reactivated, so a further `throw;` rethrows
again rather than terminating. -/
theorem rethrowStep_rethrow_again (ex : ExceptionObject) :
    (rethrowStep (rethrowStep ⟨some ex, false⟩)).handled = some ex := by
  simp [rethrowStep]

/-- [expr.throw]/3 example: a handler that cannot completely handle the
exception responds and then rethrows it with `throw;`, passing the same
exception object to some other handler. -/
theorem rethrow_keeps_object (ex : ExceptionObject) :
    (rethrowStep ⟨some ex, false⟩).handled = (⟨some ex, false⟩ : ThrowState).handled := rfl

end CppStd.Expressions.Part05
