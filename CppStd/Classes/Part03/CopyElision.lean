import CppStd.Classes.Part03.Cdtor

/-!
# [class.copy.elision] Copy/move elision
-/

namespace CppStd.Classes.Part03

open Program

/-- The circumstances in which copy elision is permitted ([class.copy.elision]/1);
they may be combined to eliminate multiple copies. -/
inductive ElisionCase where
  /-- A `return` statement in a function with a class return type, where the
  expression is the name of a non-volatile object with automatic storage
  duration (other than a function parameter or a handler's exception-declaration
  variable). -/
  | returnStatement
  /-- A `throw-expression` whose operand is the name of a non-volatile object
  with automatic storage duration (other than a function parameter or a
  handler's exception-declaration variable) belonging to a scope that does not
  contain the innermost enclosing compound-statement of a try-block. -/
  | throwExpression
  /-- A copy of a coroutine parameter. -/
  | coroutineParameter
  /-- The exception-declaration of a handler declaring an object. -/
  | handlerExceptionDeclaration
  deriving Repr, DecidableEq, Inhabited

/-- The kind of an object named by an expression, for the exclusions above. -/
inductive ObjectKind where
  /-- A non-volatile object with automatic storage duration that is neither a
  parameter nor an exception-declaration variable. -/
  | ordinaryAutomatic
  /-- A function parameter. -/
  | parameter
  /-- A variable introduced by the exception-declaration of a handler. -/
  | handlerVariable
  /-- A volatile object or an object with static or thread storage duration. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- The scope condition for a `throw-expression`: the object belongs to a
scope that does not contain the innermost enclosing compound-statement
associated with a try-block (if there is one). -/
structure ThrowContext where
  /-- Whether the operand names an object with automatic storage duration. -/
  operand : ObjectKind
  /-- Whether the object's scope contains the innermost enclosing try-block
  compound-statement. -/
  scopeContainsTryBlock : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [class.copy.elision]/1: when the criteria are met, an implementation is
allowed to omit the creation of a class object from a source object of the
same type (ignoring cv-qualification), even if the selected constructor and/or
destructor have side effects; source and target are treated as two ways of
referring to the same object. -/
def copyElisionPermitted : ElisionCase → ObjectKind → Bool
  | .returnStatement, .ordinaryAutomatic => true
  | .throwExpression, .ordinaryAutomatic => true
  | .coroutineParameter, _ => true
  | .handlerExceptionDeclaration, _ => true
  | _, _ => false

@[simp] theorem copyElision_return_parameter : copyElisionPermitted .returnStatement .parameter = false := rfl
@[simp] theorem copyElision_return_ordinary : copyElisionPermitted .returnStatement .ordinaryAutomatic = true := rfl
@[simp] theorem copyElision_throw_handlerVariable :
    copyElisionPermitted .throwExpression .handlerVariable = false := rfl

/-- The full `throw` criterion, including the scope condition. -/
def throwElisionPermitted (tc : ThrowContext) : Bool :=
  copyElisionPermitted .throwExpression tc.operand && !tc.scopeContainsTryBlock

@[simp] theorem throwElision_in_try_block (tc : ThrowContext) (h : tc.scopeContainsTryBlock = true) :
    throwElisionPermitted tc = false := by simp [throwElisionPermitted, h]

theorem throwElision_outside_try_block : throwElisionPermitted ⟨.ordinaryAutomatic, false⟩ = true := by decide

/-- Elision of a copy from an object whose type is the same as the target's,
ignoring cv-qualification (stated for class types; other types are not
subject to [class.copy.elision]). -/
def sameTypeIgnoringCV (source target : QualType) : Bool :=
  match source.ty, target.ty with
  | .class_ a, .class_ b => a == b
  | _, _ => false

@[simp] theorem sameTypeIgnoringCV_refl (c : CV) (a : EntityId) :
    sameTypeIgnoringCV (.mk c (.class_ a)) (.mk c (.class_ a)) = true := by
  show (a == a) = true
  rw [beq_self_eq_true]

/-- When the first parameter of the selected constructor is an rvalue reference
to the object's type, the destruction of that object occurs when the target
would have been destroyed; otherwise, the destruction occurs at the later of
the times when the two objects would have been destroyed without the
optimization. -/
def destructionTime (paramIsRvalueRef : Bool) (sourceDestroyedAt targetDestroyedAt : Nat) : Nat :=
  if paramIsRvalueRef then targetDestroyedAt else max sourceDestroyedAt targetDestroyedAt

@[simp] theorem destructionTime_rvalueRef (s t : Nat) : destructionTime true s t = t := by
  simp [destructionTime]
@[simp] theorem destructionTime_lvalueRef (s t : Nat) : destructionTime false s t = max s t := by
  simp [destructionTime]

/-- Note: because only one object is destroyed instead of two, and the creation
of one object is omitted, there is still one object destroyed for each one
constructed. -/
theorem elision_preserves_ctor_dtor_balance (constructed destroyed : Nat)
    (h : constructed = destroyed) : constructed - 1 = destroyed - 1 := by rw [h]

/-- Copy elision is not permitted where an expression is evaluated in a
context requiring a constant expression ([expr.const.const]) and in constant
initialization ([basic.start.static]). -/
inductive EvaluationContext where
  /-- A context requiring a constant expression. -/
  | constantExpression
  /-- Constant initialization. -/
  | constantInitialization
  /-- Any other context. -/
  | other
  deriving Repr, DecidableEq, Inhabited

def elisionPermittedIn (ctx : EvaluationContext) : Bool :=
  match ctx with
  | .other => true
  | .constantExpression | .constantInitialization => false

@[simp] theorem elision_not_in_constant_expression : elisionPermittedIn .constantExpression = false := rfl
@[simp] theorem elision_not_in_constant_initialization : elisionPermittedIn .constantInitialization = false := rfl
@[simp] theorem elision_in_other_context : elisionPermittedIn .other = true := rfl

/-- Full permission: an elidable case with a suitable object in a context that
is not constant. -/
def elisionAllowed (e : ElisionCase) (k : ObjectKind) (ctx : EvaluationContext) : Bool :=
  copyElisionPermitted e k && elisionPermittedIn ctx

theorem elisionAllowed_return_nonconstant :
    elisionAllowed .returnStatement .ordinaryAutomatic .other = true := by decide

theorem elisionAllowed_return_constant :
    elisionAllowed .returnStatement .ordinaryAutomatic .constantExpression = false := by decide

/-- Note: it is possible that copy elision is performed if the same expression
is evaluated in another context. -/
theorem elision_context_dependent (e : ElisionCase) (k : ObjectKind) :
    elisionAllowed e k .constantExpression = false ∧ elisionAllowed e k .other = copyElisionPermitted e k := by
  cases e <;> cases k <;> decide

/-! ## Examples ([class.copy.elision]/2–4) -/

/-- The class `Thing` of the examples: default constructor, destructor, and
a copy or move constructor. -/
structure Thing where
  /-- Whether `Thing` has a copy constructor `Thing(const Thing&)`. -/
  hasCopy : Bool
  /-- Whether `Thing` has a move constructor `Thing(Thing&&)`. -/
  hasMove : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [class.copy.elision]/2: `Thing f() { Thing t; return t; }` — the elision
criterion can eliminate the copying of `t` (with automatic storage duration)
into the result object of the function call. -/
def example_f_elidable (t : Thing) : Bool := copyElisionPermitted .returnStatement .ordinaryAutomatic

@[simp] theorem example_f_elided (t : Thing) : example_f_elidable t = true := rfl

/-- If elision is performed, `t` is treated as directly initializing the
non-local object `t2` (`Thing t2 = f();`), whose destruction occurs at program
exit; the destructor of `t` is not executed separately. -/
theorem example_f_destruction (exitTime : Nat) :
    destructionTime false exitTime exitTime = exitTime := by simp

/-- [class.copy.elision]/3: adding a move constructor to `Thing` has the same
effect; the move construction from the object with automatic storage duration
to `t2` is elided. -/
theorem example_f_move (t : Thing) : example_f_elidable { t with hasMove := true } = true := rfl


/-- [class.copy.elision]/4: in `try { g(x); } catch (...) { if (...) throw x;
throw y; }` the operand `y` belongs to a scope not containing the try-block
(move can be elided), while `x` is a function parameter (cannot be elided). -/
def example_throw_y : Bool := throwElisionPermitted ⟨.ordinaryAutomatic, false⟩
def example_throw_x : Bool := throwElisionPermitted ⟨.parameter, false⟩

@[simp] theorem example_throw_y_elided : example_throw_y = true := rfl
@[simp] theorem example_throw_x_not_elided : example_throw_x = false := rfl

end CppStd.Classes.Part03
