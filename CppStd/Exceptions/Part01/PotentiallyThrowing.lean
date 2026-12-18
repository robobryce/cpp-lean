import CppStd.Core
import CppStd.Exceptions.Part01.Types

/-!
# [except.spec]/7: potentially-evaluated expressions and potentially-throwing expressions
-/

namespace CppStd.Exceptions.Part01

/-! ## Potentially-evaluated expressions -/

/- An expression list (mutual with `Expr` so that structural recursion and
the induction principle are available). -/
mutual
  /-- An expression, abstractly: enough structure to say which subexpressions
  are potentially evaluated and which of them are potentially-throwing. -/
  inductive Expr where
    /-- An id-expression, literal, `this`, or any leaf expression. -/
    | leaf (name : String)
    /-- A function call with the called function and its arguments. -/
    | call (fn : String) (args : ExprList)
    /-- A `glvalue` expression ([basic.lval]) naming a function of function type. -/
    | glvalueFn (name : String)
    /-- A `throw-expression` ([except.throw]). -/
    | throw (operand : Expr)
    /-- A `new-expression` ([expr.new]): allocation function and initialization
    (a leaf expression when there is no initializer). -/
    | new (alloc : String) (init : Expr)
    /-- A `delete-expression` ([expr.delete]): deallocation function and the
    destruction of the object (a leaf when the object is not of class type). -/
    | delete (dealloc : String) (dtor : Expr)
    /-- A coroutine call and the promise type's `unhandled_exception` ([expr.await]). -/
    | coroutine (name : String) (unhandled : Expr)
    /-- A compound-expression, statement, iteration-statement or try-block. -/
    | compound (args : ExprList)
    /-- An operand of `sizeof` ([expr.sizeof]), `typeid` ([expr.typeid]) or the
    `noexcept` operator ([expr.unary.noexcept]), or a manifestly constant-evaluated
    operand ([expr.const]): it is not potentially evaluated. -/
    | uneval (operand : Expr)
    deriving Repr, Inhabited, DecidableEq

  /-- A list of expressions. -/
  inductive ExprList where
    | nil
    | cons (head : Expr) (tail : ExprList)
    deriving Repr, Inhabited, DecidableEq
end

/-- [except.spec]/7: an expression `e` is potentially-evaluated unless it is
a subexpression of an operand of a `sizeof` or `typeid` operator, a `noexcept`
operand, or a manifestly constant-evaluated operand. -/
def Expr.potentiallyEvaluated : Expr → Bool
  | leaf _ => true
  | call _ _ => true
  | glvalueFn _ => true
  | throw _ => true
  | new _ _ => true
  | delete _ _ => true
  | coroutine _ _ => true
  | compound _ => true
  | uneval _ => false

/-- An operand of `sizeof`, `typeid`, `noexcept`, or a manifestly constant-evaluated
operand is not potentially evaluated. -/
theorem potentiallyEvaluated_uneval (e : Expr) : (Expr.uneval e).potentiallyEvaluated = false := rfl

/-! ## Potentially-throwing expressions -/

/-- The exception specifications of the functions named by an expression, as
seen from a full-expression ([intro.execution]/7). -/
structure EvalContext where
  /-- Whether the function `f` has a potentially-throwing exception
  specification, i.e. its type does not have a non-throwing exception
  specification ([except.spec]/1). -/
  fnThrows : String → Bool

instance : Inhabited EvalContext where
  default := ⟨fun _ => false⟩

/-- The exception specification of the named function. -/
def EvalContext.spec (ctx : EvalContext) (f : String) : ExceptionSpec :=
  ExceptionSpec.ofBool (!ctx.fnThrows f)

/-- Convert an expression list to a list. -/
def ExprList.toList : ExprList → List Expr
  | nil => []
  | cons a as => a :: as.toList

instance : Membership Expr ExprList where
  mem l a := a ∈ l.toList

theorem ExprList.mem_toList (a : Expr) (l : ExprList) : a ∈ l ↔ a ∈ l.toList := Iff.rfl

theorem ExprList.mem_cons {a b : Expr} {l : ExprList} :
    a ∈ ExprList.cons b l ↔ a = b ∨ a ∈ l := by
  simp only [ExprList.mem_toList, ExprList.toList, List.mem_cons]

theorem ExprList.not_mem_nil (a : Expr) : a ∈ ExprList.nil ↔ False := by
  simp only [ExprList.mem_toList, ExprList.toList, List.not_mem_nil]

/- [except.spec]/7: an expression `e` is potentially-throwing if it is
- a potentially-evaluated call to a potentially-throwing function, or
- a potentially-evaluated `throw-expression`, or
- a `glvalue` expression whose type is a function type that does not have a
  non-throwing exception specification, or
- a potentially-evaluated call to a function with a type that does not have a
  non-throwing exception specification, or
- a potentially-evaluated `new-expression` whose allocation function has a
  non-throwing exception specification, unless the `new-expression`'s
  initialization is potentially-throwing, or
- a potentially-evaluated `delete-expression` whose deallocation function has
  a non-throwing exception specification, unless the `delete-expression`'s
  destruction is potentially-throwing, or
- a potentially-evaluated coroutine call whose promise type's
  `unhandled_exception` ([expr.await]) is potentially-throwing, or
- any of the immediate subexpressions of a potentially-evaluated
  compound-expression, statement, iteration-statement or try-block. -/
mutual
  /-- Potentially-throwing expressions ([except.spec]/7). -/
  def isPotentiallyThrowing (ctx : EvalContext) : Expr → Bool
    | Expr.leaf _ => false
    | Expr.call fn args => ctx.fnThrows fn || anyPotentiallyThrowing ctx args
    | Expr.glvalueFn name => ctx.fnThrows name
    | Expr.throw _ => true
    | Expr.new alloc init => ctx.fnThrows alloc || isPotentiallyThrowing ctx init
    | Expr.delete dealloc dtor => ctx.fnThrows dealloc || isPotentiallyThrowing ctx dtor
    | Expr.coroutine _ unhandled => isPotentiallyThrowing ctx unhandled
    | Expr.compound args => anyPotentiallyThrowing ctx args
    | Expr.uneval _ => false

  /-- Whether some expression of a list is potentially-throwing. -/
  def anyPotentiallyThrowing (ctx : EvalContext) : ExprList → Bool
    | ExprList.nil => false
    | ExprList.cons a as => isPotentiallyThrowing ctx a || anyPotentiallyThrowing ctx as
end

theorem anyPotentiallyThrowing_iff (ctx : EvalContext) (l : ExprList) :
    anyPotentiallyThrowing ctx l = true ↔ ∃ a ∈ l, isPotentiallyThrowing ctx a = true := by
  induction l using ExprList.rec (motive_1 := fun _ => True) with
  | leaf _ => trivial
  | call _ _ _ => trivial
  | glvalueFn _ => trivial
  | throw _ _ => trivial
  | new _ _ _ => trivial
  | delete _ _ _ => trivial
  | coroutine _ _ _ => trivial
  | compound _ _ => trivial
  | uneval _ _ => trivial
  | nil => simp [anyPotentiallyThrowing, ExprList.not_mem_nil]
  | cons a as _ ih =>
      simp only [ExprList.mem_cons, anyPotentiallyThrowing, Bool.or_eq_true, ih]
      constructor
      · rintro (h | ⟨b, hb, hpt⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨b, Or.inr hb, hpt⟩
      · rintro ⟨b, hb, hpt⟩
        rcases hb with rfl | hb'
        · exact Or.inl hpt
        · exact Or.inr ⟨b, hb', hpt⟩

/-- A `throw-expression` is potentially-throwing whatever its operand. -/
theorem isPotentiallyThrowing_throw (ctx : EvalContext) (e : Expr) :
    isPotentiallyThrowing ctx (Expr.throw e) = true := by simp [isPotentiallyThrowing]

/-- Operands that are not potentially evaluated are never potentially-throwing. -/
theorem isPotentiallyThrowing_uneval (ctx : EvalContext) (e : Expr) :
    isPotentiallyThrowing ctx (Expr.uneval e) = false := by simp [isPotentiallyThrowing]

/-- A call is potentially-throwing iff the function or some argument is. -/
theorem isPotentiallyThrowing_call (ctx : EvalContext) (fn : String) (args : ExprList) :
    isPotentiallyThrowing ctx (Expr.call fn args) =
      (ctx.fnThrows fn || anyPotentiallyThrowing ctx args) := by simp [isPotentiallyThrowing]

/-- A `new-expression` is potentially-throwing iff its allocation function
or its initialization is. -/
theorem isPotentiallyThrowing_new (ctx : EvalContext) (alloc : String) (init : Expr) :
    isPotentiallyThrowing ctx (Expr.new alloc init) =
      (ctx.fnThrows alloc || isPotentiallyThrowing ctx init) := by simp [isPotentiallyThrowing]

/-- A `delete-expression` is potentially-throwing iff its deallocation
function or the destruction is. -/
theorem isPotentiallyThrowing_delete (ctx : EvalContext) (dealloc : String) (dtor : Expr) :
    isPotentiallyThrowing ctx (Expr.delete dealloc dtor) =
      (ctx.fnThrows dealloc || isPotentiallyThrowing ctx dtor) := by simp [isPotentiallyThrowing]

/-- A compound-expression, statement, iteration-statement or try-block is
potentially-throwing iff one of its immediate subexpressions is. -/
theorem isPotentiallyThrowing_compound (ctx : EvalContext) (args : ExprList) :
    isPotentiallyThrowing ctx (Expr.compound args) = anyPotentiallyThrowing ctx args := by
  simp [isPotentiallyThrowing]

/-- A potentially-throwing immediate subexpression makes the compound
expression potentially-throwing. -/
theorem isPotentiallyThrowing_compound_of_mem (ctx : EvalContext) {args : ExprList} {a : Expr}
    (h : a ∈ args) (ha : isPotentiallyThrowing ctx a = true) :
    isPotentiallyThrowing ctx (Expr.compound args) = true := by
  rw [isPotentiallyThrowing_compound, anyPotentiallyThrowing_iff]
  exact ⟨a, h, ha⟩

/-- A leaf is never potentially-throwing. -/
theorem isPotentiallyThrowing_leaf (ctx : EvalContext) (name : String) :
    isPotentiallyThrowing ctx (Expr.leaf name) = false := by simp [isPotentiallyThrowing]

/-- `sizeof`, `typeid` and `noexcept` operands are not potentially evaluated,
hence calls inside them are not potentially-throwing. -/
example (ctx : EvalContext) : isPotentiallyThrowing ctx (Expr.uneval (Expr.call "A" ExprList.nil)) = false := by
  simp [isPotentiallyThrowing]

/-- A full-expression ([intro.execution]/7): a potentially-evaluated expression. -/
structure FullExpression (ctx : EvalContext) where
  /-- The expression. -/
  expr : Expr
  /-- It is potentially evaluated. -/
  potentiallyEvaluated : expr.potentiallyEvaluated = true

/-- Whether a full-expression is potentially-throwing ([except.spec]/7). -/
def FullExpression.throws (ctx : EvalContext) (fe : FullExpression ctx) : Bool :=
  isPotentiallyThrowing ctx fe.expr

instance (ctx : EvalContext) : Inhabited (FullExpression ctx) where
  default := ⟨Expr.leaf "x", rfl⟩

/-- IsPotentiallyThrowing is monotone in the context: making more functions
potentially-throwing cannot make an expression non-throwing. -/
theorem isPotentiallyThrowing_mono (ctx ctx' : EvalContext)
    (h : ∀ f, ctx.fnThrows f = true → ctx'.fnThrows f = true) (e : Expr) :
    isPotentiallyThrowing ctx e = true → isPotentiallyThrowing ctx' e = true := by
  induction e using Expr.rec (motive_2 := fun l => anyPotentiallyThrowing ctx l = true →
      anyPotentiallyThrowing ctx' l = true) with
  | leaf _ => simp [isPotentiallyThrowing]
  | call fn args ih =>
      simp only [isPotentiallyThrowing, Bool.or_eq_true] at *
      rintro (h' | hpt)
      · exact Or.inl (h fn h')
      · exact Or.inr (ih hpt)
  | glvalueFn name =>
      intro h'
      exact h name (by simpa only [isPotentiallyThrowing] using h')
  | throw _ => intro _; simp [isPotentiallyThrowing]
  | new alloc init ih =>
      simp only [isPotentiallyThrowing, Bool.or_eq_true] at *
      rintro (h' | hpt)
      · exact Or.inl (h alloc h')
      · exact Or.inr (ih hpt)
  | delete dealloc dtor ih =>
      simp only [isPotentiallyThrowing, Bool.or_eq_true] at *
      rintro (h' | hpt)
      · exact Or.inl (h dealloc h')
      · exact Or.inr (ih hpt)
  | coroutine _ u ih => simpa only [isPotentiallyThrowing] using ih
  | compound args ih => exact ih
  | uneval _ => simp [isPotentiallyThrowing]
  | nil => rename_i hn; simp [anyPotentiallyThrowing] at hn
  | cons a as iha ihs =>
      rename_i hc
      simp only [anyPotentiallyThrowing, Bool.or_eq_true] at hc ⊢
      rcases hc with hc | hc
      · exact Or.inl (iha hc)
      · exact Or.inr (ihs hc)

end CppStd.Exceptions.Part01
