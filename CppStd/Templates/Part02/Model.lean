import CppStd.Core
import CppStd.Grammar

/-!
# Shared vocabulary for unit `templates-02` ([temp.type] … [temp.concept])

Everything the subclauses of this unit talk about: expressions that mention
template parameters (needed for "equivalent" and "functionally equivalent"),
constraint expressions and their subsumption, the pattern language in which
template arguments and function parameter types of partial specializations and
function templates are written, deduction of patterns, template parameters,
template heads, template arguments and `template-id`s.
-/

namespace CppStd.Templates.Part02

/-! ## Equality of types -/

/- The mutual (nested) inductives `CppType`/`QualType` of `CppStd.Core`
derive no `DecidableEq`; `decEqQualType` gives it by structural recursion. -/
mutual
  def decEqCppType : (a b : CppType) → Decidable (a = b)
    | .fundamental a, .fundamental b =>
        if h : a = b then isTrue (congrArg _ h) else isFalse (fun e => h (by injection e))
    | .pointer a, .pointer b =>
        match decEqQualType a b with
        | isTrue h => isTrue (congrArg _ h)
        | isFalse h => isFalse (fun e => h (by injection e))
    | .reference k a, .reference k' b =>
        if h : k = k' then
          match decEqQualType a b with
          | isTrue h2 => isTrue (by simp [h, h2])
          | isFalse h2 => isFalse (fun e => h2 (by injection e))
        else isFalse (fun e => h (by injection e))
    | .array a n, .array b n' =>
        if h : n = n' then
          match decEqQualType a b with
          | isTrue h2 => isTrue (by simp [h, h2])
          | isFalse h2 => isFalse (fun e => h2 (by injection e))
        else isFalse (fun e => h (by injection e))
    | .function r ps v c q n, .function r' ps' v' c' q' n' =>
        match decEqQualType r r', decEqQualList ps ps', decEq v v', decEq c c', decEq q q', decEq n n' with
        | isTrue h1, isTrue h2, isTrue h3, isTrue h4, isTrue h5, isTrue h6 => isTrue (by simp [h1, h2, h3, h4, h5, h6])
        | isFalse h, _, _, _, _, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h, _, _, _, _ => isFalse (fun e => h (by injection e))
        | _, _, isFalse h, _, _, _ => isFalse (fun e => h (by injection e))
        | _, _, _, isFalse h, _, _ => isFalse (fun e => h (by injection e))
        | _, _, _, _, isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, _, _, _, _, isFalse h => isFalse (fun e => h (by injection e))
    | .class_ i, .class_ j => if h : i = j then isTrue (congrArg _ h) else isFalse (fun e => h (by injection e))
    | .enum i, .enum j => if h : i = j then isTrue (congrArg _ h) else isFalse (fun e => h (by injection e))
    | .memberPointer c m, .memberPointer c' m' =>
        if h : c = c' then
          match decEqQualType m m' with
          | isTrue h2 => isTrue (by simp [h, h2])
          | isFalse h2 => isFalse (fun e => h2 (by injection e))
        else isFalse (fun e => h (by injection e))
    | .fundamental _ , .pointer _ => isFalse (fun e => by injection e)
    | .pointer _ , .fundamental _ => isFalse (fun e => by injection e)
    | .fundamental _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .fundamental _ => isFalse (fun e => by injection e)
    | .fundamental _ , .array _ _ => isFalse (fun e => by injection e)
    | .array _ _ , .fundamental _ => isFalse (fun e => by injection e)
    | .fundamental _ , .function _ _ _ _ _ _ => isFalse (fun e => by injection e)
    | .function _ _ _ _ _ _ , .fundamental _ => isFalse (fun e => by injection e)
    | .fundamental _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .fundamental _ => isFalse (fun e => by injection e)
    | .fundamental _ , .enum _ => isFalse (fun e => by injection e)
    | .enum _ , .fundamental _ => isFalse (fun e => by injection e)
    | .fundamental _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .fundamental _ => isFalse (fun e => by injection e)
    | .pointer _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .pointer _ => isFalse (fun e => by injection e)
    | .pointer _ , .array _ _ => isFalse (fun e => by injection e)
    | .array _ _ , .pointer _ => isFalse (fun e => by injection e)
    | .pointer _ , .function _ _ _ _ _ _ => isFalse (fun e => by injection e)
    | .function _ _ _ _ _ _ , .pointer _ => isFalse (fun e => by injection e)
    | .pointer _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .pointer _ => isFalse (fun e => by injection e)
    | .pointer _ , .enum _ => isFalse (fun e => by injection e)
    | .enum _ , .pointer _ => isFalse (fun e => by injection e)
    | .pointer _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .pointer _ => isFalse (fun e => by injection e)
    | .reference _ _ , .array _ _ => isFalse (fun e => by injection e)
    | .array _ _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .function _ _ _ _ _ _ => isFalse (fun e => by injection e)
    | .function _ _ _ _ _ _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .enum _ => isFalse (fun e => by injection e)
    | .enum _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .reference _ _ => isFalse (fun e => by injection e)
    | .array _ _ , .function _ _ _ _ _ _ => isFalse (fun e => by injection e)
    | .function _ _ _ _ _ _ , .array _ _ => isFalse (fun e => by injection e)
    | .array _ _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .array _ _ => isFalse (fun e => by injection e)
    | .array _ _ , .enum _ => isFalse (fun e => by injection e)
    | .enum _ , .array _ _ => isFalse (fun e => by injection e)
    | .array _ _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .array _ _ => isFalse (fun e => by injection e)
    | .function _ _ _ _ _ _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .function _ _ _ _ _ _ => isFalse (fun e => by injection e)
    | .function _ _ _ _ _ _ , .enum _ => isFalse (fun e => by injection e)
    | .enum _ , .function _ _ _ _ _ _ => isFalse (fun e => by injection e)
    | .function _ _ _ _ _ _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .function _ _ _ _ _ _ => isFalse (fun e => by injection e)
    | .class_ _ , .enum _ => isFalse (fun e => by injection e)
    | .enum _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .class_ _ => isFalse (fun e => by injection e)
    | .enum _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .enum _ => isFalse (fun e => by injection e)

  /-- `DecidableEq QualType` by structural recursion. -/
  def decEqQualType (a b : QualType) : Decidable (a = b) :=
    match a, b with
    | ⟨c, t⟩, ⟨c', t'⟩ =>
        match decEq c c', decEqCppType t t' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h => isFalse (fun e => h (by injection e))

  /-- Decidable equality of type lists. -/
  def decEqQualList : (as bs : List QualType) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
        match decEqQualType a b, decEqQualList as bs with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h => isFalse (fun e => h (by injection e))
    | [], _ :: _ => isFalse (fun e => by injection e)
    | _ :: _, [] => isFalse (fun e => by injection e)
end

instance : DecidableEq CppType := decEqCppType
instance : DecidableEq QualType := decEqQualType

/-! ## Expressions involving template parameters -/

/-- A constant expression that may reference template parameters. Template
parameters are referenced by their position (de Bruijn index), so two
expressions that differ only in the *tokens* naming template parameters are
literally the same `Expr` ([temp.over.link]/6: "the tokens used to name the
template parameters may differ"). -/
inductive Expr where
  /-- An integer literal. -/
  | intLit (n : Int)
  /-- The i-th template parameter (a constant template parameter). -/
  | param (i : Nat)
  /-- `a + b`. -/
  | add (a b : Expr)
  /-- `a - b`. -/
  | sub (a b : Expr)
  /-- `a * b`. -/
  | mul (a b : Expr)
  /-- A call of a function named `f`. -/
  | call (f : String) (args : List Expr)
  /-- A `lambda-expression`; each is a distinct closure ([expr.prim.lambda]). -/
  | lambda (id : Nat)
  deriving Inhabited

/- `DecidableEq Expr` by structural recursion (nested inductives cannot
derive it). -/
mutual
  def decEqExpr : (a b : Expr) → Decidable (a = b)
    | Expr.intLit a, .intLit b => if h : a = b then isTrue (congrArg _ h) else isFalse (fun e => h (by injection e))
    | Expr.param i, .param j => if h : i = j then isTrue (congrArg _ h) else isFalse (fun e => h (by injection e))
    | Expr.add a b, .add a' b' =>
        match decEqExpr a a', decEqExpr b b' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h => isFalse (fun e => h (by injection e))
    | Expr.sub a b, Expr.sub a' b' =>
        match decEqExpr a a', decEqExpr b b' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h => isFalse (fun e => h (by injection e))
    | Expr.mul a b, Expr.mul a' b' =>
        match decEqExpr a a', decEqExpr b b' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h => isFalse (fun e => h (by injection e))
    | Expr.call f as, Expr.call g bs =>
        match decEq f g, decEqExprList as bs with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h => isFalse (fun e => h (by injection e))
    | Expr.lambda i, .lambda j => if h : i = j then isTrue (congrArg _ h) else isFalse (fun e => h (by injection e))
    | Expr.intLit _ , Expr.param _ => isFalse (fun e => by injection e)
    | Expr.param _ , Expr.intLit _ => isFalse (fun e => by injection e)
    | Expr.intLit _ , Expr.add _ _ => isFalse (fun e => by injection e)
    | Expr.add _ _ , Expr.intLit _ => isFalse (fun e => by injection e)
    | Expr.intLit _ , Expr.sub _ _ => isFalse (fun e => by injection e)
    | Expr.sub _ _ , Expr.intLit _ => isFalse (fun e => by injection e)
    | Expr.intLit _ , Expr.mul _ _ => isFalse (fun e => by injection e)
    | Expr.mul _ _ , Expr.intLit _ => isFalse (fun e => by injection e)
    | Expr.intLit _ , Expr.call _ _ => isFalse (fun e => by injection e)
    | Expr.call _ _ , Expr.intLit _ => isFalse (fun e => by injection e)
    | Expr.intLit _ , Expr.lambda _ => isFalse (fun e => by injection e)
    | Expr.lambda _ , Expr.intLit _ => isFalse (fun e => by injection e)
    | Expr.param _ , Expr.add _ _ => isFalse (fun e => by injection e)
    | Expr.add _ _ , Expr.param _ => isFalse (fun e => by injection e)
    | Expr.param _ , Expr.sub _ _ => isFalse (fun e => by injection e)
    | Expr.sub _ _ , Expr.param _ => isFalse (fun e => by injection e)
    | Expr.param _ , Expr.mul _ _ => isFalse (fun e => by injection e)
    | Expr.mul _ _ , Expr.param _ => isFalse (fun e => by injection e)
    | Expr.param _ , Expr.call _ _ => isFalse (fun e => by injection e)
    | Expr.call _ _ , Expr.param _ => isFalse (fun e => by injection e)
    | Expr.param _ , Expr.lambda _ => isFalse (fun e => by injection e)
    | Expr.lambda _ , Expr.param _ => isFalse (fun e => by injection e)
    | Expr.add _ _ , Expr.sub _ _ => isFalse (fun e => by injection e)
    | Expr.sub _ _ , Expr.add _ _ => isFalse (fun e => by injection e)
    | Expr.add _ _ , Expr.mul _ _ => isFalse (fun e => by injection e)
    | Expr.mul _ _ , Expr.add _ _ => isFalse (fun e => by injection e)
    | Expr.add _ _ , Expr.call _ _ => isFalse (fun e => by injection e)
    | Expr.call _ _ , Expr.add _ _ => isFalse (fun e => by injection e)
    | Expr.add _ _ , Expr.lambda _ => isFalse (fun e => by injection e)
    | Expr.lambda _ , Expr.add _ _ => isFalse (fun e => by injection e)
    | Expr.sub _ _ , Expr.mul _ _ => isFalse (fun e => by injection e)
    | Expr.mul _ _ , Expr.sub _ _ => isFalse (fun e => by injection e)
    | Expr.sub _ _ , Expr.call _ _ => isFalse (fun e => by injection e)
    | Expr.call _ _ , Expr.sub _ _ => isFalse (fun e => by injection e)
    | Expr.sub _ _ , Expr.lambda _ => isFalse (fun e => by injection e)
    | Expr.lambda _ , Expr.sub _ _ => isFalse (fun e => by injection e)
    | Expr.mul _ _ , Expr.call _ _ => isFalse (fun e => by injection e)
    | Expr.call _ _ , Expr.mul _ _ => isFalse (fun e => by injection e)
    | Expr.mul _ _ , Expr.lambda _ => isFalse (fun e => by injection e)
    | Expr.lambda _ , Expr.mul _ _ => isFalse (fun e => by injection e)
    | Expr.call _ _ , Expr.lambda _ => isFalse (fun e => by injection e)
    | Expr.lambda _ , Expr.call _ _ => isFalse (fun e => by injection e)

  def decEqExprList : (as bs : List Expr) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
        match decEqExpr a b, decEqExprList as bs with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h => isFalse (fun e => h (by injection e))
    | [], _ :: _ => isFalse (fun e => by injection e)
    | _ :: _, [] => isFalse (fun e => by injection e)
end

instance : DecidableEq Expr := decEqExpr

namespace Expr

/-- Does the expression contain a `lambda-expression`? -/
def hasLambda : Expr → Bool
  | intLit _ => false
  | param _ => false
  | add a b => a.hasLambda || b.hasLambda
  | sub a b => a.hasLambda || b.hasLambda
  | mul a b => a.hasLambda || b.hasLambda
  | call _ args => args.any hasLambda
  | lambda _ => true

/-- Does the expression's value depend on a template parameter
([temp.dep.constexpr])? -/
def valueDependent : Expr → Bool
  | intLit _ => false
  | param _ => true
  | add a b => a.valueDependent || b.valueDependent
  | sub a b => a.valueDependent || b.valueDependent
  | mul a b => a.valueDependent || b.valueDependent
  | call _ args => args.any valueDependent
  | lambda _ => false

/-- Value of an integral constant expression given the values of the constant
template parameters (`args i`). Calls and lambdas have no integral value; they
evaluate to 0. -/
def eval (args : List Int) : Expr → Int
  | intLit n => n
  | param i => args.getD i 0
  | add a b => eval args a + eval args b
  | sub a b => eval args a - eval args b
  | mul a b => eval args a * eval args b
  | call _ _ => 0
  | lambda _ => 0

theorem Bool.eq_false_of_or (a b : Bool) (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> simp at h ⊢

/-- The value of an expression that does not depend on a template parameter
does not depend on the template arguments ([temp.dep.constexpr]). Induction on
a nested inductive via its recursor, with explicit motives. -/
theorem eval_not_dependent (args args' : List Int) :
    ∀ e : Expr, e.valueDependent = false → eval args e = eval args' e :=
  Expr.rec
    (motive_1 := fun e => e.valueDependent = false → eval args e = eval args' e)
    (motive_2 := fun _ => True)
    (intLit := fun _ _ => rfl)
    (param := fun i h => absurd h (by simp [valueDependent]))
    (add := fun a b iha ihb h => by
        simp only [valueDependent] at h
        obtain ⟨h1, h2⟩ := Bool.eq_false_of_or _ _ h
        simp [eval, iha h1, ihb h2])
    (sub := fun a b iha ihb h => by
        simp only [valueDependent] at h
        obtain ⟨h1, h2⟩ := Bool.eq_false_of_or _ _ h
        simp [eval, iha h1, ihb h2])
    (mul := fun a b iha ihb h => by
        simp only [valueDependent] at h
        obtain ⟨h1, h2⟩ := Bool.eq_false_of_or _ _ h
        simp [eval, iha h1, ihb h2])
    (call := fun _ _ _ _ => rfl)
    (lambda := fun _ _ => rfl)
    (nil := trivial)
    (cons := fun _ _ _ _ => trivial)

/-- [temp.over.link]/6: two expressions involving template parameters are
*equivalent* if two function definitions containing them would satisfy the
one-definition rule, modulo the tokens naming template parameters — which, with
positional parameters, is identity of the expression — except that two
`lambda-expression`s are never equivalent. -/
def equivalent (a b : Expr) : Bool := (decide (a = b)) && !a.hasLambda

@[simp] theorem equivalent_self (a : Expr) (h : a.hasLambda = false) : equivalent a a = true := by
  simp [equivalent, h]

theorem equivalent_eq (a b : Expr) : equivalent a b = true ↔ a = b ∧ a.hasLambda = false := by
  simp [equivalent]

/-- Lambdas make equivalence fail even for identical expressions. -/
example : (equivalent (Expr.lambda 1) (Expr.lambda 1)) = false := by
  simp [equivalent, Expr.hasLambda]

end Expr

/-! ## Pattern language for template arguments and types -/

/- A type written with pattern positions: a template parameter, a concrete
type, or a compound of patterns. Used for template arguments of partial
specializations ([temp.spec.partial]) and function parameter types of
transformed function templates ([temp.func.order]). -/
mutual
  inductive TypePattern where
    /-- The i-th template parameter (a "synthesized" unique type when it is
    the subject of deduction). -/
    | param (i : Nat)
    /-- A concrete type. -/
    | concrete (t : QualType)
    /-- Pointer to `p`. -/
    | ptr (p : TypePattern)
    /-- `const p`. -/
    | const_ (p : TypePattern)
    /-- Lvalue reference to `p`. -/
    | lref (p : TypePattern)
    /-- Rvalue reference to `p`. -/
    | rref (p : TypePattern)
    /-- A class template specialization `name<args>`. -/
    | classSpec (name : String) (args : List ArgPattern)
    deriving Inhabited

  /-- A template argument in a pattern position. -/
  inductive ArgPattern where
    /-- A type argument. -/
    | type (p : TypePattern)
    /-- A constant argument with a given value. -/
    | constInt (n : Int)
    /-- A constant argument equal to the i-th (constant) template parameter. -/
    | constParam (i : Nat)
    /-- The i-th constant template parameter, declared with type `auto`
    followed by `stars` `*`s (a placeholder type, [dcl.spec.auto]). -/
    | autoPtr (i : Nat) (stars : Nat)
    deriving Inhabited
end

/- `DecidableEq` for the mutually inductive pattern language. -/
mutual
  def decEqTypePattern : (a b : TypePattern) → Decidable (a = b)
    | .param i, .param j => if h : i = j then isTrue (congrArg _ h) else isFalse (fun e => h (by injection e))
    | .concrete t, .concrete t' => match decEqQualType t t' with
      | isTrue h => isTrue (congrArg _ h)
      | isFalse h => isFalse (fun e => h (by injection e))
    | .ptr p, .ptr q => match decEqTypePattern p q with
      | isTrue h => isTrue (congrArg _ h)
      | isFalse h => isFalse (fun e => h (by injection e))
    | .const_ p, .const_ q => match decEqTypePattern p q with
      | isTrue h => isTrue (congrArg _ h)
      | isFalse h => isFalse (fun e => h (by injection e))
    | .lref p, .lref q => match decEqTypePattern p q with
      | isTrue h => isTrue (congrArg _ h)
      | isFalse h => isFalse (fun e => h (by injection e))
    | .rref p, .rref q => match decEqTypePattern p q with
      | isTrue h => isTrue (congrArg _ h)
      | isFalse h => isFalse (fun e => h (by injection e))
    | .classSpec n as, .classSpec n' as' =>
        match decEq n n', decEqArgList as as' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h => isFalse (fun e => h (by injection e))
    | .param _ , .concrete _ => isFalse (fun e => by injection e)
    | .concrete _ , .param _ => isFalse (fun e => by injection e)
    | .param _ , .ptr _ => isFalse (fun e => by injection e)
    | .ptr _ , .param _ => isFalse (fun e => by injection e)
    | .param _ , .const_ _ => isFalse (fun e => by injection e)
    | .const_ _ , .param _ => isFalse (fun e => by injection e)
    | .param _ , .lref _ => isFalse (fun e => by injection e)
    | .lref _ , .param _ => isFalse (fun e => by injection e)
    | .param _ , .rref _ => isFalse (fun e => by injection e)
    | .rref _ , .param _ => isFalse (fun e => by injection e)
    | .param _ , .classSpec _ _ => isFalse (fun e => by injection e)
    | .classSpec _ _ , .param _ => isFalse (fun e => by injection e)
    | .concrete _ , .ptr _ => isFalse (fun e => by injection e)
    | .ptr _ , .concrete _ => isFalse (fun e => by injection e)
    | .concrete _ , .const_ _ => isFalse (fun e => by injection e)
    | .const_ _ , .concrete _ => isFalse (fun e => by injection e)
    | .concrete _ , .lref _ => isFalse (fun e => by injection e)
    | .lref _ , .concrete _ => isFalse (fun e => by injection e)
    | .concrete _ , .rref _ => isFalse (fun e => by injection e)
    | .rref _ , .concrete _ => isFalse (fun e => by injection e)
    | .concrete _ , .classSpec _ _ => isFalse (fun e => by injection e)
    | .classSpec _ _ , .concrete _ => isFalse (fun e => by injection e)
    | .ptr _ , .const_ _ => isFalse (fun e => by injection e)
    | .const_ _ , .ptr _ => isFalse (fun e => by injection e)
    | .ptr _ , .lref _ => isFalse (fun e => by injection e)
    | .lref _ , .ptr _ => isFalse (fun e => by injection e)
    | .ptr _ , .rref _ => isFalse (fun e => by injection e)
    | .rref _ , .ptr _ => isFalse (fun e => by injection e)
    | .ptr _ , .classSpec _ _ => isFalse (fun e => by injection e)
    | .classSpec _ _ , .ptr _ => isFalse (fun e => by injection e)
    | .const_ _ , .lref _ => isFalse (fun e => by injection e)
    | .lref _ , .const_ _ => isFalse (fun e => by injection e)
    | .const_ _ , .rref _ => isFalse (fun e => by injection e)
    | .rref _ , .const_ _ => isFalse (fun e => by injection e)
    | .const_ _ , .classSpec _ _ => isFalse (fun e => by injection e)
    | .classSpec _ _ , .const_ _ => isFalse (fun e => by injection e)
    | .lref _ , .rref _ => isFalse (fun e => by injection e)
    | .rref _ , .lref _ => isFalse (fun e => by injection e)
    | .lref _ , .classSpec _ _ => isFalse (fun e => by injection e)
    | .classSpec _ _ , .lref _ => isFalse (fun e => by injection e)
    | .rref _ , .classSpec _ _ => isFalse (fun e => by injection e)
    | .classSpec _ _ , .rref _ => isFalse (fun e => by injection e)


  def decEqArgPattern : (a b : ArgPattern) → Decidable (a = b)
    | .type p, .type q => match decEqTypePattern p q with
      | isTrue h => isTrue (congrArg _ h)
      | isFalse h => isFalse (fun e => h (by injection e))
    | .constInt n, .constInt n' => if h : n = n' then isTrue (congrArg _ h) else isFalse (fun e => h (by injection e))
    | .constParam i, .constParam j => if h : i = j then isTrue (congrArg _ h) else isFalse (fun e => h (by injection e))
    | .autoPtr i k, .autoPtr j k' =>
        match decEq i j, decEq k k' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h => isFalse (fun e => h (by injection e))
    | .type _ , .constInt _ => isFalse (fun e => by injection e)
    | .constInt _ , .type _ => isFalse (fun e => by injection e)
    | .type _ , .constParam _ => isFalse (fun e => by injection e)
    | .constParam _ , .type _ => isFalse (fun e => by injection e)
    | .type _ , .autoPtr _ _ => isFalse (fun e => by injection e)
    | .autoPtr _ _ , .type _ => isFalse (fun e => by injection e)
    | .constInt _ , .constParam _ => isFalse (fun e => by injection e)
    | .constParam _ , .constInt _ => isFalse (fun e => by injection e)
    | .constInt _ , .autoPtr _ _ => isFalse (fun e => by injection e)
    | .autoPtr _ _ , .constInt _ => isFalse (fun e => by injection e)
    | .constParam _ , .autoPtr _ _ => isFalse (fun e => by injection e)
    | .autoPtr _ _ , .constParam _ => isFalse (fun e => by injection e)


  def decEqArgList : (as bs : List ArgPattern) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
        match decEqArgPattern a b, decEqArgList as bs with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h => isFalse (fun e => h (by injection e))
    | [], _ :: _ => isFalse (fun e => by injection e)
    | _ :: _, [] => isFalse (fun e => by injection e)
end

instance : DecidableEq TypePattern := decEqTypePattern
instance : DecidableEq ArgPattern := decEqArgPattern

/-- Deduction bindings: template parameter index → deduced argument. -/
abbrev Bindings := List (Nat × ArgPattern)

/-- Add a binding; a parameter must not be bound twice to different arguments
([temp.deduct.type]). -/
def Bindings.add (b : Bindings) (i : Nat) (v : ArgPattern) : Option Bindings :=
  match b.lookup i with
  | some w => if w = v then some b else none
  | none => some ((i, v) :: b)

mutual
  /-- [temp.deduct], specialized to the pattern language: deduce `pat` from
  `act`. A pattern parameter binds; compound patterns must match structurally. -/
  def deduceType (b : Bindings) (pat act : TypePattern) : Option Bindings :=
    match pat, act with
    | .param i, _ => b.add i (ArgPattern.type act)
    | .concrete t, .concrete t' => if t = t' then some b else none
    | .ptr p, .ptr a => deduceType b p a
    | .const_ p, .const_ a => deduceType b p a
    | .lref p, .lref a => deduceType b p a
    | .rref p, .rref a => deduceType b p a
    | .classSpec n as, .classSpec n' as' =>
        if n = n' then deduceArgs b as as' else none
    | _, _ => none

  /-- Deduce a list of patterns from a list of arguments of the same length. -/
  def deduceArgs (b : Bindings) (pats acts : List ArgPattern) : Option Bindings :=
    match pats, acts with
    | [], [] => some b
    | p :: ps, a :: as =>
        match deduceArg b p a with
        | some b' => deduceArgs b' ps as
        | none => none
    | _, _ => none

  /-- Deduce one template argument pattern. -/
  def deduceArg (b : Bindings) (pat act : ArgPattern) : Option Bindings :=
    match pat, act with
    | .type p, .type a => deduceType b p a
    | .constInt n, .constInt n' => if n = n' then some b else none
    | .constParam i, _ => b.add i act
    | .autoPtr i k, .autoPtr _j k' => if k ≤ k' then b.add i act else none
    | _, _ => none
end

mutual
  /-- Parameters occurring in deducible positions of a type pattern. -/
  def TypePattern.deducibleParams : TypePattern → List Nat
    | .param i => [i]
    | .concrete _ => []
    | .ptr p | .const_ p | .lref p | .rref p => p.deducibleParams
    | .classSpec _ as => as.flatMap ArgPattern.deducibleParams
    termination_by t => sizeOf t

  /-- Parameters occurring in deducible positions of an argument pattern. -/
  def ArgPattern.deducibleParams : ArgPattern → List Nat
    | .type p => p.deducibleParams
    | .constParam i | .autoPtr i _ => [i]
    | .constInt _ => []
    termination_by t => sizeOf t
end

/-- The template parameters that occur in a deducible position of the
argument list, i.e. that can be deduced from an arbitrary actual argument list
([temp.spec.partial.match]/3). -/
def deducible (pats : List ArgPattern) : List Nat := pats.flatMap ArgPattern.deducibleParams

/-! ## Constraint expressions -/

/-- A `constraint-expression` ([temp.constr.decl]): concept-ids combined with
`&&` and `||`. An atom is a concept-id (or a `requires`-expression) applied to
a written argument. -/
inductive Constraint where
  /-- An atom, e.g. `C<T>`. -/
  | atom (concept : String) (arg : String)
  /-- `true`. -/
  | tt
  /-- `false`. -/
  | ff
  /-- `a && b`. -/
  | and_ (a b : Constraint)
  /-- `a || b`. -/
  | or_ (a b : Constraint)
  deriving Repr, DecidableEq, Inhabited

theorem List.exists_not_of_all_false {α : Type} (p : α → Bool) : ∀ {l : List α}, l.all p = false → ∃ x, x ∈ l ∧ p x = false
  | [], h => absurd h (by simp)
  | a :: as, h => by
      rw [List.all_cons] at h
      cases hpa : p a with
      | false => exact ⟨a, List.mem_cons_self .., hpa⟩
      | true =>
          rw [hpa] at h
          simp only [Bool.true_and] at h
          obtain ⟨x, hx, hpx⟩ := exists_not_of_all_false p h
          exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

theorem List.not_mem_of_any_false {α : Type} (p : α → Bool) : ∀ {l : List α}, l.any p = false → ∀ {x : α}, x ∈ l → p x = false
  | [], _, _, hx => absurd hx (by simp)
  | a :: as, h, x, hx => by
      rw [List.any_cons] at h
      cases hpa : p a with
      | true => rw [hpa] at h; simp at h
      | false =>
          cases hx with
          | head => exact hpa
          | tail _ hx => exact not_mem_of_any_false p (by rw [hpa] at h; simpa using h) hx

namespace Constraint

/-- Disjunctive normal form: a disjunction of conjunctions (lists) of atoms. -/
def dnf : Constraint → List (List String)
  | atom c a => [[c ++ "<" ++ a ++ ">"]]
  | tt => [[]]
  | ff => []
  | or_ a b => dnf a ++ dnf b
  | and_ a b => (dnf a).flatMap fun pa => (dnf b).map (pa ++ ·)

/-- Conjunctive normal form: a conjunction of disjunctions (lists) of atoms. -/
def cnf : Constraint → List (List String)
  | atom c a => [[c ++ "<" ++ a ++ ">"]]
  | tt => []
  | ff => [[]]
  | and_ a b => cnf a ++ cnf b
  | or_ a b => (cnf a).flatMap fun qa => (cnf b).map (qa ++ ·)

/-- [temp.constr.order]: `a` *subsumes* `b` if for every conjunctive clause
`pa` of the disjunctive normal form of `a` and every disjunctive clause `qb`
of the conjunctive normal form of `b`, `pa` subsumes `qb`: some atom of `pa`
is an atom of `qb` (atoms subsume only identical atoms). -/
def subsumes (a b : Constraint) : Bool :=
  (dnf a).all fun pa => (cnf b).all fun qb => pa.any (· ∈ qb)

/-- Evaluate a constraint given which atoms hold. -/
def evalC (sat : String → Bool) : Constraint → Bool
  | atom c a => sat (c ++ "<" ++ a ++ ">")
  | tt => true
  | ff => false
  | and_ a b => evalC sat a && evalC sat b
  | or_ a b => evalC sat a || evalC sat b

/-- Is the constraint satisfied when exactly the atoms for which `sat` holds
are satisfied? -/
def satisfies (sat : String → Bool) (c : Constraint) : Bool := evalC sat c

/-- A constraint holds iff some conjunctive clause of its disjunctive normal
form consists entirely of satisfied atoms. -/
theorem evalC_dnf (sat : String → Bool) (c : Constraint) :
    evalC sat c = true ↔ (dnf c).any (fun pa => pa.all sat) = true := by
  induction c with
  | atom s a =>
      simp only [evalC, dnf, List.any_eq_true, List.mem_singleton, List.all_eq_true]
      constructor
      · intro h; exact ⟨[s ++ "<" ++ a ++ ">"], rfl, fun _ hx => by rw [List.mem_singleton.mp hx]; exact h⟩
      · rintro ⟨_, rfl, hall⟩; exact hall _ (by simp)
  | tt => simp [evalC, dnf]
  | ff => simp [evalC, dnf]
  | and_ a b iha ihb =>
      simp only [evalC, dnf, iha, ihb, Bool.and_eq_true, List.any_eq_true, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨⟨pa, hpa, halla⟩, pb, hpb, hallb⟩
        refine ⟨pa ++ pb, ⟨pa, hpa, pb, hpb, rfl⟩, ?_⟩
        rw [List.all_append, Bool.and_eq_true]
        exact ⟨halla, hallb⟩
      · rintro ⟨_, ⟨pa, hpa, pb, hpb, rfl⟩, hall⟩
        rw [List.all_append, Bool.and_eq_true] at hall
        exact ⟨⟨pa, hpa, hall.1⟩, pb, hpb, hall.2⟩
  | or_ a b iha ihb =>
      simp only [evalC, dnf, iha, ihb, Bool.or_eq_true, List.any_eq_true, List.any_append]
/-- A constraint holds iff every disjunctive clause of its conjunctive normal
form contains a satisfied atom. -/
theorem evalC_cnf (sat : String → Bool) (c : Constraint) :
    evalC sat c = true ↔ (cnf c).all (fun qb => qb.any sat) = true := by
  induction c with
  | atom s a =>
      simp only [evalC, cnf, List.all_eq_true, List.mem_singleton, List.any_eq_true]
      constructor
      · intro h _ hx
        rw [hx]; exact ⟨_, List.mem_cons_self .., h⟩
      · intro h
        have := h [s ++ "<" ++ a ++ ">"] rfl
        simpa using this
  | tt => simp [evalC, cnf]
  | ff => simp [evalC, cnf]
  | and_ a b iha ihb =>
      simp only [evalC, cnf, iha, ihb, Bool.and_eq_true, List.all_eq_true, List.all_append]
  | or_ a b iha ihb =>
      simp only [evalC, cnf, iha, ihb, Bool.or_eq_true, List.all_eq_true, List.mem_flatMap, List.mem_map]
      constructor
      · rintro (h1 | h2) _ ⟨q1, hq1, q2, hq2, rfl⟩
        · obtain ⟨x, hx, hsat⟩ := List.any_eq_true.mp (h1 q1 hq1)
          rw [List.any_eq_true]
          exact ⟨x, by simp [hx], hsat⟩
        · obtain ⟨x, hx, hsat⟩ := List.any_eq_true.mp (h2 q2 hq2)
          rw [List.any_eq_true]
          exact ⟨x, by simp [hx], hsat⟩
      · intro h
        cases hA : (a.cnf).all (fun q => q.any sat) with
        | true => exact Or.inl (List.all_eq_true.mp hA)
        | false =>
            obtain ⟨q1, hq1, hq1'⟩ := List.exists_not_of_all_false _ hA
            refine Or.inr fun q2 hq2 => ?_
            obtain ⟨x, hx, hsat⟩ := List.any_eq_true.mp (h (q1 ++ q2) ⟨q1, hq1, q2, hq2, rfl⟩)
            have hxq1 : x ∉ q1 := fun hxq1 => absurd (List.not_mem_of_any_false sat hq1' hxq1) (by simpa using hsat)
            rw [List.any_eq_true]
            exact ⟨x, (List.mem_append.mp hx).resolve_left hxq1, hsat⟩
/-- If `a` subsumes `b`, every set of atoms satisfying `a` satisfies `b`. -/
theorem satisfies_of_subsumes (sat : String → Bool) (a b : Constraint)
    (h : a.subsumes b = true) (ha : satisfies sat a = true) : satisfies sat b = true := by
  simp only [satisfies, evalC_dnf, List.any_eq_true] at ha
  obtain ⟨pa, hpa, hsat⟩ := ha
  simp only [satisfies, evalC_cnf, subsumes, List.all_eq_true, List.any_eq_true] at h ⊢
  intro qb hqb
  obtain ⟨x, hx, hxq⟩ := h pa hpa qb hqb
  exact ⟨x, by simpa using hxq, List.all_eq_true.mp hsat x hx⟩

/-- Every conjunctive clause of the DNF of a constraint shares an atom with
every disjunctive clause of its CNF. -/
theorem dnf_cnf_share (c : Constraint) : ∀ pa ∈ c.dnf, ∀ qb ∈ c.cnf, ∃ x, x ∈ pa ∧ x ∈ qb := by
  induction c with
  | atom s a =>
      intro pa hpa qb hqb
      simp only [dnf, cnf, List.mem_singleton] at hpa hqb
      subst hpa
      subst hqb
      exact ⟨_, List.mem_cons_self .., List.mem_cons_self ..⟩
  | tt => intro _ _ qb hqb; simp [cnf] at hqb
  | ff => intro _ hpa; simp [dnf] at hpa
  | and_ a b iha ihb =>
      intro pa hpa qb hqb
      simp only [dnf, cnf, List.mem_flatMap, List.mem_append, List.mem_map] at hpa hqb
      obtain ⟨p1, hp1, p2, hp2, hpe⟩ := hpa
      subst hpe
      rcases hqb with hqb | hqb
      · obtain ⟨x, hx1, hx2⟩ := iha p1 hp1 qb hqb
        exact ⟨x, List.mem_append_left _ hx1, hx2⟩
      · obtain ⟨x, hx1, hx2⟩ := ihb p2 hp2 qb hqb
        exact ⟨x, List.mem_append_right _ hx1, hx2⟩
  | or_ a b iha ihb =>
      intro pa hpa qb hqb
      simp only [dnf, cnf, List.mem_flatMap, List.mem_append, List.mem_map] at hpa hqb
      obtain ⟨q1, hq1, q2, hq2, hpe⟩ := hqb
      subst hpe
      rcases hpa with hpa | hpa
      · obtain ⟨x, hx1, hx2⟩ := iha pa hpa q1 hq1
        exact ⟨x, hx1, List.mem_append_left _ hx2⟩
      · obtain ⟨x, hx1, hx2⟩ := ihb pa hpa q2 hq2
        exact ⟨x, hx1, List.mem_append_right _ hx2⟩

theorem subsumes_refl (a : Constraint) : a.subsumes a = true := by
  simp only [subsumes, List.all_eq_true, List.any_eq_true]
  intro pa hpa qb hqb
  obtain ⟨x, hx1, hx2⟩ := dnf_cnf_share a pa hpa qb hqb
  exact ⟨x, hx1, by simpa using hx2⟩

/-- `x && y` is more constrained than `x` alone. -/
example : (Constraint.and_ (.atom "C" "T") (.atom "r" "T")).subsumes (.atom "C" "T") = true := by
  decide

/-- ... but `x` is not more constrained than `x && y`. -/
example : (Constraint.atom "C" "T").subsumes (.and_ (.atom "C" "T") (.atom "r" "T")) = false := by
  decide

end Constraint

/-! ## Template parameters and template heads -/

/-- A `template-parameter` ([temp.param]). A template template parameter
carries its own parameter list and `requires-clause` directly, which makes the
type (and its decidable equality) nested-recursive. -/
inductive TemplateParam where
  /-- A `type-parameter`, optionally with a `type-constraint`. -/
  | type_ (constraint : Option Constraint) (pack : Bool) (hasDefault : Bool)
  /-- A `parameter-declaration` (constant template parameter) of type `ty`. -/
  | constant (ty : QualType) (pack : Bool) (hasDefault : Bool)
  /-- A `type-tt-parameter`, `variable-tt-parameter` or `concept-tt-parameter`
  whose `template-head` has the parameters `params` and `requires-clause` `req`. -/
  | tt (params : List TemplateParam) (req : Option Expr) (pack : Bool) (hasDefault : Bool)
  deriving Inhabited

/-- A `template-head` (`template<…> requires-clause opt`), [temp.pre]. -/
structure TemplateHead where
  params : List TemplateParam
  /-- The `requires-clause`, if any. -/
  requires : Option Expr := none
  deriving Inhabited

/-- The `template-head` of a template template parameter. -/
def TemplateParam.ttHead : TemplateParam → TemplateHead
  | .tt ps r _ _ => ⟨ps, r⟩
  | _p => ⟨[], none⟩

/- `DecidableEq TemplateParam` by structural recursion. -/
mutual
  def decEqTemplateParam : (a b : TemplateParam) → Decidable (a = b)
    | .type_ c p d, .type_ c' p' d' =>
        match decEq c c', decEq p p', decEq d d' with
        | isTrue h1, isTrue h2, isTrue h3 => isTrue (by simp [h1, h2, h3])
        | isFalse h1, _, _ => isFalse (fun e => h1 (by injection e))
        | _, isFalse h2, _ => isFalse (fun e => h2 (by injection e))
        | _, _, isFalse h3 => isFalse (fun e => h3 (by injection e))
    | .constant t p d, .constant t' p' d' =>
        match decEqQualType t t', decEq p p', decEq d d' with
        | isTrue h1, isTrue h2, isTrue h3 => isTrue (by simp [h1, h2, h3])
        | isFalse h1, _, _ => isFalse (fun e => h1 (by injection e))
        | _, isFalse h2, _ => isFalse (fun e => h2 (by injection e))
        | _, _, isFalse h3 => isFalse (fun e => h3 (by injection e))
    | .tt ps r p d, .tt ps' r' p' d' =>
        match decEqTemplateParamList ps ps', decEq r r', decEq p p', decEq d d' with
        | isTrue h1, isTrue h2, isTrue h3, isTrue h4 => isTrue (by simp [h1, h2, h3, h4])
        | isFalse h1, _, _, _ => isFalse (fun e => h1 (by injection e))
        | _, isFalse h2, _, _ => isFalse (fun e => h2 (by injection e))
        | _, _, isFalse h3, _ => isFalse (fun e => h3 (by injection e))
        | _, _, _, isFalse h4 => isFalse (fun e => h4 (by injection e))
    | .type_ _ _ _ , .constant _ _ _ => isFalse (fun e => by injection e)
    | .constant _ _ _, .type_ _ _ _ => isFalse (fun e => by injection e)
    | .type_ _ _ _ , .tt _ _ _ _ => isFalse (fun e => by injection e)
    | .tt _ _ _ _, .type_ _ _ _ => isFalse (fun e => by injection e)
    | .constant _ _ _ , .tt _ _ _ _ => isFalse (fun e => by injection e)
    | .tt _ _ _ _, .constant _ _ _ => isFalse (fun e => by injection e)


  def decEqTemplateParamList : (as bs : List TemplateParam) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
        match decEqTemplateParam a b, decEqTemplateParamList as bs with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h => isFalse (fun e => h (by injection e))
    | [], _ :: _ => isFalse (fun e => by injection e)
    | _ :: _, [] => isFalse (fun e => by injection e)
end

/-- `DecidableEq TemplateHead`. -/
def decEqTemplateHead (a b : TemplateHead) : Decidable (a = b) :=
  match a, b with
  | ⟨ps, r⟩, ⟨ps', r'⟩ =>
    match decEqTemplateParamList ps ps', decEq r r' with
    | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
    | isFalse h, _ => isFalse (fun e => h (congrArg TemplateHead.params e))
    | _, isFalse h => isFalse (fun e => h (congrArg TemplateHead.requires e))

instance : DecidableEq TemplateParam := decEqTemplateParam
instance : DecidableEq TemplateHead := decEqTemplateHead

namespace TemplateHead

/-- Does the head's `requires-clause` mention a `lambda-expression`? (The
constraint atoms of this model contain no expressions.) -/
def hasLambda : TemplateHead → Bool
  | ⟨_, r⟩ => r.map Expr.hasLambda |>.getD false

/-- [temp.over.link]/7: two `template-head`s are *equivalent* if their
`template-parameter-list`s have the same length, corresponding parameters are
equivalent (same kind, both or neither packs, equal constant types, equivalent
`template-head`s for template template parameters), both carry equivalent
`type-constraint`s if either does, and if either has a `requires-clause` both
do and the `constraint-expression`s are equivalent. With positional
parameters, equivalent expressions are identical expressions, so this is
identity of everything but the `lambda-expression`s, which are never
equivalent. -/
def equivalent (a b : TemplateHead) : Bool := (decide (a = b)) && !a.hasLambda && !b.hasLambda

/-- [temp.over.link]/7: two `template-head`s are *functionally equivalent* if
they accept and are satisfied by the same set of template argument lists. -/
def functionallyEquivalent (accepts : TemplateHead → List TemplateArgument → Bool)
    (a b : TemplateHead) : Prop :=
  ∀ args, accepts a args ↔ accepts b args

end TemplateHead

/-! ## Template arguments and `template-id`s -/

/-- A constant template argument value as far as [temp.type]/2 is concerned:
each constructor carries exactly the data that two values must share to be
template-argument-equivalent. -/
inductive ConstValue where
  /-- Integral type `t`, value `v`. -/
  | integral (t : Fundamental) (v : Int)
  /-- Floating-point type `t`; identical values (same representation). -/
  | floating (t : Fundamental) (bits : Nat)
  /-- `std::nullptr_t`. -/
  | nullptr
  /-- `std::meta::info` comparing equal to `i`. -/
  | metaInfo (i : Nat)
  /-- Enumeration `e`, value `v` (the enumerator's identity is not preserved). -/
  | enum (e : EntityId) (v : Int)
  /-- Pointer to `t` with pointer value `addr` (`none` = null). -/
  | pointer (t : QualType) (addr : Option Nat)
  /-- Pointer to member of `cls`: a member id, or the null member pointer. -/
  | memberPointer (cls : EntityId) (m : Option EntityId)
  /-- Reference to the object or function `obj` of type `t`. -/
  | reference (t : QualType) (obj : EntityId)
  /-- Union value: active member index (none if no active member) and members. -/
  | union (active : Option Nat) (members : List ConstValue)
  /-- A closure type ([expr.prim.lambda.closure]). -/
  | closure
  /-- Class value: direct subobjects and reference members. -/
  | class_ (members : List ConstValue)
  deriving Inhabited

namespace ConstValue

mutual
  /-- Are two lists of subobjects template-argument-equivalent elementwise? -/
  def allEquiv (l₁ l₂ : List ConstValue) : Bool :=
    match l₁, l₂ with
    | [], [] => true
    | a :: as, b :: bs => argEquiv a b && allEquiv as bs
    | _, _ => false

  /-- [temp.type]/2: two values are *template-argument-equivalent* if they are of
  the same type and … (each bullet of the paragraph is one line). -/
  def argEquiv : ConstValue → ConstValue → Bool
    | integral t v, integral t' v' => (t == t') && (v == v')
    | floating t b, floating t' b' => (t == t') && (b == b')
    | nullptr, nullptr => true
    | metaInfo i, metaInfo i' => i == i'
    | enum e v, enum e' v' => (e == e') && (v == v')
    | pointer t a, pointer t' a' => (t == t') && (a == a')
    | memberPointer c m, memberPointer c' m' => (c == c') && (m == m')
    | reference t o, reference t' o' => (t == t') && (o == o')
    | union a ms, union a' ms' => ((a.isNone && a'.isNone) || ((a == a') && allEquiv ms ms'))
    | closure, closure => true
    | class_ ms, class_ ms' => allEquiv ms ms'
    | _, _ => false
end

theorem argEquiv_refl : ∀ v : ConstValue, argEquiv v v = true :=
  ConstValue.rec
    (motive_1 := fun v => argEquiv v v = true)
    (motive_2 := fun l => allEquiv l l = true)
    (integral := fun _ _ => by simp [argEquiv])
    (floating := fun _ _ => by simp [argEquiv])
    (nullptr := by simp [argEquiv])
    (metaInfo := fun _ => by simp [argEquiv])
    (enum := fun _ _ => by simp [argEquiv])
    (pointer := fun _ _ => by simp [argEquiv])
    (memberPointer := fun _ _ => by simp [argEquiv])
    (reference := fun _ _ => by simp [argEquiv])
    (union := fun active members ih => by
      simp only [argEquiv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      cases active with
      | none => simp
      | some a =>
          refine Or.inr ⟨trivial, ?_⟩
          exact ih)
    (closure := by simp [argEquiv])
    (class_ := fun members ih => by simpa [argEquiv] using ih)
    (nil := rfl)
    (cons := fun x xs ihx ihs => by simp [allEquiv, ihx, ihs])

/-- Template-argument-equivalence is reflexive on lists of subobjects. -/
theorem allEquiv_self (l : List ConstValue) : allEquiv l l = true := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [allEquiv, argEquiv_refl, ih]

set_option linter.unusedSimpArgs false in
/-- Template-argument-equivalence is symmetric. (Induction on a nested
inductive via its recursor, with explicit motives; the second motive is the
statement for lists of subobjects.) -/
theorem argEquiv_symm : ∀ (a b : ConstValue), argEquiv a b = true → argEquiv b a = true := by
  intro a
  refine ConstValue.rec
    (motive_1 := fun v => ∀ b, argEquiv v b = true → argEquiv b v = true)
    (motive_2 := fun l => ∀ l₂, allEquiv l l₂ = true → allEquiv l₂ l = true)
    (integral := ?integral) (floating := ?floating) (nullptr := ?nullptr) (metaInfo := ?metaInfo) (enum := ?enum) (pointer := ?pointer)
    (memberPointer := ?memberPointer) (reference := ?reference) (union := ?union) (closure := ?closure) (class_ := ?class_)
    (nil := ?nil) (cons := ?cons) a
  case integral =>
    intro t v b h
    cases b
    all_goals simp only [argEquiv, Bool.and_eq_true, beq_iff_eq, decide_eq_true] at h ⊢
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (obtain ⟨rfl⟩ := h; rfl)
      | exact h.symm
      | exact Bool.noConfusion h
  case floating =>
    intro t x b h
    cases b
    all_goals simp only [argEquiv, Bool.and_eq_true, beq_iff_eq, decide_eq_true] at h ⊢
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (obtain ⟨rfl⟩ := h; rfl)
      | exact h.symm
      | exact Bool.noConfusion h
  case nullptr =>
    intro b h
    cases b
    all_goals simp only [argEquiv, Bool.and_eq_true, beq_iff_eq, decide_eq_true] at h ⊢
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (obtain ⟨rfl⟩ := h; rfl)
      | exact h.symm
      | exact Bool.noConfusion h
  case metaInfo =>
    intro i b h
    cases b
    all_goals simp only [argEquiv, Bool.and_eq_true, beq_iff_eq, decide_eq_true] at h ⊢
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (obtain ⟨rfl⟩ := h; rfl)
      | exact h.symm
      | exact Bool.noConfusion h
  case enum =>
    intro e v b h
    cases b
    all_goals simp only [argEquiv, Bool.and_eq_true, beq_iff_eq, decide_eq_true] at h ⊢
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (obtain ⟨rfl⟩ := h; rfl)
      | exact h.symm
      | exact Bool.noConfusion h
  case pointer =>
    intro t a b h
    cases b
    all_goals simp only [argEquiv, Bool.and_eq_true, beq_iff_eq, decide_eq_true] at h ⊢
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (obtain ⟨rfl⟩ := h; rfl)
      | exact h.symm
      | exact Bool.noConfusion h
  case memberPointer =>
    intro c m b h
    cases b
    all_goals simp only [argEquiv, Bool.and_eq_true, beq_iff_eq, decide_eq_true] at h ⊢
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (obtain ⟨rfl⟩ := h; rfl)
      | exact h.symm
      | exact Bool.noConfusion h
  case reference =>
    intro t o b h
    cases b
    all_goals simp only [argEquiv, Bool.and_eq_true, beq_iff_eq, decide_eq_true] at h ⊢
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
      | (obtain ⟨rfl⟩ := h; rfl)
      | exact h.symm
      | exact Bool.noConfusion h
  case union =>
    intro active members ih b h
    cases b with
    | union active' ms' =>
        simp only [argEquiv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨h1.symm, ih ms' h2⟩
    | _ => simp [argEquiv] at h
  case closure => intro b h; cases b <;> simp [argEquiv] at h ⊢
  case class_ =>
    intro members ih b h
    cases b with
    | class_ ms' => exact ih ms' h
    | _ => simp [argEquiv] at h
  case nil => intro l₂ h; cases l₂ <;> simp [allEquiv] at h ⊢
  case cons =>
    intro x xs ihx ihs l₂ h
    cases l₂ with
    | nil => simp [allEquiv] at h
    | cons y ys =>
        simp only [allEquiv, Bool.and_eq_true] at h ⊢
        exact ⟨ihx y h.1, ihs ys h.2⟩

end ConstValue

/- `DecidableEq ConstValue` by structural recursion. -/
mutual
  def decEqConstValue : (a b : ConstValue) → Decidable (a = b)
    | .integral t v, .integral t' v' =>
        match decEq t t', decEq v v' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h1, _ => isFalse (fun e => h1 (by injection e))
        | _, isFalse h2 => isFalse (fun e => h2 (by injection e))
    | .floating t x, .floating t' x' =>
        match decEq t t', decEq x x' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h1, _ => isFalse (fun e => h1 (by injection e))
        | _, isFalse h2 => isFalse (fun e => h2 (by injection e))
    | .nullptr, .nullptr => isTrue rfl
    | .metaInfo i, .metaInfo j => if h : i = j then isTrue (congrArg _ h) else isFalse (fun e => h (by injection e))
    | .enum e v, .enum e' v' =>
        match decEq e e', decEq v v' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h1, _ => isFalse (fun e => h1 (by injection e))
        | _, isFalse h2 => isFalse (fun e => h2 (by injection e))
    | .pointer t a, .pointer t' a' =>
        match decEqQualType t t', decEq a a' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h1, _ => isFalse (fun e => h1 (by injection e))
        | _, isFalse h2 => isFalse (fun e => h2 (by injection e))
    | .memberPointer c m, .memberPointer c' m' =>
        match decEq c c', decEq m m' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h1, _ => isFalse (fun e => h1 (by injection e))
        | _, isFalse h2 => isFalse (fun e => h2 (by injection e))
    | .reference t o, .reference t' o' =>
        match decEqQualType t t', decEq o o' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h1, _ => isFalse (fun e => h1 (by injection e))
        | _, isFalse h2 => isFalse (fun e => h2 (by injection e))
    | .union a ms, .union a' ms' =>
        match decEq a a', decEqConstValueList ms ms' with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h1, _ => isFalse (fun e => h1 (by injection e))
        | _, isFalse h2 => isFalse (fun e => h2 (by injection e))
    | .closure, .closure => isTrue rfl
    | .class_ ms, .class_ ms' =>
        match decEqConstValueList ms ms' with
        | isTrue h => isTrue (congrArg _ h)
        | isFalse h => isFalse (fun e => h (by injection e))
    | .integral _ _ , .floating _ _ => isFalse (fun e => by injection e)
    | .floating _ _ , .integral _ _ => isFalse (fun e => by injection e)
    | .integral _ _ , .nullptr => isFalse (fun e => by injection e)
    | .nullptr , .integral _ _ => isFalse (fun e => by injection e)
    | .integral _ _ , .metaInfo _ => isFalse (fun e => by injection e)
    | .metaInfo _ , .integral _ _ => isFalse (fun e => by injection e)
    | .integral _ _ , .enum _ _ => isFalse (fun e => by injection e)
    | .enum _ _ , .integral _ _ => isFalse (fun e => by injection e)
    | .integral _ _ , .pointer _ _ => isFalse (fun e => by injection e)
    | .pointer _ _ , .integral _ _ => isFalse (fun e => by injection e)
    | .integral _ _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .integral _ _ => isFalse (fun e => by injection e)
    | .integral _ _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .integral _ _ => isFalse (fun e => by injection e)
    | .integral _ _ , .union _ _ => isFalse (fun e => by injection e)
    | .union _ _ , .integral _ _ => isFalse (fun e => by injection e)
    | .integral _ _ , .closure => isFalse (fun e => by injection e)
    | .closure , .integral _ _ => isFalse (fun e => by injection e)
    | .integral _ _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .integral _ _ => isFalse (fun e => by injection e)
    | .floating _ _ , .nullptr => isFalse (fun e => by injection e)
    | .nullptr , .floating _ _ => isFalse (fun e => by injection e)
    | .floating _ _ , .metaInfo _ => isFalse (fun e => by injection e)
    | .metaInfo _ , .floating _ _ => isFalse (fun e => by injection e)
    | .floating _ _ , .enum _ _ => isFalse (fun e => by injection e)
    | .enum _ _ , .floating _ _ => isFalse (fun e => by injection e)
    | .floating _ _ , .pointer _ _ => isFalse (fun e => by injection e)
    | .pointer _ _ , .floating _ _ => isFalse (fun e => by injection e)
    | .floating _ _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .floating _ _ => isFalse (fun e => by injection e)
    | .floating _ _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .floating _ _ => isFalse (fun e => by injection e)
    | .floating _ _ , .union _ _ => isFalse (fun e => by injection e)
    | .union _ _ , .floating _ _ => isFalse (fun e => by injection e)
    | .floating _ _ , .closure => isFalse (fun e => by injection e)
    | .closure , .floating _ _ => isFalse (fun e => by injection e)
    | .floating _ _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .floating _ _ => isFalse (fun e => by injection e)
    | .nullptr , .metaInfo _ => isFalse (fun e => by injection e)
    | .metaInfo _ , .nullptr => isFalse (fun e => by injection e)
    | .nullptr , .enum _ _ => isFalse (fun e => by injection e)
    | .enum _ _ , .nullptr => isFalse (fun e => by injection e)
    | .nullptr , .pointer _ _ => isFalse (fun e => by injection e)
    | .pointer _ _ , .nullptr => isFalse (fun e => by injection e)
    | .nullptr , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .nullptr => isFalse (fun e => by injection e)
    | .nullptr , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .nullptr => isFalse (fun e => by injection e)
    | .nullptr , .union _ _ => isFalse (fun e => by injection e)
    | .union _ _ , .nullptr => isFalse (fun e => by injection e)
    | .nullptr , .closure => isFalse (fun e => by injection e)
    | .closure , .nullptr => isFalse (fun e => by injection e)
    | .nullptr , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .nullptr => isFalse (fun e => by injection e)
    | .metaInfo _ , .enum _ _ => isFalse (fun e => by injection e)
    | .enum _ _ , .metaInfo _ => isFalse (fun e => by injection e)
    | .metaInfo _ , .pointer _ _ => isFalse (fun e => by injection e)
    | .pointer _ _ , .metaInfo _ => isFalse (fun e => by injection e)
    | .metaInfo _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .metaInfo _ => isFalse (fun e => by injection e)
    | .metaInfo _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .metaInfo _ => isFalse (fun e => by injection e)
    | .metaInfo _ , .union _ _ => isFalse (fun e => by injection e)
    | .union _ _ , .metaInfo _ => isFalse (fun e => by injection e)
    | .metaInfo _ , .closure => isFalse (fun e => by injection e)
    | .closure , .metaInfo _ => isFalse (fun e => by injection e)
    | .metaInfo _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .metaInfo _ => isFalse (fun e => by injection e)
    | .enum _ _ , .pointer _ _ => isFalse (fun e => by injection e)
    | .pointer _ _ , .enum _ _ => isFalse (fun e => by injection e)
    | .enum _ _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .enum _ _ => isFalse (fun e => by injection e)
    | .enum _ _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .enum _ _ => isFalse (fun e => by injection e)
    | .enum _ _ , .union _ _ => isFalse (fun e => by injection e)
    | .union _ _ , .enum _ _ => isFalse (fun e => by injection e)
    | .enum _ _ , .closure => isFalse (fun e => by injection e)
    | .closure , .enum _ _ => isFalse (fun e => by injection e)
    | .enum _ _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .enum _ _ => isFalse (fun e => by injection e)
    | .pointer _ _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .pointer _ _ => isFalse (fun e => by injection e)
    | .pointer _ _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .pointer _ _ => isFalse (fun e => by injection e)
    | .pointer _ _ , .union _ _ => isFalse (fun e => by injection e)
    | .union _ _ , .pointer _ _ => isFalse (fun e => by injection e)
    | .pointer _ _ , .closure => isFalse (fun e => by injection e)
    | .closure , .pointer _ _ => isFalse (fun e => by injection e)
    | .pointer _ _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .pointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .union _ _ => isFalse (fun e => by injection e)
    | .union _ _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .closure => isFalse (fun e => by injection e)
    | .closure , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .memberPointer _ _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .memberPointer _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .union _ _ => isFalse (fun e => by injection e)
    | .union _ _ , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .closure => isFalse (fun e => by injection e)
    | .closure , .reference _ _ => isFalse (fun e => by injection e)
    | .reference _ _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .reference _ _ => isFalse (fun e => by injection e)
    | .union _ _ , .closure => isFalse (fun e => by injection e)
    | .closure , .union _ _ => isFalse (fun e => by injection e)
    | .union _ _ , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .union _ _ => isFalse (fun e => by injection e)
    | .closure , .class_ _ => isFalse (fun e => by injection e)
    | .class_ _ , .closure => isFalse (fun e => by injection e)

  def decEqConstValueList : (as bs : List ConstValue) → Decidable (as = bs)
    | [], [] => isTrue rfl
    | a :: as, b :: bs =>
        match decEqConstValue a b, decEqConstValueList as bs with
        | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
        | isFalse h, _ => isFalse (fun e => h (by injection e))
        | _, isFalse h => isFalse (fun e => h (by injection e))
    | [], _ :: _ => isFalse (fun e => by injection e)
    | _ :: _, [] => isFalse (fun e => by injection e)
end

instance : DecidableEq ConstValue := decEqConstValue

/-- A `template-argument` ([temp.arg]). -/
inductive TemplateArgument where
  /-- A type argument. -/
  | type (t : QualType)
  /-- A constant template argument ([temp.arg.nontype]). -/
  | constant (v : ConstValue)
  /-- A template template argument: the template it refers to. -/
  | template (t : EntityId)
  deriving Inhabited

instance : DecidableEq TemplateArgument := fun a b =>
  match a, b with
  | .type t, .type t' =>
    match decEqQualType t t' with
    | isTrue h => isTrue (congrArg _ h)
    | isFalse h => isFalse (fun e => h (by injection e))
  | .constant v, .constant v' => if h : v = v' then isTrue (congrArg _ h) else isFalse (fun e => h (by injection e))
  | .template t, .template t' => if h : t = t' then isTrue (congrArg _ h) else isFalse (fun e => h (by injection e))
  | .type _, .constant _ => isFalse (fun e => by injection e)
  | .constant _, .type _ => isFalse (fun e => by injection e)
  | .type _, .template _ => isFalse (fun e => by injection e)
  | .template _, .type _ => isFalse (fun e => by injection e)
  | .constant _, .template _ => isFalse (fun e => by injection e)
  | .template _, .constant _ => isFalse (fun e => by injection e)

/-- A `template-id` (`simple-template-id`, `operator-function-id<…>` or
`literal-operator-id<…>`, [temp.names]). -/
structure TemplateId where
  /-- The template named. -/
  template : EntityId
  /-- The `template-argument-list`. -/
  args : List TemplateArgument
  deriving Inhabited

instance : DecidableEq TemplateId := fun ⟨t, as⟩ ⟨t', as'⟩ =>
  match decEq t t', (inferInstance : DecidableEq (List TemplateArgument)) as as' with
  | isTrue h1, isTrue h2 => isTrue (by simp [h1, h2])
  | isFalse h, _ => isFalse (fun e => h (congrArg TemplateId.template e))
  | _, isFalse h => isFalse (fun e => h (congrArg TemplateId.args e))

/-- What a `template-id` names: a class, function or variable
specialization. -/
inductive Denotation where
  /-- A class (type). -/
  | class_ (id : TemplateId)
  /-- A function specialization. -/
  | function (id : TemplateId)
  /-- A variable specialization. -/
  | variable (id : TemplateId)
  deriving DecidableEq

end CppStd.Templates.Part02
