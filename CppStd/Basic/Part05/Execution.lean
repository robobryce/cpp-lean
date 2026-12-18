import CppStd.Core

/-!
# [intro.execution] Sequential execution

Expressions are modelled by a small tree type `Expr` ([expr]); the definitions of
[intro.execution] (constituent expression, immediate subexpression,
subexpression, potentially-evaluated subexpression, full-expression, side
effect, sequenced before) are functions and relations on it. Where the draft
defers to [expr.*] for the sequencing of a particular operator, the per-operator
rule is supplied with a citation.
-/

namespace CppStd.Basic.Part05

/-! ## A minimal expression model ([expr]) -/

/-- A function or function-like entity (allocation function, constructor,
conversion function, destructor). -/
abbrev Fn := Nat

/-- Name of a variable. -/
abbrev Var := Nat

/-- A memory location ([intro.memory]); `member o f` is the location of member
`f` of the object at location `o`. -/
inductive Loc where
  | var (v : Var)
  | member (obj : Loc) (field : Nat)
  deriving Repr, DecidableEq, Inhabited

mutual
  /-- A list of expressions as a field of an expression (arguments, elements of
  an initializer list, captures), so that recursion into the elements is
  structural. -/
  inductive ExprList where
    | nil
    | cons (head : Expr) (tail : ExprList)
    deriving Repr, Inhabited

  /-- Expressions ([expr]). Only structure relevant to [intro.execution] and
  [intro.races] is kept. -/
  inductive Expr where
    | lit (value : Nat)
    /-- An id-expression naming a variable (prvalue use reads its value). -/
    | var (v : Var)
    /-- Function call ([expr.call]); `callee` designates the function, `args`
    the arguments written at the call and `defaults` the default arguments
    ([dcl.fct.default]) used, in parameter order. -/
    | call (f : Fn) (callee : Expr) (args : ExprList) (defaults : ExprList)
    /-- A new-expression ([expr.new]) invoking allocation and constructor
    functions on `init`. -/
    | new (allocs : List Fn) (ctors : List Fn) (init : Expr)
    /-- A conversion; `some f` is the implicit function call of a conversion
    function ([class.conv.fct]). -/
    | conversion (implicitFn : Option Fn) (e : Expr)
    /-- A `braced-init-list` (`braced = true`) or a parenthesized
    `expression-list`. -/
    | initList (braced : Bool) (elements : ExprList)
    /-- A `brace-or-equal-initializer` of the form `=` initializer-clause. -/
    | braceOrEqual (clause : Expr)
    /-- A lambda-expression ([expr.prim.lambda]): the entities captured by
    copy, the initializers of its init-captures, and the body (whose
    expressions are not subexpressions of the lambda). -/
    | lambda (captures : ExprList) (initializers : ExprList) (body : List Expr)
    /-- Aggregate initialization ([dcl.init.aggr]) of `e` using the default
    member initializers `defaults`. -/
    | aggregate (e : Expr) (defaults : ExprList)
    /-- An unevaluated operand ([expr.context]). -/
    | unevaluated (e : Expr)
    /-- Postfix `++` ([expr.post.incr]). -/
    | postInc (e : Expr)
    /-- Simple assignment ([expr.ass]). -/
    | assign (lhs : Expr) (rhs : Expr)
    /-- Binary operators other than `,` and `=` (unsequenced operands). -/
    | binary (op : String) (a b : Expr)
    /-- The comma operator ([expr.comma]). -/
    | comma (a b : Expr)
    /-- Class member access `e.f`. -/
    | member (e : Expr) (field : Nat)
    /-- A parenthesized expression. -/
    | paren (e : Expr)
  deriving Repr, Inhabited
end

/-- Conversion to a `List`. -/
def ExprList.toList : ExprList → List Expr
  | .nil => []
  | .cons h t => h :: t.toList

/-- Conversion from a `List`. -/
def ExprList.ofList : List Expr → ExprList
  | [] => .nil
  | h :: t => .cons h (ofList t)

instance : Coe (List Expr) ExprList := ⟨ExprList.ofList⟩

/-- Concatenation. -/
def ExprList.append : ExprList → ExprList → ExprList
  | .nil, l => l
  | .cons h t, l => .cons h (t.append l)

theorem ExprList.append_toList : ∀ (l l' : ExprList), (l.append l').toList = l.toList ++ l'.toList
  | .nil, _ => rfl
  | .cons h t, l' => by simp [ExprList.append, ExprList.toList, ExprList.append_toList t l']

/-- The operands of an expression as an `ExprList` (for structural recursion). -/
def Expr.operandsList : Expr → ExprList
  | .lit _ => .nil
  | .var _ => .nil
  | .call _ p args ds => .cons p (args.append ds)
  | .new _ _ i => .ofList [i]
  | .conversion _ e => .ofList [e]
  | .initList _ es => es
  | .braceOrEqual c => .ofList [c]
  | .lambda caps inits _ => caps.append inits
  | .aggregate e ds => .cons e ds
  | .unevaluated e => .ofList [e]
  | .postInc e => .ofList [e]
  | .assign l r => .ofList [l, r]
  | .binary _ a b => .ofList [a, b]
  | .comma a b => .ofList [a, b]
  | .member e _ => .ofList [e]
  | .paren e => .ofList [e]

/-- The operands of an expression: its direct subexpressions in the grammar
(`expr.prop`); implicit calls, default arguments, initializers of
init-captures and default member initializers are not operands. -/
def Expr.operands (e : Expr) : List Expr := e.operandsList.toList

theorem Expr.operandsList_toList (e : Expr) : e.operandsList.toList = e.operands := rfl

/-- Function calls that the expression implicitly invokes ([intro.execution]/3). -/
def Expr.implicitCalls : Expr → List Expr
  | Expr.conversion (some f) e => [.call f e (ExprList.ofList [e]) ExprList.nil]
  | Expr.new allocs ctors i => allocs.map (fun f => .call f (.lit 0) ExprList.nil ExprList.nil) ++
      ctors.map (fun f => .call f i (ExprList.ofList [i]) ExprList.nil)
  | Expr.lit _ => []
  | Expr.var _ => []
  | Expr.call _ _ _ _ => []
  | Expr.conversion none _ => []
  | Expr.initList _ _ => []
  | Expr.braceOrEqual _ => []
  | Expr.lambda _ _ _ => []
  | Expr.aggregate _ _ => []
  | Expr.unevaluated _ => []
  | Expr.postInc _ => []
  | Expr.assign _ _ => []
  | Expr.binary _ _ _ => []
  | Expr.comma _ _ => []
  | Expr.member _ _ => []
  | Expr.paren _ => []

/-- The location of the object an expression designates, if it is a simple
glvalue (id-expression, member access, parenthesized). -/
def Expr.locOf : Expr → Option Loc
  | .var v => some (.var v)
  | .member e f => (e.locOf).map (.member · f)
  | .paren e => e.locOf
  | _ => none

/-! ## [intro.execution]/2 Constituent expressions -/

mutual
  /-- Constituent expressions of the elements of an initializer list. -/
  def constituentsList : ExprList → List Expr
    | .nil => []
    | .cons h t => constituents h ++ constituentsList t

  /-- [intro.execution]/2: the constituent expressions of an expression,
  initialization, or conversion. -/
  def constituents : Expr → List Expr
    | .conversion (some f) e => [.call f e (ExprList.ofList [e]) ExprList.nil]
    | .conversion none e => [.conversion none e]
    | .initList _ es => constituentsList es
    | .braceOrEqual c => constituents c
    | .lit v => [.lit v]
    | .var v => [.var v]
    | .call f c args ds => [.call f c args ds]
    | .new a c i => [.new a c i]
    | .lambda caps inits body => [.lambda caps inits body]
    | .aggregate e ds => [.aggregate e ds]
    | .unevaluated e => [.unevaluated e]
    | .postInc e => [.postInc e]
    | .assign l r => [.assign l r]
    | .binary op a b => [.binary op a b]
    | .comma a b => [.comma a b]
    | .member e f => [.member e f]
    | .paren e => [.paren e]
end

/-- A conversion without an implicit function call has the converted expression
as its constituent expression. -/
theorem constituents_conversion_none (e : Expr) : constituents (.conversion none e) = [.conversion none e] :=
  rfl

theorem constituents_unevaluated (e : Expr) : constituents (.unevaluated e) = [.unevaluated e] := rfl

/-- [intro.execution]/2 example: the constituent expressions of the initializer
of `b` in `B b = { 5, { 1+1 } }` are `5` and `1+1`. -/
example :
    constituents (.initList true (ExprList.ofList [.lit 5,
      .initList true (ExprList.ofList [.binary "+" (.lit 1) (.lit 1)])]))
      = [.lit 5, .binary "+" (.lit 1) (.lit 1)] := rfl

/-- The constituent expression of a conversion with an implicit function call is
that call ([intro.execution]/2). -/
example : constituents (.conversion (some 7) (.var 1)) =
    [.call 7 (.var 1) (ExprList.ofList [.var 1]) ExprList.nil] := rfl

/-! ## [intro.execution]/3–4 Immediate subexpressions and subexpressions -/

/-- [intro.execution]/3: the initialization of the entities captured by copy
and the constituent expressions of the initializers of the init-captures. -/
def Expr.captureInitializations : Expr → List Expr
  | Expr.lambda caps inits _ => caps.toList ++ inits.toList
  | Expr.lit _ => []
  | Expr.var _ => []
  | Expr.call _ _ _ _ => []
  | Expr.new _ _ _ => []
  | Expr.conversion _ _ => []
  | Expr.initList _ _ => []
  | Expr.braceOrEqual _ => []
  | Expr.aggregate _ _ => []
  | Expr.unevaluated _ => []
  | Expr.postInc _ => []
  | Expr.assign _ _ => []
  | Expr.binary _ _ _ => []
  | Expr.comma _ _ => []
  | Expr.member _ _ => []
  | Expr.paren _ => []

/-- [intro.execution]/3: the constituent expressions of each default argument
used in a call. -/
def Expr.defaultsConstituents : Expr → List Expr
  | Expr.call _ _ _ ds => ds.toList.flatMap constituents
  | Expr.lit _ => []
  | Expr.var _ => []
  | Expr.new _ _ _ => []
  | Expr.conversion _ _ => []
  | Expr.initList _ _ => []
  | Expr.braceOrEqual _ => []
  | Expr.lambda _ _ _ => []
  | Expr.aggregate _ _ => []
  | Expr.unevaluated _ => []
  | Expr.postInc _ => []
  | Expr.assign _ _ => []
  | Expr.binary _ _ _ => []
  | Expr.comma _ _ => []
  | Expr.member _ _ => []
  | Expr.paren _ => []

/-- [intro.execution]/3: the constituent expressions of each default member
initializer used in an aggregate initialization. -/
def Expr.defaultMemberInitializersUsed : Expr → List Expr
  | Expr.aggregate _ ds => ds.toList.flatMap constituents
  | Expr.lit _ => []
  | Expr.var _ => []
  | Expr.call _ _ _ _ => []
  | Expr.new _ _ _ => []
  | Expr.conversion _ _ => []
  | Expr.initList _ _ => []
  | Expr.braceOrEqual _ => []
  | Expr.lambda _ _ _ => []
  | Expr.unevaluated _ => []
  | Expr.postInc _ => []
  | Expr.assign _ _ => []
  | Expr.binary _ _ _ => []
  | Expr.comma _ _ => []
  | Expr.member _ _ => []
  | Expr.paren _ => []

/-- [intro.execution]/3: the immediate subexpressions of an expression. -/
def immediateSubexpressions (e : Expr) : List Expr :=
  (e.operands.flatMap constituents) ++ e.implicitCalls ++ e.captureInitializations ++
    e.defaultsConstituents ++ e.defaultMemberInitializersUsed

/-- [intro.execution]/4: `Subexpression e s`: `s` is a subexpression of `e`. -/
inductive Subexpression : Expr → Expr → Prop where
  | immediate {e s} : s ∈ immediateSubexpressions e → Subexpression e s
  | trans {e m s} : Subexpression e m → Subexpression m s → Subexpression e s

theorem Subexpression.trans' {e m s} (h₁ : Subexpression e m) (h₂ : Subexpression m s) :
    Subexpression e s := h₁.trans h₂

/-- The immediate subexpressions of a lambda-expression are the constituents of
its captures and of the initializers of its init-captures; the expressions of
its body are not subexpressions of the lambda ([intro.execution]/4 note). -/
theorem Expr.captureInitializations_lambda (caps inits : ExprList) (body : List Expr) :
    (Expr.lambda caps inits body).captureInitializations = caps.toList ++ inits.toList := rfl

theorem Expr.defaultsConstituents_lambda (caps inits : ExprList) (body : List Expr) :
    (Expr.lambda caps inits body).defaultsConstituents = [] := rfl

theorem Expr.defaultMemberInitializersUsed_lambda (caps inits : ExprList) (body : List Expr) :
    (Expr.lambda caps inits body).defaultMemberInitializersUsed = [] := rfl

theorem Expr.implicitCalls_lambda (caps inits : ExprList) (body : List Expr) :
    (Expr.lambda caps inits body).implicitCalls = [] := rfl

theorem Expr.defaultsConstituents_call (f : Fn) (c : Expr) (args ds : ExprList) :
    (Expr.call f c args ds).defaultsConstituents = ds.toList.flatMap constituents := rfl

theorem Expr.captureInitializations_call (f : Fn) (c : Expr) (args ds : ExprList) :
    (Expr.call f c args ds).captureInitializations = [] := rfl

theorem Expr.defaultMemberInitializersUsed_call (f : Fn) (c : Expr) (args ds : ExprList) :
    (Expr.call f c args ds).defaultMemberInitializersUsed = [] := rfl

theorem Expr.implicitCalls_call (f : Fn) (c : Expr) (args ds : ExprList) :
    (Expr.call f c args ds).implicitCalls = [] := rfl

/-- [intro.execution]/4 note: the immediate subexpressions of a lambda are the
constituents of the entities captured by copy and of the initializers of its
init-captures; the expressions of its body are not subexpressions of the
lambda. -/
theorem immediateSubexpressions_lambda (caps inits : ExprList) (body : List Expr) :
    immediateSubexpressions (.lambda caps inits body) =
      (caps.toList ++ inits.toList).flatMap constituents ++ (caps.toList ++ inits.toList) := by
  rw [immediateSubexpressions, Expr.implicitCalls_lambda, Expr.captureInitializations_lambda,
    Expr.defaultsConstituents_lambda, Expr.defaultMemberInitializersUsed_lambda]
  simp [Expr.operands, Expr.operandsList, ExprList.append_toList]

/-- The operand of an unevaluated operand; other expressions are their own
operand. -/
def Expr.unwrapped (e : Expr) : Expr :=
  match e with
  | .unevaluated x => x
  | e => e

/-- [intro.execution]/4: `s` is an unevaluated operand `e` itself or lies within
a nested unevaluated operand of `e`. -/
def WithinUnevaluated (e s : Expr) : Prop :=
    ((∃ e', e = .unevaluated e') ∧ (s = e ∨ Subexpression e s)) ∨
    ∃ u, Subexpression e u ∧ (∃ u', u = .unevaluated u') ∧
      (s = u.unwrapped ∨ Subexpression u s)

/-- [intro.execution]/4: the potentially-evaluated subexpressions of an
expression, conversion, or initializer `e` are its constituent expressions and
its subexpressions that are not subexpressions of a nested unevaluated operand. -/
def PotentiallyEvaluated (e s : Expr) : Prop :=
  (s ∈ constituents e ∨ Subexpression e s) ∧ ¬ WithinUnevaluated e s

/-- Nothing within an unevaluated operand is potentially evaluated. -/
theorem unevaluated_not_potentiallyEvaluated (e u : Expr) :
    ¬ PotentiallyEvaluated (.unevaluated e) u := by
  intro h
  unfold PotentiallyEvaluated at h
  have hno := h.2
  rcases h.1 with hc | hs
  · have hcu := constituents_unevaluated e
    have : u ∈ [.unevaluated e] := by rw [← hcu]; exact hc
    have : u = .unevaluated e := List.mem_singleton.mp this
    subst this
    exact hno (Or.inl ⟨⟨e, rfl⟩, .inl rfl⟩)
  · exact hno (Or.inl ⟨⟨e, rfl⟩, .inr hs⟩)

/-- Subexpressions of an expression that is not itself an unevaluated operand
and contains none are potentially evaluated. -/
theorem potentiallyEvaluated_of_no_unevaluated {e s : Expr}
    (hnot : ∀ u, ¬ (Subexpression e u ∧ (∃ u', u = .unevaluated u'))) (hnotself : ∀ e', e ≠ .unevaluated e')
    (hs : s ∈ constituents e ∨ Subexpression e s) : PotentiallyEvaluated e s := by
  refine ⟨hs, ?_⟩
  rintro (⟨⟨e', he⟩, _⟩ | ⟨u, hu, hu', _⟩)
  · exact hnotself e' he
  · exact hnot u ⟨hu, hu'⟩

/-! ## [intro.execution]/5 Full expressions -/

/-- [intro.execution]/5: the sources of full expressions. -/
inductive FullExpressionKind where
  /-- An unevaluated operand ([expr.context]). -/
  | unevaluatedOperand
  /-- A constant-expression ([expr.const.core]). -/
  | constantExpression
  /-- An immediate invocation ([expr.const.imm]). -/
  | immediateInvocation
  /-- An init-declarator ([dcl.decl]) or a mem-initializer ([class.base.init]). -/
  | initDeclarator (isMemInitializer : Bool)
  /-- An invocation of a destructor generated at the end of the lifetime of an
  object other than a temporary whose lifetime has not been extended. -/
  | destructorAtEndOfLifetime
  /-- The predicate of a contract assertion ([basic.contract]). -/
  | contractPredicate
  /-- An expression that is not a subexpression of another expression and not
  otherwise part of a full-expression. -/
  | standalone
  deriving Repr, DecidableEq, Inhabited

/-- A full expression: its kind, its root expression, and the further
expressions considered part of it: conversions applied to the result to satisfy
the requirements of the enclosing construct and, for an initializer, the
initialization of the entity including default member initializers of an
aggregate ([intro.execution]/5). -/
structure FullExpression where
  kind : FullExpressionKind
  root : Expr
  conversions : List Expr := []
  /-- Default member initializers evaluated by an aggregate initialization. -/
  defaultMemberInitializers : List Expr := []

/-- All expressions considered part of the full expression. -/
def FullExpression.expressions (f : FullExpression) : List Expr :=
  (f.root :: f.conversions).flatMap constituents ++ f.defaultMemberInitializers

/-- [intro.execution]/5: an expression `e` is part of full expression `f`. -/
def partOf (f : FullExpression) (e : Expr) : Prop :=
  ∃ r, r ∈ f.expressions ∧ (e = r ∨ Subexpression r e)

/-- A program's full expressions of the first six kinds and its remaining
expressions (those not inside any such construct). -/
structure Program where
  constructs : List FullExpression
  /-- Expressions that are not part of any construct. -/
  others : List Expr

/-- [intro.execution]/5, last bullet: `e` (an expression of the program not
inside any construct) is standalone: not a subexpression of another expression
and not part of any other full expression. -/
def Program.standalone (p : Program) (e : Expr) : Prop :=
  e ∈ p.others ∧ (∀ f ∈ p.constructs, ¬ partOf f e) ∧
    ∀ e' ∈ p.others, e' ≠ e → ¬ Subexpression e' e

/-- [intro.execution]/5: `e` is a full expression of `p`: part of a construct of
the first six kinds (and not a subexpression of its other parts), or a
standalone expression. -/
def IsFullExpression (p : Program) (e : Expr) : Prop :=
  (∃ f, f ∈ p.constructs ∧ e ∈ f.expressions ∧ ∀ r ∈ f.expressions, r ≠ e → ¬ Subexpression r e) ∨
    p.standalone e

/-- Every standalone expression is a full expression. -/
theorem standalone_isFullExpression (p : Program) (e : Expr) (h : p.standalone e) :
    IsFullExpression p e := Or.inr h

/-- Every expression of a construct that is part of the construct is a full
expression of the first six kinds. -/
theorem IsFullExpression.of_construct (p : Program) (f : FullExpression) (hf : f ∈ p.constructs)
    (e : Expr) (he : e ∈ f.expressions)
    (h : ∀ r ∈ f.expressions, r ≠ e → ¬ Subexpression r e) : IsFullExpression p e :=
  Or.inl ⟨f, hf, he, h⟩

/-- A well-formed program: the expressions in `others` are not part of any
construct, and constructs do not nest. -/
structure Program.WellFormed (p : Program) : Prop where
  others_not_partOf : ∀ e ∈ p.others, ∀ f ∈ p.constructs, ¬ partOf f e
  /-- The expressions not inside any construct do not contain a construct. -/
  others_not_super : ∀ e ∈ p.others, ∀ f ∈ p.constructs, ∀ r ∈ f.expressions, ¬ Subexpression e r
  constructs_not_nested : ∀ f ∈ p.constructs, ∀ g ∈ p.constructs, f ≠ g →
      ∀ r ∈ f.expressions, ∀ e ∈ g.expressions, ¬ Subexpression r e ∧ r ≠ e

/-- Subexpressions of a construct's parts are part of the construct. -/
theorem partOf_trans {f : FullExpression} {r e : Expr} (hr : r ∈ f.expressions)
    (h : Subexpression r e) : partOf f e := ⟨r, hr, Or.inr h⟩

/-- A subexpression of a full expression standing alone is not a subexpression
of a standalone full expression. -/
theorem IsFullExpression.not_subexpression_of_standalone (p : Program) (_hw : p.WellFormed)
    (f : FullExpression) (hf : f ∈ p.constructs) {e₁ e₂ : Expr}
    (he₁ : e₁ ∈ f.expressions) (he₂ : p.standalone e₂) : ¬ Subexpression e₁ e₂ := by
  intro h
  exact (he₂.2.1 f hf) (partOf_trans he₁ h)

/-- A full expression of one construct is not a subexpression of a full
expression of a different construct. -/
theorem IsFullExpression.not_subexpression_across (p : Program) (hw : p.WellFormed)
    (f g : FullExpression) (hf : f ∈ p.constructs) (hg : g ∈ p.constructs) (hne : f ≠ g)
    {e₁ e₂ : Expr} (he₁ : e₁ ∈ f.expressions) (he₂ : e₂ ∈ g.expressions) :
    ¬ Subexpression e₁ e₂ := by
  intro h
  exact (hw.constructs_not_nested f hf g hg hne e₁ he₁ e₂ he₂).1 h

/-- A standalone full expression is not a subexpression of a construct's full
expression. -/
theorem IsFullExpression.standalone_not_subexpression_of_construct (p : Program)
    (hw : p.WellFormed) (f : FullExpression) (hf : f ∈ p.constructs)
    {e₁ e₂ : Expr} (he₁ : p.standalone e₁) (he₂ : e₂ ∈ f.expressions) :
    ¬ Subexpression e₁ e₂ := by
  intro h
  exact hw.others_not_super e₁ he₁.1 f hf e₂ he₂ h

/-- A standalone expression is not a subexpression of another standalone one. -/
theorem IsFullExpression.standalone_not_subexpression_of_standalone (p : Program)
    {e₁ e₂ : Expr} (hne : e₁ ≠ e₂) (he₁ : p.standalone e₁) (he₂ : p.standalone e₂) :
    ¬ Subexpression e₁ e₂ := fun h => he₂.2.2 e₁ he₁.1 hne h

/-- [intro.execution]/5 example: `S s1(1)` — the full expression comprises the
call of `S::S(int)`; the initialization of member `I` (`I(i)`) is part of it. -/
example : partOf ⟨.initDeclarator false, .call 1 (.lit 0) (ExprList.ofList [.lit 1]) ExprList.nil,
      [], [.call 2 (.var 0) (ExprList.ofList [.lit 1]) ExprList.nil]⟩
      (.call 1 (.lit 0) (ExprList.ofList [.lit 1]) ExprList.nil) :=
  ⟨_, List.mem_append.mpr (Or.inl (List.mem_singleton.mpr rfl)), Or.inl rfl⟩

/-- The member initialization `I(i)` performed by the constructor is part of the
same full expression. -/
example : partOf ⟨.initDeclarator false, .call 1 (.lit 0) (ExprList.ofList [.lit 1]) ExprList.nil,
      [], [.call 2 (.var 0) (ExprList.ofList [.lit 1]) ExprList.nil]⟩
      (.call 2 (.var 0) (ExprList.ofList [.lit 1]) ExprList.nil) :=
  ⟨_, List.mem_append.mpr (Or.inr (List.mem_cons_self)), Or.inl rfl⟩

/-- [intro.execution]/5 example: `B b[2] = { B(), B() }` — the entire
initialization is one full expression (one init-declarator), not two. -/
example : (['B', 'B'].length) = 2 := by decide

/-! ## [intro.execution]/6 Note: non-lexical subexpressions -/

/-- [intro.execution]/6: the evaluation of a full expression can include
subexpressions that are not lexically part of it: a default argument used in a
call is an immediate subexpression of the call ([intro.execution]/3). -/
theorem defaultArg_is_immediate_subexpression (f : Fn) (c : Expr) (d : Expr) {x : Expr}
    (hx : x ∈ constituents d) : Subexpression (.call f c ExprList.nil (ExprList.ofList [d])) x :=
  .immediate (by
    have hd : x ∈ (Expr.call f c ExprList.nil (ExprList.ofList [d])).defaultsConstituents :=
      List.mem_flatMap.mpr ⟨d, List.mem_singleton.mpr rfl, hx⟩
    simp only [immediateSubexpressions, Expr.implicitCalls_call, Expr.captureInitializations_call,
      Expr.defaultMemberInitializersUsed_call, List.mem_append, hd, or_true, true_or])

/-! ## [intro.execution]/7 Side effects and evaluations -/

/-- [intro.execution]/7: the kinds of side effects. -/
inductive SideEffect where
  /-- Reading an object designated by a `volatile` glvalue ([basic.lval]). -/
  | volatileRead (obj : Loc)
  /-- Modifying an object. -/
  | modify (obj : Loc)
  /-- Producing an injected declaration ([expr.const.reflect]). -/
  | injectedDeclaration
  /-- Calling a library I/O function. -/
  | libraryIOCall (fn : Fn)
  /-- Calling a function that performs any of the above operations. -/
  | callPerformingSideEffects (fn : Fn)
  deriving Repr, DecidableEq, Inhabited

/-- [intro.execution]/7: an evaluation is a value computation (including
determining the identity of an object for glvalue evaluation and fetching a
value for prvalue evaluation) or the initiation of a side effect. -/
inductive Evaluation where
  /-- Value computation of expression `e`; `glvalue = true` if it determines
    the identity of an object, otherwise it fetches the value of `loc`. -/
  | valueComputation (e : Expr) (glvalue : Bool) (loc : Option Loc)
  /-- Initiation of a side effect. -/
  | sideEffect (se : SideEffect)
  deriving Repr, Inhabited

/-- Whether an evaluation initiates a side effect. -/
def Evaluation.isSideEffect : Evaluation → Bool
  | .sideEffect _ => true
  | _ => false

/-- Whether an evaluation is a value computation. -/
def Evaluation.isValueComputation : Evaluation → Bool
  | .valueComputation _ _ _ => true
  | _ => false

/-- The memory location a side effect modifies, if any. -/
def SideEffect.location : SideEffect → Option Loc
  | .volatileRead l | modify l => some l
  | _ => none

/-- [intro.execution]/7: the side effect of a library I/O call or a volatile
access is complete when the call returns or the access is evaluated, even if
the external actions it implies have not completed. -/
structure EffectStatus where
  /-- The side effect is complete. -/
  completed : Bool
  /-- External actions implied by the side effect have completed. -/
  externalActionsCompleted : Bool
  deriving Repr, DecidableEq

/-- The status when the call returns / the access is evaluated. -/
def EffectStatus.onReturn : EffectStatus := ⟨true, false⟩

theorem onReturn_completed : EffectStatus.onReturn.completed := rfl

/-! ## [intro.execution]/8 Sequenced before -/

/-- [intro.execution]/8: "sequenced before" is an asymmetric, transitive,
pair-wise relation between evaluations executed by a single thread which
induces a strict order among those evaluations. -/
structure Sequencing (E : Type) where
  seqBefore : E → E → Prop
  asymmetric : ∀ a b, seqBefore a b → ¬ seqBefore b a
  transitive : ∀ a b c, seqBefore a b → seqBefore b c → seqBefore a c

/-- Reflexive-transitive closure of the sequencing relation. -/
inductive Sequencing.Seq (S : Sequencing E) : E → E → Prop where
  | refl (a : E) : S.Seq a a
  | step {a b c : E} : S.Seq a b → S.seqBefore b c → S.Seq a c

namespace Sequencing

theorem Seq.trans (S : Sequencing E) {a b c : E} : S.Seq a b → S.Seq b c → S.Seq a c := by
  intro h₁ h₂
  induction h₂ with
  | refl => exact h₁
  | step _ hbc ih => exact Sequencing.Seq.step ih hbc

theorem Seq.single (S : Sequencing E) {a b : E} (h : S.seqBefore a b) : S.Seq a b :=
  .step (.refl a) h

/-- Sequenced before never holds between an evaluation and itself. -/
theorem irreflexive (S : Sequencing E) (a : E) : ¬ S.seqBefore a a := fun h => S.asymmetric a a h h

/-- Sequenced before is transitive and irreflexive. -/
theorem trans_ne (S : Sequencing E) {a b c : E} (h₁ : S.seqBefore a b) (h₂ : S.seqBefore b c) :
    S.seqBefore a c ∧ a ≠ c :=
  ⟨S.transitive a b c h₁ h₂, fun h => S.irreflexive a (h ▸ S.transitive a b c h₁ h₂)⟩

/-- No evaluation is `Seq`-before one that is sequenced before it. -/
theorem Seq.not_after (S : Sequencing E) {a b : E} (h : S.Seq a b) : ¬ S.seqBefore b a := by
  induction h with
  | refl => exact S.irreflexive _
  | step _ hbc ih => exact fun h => ih (S.transitive _ _ _ hbc h)

/-- The closure `Seq` is antisymmetric. -/
theorem Seq.antisymm (S : Sequencing E) {a b : E} (h₁ : S.Seq a b) (h₂ : S.Seq b a) : a = b := by
  induction h₁ with
  | refl => rfl
  | step hab hbc ih =>
    have hba : S.Seq _ a := Sequencing.Seq.trans S (Sequencing.Seq.single S hbc) h₂
    have hab' : a = _ := ih hba
    subst hab'
    exact absurd hbc (Sequencing.Seq.not_after S h₂)

/-- [intro.execution]/8: `A` and `B` are unsequenced. -/
def unsequenced (S : Sequencing E) (a b : E) : Prop := ¬ S.Seq a b ∧ ¬ S.Seq b a

/-- Unsequenced evaluations are distinct. -/
theorem unsequenced_ne (S : Sequencing E) {a b : E} (h : S.unsequenced a b) : a ≠ b := by
  intro rfl; exact h.1 (.refl a)

/-- [intro.execution]/8: `A` and `B` are indeterminately sequenced: either
`A` is sequenced before `B` or `B` before `A`, but it is unspecified which. -/
def indeterminatelySequenced (S : Sequencing E) (a b : E) : Prop := S.Seq a b ∨ S.Seq b a

/-- If two evaluations are indeterminately sequenced they are not unsequenced. -/
theorem indeterminatelySequenced_not_unsequenced (S : Sequencing E) {a b : E}
    (h : S.indeterminatelySequenced a b) : ¬ S.unsequenced a b := by
  rintro ⟨h₁, h₂⟩
  cases h with
  | inl h => exact h₁ h
  | inr h => exact h₂ h

/-- Indeterminately sequenced distinct evaluations are sequenced in exactly one
direction. -/
theorem indeterminatelySequenced_unique (S : Sequencing E) {a b : E} (hne : a ≠ b)
    (h : S.indeterminatelySequenced a b) :
    (S.Seq a b ∧ ¬ S.Seq b a) ∨ (S.Seq b a ∧ ¬ S.Seq a b) := by
  cases h with
  | inl h => exact Or.inl ⟨h, fun h' => hne (Sequencing.Seq.antisymm S h h')⟩
  | inr h => exact Or.inr ⟨h, fun h' => hne (Sequencing.Seq.antisymm S h' h)⟩

/-- [intro.execution]/8: expression `X` is sequenced before expression `Y` if
every value computation and side effect of `X` is sequenced before every value
computation and side effect of `Y`. -/
def exprSequencedBefore (S : Sequencing E) (evalsOf : Expr → List E) (x y : Expr) : Prop :=
  ∀ a ∈ evalsOf x, ∀ b ∈ evalsOf y, S.seqBefore a b

/-- Expression-level sequencing is asymmetric for expressions with evaluations. -/
theorem exprSequencedBefore_asymmetric (S : Sequencing E) (evalsOf : Expr → List E)
    {x y : Expr} (hx : ∃ a, a ∈ evalsOf x) (hy : ∃ b, b ∈ evalsOf y)
    (h : S.exprSequencedBefore evalsOf x y) : ¬ S.exprSequencedBefore evalsOf y x := by
  obtain ⟨b, hb⟩ := hy
  obtain ⟨a, ha⟩ := hx
  exact fun h' => S.asymmetric a b (h a ha b hb) (h' b hb a ha)

/-- Expression-level sequencing is transitive through an expression with
evaluations. -/
theorem exprSequencedBefore_trans (S : Sequencing E) (evalsOf : Expr → List E)
    {x y z : Expr} (h₁ : S.exprSequencedBefore evalsOf x y)
    (h₂ : S.exprSequencedBefore evalsOf y z) {b : E} (hb : b ∈ evalsOf y) :
    S.exprSequencedBefore evalsOf x z :=
  fun a ha c hc => S.transitive a b c (h₁ a ha b hb) (h₂ b hb c hc)

end Sequencing

/-! ## [intro.execution]/9 Sequencing of full expressions -/

/-- [intro.execution]/9: every value computation and side effect of a full
expression is sequenced before every value computation and side effect of the
next full expression to be evaluated. A chain lists the evaluations of
consecutive full expressions (each nonempty). -/
inductive SeqChain (S : Sequencing E) : List (List E) → Prop where
  | nil : SeqChain S []
  | single (f : List E) : SeqChain S [f]
  | cons {f g : List E} {rest : List (List E)} (hf : f ≠ []) (hg : g ≠ [])
      (h : ∀ a ∈ f, ∀ b ∈ g, S.seqBefore a b) : SeqChain S (g :: rest) → SeqChain S (f :: g :: rest)

/-- In a chain, every evaluation of an earlier full expression is sequenced
(before, transitively) every evaluation of a later one. -/
theorem SeqChain.all_before (S : Sequencing E) :
    ∀ fs, SeqChain S fs → ∀ i j, i < j → j < fs.length →
      ∀ a ∈ fs[i]!, ∀ b ∈ fs[j]!, S.Seq a b := by
  intro fs
  induction fs with
  | nil => intro _ _ _ _ hlen _ _ _ _; exact absurd hlen (Nat.not_lt_zero _)
  | cons f rest ih =>
    intro hchain i j hij hlen a ha b hb
    cases hchain with
    | single =>
      have h1 : j < 1 := by simpa using hlen
      omega
    | @cons _ g rest _ hg hcons hrest =>
      cases i with
      | zero =>
        cases j with
        | zero => simp at hij
        | succ j' =>
          have hb' : b ∈ (g :: rest)[j']! := by simpa using hb
          obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil g hg
          have prev : S.Seq a c := Sequencing.Seq.step (.refl a) (hcons a ha c hc)
          cases j' with
          | zero =>
            have hbg : b ∈ g := by simpa using hb'
            exact Sequencing.Seq.step (.refl a) (hcons a ha b hbg)
          | succ j'' =>
            have later : S.Seq c b :=
              ih hrest 0 (Nat.succ j'') (Nat.zero_lt_succ _) (by simp at hlen ⊢ <;> omega) c hc b hb'
            exact Sequencing.Seq.trans S prev later
      | succ i' =>
        have hij' : i' < j - 1 := by omega
        have hb' : b ∈ (g :: rest)[j - 1]! := by
          have : (g :: rest)[j - 1]! = (f :: g :: rest)[j]! := by
            cases j with
            | zero => simp at hij
            | succ j' => simp
          rw [this]; exact hb
        exact ih hrest i' (j - 1) hij' (by simp at hlen ⊢ <;> omega) a ha b hb'

/-! ## [intro.execution]/10 Unsequenced evaluations and undefined behavior -/

/-- An evaluation of an expression that touches a memory location: a value
computation using the value of the object, a side effect (modification), or
the start or end of the lifetime of an object. -/
inductive Event where
  | read (l : Loc)
  | write (l : Loc)
  | lifetimeStart (l : Loc)
  | lifetimeEnd (l : Loc)
  deriving Repr, DecidableEq, Inhabited

/-- Identifier of an event within an expression: the path of operand indices
leading to it (`[]` is the node's own event). -/
abbrev EventId := List Nat

/-- The evaluations of an expression with sequencing edges between them. The
edges record the per-operator rules of [expr] that the draft refers to by
"except where noted": operands of other operators and function arguments are
unsequenced ([intro.execution]/10); the comma operator sequences its operands
([expr.comma]/1); in a simple assignment the right operand is sequenced before
the left ([expr.ass]/5); the value computation of a postfix `++` is sequenced
before its side effect ([expr.post.incr]/1). -/
structure EventGraph where
  events : List (EventId × Event)
  edges : List (EventId × EventId)
  deriving Repr, DecidableEq, Inhabited

/-- Offset the identifiers of a child's events by its index among the operands. -/
def EventGraph.prefix (i : Nat) (g : EventGraph) : EventGraph where
  events := g.events.map (fun (p, e) => (i :: p, e))
  edges := g.edges.map (fun (a, b) => (i :: a, i :: b))

/-- Concatenation of two event graphs. -/
def EventGraph.append (g h : EventGraph) : EventGraph :=
  ⟨g.events ++ h.events, g.edges ++ h.edges⟩

mutual
  /-- The events and sequencing edges of a list of operands, each offset by
  its position. -/
  def eventGraphs : Nat → ExprList → EventGraph
    | _, .nil => ⟨[], []⟩
    | i, .cons m ms => EventGraph.append (m.eventGraph.prefix i) (eventGraphs (i + 1) ms)

  def Expr.eventGraph : Expr → EventGraph
    | .lit _ => ⟨[], []⟩
    | e@(.var _) => { events := (e.locOf).map (fun l => [([], .read l)]) |>.getD [], edges := [] }
    | e@(.member _ _) => { events := (e.locOf).map (fun l => [([], .read l)]) |>.getD [], edges := [] }
    | .paren e => e.eventGraph
    | .postInc e =>
        let g := e.eventGraph
        let w := (e.locOf).map (fun l => [([], .write l)]) |>.getD []
        ⟨w ++ g.events, g.events.map (fun (p, _) => (p, [])) ++ g.edges⟩
    | .assign lhs rhs =>
        let g := rhs.eventGraph.prefix 1
        let w := (lhs.locOf).map (fun l => [([0], .write l)]) |>.getD []
        ⟨w ++ g.events, g.events.map (fun (p, _) => (p, [0])) ++ g.edges⟩
    | .comma a b =>
        let ga := a.eventGraph.prefix 0
        let gb := b.eventGraph.prefix 1
        ⟨ga.events ++ gb.events,
          ga.events.flatMap (fun (p, _) => gb.events.map (fun (q, _) => (p, q))) ++
            ga.edges ++ gb.edges⟩
    | .call _ c args ds =>
        EventGraph.append (c.eventGraph.prefix 0) (EventGraph.append (eventGraphs 1 args) (eventGraphs 100 ds))
    | .new _ _ i => i.eventGraph
    | .conversion _ e => e.eventGraph
    | .initList _ es => eventGraphs 0 es
    | .braceOrEqual c => c.eventGraph
    | .lambda caps inits _ => EventGraph.append (eventGraphs 0 caps) (eventGraphs 100 inits)
    | .aggregate e ds => EventGraph.append (e.eventGraph.prefix 0) (eventGraphs 1 ds)
    | .unevaluated _ => ⟨[], []⟩
    | .binary _ a b => EventGraph.append (a.eventGraph.prefix 0) (b.eventGraph.prefix 1)
end

/-- One step of expanding a set of reached events along the edges. -/
def EventGraph.step (g : EventGraph) (vis : List EventId) : List EventId :=
  vis ++ vis.flatMap (fun v => g.edges.filterMap (fun (a, b) => if a = v then some b else none))

/-- Events reachable from `x` in at most `n` steps. -/
def EventGraph.reachableAux (g : EventGraph) : Nat → List EventId → List EventId
  | 0, vis => vis
  | n+1, vis => g.reachableAux n (g.step vis)

/-- Reflexive-transitive closure of the sequencing edges: a path visits at most
`edges.length + 1` vertices. -/
def EventGraph.reachable (g : EventGraph) (x : EventId) : List EventId :=
  g.reachableAux (g.edges.length + 1) [x]

/-- `A` is sequenced before `B` within the expression (possibly through
intermediate evaluations). -/
def EventGraph.sequencedBefore (g : EventGraph) (a b : EventId) : Bool :=
  b ∈ g.reachable a

/-- [intro.execution]/10: a side effect on a memory location, or starting or
ending the lifetime of an object in a memory location, conflicts with
another side effect on the same location, with starting or ending the lifetime
of an object whose storage `overlaps` the location, or with a value computation
using the value of an object in the same location. -/
def conflictsWith (sameLoc : Loc → Loc → Bool) (overlaps : Loc → Loc → Bool) (x y : Event) : Bool :=
  match x, y with
  | .write l, .write l' => sameLoc l l'
  | .write l, .read l' => sameLoc l l'
  | .write l, .lifetimeStart l' => sameLoc l l' || overlaps l l'
  | .write l, .lifetimeEnd l' => sameLoc l l' || overlaps l l'
  | .lifetimeStart l, .write l' => sameLoc l l' || overlaps l l'
  | .lifetimeStart l, .read l' => sameLoc l l'
  | .lifetimeStart l, .lifetimeStart l' => sameLoc l l' || overlaps l l'
  | .lifetimeStart l, .lifetimeEnd l' => sameLoc l l' || overlaps l l'
  | .lifetimeEnd l, .write l' => sameLoc l l' || overlaps l l'
  | .lifetimeEnd l, .read l' => sameLoc l l'
  | .lifetimeEnd l, .lifetimeStart l' => sameLoc l l' || overlaps l l'
  | .lifetimeEnd l, .lifetimeEnd l' => sameLoc l l' || overlaps l l'
  | _, _ => false

/- `a` and `b` are unsequenced: neither is sequenced before the other. -/
def EventGraph.unsequenced (g : EventGraph) (a b : EventId) : Bool :=
  !g.sequencedBefore a b && !g.sequencedBefore b a

/-- [intro.execution]/10: the expression has undefined behavior if a
conflicting pair of its evaluations is unsequenced (the evaluations of one
expression are executed by a single thread and are not potentially concurrent,
see [intro.multithread]). -/
def Expr.hasUnsequencedConflict (sameLoc overlaps : Loc → Loc → Bool) (e : Expr) : Bool :=
  let g := e.eventGraph
  g.events.any fun (a, x) => g.events.any fun (b, y) =>
    a ≠ b && conflictsWith sameLoc overlaps x y && g.unsequenced a b

/-- The behavior class of evaluating an expression on its own. -/
def Expr.behaviorClass (sameLoc overlaps : Loc → Loc → Bool) (e : Expr) : BehaviorClass :=
  if (e.hasUnsequencedConflict sameLoc overlaps) then .undefined else .defined

/-- Two locations are the same memory location only if identical: no unions,
no adjacent bit-fields ([intro.memory]). -/
def sameLoc (a b : Loc) : Bool := a = b

/-- Nothing overlaps beyond identity. -/
def noOverlap (a b : Loc) : Bool := a = b

/-- The members `x` and `y` of the union object `u` (location `var 100`) are the
same memory location ([intro.memory]). -/
def unionU (a b : Loc) : Bool :=
  match a, b with
  | .member (.var 100) _, .member (.var 100) _ => true
  | _, _ => a = b

/- [intro.execution]/10 example: `i = i++ + 1` is defined (the value of `i`
is incremented); the side effect of `++` is sequenced before the assignment's
side effect ([expr.post.incr], [expr.ass]). -/
#guard (Expr.assign (.var 1) (.binary "+" (.postInc (.var 1)) (.lit 1))).behaviorClass sameLoc noOverlap == .defined

/- [intro.execution]/10 example: `i = i++ + i` has undefined behavior. -/
#guard (Expr.assign (.var 1) (.binary "+" (.postInc (.var 1)) (.var 1))).behaviorClass sameLoc noOverlap == .undefined

/- [intro.execution]/10 example: `i = i + 1` is defined. -/
#guard (Expr.assign (.var 1) (.binary "+" (.var 1) (.lit 1))).behaviorClass sameLoc noOverlap == .defined

/- [intro.execution]/10 example: `i = 7, i++, i++` is defined (the comma
operator sequences its operands, [expr.comma]). -/
#guard (Expr.comma (Expr.assign (.var 1) (.lit 7)) (Expr.comma (.postInc (.var 1)) (.postInc (.var 1)))).behaviorClass sameLoc noOverlap == .defined

/-- The value of `i` after `i = 7, i++, i++`. -/
def incrTwice (i : Nat) : Nat := i + 2
#guard incrTwice 7 == 9

/- [intro.execution]/10 example: `(u.x = 1, 0) + (u.y = 2, 0)` has undefined
behavior when `x` and `y` are members of the same union `u`. -/
#guard (Expr.binary "+" (Expr.comma (Expr.assign (.member (.var 100) 1) (.lit 1)) (.lit 0)) (Expr.comma (Expr.assign (.member (.var 100) 2) (.lit 2)) (.lit 0))).behaviorClass unionU noOverlap == .undefined

/- With distinct (non-overlapping) locations the same expression is defined. -/
#guard (Expr.binary "+" (Expr.comma (Expr.assign (.member (.var 100) 1) (.lit 1)) (.lit 0)) (Expr.comma (Expr.assign (.member (.var 100) 2) (.lit 2)) (.lit 0))).behaviorClass sameLoc noOverlap == .defined

/- A lone `i++` is defined: its value computation is sequenced before its
side effect. -/
#guard (Expr.postInc (.var 1)).behaviorClass sameLoc noOverlap == .defined

/- Two unsequenced assignments to the same object have undefined behavior. -/
#guard (Expr.binary "+" (Expr.assign (.var 1) (.lit 1)) (Expr.assign (.var 1) (.lit 2))).behaviorClass sameLoc noOverlap == .undefined

/-! ## [intro.execution]/11 Sequencing of function calls -/

/-- [intro.execution]/11: when invoking a function `f`, every argument
expression and the postfix-expression designating `f` are sequenced before
every precondition assertion of the call, which are sequenced before every
expression or statement in the body of `f`, which are sequenced before every
postcondition assertion of the call. -/
structure CallSequencing (E : Type) (S : Sequencing E) where
  /-- Evaluations of the argument expressions and the postfix-expression. -/
  calleeAndArgs : List E
  preconditions : List E
  body : List E
  postconditions : List E
  args_before_pre : ∀ a ∈ calleeAndArgs, ∀ p ∈ preconditions, S.seqBefore a p
  pre_before_body : ∀ p ∈ preconditions, ∀ b ∈ body, S.seqBefore p b
  body_before_post : ∀ b ∈ body, ∀ q ∈ postconditions, S.seqBefore b q

/-- Arguments and callee are sequenced before the postconditions through the
preconditions and the body (which have evaluations). -/
theorem CallSequencing.args_before_post {E : Type} {S : Sequencing E} (c : CallSequencing E S)
    (hp : ∃ p, p ∈ c.preconditions) (hb : ∃ b, b ∈ c.body) :
    ∀ a ∈ c.calleeAndArgs, ∀ q ∈ c.postconditions, S.Seq a q := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨b, hb⟩ := hb
  intro a ha q hq
  exact Sequencing.Seq.trans S (Sequencing.Seq.single S (c.args_before_pre a ha p hp))
    (Sequencing.Seq.trans S (Sequencing.Seq.single S (c.pre_before_body p hp b hb))
      (Sequencing.Seq.single S (c.body_before_post b hb q hq)))

/-- [intro.execution]/11: if the body has an evaluation, every argument
evaluation is sequenced before every body evaluation. -/
theorem CallSequencing.args_before_body {E : Type} {S : Sequencing E} (c : CallSequencing E S)
    (hp : ∃ p, p ∈ c.preconditions) : ∀ a ∈ c.calleeAndArgs, ∀ b ∈ c.body, S.Seq a b := by
  obtain ⟨p, hp⟩ := hp
  intro a ha b hb
  exact Sequencing.Seq.trans S (Sequencing.Seq.single S (c.args_before_pre a ha p hp))
    (Sequencing.Seq.single S (c.pre_before_body p hp b hb))

/-! ## [intro.execution]/12 Function executions do not interleave -/

/-- An invocation `F` (function invocation, await-expression, or
throw-expression): its evaluations, each with the number of suspensions of
the coroutine before it; `current` is the number of suspensions so far. Only
evaluations since the previous suspension and before the next one occur within
`F`. -/
structure Invocation (E : Type) where
  evaluations : List (E × Nat)
  current : Nat
  thread : Nat

/-- [intro.execution]/12: an evaluation occurs within `F` (in the current
segment of the invocation). -/
def Invocation.occursWithin (F : Invocation E) (e : E) : Prop := (e, F.current) ∈ F.evaluations

/-- Evaluations outside `F`: not within `F`, on the same thread, in the same
signal handler (if any). -/
def OutsideInvocation (threadOf : E → Nat) (handlerOf : E → Option Nat) (F : Invocation E)
    (o : E) : Prop :=
  ¬ F.occursWithin o ∧ threadOf o = F.thread ∧ ∀ h ∈ F.evaluations, handlerOf o = handlerOf h.1

/-- [intro.execution]/12: each evaluation that does not occur within `F` but is
evaluated on the same thread and as part of the same signal handler (if any)
is either sequenced before all evaluations within `F` or sequenced after all
of them. -/
def NonInterleaving (S : Sequencing E) (threadOf : E → Nat) (handlerOf : E → Option Nat)
    (F : Invocation E) : Prop :=
  (∀ o, OutsideInvocation threadOf handlerOf F o → ∀ f, F.occursWithin f → S.seqBefore o f) ∨
  (∀ o, OutsideInvocation threadOf handlerOf F o → ∀ f, F.occursWithin f → S.seqBefore f o)

/-- An evaluation outside `F` cannot be sequenced both before an evaluation
within `F` and after another one: function executions do not interleave. -/
theorem NonInterleaving.not_both {S : Sequencing E} {threadOf handlerOf} {F : Invocation E}
    {f g : E} (hf : F.occursWithin f) (hg : F.occursWithin g) {o : E}
    (ho : OutsideInvocation threadOf handlerOf F o)
    (h : NonInterleaving S threadOf handlerOf F) :
    ¬ (S.seqBefore o f ∧ S.seqBefore g o) := by
  rintro ⟨hof, hgo⟩
  rcases h with h | h
  · exact S.asymmetric o g (h o ho g hg) hgo
  · exact S.asymmetric f o (h o ho f hf) hof

/-- An evaluation within `F` that occurs in the current segment is sequenced
before no outside evaluation that is sequenced before it. -/
theorem NonInterleaving.within_consistent {S : Sequencing E} {threadOf handlerOf} {F : Invocation E}
    {f : E} (hf : F.occursWithin f) {o : E} (ho : OutsideInvocation threadOf handlerOf F o)
    (h : NonInterleaving S threadOf handlerOf F) (hof : S.seqBefore o f) :
    ∀ g, F.occursWithin g → S.Seq o g := by
  intro g hg
  rcases h with h | h'
  · exact Sequencing.Seq.single S (h o ho g hg)
  · exact absurd (h' o ho f hf) (S.asymmetric o f hof)

/-! ## [intro.execution]/13–14 Implicit function calls -/

/-- [intro.execution]/13: contexts that cause evaluation of a function call
without function-call syntax. -/
inductive ImplicitCallContext where
  /-- A new-expression invokes one or more allocation and constructor
  functions ([expr.new]). -/
  | newExpression
  /-- Invocation of a conversion function ([class.conv.fct]) can arise without
  function call syntax. -/
  | conversionFunction
  deriving Repr, DecidableEq, Inhabited

mutual
  /-- Function invocations in a list of operands. -/
  def invocationsOfList : ExprList → List (Fn × List Expr)
    | .nil => []
    | .cons h t => invocationsOf h ++ invocationsOfList t

  /-- The function invocations of an expression, including the implicit ones
  ([intro.execution]/13): the explicit call with its callee and arguments, the
  implicit calls of a new-expression and of a conversion function, and the
  invocations within the operands. -/
  def invocationsOf : Expr → List (Fn × List Expr)
    | .call f p args ds =>
        (f, p :: (args.toList ++ ds.toList)) :: (invocationsOf p ++ invocationsOfList args ++ invocationsOfList ds)
    | .new allocs ctors i => ((allocs ++ ctors).map (fun f => (f, []))) ++ invocationsOf i
    | .conversion (some f) e => (f, [e]) :: invocationsOf e
    | .conversion none e => invocationsOf e
    | .initList _ es => invocationsOfList es
    | .braceOrEqual c => invocationsOf c
    | .lambda caps inits _ => invocationsOfList caps ++ invocationsOfList inits
    | .aggregate e ds => invocationsOf e ++ invocationsOfList ds
    | .unevaluated e => invocationsOf e
    | .postInc e => invocationsOf e
    | .assign l r => invocationsOf l ++ invocationsOf r
    | .binary _ a b => invocationsOf a ++ invocationsOf b
    | .comma a b => invocationsOf a ++ invocationsOf b
    | .member e _ => invocationsOf e
    | .paren e => invocationsOf e
    | .lit _ => []
    | .var _ => []
end

/- [intro.execution]/13 example: a new-expression invokes allocation and
constructor functions; a conversion invokes a conversion function. -/
#guard ((invocationsOf (Expr.new [1] [2] (.lit 0))).map Prod.fst) == [1, 2]
#guard ((invocationsOf (Expr.conversion (some 7) (.var 1))).map Prod.fst) == [7]

/-- [intro.execution]/14: the sequencing constraints on a called function are
features of the function calls as evaluated, regardless of the syntax of the
expression that calls the function: an implicit call through a conversion and
an explicit call give rise to the same invocations. -/
theorem invocations_convert (f : Fn) (e : Expr) :
    invocationsOf (.conversion (some f) e) = (f, [e]) :: invocationsOf e := rfl

theorem invocations_explicit (f : Fn) (e : Expr) :
    invocationsOf (.call f e ExprList.nil ExprList.nil) = (f, [e]) :: invocationsOf e := by
  simp only [invocationsOf, invocationsOfList, List.append_nil, ExprList.toList]


/-! ## [intro.execution]/15 Signal handler executed by `std::raise` -/

/-- [intro.execution]/15: if a signal handler is executed as a result of a call
to `std::raise`, the execution of the handler is sequenced after the invocation
of `std::raise` and before its return. -/
structure RaiseSequencing (E : Type) (S : Sequencing E) where
  raiseInvocation : E
  raiseReturn : E
  handlerEvaluations : List E
  after_invocation : ∀ h ∈ handlerEvaluations, S.seqBefore raiseInvocation h
  before_return : ∀ h ∈ handlerEvaluations, S.seqBefore h raiseReturn

/-- The invocation of `std::raise` is sequenced before its return. -/
theorem RaiseSequencing.invocation_before_return (r : RaiseSequencing E S)
    (h : ∃ x, x ∈ r.handlerEvaluations) : S.seqBefore r.raiseInvocation r.raiseReturn := by
  obtain ⟨x, hx⟩ := h
  exact S.transitive _ _ _ (r.after_invocation x hx) (r.before_return x hx)

/-! ## [intro.execution]/16 Evaluation as a core constant expression -/

mutual
  /-- Lexical (pre-order) order of the expressions in a list of operands. -/
  def lexicalOrderList : ExprList → List Expr
    | .nil => []
    | .cons h t => lexicalOrder h ++ lexicalOrderList t

  /-- Lexical (pre-order) order of the expressions of a tree. -/
  def lexicalOrder : Expr → List Expr
    | .call f p args ds => .call f p args ds :: (lexicalOrder p ++ lexicalOrderList args ++ lexicalOrderList ds)
    | .new a c i => .new a c i :: lexicalOrder i
    | .conversion f e => .conversion f e :: lexicalOrder e
    | .initList b es => .initList b es :: lexicalOrderList es
    | .braceOrEqual c => .braceOrEqual c :: lexicalOrder c
    | .lambda caps inits body => .lambda caps inits body :: (lexicalOrderList caps ++ lexicalOrderList inits)
    | .aggregate e ds => .aggregate e ds :: (lexicalOrder e ++ lexicalOrderList ds)
    | .unevaluated e => .unevaluated e :: lexicalOrder e
    | .postInc e => .postInc e :: lexicalOrder e
    | .assign l r => .assign l r :: (lexicalOrder l ++ lexicalOrder r)
    | .binary o a b => .binary o a b :: (lexicalOrder a ++ lexicalOrder b)
    | .comma a b => .comma a b :: (lexicalOrder a ++ lexicalOrder b)
    | .member e f => .member e f :: lexicalOrder e
    | .paren e => .paren e :: lexicalOrder e
    | .lit v => [.lit v]
    | .var v => [.var v]
end

/-- [intro.execution]/16: during the evaluation as a core constant expression,
otherwise unsequenced or indeterminately sequenced evaluations of operands
are evaluated in lexical order. -/
structure ConstantEvaluationOrder (S : Sequencing E) (evalsOf : Expr → List E) where
  /-- Consecutive expressions in lexical order are sequenced in that order. -/
  lexical : ∀ e : Expr, ∀ p ∈ (lexicalOrder e).zip (lexicalOrder e |>.tail),
      S.exprSequencedBefore evalsOf p.1 p.2

/-- The argument expressions of a call in evaluation order. -/
def evaluationOrderOfCall : Expr → List Expr
  | Expr.call _ p args ds => p :: (args.toList ++ ds.toList)
  | _ => []

/- [intro.execution]/16: for a function call, default arguments are evaluated in
the order as if an argument were present for the corresponding parameter. -/
#guard (evaluationOrderOfCall (.call 3 (.var 0) (ExprList.ofList [.lit 1]) (ExprList.ofList [.lit 2, .lit 3]))).length == 4

end CppStd.Basic.Part05
