import CppStd.Statements.Part01.Syntax
import CppStd.Core

/-!
# Execution of statements ([stmt.pre]/1, [stmt.jump.general])

A big-step execution relation for statements in continuation-passing style.
The surrounding function provides a continuation `K : Result St → Prop`;
`Steps H s K σ` holds when executing `s` from state `σ` (with the hooks
`H` describing expressions and declarations) ends in a result that
satisfies `K`. Constructs that intercept `break`/`continue` ([stmt.break],
[stmt.cont]) do so by passing an intercepting continuation to their
substatement, so one relation handles sequencing, selection, iteration
and jumps uniformly. Loops re-enter their own statement after an
iteration (with the init-statement replaced by a no-op where it must not
run again), which is also how control entering a loop body at a label
resumes the loop.
-/

namespace CppStd.Statements.Part01

/-- How a statement finishes ([stmt.pre]/1, [stmt.jump.general]/2).
Besides normal completion, control can leave a statement through
`break`/`continue` with an optional label, `return`/`co_return`, or a
`goto` that has not yet been resolved to a label. -/
inductive Result (St : Type) where
  /-- The statement completed; execution continues in sequence. -/
  | normal (σ : St)
  /-- A `break` with the given (optional) label is pending. -/
  | brk (label : Option Identifier) (σ : St)
  /-- A `continue` with the given (optional) label is pending. -/
  | cont (label : Option Identifier) (σ : St)
  /-- A `return`/`co_return` whose operand (if any) has been evaluated. -/
  | ret (σ : St)
  /-- A `goto` whose target has not been resolved yet. -/
  | goto (target : Identifier) (σ : St)

/-- The state a result carries: the state the statement ended in. -/
def Result.state : Result St → St
  | .normal σ | .brk _ σ | .cont _ σ | .ret σ | .goto _ σ => σ

/-- Whether a result is normal completion. -/
def Result.isNormal : Result St → Bool
  | .normal _ => true
  | _ => false

/-- A result that is normal is the normal result of its state. -/
theorem Result.eq_normal_of_isNormal {St : Type} {r : Result St} (h : r.isNormal = true) :
    r = .normal r.state := by
  cases r with
  | normal σ => rfl
  | _ => simp [Result.isNormal] at h


/-- Whether a result leaves every enclosing statement: `break`/`continue`
with a label ([stmt.break]/1, [stmt.cont]/1), `return`, `co_return` or
`goto`. -/
def Result.isExit : Result St → Bool
  | .normal _ => false
  | .brk none _ => false
  | .cont none _ => false
  | _ => true

/-- Hooks that the statements clause needs from other clauses: expression
evaluation and conversions ([expr], [conv]), constant expressions
([expr.const]), declarations ([dcl]), and the range-based `for` and
expansion machinery ([stmt.ranged]/2, [stmt.expand]/2). Everything is
`Option`-valued so that an ill-formed evaluation can be represented. -/
structure Hooks (E D St V : Type) where
  /-- Evaluates an expression ([expr]): a new state and its value. -/
  eval : E → St → Option (St × V)
  /-- Contextual conversion to `bool` ([conv.general]/3). -/
  toBool : V → Option Bool
  /-- Evaluates a constant expression ([expr.const]); used for `case`
  labels. -/
  constValue : E → Option V
  /-- Equality of the values of constant expressions ([expr.eq]). -/
  valuesEqual : V → V → Option Bool
  /-- Declares the variable of a `condition` declaration, initializes it
  from its `brace-or-equal-initializer` and yields its value, which is
  the value of the decision variable ([stmt.pre]/5, [dcl.decl]). -/
  initCondition : D → St → Option (St × V)
  /-- Declares and initializes a `for-range-declaration` from a
  `for-range-initializer` ([stmt.ranged]/2.1, [stmt.expand]/2). -/
  initRange : D → Operand E → St → Option St
  /-- One step of a range loop: the next state and whether another
  element is available ([stmt.ranged]/2.2–2.3). -/
  rangeStep : St → Option (St × Bool)
  /-- Executes an expansion-statement's compound-statement once per
  expansion ([stmt.expand]/2); the hook receives the body. -/
  expansionRuns : D → Operand E → List (Stmt E D) → St → Option St
  /-- Declares (and initializes) the variable of a `declaration-statement`
  ([stmt.dcl]/3). -/
  declare : D → St → Option St
  /-- Evaluates the `conditional-expression` of a `contract_assert`
  ([stmt.contract.assert]/1) in the current state. -/
  evalPredicate : E → St → Option Bool
  /-- Invokes the contract-violation handler ([basic.contract.eval]). -/
  onViolation : St → Option St

/-- The value of a condition ([stmt.pre]/5–7): an expression is
evaluated; a `condition-declaration` (including a structured binding)
declares its variable, initialized from its initializer, and the declared
variable is the decision variable. -/
def condValue (H : Hooks E D St V) (c : Condition E D) (σ : St) : Option (St × V) :=
  match c with
  | .expr e => H.eval e σ
  | .decl d => H.initCondition d σ
  | .structured d => H.initCondition d σ

/-- The `init-statement` of a statement that has an optional one (`none`
is the null statement). -/
def initStmtOrSkip (i : Option (InitStatement E D)) : Stmt E D :=
  match i with
  | none => .expr [] none
  | some i => i.toStmt

/-- The declaration of a `for-range-declaration`, whichever form it takes. -/
def ForRangeDecl.decl : ForRangeDecl D → D
  | .declarator d => d
  | .structured d => d

mutual
/-- The first `case` label in `s` whose constant expression satisfies
`p`, in statement order ([stmt.switch]/2: "the first such `case`"). A
nested `switch` statement's labels belong to it, not to the enclosing
one ([stmt.label]/3, [stmt.switch]/2). -/
def firstCaseLabel : Stmt E D → (E → Bool) → Option (Label E)
  | .labeled (.case _ e) _, p => if p e then some (.case [] e) else none
  | .labeled _ s, p => firstCaseLabel s p
  | .block _ ss _, p => firstCaseLabelSeq ss p
  | .ifStmt _ _ _ _ t e, p =>
      (firstCaseLabel t p).orElse (fun _ => match e with | some e => firstCaseLabel e p | none => none)
  | .constevalIf _ _ _ _, _ => none
  | .switch _ _ _ _, _ => none
  | .whileStmt _ _ b, p => firstCaseLabel b p
  | .doWhile _ b _, p => firstCaseLabel b p
  | .forStmt _ _ _ _ b, p => firstCaseLabel b p
  | _, _ => none

/-- `firstCaseLabel` over a `statement-seq`. -/
def firstCaseLabelSeq : StmtList E D → (E → Bool) → Option (Label E)
  | .nil, _ => none
  | .cons s ss, p => (firstCaseLabel s p).orElse (fun _ => firstCaseLabelSeq ss p)

/-- The first `default` label in `s`, in statement order ([stmt.switch]/2). -/
def firstDefaultLabel : Stmt E D → Option (Label E)
  | .labeled (.default _) _ => some (Label.default [])
  | .labeled _ s => firstDefaultLabel s
  | .block _ ss _ => firstDefaultLabelSeq ss
  | .ifStmt _ _ _ _ t e =>
      (firstDefaultLabel t).orElse (fun _ => match e with | some e => firstDefaultLabel e | none => none)
  | .constevalIf _ _ _ _ => none
  | .switch _ _ _ _ => none
  | .whileStmt _ _ b => firstDefaultLabel b
  | .doWhile _ b _ => firstDefaultLabel b
  | .forStmt _ _ _ _ b => firstDefaultLabel b
  | _ => none

/-- `firstDefaultLabel` over a `statement-seq`. -/
def firstDefaultLabelSeq : StmtList E D → Option (Label E)
  | .nil => none
  | .cons s ss => (firstDefaultLabel s).orElse (fun _ => firstDefaultLabelSeq ss)


end

/-- The statement to execute when control enters `s` at the first label
satisfying `p`: the remainder of `s` from that label on, wrapped in the
iteration statements whose control flow must continue after it (a loop
is resumed after the remainder of its body; a `for` statement does not
re-run its init-statement; the condition of a `do` statement is still
tested). `none` if no label of `s` satisfies `p`, or if the label is in
a statement that cannot be entered: a range-based `for` or expansion
statement (its hidden variables have non-vacuous initialization,
[stmt.dcl]/3, [stmt.ranged]/1), a `try` block, or the
compound-statement of an `if consteval` (a single immediate invocation,
[stmt.if]/4). -/
def enter : Stmt E D → (Label E → Bool) → Option (Stmt E D)
  | .labeled l s, p => if p l then some s else (enter s p).map (fun s' => .labeled l s')
  | .block a ss _, p =>
      match enterSeq ss p with
      | some (s', rest) => some (.block a (.cons s' rest) [])
      | none => none
  | .ifStmt _ _ _ _ t e, p =>
      (enter t p).orElse (fun _ => match e with | some e => enter e p | none => none)
  | .constevalIf _ _ _ _, _ => none
  | .switch _ _ _ _, _ => none
  | .whileStmt a c b, p => (enter b p).map (fun b' => .whileStmt a c b')
  | .doWhile a b e, p => (enter b p).map (fun b' => .doWhile a b' e)
  | .forStmt a _ c e b, p => (enter b p).map (fun b' => .forStmt a (.exprStmt none) c e b')
  | _, _ => none
where
  /-- `enter` on a `statement-seq`: the first statement with a matching
  label, entered, together with the statements following it. -/
  enterSeq : StmtList E D → (Label E → Bool) → Option (Stmt E D × StmtList E D)
    | .nil, _ => none
    | .cons s ss, p =>
        match enter s p with
        | some s' => some (s', ss)
        | none => match enterSeq ss p with
          | some (s'', rest) => some (s'', .cons s rest)
          | none => none

/-- Whether a `case` label's constant expression compares equal to `v`
([expr.eq] on constant expressions). -/
def caseMatches (H : Hooks E D St V) (v : V) (e : E) : Bool :=
  (H.constValue e).bind (H.valuesEqual v) = some true

/-- Selects where the `switch` body `b` transfers control to for the
condition value `v`: the first `case` label whose constant expression
compares equal to `v`, otherwise the first `default`, otherwise `none`
([stmt.switch]/2). Returns the body entered at that label. -/
def selectLabel (H : Hooks E D St V) (b : Stmt E D) (v : V) : Option (Stmt E D) :=
  match firstCaseLabel b (caseMatches H v) with
  | some _ => enter b (fun l => match l with | .case _ e => caseMatches H v e | _ => false)
  | none => match firstDefaultLabel b with
    | some _ => enter b (fun l => match l with | .default _ => true | _ => false)
    | none => none

/-- Evaluates the expressions of a `braced-init-list` in order. -/
def evalAll (H : Hooks E D St V) : List E → St → Option St
  | [], σ => some σ
  | e :: es, σ => match H.eval e σ with
    | some (σ', _) => evalAll H es σ'
    | none => none

/-- The operand of `return`/`co_return`: `none` leaves the state
unchanged; an expression or a `braced-init-list` is evaluated
([stmt.return]/2, [dcl.init]). -/
def operandResult (H : Hooks E D St V) (o : Option (Operand E)) (σ σ' : St) : Prop :=
  match o with
  | none => σ' = σ
  | some (.expr e) => (H.eval e σ).map Prod.fst = some σ'
  | some (.braced es) => evalAll H es σ = some σ'

variable {E D St V : Type}

/-- The condition test of a `for` statement ([stmt.for]/1): the state to
run the body from, or `none` when the loop is finished. -/
def forCond (H : Hooks E D St V) (c : Option (Condition E D)) (σ : St) : Option St :=
  match c with
  | none => some σ
  | some c => match condValue H c σ with
    | some (σ₁, v) => match H.toBool v with
      | some true => some σ₁
      | _ => none
    | none => none

mutual

/-- Execution of a `statement-seq` ([stmt.block]/1): each statement runs
from the state the previous one ended in; a non-normal result ends the
sequence immediately ([stmt.pre]/1: "Except as indicated, statements
are executed in sequence"). -/
inductive StepsSeq : Hooks E D St V → StmtList E D → St → Result St → Prop where
  /-- An empty `statement-seq` does nothing. -/
  | nil (H) (σ) : StepsSeq H .nil σ (.normal σ)
  /-- A statement completing normally is followed by the rest of the
  sequence. -/
  | cons (H) (σ) (s) (ss) (σ') (r) :
      Steps H s σ (.normal σ') → StepsSeq H ss σ' r → StepsSeq H (.cons s ss) σ r
  /-- A statement ending with a jump ends the sequence with that result. -/
  | consJump (H) (σ) (s) (ss) (r) : Steps H s σ r → r.isNormal = false → StepsSeq H (.cons s ss) σ r

/-- Big-step execution of a statement: `Steps H s σ r` holds when `s`,
executed from state `σ` with the hooks `H`, ends with the result `r`.
Loops re-enter their own statement after an iteration (with the
init-statement replaced by a no-op where it must not run again), which is
also how control entering a loop body at a label resumes the loop. -/
inductive Steps : Hooks E D St V → Stmt E D → St → Result St → Prop where
  /-- A label has no effect on execution ([stmt.label]/1). -/
  | labeled (H) (l) (s) (σ) (r) : Steps H s σ r → Steps H (.labeled l s) σ r
  /-- `expression ;`: the expression is a discarded-value expression
  ([stmt.expr]/1); its side effects are complete before the next
  statement. -/
  | expr (H) (a) (e) (σ) (σ') (v) :
      H.eval e σ = some (σ', v) → Steps H (.expr a (some e)) σ (.normal σ')
  /-- The null statement does nothing ([stmt.expr]/1). -/
  | exprNone (H) (a) (σ) : Steps H (.expr a none) σ (.normal σ)
  /-- A compound-statement executes its `statement-seq`; a trailing
  `label-seq` labels a null statement that is not reached from within the
  block, so it adds nothing ([stmt.block]/1). -/
  | block (H) (a) (ss) (ls) (σ) (r) : StepsSeq H ss σ r → Steps H (.block a ss ls) σ r
  /-- `if` with an init-statement: the init-statement runs first; the
  condition (and a variable it declares) is in scope in the substatements
  ([stmt.select.general]/1, [stmt.select.general]/2). -/
  | ifInit (H) (a) (cx) (i) (c) (t) (e) (σ) (σ') (r) :
      Steps H i.toStmt σ (.normal σ') → Steps H (.ifStmt a cx none c t e) σ' r →
      Steps H (.ifStmt a cx (some i) c t e) σ r
  /-- `if`: the condition yields `true` and the first substatement is
  executed ([stmt.if]/1). -/
  | ifTrue (H) (a) (cx) (c) (t) (e) (σ) (σ₁) (v) (r) :
      condValue H c σ = some (σ₁, v) → H.toBool v = some true → Steps H t σ₁ r →
      Steps H (.ifStmt a cx none c t e) σ r
  /-- `if`: the condition yields `false` and the second substatement is
  executed ([stmt.if]/1). -/
  | ifFalse (H) (a) (cx) (c) (t) (e) (σ) (σ₁) (v) (r) :
      condValue H c σ = some (σ₁, v) → H.toBool v = some false → Steps H e σ₁ r →
      Steps H (.ifStmt a cx none c t (some e)) σ r
  /-- `if` without `else`: a `false` condition executes nothing. -/
  | ifNoElse (H) (a) (cx) (c) (t) (σ) (σ₁) (v) :
      condValue H c σ = some (σ₁, v) → H.toBool v = some false →
      Steps H (.ifStmt a cx none c t none) σ (.normal σ₁)
  /-- `if consteval`: the compound-statement is an immediate invocation
  ([expr.const]); at run time the branch is fixed, so it is executed
  unconditionally ([stmt.if]/4). -/
  | constevalThen (H) (a) (t) (e) (σ) (r) : StepsSeq H t σ r → Steps H (.constevalIf a false t e) σ r
  /-- `if not consteval` without `else` does nothing ([stmt.if]/4). -/
  | constevalElseNone (H) (a) (t) (σ) : Steps H (.constevalIf a true t none) σ (.normal σ)
  /-- `if not consteval` with `else` executes the second substatement
  ([stmt.if]/4). -/
  | constevalElse (H) (a) (t) (e) (σ) (r) : Steps H e σ r → Steps H (.constevalIf a true t (some e)) σ r
  /-- `switch`: the init-statement (if any) runs; then control passes to
  the statement labeled by the `case` matching the condition value (or
  `default`) and continues through the end of the body, where a plain
  `break` leaves the switch ([stmt.switch]/2, [stmt.switch]/5). With no
  matching label nothing more is executed ([stmt.switch]/2). -/
  | switchEnter (H) (a) (i) (c) (b) (σ) (σ') (σ₁) (v) (rest) (r) :
      Steps H (initStmtOrSkip i) σ (.normal σ') → condValue H c σ' = some (σ₁, v) →
      selectLabel H b v = some rest → Steps H rest σ₁ r →
      Steps H (.switch a i c b) σ (match r with | .brk none σ'' => .normal σ'' | r => r)
  /-- A `switch` whose condition value matches no label completes normally
  ([stmt.switch]/2). -/
  | switchNoMatch (H) (a) (i) (c) (b) (σ) (σ') (σ₁) (v) :
      Steps H (initStmtOrSkip i) σ (.normal σ') → condValue H c σ' = some (σ₁, v) →
      selectLabel H b v = none →
      Steps H (.switch a i c b) σ (.normal σ₁)
  /-- `while`: a `true` condition executes the body; on normal completion
  the loop repeats ([stmt.while]/1). -/
  | while (H) (a) (c) (b) (σ) (σ₁) (v) (σ') (r) :
      condValue H c σ = some (σ₁, v) → H.toBool v = some true →
      Steps H b σ₁ (.normal σ') → Steps H (.whileStmt a c b) σ' r →
      Steps H (.whileStmt a c b) σ r
  /-- `while`: a plain `continue` in the body jumps to the condition
  ([stmt.cont]/2). -/
  | whileCont (H) (a) (c) (b) (σ) (σ₁) (v) (σ') (r) :
      condValue H c σ = some (σ₁, v) → H.toBool v = some true →
      Steps H b σ₁ (.cont none σ') → Steps H (.whileStmt a c b) σ' r →
      Steps H (.whileStmt a c b) σ r
  /-- `while`: a plain `break` in the body leaves the loop with normal
  completion ([stmt.break]/2). -/
  | whileBreak (H) (a) (c) (b) (σ) (σ₁) (v) (σ') :
      condValue H c σ = some (σ₁, v) → H.toBool v = some true →
      Steps H b σ₁ (.brk none σ') →
      Steps H (.whileStmt a c b) σ (.normal σ')
  /-- `while`: a labeled `break`/`continue`, `return` or `goto` in the body
  passes through the loop unchanged ([stmt.break]/1, [stmt.cont]/1,
  [stmt.jump.general]). -/
  | whileExit (H) (a) (c) (b) (σ) (σ₁) (v) (r) :
      condValue H c σ = some (σ₁, v) → H.toBool v = some true → r.isExit →
      Steps H b σ₁ r →
      Steps H (.whileStmt a c b) σ r
  /-- `while` with a `false` condition executes nothing ([stmt.while]/1). -/
  | whileFalse (H) (a) (c) (b) (σ) (σ₁) (v) :
      condValue H c σ = some (σ₁, v) → H.toBool v = some false →
      Steps H (.whileStmt a c b) σ (.normal σ₁)
  /-- `do`: the body is executed, then the condition; a `true` condition
  repeats the loop ([stmt.do]/1). -/
  | doWhile (H) (a) (b) (e) (σ) (σ') (σ'') (v) (r) :
      Steps H b σ (.normal σ') → H.eval e σ' = some (σ'', v) → H.toBool v = some true →
      Steps H (.doWhile a b e) σ'' r →
      Steps H (.doWhile a b e) σ r
  /-- `do`: `continue` jumps to the condition ([stmt.cont]/1). -/
  | doWhileCont (H) (a) (b) (e) (σ) (σ') (σ'') (v) (r) :
      Steps H b σ (.cont none σ') → H.eval e σ' = some (σ'', v) → H.toBool v = some true →
      Steps H (.doWhile a b e) σ'' r →
      Steps H (.doWhile a b e) σ r
  /-- `do`: a `false` condition completes the loop ([stmt.do]/1). -/
  | doWhileFalse (H) (a) (b) (e) (σ) (σ') (σ'') (v) :
      Steps H b σ (.normal σ') → H.eval e σ' = some (σ'', v) → H.toBool v = some false →
      Steps H (.doWhile a b e) σ (.normal σ'')
  /-- `do`: `continue` followed by a `false` condition completes the loop
  ([stmt.do]/1, [stmt.cont]/1). -/
  | doWhileContFalse (H) (a) (b) (e) (σ) (σ') (σ'') (v) :
      Steps H b σ (.cont none σ') → H.eval e σ' = some (σ'', v) → H.toBool v = some false →
      Steps H (.doWhile a b e) σ (.normal σ'')
  /-- `do`: a plain `break` in the body leaves the loop ([stmt.break]/2). -/
  | doWhileBreak (H) (a) (b) (e) (σ) (σ') :
      Steps H b σ (.brk none σ') → Steps H (.doWhile a b e) σ (.normal σ')
  /-- `do`: a labeled `break`/`continue`, `return` or `goto` passes through. -/
  | doWhileExit (H) (a) (b) (e) (σ) (r) :
      r.isExit → Steps H b σ r → Steps H (.doWhile a b e) σ r
  /-- `for`: the init-statement, then a loop whose condition (absent means
  `true`) is tested before each iteration and whose expression is
  evaluated after each iteration ([stmt.for]/1, [stmt.for]/2). The loop
  re-enters the statement with a null init-statement, so the init-statement
  runs once ([stmt.for]/1). -/
  | forStmt (H) (a) (i) (c) (e) (b) (σ) (σ') (r) :
      Steps H i.toStmt σ (.normal σ') → ForLoop H a c e b σ' r →
      Steps H (.forStmt a i c e b) σ r
  /-- `for ( range )`: the range is initialized, then `RangeLoop` runs the
  body once per element; `break`/`continue` are as for `while`
  ([stmt.ranged]/2). -/
  | rangedFor (H) (a) (i) (d) (x) (b) (σ) (σ') (σ₁) (r) :
      Steps H (initStmtOrSkip i) σ (.normal σ') → H.initRange d.decl x σ' = some σ₁ →
      RangeLoop H b σ₁ r →
      Steps H (.rangedFor a i d x b) σ r
  /-- `template for`: the compound-statement is executed once for each
  expansion ([stmt.expand]/2). -/
  | expansion (H) (a) (i) (d) (x) (b) (σ) (σ') (σ'') :
      Steps H (initStmtOrSkip i) σ (.normal σ') → H.expansionRuns d.decl x b.toList σ' = some σ'' →
      Steps H (.expansion a i d x b) σ (.normal σ'')
  /-- `break` ends as a pending `break`, which the innermost enclosing
  iteration or `switch` statement with a matching label intercepts
  ([stmt.break]/2). -/
  | brk (H) (a) (l) (σ) : Steps H (.break a l) σ (.brk l σ)
  /-- `continue` ends as a pending `continue` ([stmt.cont]/2). -/
  | cont (H) (a) (l) (σ) : Steps H (.continue a l) σ (.cont l σ)
  /-- `return` evaluates its operand and returns ([stmt.return]/2). -/
  | ret (H) (a) (o) (σ) (σ') :
      operandResult H o σ σ' → Steps H (.return a o) σ (.ret σ')
  /-- `co_return` mirrors `return` ([stmt.return.coroutine]/1). -/
  | coReturn (H) (a) (o) (σ) (σ') :
      operandResult H o σ σ' → Steps H (.coReturn a o) σ (.ret σ')
  /-- `contract_assert`: the predicate is evaluated; if it is `true`
  nothing happens ([stmt.contract.assert]/1, [basic.contract.eval]). -/
  | assertTrue (H) (a) (c) (atr) (p) (σ) :
      H.evalPredicate p σ = some true → Steps H (.assert a c atr p) σ (.normal σ)
  /-- `contract_assert`: a `false` predicate invokes the violation
  handler ([stmt.contract.assert]/1, [basic.contract.eval]). -/
  | assertFalse (H) (a) (c) (atr) (p) (σ) (σ') :
      H.evalPredicate p σ = some false → H.onViolation σ = some σ' →
      Steps H (.assert a c atr p) σ (.normal σ')
  /-- A declaration-statement declares (and initializes) its variable
  ([stmt.dcl]/3). -/
  | decl (H) (d) (σ) (σ') : H.declare d σ = some σ' → Steps H (.decl d) σ (.normal σ')
  /-- `goto` ends as an unresolved jump; the enclosing function body
  resolves it to the labeled statement ([stmt.goto]/1). -/
  | goto (H) (a) (t) (σ) : Steps H (.goto a t) σ (.goto t σ)
  /-- `try` block: the compound-statement is executed; exceptions are
  handled by [except.handle], outside this clause. -/
  | tryBlock (H) (a) (c) (hs) (σ) (r) : Steps H c σ r → Steps H (.tryBlock a c hs) σ r

/-- The loop of a `for` statement ([stmt.for]/1): test the condition, run
the body, evaluate the iteration expression, repeat. The condition is
absent (`none`) when the `for` has none, in which case the body runs
unconditionally. -/
inductive ForLoop : Hooks E D St V → AttributeSeq → Option (Condition E D) → Option E → Stmt E D →
    St → Result St → Prop where
  /-- The condition is absent or yields `true`: run the body; on normal
  completion evaluate the iteration expression and repeat. -/
  | iter (H) (a) (c) (e) (b) (σ) (σ₁) (σ') (r) :
      forCond H c σ = some σ₁ → e = none → Steps H b σ₁ (.normal σ') →
      Steps H (.forStmt a (.exprStmt none) c e b) σ' r →
      ForLoop H a c e b σ r
  /-- The condition yields `true`; the body completes normally and the
  iteration expression is evaluated before the next test. -/
  | iterExpr (H) (a) (c) (e) (b) (σ) (σ₁) (σ') (σ'') (r) (v) :
      forCond H c σ = some σ₁ → H.eval e σ' = some (σ'', v) →
      Steps H b σ₁ (.normal σ') →
      Steps H (.forStmt a (.exprStmt none) c (some e) b) σ'' r →
      ForLoop H a c (some e) b σ r
  /-- The condition yields `false`: the loop completes normally. -/
  | testFalse (H) (a) (c) (e) (b) (σ) (σ₁) (v) :
      condValue H c σ = some (σ₁, v) → H.toBool v = some false → ForLoop H a c e b σ (.normal σ₁)
  /-- `continue` jumps to the iteration expression ([stmt.cont]/1). -/
  | cont (H) (a) (c) (e) (b) (σ) (σ₁) (σ') (r) :
      forCond H c σ = some σ₁ → e = none → Steps H b σ₁ (.cont none σ') →
      Steps H (.forStmt a (.exprStmt none) c e b) σ' r →
      ForLoop H a c e b σ r
  /-- `continue`, then the iteration expression ([stmt.cont]/1). -/
  | contExpr (H) (a) (c) (e) (b) (σ) (σ₁) (σ') (σ'') (r) (v) :
      forCond H c σ = some σ₁ → H.eval e σ' = some (σ'', v) →
      Steps H b σ₁ (.cont none σ') →
      Steps H (.forStmt a (.exprStmt none) c (some e) b) σ'' r →
      ForLoop H a c (some e) b σ r
  /-- A plain `break` leaves the loop ([stmt.break]/2). -/
  | brk (H) (a) (c) (e) (b) (σ) (σ₁) (σ') :
      forCond H c σ = some σ₁ → Steps H b σ₁ (.brk none σ') → ForLoop H a c e b σ (.normal σ')
  /-- A labeled `break`/`continue`, `return` or `goto` passes through. -/
  | exit (H) (a) (c) (e) (b) (σ) (σ₁) (r) :
      forCond H c σ = some σ₁ → r.isExit → Steps H b σ₁ r → ForLoop H a c e b σ r

/-- The loop of a range-based `for` ([stmt.ranged]/2.2–2.3): while the
range has elements the body runs; `break`/`continue` as for `while`. -/
inductive RangeLoop : Hooks E D St V → Stmt E D → St → Result St → Prop where
  /-- Another element is available: run the body and repeat. -/
  | step (H) (b) (σ) (σ') (σ'') (r) :
      H.rangeStep σ = some (σ', true) → Steps H b σ' (.normal σ'') → RangeLoop H b σ'' r →
      RangeLoop H b σ r
  /-- The range is exhausted: the loop completes normally. -/
  | done (H) (b) (σ) (σ') : H.rangeStep σ = some (σ', false) → RangeLoop H b σ (.normal σ')
  /-- `continue` proceeds to the next element ([stmt.cont]/2). -/
  | cont (H) (b) (σ) (σ') (σ'') (r) :
      H.rangeStep σ = some (σ', true) → Steps H b σ' (.cont none σ'') → RangeLoop H b σ'' r →
      RangeLoop H b σ r
  /-- A plain `break` leaves the loop ([stmt.break]/2). -/
  | brk (H) (b) (σ) (σ') (σ'') :
      H.rangeStep σ = some (σ', true) → Steps H b σ' (.brk none σ'') → RangeLoop H b σ (.normal σ'')
  /-- A labeled `break`/`continue`, `return` or `goto` passes through. -/
  | exit (H) (b) (σ) (σ') (r) :
      H.rangeStep σ = some (σ', true) → r.isExit → Steps H b σ' r → RangeLoop H b σ r

end

/-! ### Basic execution lemmas -/

/-- An empty `statement-seq` ends normally in its initial state. -/
theorem StepsSeq.nil_eq {H : Hooks E D St V} {σ : St} {r : Result St} (h : StepsSeq H .nil σ r) :
    r = .normal σ := by
  cases h with
  | nil _ => rfl

/-- Inversion for a `statement-seq`: the first statement either completes
normally and the rest runs, or ends with a jump that ends the sequence. -/
theorem StepsSeq.cons_inv {H : Hooks E D St V} {s : Stmt E D} {ss : StmtList E D} {σ : St} {r : Result St}
    (h : StepsSeq H (.cons s ss) σ r) :
    (∃ σ', Steps H s σ (.normal σ') ∧ StepsSeq H ss σ' r) ∨ (Steps H s σ r ∧ r.isNormal = false) := by
  cases h with
  | cons _ _ _ _ _ hstep hrest => exact Or.inl ⟨_, hstep, hrest⟩
  | consJump _ _ _ _ hstep hne => exact Or.inr ⟨hstep, hne⟩

/-- The result of a `switch` body for the `switch` itself: a plain `break`
completes the `switch` normally; any other result passes through
([stmt.switch]/5, [stmt.break]/2). -/
def switchResult (r : Result St) : Result St :=
  match r with
  | .brk none σ'' => .normal σ''
  | r => r

/-- Inversion for a `switch` statement: either a label was selected and the
entered body produced the switch's result, or no label matched. -/
theorem Steps.switch_inv {H : Hooks E D St V} {a : AttributeSeq} {i : Option (InitStatement E D)}
    {c : Condition E D} {b : Stmt E D} {σ : St} {r : Result St} (h : Steps H (.switch a i c b) σ r) :
    (∃ σ' σ₁ v rest, Steps H (initStmtOrSkip i) σ (.normal σ') ∧ condValue H c σ' = some (σ₁, v) ∧
      selectLabel H b v = some rest ∧ ∃ r', Steps H rest σ₁ r' ∧ r = switchResult r') ∨
    (∃ σ' σ₁ v, Steps H (initStmtOrSkip i) σ (.normal σ') ∧ condValue H c σ' = some (σ₁, v) ∧
      selectLabel H b v = none ∧ r = .normal σ₁) := by
  cases h with
  | switchEnter _ _ _ _ _ _ _ _ _ _ hi hc hs hb =>
      exact Or.inl ⟨_, _, _, _, hi, hc, hs, _, hb, rfl⟩
  | switchNoMatch _ _ _ _ _ _ _ _ hi hc hs => exact Or.inr ⟨_, _, _, hi, hc, hs, rfl⟩

/-- Inversion for an `if` with an init-statement: the init-statement runs
and the `if` without it produces the result. -/
theorem Steps.ifInit_inv {H : Hooks E D St V} {a : AttributeSeq} {cx : Bool} {i : InitStatement E D}
    {c : Condition E D} {t : Stmt E D} {e : Option (Stmt E D)} {σ : St} {r : Result St}
    (h : Steps H (.ifStmt a cx (some i) c t e) σ r) :
    ∃ σ', Steps H i.toStmt σ (.normal σ') ∧ Steps H (.ifStmt a cx none c t e) σ' r := by
  cases h with
  | ifInit _ _ _ _ _ _ _ _ _ hi hrest => exact ⟨_, hi, hrest⟩

/-- The null statement completes normally in its initial state. -/
theorem Steps.exprNone_inv {H : Hooks E D St V} {a : AttributeSeq} {σ : St} {r : Result St}
    (h : Steps H (.expr a none) σ r) : r = .normal σ := by
  cases h with
  | exprNone _ _ => rfl

/-- Inversion for a block. -/
theorem Steps.block_inv {H : Hooks E D St V} {a : AttributeSeq} {ss : StmtList E D} {ls : List (Label E)}
    {σ : St} {r : Result St} (h : Steps H (.block a ss ls) σ r) : StepsSeq H ss σ r := by
  cases h with
  | block _ _ _ _ _ hseq => exact hseq

/-- A single statement is a `statement-seq`. -/
theorem StepsSeq.single {H : Hooks E D St V} {s : Stmt E D} {σ : St} {r : Result St} (h : Steps H s σ r) :
    StepsSeq H (.cons s .nil) σ r := by
  by_cases hr : r.isNormal = true
  · rw [r.eq_normal_of_isNormal hr] at h ⊢
    exact StepsSeq.cons _ _ _ _ _ _ h (StepsSeq.nil _ _)
  · simp only [Bool.not_eq_true] at hr
    exact StepsSeq.consJump _ _ _ _ _ h hr

/-- Executing `ss₁` and then, if it completes normally, `ss₂`, is
executing their concatenation ([stmt.block]/1, [stmt.pre]/1); if `ss₁`
ends with a jump, so does the concatenation, with the same result. -/
theorem StepsSeq.appendIf {H : Hooks E D St V} {ss₁ ss₂ : StmtList E D} {σ : St} {r₁ r : Result St}
    (h₁ : StepsSeq H ss₁ σ r₁) (h₂ : ∀ σ', r₁ = .normal σ' → StepsSeq H ss₂ σ' r)
    (h₃ : r₁.isNormal = false → r₁ = r) : StepsSeq H (StmtList.append ss₁ ss₂) σ r := by
  have helper : ∀ (l : StmtList E D) (σ₀ : St) (r₁ : Result St), StepsSeq H l σ₀ r₁ →
      (∀ σ', r₁ = .normal σ' → StepsSeq H ss₂ σ' r) → (r₁.isNormal = false → r₁ = r) →
      StepsSeq H (StmtList.append l ss₂) σ₀ r := by
    refine StmtList.inductOn (P := fun l => ∀ (σ₀ : St) (r₁ : Result St), StepsSeq H l σ₀ r₁ →
      (∀ σ', r₁ = .normal σ' → StepsSeq H ss₂ σ' r) → (r₁.isNormal = false → r₁ = r) →
      StepsSeq H (StmtList.append l ss₂) σ₀ r) ?_ ?_
    · intro σ₀ r₁ h₀ h₂ h₃; exact h₂ σ₀ (StepsSeq.nil_eq h₀)
    · intro s ss ih σ₀ r₁ h₀ h₂ h₃
      cases h₀ with
      | cons _ _ _ _ _ hstep hrest => exact StepsSeq.cons _ _ _ _ _ _ hstep (ih _ _ hrest h₂ h₃)
      | consJump _ _ _ _ hstep hne =>
        rw [← h₃ hne]
        exact StepsSeq.consJump _ _ _ _ _ hstep hne
  exact helper ss₁ σ r₁ h₁ h₂ h₃

/-- Executing `ss₁` then `ss₂`, both completing normally, is executing
their concatenation ([stmt.block]/1, [stmt.pre]/1). -/
theorem StepsSeq.append {H : Hooks E D St V} {ss₁ ss₂ : StmtList E D} {σ σ' σ'' : St}
    (h₁ : StepsSeq H ss₁ σ (.normal σ')) (h₂ : StepsSeq H ss₂ σ' (.normal σ'')) :
    StepsSeq H (StmtList.append ss₁ ss₂) σ (.normal σ'') :=
  StepsSeq.appendIf h₁ (fun σ₃ h => by
    have h' := Result.normal.inj h
    subst h'
    exact h₂) (fun h => absurd h (by simp [Result.isNormal]))

/-- A labeled statement executes exactly as its substatement
([stmt.label]/1: a label "has no effect on execution"). -/
theorem Steps.labeled_iff {H : Hooks E D St V} {l : Label E} {s : Stmt E D} {σ : St} {r : Result St} :
    Steps H (.labeled l s) σ r ↔ Steps H s σ r :=
  ⟨fun h => by
      cases h with
      | labeled _ _ _ _ h => exact h,
    fun h => Steps.labeled H l s σ r h⟩

/-- `switch`: an entered body ending in a plain `break` makes the switch
complete normally in that state ([stmt.switch]/5, [stmt.break]/2). -/
theorem Steps.switchBreak {H : Hooks E D St V} {a : AttributeSeq} {i : Option (InitStatement E D)}
    {c : Condition E D} {b rest : Stmt E D} {σ σ' σ₁ σ'' : St} {v : V}
    (hi : Steps H (initStmtOrSkip i) σ (.normal σ'))
    (hc : condValue H c σ' = some (σ₁, v)) (hs : selectLabel H b v = some rest)
    (hb : Steps H rest σ₁ (.brk none σ'')) :
    Steps H (.switch a i c b) σ (.normal σ'') :=
  Steps.switchEnter _ _ _ _ _ _ _ _ _ _ _ hi hc hs hb

/-- The null statement completes normally in the same state
([stmt.expr]/1). -/
theorem Steps.exprNone_eq (H : Hooks E D St V) (a : AttributeSeq) (σ : St) :
    Steps H (.expr a none) σ (.normal σ) := Steps.exprNone _ _ _

/-- A `break` statement ends with a pending plain or labeled `break`
([stmt.break]/2). -/
theorem Steps.break_eq (H : Hooks E D St V) (a : AttributeSeq) (l : Option Identifier) (σ : St) :
    Steps H (.break a l) σ (.brk l σ) := Steps.brk _ _ _ _

/-- A `continue` statement ends with a pending `continue` ([stmt.cont]/2). -/
theorem Steps.continue_eq (H : Hooks E D St V) (a : AttributeSeq) (l : Option Identifier) (σ : St) :
    Steps H (.continue a l) σ (.cont l σ) := Steps.cont _ _ _ _

end CppStd.Statements.Part01
