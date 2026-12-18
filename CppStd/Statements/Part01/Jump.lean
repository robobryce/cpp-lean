import CppStd.Statements.Part01.Iter

/-!
# Jump statements
([stmt.jump], [stmt.jump.general], [stmt.break], [stmt.cont], [stmt.return],
[stmt.return.coroutine], [stmt.goto])
-/

namespace CppStd.Statements.Part01

/-! ## [stmt.jump.general] -/

/-- [stmt.jump.general]/1: the target of a jump: a label, a `case` or
`default` label, the enclosing loop or switch (plain `break`), or the
enclosing loop (plain `continue`). -/
inductive JumpTarget (E : Type)
  | label (id : Identifier)
  | caseLabel (l : Label E)
  | breakLoop
  | continueLoop
  deriving Repr, Inhabited

/-- A jump statement is a `break`, `continue`, `return`, `co_return` or
`goto` statement ([stmt.jump]/1). -/
def Stmt.isJump : Stmt E D → Bool
  | .break _ _ | .continue _ _ | .return _ _ | .coReturn _ _ | .goto _ _ => true
  | _ => false

/-- [stmt.jump.general]/1: "Execution of the program transfers to the
target of the jump": a jump statement does not complete normally. -/
theorem Result.not_normal_of_jump {E D St V : Type} {H : Hooks E D St V} {s : Stmt E D} {σ : St}
    {r : Result St} (h : Steps H s σ r) (hn : s.isJump = true) : r.isNormal = false := by
  cases s with
  | «break» _ _ => cases h with | brk _ _ _ => simp [Result.isNormal]
  | «continue» _ _ => cases h with | cont _ _ _ => simp [Result.isNormal]
  | «return» _ _ => cases h with | ret _ _ _ _ => simp [Result.isNormal]
  | coReturn _ _ => cases h with | coReturn _ _ _ _ => simp [Result.isNormal]
  | goto _ _ => cases h with | goto _ _ _ => simp [Result.isNormal]
  | labeled _ _ => simp [Stmt.isJump] at hn
  | _ => simp [Stmt.isJump] at hn

/-- A transfer statement leaves every enclosing statement: `return`,
`co_return` and `goto`. -/
def Stmt.isTransfer : Stmt E D → Bool
  | .return _ _ | .coReturn _ _ | .goto _ _ => true
  | _ => false

/-- [stmt.jump.general]/1: a `return`, `co_return` or `goto` leaves every
enclosing statement ([stmt.return]/2, [stmt.goto]/1). -/
theorem Result.isExit_of_transfer {E D St V : Type} {H : Hooks E D St V} {s : Stmt E D} {σ : St}
    {r : Result St} (h : Steps H s σ r) (hn : s.isTransfer = true) : r.isExit = true := by
  cases s with
  | «return» _ _ => cases h with | ret _ _ _ _ => simp [Result.isExit]
  | coReturn _ _ => cases h with | coReturn _ _ _ _ => simp [Result.isExit]
  | goto _ _ => cases h with | goto _ _ _ => simp [Result.isExit]
  | _ => simp [Stmt.isTransfer] at hn

/-! ## [stmt.break] -/

/-- [stmt.break]/1: `break ;` terminates the smallest enclosing
breakable statement ([stmt.break]/2), producing a plain `brk`. -/
theorem Steps.break_none_eq {H : Hooks E D St V} {a : AttributeSeq} {σ : St} :
    Steps H (.break a none) σ (.brk none σ) := Steps.brk _ _ _ _

/-- [stmt.break]/1: `break label ;` terminates the labeled statement
whose label matches `label`, producing a labelled `brk`. -/
theorem Steps.breakLabel_eq {H : Hooks E D St V} {a : AttributeSeq} {l : Identifier} {σ : St} :
    Steps H (.break a (some l)) σ (.brk (some l) σ) := Steps.brk _ _ _ _

/-- [stmt.break]/3: a `break` to a label must have an enclosing labeled
statement with that identifier; otherwise the program is ill-formed. -/
def breakTargetOK (enclosing : List Identifier) (l : Option Identifier) : Conformance :=
  match l with
  | none => .wellFormed
  | some l => if l ∈ enclosing then .wellFormed else .illFormed

/-- [stmt.break]/2: the body of a breakable statement ending in a plain
`break` makes the breakable statement complete normally (loops) or
falls through to the `switch`'s completion. -/
theorem Steps.whileBreak_normally {H : Hooks E D St V} {a : AttributeSeq} {c : Condition E D} {b : Stmt E D}
    {σ σ₁ σ' : St} {v : V} (hc : condValue H c σ = some (σ₁, v)) (hb : H.toBool v = some true)
    (hbody : Steps H b σ₁ (.brk none σ')) : Steps H (.whileStmt a c b) σ (.normal σ') :=
  Steps.whileBreak _ _ _ _ _ _ _ _ hc hb hbody

/-- [stmt.break]/4: a plain `break` is consumed by the smallest enclosing
breakable statement, so the enclosing statement sequence continues
normally after it. -/
theorem StepsSeq.continueAfterBreak {H : Hooks E D St V} {a : AttributeSeq} {c : Condition E D}
    {b : Stmt E D} {ss : StmtList E D} {σ σ₁ σ' : St} {v : V} {r : Result St}
    (hc : condValue H c σ = some (σ₁, v)) (hb : H.toBool v = some true)
    (hbody : Steps H b σ₁ (.brk none σ')) (hrest : StepsSeq H ss σ' r) :
    StepsSeq H (.cons (.whileStmt a c b) ss) σ r :=
  StepsSeq.cons _ _ _ _ _ _ (Steps.whileBreak _ _ _ _ _ _ _ _ hc hb hbody) hrest

/-! ## [stmt.cont] -/

/-- [stmt.cont]/1: `continue ;` jumps to the end of the smallest enclosing
continuable statement's substatement, producing a plain `cont`. -/
theorem Steps.continue_none_eq {H : Hooks E D St V} {a : AttributeSeq} {σ : St} :
    Steps H (.continue a none) σ (.cont none σ) := Steps.cont _ _ _ _

/-- [stmt.cont]/2: in a `while` loop, the `continue` re-evaluates the
condition ([stmt.cont]/2, [stmt.while]/1). -/
theorem Steps.whileContinue {H : Hooks E D St V} {a : AttributeSeq} {c : Condition E D} {b : Stmt E D}
    {σ σ₁ σ' : St} {v : V} {r : Result St} (hc : condValue H c σ = some (σ₁, v))
    (hb : H.toBool v = some true) (hbody : Steps H b σ₁ (.cont none σ'))
    (hloop : Steps H (.whileStmt a c b) σ' r) : Steps H (.whileStmt a c b) σ r :=
  Steps.whileCont _ _ _ _ _ _ _ _ _ hc hb hbody hloop

/-- [stmt.cont]/2: in a `do` loop the `continue` jumps to the condition's
evaluation, which follows the body ([stmt.do]/1). -/
theorem Steps.doWhileContinue {H : Hooks E D St V} {a : AttributeSeq} {b : Stmt E D} {e : E}
    {σ σ' σ'' : St} {v : V} (hbody : Steps H b σ (.cont none σ')) (he : H.eval e σ' = some (σ'', v))
    (hb : H.toBool v = some true) (hloop : Steps H (.doWhile a b e) σ'' r) :
    Steps H (.doWhile a b e) σ r :=
  Steps.doWhileCont _ _ _ _ _ _ _ _ _ hbody he hb hloop

/-- [stmt.cont]/3: a `continue` with a label requires an enclosing labeled
statement with that identifier. -/
def continueTargetOK (enclosing : List Identifier) (l : Option Identifier) : Conformance :=
  breakTargetOK enclosing l

/-! ## [stmt.return] -/

/-- [stmt.return]/2: the operand of a `return` statement, with `none` for
`return ;`, evaluated to a value (copy-initializing the result object). -/
structure ReturnContext (E D : Type) where
  /-- Whether the function's return type is `void` (then `return ;` is
  required and `return expr ;` is ill-formed). -/
  isVoid : Bool
  /-- Whether the operand's type can be converted to the return type. -/
  converts : Operand E → Bool

/-- [stmt.return]/1: `return expr_opt ;` is well-formed when the operand is
absent exactly for a `void` function, and otherwise convertible to the
return type. -/
def returnWF (ctx : ReturnContext E D) (o : Option (Operand E)) : Conformance :=
  match o with
  | none => if ctx.isVoid then .wellFormed else .illFormed
  | some x => if !ctx.isVoid && ctx.converts x then .wellFormed else .illFormed

/-- [stmt.return]/2: a `return` evaluates its operand and leaves the
function with the resulting state. -/
theorem Steps.return_iff {H : Hooks E D St V} {a : AttributeSeq} {o : Option (Operand E)} {σ σ' : St} :
    Steps H (.return a o) σ (.ret σ') ↔ operandResult H o σ σ' := by
  constructor
  · intro h; cases h with | ret _ _ _ _ h => exact h
  · intro h; exact Steps.ret _ _ _ _ _ h

/-- `return ;` leaves with no side effects. -/
theorem Steps.returnNone_eq {H : Hooks E D St V} {a : AttributeSeq} {σ : St} :
    Steps H (.return a none) σ (.ret σ) := Steps.ret _ _ _ _ _ rfl

/-- [stmt.return]/2: the value of a `return expr ;` is the value of
`expr`, converted to the returned type. -/
theorem Steps.returnValue_of_eval {H : Hooks E D St V} {a : AttributeSeq} {e : E} {σ σ'' : St} {v : V}
    (he : H.eval e σ = some (σ'', v)) : Steps H (.return a (some (.expr e))) σ (.ret σ'') :=
  Steps.ret _ _ _ _ _ (by simp [operandResult, he])


/-! ### [stmt.return]/4–6 -/

/-- [stmt.return]/4: the kinds of function whose end may be reached by
flowing off it. -/
inductive FunctionKind where
  /-- A constructor or destructor. -/
  | ctorDtor
  /-- A non-coroutine function with a `cv void` return type. -/
  | void
  /-- A coroutine; the flag says whether overload resolution for
  `promise_type::return_void()` succeeds ([stmt.return.coroutine]/3). -/
  | coroutine (returnVoidCallable : Bool)
  /-- The function `main` ([basic.start.main]: flowing off its end is
  `return 0 ;`, so it is defined). -/
  | main
  /-- Any other function. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [stmt.return]/4: flowing off the end of these functions is equivalent to
a `return ;` with no operand. -/
def FunctionKind.flowsOffEndAsReturnNone : FunctionKind → Bool
  | .ctorDtor => true
  | .void => true
  | .coroutine b => b
  | .main => false
  | .other => false

/-- [stmt.return]/4: the behavior of flowing off the end of a function of
each kind. -/
def FunctionKind.flowOffEndBehavior : FunctionKind → BehaviorClass
  | .ctorDtor => .defined
  | .void => .defined
  | .main => .defined
  | .coroutine b => if b then .defined else .undefined
  | .other => .undefined

/-- [stmt.return]/4: flowing off the end of a constructor, a destructor or a
`void` non-coroutine function behaves exactly as a `return ;` appended to
the body: if the body completes normally with state `σ'`, the function
leaves with `.ret σ'`. -/
theorem Steps.flowOffEnd_as_returnNone {H : Hooks E D St V} (a : AttributeSeq) (body : Stmt E D)
    {σ σ' : St} (h : Steps H body σ (.normal σ')) :
    Steps H (.block [] (.cons body (.cons (.return a none) .nil)) []) σ (.ret σ') :=
  Steps.block _ _ _ _ _ _ (StepsSeq.cons _ _ _ _ _ _ h (StepsSeq.single (Steps.returnNone_eq)))

/-- [stmt.return]/4: in any other function flowing off the end is undefined. -/
theorem FunctionKind.flowOffEndBehavior_other :
    FunctionKind.flowOffEndBehavior .other = BehaviorClass.undefined := rfl

/-- [stmt.return.coroutine]/3: in a coroutine whose `promise_type` has a
callable `return_void`, flowing off the end is equivalent to a
`co_return ;`. -/
theorem FunctionKind.flowOffEndBehavior_coroutine_returnVoid (h : b = true) :
    FunctionKind.flowOffEndBehavior (.coroutine b) = BehaviorClass.defined := by
  simp [FunctionKind.flowOffEndBehavior, h]

/-- [stmt.return.coroutine]/3: otherwise flowing off the end of a coroutine
is undefined behavior. -/
theorem FunctionKind.flowOffEndBehavior_coroutine_noReturnVoid (h : b = false) :
    FunctionKind.flowOffEndBehavior (.coroutine b) = BehaviorClass.undefined := by
  simp [FunctionKind.flowOffEndBehavior, h]

/-- [stmt.return]/5: the operations sequenced by a `return` statement. -/
inductive ReturnEvent where
  /-- Copy-initialization of the result of the call. -/
  | copyInit
  /-- Destruction of temporaries at the end of the full-expression of the
  operand. -/
  | destroyTemps
  /-- Destruction of local variables of the block enclosing the `return`. -/
  | destroyLocals
  /-- Evaluation of the function's postcondition assertions. -/
  | postconditions
  /-- Destruction of the function parameters. -/
  | destroyParams
  deriving Repr, DecidableEq, Inhabited

/-- [stmt.return]/5: the order in which the operations of a `return` are
sequenced: each is sequenced before the next. -/
def ReturnEvent.sequence : List ReturnEvent :=
  [.copyInit, .destroyTemps, .destroyLocals, .postconditions, .destroyParams]

/-- The position of an operation in the sequence. -/
def ReturnEvent.index : ReturnEvent → Nat
  | .copyInit => 0
  | .destroyTemps => 1
  | .destroyLocals => 2
  | .postconditions => 3
  | .destroyParams => 4

/-- [stmt.return]/5: `x` is sequenced before `y` when `x` occurs earlier in
the sequence. -/
def ReturnEvent.sequencedBefore (x y : ReturnEvent) : Prop := x.index < y.index

/-- [stmt.return]/5: sequencing is transitive. -/
theorem ReturnEvent.sequencedBefore_trans {x y z : ReturnEvent} (hxy : x.sequencedBefore y)
    (hyz : y.sequencedBefore z) : x.sequencedBefore z := Nat.lt_trans hxy hyz

/-- [stmt.return]/5: the copy-initialization of the result is sequenced
before the destruction of temporaries, which is sequenced before the
destruction of local variables of the enclosing block. -/
theorem ReturnEvent.copyInit_before_destroyTemps : ReturnEvent.copyInit.sequencedBefore ReturnEvent.destroyTemps := by
  show ReturnEvent.copyInit.index < ReturnEvent.destroyTemps.index
  decide

theorem ReturnEvent.destroyTemps_before_destroyLocals : ReturnEvent.destroyTemps.sequencedBefore ReturnEvent.destroyLocals := by
  show ReturnEvent.destroyTemps.index < ReturnEvent.destroyLocals.index
  decide

/-- [stmt.return]/5 (note): the destruction of local variables of each
remaining enclosing block is sequenced before the postcondition assertions,
which are sequenced before the destruction of the parameters. -/
theorem ReturnEvent.destroyLocals_before_postconditions : ReturnEvent.destroyLocals.sequencedBefore ReturnEvent.postconditions := by
  show ReturnEvent.destroyLocals.index < ReturnEvent.postconditions.index
  decide

theorem ReturnEvent.postconditions_before_destroyParams : ReturnEvent.postconditions.sequencedBefore ReturnEvent.destroyParams := by
  show ReturnEvent.postconditions.index < ReturnEvent.destroyParams.index
  decide

/-- [stmt.return]/5: by transitivity, the copy-initialization of the result
is sequenced before the destruction of the parameters. -/
theorem ReturnEvent.copyInit_before_destroyParams : ReturnEvent.copyInit.sequencedBefore ReturnEvent.destroyParams :=
  ReturnEvent.sequencedBefore_trans ReturnEvent.copyInit_before_destroyTemps
    (ReturnEvent.sequencedBefore_trans ReturnEvent.destroyTemps_before_destroyLocals
      (ReturnEvent.sequencedBefore_trans ReturnEvent.destroyLocals_before_postconditions
        ReturnEvent.postconditions_before_destroyParams))

/-- [stmt.return]/5: sequencing is a strict order: nothing is sequenced
before itself. -/
theorem ReturnEvent.sequencedBefore_irrefl (x : ReturnEvent) : ¬ x.sequencedBefore x :=
  Nat.lt_irrefl x.index

/-- [stmt.return]/6: whether an operand of a `return` statement binds a
returned reference (or a constituent reference of a returned object) to a
temporary. -/
structure ReturnBindingFacts (E D : Type) where
  /-- Whether the operand is a temporary expression. -/
  isTemporary : Operand E → Bool
  /-- Whether the return type of the function is a reference type, or a
  class type with a reference member. -/
  returnsReference : D → Bool

/-- [stmt.return]/6: a `return` that binds a returned reference to a
temporary is ill-formed (except in the invented function for
`std::is_convertible`, which is not modelled as a function of the program). -/
def ReturnBindingFacts.returnWF (F : ReturnBindingFacts E D) (ret : D) (o : Option (Operand E)) :
    Conformance :=
  match o with
  | none => .wellFormed
  | some x => if F.returnsReference ret && F.isTemporary x then .illFormed else .wellFormed

/-- [stmt.return]/6: `auto&& f1() { return 42; }` is ill-formed: the
returned reference binds to the temporary `42`. -/
example (F : ReturnBindingFacts E D) (ret : D) (x : Operand E)
    (hr : F.returnsReference ret = true) (ht : F.isTemporary x = true) :
    F.returnWF ret (some x) = Conformance.illFormed := by
  simp [ReturnBindingFacts.returnWF, hr, ht]

/-- [stmt.return]/6: returning a non-temporary is well-formed. -/
example (F : ReturnBindingFacts E D) (ret : D) (x : Operand E)
    (ht : F.isTemporary x = false) : F.returnWF ret (some x) = Conformance.wellFormed := by
  simp [ReturnBindingFacts.returnWF, ht]

/-! ## [stmt.return.coroutine] -/

/-- [stmt.return.coroutine]/1: `co_return expr_opt ;` ends the coroutine
and returns control to the caller; the operand is the result of the
`co_return`. -/
theorem Steps.coReturn_iff {H : Hooks E D St V} {a : AttributeSeq} {o : Option (Operand E)} {σ σ' : St} :
    Steps H (.coReturn a o) σ (.ret σ') ↔ operandResult H o σ σ' := by
  constructor
  · intro h; cases h with | coReturn _ _ _ _ h => exact h
  · intro h; exact Steps.coReturn _ _ _ _ _ h

/-- [stmt.return.coroutine]/2: when the coroutine's `promise_type` has a
`return_void` and no `return_value`, the `co_return ;` form is used; a
`co_return expr ;` is then ill-formed. -/
inductive CoroutineReturnKind where
  /-- `promise_type::return_void` is used (a `co_return ;` is required). -/
  | void
  /-- `promise_type::return_value` is used (an operand is required). -/
  | value
  deriving Repr, DecidableEq, Inhabited

/-- Whether a `co_return` matches the promise's result form. -/
def coReturnWF (k : CoroutineReturnKind) (o : Option (Operand E)) : Conformance :=
  match k, o with
  | .void, none => .wellFormed
  | .value, some _ => .wellFormed
  | _, _ => .illFormed

/-! ## [stmt.goto] -/

/-- [stmt.goto]/1: `goto label ;` transfers control to the labeled
statement with that identifier. -/
theorem Steps.goto_eq {H : Hooks E D St V} {a : AttributeSeq} {t : Identifier} {σ : St} :
    Steps H (.goto a t) σ (.goto t σ) := Steps.goto _ _ _ _

/-- [stmt.goto]/1: the label must exist in the same function. -/
def gotoTargetExists (fn : Stmt E D) (t : Identifier) : Conformance :=
  if t ∈ declaredLabels fn then .wellFormed else .illFormed

/-- [stmt.goto]/3: a transfer of control into the scope of a variable with
automatic storage duration skips its initialization: the program is
ill-formed unless the initialization is vacuous ([stmt.dcl]/3). -/
def transferIntoScopeOK (skipInit : Bool) (vacuous : Bool) : Conformance :=
  if !skipInit || vacuous then .wellFormed else .illFormed

/-- [stmt.goto]/3, [stmt.dcl]/3: `goto lx ;` before `X a = 1 ;` and the
label `lx:` after it is ill-formed: the transfer enters the scope of `a`
whose initialization is non-vacuous. -/
example : transferIntoScopeOK true false = .illFormed := rfl

/-- [stmt.goto]/3: a jump that leaves the scope destroys `a` in reverse
order of construction; a jump back into the scope constructs it again
(`goto ly ;` example). -/
example : transferIntoScopeOK false false = .wellFormed := rfl

/-- [stmt.goto]/3: entering the scope of a variable with vacuous
initialization is well-formed. -/
example : transferIntoScopeOK true true = .wellFormed := rfl

/-- A jump statement is not a control-flow-limited statement's target of
a `case`/`default` label; labels only precede statements. -/
theorem Stmt.jump_not_labeled_target (s : Stmt E D) (h : s.isJump = true) :
    (match s with | .labeled _ _ => true | _ => false) = false := by
  cases s with
  | labeled _ _ => simp [Stmt.isJump] at h
  | _ => rfl

end CppStd.Statements.Part01
