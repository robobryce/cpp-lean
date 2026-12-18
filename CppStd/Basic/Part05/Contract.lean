import CppStd.Core
import CppStd.Grammar.Basic
import CppStd.Grammar.Rules
import CppStd.Basic.Part05.Execution
import CppStd.Basic.Part05.Multithread
import CppStd.Basic.Part05.Progress
import CppStd.Basic.Part05.Races

/-! # [basic.contract]: Contract assertions -/

namespace CppStd.Basic.Part05

/-! ## [basic.contract.general]: General -/

/-- The kinds of contract assertions ([basic.contract.general]/1). -/
inductive ContractAssertionKind where
  /-- Introduced by a precondition-specifier ([dcl.contract.func]). -/
  | precondition
  /-- Introduced by a postcondition-specifier ([dcl.contract.func]). -/
  | postcondition
  /-- Introduced by an assertion-statement ([stmt.contract.assert]). -/
  | assertionStatement
  deriving Repr, DecidableEq, Inhabited

/-- The function designated by an invocation of the `va_start` macro
([cstdarg.syn]). -/
def vaStartFn : Fn := 0

/-- Whether an expression is an invocation of `va_start`. -/
def Expr.isVaStartCall : Expr → Bool
  | .call f _ _ _ => f == vaStartFn
  | _ => false

#guard (Expr.call vaStartFn (Expr.var 1) (ExprList.ofList []) (ExprList.ofList [])).isVaStartCall = true
#guard (Expr.call 7 (Expr.var 1) (ExprList.ofList []) (ExprList.ofList [])).isVaStartCall = false
#guard (Expr.var 1).isVaStartCall = false

/-- A contract assertion ([basic.contract.general]/1): it allows the programmer
to specify properties of the state of the program that are expected to hold at
certain points during execution. -/
structure ContractAssertion where
  kind : ContractAssertionKind
  /-- The contract-assertion predicate ([basic.contract.general]/2): an
  expression of type `bool` whose value is used to identify program states
  that are expected. -/
  predicate : Expr
  /-- The optional assertion-control-specifier ([basic.contract.control]). -/
  control : Option String
  /-- [basic.contract.general]/3: no invocation of `va_start` is a
  subexpression of the predicate. -/
  noVaStart : ∀ e, Subexpression predicate e → Expr.isVaStartCall e = false
  /-- The predicate has type `bool`. -/
  predicateTypeIsBool : Bool

theorem immediateSubexpressions_lit (v : Nat) : immediateSubexpressions (Expr.lit v) = [] := rfl

/-- A literal has no subexpressions. -/
theorem Subexpression.not_of_lit {v : Nat} {s : Expr} (h : Subexpression (Expr.lit v) s) : False := by
  suffices ∀ e s, Subexpression e s → e = Expr.lit v → False by exact this _ _ h rfl
  intro e s h
  induction h with
  | immediate hm => intro he; subst he; rw [immediateSubexpressions_lit] at hm; exact absurd hm (List.not_mem_nil)
  | trans h₁ _ ih₁ _ => intro he; exact ih₁ he

/-- A contract assertion whose predicate is a literal (used in examples). -/
def litAssertion : ContractAssertion where
  kind := .assertionStatement
  predicate := .lit 1
  control := none
  noVaStart := fun _ h => absurd h Subexpression.not_of_lit
  predicateTypeIsBool := true

/-- [basic.contract.general]/3: an invocation of the macro `va_start` shall not
be a subexpression of the predicate of a contract assertion, no diagnostic
required. -/
def vaStartInPredicateConformance (containsVaStart : Bool) : Conformance :=
  if containsVaStart then .illFormedNDR else .wellFormed

theorem vaStartInPredicate_illFormedNDR : vaStartInPredicateConformance true = .illFormedNDR := by
  simp [vaStartInPredicateConformance]

theorem noVaStart_wellFormed : vaStartInPredicateConformance false = .wellFormed := by
  simp [vaStartInPredicateConformance]

/-- [basic.contract.general]/4 (note): within the predicate of a contract
assertion, id-expressions referring to variables declared outside the contract
assertion are `const`, `this` is a pointer to `const`, and the result object can
be named if a result-name-introducer has been specified. -/
structure PredicateContext where
  /-- Variables declared outside the contract assertion are `const`. -/
  outerVariablesConst : Bool
  /-- `this` is a pointer to `const`. -/
  thisIsPointerToConst : Bool
  /-- The result-name-introducer, if specified ([dcl.contract.res]). -/
  resultNameIntroducer : Option String
  /-- The result object can be named iff a result-name-introducer has been
  specified. -/
  resultNameable_spec : resultNameIntroducer.isSome = true

/-- The result object can be named. -/
def PredicateContext.resultNameable (c : PredicateContext) : Bool := c.resultNameIntroducer.isSome

theorem PredicateContext.resultNameable_iff_intro (c : PredicateContext) :
    c.resultNameable = true ↔ c.resultNameIntroducer ≠ none := by
  simp [resultNameable, Option.isSome_iff_ne_none]

/-- The context of a contract-assertion predicate: outer variables are `const`
and `this` is a pointer to `const`. -/
theorem PredicateContext.const_context (c : PredicateContext) (h : c.outerVariablesConst = true)
    (h' : c.thisIsPointerToConst = true) : c.outerVariablesConst = true ∧ c.thisIsPointerToConst = true := ⟨h, h'⟩

/-! ## [basic.contract.control]: Control -/

/- [basic.contract.control] grammar: `assertion-control-specifier` is
`< id-expression >`. -/
#guard CppStd.Grammar.rule_basic_3.name = "assertion-control-specifier"

#guard CppStd.Grammar.rule_basic_3.alts = [[.t "<", .nt "id-expression", .t ">"]]

/-- The contract controls of `std::contracts::controls` ([contracts.syn]). -/
inductive ContractControl where
  /-- `std::contracts::controls::enforced`: the assertion is a terminating
  contract assertion. -/
  | enforced
  /-- Some other control (e.g. `ignore`, `observe`, `quick_enforce`). -/
  | other (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- An id-expression in an assertion-control-specifier. -/
structure IdExpression where
  /-- Whether the id-expression is type-dependent ([temp.dep.expr]). -/
  typeDependent : Bool
  /-- Whether it is value-dependent. -/
  valueDependent : Bool
  /-- The entity it denotes. -/
  denotes : ContractControl
  deriving Repr, DecidableEq

/-- [basic.contract.control]/1: the optional assertion-control-specifier of a
precondition-specifier, postcondition-specifier, or assertion-statement
indicates that the introduced contract assertion is a *terminating contract
assertion*. -/
def ContractAssertion.terminating (c : ContractAssertion) : Prop := c.control.isSome

theorem ContractAssertion.terminating_of_control {c : ContractAssertion} (h : c.control = some s) :
    c.terminating := by
  simp only [terminating, h]
  rfl

theorem ContractAssertion.not_terminating_of_none {c : ContractAssertion} (h : c.control = none) :
    ¬ c.terminating := by
  simp [terminating, h]

/-- [basic.contract.control]/2: the id-expression shall not be type-dependent
or value-dependent and shall denote `std::contracts::controls::enforced`. -/
def controlOk (e : IdExpression) : Prop :=
  ¬ e.typeDependent ∧ ¬ e.valueDependent ∧ e.denotes = .enforced

/-- Decidable form of `controlOk`. -/
def controlOkB (e : IdExpression) : Bool :=
  !e.typeDependent && !e.valueDependent && e.denotes == .enforced

theorem controlOk_iff (e : IdExpression) : controlOkB e = true ↔ controlOk e := by
  obtain ⟨td, vd, d⟩ := e
  simp only [controlOkB, controlOk]
  cases td <;> cases vd <;> simp_all

/-- An assertion-control-specifier that is not of the required form makes the
program ill-formed. -/
def controlConformance (e : IdExpression) : Conformance :=
  if controlOkB e then .wellFormed else .illFormed

theorem controlConformance_enforced : controlConformance ⟨false, false, .enforced⟩ = .wellFormed := by
  simp [controlConformance, controlOkB]

theorem controlConformance_dependent : controlConformance ⟨true, false, .enforced⟩ = .illFormed := by
  simp [controlConformance, controlOkB]

theorem controlConformance_notEnforced : controlConformance ⟨false, false, .other "ignore"⟩ = .illFormed := by
  simp [controlConformance, controlOkB]

/-! ## [basic.contract.eval]: Evaluation -/

/-- [basic.contract.eval]/1: an evaluation of a contract assertion uses one of
four *evaluation semantics*. -/
inductive EvaluationSemantic where
  /-- *ignore*: the evaluation has no effect. -/
  | ignore
  /-- *observe*: checking, non-terminating. -/
  | observe
  /-- *enforce*: checking, terminating. -/
  | enforce
  /-- *quick-enforce*: checking, terminating. -/
  | quickEnforce
  deriving Repr, DecidableEq, Inhabited

/-- Observe, enforce, and quick-enforce are *checking semantics*. -/
def EvaluationSemantic.checking : EvaluationSemantic → Bool
  | .ignore => false
  | .observe | .enforce | .quickEnforce => true

/-- Enforce and quick-enforce are *terminating semantics*. -/
def EvaluationSemantic.terminating : EvaluationSemantic → Bool
  | .ignore | .observe => false
  | .enforce | .quickEnforce => true

#guard EvaluationSemantic.checking .observe = true
#guard EvaluationSemantic.checking .ignore = false
#guard EvaluationSemantic.terminating .quickEnforce = true
#guard EvaluationSemantic.terminating .observe = false

/-- How the program is *contract-terminated* ([basic.contract.eval]/10). -/
inductive ContractTerminationMethod where
  /-- `std::terminate` is called. -/
  | terminate
  /-- `std::abort` is called. -/
  | abort
  /-- Execution is terminated. -/
  | exit
  deriving Repr, DecidableEq, Inhabited

/-- [basic.contract.eval]/2, /10, /20: the implementation-defined choices of
[basic.contract.eval]. -/
structure ContractEvaluationImplementation where
  /-- The evaluation semantic used for any given evaluation of a contract
  assertion. -/
  semanticOf : ContractAssertion → EvaluationSemantic
  /-- The evaluation semantic used for a terminating contract assertion is a
  terminating semantic. -/
  terminating_of_terminating : ∀ c, c.terminating → (semanticOf c).terminating = true
  /-- The semantic of the notional evaluation used to determine whether a
  variable is constant-initializable. -/
  notionalSemantic : EvaluationSemantic
  /-- That notional evaluation is always performed with the ignore semantic
  ([basic.contract.eval]/2, note). -/
  notional_ignore : notionalSemantic = .ignore
  /-- Whether a translation option exists that makes all evaluations of
  non-terminating contract assertions use the ignore semantic
  ([basic.contract.eval]/3, recommended). -/
  hasIgnoreAllOption : Bool
  /-- Whether a translation option exists that makes all evaluations use the
  enforce semantic ([basic.contract.eval]/3, recommended). -/
  hasEnforceAllOption : Bool
  /-- Whether, by default, evaluations of contract assertions use the enforce
  semantic ([basic.contract.eval]/3, recommended). -/
  defaultEnforce : Bool
  /-- Whether the predicate is evaluated when determining its value
  ([basic.contract.eval]/5; unspecified). -/
  evaluatesPredicate : Bool
  /-- The method by which contract termination occurs ([basic.contract.eval]/10,
  implementation-defined, depending on context). -/
  contractTermination : ContractTerminationMethod
  /-- The maximum number of evaluations of a contract assertion within a
  sequence ([basic.contract.eval]/20, implementation-defined). -/
  maxRepetitions : Nat
  /-- Whether an option exists to perform a specified number of repeated
  evaluations ([basic.contract.eval]/21, recommended). -/
  hasRepetitionOption : Bool
  /-- By default, no repeated evaluations should be performed
  ([basic.contract.eval]/21, recommended). -/
  defaultMaxRepetitions : Nat
  /-- At least one evaluation of each element of `R` occurs. -/
  maxRepetitions_pos : 1 ≤ maxRepetitions

/-- The notional evaluation for constant-initializability uses ignore. -/
theorem notionalEvaluation_ignores (I : ContractEvaluationImplementation) :
    I.notionalSemantic = .ignore := I.notional_ignore

/-- [basic.contract.eval]/3 recommended: the options and the default. -/
def ContractEvaluationImplementation.recommended (I : ContractEvaluationImplementation) : Prop :=
  I.hasIgnoreAllOption = true ∧ I.hasEnforceAllOption = true ∧ I.defaultEnforce = true

/-- [basic.contract.eval]/21 recommended. -/
def ContractEvaluationImplementation.recommendedRepetitions (I : ContractEvaluationImplementation) : Prop :=
  I.hasRepetitionOption = true ∧ I.defaultMaxRepetitions = 1

/-- [basic.contract.eval]/4: the effect of an evaluation of a contract
assertion. -/
structure EvaluationEffect where
  /-- Whether the predicate was evaluated. -/
  predicateEvaluated : Bool
  /-- Whether the value of the predicate was determined. -/
  valueDetermined : Bool
  /-- Whether a contract violation was found. -/
  violationFound : Bool
  deriving Repr, DecidableEq

/-- [basic.contract.eval]/4: the evaluation of a contract assertion using the
ignore semantic has no effect; the predicate is potentially evaluated
([basic.def.odr]) but not evaluated. -/
def ignoreEffect : EvaluationEffect := ⟨false, false, false⟩

/-- Ignore has no effect and does not evaluate the predicate. -/
theorem ignoreEffect_none : ignoreEffect.predicateEvaluated = false ∧ ignoreEffect.valueDetermined = false := ⟨rfl, rfl⟩

/-- The effect of a checking evaluation: the value of the predicate is
determined; the predicate itself is evaluated only if the implementation
chooses to. -/
def checkingEffect (I : ContractEvaluationImplementation) (wouldBe : Bool) : EvaluationEffect :=
  ⟨I.evaluatesPredicate, true, !wouldBe⟩

/-- [basic.contract.eval]/5: the evaluation `A` of a contract assertion using
a checking semantic determines the value of the predicate, even when the
predicate is not evaluated. -/
theorem checkingEffect_determines (I : ContractEvaluationImplementation) (wouldBe : Bool) :
    (checkingEffect I wouldBe).valueDetermined = true := rfl

/-- [basic.contract.eval]/5 example: `pre((s.g++, false))` on a `mutable int g
= 5` of `s`; the increment of `s.g` might not occur even if the assertion uses
a checking semantic. -/
def sGAfterCall (evaluatesPredicate : Bool) : Nat :=
  if evaluatesPredicate then 6 else 5

/-- If the predicate is evaluated, `s.g` is incremented. -/
theorem sGAfterCall_evaluated : sGAfterCall true = 6 := by simp [sGAfterCall]

/-- If the predicate is not evaluated, `s.g` is unchanged: both behaviors are
compatible with a checking semantic. -/
theorem sGAfterCall_notEvaluated : sGAfterCall false = 5 := by simp [sGAfterCall]

/-- Happens before for an arbitrary event type. -/
def HappensBeforeE (S : Sequencing α) (sb : α → α → Prop) (a b : α) : Prop :=
  S.Seq a b ∨ sb a b

/-- [basic.contract.eval]/6: there is an observable checkpoint `C` that happens
before the evaluation `A` such that any other evaluation that happens before
`A` also happens before `C`. -/
structure CheckpointBefore (E : Type) (S : Sequencing E) (sb : E → E → Prop) (A : E) where
  C : E
  before : HappensBeforeE S sb C A
  /-- Any other evaluation that happens before `A` also happens before `C`. -/
  others : ∀ X : E, HappensBeforeE S sb X A → X ≠ A → HappensBeforeE S sb X C

/-- [basic.contract.eval]/7: a *contract violation* occurs when `B` is `false`,
when the evaluation of the predicate exits via an exception, or when the
evaluation is performed in a context that is manifestly constant-evaluated
and the predicate is not a core constant expression. -/
inductive ViolationCause where
  /-- The value `B` of the predicate is `false`. -/
  | predicateFalse
  /-- The evaluation of the predicate exits via an exception. -/
  | predicateExitedViaException
  /-- Manifestly constant-evaluated context and the predicate is not a core
  constant expression. -/
  | notCoreConstantExpression
  deriving Repr, DecidableEq, Inhabited

/-- The facts about an evaluation that determine whether a contract violation
occurs. -/
structure EvaluationContext where
  /-- Whether the context is manifestly constant-evaluated ([expr.const.defns]). -/
  manifestlyConstantEvaluated : Bool
  /-- Whether the predicate is a core constant expression. -/
  predicateIsCoreConstantExpression : Bool
  /-- The value `B` that would result from evaluating the predicate, if any. -/
  wouldBeValue : Option Bool
  /-- Whether the evaluation of the predicate exits via an exception. -/
  exitsViaException : Bool
  deriving Repr, DecidableEq

def EvaluationContext.violationCause (c : EvaluationContext) : Option ViolationCause :=
  if c.exitsViaException then some .predicateExitedViaException
  else if c.manifestlyConstantEvaluated ∧ ¬ c.predicateIsCoreConstantExpression then
    some .notCoreConstantExpression
  else if c.wouldBeValue = some false then some .predicateFalse else none

/-- A contract violation occurs iff there is a cause. -/
def contractViolation (c : EvaluationContext) : Bool := c.violationCause.isSome

theorem contractViolation_of_false : contractViolation ⟨false, true, some false, false⟩ = true := by
  simp [contractViolation, EvaluationContext.violationCause]

theorem contractViolation_of_exception : contractViolation ⟨false, true, none, true⟩ = true := by
  simp [contractViolation, EvaluationContext.violationCause]

theorem contractViolation_of_notCoreConstant : contractViolation ⟨true, false, none, false⟩ = true := by
  simp [contractViolation, EvaluationContext.violationCause]

/-- Note: if `B` is `true`, no contract violation occurs and control flow
continues normally. -/
theorem noViolation_of_true : contractViolation ⟨false, true, some true, false⟩ = false := by
  simp [contractViolation, EvaluationContext.violationCause]

/-- Note: the evaluation of the predicate can fail to produce a value without
causing a contract violation, for example by calling `longjmp` or terminating
the program. -/
theorem noViolation_of_noValue : contractViolation ⟨false, true, none, false⟩ = false := by
  simp [contractViolation, EvaluationContext.violationCause]

/-- [basic.contract.eval]/8: if a contract violation occurs in a context that is
manifestly constant-evaluated and the evaluation semantic is a terminating
semantic, the program is ill-formed. A diagnostic is produced if the evaluation
semantic is observe. -/
def constantEvaluatedViolation (c : EvaluationContext) (sem : EvaluationSemantic) : Conformance :=
  if c.violationCause.isSome ∧ c.manifestlyConstantEvaluated then
    if sem.terminating then .illFormed
    else if sem = .observe then .illFormed
    else .wellFormed
  else .wellFormed

theorem constantEvaluatedViolation_terminating :
    constantEvaluatedViolation ⟨true, false, none, false⟩ .enforce = .illFormed := by
  simp [constantEvaluatedViolation, EvaluationContext.violationCause, EvaluationSemantic.terminating]

theorem constantEvaluatedViolation_observe :
    constantEvaluatedViolation ⟨true, false, none, false⟩ .observe = .illFormed := by
  simp [constantEvaluatedViolation, EvaluationContext.violationCause]

theorem constantEvaluatedViolation_noViolation :
    constantEvaluatedViolation ⟨true, true, some true, false⟩ .quickEnforce = .wellFormed := by
  simp [constantEvaluatedViolation, EvaluationContext.violationCause]

/-- [basic.contract.eval]/9 note: `constexpr int f(int i) { contract_assert((++const_cast<int&>(i), true)); return i; }`
with `int a[f(1)]`: the size depends on the evaluation semantic of the
`contract_assert`. -/
def fValue (I : ContractEvaluationImplementation) (i : Nat) : Nat :=
  if (I.semanticOf litAssertion).checking then i + 1 else i

theorem fValue_checking (I : ContractEvaluationImplementation)
    (h : (I.semanticOf litAssertion).checking = true) (i : Nat) : fValue I i = i + 1 := by
  simp [fValue, h]

theorem fValue_ignore (I : ContractEvaluationImplementation)
    (h : I.semanticOf litAssertion = .ignore) (i : Nat) : fValue I i = i := by
  simp [fValue, h, EvaluationSemantic.checking]

/-- Different evaluation semantics chosen for the same contract assertion yield
different array sizes (so differing choices in different translation units can
violate the one-definition rule). -/
theorem fValue_depends_on_semantic (I : ContractEvaluationImplementation) (i : Nat)
    (h₁ : I.semanticOf litAssertion = .enforce) : fValue I i ≠ i := by
  rw [fValue_checking I (by simp [h₁, EvaluationSemantic.checking])]
  omega

/-- [basic.contract.eval]/10: when the program is *contract-terminated*, it is
implementation-defined whether `std::terminate` is called, `std::abort` is
called, or execution is terminated. -/
def contractTerminated (I : ContractEvaluationImplementation) : ContractTerminationMethod :=
  I.contractTermination

/- No further execution steps occur ([intro.progress]) after contract
termination. -/
def stepsAfterTermination : List ExecutionStep := []

#guard stepsAfterTermination.isEmpty = true

/-- [basic.contract.eval]/11: if a contract violation occurs in a context that
is not manifestly constant-evaluated and the evaluation semantic is
quick-enforce, the program is contract-terminated. -/
def quickEnforceTerminates (c : EvaluationContext) (sem : EvaluationSemantic) : Bool :=
  contractViolation c ∧ ¬ c.manifestlyConstantEvaluated ∧ sem = .quickEnforce

theorem quickEnforce_terminates : quickEnforceTerminates ⟨false, true, some false, false⟩ .quickEnforce = true := by
  simp [quickEnforceTerminates, contractViolation, EvaluationContext.violationCause]

/-- [basic.contract.eval]/12: if a contract violation occurs in a context that
is not manifestly constant-evaluated and the evaluation semantic is enforce or
observe, the contract-violation handler is invoked with an lvalue referring to
an object `v` of type `const std::contracts::contract_violation` containing
information about the contract violation. -/
structure ContractViolationInfo where
  /-- The predicate of the violated assertion. -/
  predicate : Expr
  /-- The kind of assertion. -/
  kind : ContractAssertionKind
  /-- The evaluation semantic in effect. -/
  semantic : EvaluationSemantic
  /-- The cause of the violation. -/
  cause : ViolationCause
  deriving Repr, Inhabited

/-- Whether the contract-violation handler is invoked. -/
def handlerInvoked (c : EvaluationContext) (sem : EvaluationSemantic) : Bool :=
  contractViolation c ∧ ¬ c.manifestlyConstantEvaluated ∧ (sem = .enforce ∨ sem = .observe)

theorem handlerInvoked_enforce : handlerInvoked ⟨false, true, some false, false⟩ .enforce = true := by
  simp [handlerInvoked, contractViolation, EvaluationContext.violationCause]

theorem handlerInvoked_observe : handlerInvoked ⟨false, true, some false, false⟩ .observe = true := by
  simp [handlerInvoked, contractViolation, EvaluationContext.violationCause]

theorem handlerInvoked_quickEnforce : handlerInvoked ⟨false, true, some false, false⟩ .quickEnforce = false := by
  simp [handlerInvoked]

theorem handlerInvoked_constantEvaluated : handlerInvoked ⟨true, false, none, false⟩ .enforce = false := by
  simp [handlerInvoked]

/-- Storage for `v` is allocated in an unspecified manner; the lifetime of `v`
persists for the duration of the invocation of the contract-violation handler. -/
structure HandlerInvocation where
  /-- The `contract_violation` object passed to the handler. -/
  v : ContractViolationInfo
  /-- The time span of the invocation. -/
  start : Nat
  finish : Nat
  /-- The lifetime of `v` is exactly the duration of the invocation. -/
  lifetime : Nat × Nat
  lifetime_eq : lifetime = (start, finish)
  /-- Storage for `v` is allocated in an unspecified manner. -/
  storageUnspecified : BehaviorClass := .unspecified

/-- The lifetime of `v` ends when the invocation ends. -/
theorem HandlerInvocation.lifetime_ends_with_invocation (h : HandlerInvocation) :
    h.lifetime.2 = h.finish := congrArg Prod.snd h.lifetime_eq

/-- [basic.contract.eval]/13: if the contract violation occurred because the
evaluation of the predicate exited via an exception, the handler is invoked
from within an active implicit handler for that exception; if the handler
returns normally and the semantic is observe, that implicit handler is no
longer considered active. -/
def implicitHandlerActive (cause : Option ViolationCause) (returnedNormally : Bool)
    (sem : EvaluationSemantic) : Bool :=
  match cause with
  | some .predicateExitedViaException => ¬ (returnedNormally ∧ sem = .observe)
  | _ => false

theorem implicitHandler_active_duringException :
    implicitHandlerActive (some .predicateExitedViaException) false .observe = true := by
  simp [implicitHandlerActive]

theorem implicitHandler_inactive_afterObserve :
    implicitHandlerActive (some .predicateExitedViaException) true .observe = false := by
  simp [implicitHandlerActive]

/-- [basic.contract.eval]/14: if the contract-violation handler returns
normally and the evaluation semantic is enforce, the program is contract-terminated;
if the violation occurred as the result of an uncaught exception from the
evaluation of the predicate, the implicit handler remains active when contract
termination occurs. -/
def afterHandlerReturns (cause : Option ViolationCause) (returnedNormally : Bool)
    (sem : EvaluationSemantic) : Bool × Bool :=
  (returnedNormally ∧ sem = .enforce, cause = some .predicateExitedViaException)

/-- With enforce, a handler that returns normally contract-terminates the
program. -/
theorem enforce_afterReturn_terminates :
    (afterHandlerReturns (some .predicateFalse) true .enforce).1 = true := by
  simp [afterHandlerReturns]

/-- If the violation came from an exception, the implicit handler remains
active when contract termination occurs. -/
theorem enforce_afterReturn_exception_keepsHandler :
    (afterHandlerReturns (some .predicateExitedViaException) true .enforce).2 = true := by
  simp [afterHandlerReturns]

/-- [basic.contract.eval]/15 note: if the handler returns normally and the
semantic is observe, control flow continues normally. -/
theorem observe_afterReturn_continues :
    afterHandlerReturns (some .predicateFalse) true .observe = (false, false) := by
  simp [afterHandlerReturns]

/-- [basic.contract.eval]/16: there is an observable checkpoint `C` that
happens after the contract-violation handler returns normally such that any
other evaluation that happens after the return also happens after `C`. -/
structure CheckpointAfter (E : Type) (S : Sequencing E) (sb : E → E → Prop) (R : E) where
  C : E
  after : HappensBeforeE S sb R C
  /-- Any other evaluation that happens after the return happens after `C`. -/
  others : ∀ X : E, HappensBeforeE S sb R X → X ≠ R → HappensBeforeE S sb C X

/-- How a contract-violation handler ends. -/
inductive HandlerExit where
  /-- The handler returned normally. -/
  | returns
  /-- The handler exited via an exception. -/
  | throws (exc : Nat)
  deriving Repr, DecidableEq, Inhabited

def HandlerExit.isThrow : HandlerExit → Bool
  | .throws _ => true
  | .returns => false

/-- [basic.contract.eval]/18: if a contract-violation handler invoked from the
evaluation of a function contract assertion exits via an exception, the
behavior is as if the function body exits via that same exception. -/
def functionBodyExit (invokedFrom : ContractAssertionKind) (h : HandlerExit) : HandlerExit :=
  match invokedFrom, h with
  | .precondition, .throws e => .throws e
  | .postcondition, .throws e => .throws e
  | _, h => h

/-- The function body exits via the same exception. -/
theorem functionBodyExit_sameException (k : ContractAssertionKind)
    (hk : k = .precondition ∨ k = .postcondition) (e : Nat) :
    functionBodyExit k (.throws e) = .throws e := by
  rcases hk with rfl | rfl <;> rfl

/-- For an assertion-statement the function body does not exit: the search for
a handler continues from the statement. -/
theorem functionBodyExit_assertionStatement (e : Nat) :
    functionBodyExit .assertionStatement (.throws e) = .throws e := rfl

/-- Note: a function-try-block is the function body and thus does not have an
opportunity to catch the exception; if the function has a non-throwing
exception specification, `std::terminate` is invoked. -/
def nonThrowingFunctionTerminate (nonThrowing : Bool) (h : HandlerExit) : Bool :=
  nonThrowing ∧ h.isThrow

theorem nonThrowing_throws_terminates : nonThrowingFunctionTerminate true (.throws 1) = true := by
  simp [nonThrowingFunctionTerminate, HandlerExit.isThrow]

theorem nonThrowing_returns : nonThrowingFunctionTerminate true .returns = false := by
  simp [nonThrowingFunctionTerminate, HandlerExit.isThrow]

/-- [basic.contract.eval]/19 note: if the handler invoked from an
assertion-statement exits via an exception, the search for a handler continues
from the execution of that statement. -/
def handlerSearchContinuesFrom (invokedFrom : ContractAssertionKind) (h : HandlerExit) :
    Option ContractAssertionKind :=
  if invokedFrom = .assertionStatement ∧ h.isThrow then some .assertionStatement else none

theorem searchContinues_assertionStatement :
    handlerSearchContinuesFrom .assertionStatement (.throws 1) = some .assertionStatement := by
  simp [handlerSearchContinuesFrom, HandlerExit.isThrow]

theorem searchNotContinues_precondition :
    handlerSearchContinuesFrom .precondition (.throws 1) = none := by
  simp [handlerSearchContinuesFrom, HandlerExit.isThrow]

/-- [basic.contract.eval]/20: to *evaluate in sequence* a list `R` of contract
assertions, construct a list `S` such that all elements of `R` are in `S`, each
element of `R` may be repeated an implementation-defined number of times within
`S`, and if `A` precedes `B` in `R` then the first occurrence of `A` precedes
the first occurrence of `B` in `S`; then evaluate each element of `S` in order. -/
def firstIdx (a : Nat) (S : List Nat) : Nat := S.idxOf a

/-- Decidable form of the requirements on `S`. -/
def evalSequenceB (R : List Nat) (S : List Nat) (maxEvaluations : Nat) : Bool :=
  (R.all (fun r => S.contains r)) &&
    (R.all (fun r => S.count r ≤ maxEvaluations)) &&
    ((R.zipIdx).all fun (a, ia) => (R.zipIdx).all fun (b, ib) =>
      ia < ib → firstIdx a S < firstIdx b S) &&
    (S.all (fun x => R.contains x))

/-- The list `S` is a valid sequence of evaluations of `R` with at most
`maxEvaluations` evaluations of each element. -/
def EvalSequence (R : List Nat) (S : List Nat) (maxEvaluations : Nat) : Prop :=
  evalSequenceB R S maxEvaluations = true

/-- The evaluation of each element of `S` is sequenced in the order of `S`. -/
def EvaluatedInOrder (Sq : Sequencing Nat) (S : List Nat) : Prop :=
  ∀ i j, i < j → j < S.length → Sq.Seq (S[i]!) (S[j]!)

/-- [basic.contract.eval]/20 example: `contract_assert(i > 0); // #1` and
`contract_assert(i < 10); // #2` with `R = [#1, #2]`. -/
def exampleR : List Nat := [1, 2]

/- Valid sequences of evaluations: `#1 #2`, `#1 #1 #2 #2`, `#1 #2 #1 #2`,
`#1 #2 #2 #1` (with at most 2 evaluations of each). -/
example : EvalSequence exampleR [1, 2] 2 := by unfold EvalSequence; decide
example : EvalSequence exampleR [1, 1, 2, 2] 2 := by unfold EvalSequence; decide
example : EvalSequence exampleR [1, 2, 1, 2] 2 := by unfold EvalSequence; decide
example : EvalSequence exampleR [1, 2, 2, 1] 2 := by unfold EvalSequence; decide

/-- Invalid sequence of evaluations: `#2 #1`. -/
example : ¬ EvalSequence exampleR [2, 1] 2 := by unfold EvalSequence; decide

/-- An element repeated more than the implementation-defined maximum is not a
valid sequence. -/
example : ¬ EvalSequence exampleR [1, 1, 1, 2] 2 := by unfold EvalSequence; decide

/-- A list containing an assertion not in `R` is not a valid sequence. -/
example : ¬ EvalSequence exampleR [1, 3] 2 := by unfold EvalSequence; decide

/-- By default, no repeated evaluations should be performed
([basic.contract.eval]/21, recommended): the default sequence is `R` itself. -/
/- By default, no repeated evaluations should be performed
([basic.contract.eval]/21, recommended): with `defaultMaxRepetitions = 1`, the
sequence `R` itself is valid and a repeated evaluation is not. -/
example : EvalSequence exampleR exampleR 1 := by unfold EvalSequence; decide

example : ¬ EvalSequence exampleR [1, 1, 2] 1 := by unfold EvalSequence; decide

/-- [basic.contract.eval]/21 recommended: an implementation should provide an
option to perform a specified number of repeated evaluations for contract
assertions. -/
def repeatedEvaluations (I : ContractEvaluationImplementation) : Nat := I.maxRepetitions

/-! ## [basic.contract.handler]: Contract-violation handler -/

/-- The parameter of the contract-violation handler. -/
inductive HandlerParameter where
  /-- Lvalue reference to `const std::contracts::contract_violation`. -/
  | constContractViolationRef
  /-- Anything else. -/
  | other (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- The return type of a function. -/
inductive ReturnType where
  | void
  | other (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- [basic.contract.handler]/1: the contract-violation handler of a program is
a function named `::handle_contract_violation` with a single parameter of type
`lvalue reference to const std::contracts::contract_violation`, returning
`void`; it may have a non-throwing exception specification. -/
structure ContractViolationHandler where
  /-- The name: `::handle_contract_violation`. -/
  name : String := "handle_contract_violation"
  /-- The single parameter. -/
  parameter : HandlerParameter
  /-- The return type. -/
  returnType : ReturnType
  /-- May have a non-throwing exception specification. -/
  nonThrowingSpecAllowed : Bool := true
  /-- Whether this is the implementation-provided default handler. -/
  isDefault : Bool

/-- A handler is well-formed only with the required signature. -/
def handlerConforms (h : ContractViolationHandler) : Conformance :=
  if h.name = "handle_contract_violation" ∧ h.returnType = .void ∧
      h.parameter = .constContractViolationRef then .wellFormed else .illFormed

theorem handlerConforms_default :
    handlerConforms ⟨"handle_contract_violation", .constContractViolationRef, .void, true, true⟩ = .wellFormed := by
  simp [handlerConforms]

theorem handlerConforms_wrongParam :
    handlerConforms ⟨"handle_contract_violation", .other "int", .void, true, false⟩ = .illFormed := by
  simp [handlerConforms]

theorem handlerConforms_wrongReturn :
    handlerConforms ⟨"handle_contract_violation", .constContractViolationRef, .other "int", true, false⟩ = .illFormed := by
  simp [handlerConforms]

/- Note: no declaration for the default contract-violation handler is provided
by any standard library header. -/
def stdHeadersDeclaringDefaultHandler : List String := []

#guard stdHeadersDeclaringDefaultHandler.isEmpty = true

/-- [basic.contract.handler]/2 recommended: the default contract-violation
handler should produce diagnostic output that suitably formats the most
relevant contents of the `contract_violation` object, rate-limited for
potentially repeated violations of observed contract assertions, and then
return normally. -/
structure DefaultHandlerRecommended (diagnostic : ContractViolationInfo → String)
    (rateLimited : Nat → Bool) where
  /-- Diagnostic output formats the contents of the object. -/
  formats : ∀ v, (diagnostic v).length > 0
  /-- Output is rate-limited for repeated violations. -/
  rateLimit : ∃ n, rateLimited n
  /-- The handler returns normally. -/
  returnsNormally : Bool

/-- [basic.contract.handler]/3: it is implementation-defined whether the
contract-violation handler is replaceable ([term.replaceable.function]); if it
is not replaceable, a declaration of a replacement function for the
contract-violation handler is ill-formed, no diagnostic required. -/
structure HandlerImplementation where
  /-- Whether the handler is replaceable. -/
  replaceable : Bool
  /-- The implementation shall provide a default handler. -/
  default : ContractViolationHandler
  default_isDefault : default.isDefault = true

def replacementConformance (I : HandlerImplementation) : Conformance :=
  if I.replaceable then .wellFormed else .illFormedNDR

theorem replacement_replaceable (I : HandlerImplementation) (h : I.replaceable = true) :
    replacementConformance I = .wellFormed := by
  simp [replacementConformance, h]

theorem replacement_notReplaceable (I : HandlerImplementation) (h : I.replaceable = false) :
    replacementConformance I = .illFormedNDR := by
  simp [replacementConformance, h]

end CppStd.Basic.Part05
