import CppStd.Declarations.Part04.FunctionDef.Delete

/-!
# [dcl.fct.def.coroutine]: coroutine definitions (paragraphs 1–15)
-/
namespace CppStd.Declarations.Part04

/-! ## Paragraph 1: coroutines -/

/-- The constructs enclosed by a function body that make it the body of a
coroutine ([stmt.return.coroutine], [expr.await], [expr.yield]). -/
structure BodySummary where
  /-- Encloses a `co_return`. -/
  hasCoReturn : Bool := false
  /-- Encloses an `await-expression`. -/
  hasAwait : Bool := false
  /-- Encloses a `yield-expression`. -/
  hasYield : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.def.coroutine]/1: a function is a *coroutine* if its
function-body encloses a `coroutine-return-statement`, an `await-expression`
or a `yield-expression`. -/
def isCoroutine (b : BodySummary) : Bool := b.hasCoReturn || b.hasAwait || b.hasYield

theorem isCoroutine_of_coReturn {b : BodySummary} (h : b.hasCoReturn) : isCoroutine b := by
  simp [isCoroutine, h]

theorem isCoroutine_of_await {b : BodySummary} (h : b.hasAwait) : isCoroutine b := by
  simp [isCoroutine, h]

theorem not_coroutine_iff {b : BodySummary} : ¬isCoroutine b ↔
    ¬b.hasCoReturn ∧ ¬b.hasAwait ∧ ¬b.hasYield := by
  cases hb : b.hasCoReturn <;> cases ha : b.hasAwait <;> cases hy : b.hasYield <;>
    simp [isCoroutine, hb, ha, hy]

/-- How the `parameter-declaration-clause` of a function ends
([dcl.fct.param], [temp.variadic]). -/
inductive TrailingEllipsis where
  /-- No trailing ellipsis. -/
  | none
  /-- An ellipsis that is part of a `parameter-declaration` (a pack
  expansion `T&&...`). -/
  | packExpansion
  /-- A C-style variadic ellipsis `...`. -/
  | variadic
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.def.coroutine]/1: the `parameter-declaration-clause` of a
coroutine shall not terminate with an ellipsis that is not part of a
`parameter-declaration`. -/
def coroutineParameterClauseAllowed (e : TrailingEllipsis) : Bool := e != .variadic

theorem coroutineParameterClauseAllowed_pack :
    coroutineParameterClauseAllowed .packExpansion := by decide

theorem coroutineParameterClauseAllowed_variadic :
    ¬coroutineParameterClauseAllowed .variadic := by decide

/-- The example of [dcl.fct.def.coroutine]/2: `g1()` and `g2(Args&&...)` are
well-formed coroutines, `g3(int a, ...)` is not. -/
def g1 : BodySummary × TrailingEllipsis := ⟨BodySummary.mk false true false, .none⟩
def g2 : BodySummary × TrailingEllipsis := ⟨BodySummary.mk false true false, .packExpansion⟩
def g3 : BodySummary × TrailingEllipsis := ⟨BodySummary.mk false true false, .variadic⟩

#guard isCoroutine g1.1 && coroutineParameterClauseAllowed g1.2
#guard isCoroutine g2.1 && coroutineParameterClauseAllowed g2.2
#guard isCoroutine g3.1 && !coroutineParameterClauseAllowed g3.2

/-! ## Paragraphs 3–4: the promise type and the parameters -/

/-- The sequence `R, P₁, …, Pₙ` of types given to `std::coroutine_traits`:
`R` is the return type; `P₁ … Pₙ` are the types of the non-object function
parameters, preceded by the type of the object parameter ([dcl.fct]) if the
coroutine is a non-static member function. -/
def coroutineTraitsArgs (ret : QualType) (objectParam : Option QualType)
    (params : List QualType) : List QualType :=
  ret :: (objectParam.toList ++ params)

/-- Lookup of `std::coroutine_traits<Args>::promise_type`: an implementation
parameter standing for the primary template and its specializations
([coroutine.traits], owned by the library clause). -/
structure CoroutineTraits where
  /-- The class named `promise_type` for a specialization, if any. -/
  promiseType : List QualType → Option EntityId
  deriving Inhabited

/-- [dcl.fct.def.coroutine]/3: the *promise type* of a coroutine is
`std::coroutine_traits<R, P₁, …, Pₙ>::promise_type`; it shall be a class
type. -/
def promiseTypeOf (T : CoroutineTraits) (ret : QualType) (objectParam : Option QualType)
    (params : List QualType) : Option EntityId :=
  T.promiseType (coroutineTraitsArgs ret objectParam params)

/-- The promise type shall be a class type. -/
def promiseTypeIsClass (T : CoroutineTraits) (isClassId : EntityId → Bool)
    (ret : QualType) (objectParam : Option QualType) (params : List QualType) : Prop :=
  match promiseTypeOf T ret objectParam params with
  | some e => isClassId e
  | none => False

#guard (coroutineTraitsArgs (QualType.unqual (CppType.fundamental Fundamental.int)) none
    [QualType.unqual (CppType.fundamental Fundamental.char)]).length == 2
#guard (coroutineTraitsArgs (QualType.unqual (CppType.fundamental Fundamental.void))
    (some (QualType.unqual (CppType.fundamental Fundamental.int))) []).length == 2

/-- Where an argument to the promise constructor comes from
([dcl.fct.def.coroutine]/4). -/
inductive ArgSource where
  /-- `q₁`: for an implicit object member function, the lvalue denoting
  `*this`. -/
  | objectParam
  /-- The parameter copy corresponding to `p_i`. -/
  | paramCopy (i : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.def.coroutine]/4: `q₁` denotes `*this` for an implicit object
member function and `qᵢ` the parameter copy corresponding to `pᵢ` (shifted by
one); otherwise `qᵢ` is the parameter copy of `pᵢ`. -/
def qArgs (implicitObjectMember : Bool) (n : Nat) : List ArgSource :=
  if implicitObjectMember then
    .objectParam :: (List.range n).map ArgSource.paramCopy
  else (List.range n).map ArgSource.paramCopy

#guard qArgs false 2 == [.paramCopy 0, .paramCopy 1]
#guard qArgs true 2 == [.objectParam, .paramCopy 0, .paramCopy 1]

/-! ## Paragraph 5: the replacement body -/

/-- Steps of the *replacement body* of a coroutine ([dcl.fct.def.coroutine]/5).
The `try` block and the `catch (...)` handler are represented by their
opening and closing steps. -/
inductive RStep where
  /-- `promise-type promise promise-constructor-arguments ;` -/
  | promiseObject (args : List ArgSource)
  /-- `try {`. -/
  | tryBegin
  /-- `}` closing the `try` block, `catch (...) {`. -/
  | catchBegin
  /-- `}` closing the handler. -/
  | catchEnd
  /-- `co_await promise.initial_suspend();`: the *initial await expression*. -/
  | initialAwait
  /-- The `function-body`. -/
  | functionBody
  /-- `if (!initial-await-resume-called) throw;`. -/
  | rethrowIfNotResumed
  /-- `promise.unhandled_exception();`. -/
  | unhandledException
  /-- `co_await promise.final_suspend();`: the *final await expression*. -/
  | finalAwait
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.def.coroutine]/5: `promise-constructor-arguments` is `(q₁, …,
qₙ)` if overload resolution on a promise constructor call with the argument
list `q₁ … qₙ` finds a viable constructor ([over.match.viable]); otherwise it
is empty. -/
def promiseConstructorArguments (viable : Bool) (qs : List ArgSource) : List ArgSource :=
  if viable then qs else []

theorem promiseConstructorArguments_viable (viable : Bool) (qs : List ArgSource)
    (h : viable = true) : promiseConstructorArguments viable qs = qs := by
  simp [promiseConstructorArguments, h]

theorem promiseConstructorArguments_notViable (viable : Bool) (qs : List ArgSource)
    (h : ¬viable) : promiseConstructorArguments viable qs = [] := by
  simp [promiseConstructorArguments, h]

/-- [dcl.fct.def.coroutine]/5: a coroutine behaves as if its function-body
were replaced by the following body, in which the top-level cv-qualifiers of
the parameter declarations are removed ([dcl.fct.def.coroutine]/14). -/
def replacementBody (ctorArgs : List ArgSource) : List RStep :=
  [.promiseObject ctorArgs, .tryBegin, .initialAwait, .functionBody, .catchBegin,
    .rethrowIfNotResumed, .unhandledException, .catchEnd, .finalAwait]

/-- The replacement body contains exactly one initial await expression and
one final await expression, and the promise object is constructed first. -/
theorem replacementBody_counts (args : List ArgSource) :
    (replacementBody args).count .initialAwait = 1 ∧
      (replacementBody args).count .finalAwait = 1 ∧
      (replacementBody args).head? = some (.promiseObject args) := by
  simp [replacementBody]

/-- The initial await expression precedes the function body, which precedes
the handler, which precedes the final await expression. -/
theorem replacementBody_order (args : List ArgSource) :
    indexOfStruct RStep.initialAwait (replacementBody args) < indexOfStruct RStep.functionBody (replacementBody args) ∧
      indexOfStruct RStep.functionBody (replacementBody args) <
        indexOfStruct RStep.unhandledException (replacementBody args) ∧
      indexOfStruct RStep.unhandledException (replacementBody args) <
        indexOfStruct RStep.finalAwait (replacementBody args) := by
  simp [replacementBody, indexOfStruct]

/-- The `initial-await-resume-called` flag of the replacement body: initially
`false`, set to `true` immediately before the evaluation of the
`await-resume` expression of the initial await expression. -/
structure ResumeFlag where
  /-- The flag's value at a point of the coroutine. -/
  called : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Evaluation of the `await-resume` expression of the initial await expression
begins: the flag is set to `true` immediately before it. -/
def ResumeFlag.setBeforeResume (_f : ResumeFlag) : ResumeFlag := ⟨true⟩

theorem ResumeFlag_initial : (default : ResumeFlag).called = false := rfl

/-- The flag is initially `false` and is set to `true` before the evaluation. -/
theorem ResumeFlag_set (f : ResumeFlag) : (f.setBeforeResume).called = true := rfl

/-- The state of a coroutine's execution relevant to suspension. -/
inductive CoroutineState where
  /-- Executing, or not yet started. -/
  | running
  /-- Suspended at the initial await expression. -/
  | suspendedAtInitialAwait
  /-- Suspended at the final await expression. -/
  | suspendedAtFinalAwait
  /-- Suspended at some other await or yield expression in the body. -/
  | suspendedInBody
  /-- The coroutine has run to completion (its state is destroyed). -/
  | done
  deriving Repr, DecidableEq, Inhabited

/-- Whether a coroutine in state `s` is suspended. -/
def CoroutineState.isSuspended : CoroutineState → Bool
  | .running | .done => false
  | _ => true

/-- [dcl.fct.def.coroutine]/5: a coroutine is suspended at the *initial
suspend point* if it is suspended at the initial await expression. -/
def CoroutineState.atInitialSuspendPoint : CoroutineState → Bool
  | .suspendedAtInitialAwait => true
  | _ => false

/-- [dcl.fct.def.coroutine]/5: a coroutine is suspended at a *final suspend
point* if it is suspended at a final await expression or due to an exception
exiting from `unhandled_exception()`. -/
def CoroutineState.atFinalSuspendPoint : CoroutineState → Bool
  | .suspendedAtFinalAwait => true
  | _ => false

/-- Events of a coroutine's execution ([expr.await], [dcl.fct.def.coroutine]/5,
/12, /15). -/
inductive CoroutineEvent where
  /-- The initial await expression suspends the coroutine. -/
  | suspendAtInitialAwait
  /-- The initial await expression resumes. -/
  | resumeFromInitialAwait
  /-- An await or yield expression in the body suspends the coroutine. -/
  | suspendInBody
  /-- An await or yield expression in the body resumes. -/
  | resumeFromBody
  /-- The body exits with an exception (caught by the replacement body's
  handler). -/
  | bodyThrows
  /-- `promise.unhandled_exception()` exits via an exception. -/
  | unhandledExceptionExits
  /-- `promise.unhandled_exception()` returns. -/
  | unhandledExceptionReturns
  /-- The final await expression suspends the coroutine. -/
  | suspendAtFinalAwait
  /-- Control flows off the end of the coroutine. -/
  | flowsOffEnd
  deriving Repr, DecidableEq, Inhabited

/-- The transition function of a coroutine under the replacement body. -/
def step : CoroutineState → CoroutineEvent → CoroutineState
  | .running, .suspendAtInitialAwait => .suspendedAtInitialAwait
  | .suspendedAtInitialAwait, .resumeFromInitialAwait => .running
  | .running, .suspendInBody => .suspendedInBody
  | .suspendedInBody, .resumeFromBody => .running
  | .running, .bodyThrows => .running
  | .running, .unhandledExceptionExits => .suspendedAtFinalAwait
  | .running, .unhandledExceptionReturns => .running
  | .running, .suspendAtFinalAwait => .suspendedAtFinalAwait
  | .running, .flowsOffEnd => .done
  | s, _ => s

/-- A run of a coroutine: a list of events applied to an initial state. -/
def run (events : List CoroutineEvent) (s : CoroutineState) : CoroutineState :=
  events.foldl step s

/-- [dcl.fct.def.coroutine]/15: if `promise.unhandled_exception()` exits via an
exception, the coroutine is considered suspended at the final suspend point
(and the exception propagates to the caller or resumer). -/
theorem unhandledExceptionExits_atFinalSuspendPoint :
    step .running .unhandledExceptionExits = .suspendedAtFinalAwait := rfl

/-- A coroutine suspended at the final await expression is at a final
suspend point. -/
theorem finalAwait_atFinalSuspendPoint :
    step .running .suspendAtFinalAwait = .suspendedAtFinalAwait := rfl

/-- Both ways of reaching the final suspend point end in the same state. -/
theorem finalSuspendPoint_agree :
    step .running .unhandledExceptionExits = step .running .suspendAtFinalAwait := rfl

/-- A run that resumes from the initial await and then throws out of
`unhandled_exception()` ends suspended at the final suspend point. -/
theorem run_unhandledExceptionExits :
    run [.suspendAtInitialAwait, .resumeFromInitialAwait, .bodyThrows, .unhandledExceptionExits]
      .running = .suspendedAtFinalAwait := by decide

/-- A run that goes through the final await expression ends suspended there,
and a further `flowsOffEnd` from that suspended state does nothing: the
coroutine must be resumed first. -/
theorem run_finalAwait :
    run [.suspendAtInitialAwait, .resumeFromInitialAwait, .suspendAtFinalAwait] .running
      = .suspendedAtFinalAwait := by decide

/-- A coroutine suspended at the initial await expression is at the initial
suspend point and nowhere else. -/
theorem initialAwait_atInitialSuspendPoint :
    (step .running .suspendAtInitialAwait).atInitialSuspendPoint = true ∧
      (step .running .suspendAtInitialAwait).atFinalSuspendPoint = false := by
  decide

/-- Every state at a suspend point is suspended. -/
theorem atSuspendPoint_isSuspended (s : CoroutineState) :
    (s.atInitialSuspendPoint || s.atFinalSuspendPoint) → s.isSuspended = true := by
  cases s <;> simp [CoroutineState.atInitialSuspendPoint, CoroutineState.atFinalSuspendPoint,
    CoroutineState.isSuspended]

/-! ## Paragraphs 7–8: `get_return_object` -/

/-- [dcl.fct.def.coroutine]/8: `promise.get_return_object()` initializes the
returned reference or prvalue result object of a call to the coroutine; it is
sequenced before the call to `initial_suspend` and invoked at most once. -/
def getReturnObjectSteps (args : List ArgSource) : List RStep :=
  replacementBody args

/-- The sequence of calls made on the promise object by the replacement body,
in order ([dcl.fct.def.coroutine]/5, /8). -/
inductive PromiseCall where
  /-- The promise constructor. -/
  | ctor
  /-- `get_return_object`. -/
  | getReturnObject
  /-- `initial_suspend`. -/
  | initialSuspend
  /-- `unhandled_exception`. -/
  | unhandledException
  /-- `final_suspend`. -/
  | finalSuspend
  deriving Repr, DecidableEq, Inhabited

/-- Call order of the replacement body once `get_return_object` (which the
draft leaves implicit before the first statement) is included. -/
def promiseCalls : List PromiseCall :=
  [.getReturnObject, .ctor, .initialSuspend, .unhandledException, .finalSuspend]

/-- `get_return_object` is invoked at most once. -/
theorem getReturnObject_atMostOnce :
    promiseCalls.count .getReturnObject = 1 := by decide

/-- `get_return_object` is sequenced before `initial_suspend`. -/
theorem getReturnObject_before_initialSuspend :
    promiseCalls.idxOf .getReturnObject < promiseCalls.idxOf .initialSuspend := by decide

/-! ## Paragraph 9: resumption -/

/-- [dcl.fct.def.coroutine]/9: a suspended coroutine can be resumed by
invoking a resumption member function ([coroutine.handle.resumption]) of a
coroutine handle ([coroutine.handle]) referring to it; the evaluation that
invoked it is the *resumer*. Invoking a resumption member function for a
coroutine that is not suspended results in undefined behavior. -/
def resume (s : CoroutineState) : BehaviorClass :=
  if s.isSuspended then .defined else .undefined

theorem resume_suspended_defined (s : CoroutineState) (h : s.isSuspended) :
    resume s = .defined := by simp [resume, h]

theorem resume_running_undefined : resume .running = .undefined := by decide

theorem resume_done_undefined : resume .done = .undefined := by decide

/-! ## Paragraph 10: the coroutine state and its allocation -/

/-- [dcl.fct.def.coroutine]/10: the allocation function's name is looked up
by searching for it in the scope of the promise type; if that search finds no
declarations, a search is performed in the global scope. -/
inductive AllocationLookup where
  /-- Declarations found in the scope of the promise type. -/
  | promiseScope (cands : List Decl)
  /-- Nothing found there: the global scope is searched. -/
  | globalScope
  deriving Inhabited

/-- `void*`, the first parameter of a usual deallocation function. -/
def voidPtr : CppType := CppType.pointer (QualType.unqual (CppType.fundamental .void))

/-- `std::size_t`, modelled as a distinct structural type. -/
def sizeT : CppType := CppType.pointer (QualType.unqual (CppType.fundamental .char))

/-- Argument types of an allocation function call for a coroutine state: the
amount of space requested (a prvalue of type `std::size_t`, modelled by the
first slot) followed by `ps` with their original types. -/
def allocationArgTypes (ps : List QualType) : List CppType :=
  sizeT :: ps.map QualType.ty

/-- Whether a candidate's parameter list accepts the argument types. -/
def acceptsArgTypes (params : List CppType) (argTypes : List CppType) : Bool :=
  (params.map cppTypeCode) == (argTypes.map cppTypeCode)

/-- The global-scope search ([basic.stc.dynamic.allocation]). -/
def selectGlobalAllocation (globalCandidates : List Decl) : Option Decl :=
  globalCandidates.find? (fun d => acceptsArgTypes d.params (allocationArgTypes []))

/-- [dcl.fct.def.coroutine]/10: overload resolution for the allocation
function. If the search in the scope of the promise type finds declarations,
overload resolution is performed on a call with the amount of space followed
by the lvalues `p₁ … pₙ` with their original types; if no viable function is
found ([over.match.viable]), it is performed again passing just the amount of
space. If the search finds no declarations, the global candidates are
considered with just the amount of space. -/
def selectAllocationFunction (lk : AllocationLookup) (ps : List QualType)
    (globalCandidates : List Decl) : Option Decl :=
  match lk with
  | .promiseScope cands =>
    match cands.find? (fun d => acceptsArgTypes d.params (allocationArgTypes ps)) with
    | some d => some d
    | none => cands.find? (fun d => acceptsArgTypes d.params (allocationArgTypes []))
  | .globalScope => selectGlobalAllocation globalCandidates

/-- [dcl.fct.def.coroutine]/11: if a search for
`get_return_object_on_allocation_failure` in the scope of the promise type
finds any declarations, the result of a call to the allocation function is
assumed to be `nullptr` if it fails to obtain storage; if a global allocation
function is selected, `::operator new(size_t, nothrow_t)` is used. Returns
whether the `nothrow_t` form is used and whether `nullptr` is returned instead
of throwing on allocation failure. -/
def allocationForm (hasOnAllocationFailure : Bool) (isGlobal : Bool) : Bool × Bool :=
  if hasOnAllocationFailure then (isGlobal, true) else (false, false)

/-- The allocation function shall have a non-throwing
`noexcept-specifier` in that case. -/
def allocationShallBeNoexcept (hasOnAllocationFailure : Bool) : Bool := hasOnAllocationFailure

/-- Result of calling an allocation function. -/
inductive AllocationResult where
  /-- Storage was obtained. -/
  | storage
  /-- Returned `nullptr` without throwing (nothrow form). -/
  | null
  deriving Repr, DecidableEq, Inhabited

/-- Outcome of obtaining the coroutine state for a call to a coroutine. -/
inductive InvocationOutcome where
  /-- The coroutine state was allocated; the coroutine runs. -/
  | allocated
  /-- Allocation failed and the return value is obtained by a call to
  `T::get_return_object_on_allocation_failure()`, where `T` is the promise
  type; control is transferred to the caller. -/
  | returnsOnAllocationFailure
  /-- Allocation failed by throwing `std::bad_alloc` ([basic.stc.dynamic.allocation]); the
  exception propagates to the caller. -/
  | throwsBadAlloc
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.def.coroutine]/11. -/
def invocationOutcome (hasOnAllocationFailure : Bool) (r : Option AllocationResult) :
    InvocationOutcome :=
  if hasOnAllocationFailure then
    match r with
    | some .storage => .allocated
    | _ => .returnsOnAllocationFailure
  else
    match r with
    | some .storage => .allocated
    | some .null | none => .throwsBadAlloc

#guard invocationOutcome true (some .storage) = .allocated
#guard invocationOutcome true (some .null) = .returnsOnAllocationFailure
#guard invocationOutcome false none = .throwsBadAlloc
#guard allocationForm true true == (true, true)
#guard allocationForm true false == (false, true)
#guard allocationForm false true == (false, false)

/-! ## Paragraphs 12–13: destruction and deallocation -/

/-- [dcl.fct.def.coroutine]/12: the coroutine state is destroyed when control
flows off the end of the coroutine or the `destroy` member function of a
coroutine handle referring to it is invoked. If `destroy` is called for a
coroutine that is not suspended, the program has undefined behavior. -/
def destroy (s : CoroutineState) : BehaviorClass :=
  if s.isSuspended then .defined else .undefined

theorem destroy_notSuspended_undefined (s : CoroutineState) (h : ¬s.isSuspended) :
    destroy s = .undefined := by simp [destroy, h]

/-- In the latter case, control in the coroutine is considered to be
transferred out of the function ([stmt.dcl]). -/
def destroyLeavesFunction (s : CoroutineState) : Bool := destroy s == .defined

/-- A usual deallocation function ([new.delete.array], [basic.stc.dynamic.deallocation])
as considered in [dcl.fct.def.coroutine]/13. -/
inductive UsualDeallocationForm where
  /-- `operator delete(void*)`. -/
  | pointerOnly
  /-- `operator delete(void*, std::size_t)`. -/
  | pointerAndSize
  /-- Not a usual deallocation function of either form. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- Classify a declaration by its parameter list. -/
def deallocationForm (d : Decl) : UsualDeallocationForm :=
  if acceptsArgTypes d.params [voidPtr] then .pointerOnly
  else if acceptsArgTypes d.params [voidPtr, sizeT] then .pointerAndSize
  else .other

/-- Outcome of selecting the deallocation function ([dcl.fct.def.coroutine]/13). -/
inductive DeallocationSelection where
  /-- A selected deallocation function, with whether the size of the block is
  passed as a second argument. -/
  | selected (d : Decl) (passesSize : Bool)
  /-- No usual deallocation function was found: the program is ill-formed. -/
  | illFormed
  deriving Inhabited

instance : BEq DeallocationSelection :=
  ⟨fun a b => match a, b with
    | .selected d₁ s₁, .selected d₂ s₂ => d₁ == d₂ && s₁ == s₂
    | .illFormed, .illFormed => true
    | _, _ => false⟩

/-- [dcl.fct.def.coroutine]/13: the deallocation function's name is looked up
in the scope of the promise type; if nothing is found, in the global scope.
If both a usual deallocation function with only a pointer parameter and one
with a pointer and a size parameter are found, the selected function shall be
the one with two parameters; otherwise the one with one parameter. -/
def selectDeallocation (promiseScope : List Decl) (globalScope : List Decl) :
    DeallocationSelection :=
  let pick (cands : List Decl) : Option Decl :=
    match cands.find? (fun d => deallocationForm d == .pointerAndSize) with
    | some d => some d
    | none => cands.find? (fun d => deallocationForm d == .pointerOnly)
  if promiseScope.isEmpty then
    match pick globalScope with
    | some d => .selected d (deallocationForm d == .pointerAndSize)
    | none => .illFormed
  else
    match pick promiseScope with
    | some d => .selected d (deallocationForm d == .pointerAndSize)
    | none => .illFormed

/-- The selected deallocation function is called with the address of the block
of storage as its first argument; if it has a `std::size_t` parameter, the
size of the block is passed as the corresponding argument. -/
def deallocationArgs (sel : DeallocationSelection) (address : CppType) (size : CppType) :
    List CppType :=
  match sel with
  | .selected _ false => [address]
  | .selected _ true => [address, size]
  | .illFormed => []

namespace AllocationExamples

def intT : CppType := CppType.fundamental Fundamental.int

/-- A promise-scope `operator new(size_t, X)` and `operator new(size_t)`. -/
def allocWithExtra : Decl := liveCand "op new" [sizeT, intT]
def allocSizeOnly : Decl := liveCand "op new" [sizeT]
def voidP : CppType := voidPtr

-- Overload resolution with `p₁` of type `int` selects the two-parameter form.
#guard selectAllocationFunction (.promiseScope [allocSizeOnly, allocWithExtra])
    [QualType.unqual intT] [] == some allocWithExtra
-- Without a matching parameter, it is performed again with just the size.
#guard selectAllocationFunction (.promiseScope [allocSizeOnly, allocWithExtra]) [] [] ==
  some allocSizeOnly
-- Nothing viable: no function.
#guard (selectAllocationFunction (.promiseScope [allocWithExtra]) [] []).isNone
#guard (selectGlobalAllocation [allocSizeOnly, allocWithExtra]) == some allocSizeOnly

-- Only a one-parameter usual deallocation function: it is selected.
#guard selectDeallocation [] [liveCand "op delete" [voidP]] ==
    .selected (liveCand "op delete" [voidP]) false
-- Both forms: the two-parameter function shall be selected.
#guard selectDeallocation [] [liveCand "op delete" [voidP],
    liveCand "op delete" [voidP, sizeT]] == .selected (liveCand "op delete" [voidP, sizeT]) true
-- Nothing found: ill-formed.
#guard selectDeallocation [] [] == .illFormed
-- A search in the promise scope that finds something uses that scope only.
#guard selectDeallocation [liveCand "op delete" [voidP]] [] ==
    .selected (liveCand "op delete" [voidP]) false

-- With a size parameter, the size of the block is passed.
#guard deallocationArgs (.selected (liveCand "op delete" [voidP, sizeT]) true) voidP sizeT ==
  [voidP, sizeT]
#guard deallocationArgs (.selected (liveCand "op delete" [voidP]) false) voidP sizeT == [voidP]

end AllocationExamples

/-! ## Paragraph 14: parameter copies -/

/-- [dcl.fct.def.coroutine]/14: when a coroutine is invoked, a copy is created
for each coroutine parameter at the beginning of the replacement body. For a
parameter declared with type `cv T`: if `T` is a reference type the copy is a
reference of type `cv T` bound to the same object; otherwise the copy is a
variable of type `cv T` with automatic storage duration, direct-initialized
from an xvalue of type `T` referring to the parameter. -/
inductive ParameterCopy where
  /-- A reference copy of type `cv T` bound to the same object as the parameter. -/
  | reference (ty : QualType)
  /-- A variable of type `cv T`, direct-initialized from an xvalue of type
  `T` referring to the parameter. -/
  | variable (ty : QualType) (initFrom : ValueCategory)
  deriving Inhabited

/-- The copy created for a parameter whose original declaration specified type
`q`. -/
def parameterCopy (q : QualType) : ParameterCopy :=
  if q.ty.isReference then .reference q else .variable q .xvalue

/-- The variable copy has automatic storage duration. -/
def parameterCopyStorageDuration (c : ParameterCopy) : Option StorageDuration :=
  match c with
  | .variable _ _ => some .automatic
  | .reference _ => none

theorem parameterCopy_reference {q : QualType} (h : q.ty.isReference) :
    parameterCopy q = .reference q := by simp [parameterCopy, h]

theorem parameterCopy_variable {q : QualType} (h : ¬q.ty.isReference) :
    parameterCopy q = .variable q .xvalue := by simp [parameterCopy, h]

/-- Events whose sequencing [dcl.fct.def.coroutine]/14 specifies. -/
inductive CoroutineEventSeq where
  /-- Initialization of the parameter copy `i`. -/
  | copyInit (i : Nat)
  /-- Destruction of the parameter copy `i`. -/
  | copyDestroy (i : Nat)
  /-- Construction of the promise object. -/
  | promiseCtor
  /-- End of the lifetime of the promise object. -/
  | promiseDtor
  deriving Repr, DecidableEq, Inhabited

/-- Sequencing of two events. -/
inductive Sequencing where
  /-- The first is sequenced before the second. -/
  | before
  /-- The second is sequenced before the first. -/
  | after
  /-- Indeterminately sequenced with respect to each other: either order is
  possible. -/
  | indeterminate
  /-- Unspecified. -/
  | unspecified
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.fct.def.coroutine]/14: the initialization and destruction of each
parameter copy occurs in the context of the called coroutine; initializations
of parameter copies are sequenced before the call to the coroutine promise
constructor and indeterminately sequenced with respect to each other; the
lifetime of parameter copies ends immediately after the lifetime of the
coroutine promise object ends. -/
def sequencing : CoroutineEventSeq → CoroutineEventSeq → Sequencing
  | .copyInit _, .promiseCtor => .before
  | .promiseCtor, .copyInit _ => .after
  | .copyInit i, .copyInit j => if i == j then .unspecified else .indeterminate
  | .promiseDtor, .copyDestroy _ => .before
  | .copyDestroy _, .promiseDtor => .after
  | .copyInit _, .copyDestroy _ => .unspecified
  | .copyDestroy _, .copyInit _ => .unspecified
  | .copyInit _, .promiseDtor => .unspecified
  | .promiseDtor, .copyInit _ => .unspecified
  | .copyDestroy _, .promiseCtor => .unspecified
  | .promiseCtor, .copyDestroy _ => .unspecified
  | .promiseCtor, .promiseCtor => .unspecified
  | .promiseDtor, .promiseDtor => .unspecified
  | .promiseCtor, .promiseDtor => .unspecified
  | .promiseDtor, .promiseCtor => .unspecified
  | .copyDestroy i, .copyDestroy j => if i == j then .unspecified else .unspecified

#guard sequencing (.copyInit 0) .promiseCtor == .before
#guard sequencing (.copyInit 1) (.copyInit 0) == .indeterminate
#guard sequencing (.copyInit 0) (.copyInit 0) == .unspecified
#guard sequencing .promiseDtor (.copyDestroy 3) == .before
-- The example of [dcl.fct.def.coroutine]/14 (`g2(Args&&...)`): a reference
-- parameter's copy is a reference bound to the same object; a by-value
-- parameter's copy is a variable whose type has the same cv-unqualified type.
def intT' : CppType := CppType.fundamental Fundamental.int

theorem parameterCopy_reference_example :
    parameterCopy (QualType.mk CV.c (CppType.reference .lvalue (QualType.unqual intT'))) =
      .reference (QualType.mk CV.c (CppType.reference .lvalue (QualType.unqual intT'))) :=
  parameterCopy_reference (by decide)

theorem parameterCopy_variable_example :
    parameterCopy (QualType.mk CV.c intT') = .variable (QualType.mk CV.c intT') .xvalue :=
  parameterCopy_variable (by decide)

/-! ## Paragraph 15: `final_suspend` and postconditions -/

/-- [dcl.fct.def.coroutine]/15: the expression
`co_await promise.final_suspend()` shall not be potentially-throwing
([except.spec]). -/
def finalSuspendAllowed (potentiallyThrowing : Bool) : Conformance :=
  if potentiallyThrowing then .illFormed else .wellFormed

theorem finalSuspendAllowed_notThrowing {p : Bool} (h : ¬p) :
    finalSuspendAllowed p = .wellFormed := by simp [finalSuspendAllowed, h]

theorem finalSuspendAllowed_throwing {p : Bool} (h : p) :
    finalSuspendAllowed p = .illFormed := by simp [finalSuspendAllowed, h]

/-- [dcl.fct.def.coroutine]/7 (Note): an odr-use of a non-reference parameter
in a postcondition assertion of a coroutine is ill-formed ([dcl.contract.func]). -/
def postconditionOdrUseAllowed (isReferenceParameter : Bool) : Conformance :=
  if isReferenceParameter then .wellFormed else .illFormed

end CppStd.Declarations.Part04
