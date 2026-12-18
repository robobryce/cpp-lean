import CppStd.Core
import CppStd.Exceptions.Part01.Types
import CppStd.Exceptions.Part01.Grammar
import CppStd.Exceptions.Part01.Throw

/-!
# [except.handle]/4–16: handler selection, activation, function-try-blocks
-/

namespace CppStd.Exceptions.Part01

open CppType QualType

/-! ## Handler selection ([except.handle]/4–6) -/

/-- [except.handle]/4: the handlers for a try block are tried in order of
appearance; the first matching handler is selected. -/
def firstMatch (ctx : TypeContext) (E : CppType) (handlers : List ExceptionDeclaration) :
    Option ExceptionDeclaration :=
  match handlers with
  | [] => none
  | d :: ds => if ctx.isMatch d E then some d else firstMatch ctx E ds

/-- A selected handler matches and is the first matching handler: no handler
appearing before it matches. -/
theorem firstMatch_spec : ∀ (ctx : TypeContext) (E : CppType) (handlers : List ExceptionDeclaration) d,
    firstMatch ctx E handlers = some d → ctx.isMatch d E = true ∧
      ∃ pre suffix, handlers = pre ++ d :: suffix ∧ ∀ d' ∈ pre, ctx.isMatch d' E = false := by
  intro ctx E handlers
  induction handlers with
  | nil => intro d h; simp [firstMatch] at h
  | cons h0 hs ih =>
      intro d h
      rw [firstMatch] at h
      by_cases hm : ctx.isMatch h0 E = true
      · rw [if_pos hm] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨hm, [], hs, rfl, fun d' hd' => absurd hd' (by simp)⟩
      · rw [if_neg hm] at h
        obtain ⟨hmatch, pre, suffix, heq, hmax⟩ := ih d h
        refine ⟨hmatch, h0 :: pre, suffix, by simp [heq], ?_⟩
        intro d' hd'
        rcases List.mem_cons.mp hd' with rfl | hd'
        · exact Bool.eq_false_iff.mpr hm
        · exact hmax d' hd'

/-- The note of [except.handle]/4: placing a handler for a final derived class
after a handler for an unambiguous public base class makes the later handler
unreachable. -/
def unreachable (ctx : TypeContext) (E : CppType) (handlers : List ExceptionDeclaration)
    (d : ExceptionDeclaration) : Prop :=
  d ∈ handlers ∧ ctx.isMatch d E = true ∧ firstMatch ctx E handlers ≠ some d

/-- In the example of [except.handle]/3, an `Underflow` exception reaches the
`Matherr` handler, not an `Underflow` handler placed after it. -/
example : firstMatch exampleContext underflow
    [.decl none {} overflow, .decl none {} matherr, .decl none {} underflow] =
    some (.decl none {} matherr) := by decide

/-- [except.handle]/5: a `...` in a handler's `exception-declaration` specifies
a match for any exception. -/
theorem isMatch_catchAll (ctx : TypeContext) (E : CppType) :
    ctx.isMatch ExceptionDeclaration.catchAll E = true := rfl

/-- [except.handle]/5: if present, a `...` handler shall be the last handler
for its try block. -/
def catchAllLast (handlers : List ExceptionDeclaration) : Bool :=
  match handlers with
  | [] => true
  | [_] => true
  | d :: ds => !(ExceptionDeclaration.isCatchAll d) && catchAllLast ds

/-- The requirement of [except.handle]/5. -/
def catchAllLastRequirement (handlers : List ExceptionDeclaration) : Requirement where
  holds := catchAllLast handlers = true
  onViolation := .illFormed

example : catchAllLast [.decl none {} overflow, .catchAll] = true := by decide
example : catchAllLast [.catchAll, .decl none {} overflow] = false := by decide
example : catchAllLast [.decl none {} overflow] = true := by decide

/-- [except.handle]/6: if no match is found among the handlers for a try block,
the search for a matching handler continues in a dynamically surrounding try
block of the same thread. -/
inductive HandlerSearch where
  /-- The search found a handler in this try block. -/
  | found (d : ExceptionDeclaration)
  /-- No match here; continue with the surrounding try blocks. -/
  | continue
  deriving DecidableEq, Inhabited

/-- Search one try block. -/
def searchBlock (ctx : TypeContext) (E : CppType) (handlers : List ExceptionDeclaration) : HandlerSearch :=
  match firstMatch ctx E handlers with
  | some d => .found d
  | none => .continue

/-- Search a stack of dynamically enclosing try blocks, innermost first. -/
def searchBlocks (ctx : TypeContext) (E : CppType) : List (List ExceptionDeclaration) → HandlerSearch
  | [] => .continue
  | hs :: rest => match searchBlock ctx E hs with
                  | .found d => .found d
                  | .continue => searchBlocks ctx E rest

/-- The outermost block is reached only if no inner block matched. -/
theorem searchBlocks_cons_of_continue (ctx : TypeContext) (E : CppType)
    (hs : List ExceptionDeclaration) (rest : List (List ExceptionDeclaration))
    (h : searchBlock ctx E hs = HandlerSearch.continue) :
    searchBlocks ctx E (hs :: rest) = searchBlocks ctx E rest := by
  rw [searchBlocks, h]

/-- Example: the inner block catches `Overflow`, the outer catches `Matherr`;
an `Underflow` exception propagates to the outer block. -/
example : searchBlocks exampleContext underflow
    [[.decl none {} overflow], [.decl none {} matherr]] = .found (.decl none {} matherr) := by decide

example : searchBlocks exampleContext overflow
    [[.decl none {} overflow], [.decl none {} matherr]] = .found (.decl none {} overflow) := by decide

example : searchBlocks exampleContext (class_ (EntityId.mk 9))
    [[.decl none {} overflow], [.decl none {} matherr]] = .continue := by decide

/-! ## Termination when no handler is found ([except.handle]/7–8) -/

/-- [except.handle]/7: if the search for a handler exits the function body of a
function with a non-throwing exception specification, `std::terminate` is
invoked. This is a run-time effect, not a translation-time rule: an
implementation is not permitted to reject an expression merely because it might
throw from a function with a non-throwing exception specification. -/
def exitInvokesTerminate (spec : ExceptionSpec) : Bool := !spec.isPotentiallyThrowing

/-- The example: `void g() noexcept { f(); throw 42; }` is well-formed even
though `f` is potentially-throwing and the `throw` effectively calls
`std::terminate`. -/
example : exitInvokesTerminate ExceptionSpec.nonThrowing = true := by decide
example : exitInvokesTerminate ExceptionSpec.potentiallyThrowing = false := by decide

/-- Translation-time: calling a potentially-throwing function from a
non-throwing function is well-formed. -/
def callFromNonThrowingWellFormed : Conformance := .wellFormed

/-- [except.handle]/8: if no matching handler is found, `std::terminate` is
invoked; whether or not the stack is unwound before this invocation is
implementation-defined ([except.terminate]). -/
def noHandlerFound (search : HandlerSearch) : Bool :=
  match search with
  | .found _ => false
  | .continue => true

/-- Stack unwinding before `std::terminate` in this situation. -/
def unwindBeforeTerminateNoHandler : BehaviorClass := .implementationDefined

theorem searchBlocks_continue_noHandler (ctx : TypeContext) (E : CppType) : ∀ bs,
    searchBlocks ctx E bs = HandlerSearch.continue → noHandlerFound (searchBlocks ctx E bs) = true := by
  intro bs h
  rw [h]
  rfl

/-! ## Active handlers ([except.handle]/9–10) -/

/-- [except.handle]/9: a handler is considered *active* when initialization is
complete for the parameter (if any) of the catch clause; the stack will have
been unwound at that point. An implicit handler is considered active when
`std::terminate` is entered due to a throw. A handler is no longer considered
active when the catch clause exits. -/
structure HandlerActivation where
  /-- Initialization of the parameter is complete. -/
  parameterInitialized : Bool
  /-- The catch clause has exited. -/
  clauseExited : Bool
  /-- `std::terminate` was entered due to a throw (implicit handler). -/
  terminateEntered : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Whether the handler is active. -/
def HandlerActivation.isActive (h : HandlerActivation) : Bool :=
  (h.parameterInitialized && !h.clauseExited) || (h.terminateEntered && !h.clauseExited)

/-- The stack has been unwound when the handler is active: unwinding completes
before the parameter is initialized. -/
theorem isActive_of_initialized (h : HandlerActivation) (hi : h.parameterInitialized = true)
    (he : h.clauseExited = false) : h.isActive = true := by
  simp [HandlerActivation.isActive, hi, he]

/-- A handler that has exited is not active. -/
theorem notActive_of_exited (h : HandlerActivation) (he : h.clauseExited = true) :
    h.isActive = false := by
  simp [HandlerActivation.isActive, he]

/-- [except.handle]/10: the exception with the most recently activated handler
that is still active is called the *currently handled exception*. -/
structure HandledException where
  /-- Activation depth: larger is more recent. -/
  activatedAt : Nat
  /-- Activation state of its handler. -/
  activation : HandlerActivation
  deriving Repr, DecidableEq, Inhabited

/-- The entry with the largest key; ties go to the later entry. -/
def pickNewestBy {α : Type} : List (Nat × α) → Option (Nat × α)
  | [] => none
  | (n, a) :: t =>
      match pickNewestBy t with
      | none => some (n, a)
      | some (n', _) => if n' > n then pickNewestBy t else some (n, a)

/-- The currently handled exception: the active one activated most recently,
if any ([except.handle]/10). -/
def currentlyHandled (es : List HandledException) : Option HandledException :=
  (pickNewestBy ((es.filter fun e => e.activation.isActive).map fun e => (e.activatedAt, e))).map Prod.snd

/-- No exception is handled when no handler is active. -/
example : currentlyHandled [⟨0, ⟨false, false, false⟩⟩] = none := by decide

/-- The most recently activated active handler's exception is the currently
handled one, even if an older one is still active. -/
def activeHandler : HandlerActivation := ⟨true, false, false⟩
example : currentlyHandled [⟨0, activeHandler⟩, ⟨1, activeHandler⟩] = some ⟨1, activeHandler⟩ := by
  decide

/-- An older active handler becomes current again when the newer one exits. -/
example : currentlyHandled [⟨0, activeHandler⟩, ⟨1, ⟨true, true, false⟩⟩] = some ⟨0, activeHandler⟩ := by
  decide

/-! ## Function-try-blocks ([except.handle]/11–14) -/

/-- [except.handle]/11: referring to any non-static member or base class of an
object in the handler of a `function-try-block` of a constructor or destructor
for that object results in undefined behavior. -/
def memberRefInCtorDtorHandler (fn : FunctionKind) (refersToMemberOrBase : Bool) : BehaviorClass :=
  if (fn = FunctionKind.constructor || fn = FunctionKind.destructor) && refersToMemberOrBase then
    .undefined
  else .defined

example : memberRefInCtorDtorHandler FunctionKind.constructor true = .undefined := by decide
example : memberRefInCtorDtorHandler FunctionKind.ordinary true = .defined := by decide

/-- [except.handle]/12: exceptions thrown in destructors of objects with
static storage duration or in constructors of objects associated with non-block
variables with static storage duration are not caught by a `function-try-block`
on the `main` function; the thread-storage-duration analogues are not caught by
a `function-try-block` on the initial function of the thread. -/
inductive StorageDuration where
  /-- Static storage duration. -/
  | static
  /-- Thread storage duration. -/
  | thread
  /-- Automatic storage duration. -/
  | automatic
  /-- Dynamic storage duration. -/
  | dynamic
  deriving Repr, DecidableEq, Inhabited

/-- The functions whose function-try-blocks are limited by [except.handle]/12. -/
inductive SpecialFunction where
  /-- The `main` function ([basic.start.main]). -/
  | main
  /-- The initial function of a thread ([thread.thread.constr]). -/
  | threadInitial
  deriving Repr, DecidableEq, Inhabited

/-- Whether a throw of the given storage duration is caught by a
`function-try-block` on the given function. -/
def caughtByFunctionTryBlockOf (fn : SpecialFunction) (duration : StorageDuration) : Bool :=
  match fn, duration with
  | .main, .static => false
  | .threadInitial, .thread => false
  | _, _ => true

/-- [except.handle]/13: if a `return` statement appears in a handler of the
`function-try-block` of a constructor, the program is ill-formed. -/
def returnInHandlerConformance (fn : FunctionKind) : Conformance :=
  match fn with
  | .constructor => .illFormed
  | _ => .wellFormed

/-- [except.handle]/14: the currently handled exception is rethrown if control
reaches the end of a handler of the `function-try-block` of a constructor or
destructor. Otherwise, flowing off the end of the `compound-statement` of a
handler of a `function-try-block` is equivalent to flowing off the end of the
`compound-statement` of that function. -/
inductive HandlerExit where
  /-- Control reached the end of the handler's compound-statement. -/
  | flowedOffEnd
  /-- The handler exited by rethrowing (`throw;`). -/
  | rethrew
  deriving Repr, DecidableEq, Inhabited

/-- What happens when control reaches the end of a handler. -/
inductive FlowOffResult where
  /-- The currently handled exception is rethrown. -/
  | rethrows
  /-- Equivalent to flowing off the end of the function's compound-statement. -/
  | returnsFromFunction
  deriving Repr, DecidableEq, Inhabited

/-- The effect of flowing off the end of a handler of a function-try-block. -/
def flowOffEnd (fn : FunctionKind) : FlowOffResult :=
  match fn with
  | FunctionKind.constructor => .rethrows
  | FunctionKind.destructor => .rethrows
  | _ => .returnsFromFunction

/-- Flowing off the end of a handler of a constructor's function-try-block
rethrows. -/
example : flowOffEnd FunctionKind.constructor = FlowOffResult.rethrows := by decide

/-! ## Initialization of the exception-declaration's variable ([except.handle]/15–16) -/

/-- [except.handle]/15: the variable declared by the `exception-declaration`,
of type `cv T` or `cv T&`, is initialized from the exception object, of type
`E`, from the corresponding base class subobject of type `T` if `T` is a base
class of `E`, otherwise from the exception object itself. -/
inductive InitSource where
  /-- Copy-initialized from an lvalue of type `T` designating the corresponding
  base class subobject of the exception object. -/
  | baseClassSubobject
  /-- Copy-initialized from an lvalue of type `E` designating the exception object. -/
  | exceptionObject
  deriving Repr, DecidableEq, Inhabited

/-- How the declared variable of type `T` is initialized from an exception
object of type `E`. -/
def initSource (ctx : TypeContext) (T E : CppType) : InitSource :=
  if !(cppTypeEqb T E) && ctx.isBaseClass T E then .baseClassSubobject else .exceptionObject

/-- A handler for a base class initializes its variable from the base class
subobject of the exception object. -/
example : initSource exampleContext matherr overflow = InitSource.baseClassSubobject := by decide

/-- A handler for the exact type initializes from the whole exception object. -/
example : initSource exampleContext overflow overflow = InitSource.exceptionObject := by decide

/-- [except.handle]/15: the lifetime of the variable ends when the handler
exits, after the destruction of any objects with automatic storage duration
initialized within the handler. -/
inductive HandlerObject where
  /-- The variable declared by the exception-declaration. -/
  | declaredVariable
  /-- An object with automatic storage duration initialized within the handler. -/
  | automaticObject (id : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Destruction order when the handler exits: automatic objects initialized in
the handler are destroyed (in reverse order of construction), then the
declared variable. -/
def handlerExitDestructionOrder (automatics : List Nat) : List HandlerObject :=
  (automatics.reverse.map HandlerObject.automaticObject) ++ [HandlerObject.declaredVariable]

/-- The declared variable is destroyed last. -/
theorem handlerExitDestructionOrder_declaredLast (automatics : List Nat) :
    HandlerObject.declaredVariable ∈ handlerExitDestructionOrder automatics := by
  simp [handlerExitDestructionOrder]

/-- [except.handle]/16: when the handler declares an object, any changes to that
object will not affect the exception object; when the handler declares a
reference, any changes to the referenced object are changes to the exception
object. -/
def changesAffectExceptionObject (d : ExceptionDeclaration) : Bool :=
  match d with
  | ExceptionDeclaration.decl (some _) _ _ => true
  | _ => false

/-- The variable declared is a distinct object exactly when the declaration is
not a reference. -/
theorem changesAffectExceptionObject_iff (d : ExceptionDeclaration) :
    changesAffectExceptionObject d = true ↔ ExceptionDeclaration.isReference d = true := by
  cases d with
  | catchAll => simp [changesAffectExceptionObject, ExceptionDeclaration.isReference]
  | decl r _ _ =>
      cases r <;> simp [changesAffectExceptionObject, ExceptionDeclaration.isReference]

example : changesAffectExceptionObject (.decl none {} overflow) = false := by decide
example : changesAffectExceptionObject (.decl (some .lvalue) {} overflow) = true := by decide

end CppStd.Exceptions.Part01
