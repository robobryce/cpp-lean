import CppStd.Core
import CppStd.Grammar
import CppStd.Exceptions.Part01.Types

/-!
# [except.throw]/1–9: throwing an exception, exception objects, uncaught exceptions
-/

namespace CppStd.Exceptions.Part01

open CppType QualType

/-! ## Contexts from which an exception is thrown ([except.throw]/1) -/

/-- [except.throw]/1: throwing an exception transfers control to a handler.
An exception can be thrown from one of the following contexts. -/
inductive ThrowContext where
  /-- A `throw-expression` ([expr.throw]). -/
  | throwExpression
  /-- An allocation function ([basic.stc.dynamic.allocation]). -/
  | allocationFunction
  /-- `dynamic_cast` ([expr.dynamic.cast]). -/
  | dynamicCast
  /-- `typeid` ([expr.typeid]). -/
  | typeid
  /-- A `new-expression` ([expr.new]). -/
  | newExpression
  /-- A standard library function ([structure.specifications]). -/
  | libraryFunction
  deriving Repr, DecidableEq, Inhabited

/-- An object is passed and the type of that object determines which handlers
can catch it ([except.throw]/1): a thrown exception object. -/
structure ExceptionObject where
  /-- The type `E` of the exception object. -/
  type : CppType
  /-- The context it was thrown from. -/
  context : ThrowContext
  deriving Inhabited

/-- The example of [except.throw]/1: `throw "Help!"` can be caught by a
handler of `const char*` type. -/
example : exampleContext.isMatch (ExceptionDeclaration.decl none {} TypeContext.constCharPtr)
    TypeContext.constCharPtr = true := by decide

/-- `throw Overflow('+', x, 3.45e107)` can be caught by a handler for
exceptions of type `Overflow&`. -/
example : exampleContext.isMatch (ExceptionDeclaration.decl (some .lvalue) {} overflow) overflow = true := by
  decide

/-! ## The nearest handler ([except.throw]/2) -/

/-- A `try` block entered by the thread of control: the `compound-statement`
or `ctor-initializer` following the `try` keyword. -/
structure TryBlockEntry where
  /-- Nesting depth: handlers of more recently entered try blocks are nearer. -/
  enteredAt : Nat
  /-- Whether the block has been exited. -/
  exited : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Among a list of handlers of entered try blocks, the one whose block was
entered most recently; ties go to the later handler. -/
def pickNewest : List (Nat × ExceptionDeclaration) → Option (Nat × ExceptionDeclaration)
  | [] => none
  | (n, d) :: t =>
      match pickNewest t with
      | none => some (n, d)
      | some (n', _) => if n' > n then pickNewest t else some (n, d)

/-- [except.throw]/2: control is transferred to the nearest handler with a
matching type ([except.handle]); "nearest" means the handler for which the
`compound-statement` or `ctor-initializer` following the `try` keyword was
most recently entered by the thread of control and not yet exited. -/
def nearestHandler (ctx : TypeContext) (E : CppType)
    (handlers : List (Nat × ExceptionDeclaration)) (now : Nat) : Option (Nat × ExceptionDeclaration) :=
  pickNewest (handlers.filter fun (n, d) => n < now && ctx.isMatch d E)

theorem pickNewest_eq_none_iff (l : List (Nat × ExceptionDeclaration)) :
    pickNewest l = none ↔ l = [] := by
  cases l with
  | nil => simp [pickNewest]
  | cons hd t =>
      rw [pickNewest]
      cases ht : pickNewest t with
      | none => simp
      | some p =>
          split
          · simp
          · split <;> simp

theorem pickNewest_spec : ∀ (l : List (Nat × ExceptionDeclaration)) h,
    pickNewest l = some h → h ∈ l ∧ ∀ h' ∈ l, h'.1 ≤ h.1 := by
  intro l
  induction l with
  | nil => intro h hh; simp [pickNewest] at hh
  | cons hd t ih =>
      obtain ⟨n, d⟩ := hd
      intro h hh
      rw [pickNewest] at hh
      cases ht : pickNewest t with
      | none =>
          simp only [ht] at hh
          simp only [Option.some.injEq] at hh
          subst hh
          refine ⟨List.mem_cons_self, ?_⟩
          intro h' h'h'
          rcases List.mem_cons.mp h'h' with rfl | h'h'
          · exact Nat.le_refl n
          · rw [(pickNewest_eq_none_iff t).mp ht] at h'h'
            exact absurd h'h' (by simp)
      | some p =>
          simp only [ht] at hh
          by_cases hgt : p.1 > n
          · rw [if_pos hgt] at hh
            simp only [Option.some.injEq] at hh
            subst hh
            obtain ⟨hmem, hmax⟩ := ih p ht
            refine ⟨List.mem_cons_of_mem _ hmem, fun h' h'h' => ?_⟩
            rcases List.mem_cons.mp h'h' with rfl | hm
            · exact Nat.le_of_lt hgt
            · exact hmax h' hm
          · rw [if_neg hgt] at hh
            simp only [Option.some.injEq] at hh
            subst hh
            refine ⟨List.mem_cons_self, ?_⟩
            intro h' h'h'
            rcases List.mem_cons.mp h'h' with rfl | h'h'
            · exact Nat.le_refl n
            · obtain ⟨-, hmax⟩ := ih p ht
              exact Nat.le_trans (hmax h' h'h') (Nat.le_of_not_gt hgt)

theorem nearestHandler_spec (ctx : TypeContext) (E : CppType)
    (handlers : List (Nat × ExceptionDeclaration)) (now : Nat) (h : Nat × ExceptionDeclaration)
    (hh : nearestHandler ctx E handlers now = some h) :
    h ∈ handlers ∧ h.1 < now ∧ ctx.isMatch h.2 E = true ∧
      ∀ h' ∈ handlers, h'.1 < now → ctx.isMatch h'.2 E = true → h'.1 ≤ h.1 := by
  rw [nearestHandler] at hh
  obtain ⟨hmem, hmax⟩ := pickNewest_spec _ h hh
  simp only [List.mem_filter, decide_eq_true_eq, Bool.and_eq_true] at hmem
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, ?_⟩
  intro h' h'h' h'now h'match
  rcases h' with ⟨n', d'⟩
  have hf : (fun (n, d) => decide (n < now) && ctx.isMatch d E) (n', d') = true := by
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨h'now, h'match⟩
  exact hmax (n', d') (List.mem_filter.mpr ⟨h'h', hf⟩)

/-- With no entered try block there is no handler. -/
example : nearestHandler exampleContext overflow [] 0 = none := by decide

/-- The more recently entered matching try block wins ([except.handle]/4). -/
example : nearestHandler exampleContext overflow
    [(0, ExceptionDeclaration.decl none {} overflow), (1, ExceptionDeclaration.decl none {} matherr)] 2 =
    some (1, ExceptionDeclaration.decl none {} matherr) := by decide

/-! ## The exception object ([except.throw]/4) -/

/-- [except.throw]/4: the points of potential destruction for the exception object. -/
inductive DestructionPoint where
  /-- When an active handler for the exception exits by any means other than
  rethrowing, immediately after the destruction of the object (if any) declared
  in the `exception-declaration` in the handler. -/
  | handlerExit
  /-- When an object of type `std::exception_ptr` ([propagation]) that refers
  to the exception object is destroyed, before the destructor of
  `std::exception_ptr` returns. -/
  | exceptionPtrDestroyed
  deriving Repr, DecidableEq, Inhabited

/-- Memory for the exception object is allocated in an unspecified way; if a
handler exits by rethrowing, control is passed to another handler for the
same exception object. -/
def rethrownObject (eo : ExceptionObject) : ExceptionObject := eo

theorem rethrownObject_same (eo : ExceptionObject) : rethrownObject eo = eo := rfl

/-- Among all points of potential destruction there is an unspecified last one
where the exception object is destroyed; all other points happen before that
last one ([intro.races]). A list of destruction points is *consistent* when
the designated last point is the designated one. -/
def consistentDestructionOrder (points : List DestructionPoint) (last : DestructionPoint) : Bool :=
  points.isEmpty || last ∈ points

/-- The exception object is destroyed exactly at the last point. -/
theorem consistentDestructionOrder_singleton (p : DestructionPoint) :
    consistentDestructionOrder [p] p = true := by simp [consistentDestructionOrder]

/-! ## Copy-initialization of the exception object ([except.throw]/5) -/

/-- [except.throw]/5: let `T` denote the type of the exception object.
Copy-initialization of an object of type `T` from an lvalue of type
`const T` in a context unrelated to `T` shall be well-formed. -/
def exceptionObjectRequirement (c : TypeContext) (T : CppType) : Requirement where
  holds := c.exceptionObjectTypeOK T = true
  onViolation := .illFormed

/-- [except.throw]/5 as a requirement. -/
def copyInitRequirement (c : TypeContext) (T : CppType) : Requirement where
  holds := c.copyInitFromConstLvalueWellFormed T = true
  onViolation := .illFormed

/-- If `T` is a class type, the selected constructor is odr-used
([basic.def.odr]) and the destructor of `T` is potentially invoked ([class.dtor]);
see `throwOdrUses` and `throwPotentiallyInvokesDestructor`. -/
example : TypeContext.throwOdrUses (EntityId.mk 100) (class_ (EntityId.mk 1)) = [EntityId.mk 100] := by decide

/-! ## Uncaught exceptions ([except.throw]/7–9) -/

/-- [except.throw]/7: an exception is considered *uncaught* after completing
the initialization of the exception object until completing the activation of
a handler for the exception ([except.handle]). -/
inductive ExceptionPhase where
  /-- Before the exception object is initialized: not yet thrown. -/
  | notYetThrown
  /-- After initialization of the exception object, before a handler is active. -/
  | uncaught
  /-- A handler for the exception is active. -/
  | handled
  /-- The exception object has been destroyed. -/
  | finished
  deriving Repr, DecidableEq, Inhabited

/-- An exception is uncaught exactly in the `uncaught` phase. -/
def ExceptionPhase.isUncaught : ExceptionPhase → Bool
  | notYetThrown => false
  | uncaught => true
  | handled => false
  | finished => false

/-- The phase advances by these events. -/
inductive ExceptionEvent where
  /-- Completing the initialization of the exception object. -/
  | initialized
  /-- Completing the activation of a handler. -/
  | handlerActivated
  /-- The handler exits without rethrowing. -/
  | handlerExited
  /-- The exception object is destroyed. -/
  | destroyed
  deriving Repr, DecidableEq, Inhabited

/-- The phase transition function; events that cannot occur in a phase leave it
unchanged. -/
def ExceptionPhase.step : ExceptionPhase → ExceptionEvent → ExceptionPhase
  | notYetThrown, ExceptionEvent.initialized => uncaught
  | uncaught, ExceptionEvent.handlerActivated => handled
  | handled, ExceptionEvent.handlerExited => finished
  | p, _ => p

/-- After initialization the exception is uncaught. -/
theorem step_initialized :
    (ExceptionPhase.notYetThrown.step ExceptionEvent.initialized).isUncaught = true := rfl

/-- Once a handler is activated, the exception is no longer uncaught. -/
theorem step_handlerActivated (p : ExceptionPhase) :
    (p.step ExceptionEvent.handlerActivated).isUncaught = false := by
  cases p <;> rfl

/-- As a consequence of [except.throw]/7, an exception is considered uncaught
during any stack unwinding resulting from it being thrown: unwinding happens
between initialization and handler activation. -/
example : (ExceptionPhase.uncaught.step ExceptionEvent.handlerActivated).isUncaught = false := by decide

/-- The state of a thread's uncaught exceptions. -/
structure ThreadExceptionState where
  /-- Phases of the exceptions that have been thrown and not finished. -/
  phases : List ExceptionPhase
  deriving Repr, DecidableEq, Inhabited

def countUncaught : List ExceptionPhase → Nat
  | [] => 0
  | p :: ps => (if p.isUncaught then 1 else 0) + countUncaught ps

def countHandled : List ExceptionPhase → Nat
  | [] => 0
  | p :: ps => (if p = ExceptionPhase.handled then 1 else 0) + countHandled ps

/-- [except.throw]/7 note: `std::uncaught_exceptions()` returns the number of
uncaught exceptions in the current thread. -/
def uncaughtExceptions (s : ThreadExceptionState) : Nat := countUncaught s.phases

/-- [except.throw]/8: if an exception is rethrown ([expr.throw], [propagation]),
it is considered uncaught from the point of rethrow until the rethrown
exception is caught. -/
def rethrow (s : ThreadExceptionState) : ThreadExceptionState :=
  { s with phases := s.phases.map fun p => if p = ExceptionPhase.handled then ExceptionPhase.uncaught else p }

theorem countUncaught_map_rethrow (l : List ExceptionPhase) :
    countUncaught (l.map fun p => if p = ExceptionPhase.handled then ExceptionPhase.uncaught else p) =
      countUncaught l + countHandled l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
      cases p <;>
        simp [countUncaught, countHandled, ih, ExceptionPhase.isUncaught, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm]

/-- Rethrowing makes every currently handled exception uncaught. -/
theorem rethrow_uncaught (s : ThreadExceptionState) :
    uncaughtExceptions (rethrow s) = uncaughtExceptions s + countHandled s.phases := by
  simp only [rethrow, uncaughtExceptions]
  exact countUncaught_map_rethrow s.phases

theorem countHandled_pos_of_mem (l : List ExceptionPhase) (h : ExceptionPhase.handled ∈ l) :
    0 < countHandled l := by
  induction l with
  | nil => cases h
  | cons p ps ih =>
      cases p with
      | handled =>
          simp only [countHandled]
          show 0 < 1 + countHandled ps
          exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _)
      | _ =>
          have hne : ∀ q : ExceptionPhase, q ≠ ExceptionPhase.handled →
              countHandled (q :: ps) = countHandled ps := by
            intro q hq
            simp only [countHandled, if_neg hq, Nat.zero_add]
          rw [hne _ (by decide)]
          cases h
          exact ih (by assumption)

/-- If a handled exception exists, rethrowing adds at least one uncaught exception. -/
theorem rethrow_uncaught_of_handled (s : ThreadExceptionState) (h : ExceptionPhase.handled ∈ s.phases) :
    uncaughtExceptions s + 1 ≤ uncaughtExceptions (rethrow s) := by
  rw [rethrow_uncaught]
  exact Nat.add_le_add_left (countHandled_pos_of_mem s.phases h) _

/-- The example of [except.throw]/8: with one handled exception, rethrowing
makes it uncaught. -/
example : uncaughtExceptions (rethrow ⟨[ExceptionPhase.handled]⟩) = 1 := by decide

/-- An exception that is uncaught during unwinding counts as uncaught. -/
example : uncaughtExceptions ⟨[ExceptionPhase.uncaught]⟩ = 1 := by decide
example : uncaughtExceptions ⟨[]⟩ = 0 := by decide
example : uncaughtExceptions ⟨[ExceptionPhase.handled, ExceptionPhase.uncaught]⟩ = 1 := by decide

end CppStd.Exceptions.Part01
