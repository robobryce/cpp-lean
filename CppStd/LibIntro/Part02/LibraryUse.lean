import CppStd.Core
import CppStd.LibIntro.Part02.Common

/-!
# [alt.headers], [derived.classes], [replacement.functions], [handler.functions]
-/

namespace CppStd.LibIntro.Part02

/-! ## [alt.headers] Headers -/

/-- The implementation's header files and the standard places for inclusion. -/
structure HeaderFiles where
  /-- Names of the C++ standard library headers ([headers]). -/
  libraryHeaders : List String
  /-- The derived file names ([cpp.include]) provided as part of the implementation. -/
  provided : String → Bool
  /-- Files placed in any of the standard places for a source file to be included. -/
  placedInStandardPlaces : String → Bool
  /-- Whether a file name is equivalent to the derived file name for a header. -/
  equivalentToDerivedName : String → String → Bool

/-- [alt.headers]/1: if a file with a name equivalent to the derived file name
for one of the C++ standard library headers is not provided as part of the
implementation, and a file with that name is placed in any of the standard
places, the behavior is undefined. -/
def altHeadersOutcome (H : HeaderFiles) (file : String) : Outcome :=
  if H.libraryHeaders.any (H.equivalentToDerivedName file) && !H.provided file &&
      H.placedInStandardPlaces file then
    .behavior .undefined
  else .allowed

/-- A file provided by the implementation never triggers the rule. -/
theorem altHeadersOutcome_provided (H : HeaderFiles) (file : String) (h : H.provided file = true) :
    altHeadersOutcome H file = .allowed := by simp [altHeadersOutcome, h]

/-- A file not placed in a standard place never triggers the rule. -/
theorem altHeadersOutcome_notPlaced (H : HeaderFiles) (file : String) (h : H.placedInStandardPlaces file = false) :
    altHeadersOutcome H file = .allowed := by simp [altHeadersOutcome, h]

-- A file named like a library header, not provided, placed in a standard place:
-- undefined behavior; the same file provided by the implementation is fine.
#guard (altHeadersOutcome
    { libraryHeaders := ["vector"], provided := fun _ => false, placedInStandardPlaces := fun _ => true,
      equivalentToDerivedName := fun f h => f == h ++ ".h" }
    "vector.h") == Outcome.behavior BehaviorClass.undefined
#guard (altHeadersOutcome
    { libraryHeaders := ["vector"], provided := fun _ => true, placedInStandardPlaces := fun _ => true,
      equivalentToDerivedName := fun f h => f == h ++ ".h" }
    "vector.h") == Outcome.allowed

/-! ## [derived.classes] Derived classes -/

/-- A member function signature of a class. -/
structure MemberSignature where
  name : String
  /-- Whether the member function is `virtual`. -/
  isVirtual : Bool
  parameterTypes : List String
  cv : CV
  ref : RefQualifier
  deriving Repr, DecidableEq

/-- Whether two signatures have the same name, parameter types, cv- and
ref-qualification ([class.virtual]: "overriding"). -/
def sameSignature (a b : MemberSignature) : Bool :=
  a.name == b.name && a.parameterTypes == b.parameterTypes && a.cv == b.cv && a.ref == b.ref

/-- [derived.classes]/1: virtual member function signatures defined for a base
class in the C++ standard library may be overridden in a derived class defined
in the program. -/
def OverrideAllowed (base derived : MemberSignature) : Prop :=
  base.isVirtual = true ∧ sameSignature base derived = true

/-- The outcome of a program's derived class declaring `derived` over a library
base's `base`: permitted exactly when it overrides a virtual member. -/
def derivedClassesOutcome (base derived : MemberSignature) : Outcome :=
  if base.isVirtual && sameSignature base derived then .allowed
  else if sameSignature base derived then .conformance .illFormed
  else .allowed

/-- Overriding a virtual member of a library base class is permitted. -/
theorem derivedClassesOutcome_override {base derived : MemberSignature}
    (h : OverrideAllowed base derived) : derivedClassesOutcome base derived = .allowed := by
  simp [derivedClassesOutcome, h.1, h.2]

/-- A non-virtual library member function with the same signature is not
overridden: a `virtual` member is needed to override. -/
theorem overrideRequiresVirtual {base derived : MemberSignature}
    (h : derivedClassesOutcome base derived = .conformance .illFormed) :
    base.isVirtual = false ∧ sameSignature base derived = true := by
  cases hb : base.isVirtual <;> cases hs : sameSignature base derived <;>
    simp [derivedClassesOutcome, hb, hs] at h ⊢

/-! ## [replacement.functions] Replacement functions -/

/-- [replacement.functions]/1: a function specified as replaceable
([term.replaceable.function]). The description of its semantics applies to both
the default version defined by the standard library and the replacement
function defined by the program. -/
structure ReplaceableFunction (Args Ret State : Type) where
  /-- The specified semantics: for arguments `a` and incoming state `s`, the
  result and outgoing state that are permitted. -/
  semantics : Args → State → Ret × State → Prop
  /-- The default version defined by the C++ standard library. -/
  defaultVersion : Args → State → Ret × State
  /-- The default version implements the semantics. -/
  defaultVersionMeets : ∀ a s, semantics a s (defaultVersion a s)

/-- A function implements the semantics of a replaceable function. -/
def ImplementsSemantics {Args Ret State : Type} (F : ReplaceableFunction Args Ret State)
    (f : Args → State → Ret × State) : Prop := ∀ a s, F.semantics a s (f a s)

/-- The default version implements the semantics. -/
theorem defaultVersion_implements {Args Ret State : Type} (F : ReplaceableFunction Args Ret State) :
    ImplementsSemantics F F.defaultVersion := F.defaultVersionMeets

/-! ## [handler.functions] Handler functions -/

/-- The handler functions of [handler.functions]/2–3: `set_new_handler` /
`get_new_handler` and `set_terminate` / `get_terminate`. -/
inductive HandlerKind where
  /-- `new_handler` ([new.handler]). -/
  | newHandler
  /-- `terminate_handler` ([terminate.handler]). -/
  | terminateHandler
  deriving Repr, DecidableEq

/-- A call to a `set_*` or `get_*` function. -/
inductive HandlerCall where
  /-- `set_new_handler(h)` / `set_terminate(h)`. -/
  | setOf (k : HandlerKind)
  /-- `get_new_handler()` / `get_terminate()`. -/
  | getOf (k : HandlerKind)
  deriving Repr, DecidableEq

/-- The handlers installed at a point of the execution. -/
structure HandlerState (H : Type) where
  /-- The current handler of each kind. -/
  handler : HandlerKind → H

/-- [handler.functions]/2: a program may install a different handler function
during execution by calling `set_*` with a pointer to a function defined in
the program or the library. -/
def setHandler (k : HandlerKind) (h : H) (s : HandlerState H) : HandlerState H where
  handler := fun k' => if k' = k then h else s.handler k'

/-- [handler.functions]/3: a program can get a pointer to the current handler
function by calling `get_*`. -/
def getHandler (k : HandlerKind) (s : HandlerState H) : H := s.handler k

/-- Installing a handler makes it the current handler of that kind. -/
theorem getHandler_setHandler (k : HandlerKind) (h : H) (s : HandlerState H) :
    getHandler k (setHandler k h s) = h := by simp [getHandler, setHandler]

/-- Installing a handler leaves the handlers of other kinds unchanged. -/
theorem getHandler_setHandler_other {k k' : HandlerKind} (h : H) (s : HandlerState H)
    (hne : k' ≠ k) : getHandler k' (setHandler k h s) = getHandler k' s := by
  simp [getHandler, setHandler, hne]

/-- [handler.functions]/1: the C++ standard library provides a default version
of the following handler function: `terminate_handler`. -/
def defaultHandlerKinds : List HandlerKind := [HandlerKind.terminateHandler]

/-- The initial handler state: every kind has a default handler provided by the
library where listed, in particular `terminate_handler`. -/
structure InitialHandlerState (H : Type) where
  /-- The initial state. -/
  initial : HandlerState H
  /-- The default version of each handler the library provides. -/
  default : HandlerKind → H
  /-- `terminate_handler`'s installed handler is the default one. -/
  terminateDefault : ∀ k ∈ defaultHandlerKinds, initial.handler k = default k

/-- [handler.functions]/4: a call to any `set_*` function synchronizes with
subsequent calls to the same `set_*` function and to the corresponding
`get_*` function ([intro.races]). -/
def synchronizesWith : HandlerCall → HandlerCall → Bool
  | .setOf k, c => c = .setOf k || c = .getOf k
  | _, _ => false

/-- Calls on threads, ordered in time. -/
structure ThreadedCall (H : Type) where
  thread : Nat
  time : Nat
  call : HandlerCall
  deriving Repr, DecidableEq

/-- [handler.functions]/4: calling the `set_*` and `get_*` functions shall not
incur a data race: two calls that may conflict and are not ordered by
synchronization do not happen on different threads. -/
def HandlerCallsRaceFree (H : Type) (calls : List (ThreadedCall H)) : Prop :=
  ∀ x ∈ calls, ∀ y ∈ calls, x.thread ≠ y.thread → x.time ≤ y.time →
    x.call ≠ y.call → synchronizesWith x.call y.call = true

/-- Two consecutive calls to the same `set_*` function on different threads are
synchronized, so they do not race. -/
theorem setThenSet_raceFree (H : Type) (k : HandlerKind) (t₁ t₂ : Nat) (h₁ h₂ : H) :
    HandlerCallsRaceFree H [{ thread := 0, time := 0, call := .setOf k },
      { thread := 1, time := 1, call := .setOf k }] := by
  intro x hx y hy hne htime hcall
  simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, List.mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    subst hx <;> subst hy <;> simp_all [synchronizesWith] <;> omega

/-- A `get_*` call subsequent to a `set_*` call of the same kind on another
thread is synchronized too. -/
theorem setThenGet_raceFree (H : Type) (k : HandlerKind) :
    HandlerCallsRaceFree H [{ thread := 0, time := 0, call := .setOf k },
      { thread := 1, time := 1, call := .getOf k }] := by
  intro x hx y hy hne htime hcall
  simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, List.mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    subst hx <;> subst hy <;> simp_all [synchronizesWith] <;> omega

end CppStd.LibIntro.Part02
