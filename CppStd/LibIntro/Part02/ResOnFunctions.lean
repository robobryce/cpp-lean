import CppStd.Core
import CppStd.LibIntro.Part02.Common
import CppStd.LibIntro.Part02.LibraryUse
import CppStd.LibIntro.Part02.Allocator.Heap

/-!
# [res.on.functions], [res.on.arguments], [res.on.objects], [res.on.requirements]
-/

namespace CppStd.LibIntro.Part02

/-! ## [res.on.functions] Other functions -/

/-- The program-supplied components the C++ standard library depends on
([res.on.functions]/2). -/
inductive ProgramComponent where
  /-- A replacement function ([replacement.functions]); whether it implements
  the semantics of the applicable *Required* paragraph. -/
  | replacementFunction (implementsSemantics : Bool)
  /-- A handler function ([new.handler], [terminate.handler]); whether it
  implements the semantics of the applicable *Required* paragraph. -/
  | handlerFunction (implementsSemantics : Bool)
  /-- Operations on a type used as a template argument; whether they implement
  the semantics of the applicable *Requirements* subclause. -/
  | templateArgumentOperations (implementRequirements : Bool)
  /-- A replacement function, handler function or destructor operation exits
  via an exception, unless specifically allowed. -/
  | exitsViaException (allowed : Bool)
  /-- An incomplete type is used as a template argument when instantiating a
  template component or evaluating a concept, unless specifically allowed. -/
  | incompleteTypeArgument (allowed : Bool)
  deriving Repr, DecidableEq

/-- [res.on.functions]/2: the behavior is undefined in each of these cases. -/
def programComponentOutcome : ProgramComponent → Outcome
  | .replacementFunction m => if m then .allowed else .behavior .undefined
  | .handlerFunction m => if m then .allowed else .behavior .undefined
  | .templateArgumentOperations m => if m then .allowed else .behavior .undefined
  | .exitsViaException a => if a then .allowed else .behavior .undefined
  | .incompleteTypeArgument a => if a then .allowed else .behavior .undefined

/-- [res.on.functions]/1: if the program-supplied components do not meet their
requirements, this document places no requirements on the implementation: the
outcome of every such case is undefined behavior. -/
theorem unmetComponents_are_undefined :
    ∀ c : ProgramComponent, c ∉
      [.replacementFunction true, .handlerFunction true, .templateArgumentOperations true,
        .exitsViaException true, .incompleteTypeArgument true] →
      programComponentOutcome c = .behavior .undefined := by
  intro c hc
  cases c with
  | replacementFunction m => cases m <;> simp_all [programComponentOutcome]
  | handlerFunction m => cases m <;> simp_all [programComponentOutcome]
  | templateArgumentOperations m => cases m <;> simp_all [programComponentOutcome]
  | exitsViaException a => cases a <;> simp_all [programComponentOutcome]
  | incompleteTypeArgument a => cases a <;> simp_all [programComponentOutcome]

/-- A replacement function that implements the semantics of the replaceable
function it replaces meets the first bullet. -/
theorem replacement_implementing_is_fine {Args Ret State : Type}
    (F : ReplaceableFunction Args Ret State) (f : Args → State → Ret × State)
    (h : ImplementsSemantics F f) : programComponentOutcome (.replacementFunction true) = .allowed := by
  simp [programComponentOutcome]

/-! ## [res.on.arguments] Function arguments -/

/-- Whether an argument value is in the domain of the function it is passed to. -/
structure Argument where
  /-- The value. -/
  value : Int
  /-- The domain of the function ([res.on.arguments]/1, first bullet). -/
  domain : Int → Bool

/-- [res.on.arguments]/1, first bullet: an argument with an invalid value (a
value outside the domain of the function or a pointer invalid for its intended
use) makes the behavior undefined. -/
def invalidArgumentOutcome (a : Argument) : Outcome :=
  if a.domain a.value then .allowed else .behavior .undefined

/-- An argument outside the domain is undefined behavior. -/
theorem invalidArgumentOutcome_out_of_domain {a : Argument} (h : a.domain a.value = false) :
    invalidArgumentOutcome a = .behavior .undefined := by simp [invalidArgumentOutcome, h]

/-- [res.on.arguments]/1, second bullet: if a function argument is described as
being an array, the pointer actually passed shall have a value such that all
address computations and accesses to objects (that would be valid if the
pointer did point to the first element of such an array) are in fact valid. -/
def ArrayArgumentValid (h : Allocator.Heap T) (p n : Nat) : Prop :=
  ∀ i, i < n → p + i < h.length

/-- Computing the address of and accessing every element of the described
array is valid: each element is within the storage. -/
theorem arrayArgumentValid_access {h : Allocator.Heap T} {p n : Nat} (hv : ArrayArgumentValid h p n) (i : Nat)
    (hi : i < n) : (h[p + i]?).isSome = true := by
  rw [List.getElem?_eq_getElem (hv i hi)]; rfl

/-- [res.on.arguments]/1, third bullet: if a function argument is bound to an
rvalue reference parameter, the implementation may assume that this parameter
is a unique reference to this argument, except that the argument passed to a
move assignment operator may be a reference to `*this`. -/
def UniqueReferenceAssumption (isMoveAssignment : Bool) (arg this : Nat) : Prop :=
  isMoveAssignment = true ∨ arg ≠ this

/-- The assumption is available to the implementation only for arguments bound
to an rvalue reference parameter: a forwarding reference deduced to an lvalue
reference type is not such a parameter (note). -/
def BoundToRvalueReferenceParameter (cat : ValueCategory) : Bool := cat.isRvalue

/-- For a call of a move assignment operator, the argument may be `*this`. -/
theorem uniqueReference_moveAssignment (arg this : Nat) :
    UniqueReferenceAssumption true arg this := Or.inl rfl

/-- For any other function, the argument is assumed to be a different object. -/
theorem uniqueReference_other (arg this : Nat) (h : UniqueReferenceAssumption false arg this) :
    arg ≠ this := h.resolve_left (by simp)

/-! ## [res.on.objects] Library object access -/

/-- [res.on.objects]/1: the behavior of a program is undefined if calls to
standard library functions from different threads may introduce a data race
([res.on.data.races]). -/
def objectAccessOutcome (mayIntroduceDataRace : Bool) : Outcome :=
  if mayIntroduceDataRace then .behavior .undefined else .allowed

/-- Calls that may introduce a data race are undefined behavior. -/
theorem objectAccessOutcome_race {m : Bool} (h : m = true) : objectAccessOutcome m = .behavior .undefined := by
  simp [objectAccessOutcome, h]

/-- The lifetime of an object, as an interval of a clock; "happens before" is
modelled by the order of the clock ([intro.races]). -/
structure Lifetime where
  /-- When the object's lifetime begins. -/
  begins : Nat
  /-- When the object's lifetime ends. -/
  ends : Nat
  deriving Repr, DecidableEq

/-- [res.on.objects]/2: an access to an object of a standard library type is
fine only if the beginning of the object's lifetime happens before the access
and the access happens before the end of the object's lifetime. -/
def AccessDuringLifetime (l : Lifetime) (access : Nat) : Prop := l.begins < access ∧ access < l.ends

/-- The outcome of an access, unless otherwise specified. -/
def accessOutcome (l : Lifetime) (access : Nat) : Outcome :=
  if l.begins < access && access < l.ends then .allowed else .behavior .undefined

/-- An access before the lifetime begins is undefined behavior. -/
theorem accessOutcome_before {l : Lifetime} {t : Nat} (h : t ≤ l.begins) :
    accessOutcome l t = .behavior .undefined := by
  simp only [accessOutcome]
  rw [if_neg (by simp; omega)]

/-- An access after the lifetime ends is undefined behavior. -/
theorem accessOutcome_after {l : Lifetime} {t : Nat} (h : l.ends ≤ t) :
    accessOutcome l t = .behavior .undefined := by
  simp only [accessOutcome]
  rw [if_neg (by simp; omega)]

/-- An access during the lifetime is permitted. -/
theorem accessOutcome_during {l : Lifetime} {t : Nat} (h : AccessDuringLifetime l t) :
    accessOutcome l t = .allowed := by simp [accessOutcome, h.1, h.2]

/-! ## [res.on.requirements] Semantic requirements -/

/-- [res.on.requirements]/1: a sequence `Args` of template arguments *models* a
concept `C` if `Args` satisfies `C` ([temp.constr.decl]) and meets all semantic
requirements (if any) given in the specification of `C`. -/
def Models (S R : Type → Prop) (Args : Type) : Prop :=
  S Args ∧ R Args

/-- [res.on.requirements]/1: a type that models a requirement satisfies the operations' semantic requirements. -/
theorem Models.satisfies {S R : Type → Prop} {Args : Type} (h : Models S R Args) : S Args := h.1

/-- [res.on.requirements]/1: a type that models a requirement meets the operations' requirements. -/
theorem Models.meets {S R : Type → Prop} {Args : Type} (h : Models S R Args) : R Args := h.2

/-- A sequence that satisfies the concept but not its semantic requirements does
not model it. -/
theorem not_models_of_not_semantic {S R : Type → Prop} {Args : Type} (hr : ¬ R Args) :
    ¬ Models S R Args := fun h => hr h.2

/-- [res.on.requirements]/2: if the validity or meaning of a program depends on
whether a sequence of template arguments models a concept, and the concept is
satisfied but not modeled, the program is ill-formed, no diagnostic required. -/
def modelsOutcome (dependsOn : Bool) (satisfies models : Bool) : Outcome :=
  if dependsOn && satisfies && !models then .conformance .illFormedNDR else .allowed

/-- Satisfied but not modeled, with the program's validity depending on it:
ill-formed, no diagnostic required. -/
theorem modelsOutcome_satisfied_not_modeled :
    modelsOutcome true true false = .conformance .illFormedNDR := by decide

/-- If the arguments model the concept, the program is fine. -/
theorem modelsOutcome_modeled : ∀ (d : Bool), modelsOutcome d true true = .allowed := by decide

/-- If the validity of the program does not depend on modeling, the program is fine. -/
theorem modelsOutcome_independent : ∀ (s m : Bool), modelsOutcome false s m = .allowed := by decide

/-- [res.on.requirements]/3: if the semantic requirements of a declaration's
constraints ([structure.requirements]) are not modeled at the point of use,
the program is ill-formed, no diagnostic required. -/
def constraintRequirementsOutcome (modeledAtPointOfUse : Bool) : Outcome :=
  if modeledAtPointOfUse then .allowed else .conformance .illFormedNDR

/-- [res.on.requirements]/2–3: semantic requirements not modeled at the point of use make the program ill-formed, no diagnostic required. -/
theorem constraintRequirementsOutcome_not_modeled :
    constraintRequirementsOutcome false = .conformance .illFormedNDR := by decide

end CppStd.LibIntro.Part02
