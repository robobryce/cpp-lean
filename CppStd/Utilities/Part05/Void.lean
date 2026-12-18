import CppStd.Utilities.Part05.ObjectObs

/-!
# [expected.void]: partial specialization of `expected` for `void` types
[expected.void.general], [expected.void.cons], [expected.void.dtor],
[expected.void.assign], [expected.void.swap]
-/

namespace CppStd.Utilities.Part05
open CppStd

namespace Void

/-! ## [expected.void.general] -/

/-- [expected.void.general] synopsis: the member declarations of the partial
specialization `expected<T, E>` with `is_void_v<T>`, in synopsis order. -/
def synopsis : List MemberDecl :=
  [ -- [expected.void.cons], constructors
    { name := .ctor, params := .none, noexcept := .always },
    { name := .ctor, params := .copy },
    { name := .ctor, params := .move, noexcept := .conditional },
    { name := .ctor, params := .convCopy, explicit := .conditional },
    { name := .ctor, params := .convMove, explicit := .conditional },
    { name := .ctor, params := .unexCopy, explicit := .conditional },
    { name := .ctor, params := .unexMove, explicit := .conditional },
    { name := .ctor, params := .inPlace, explicit := .always, noexcept := .always },
    { name := .ctor, params := .unexpect, explicit := .always },
    { name := .ctor, params := .unexpectIl, explicit := .always },
    -- [expected.void.dtor], destructor
    { name := .dtor, params := .none },
    -- [expected.void.assign], assignment
    { name := .assign, params := .copy },
    { name := .assign, params := .move, noexcept := .conditional },
    { name := .assign, params := .unexCopy },
    { name := .assign, params := .unexMove },
    { name := .emplace, params := .none, noexcept := .always },
    -- [expected.void.swap], swap
    { name := .swap, params := .self, noexcept := .conditional },
    { name := .friendSwap, params := .selfSelf, noexcept := .conditional },
    -- [expected.void.obs], observers
    { name := .operatorBool, params := .none, qual := .const, explicit := .always,
      noexcept := .always },
    { name := .hasValue, params := .none, qual := .const, noexcept := .always },
    { name := .hasError, params := .none, qual := .const, noexcept := .always },
    { name := .star, params := .none, qual := .const, noexcept := .always },
    { name := .value, params := .none, qual := .constLref, freestandingDeleted := true },
    { name := .value, params := .none, qual := .rref, freestandingDeleted := true },
    { name := .error, params := .none, qual := .constLref, noexcept := .always },
    { name := .error, params := .none, qual := .lref, noexcept := .always },
    { name := .error, params := .none, qual := .constRref, noexcept := .always },
    { name := .error, params := .none, qual := .rref, noexcept := .always },
    { name := .errorOr, params := .forward, qual := .constLref },
    { name := .errorOr, params := .forward, qual := .rref },
    -- [expected.void.monadic], monadic operations
    { name := .andThen, params := .callable, qual := .lref },
    { name := .andThen, params := .callable, qual := .rref },
    { name := .andThen, params := .callable, qual := .constLref },
    { name := .andThen, params := .callable, qual := .constRref },
    { name := .orElse, params := .callable, qual := .lref },
    { name := .orElse, params := .callable, qual := .rref },
    { name := .orElse, params := .callable, qual := .constLref },
    { name := .orElse, params := .callable, qual := .constRref },
    { name := .transform, params := .callable, qual := .lref },
    { name := .transform, params := .callable, qual := .rref },
    { name := .transform, params := .callable, qual := .constLref },
    { name := .transform, params := .callable, qual := .constRref },
    { name := .transformError, params := .callable, qual := .lref },
    { name := .transformError, params := .callable, qual := .rref },
    { name := .transformError, params := .callable, qual := .constLref },
    { name := .transformError, params := .callable, qual := .constRref },
    -- [expected.void.eq], equality operators
    { name := .eq, params := .eqExpected },
    { name := .eq, params := .eqUnexpected } ]

#guard synopsis.length == 48
#guard synopsis.all (·.constexpr)
#guard synopsis.all fun m => m.freestandingDeleted == (m.name == .value)
#guard synopsis.eraseDups.length == synopsis.length
-- members of the primary template that the specialization does not have
#guard synopsis.all fun m => m.name != .arrow && m.name != .valueOr
#guard synopsis.all fun m => !(m.name == .ctor && (m.params == .forward || m.params == .inPlaceIl))
-- every member name of the specialization also occurs in the primary template
#guard synopsis.all fun m => Object.synopsis.any (·.name == m.name)

/-- [expected.void.general] synopsis: `template<class T, class E> requires
is_void_v<T> class expected<T, E>`: which definition of `expected<T, E>` is
instantiated. -/
def selectsSpecialization (T : QualType) : Bool := isVoid T

/-- [expected.void.general] synopsis: `using unexpected_type = unexpected<E>;`
and `template<class U> using rebind = expected<U, error_type>;` are as in the
primary template. -/
def rebind (env : TypeEnv) (T E U : QualType) : QualType := Object.rebind env T E U

/-- [expected.void.general]/2: a program that instantiates the definition of
the template with an `E` that is not a valid template argument for
`unexpected` is ill-formed. -/
def instantiation (env : TypeEnv) (E : QualType) : Conformance :=
  if env.validUnexpectedArg E then .wellFormed else .illFormed

/-- [expected.void.general]/3: `E` shall meet the *Cpp17Destructible*
requirements. -/
def errorDestructible (env : TypeEnv) (E : QualType) : Requirement where
  holds := env.cpp17Destructible E = true
  onViolation := .illFormedNDR

/-- [expected.void.general]/2 with [expected.object.general]/2: for a `void`
value type the two instantiation rules agree. -/
theorem instantiation_eq (env : TypeEnv) (T E : QualType) (h : isVoid T = true) :
    Object.instantiation env T E = instantiation env E := by
  have : env.validValueType T = true := by
    have h' : isVoid (removeCV T) = true := by
      cases T; simpa [isVoid, removeCV, QualType.removeCV, QualType.ty] using h
    simp [TypeEnv.validValueType, h']
  simp [Object.instantiation, instantiation, this]

#guard selectsSpecialization Toy.void && !selectsSpecialization Toy.int
#guard instantiation Toy.env Toy.long == .wellFormed
#guard instantiation Toy.env Toy.void == .illFormed
#guard instantiation Toy.env Toy.constInt == .illFormed

end Void

/-! ## [expected.void.cons] -/

namespace VoidExpected
variable {m : Type → Type} [Monad m] {E G : Type}

/-- [expected.void.cons]/1, /22: `expected()` and `expected(in_place_t)`:
`has_value()` is `true`; both are `noexcept`, so the result is a plain
value. -/
def default : VoidExpected E := .val

/-- [expected.void.cons]/19, /24, /28 (*Effects*): direct-non-list-initializes
*unex* with the result of `init`. -/
def constructUnex (init : m E) : m (VoidExpected E) := do
  let e ← init
  return .unex e

/-- [expected.void.cons]/2, /8, /14 (*Effects*): if `rhs.has_value()` is
`false`, direct-non-list-initializes *unex* from `rhs.error()` (copied, moved
or forwarded by `initUnex`, which also yields the state the source is left
in). Returns the new object and `rhs` afterwards. -/
def constructFrom (initUnex : G → m (E × G)) :
    VoidExpected G → m (VoidExpected E × VoidExpected G)
  | .val => return (.val, .val)
  | .unex g => do
      let (e, g') ← initUnex g
      return (.unex e, .unex g')

end VoidExpected

namespace VoidExpected
variable {Exn E G : Type}

/-- [expected.void.cons]/1, /22 (*Postconditions*): `has_value()` is
`true`. -/
theorem default_hasValue : (default : VoidExpected E).hasValue = true := rfl

/-- [expected.void.cons]/20, /25, /29 (*Postconditions*): `has_value()` is
`false`. -/
theorem constructUnex_ensures (init : Except Exn E) (x : VoidExpected E)
    (h : constructUnex init = .ok x) : x.hasValue = false := by
  cases init with
  | error e => simp [constructUnex, bind, Except.bind] at h
  | ok v =>
    simp only [constructUnex, bind, Except.bind, pure, Except.pure] at h
    cases h; rfl

/-- [expected.void.cons]/21, /26, /30 (*Throws*): exactly the exceptions
thrown by the initialization of *unex*. -/
theorem constructUnex_throws (init : Except Exn E) (x : Exn) :
    (constructUnex init : Except Exn (VoidExpected E)) = .error x ↔ init = .error x := by
  cases init <;> simp [constructUnex, bind, Except.bind, pure, Except.pure]

/-- [expected.void.cons]/3, /9, /15 (*Postconditions*): `rhs.has_value()` is
unchanged and `rhs.has_value() == this->has_value()`. -/
theorem constructFrom_ensures (initUnex : G → Except Exn (E × G)) (rhs rhs' : VoidExpected G)
    (x : VoidExpected E) (h : constructFrom initUnex rhs = .ok (x, rhs')) :
    rhs'.hasValue = rhs.hasValue ∧ x.hasValue = rhs.hasValue := by
  cases rhs with
  | val =>
    simp only [constructFrom, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | unex g =>
    simp only [constructFrom, bind, Except.bind, pure, Except.pure] at h
    cases hi : initUnex g with
    | error e => simp [hi] at h
    | ok p =>
      simp only [hi, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- [expected.void.cons]/4, /10, /16 (*Throws*): exactly the exceptions
thrown by the initialization of *unex*; nothing is thrown when `rhs` has a
value. -/
theorem constructFrom_throws (initUnex : G → Except Exn (E × G)) (rhs : VoidExpected G)
    (x : Exn) :
    constructFrom initUnex rhs = .error x ↔ ∃ g, rhs = .unex g ∧ initUnex g = .error x := by
  cases rhs with
  | val => simp [constructFrom, pure, Except.pure]
  | unex g => cases hi : initUnex g <;> simp [constructFrom, bind, Except.bind, pure, Except.pure, hi]

end VoidExpected

namespace Void
variable (env : TypeEnv) (E : QualType)

/-- [expected.void.cons]/2: `expected(const expected& rhs)`. -/
def copyCtor {m : Type → Type} [Monad m] {E : Type} (copyE : E → m E) (rhs : VoidExpected E) :
    m (VoidExpected E × VoidExpected E) :=
  VoidExpected.constructFrom (Expected.copyInit copyE) rhs

/-- [expected.void.cons]/5 (*Remarks*): the copy constructor is defined as
deleted unless `is_copy_constructible_v<E>` is `true`. -/
def copyCtorDeleted : Bool := !env.copyConstructible E

/-- [expected.void.cons]/6: the copy constructor is trivial if
`is_trivially_copy_constructible_v<E>` is `true`. -/
def copyCtorTrivialIf : Bool := env.triviallyCopyConstructible E

/-- [expected.void.cons]/7 (*Constraints*) of the move constructor:
`is_move_constructible_v<E>`. -/
def moveCtorConstraints : Bool := env.moveConstructible E

/-- [expected.void.cons] (declaration before /7): the move constructor is
`noexcept(is_nothrow_move_constructible_v<E>)`. -/
def moveCtorNoexcept : Bool := env.nothrowMoveConstructible E

/-- [expected.void.cons]/11: the move constructor is trivial if
`is_trivially_move_constructible_v<E>` is `true`. -/
def moveCtorTrivialIf : Bool := env.triviallyMoveConstructible E

/-- [expected.void.cons]/8: `expected(expected&& rhs)`. -/
def moveCtor {m : Type → Type} [Monad m] {E : Type} (moveE : E → m (E × E))
    (rhs : VoidExpected E) : m (VoidExpected E × VoidExpected E) :=
  VoidExpected.constructFrom moveE rhs

/-- [expected.void.cons]/13 (*Constraints*) of the converting constructors
from `expected<U, G>`, with `GF` per /12. -/
def convCtorConstraints (f : Object.Forwarding) (U G : QualType) : Bool :=
  let X := env.expectedTy U G
  let UE := env.unexpectedTy E
  isVoid U &&
  env.constructible E [f.apply G] &&
  !env.constructible UE [addLRef X] &&
  !env.constructible UE [X] &&
  !env.constructible UE [constLRef X] &&
  !env.constructible UE [addConst X]

/-- [expected.void.cons] (declarations before /12 and /17): the converting
constructors and the constructors from `unexpected<G>` are
`explicit(!is_convertible_v<GF, E>)`. -/
def convCtorExplicit (f : Object.Forwarding) (G : QualType) : Bool :=
  !env.convertible (f.apply G) E

/-- [expected.void.cons]/14: the converting constructors. -/
def convCtor {m : Type → Type} [Monad m] {E G : Type} (initUnex : G → m (E × G))
    (rhs : VoidExpected G) : m (VoidExpected E × VoidExpected G) :=
  VoidExpected.constructFrom initUnex rhs

/-- [expected.void.cons]/18 (*Constraints*) of the constructors from
`unexpected<G>`, with `GF` per /17: `is_constructible_v<E, GF>`. -/
def unexpectedCtorConstraints (f : Object.Forwarding) (G : QualType) : Bool :=
  env.constructible E [f.apply G]

/-- [expected.void.cons]/19: the constructors from `unexpected<G>`. -/
def unexpectedCtor {m : Type → Type} [Monad m] {E : Type} (init : m E) : m (VoidExpected E) :=
  VoidExpected.constructUnex init

/-- [expected.void.cons]/23 (*Constraints*) of `expected(unexpect_t,
Args&&...)`: `is_constructible_v<E, Args...>`. -/
def unexpectCtorConstraints (Args : List QualType) : Bool := env.constructible E Args

/-- [expected.void.cons]/27 (*Constraints*) of `expected(unexpect_t,
initializer_list<U>, Args&&...)`:
`is_constructible_v<E, initializer_list<U>&, Args...>`. -/
def unexpectIlCtorConstraints (U : QualType) (Args : List QualType) : Bool :=
  env.constructible E (addLRef (env.initializerListTy U) :: Args)

/-- [expected.void.cons]/24, /28: the `unexpect_t` constructors. -/
def unexpectCtor {m : Type → Type} [Monad m] {E : Type} (init : m E) : m (VoidExpected E) :=
  VoidExpected.constructUnex init

#guard !copyCtorDeleted Toy.env Toy.long
#guard copyCtorTrivialIf Toy.env Toy.long
#guard moveCtorConstraints Toy.env Toy.long && moveCtorNoexcept Toy.env Toy.long
#guard convCtorConstraints Toy.env Toy.long .copy Toy.void Toy.long
-- the source must be an `expected<void, G>`
#guard !convCtorConstraints Toy.env Toy.long .copy Toy.int Toy.long
#guard !convCtorExplicit Toy.env Toy.long .move Toy.int
#guard unexpectedCtorConstraints Toy.env Toy.long .move Toy.int
#guard unexpectCtorConstraints Toy.env Toy.long [Toy.int]

example : (copyCtor (m := Id) pure (.unex "e" : VoidExpected String)) = (.unex "e", .unex "e") :=
  rfl
example : (copyCtor (m := Id) pure (.val : VoidExpected String)) = (.val, .val) := rfl
example : (moveCtor (m := Id) (fun e => (e, "")) (.unex "e" : VoidExpected String))
    = (.unex "e", .unex "") := rfl
example : (unexpectCtor (throw 1) : Except Nat (VoidExpected String)) = .error 1 := rfl

/-! ## [expected.void.dtor] -/

/-- [expected.void.dtor]/1 (*Effects*): if `has_value()` is `false`,
destroys *unex*. Returns the representation afterwards (no member alive) and
the destroyed error, if any. -/
def destructor {E : Type} (x : VoidExpected E) : VoidRep E × Option E :=
  match x with
  | .val => (⟨true, none⟩, none)
  | .unex e => (⟨false, none⟩, some e)

/-- [expected.void.dtor]/1: something is destroyed exactly when
`has_value()` is `false`, and it is *unex*. -/
theorem destructor_destroys {E : Type} (x : VoidExpected E) :
    (destructor x).2 = x.toRep.unex ∧ ((destructor x).2.isSome = !x.hasValue) := by
  cases x <;> exact ⟨rfl, rfl⟩

/-- [expected.void.dtor]/2 (*Remarks*): if `is_trivially_destructible_v<E>`
is `true`, the destructor is trivial. -/
def destructorTrivialIf : Bool := env.triviallyDestructible E

#guard destructorTrivialIf Toy.env Toy.long

end Void

/-! ## [expected.void.assign] -/

/-- [expected.void.assign]/1, /6, /12: the operations on *unex* that the
assignments are "equivalent to", for a source error of type `G`. -/
structure VoidAssignOps (Exn E G : Type) where
  /-- `unex = std::forward<…>(rhs.error())`: the state of *unex* afterwards
  and the outcome. -/
  assignE : E → G → E × Except Exn Unit
  /-- `construct_at(addressof(unex), std::forward<…>(rhs.unex))`. -/
  constructE : G → Except Exn E

namespace VoidAssignOps
variable {Exn E G : Type}

/-- [expected.void.assign]/1, /6, /12 (*Effects*): the four cases. Returns
the state of `*this` afterwards and the outcome. In the case "this has a
value, `rhs` does not", `has_val = false` is only reached if `construct_at`
did not throw. -/
def assign (ops : VoidAssignOps Exn E G) (self : VoidExpected E) (rhs : VoidExpected G) :
    VoidExpected E × Except Exn Unit :=
  match self, rhs with
  | .val, .val => (.val, .ok ())
  | .val, .unex g =>
      match ops.constructE g with
      | .ok e => (.unex e, .ok ())
      | .error x => (.val, .error x)
  | .unex _, .val => (.val, .ok ())
  | .unex e, .unex g =>
      let (e', r) := ops.assignE e g
      (.unex e', r)

/-- [expected.void.assign]/1, /6, /12: after a successful assignment `*this`
has a value iff `rhs` has. -/
theorem assign_ok (ops : VoidAssignOps Exn E G) (self : VoidExpected E) (rhs : VoidExpected G)
    (s : VoidExpected E) (h : ops.assign self rhs = (s, .ok ())) :
    s.hasValue = rhs.hasValue := by
  cases self <;> cases rhs <;> simp only [assign, Prod.mk.injEq] at h
  · rw [← h.1]; rfl
  · rename_i g
    cases hc : ops.constructE g <;> simp [hc] at h
    rw [← h]; rfl
  · rw [← h.1]; rfl
  · rw [← h.1]; rfl

/-- [expected.void.assign]/1, /6, /12: if an assignment exits via an
exception, `has_value()` is unchanged. -/
theorem assign_error (ops : VoidAssignOps Exn E G) (self : VoidExpected E)
    (rhs : VoidExpected G) (s : VoidExpected E) (x : Exn)
    (h : ops.assign self rhs = (s, .error x)) : s.hasValue = self.hasValue := by
  cases self <;> cases rhs <;> simp only [assign, Prod.mk.injEq] at h
  · simp at h
  · rename_i g
    cases hc : ops.constructE g <;> simp [hc] at h
    rw [← h.1]
  · simp at h
  · rw [← h.1]; rfl

/-- [expected.void.assign]/1, /6: when both objects have a value the
assignment has no effects. -/
theorem assign_val_val (ops : VoidAssignOps Exn E G) : ops.assign .val .val = (.val, .ok ()) :=
  rfl

end VoidAssignOps

namespace Void
variable (env : TypeEnv) (E : QualType)

/-- [expected.void.assign]/1, /2: `operator=(const expected& rhs)`; returns
`*this`. -/
def copyAssign {Exn E : Type} (ops : VoidAssignOps Exn E E) (self rhs : VoidExpected E) :
    VoidExpected E × Except Exn Unit := ops.assign self rhs

/-- [expected.void.assign]/6, /7: `operator=(expected&& rhs)`; the
operations of `ops` move. -/
def moveAssign {Exn E : Type} (ops : VoidAssignOps Exn E E) (self rhs : VoidExpected E) :
    VoidExpected E × Except Exn Unit := ops.assign self rhs

/-- [expected.void.assign]/12, /13: assignment from `unexpected<G>`:
`construct_at(addressof(unex), forward<GF>(e.error())); has_val = false` if
`has_value()`, otherwise `unex = forward<GF>(e.error())`. -/
def unexpectedAssign {Exn E G : Type} (ops : VoidAssignOps Exn E G) (self : VoidExpected E)
    (e : G) : VoidExpected E × Except Exn Unit := ops.assign self (.unex e)

/-- [expected.void.assign]/14 (*Effects*): `emplace()`: if `has_value()` is
`false`, destroys *unex* and sets *has_val* to `true`. Returns the new state
and the destroyed error, if any. -/
def emplace {E : Type} (self : VoidExpected E) : VoidExpected E × Option E :=
  match self with
  | .val => (.val, none)
  | .unex e => (.val, some e)

/-- [expected.void.assign]/14: after `emplace()`, `has_value()` is `true`,
and *unex* was destroyed iff the object held an error. -/
theorem emplace_spec {E : Type} (self : VoidExpected E) :
    (emplace self).1.hasValue = true ∧ (emplace self).2 = self.toRep.unex := by
  cases self <;> exact ⟨rfl, rfl⟩

/-- [expected.void.assign]/3 (*Remarks*): the copy assignment operator is
defined as deleted unless `is_copy_assignable_v<E>` and
`is_copy_constructible_v<E>` are `true`. -/
def copyAssignDeleted : Bool := !(env.copyAssignable E && env.copyConstructible E)

/-- [expected.void.assign]/4: the copy assignment operator is trivial if
`is_trivially_copy_constructible_v<E>`, `is_trivially_copy_assignable_v<E>`
and `is_trivially_destructible_v<E>` are all `true`. -/
def copyAssignTrivialIf : Bool :=
  env.triviallyCopyConstructible E && env.triviallyCopyAssignable E &&
  env.triviallyDestructible E

/-- [expected.void.assign]/5 (*Constraints*) of the move assignment
operator. -/
def moveAssignConstraints : Bool := env.moveConstructible E && env.moveAssignable E

/-- [expected.void.assign]/8 (*Remarks*): the exception specification of
the move assignment operator. -/
def moveAssignNoexcept : Bool :=
  env.nothrowMoveConstructible E && env.nothrowMoveAssignable E

/-- [expected.void.assign]/9: the move assignment operator is trivial if
`is_trivially_move_constructible_v<E>`, `is_trivially_move_assignable_v<E>`
and `is_trivially_destructible_v<E>` are all `true`. -/
def moveAssignTrivialIf : Bool :=
  env.triviallyMoveConstructible E && env.triviallyMoveAssignable E &&
  env.triviallyDestructible E

/-- [expected.void.assign]/11 (*Constraints*) of the assignments from
`unexpected<G>`, with `GF` per /10. -/
def unexpectedAssignConstraints (f : Object.Forwarding) (G : QualType) : Bool :=
  env.constructible E [f.apply G] && env.assignable (addLRef E) (f.apply G)

#guard !copyAssignDeleted Toy.env Toy.long
#guard copyAssignTrivialIf Toy.env Toy.long
#guard moveAssignConstraints Toy.env Toy.long && moveAssignNoexcept Toy.env Toy.long
#guard moveAssignTrivialIf Toy.env Toy.long
#guard unexpectedAssignConstraints Toy.env Toy.long .copy Toy.int

/-- [expected.void.assign]: a test instance without exceptions. -/
def stringOps : VoidAssignOps String String String where
  assignE _ g := (g, .ok ())
  constructE g := .ok g

#guard copyAssign stringOps .val .val == (.val, .ok ())
#guard copyAssign stringOps .val (.unex "e") == (.unex "e", .ok ())
#guard copyAssign stringOps (.unex "e") .val == (.val, .ok ())
#guard copyAssign stringOps (.unex "e") (.unex "f") == (.unex "f", .ok ())
#guard copyAssign { stringOps with constructE := fun _ => .error "x" } .val (.unex "e")
  == (.val, .error "x")
#guard unexpectedAssign stringOps .val "e" == (.unex "e", .ok ())
#guard emplace (.unex "e" : VoidExpected String) == (.val, some "e")
#guard emplace (.val : VoidExpected String) == (.val, none)

end Void

/-! ## [expected.void.swap] -/

/-- [expected.void.swap]/2, Table "`swap(expected&)` effects": the entries of
the table. -/
inductive VoidSwapAction where
  /-- no effects -/
  | noEffects
  /-- calls `rhs.swap(*this)` -/
  | callRhsSwapThis
  /-- "see below": move `rhs.unex` into `*this`. -/
  | transfer
  /-- `using std::swap; swap(unex, rhs.unex);` -/
  | swapUnex
  deriving Repr, DecidableEq

/-- [expected.void.swap]/2, Table "`swap(expected&)` effects": rows are
`rhs.has_value()`, columns are `this->has_value()`. -/
def voidSwapTable (rhsHasValue thisHasValue : Bool) : VoidSwapAction :=
  match rhsHasValue, thisHasValue with
  | true, true => .noEffects
  | true, false => .callRhsSwapThis
  | false, true => .transfer
  | false, false => .swapUnex

#guard voidSwapTable true true == .noEffects
#guard voidSwapTable true false == .callRhsSwapThis
#guard voidSwapTable false true == .transfer
#guard voidSwapTable false false == .swapUnex

/-- [expected.void.swap]/2: the operations `swap` is "equivalent to". -/
structure VoidSwapOps (Exn E : Type) where
  /-- `using std::swap; swap(unex, rhs.unex)`. -/
  swapE : E → E → (E × E) × Except Exn Unit
  /-- `construct_at(addressof(unex), std::move(rhs.unex))`. -/
  moveE : E → Except Exn E

namespace VoidSwapOps
variable {Exn E : Type}

/-- [expected.void.swap]/2: the "see below" case (`*this` has a value, `rhs`
holds `e`): `construct_at(addressof(unex), std::move(rhs.unex));
destroy_at(addressof(rhs.unex)); has_val = false; rhs.has_val = true;`.
Returns the states of `*this` and `rhs`. If the construction throws nothing
has been modified. -/
def transfer (ops : VoidSwapOps Exn E) (e : E) :
    VoidExpected E × VoidExpected E × Except Exn Unit :=
  match ops.moveE e with
  | .ok e' => (.unex e', .val, .ok ())
  | .error x => (.val, .unex e, .error x)

/-- [expected.void.swap]/2 (*Effects*), /3 (*Throws*): `this->swap(rhs)` per
the table; returns the states of `*this` and `rhs` and the outcome. -/
def swap (ops : VoidSwapOps Exn E) (self rhs : VoidExpected E) :
    VoidExpected E × VoidExpected E × Except Exn Unit :=
  match self, rhs with
  | .val, .val => (.val, .val, .ok ())
  | .unex e, .val =>
      -- calls rhs.swap(*this)
      let (r', s', r) := ops.transfer e
      (s', r', r)
  | .val, .unex e => ops.transfer e
  | .unex a, .unex b =>
      let ((a', b'), r) := ops.swapE a b
      (.unex a', .unex b', r)

/-- [expected.void.swap]/5: `swap(x, y)` is equivalent to `x.swap(y)`. -/
def friendSwap (ops : VoidSwapOps Exn E) (x y : VoidExpected E) :
    VoidExpected E × VoidExpected E × Except Exn Unit := ops.swap x y

/-- [expected.void.swap]/2: the action performed agrees with the table. -/
theorem swap_table (ops : VoidSwapOps Exn E) (self rhs : VoidExpected E) :
    ops.swap self rhs =
      match voidSwapTable rhs.hasValue self.hasValue, self, rhs with
      | .noEffects, _, _ => (self, rhs, .ok ())
      | .callRhsSwapThis, _, _ =>
          ((ops.swap rhs self).2.1, (ops.swap rhs self).1, (ops.swap rhs self).2.2)
      | .transfer, _, .unex e => ops.transfer e
      | .swapUnex, .unex a, .unex b =>
          (.unex (ops.swapE a b).1.1, .unex (ops.swapE a b).1.2, (ops.swapE a b).2)
      | _, _, _ => ops.swap self rhs := by
  cases self <;> cases rhs <;> rfl

/-- [expected.void.swap]/2: a successful `swap` exchanges `has_value()`. -/
theorem swap_ok (ops : VoidSwapOps Exn E) (self rhs s r : VoidExpected E)
    (h : ops.swap self rhs = (s, r, .ok ())) :
    s.hasValue = rhs.hasValue ∧ r.hasValue = self.hasValue := by
  cases self <;> cases rhs <;> simp only [swap, transfer, Prod.mk.injEq] at h
  · obtain ⟨rfl, rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  · rename_i e
    cases hm : ops.moveE e <;> simp [hm] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · rename_i e
    cases hm : ops.moveE e <;> simp [hm] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl, -⟩ := h; exact ⟨rfl, rfl⟩

/-- [expected.void.swap]/2, /3: if `swap` exits via an exception,
`has_value()` and `rhs.has_value()` are unchanged. -/
theorem swap_error (ops : VoidSwapOps Exn E) (self rhs s r : VoidExpected E) (x : Exn)
    (h : ops.swap self rhs = (s, r, .error x)) :
    s.hasValue = self.hasValue ∧ r.hasValue = rhs.hasValue := by
  cases self <;> cases rhs <;> simp only [swap, transfer, Prod.mk.injEq] at h
  · simp at h
  · rename_i e
    cases hm : ops.moveE e <;> simp [hm] at h
    obtain ⟨rfl, rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  · rename_i e
    cases hm : ops.moveE e <;> simp [hm] at h
    obtain ⟨rfl, rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl, -⟩ := h; exact ⟨rfl, rfl⟩

end VoidSwapOps

namespace Void
variable (env : TypeEnv) (E : QualType)

/-- [expected.void.swap]/1 (*Constraints*): `is_swappable_v<E>` and
`is_move_constructible_v<E>`. -/
def swapConstraints : Bool := env.swappable E && env.moveConstructible E

/-- [expected.void.swap]/4 (*Remarks*): the exception specification is
`is_nothrow_move_constructible_v<E> && is_nothrow_swappable_v<E>`. -/
def swapNoexcept : Bool := env.nothrowMoveConstructible E && env.nothrowSwappable E

/-- [expected.void.swap]/5 (declaration): the friend `swap` is
`noexcept(noexcept(x.swap(y)))`. -/
def friendSwapNoexcept : Bool := swapNoexcept env E

/-- [expected.void.swap]/1, /4: in a lawful environment a `noexcept(true)`
`swap` satisfies its constraints. -/
theorem swapConstraints_of_noexcept (h : env.Lawful) (hn : swapNoexcept env E = true) :
    swapConstraints env E = true := by
  simp only [swapNoexcept, swapConstraints, Bool.and_eq_true] at *
  exact ⟨h.nothrow_swappable _ hn.2, TypeEnv.moveConstructible_of_nothrow h _ hn.1⟩

#guard swapConstraints Toy.env Toy.long && swapNoexcept Toy.env Toy.long

/-- [expected.void.swap]: a test instance without exceptions. -/
def stringSwap : VoidSwapOps String String where
  swapE a b := ((b, a), .ok ())
  moveE e := .ok e

#guard stringSwap.swap .val .val == (.val, .val, .ok ())
#guard stringSwap.swap .val (.unex "e") == (.unex "e", .val, .ok ())
#guard stringSwap.swap (.unex "e") .val == (.val, .unex "e", .ok ())
#guard stringSwap.swap (.unex "e") (.unex "f") == (.unex "f", .unex "e", .ok ())
#guard { stringSwap with moveE := fun _ => .error "x" }.swap (.unex "e") .val
  == (.unex "e", .val, .error "x")

end Void

end CppStd.Utilities.Part05
