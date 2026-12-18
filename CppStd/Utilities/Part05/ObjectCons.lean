import CppStd.Utilities.Part05.Model

/-!
# [expected.object.general], [expected.object.cons], [expected.object.dtor]
-/

namespace CppStd.Utilities.Part05
open CppStd

namespace Object

/-! ## [expected.object.general] -/

/-- [expected.object.general] synopsis: the member declarations of the primary
template `expected<T, E>`, in synopsis order. -/
def synopsis : List MemberDecl :=
  [ -- [expected.object.cons], constructors
    { name := .ctor, params := .none },
    { name := .ctor, params := .copy },
    { name := .ctor, params := .move, noexcept := .conditional },
    { name := .ctor, params := .convCopy, explicit := .conditional },
    { name := .ctor, params := .convMove, explicit := .conditional },
    { name := .ctor, params := .forward, explicit := .conditional },
    { name := .ctor, params := .unexCopy, explicit := .conditional },
    { name := .ctor, params := .unexMove, explicit := .conditional },
    { name := .ctor, params := .inPlace, explicit := .always },
    { name := .ctor, params := .inPlaceIl, explicit := .always },
    { name := .ctor, params := .unexpect, explicit := .always },
    { name := .ctor, params := .unexpectIl, explicit := .always },
    -- [expected.object.dtor], destructor
    { name := .dtor, params := .none },
    -- [expected.object.assign], assignment
    { name := .assign, params := .copy },
    { name := .assign, params := .move, noexcept := .conditional },
    { name := .assign, params := .forward },
    { name := .assign, params := .unexCopy },
    { name := .assign, params := .unexMove },
    { name := .emplace, params := .args, noexcept := .always },
    { name := .emplace, params := .ilArgs, noexcept := .always },
    -- [expected.object.swap], swap
    { name := .swap, params := .self, noexcept := .conditional },
    { name := .friendSwap, params := .selfSelf, noexcept := .conditional },
    -- [expected.object.obs], observers
    { name := .arrow, params := .none, qual := .const, noexcept := .always },
    { name := .arrow, params := .none, noexcept := .always },
    { name := .star, params := .none, qual := .constLref, noexcept := .always },
    { name := .star, params := .none, qual := .lref, noexcept := .always },
    { name := .star, params := .none, qual := .constRref, noexcept := .always },
    { name := .star, params := .none, qual := .rref, noexcept := .always },
    { name := .operatorBool, params := .none, qual := .const, explicit := .always,
      noexcept := .always },
    { name := .hasValue, params := .none, qual := .const, noexcept := .always },
    { name := .hasError, params := .none, qual := .const, noexcept := .always },
    { name := .value, params := .none, qual := .constLref, freestandingDeleted := true },
    { name := .value, params := .none, qual := .lref, freestandingDeleted := true },
    { name := .value, params := .none, qual := .constRref, freestandingDeleted := true },
    { name := .value, params := .none, qual := .rref, freestandingDeleted := true },
    { name := .error, params := .none, qual := .constLref, noexcept := .always },
    { name := .error, params := .none, qual := .lref, noexcept := .always },
    { name := .error, params := .none, qual := .constRref, noexcept := .always },
    { name := .error, params := .none, qual := .rref, noexcept := .always },
    { name := .valueOr, params := .forward, qual := .constLref },
    { name := .valueOr, params := .forward, qual := .rref },
    { name := .errorOr, params := .forward, qual := .constLref },
    { name := .errorOr, params := .forward, qual := .rref },
    -- [expected.object.monadic], monadic operations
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
    -- [expected.object.eq], equality operators
    { name := .eq, params := .eqExpected },
    { name := .eq, params := .eqValue },
    { name := .eq, params := .eqUnexpected } ]

#guard synopsis.length == 62
#guard synopsis.all (·.constexpr)
#guard (synopsis.filter (·.name == .ctor)).length == 12
#guard synopsis.all fun m => m.freestandingDeleted == (m.name == .value)
#guard synopsis.all fun m => m.name != .emplace || m.noexcept == .always
#guard synopsis.eraseDups.length == synopsis.length

/-- [expected.object.general] synopsis: `using value_type = T;`. -/
def valueType (T _E : QualType) : QualType := T

/-- [expected.object.general] synopsis: `using error_type = E;`. -/
def errorType (_T E : QualType) : QualType := E

/-- [expected.object.general] synopsis:
`using unexpected_type = unexpected<E>;`. -/
def unexpectedType (env : TypeEnv) (_T E : QualType) : QualType := env.unexpectedTy E

/-- [expected.object.general] synopsis:
`template<class U> using rebind = expected<U, error_type>;`. -/
def rebind (env : TypeEnv) (T E U : QualType) : QualType := env.expectedTy U (errorType T E)

/-- [expected.object.general]/2: a program which instantiates `expected<T, E>`
with a `T` that is not a valid value type for `expected`, or with an `E` that
is not a valid template argument for `unexpected`, is ill-formed. -/
def instantiation (env : TypeEnv) (T E : QualType) : Conformance :=
  if env.validValueType T && env.validUnexpectedArg E then .wellFormed else .illFormed

/-- [expected.object.general]/3: when `T` is not *cv* `void` it shall meet
the *Cpp17Destructible* requirements. -/
def valueDestructible (env : TypeEnv) (T : QualType) : Requirement where
  holds := isVoid T = false → env.cpp17Destructible T = true
  onViolation := .illFormedNDR

/-- [expected.object.general]/3: `E` shall meet the *Cpp17Destructible*
requirements. Violating a library type requirement is undefined behavior
unless specified otherwise ([res.on.functions]/2), i.e. no diagnostic is
required. -/
def errorDestructible (env : TypeEnv) (E : QualType) : Requirement where
  holds := env.cpp17Destructible E = true
  onViolation := .illFormedNDR

#guard instantiation Toy.env Toy.int Toy.long == .wellFormed
#guard instantiation Toy.env Toy.void Toy.long == .wellFormed
#guard instantiation Toy.env (Toy.env.unexpectedTy Toy.long) Toy.long == .illFormed
#guard instantiation Toy.env Toy.int Toy.constInt == .illFormed
#guard instantiation Toy.env Toy.int (addLRef Toy.int) == .illFormed
#guard rebind Toy.env Toy.int Toy.long Toy.long == Toy.env.expectedTy Toy.long Toy.long

end Object

/-! ## Value-level construction

Constructors are specified by which union member they initialize and with
what. The initialization itself (an expression of [dcl.init]) is a
computation in an arbitrary monad `m`, so that "any exception thrown by the
initialization" propagates by construction. -/

namespace Expected
variable {m : Type → Type} [Monad m] {T E U G : Type}

/-- [expected.object.cons]/3, /24, /33, /37: initialize *val* with the result
of `init`; the new object contains a value. -/
def constructVal (init : m T) : m (Expected T E) := do
  let v ← init
  return .val v

/-- [expected.object.cons]/29, /41, /45: initialize *unex* with the result of
`init`; the new object contains an error. -/
def constructUnex (init : m E) : m (Expected T E) := do
  let e ← init
  return .unex e

/-- [expected.object.cons]/6, /12, /19: if `rhs.has_value()`, initialize
*val* from `*rhs` (via `initVal`), otherwise initialize *unex* from
`rhs.error()` (via `initUnex`). The initializers also return the state the
source subobject is left in (unchanged for copies, moved-from for moves), so
that the result is the new object together with `rhs` afterwards. -/
def constructFrom (initVal : U → m (T × U)) (initUnex : G → m (E × G)) :
    Expected U G → m (Expected T E × Expected U G)
  | .val u => do
      let (t, u') ← initVal u
      return (.val t, .val u')
  | .unex g => do
      let (e, g') ← initUnex g
      return (.unex e, .unex g')

/-- [expected.object.cons]/6: An initializer from a `const` lvalue: the source is left unchanged. -/
def copyInit (init : U → m T) (u : U) : m (T × U) := do
  let t ← init u
  return (t, u)

end Expected

namespace Expected
variable {Exn T E U G : Type}

/-- [expected.object.cons]/4, /25, /34, /38 (*Postconditions*):
`has_value()` is `true`. -/
theorem constructVal_ensures (init : Except Exn T) (x : Expected T E)
    (h : constructVal init = .ok x) : x.hasValue = true := by
  cases init with
  | error e => simp [constructVal, bind, Except.bind] at h
  | ok v =>
    simp only [constructVal, bind, Except.bind, pure, Except.pure] at h
    cases h; rfl

/-- [expected.object.cons]/5, /26, /35, /39 (*Throws*): exactly the
exceptions thrown by the initialization of *val*. -/
theorem constructVal_throws (init : Except Exn T) (x : Exn) :
    (constructVal init : Except Exn (Expected T E)) = .error x ↔ init = .error x := by
  cases init <;> simp [constructVal, bind, Except.bind, pure, Except.pure]

/-- [expected.object.cons]/30, /42, /46 (*Postconditions*): `has_value()` is
`false`. -/
theorem constructUnex_ensures (init : Except Exn E) (x : Expected T E)
    (h : constructUnex init = .ok x) : x.hasValue = false := by
  cases init with
  | error e => simp [constructUnex, bind, Except.bind] at h
  | ok v =>
    simp only [constructUnex, bind, Except.bind, pure, Except.pure] at h
    cases h; rfl

/-- [expected.object.cons]/31, /43, /47 (*Throws*): exactly the exceptions
thrown by the initialization of *unex*. -/
theorem constructUnex_throws (init : Except Exn E) (x : Exn) :
    (constructUnex init : Except Exn (Expected T E)) = .error x ↔ init = .error x := by
  cases init <;> simp [constructUnex, bind, Except.bind, pure, Except.pure]

/-- [expected.object.cons]/7, /13, /20 (*Postconditions*):
`rhs.has_value()` is unchanged and `rhs.has_value() == this->has_value()`. -/
theorem constructFrom_ensures (initVal : U → Except Exn (T × U))
    (initUnex : G → Except Exn (E × G)) (rhs rhs' : Expected U G) (x : Expected T E)
    (h : constructFrom initVal initUnex rhs = .ok (x, rhs')) :
    rhs'.hasValue = rhs.hasValue ∧ x.hasValue = rhs.hasValue := by
  cases rhs with
  | val u =>
    simp only [constructFrom, bind, Except.bind, pure, Except.pure] at h
    cases hi : initVal u with
    | error e => simp [hi] at h
    | ok p => simp only [hi, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | unex g =>
    simp only [constructFrom, bind, Except.bind, pure, Except.pure] at h
    cases hi : initUnex g with
    | error e => simp [hi] at h
    | ok p => simp only [hi, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- [expected.object.cons]/8, /14, /21 (*Throws*): exactly the exceptions
thrown by the initialization of *val* (when `rhs` has a value) or of *unex*
(otherwise). -/
theorem constructFrom_throws (initVal : U → Except Exn (T × U))
    (initUnex : G → Except Exn (E × G)) (rhs : Expected U G) (x : Exn) :
    constructFrom initVal initUnex rhs = .error x ↔
      match rhs with
      | .val u => initVal u = .error x
      | .unex g => initUnex g = .error x := by
  cases rhs with
  | val u => cases hi : initVal u <;> simp [constructFrom, bind, Except.bind, pure, Except.pure, hi]
  | unex g => cases hi : initUnex g <;> simp [constructFrom, bind, Except.bind, pure, Except.pure, hi]

/-- [expected.object.cons]/6: a copy leaves `rhs` unchanged. -/
theorem constructFrom_copy (initVal : U → Except Exn T) (initUnex : G → Except Exn E)
    (rhs rhs' : Expected U G) (x : Expected T E)
    (h : constructFrom (copyInit initVal) (copyInit initUnex) rhs = .ok (x, rhs')) :
    rhs' = rhs := by
  cases rhs with
  | val u =>
    cases hi : initVal u <;>
      simp_all [constructFrom, copyInit, bind, Except.bind, pure, Except.pure]
  | unex g =>
    cases hi : initUnex g <;>
      simp_all [constructFrom, copyInit, bind, Except.bind, pure, Except.pure]

end Expected

/-! ## [expected.object.cons]: type-level rules -/

namespace Object
variable (env : TypeEnv) (T E : QualType)

/-- [expected.object.cons]/2 (*Constraints*) for `expected()`:
`is_default_constructible_v<T>` is `true`. -/
def defaultCtorConstraints : Bool := env.defaultConstructible T

/-- [expected.object.cons]/3: `expected()` value-initializes *val*. -/
def defaultCtor {m : Type → Type} [Monad m] {T E : Type} (valueInit : m T) : m (Expected T E) :=
  Expected.constructVal valueInit

/-- [expected.object.cons]/9 (*Remarks*): `expected(const expected&)` is
defined as deleted unless `is_copy_constructible_v<T>` and
`is_copy_constructible_v<E>` are `true`. -/
def copyCtorDeleted : Bool := !(env.copyConstructible T && env.copyConstructible E)

/-- [expected.object.cons]/10: the copy constructor is trivial if
`is_trivially_copy_constructible_v<T>` and
`is_trivially_copy_constructible_v<E>` are `true`. -/
def copyCtorTrivialIf : Bool :=
  env.triviallyCopyConstructible T && env.triviallyCopyConstructible E

/-- [expected.object.cons]/6: effects of `expected(const expected& rhs)`. -/
def copyCtor {m : Type → Type} [Monad m] {T E : Type} (copyT : T → m T) (copyE : E → m E)
    (rhs : Expected T E) : m (Expected T E × Expected T E) :=
  Expected.constructFrom (Expected.copyInit copyT) (Expected.copyInit copyE) rhs

/-- [expected.object.cons]/11 (*Constraints*) for `expected(expected&&)`:
`is_move_constructible_v<T>` and `is_move_constructible_v<E>` are `true`. -/
def moveCtorConstraints : Bool := env.moveConstructible T && env.moveConstructible E

/-- [expected.object.cons]/15 (*Remarks*): the exception specification of the
move constructor is equivalent to `is_nothrow_move_constructible_v<T> &&
is_nothrow_move_constructible_v<E>`. -/
def moveCtorNoexcept : Bool :=
  env.nothrowMoveConstructible T && env.nothrowMoveConstructible E

/-- [expected.object.cons]/16: the move constructor is trivial if
`is_trivially_move_constructible_v<T>` and
`is_trivially_move_constructible_v<E>` are `true`. -/
def moveCtorTrivialIf : Bool :=
  env.triviallyMoveConstructible T && env.triviallyMoveConstructible E

/-- [expected.object.cons]/12: effects of `expected(expected&& rhs)`;
`moveT`/`moveE` yield the new subobject and the moved-from source. -/
def moveCtor {m : Type → Type} [Monad m] {T E : Type} (moveT : T → m (T × T))
    (moveE : E → m (E × E)) (rhs : Expected T E) : m (Expected T E × Expected T E) :=
  Expected.constructFrom moveT moveE rhs

/-- Which of a pair of overloads taking `const X&` and `X&&` is meant
([expected.object.cons]/17, /27: "the first overload", "the second
overload"). -/
inductive Forwarding where
  | copy | move
  deriving Repr, DecidableEq

/-- [expected.object.cons]/17, /27: `UF` is `const U&` for the first overload
and `U` for the second; likewise `GF`. -/
def Forwarding.apply (f : Forwarding) (U : QualType) : QualType :=
  match f with
  | .copy => constLRef U
  | .move => U

/-- [expected.object.cons]/18 (*Constraints*) for the converting constructors
from `expected<U, G>`. -/
def convCtorConstraints (f : Forwarding) (U G : QualType) : Bool :=
  let X := env.expectedTy U G
  let UE := env.unexpectedTy E
  env.constructible T [f.apply U] &&
  env.constructible E [f.apply G] &&
  (isCvBool T || !env.convertsFromAnyCvref T X) &&
  !env.constructible UE [addLRef X] &&
  !env.constructible UE [X] &&
  !env.constructible UE [constLRef X] &&
  !env.constructible UE [addConst X]

/-- [expected.object.cons]/22 (*Remarks*): the expression inside `explicit`
is equivalent to `!is_convertible_v<UF, T> || !is_convertible_v<GF, E>`. -/
def convCtorExplicit (f : Forwarding) (U G : QualType) : Bool :=
  !env.convertible (f.apply U) T || !env.convertible (f.apply G) E

/-- [expected.object.cons]/19: effects of the converting constructors:
*val* is initialized with `std::forward<UF>(*rhs)` or *unex* with
`std::forward<GF>(rhs.error())`. -/
def convCtor {m : Type → Type} [Monad m] {T E U G : Type} (initVal : U → m (T × U))
    (initUnex : G → m (E × G)) (rhs : Expected U G) : m (Expected T E × Expected U G) :=
  Expected.constructFrom initVal initUnex rhs

/-- [expected.object.cons]/23 (*Constraints*) for `expected(U&& v)`. -/
def valueCtorConstraints (U : QualType) : Bool :=
  let V := removeCVRef U
  !env.isInPlaceT V &&
  V != env.expectedTy T E &&
  !env.isUnexpectT V &&
  !env.isUnexpectedSpec V &&
  env.constructible T [U] &&
  (!isCvBool T || !env.isExpectedSpec V)

/-- [expected.object.cons] (declaration before /23): the constructor is
`explicit(!is_convertible_v<U, T>)`. -/
def valueCtorExplicit (U : QualType) : Bool := !env.convertible U T

/-- [expected.object.general] synopsis, [expected.object.cons]:
`template<class U = remove_cv_t<T>>`, the default template argument of
`expected(U&&)`, `operator=(U&&)` and `value_or(U&&)`. -/
def defaultU : QualType := removeCV T

/-- [expected.object.cons]/24: effects of `expected(U&& v)`. -/
def valueCtor {m : Type → Type} [Monad m] {T E : Type} (init : m T) : m (Expected T E) :=
  Expected.constructVal init

/-- [expected.object.cons]/28 (*Constraints*) for the constructors from
`unexpected<G>`: `is_constructible_v<E, GF>` is `true`. -/
def unexpectedCtorConstraints (f : Forwarding) (G : QualType) : Bool :=
  env.constructible E [f.apply G]

/-- [expected.object.cons] (declarations before /27; /27 defines `GF`): the constructors from
`unexpected<G>` are `explicit(!is_convertible_v<GF, E>)`. -/
def unexpectedCtorExplicit (f : Forwarding) (G : QualType) : Bool :=
  !env.convertible (f.apply G) E

/-- [expected.object.cons]/29: effects of the constructors from
`unexpected<G>`: *unex* is initialized with `std::forward<GF>(e.error())`. -/
def unexpectedCtor {m : Type → Type} [Monad m] {T E : Type} (init : m E) : m (Expected T E) :=
  Expected.constructUnex init

/-- [expected.object.cons]/32 (*Constraints*) for
`expected(in_place_t, Args&&...)`: `is_constructible_v<T, Args...>`. -/
def inPlaceCtorConstraints (Args : List QualType) : Bool := env.constructible T Args

/-- [expected.object.cons]/36 (*Constraints*) for
`expected(in_place_t, initializer_list<U>, Args&&...)`:
`is_constructible_v<T, initializer_list<U>&, Args...>`. -/
def inPlaceIlCtorConstraints (U : QualType) (Args : List QualType) : Bool :=
  env.constructible T (addLRef (env.initializerListTy U) :: Args)

/-- [expected.object.cons]/33, /37: effects of the `in_place_t`
constructors. -/
def inPlaceCtor {m : Type → Type} [Monad m] {T E : Type} (init : m T) : m (Expected T E) :=
  Expected.constructVal init

/-- [expected.object.cons]/40 (*Constraints*) for
`expected(unexpect_t, Args&&...)`: `is_constructible_v<E, Args...>`. -/
def unexpectCtorConstraints (Args : List QualType) : Bool := env.constructible E Args

/-- [expected.object.cons]/44 (*Constraints*) for
`expected(unexpect_t, initializer_list<U>, Args&&...)`:
`is_constructible_v<E, initializer_list<U>&, Args...>`. -/
def unexpectIlCtorConstraints (U : QualType) (Args : List QualType) : Bool :=
  env.constructible E (addLRef (env.initializerListTy U) :: Args)

/-- [expected.object.cons]/41, /45: effects of the `unexpect_t`
constructors. -/
def unexpectCtor {m : Type → Type} [Monad m] {T E : Type} (init : m E) : m (Expected T E) :=
  Expected.constructUnex init

/-- [expected.object.cons]/15, /11: in a lawful environment, a `noexcept(true)`
move constructor satisfies its constraints. -/
theorem moveCtorConstraints_of_noexcept (h : env.Lawful)
    (hn : moveCtorNoexcept env T E = true) : moveCtorConstraints env T E = true := by
  simp only [moveCtorNoexcept, moveCtorConstraints, Bool.and_eq_true] at *
  exact ⟨TypeEnv.moveConstructible_of_nothrow h _ hn.1,
    TypeEnv.moveConstructible_of_nothrow h _ hn.2⟩

/-! ### Checks -/

#guard defaultCtorConstraints Toy.env Toy.int
#guard !copyCtorDeleted Toy.env Toy.int Toy.long
#guard copyCtorTrivialIf Toy.env Toy.int Toy.long
#guard moveCtorConstraints Toy.env Toy.int Toy.long && moveCtorNoexcept Toy.env Toy.int Toy.long
#guard moveCtorTrivialIf Toy.env Toy.int Toy.long
-- `expected<long, long>` from `expected<int, long>`: implicit converting constructor
#guard convCtorConstraints Toy.env Toy.long Toy.long .copy Toy.int Toy.long
#guard !convCtorExplicit Toy.env Toy.long Toy.long .move Toy.int Toy.long
-- `expected<int, long>(42L)`
#guard valueCtorConstraints Toy.env Toy.int Toy.long Toy.long
#guard !valueCtorExplicit Toy.env Toy.int Toy.long
-- not from `in_place_t`, `unexpect_t`, `unexpected<long>` or `expected<int, long>` itself
#guard !valueCtorConstraints Toy.env Toy.int Toy.long (.unqual (.class_ ⟨0⟩))
#guard !valueCtorConstraints Toy.env Toy.int Toy.long (.unqual (.class_ ⟨1⟩))
#guard !valueCtorConstraints Toy.env Toy.int Toy.long (addLRef (Toy.env.unexpectedTy Toy.long))
#guard !valueCtorConstraints Toy.env Toy.int Toy.long (constLRef (Toy.env.expectedTy Toy.int Toy.long))
#guard unexpectedCtorConstraints Toy.env Toy.long .copy Toy.int
#guard inPlaceCtorConstraints Toy.env Toy.int [Toy.long]
#guard !inPlaceCtorConstraints Toy.env Toy.int [Toy.long, Toy.long]
#guard unexpectCtorConstraints Toy.env Toy.long []
#guard defaultU Toy.constInt == Toy.int

example : (defaultCtor (pure 0) : Except String (Expected Nat String)) = .ok (.val 0) := rfl
example : (defaultCtor (throw "boom") : Except String (Expected Nat String)) = .error "boom" := rfl
example : (copyCtor (m := Id) pure pure (.unex "e" : Expected Nat String)) = (.unex "e", .unex "e") := rfl
example : (moveCtor (m := Id) (fun t => (t, 0)) (fun e => (e, ""))
    (.unex "e" : Expected Nat String)) = (.unex "e", .unex "") := rfl
example : (convCtor (m := Id) (fun (u : Nat) => ((u : Int), u)) (fun (g : String) => (g.length, g))
    (.val 3 : Expected Nat String)) = ((.val 3 : Expected Int Nat), .val 3) := rfl
example : (unexpectCtor (pure "e") : Except Unit (Expected Nat String)) = .ok (.unex "e") := rfl

end Object

/-! ## [expected.object.dtor] -/

namespace Object

/-- [expected.object.dtor]/1 (*Effects*): if `has_value()` is `true`,
destroys *val*, otherwise destroys *unex*. Returns the union after the
destructor: no member is within its lifetime. The destroyed subobject is
reported so that the effect is observable. -/
def destructor {T E : Type} (x : Expected T E) : Rep T E × (T ⊕ E) :=
  match x with
  | .val v => (⟨true, none, none⟩, .inl v)
  | .unex e => (⟨false, none, none⟩, .inr e)

/-- [expected.object.dtor]/1: the destructor destroys exactly the member
that was within its lifetime. -/
theorem destructor_destroys {T E : Type} (x : Expected T E) :
    (destructor x).1.val = none ∧ (destructor x).1.unex = none ∧
    (match (destructor x).2 with
     | .inl v => x.toRep.val = some v
     | .inr e => x.toRep.unex = some e) := by
  cases x <;> exact ⟨rfl, rfl, rfl⟩

/-- [expected.object.dtor]/2 (*Remarks*): if `is_trivially_destructible_v<T>`
and `is_trivially_destructible_v<E>` are `true`, the destructor is a trivial
destructor. -/
def destructorTrivialIf (env : TypeEnv) (T E : QualType) : Bool :=
  env.triviallyDestructible T && env.triviallyDestructible E

#guard destructorTrivialIf Toy.env Toy.int Toy.long
#guard !destructorTrivialIf Toy.env Toy.int (Toy.env.expectedTy Toy.int Toy.long)

end Object

end CppStd.Utilities.Part05
