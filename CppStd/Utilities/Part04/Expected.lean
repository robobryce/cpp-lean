import CppStd.Utilities.Part04.Basic

/-!
# [expected] through [expected.bad.void]: header `<expected>` synopsis,
`unexpected`, `bad_expected_access`
-/

set_option autoImplicit false

namespace CppStd.Utilities.Part04

/-! ## [expected.general], [expected.syn] -/

/-- [expected.general]/1: "An `expected<T, E>` object holds an object of
type `T` or an object of type `E` and manages the lifetime of the contained
objects." The abstract state of an `expected<T, E>` (the members of the
class template are specified in [expected.expected], outside this unit). -/
inductive ExpectedState (T E : Type) where
  /-- Holds an object of type `T` (`has_value()` is `true`). -/
  | value (v : T)
  /-- Holds an object of type `E` (`has_value()` is `false`). -/
  | error (e : E)
  deriving Repr, DecidableEq

/-- [expected.general]/1 with [expected.bad]/1: `has_value()` — whether the
object holds a `T`. -/
def ExpectedState.hasValue {T E : Type} : ExpectedState T E → Bool
  | .value _ => true
  | .error _ => false

/-- [expected.general]/1: an `expected` object holds exactly one of the two:
either a `T` or an `E`. -/
theorem ExpectedState.holds_one {T E : Type} (s : ExpectedState T E) :
    (∃ v, s = .value v) ∧ s.hasValue = true ∨ (∃ e, s = .error e) ∧ s.hasValue = false := by
  cases s with
  | value v => exact .inl ⟨⟨v, rfl⟩, rfl⟩
  | error e => exact .inr ⟨⟨e, rfl⟩, rfl⟩

/-- [expected.syn]: `struct unexpect_t { explicit unexpect_t() = default; };`
— the tag type for in-place construction of unexpected values. -/
inductive UnexpectT where
  | mk
  deriving Repr, DecidableEq, Inhabited

/-- [expected.syn]: `inline constexpr unexpect_t unexpect{};`. -/
def unexpect : UnexpectT := .mk

/-- Freestanding status of a declaration in a header synopsis
([freestanding.item]). -/
inductive Freestanding where
  /-- Covered by the header's `// mostly freestanding` comment. -/
  | freestanding
  /-- `// partially freestanding`: a freestanding item some of whose members
  are not. -/
  | partially
  deriving Repr, DecidableEq

/-- One declaration of the `<expected>` synopsis. -/
structure SynopsisEntry where
  /-- The declared name. -/
  name : String
  /-- The subclause specifying it (the synopsis itself for `unexpect_t` and
  `unexpect`). -/
  owner : String
  /-- Template parameter count (`none` for non-templates). -/
  templateParams : Option Nat
  freestanding : Freestanding
  deriving Repr, DecidableEq

/-- [expected.syn]: the declarations of header `<expected>`, in order. The
header is "mostly freestanding"; `expected` and its `void` partial
specialization are "partially freestanding". -/
def expectedSynopsis : List SynopsisEntry :=
  [ ⟨"unexpected", "expected.unexpected", some 1, .freestanding⟩,
    ⟨"bad_expected_access", "expected.bad", some 1, .freestanding⟩,
    ⟨"bad_expected_access<void>", "expected.bad.void", some 0, .freestanding⟩,
    ⟨"unexpect_t", "expected.syn", none, .freestanding⟩,
    ⟨"unexpect", "expected.syn", none, .freestanding⟩,
    ⟨"expected", "expected.expected", some 2, .partially⟩,
    ⟨"expected<T, E> requires is_void_v<T>", "expected.void", some 2, .partially⟩ ]

#guard expectedSynopsis.length = 7
#guard (expectedSynopsis.filter (·.freestanding == .partially)).map (·.name)
  = ["expected", "expected<T, E> requires is_void_v<T>"]

/-! ## [expected.un.general] -/

/-- [expected.un.general]/1 and the class synopsis: an `unexpected<E>`
object represents an unexpected object stored in an `expected` object; its
only (exposition-only) data member is `E unex`. -/
structure Unexpected (E : Type) where
  unex : E
  deriving Repr, DecidableEq

/-- The properties of a template argument `E` that [expected.un.general]/2
refers to. -/
structure UnexpectedArg where
  /-- `E` is an object type ([basic.types.general]). -/
  isObject : Bool
  /-- `E` is an array type. -/
  isArray : Bool
  /-- `E` is a specialization of `unexpected`. -/
  isUnexpectedSpecialization : Bool
  /-- `E` is cv-qualified. -/
  isCvQualified : Bool
  deriving Repr, DecidableEq

/-- [expected.un.general]/2: "A program that instantiates the definition of
`unexpected` for a non-object type, an array type, a specialization of
`unexpected`, or a cv-qualified type is ill-formed." -/
def unexpectedInstantiationConformance (a : UnexpectedArg) : Conformance :=
  if !a.isObject || a.isArray || a.isUnexpectedSpecialization || a.isCvQualified then .illFormed
  else .wellFormed

/-- [expected.un.general]/2: the instantiation is well-formed exactly for a
cv-unqualified non-array object type that is not an `unexpected`. -/
theorem unexpectedInstantiation_wellFormed_iff (a : UnexpectedArg) :
    unexpectedInstantiationConformance a = .wellFormed ↔
      a = ⟨true, false, false, false⟩ := by
  rcases a with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide

/-- `unexpected<int>` is fine; `unexpected<int&>`, `unexpected<int[3]>`,
`unexpected<unexpected<int>>`, `unexpected<const int>` are ill-formed
([expected.un.general]/2). -/
example : unexpectedInstantiationConformance ⟨true, false, false, false⟩ = .wellFormed ∧
    unexpectedInstantiationConformance ⟨false, false, false, false⟩ = .illFormed ∧
    unexpectedInstantiationConformance ⟨true, true, false, false⟩ = .illFormed ∧
    unexpectedInstantiationConformance ⟨true, false, true, false⟩ = .illFormed ∧
    unexpectedInstantiationConformance ⟨true, false, false, true⟩ = .illFormed := by decide

/-- [expected.un.general] synopsis: the deduction guide
`template<class E> unexpected(E) -> unexpected<E>;` — the parameter is
taken by value, so `E` is deduced as the decayed argument type
([temp.deduct.call]). Returns the deduced `E`. -/
def unexpectedDeduce {Ty : Type} (T : Traits Ty) (argTy : Ty) : Ty := T.decay argTy

/-- [expected.un.general] synopsis: the defaulted copy/move constructors
and copy/move assignment operators
(`constexpr unexpected(const unexpected&) = default;` etc.): each exists
with the semantics of the corresponding operation on `E` ([class.copy.ctor],
[class.copy.assign]) — it is defined as deleted iff `E`'s is unavailable. -/
def unexpectedDefaultedProps (eHasOperation : Bool) : DeclProps where
  deleted := !eHasOperation

/-! ## [expected.un.cons] -/

section UnCons
variable {Ty : Type} [DecidableEq Ty] (T : Traits Ty)

/-- [expected.un.cons]/1: `template<class Err = E> constexpr explicit
unexpected(Err&& e)`. *Constraints*:
`is_same_v<remove_cvref_t<Err>, unexpected>` is `false`;
`is_same_v<remove_cvref_t<Err>, in_place_t>` is `false`; and
`is_constructible_v<E, Err>` is `true`. (`self` is the type
`unexpected<E>`.) -/
def unexpectedValueCtorProps (e self err : Ty) : DeclProps where
  participates :=
    T.removeCvref err != self && !T.isInPlaceT (T.removeCvref err) && T.isConstructible e [err]
  explicit := true

/-- [expected.un.cons]/4, /7: `constexpr explicit unexpected(in_place_t,
Args&&...)` and `constexpr explicit unexpected(in_place_t,
initializer_list<U>, Args&&...)`. *Constraints*:
`is_constructible_v<E, Args...>` resp.
`is_constructible_v<E, initializer_list<U>&, Args...>`. -/
def unexpectedInPlaceCtorProps (e : Ty) (il : Option Ty) (args : List Ty) : DeclProps where
  participates :=
    T.isConstructible e (match il with
      | none => args
      | some u => T.initListLRef u :: args)
  explicit := true

end UnCons

/-- [expected.un.cons]/2–3, /5–6, /8–9: all three constructors
direct-non-list-initialize `unex` with their arguments (`init` is the
outcome of that initialization) and throw any exception thrown by the
initialization of `unex`. -/
def Unexpected.ctor {E ε : Type} (init : Except ε E) : Except ε (Unexpected E) :=
  init.map Unexpected.mk

/-- [expected.un.cons]/2, /5, /8: on success, `unex` is the initialized
object. -/
theorem Unexpected.ctor_ok {E ε : Type} (init : Except ε E) (u : Unexpected E) :
    Unexpected.ctor init = .ok u ↔ init = .ok u.unex := by
  cases init with
  | error e => simp [ctor, Except.map]
  | ok a =>
    cases u
    simp [ctor, Except.map]

/-- [expected.un.cons]/3, /6, /9: the constructor throws exactly what the
initialization of `unex` throws. -/
theorem Unexpected.ctor_throws {E ε : Type} (init : Except ε E) (e : ε) :
    Unexpected.ctor init = .error e ↔ init = .error e := by
  cases init <;> simp [ctor, Except.map]

/-! ## [expected.un.obs] (shared with [expected.bad]/3–4) -/

/-- The four ref-qualified `error()` overloads
(`const &`, `&`, `const &&`, `&&`), identified by the cv- and
ref-qualifier of the implicit object parameter. -/
structure ErrorOverload where
  isConst : Bool
  ref : RefKind
  deriving Repr, DecidableEq

/-- A reference result: referent, constness of the referenced type, and
whether it is an lvalue or rvalue reference. -/
structure RefResult (E : Type) where
  referent : E
  isConst : Bool
  ref : RefKind
  deriving Repr, DecidableEq

/-- [expected.un.obs]/1–2 (and [expected.bad]/3–4, which are identical):
`error() const &` and `error() &` return `unex` (as `const E&` resp. `E&`);
`error() &&` and `error() const &&` return `std::move(unex)` (as `E&&`
resp. `const E&&`). All four are `constexpr` and `noexcept`. -/
def errorAccessor {E : Type} (unex : E) (o : ErrorOverload) : RefResult E :=
  ⟨unex, o.isConst, o.ref⟩

/-- [expected.un.obs]/1–2: `unexpected<E>::error()`. -/
def Unexpected.error {E : Type} (u : Unexpected E) (o : ErrorOverload) : RefResult E :=
  errorAccessor u.unex o

/-- [expected.un.obs], [expected.bad]: every `error()` overload is
`constexpr … noexcept`. -/
def errorAccessorProps : DeclProps where
  noexcept := true

/-- [expected.un.obs]/1–2: every overload refers to the same object `unex`;
the `&&`-qualified ones yield rvalue references (`std::move(unex)`), the
`&`-qualified ones lvalue references. -/
theorem Unexpected.error_spec {E : Type} (u : Unexpected E) (o : ErrorOverload) :
    (u.error o).referent = u.unex ∧ (u.error o).isConst = o.isConst ∧
    ((u.error o).ref = .rvalue ↔ o.ref = .rvalue) :=
  ⟨rfl, rfl, Iff.rfl⟩

/-! ## [expected.un.swap] -/

/-- [expected.un.swap]/1 and the declaration: member `swap`. *Mandates*:
`is_swappable_v<E>` is `true`; the exception specification is
`noexcept(is_nothrow_swappable_v<E>)`. -/
def unexpectedSwapProps {Ty : Type} (T : Traits Ty) (e : Ty) : DeclProps where
  mandates := T.isSwappable e
  noexcept := T.isNothrowSwappable e

/-- [expected.un.swap]/2: *Effects*: equivalent to
`using std::swap; swap(unex, other.unex);`. `swapE` is the outcome of that
(ADL-selected) swap of two `E` objects: the two post-values and the
exception, if any. -/
def Unexpected.swap {E ε : Type} (swapE : E → E → Effect ε (E × E)) (x y : Unexpected E) :
    Effect ε (Unexpected E × Unexpected E) :=
  let r := swapE x.unex y.unex
  ((⟨r.1.1⟩, ⟨r.1.2⟩), r.2)

/-- [expected.un.swap]/3 and the declaration: the friend `swap(x, y)`.
*Constraints*: `is_swappable_v<E>` is `true`; it is
`noexcept(noexcept(x.swap(y)))`. -/
def unexpectedFriendSwapProps {Ty : Type} (T : Traits Ty) (e : Ty) : DeclProps where
  participates := T.isSwappable e
  noexcept := (unexpectedSwapProps T e).noexcept

/-- [expected.un.swap]/4: *Effects*: equivalent to `x.swap(y)`. -/
def Unexpected.friendSwap {E ε : Type} (swapE : E → E → Effect ε (E × E)) (x y : Unexpected E) :
    Effect ε (Unexpected E × Unexpected E) :=
  Unexpected.swap swapE x y

/-- [expected.un.swap]/1, /3: when the friend `swap` participates, the
member `swap` it calls satisfies its mandate. -/
theorem unexpectedFriendSwap_mandates {Ty : Type} (T : Traits Ty) (e : Ty)
    (h : (unexpectedFriendSwapProps T e).participates = true) :
    (unexpectedSwapProps T e).mandates = true := h

/-- [expected.un.swap]/2: when swapping `E` objects exchanges their values
without throwing, `swap` exchanges the two `unexpected` objects. -/
theorem Unexpected.swap_exchanges {E ε : Type} (swapE : E → E → Effect ε (E × E))
    (h : ∀ a b, swapE a b = ((b, a), none)) (x y : Unexpected E) :
    Unexpected.swap swapE x y = ((y, x), none) := by
  cases x; cases y; simp [swap, h]

/-! ## [expected.un.eq] -/

/-- [expected.un.eq]/1: *Mandates*: the expression `x.error() == y.error()`
is well-formed and its result is convertible to `bool`. -/
def unexpectedEqConformance (eqWellFormed resultConvertibleToBool : Bool) : Conformance :=
  if eqWellFormed && resultConvertibleToBool then .wellFormed else .illFormed

/-- [expected.un.eq]/2: `operator==(const unexpected& x, const
unexpected<E2>& y)` returns `x.error() == y.error()`; `eqE` is that
heterogeneous comparison of `E` with `E2`. -/
def Unexpected.eq {E E2 : Type} (eqE : E → E2 → Bool) (x : Unexpected E) (y : Unexpected E2) :
    Bool :=
  eqE x.unex y.unex

/-- [expected.un.eq]/2: with `E2 = E` and `==` on `E` deciding equality,
`==` on `unexpected<E>` decides equality. -/
theorem Unexpected.eq_iff {E : Type} [DecidableEq E] (x y : Unexpected E) :
    Unexpected.eq (fun a b => decide (a = b)) x y = true ↔ x = y := by
  cases x; cases y; simp [eq]

#guard Unexpected.eq (fun (a : Nat) (b : Int) => (a : Int) == b) ⟨3⟩ ⟨3⟩
#guard !Unexpected.eq (fun (a : Nat) (b : Int) => (a : Int) == b) ⟨3⟩ ⟨-3⟩

/-! ## [expected.bad] -/

/-- [expected.bad] class synopsis: a `bad_expected_access<E>` object has the
exposition-only member `E unex`. -/
structure BadExpectedAccess (E : Type) where
  unex : E
  deriving Repr, DecidableEq

/-- [expected.bad]/2: `constexpr explicit bad_expected_access(E e)`:
initializes `unex` with `std::move(e)`. `moveE` is move construction of an
`E`. -/
def BadExpectedAccess.ctor {E : Type} (moveE : E → E) (e : E) : BadExpectedAccess E :=
  ⟨moveE e⟩

/-- [expected.bad]: the constructor is `constexpr explicit`. -/
def badExpectedAccessCtorProps : DeclProps where
  explicit := true

/-- [expected.bad]/3–4: `bad_expected_access<E>::error()`: the `&` overloads
return `unex`, the `&&` overloads `std::move(unex)`. -/
def BadExpectedAccess.error {E : Type} (b : BadExpectedAccess E) (o : ErrorOverload) :
    RefResult E :=
  errorAccessor b.unex o

/-- [expected.bad]/2–3: `error()` of a freshly constructed object refers to
the move-constructed copy of the constructor argument. -/
theorem BadExpectedAccess.error_ctor {E : Type} (moveE : E → E) (e : E) (o : ErrorOverload) :
    ((BadExpectedAccess.ctor moveE e).error o).referent = moveE e := rfl

/-- [expected.bad]/1: `bad_expected_access` "defines the type of objects
thrown as exceptions to report the situation where an attempt is made to
access the value of an `expected<T, E>` object for which `has_value()` is
`false`": the checked value access on the abstract state — the value if
there is one, otherwise a thrown `bad_expected_access<E>` carrying (a copy
of) the error. -/
def ExpectedState.checkedValue {T E : Type} (copyE : E → E) :
    ExpectedState T E → Except (BadExpectedAccess E) T
  | .value v => .ok v
  | .error e => .error ⟨copyE e⟩

/-- [expected.bad]/1: the exception is thrown exactly when `has_value()` is
`false`. -/
theorem ExpectedState.checkedValue_throws_iff {T E : Type} (copyE : E → E)
    (s : ExpectedState T E) :
    (∃ b, s.checkedValue copyE = .error b) ↔ s.hasValue = false := by
  cases s <;> simp [checkedValue, hasValue]

/-- [expected.bad] class synopsis:
`class bad_expected_access : public bad_expected_access<void>`. -/
theorem badExpectedAccess_base :
    LibException.badExpectedAccess.base = some .badExpectedAccessVoid := rfl

/-- [expected.bad]/5: `bad_expected_access<E>::what()` returns an
implementation-defined NTBS, which during constant evaluation is encoded
with the ordinary literal encoding ([lex.ccon]). -/
structure BadExpectedAccessImpl (ordinaryEncode : String → Option (List Nat)) where
  what : ConstexprWhat ordinaryEncode

/-- [expected.bad], [expected.bad.void]: `what` is declared
`constexpr const char* what() const noexcept override`. -/
def badExpectedAccessWhatProps : DeclProps where
  noexcept := true

/-! ## [expected.bad.void] -/

/-- [expected.bad.void] class synopsis:
`class bad_expected_access<void> : public exception`. -/
theorem badExpectedAccessVoid_base :
    LibException.badExpectedAccessVoid.base = some .exception := rfl

/-- Member access ([class.access]). -/
inductive Access where
  | isPublic | isProtected | isPrivate
  deriving Repr, DecidableEq

/-- The members declared by `bad_expected_access<void>`. -/
inductive BadExpectedAccessVoidMember where
  | defaultCtor | copyCtor | moveCtor | copyAssign | moveAssign | dtor | what
  deriving Repr, DecidableEq

/-- [expected.bad.void] class synopsis: the special member functions are
`protected`; `what` is `public`. -/
def BadExpectedAccessVoidMember.access : BadExpectedAccessVoidMember → Access
  | .what => .isPublic
  | _ => .isProtected

/-- [expected.bad.void] class synopsis: declared properties of each member:
all are `constexpr`; all but the destructor are declared `noexcept`. -/
def BadExpectedAccessVoidMember.props : BadExpectedAccessVoidMember → DeclProps
  | .dtor => {}
  | _ => { noexcept := true }

/-- [expected.bad.void]: a `bad_expected_access<void>` object can be
created, copied or destroyed only from a member or friend of the class or
of a derived class (such as `bad_expected_access<E>`), because its special
members are protected ([class.protected]); `what` can be called from
anywhere. `fromDerivedOrSelf` says whether the access occurs in such a
context. -/
def BadExpectedAccessVoidMember.accessible (m : BadExpectedAccessVoidMember)
    (fromDerivedOrSelf : Bool) : Bool :=
  m.access == .isPublic || fromDerivedOrSelf

#guard BadExpectedAccessVoidMember.what.accessible false
#guard !BadExpectedAccessVoidMember.defaultCtor.accessible false
#guard BadExpectedAccessVoidMember.copyCtor.accessible true

/-- [expected.bad.void]/1: `bad_expected_access<void>::what()` returns an
implementation-defined NTBS, which during constant evaluation is encoded
with the ordinary literal encoding ([lex.ccon]). -/
structure BadExpectedAccessVoidImpl (ordinaryEncode : String → Option (List Nat)) where
  what : ConstexprWhat ordinaryEncode

/-- [expected.bad], [expected.bad.void]: a handler for
`bad_expected_access<void>` (or for `exception`) catches every
`bad_expected_access<E>`. -/
theorem badExpectedAccess_caught :
    LibException.badExpectedAccess.caughtBy .badExpectedAccessVoid = true ∧
    LibException.badExpectedAccess.caughtBy .exception = true ∧
    LibException.badExpectedAccessVoid.caughtBy .exception = true := by decide

end CppStd.Utilities.Part04
