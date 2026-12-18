import CppStd.Core

/-!
# Shared vocabulary for [variant], [any] and [expected] (utilities.tex, unit 04)

Notions owned by other subclauses that the three components of this unit
refer to: type traits ([meta]), comparison categories ([cmp.categories]),
the standard exception hierarchy ([exception], [bad.cast]) and
null-terminated byte strings ([defns.ntbs]). They are parameters or minimal
local definitions.
-/

set_option autoImplicit false

namespace CppStd.Utilities.Part04

/-- The type traits of [meta.unary.prop], [meta.rel] and [meta.trans] that
[variant], [any] and [expected] consult, as an explicit parameter over an
abstract universe `Ty` of C++ types. Each field is the value of the trait
named in its docstring. -/
structure Traits (Ty : Type) where
  /-- `is_default_constructible_v<T>` ([meta.unary.prop]). -/
  isDefaultConstructible : Ty → Bool
  /-- `is_nothrow_default_constructible_v<T>`. -/
  isNothrowDefaultConstructible : Ty → Bool
  /-- Whether value-initialization of `T` would be constexpr-suitable
  ([dcl.constexpr]). -/
  valueInitConstexprSuitable : Ty → Bool
  /-- `is_copy_constructible_v<T>`. -/
  isCopyConstructible : Ty → Bool
  /-- `is_trivially_copy_constructible_v<T>`. -/
  isTriviallyCopyConstructible : Ty → Bool
  /-- `is_nothrow_copy_constructible_v<T>`. -/
  isNothrowCopyConstructible : Ty → Bool
  /-- `is_move_constructible_v<T>`. -/
  isMoveConstructible : Ty → Bool
  /-- `is_trivially_move_constructible_v<T>`. -/
  isTriviallyMoveConstructible : Ty → Bool
  /-- `is_nothrow_move_constructible_v<T>`. -/
  isNothrowMoveConstructible : Ty → Bool
  /-- `is_copy_assignable_v<T>`. -/
  isCopyAssignable : Ty → Bool
  /-- `is_trivially_copy_assignable_v<T>`. -/
  isTriviallyCopyAssignable : Ty → Bool
  /-- `is_move_assignable_v<T>`. -/
  isMoveAssignable : Ty → Bool
  /-- `is_trivially_move_assignable_v<T>`. -/
  isTriviallyMoveAssignable : Ty → Bool
  /-- `is_nothrow_move_assignable_v<T>`. -/
  isNothrowMoveAssignable : Ty → Bool
  /-- `is_trivially_destructible_v<T>`. -/
  isTriviallyDestructible : Ty → Bool
  /-- `is_swappable_v<T>`. -/
  isSwappable : Ty → Bool
  /-- `is_nothrow_swappable_v<T>`. -/
  isNothrowSwappable : Ty → Bool
  /-- `is_constructible_v<T, Args...>`. -/
  isConstructible : Ty → List Ty → Bool
  /-- `is_nothrow_constructible_v<T, Args...>`. -/
  isNothrowConstructible : Ty → List Ty → Bool
  /-- `is_assignable_v<T&, U>` (the first argument is `T`, the lvalue
  reference is implied). -/
  isAssignableLRef : Ty → Ty → Bool
  /-- `is_nothrow_assignable_v<T&, U>`. -/
  isNothrowAssignableLRef : Ty → Ty → Bool
  /-- `is_void_v<T>`. -/
  isVoid : Ty → Bool
  /-- `remove_cvref_t<T>` ([meta.trans.other]). -/
  removeCvref : Ty → Ty
  /-- `remove_const_t<T>` ([meta.trans.cv]). -/
  removeConst : Ty → Ty
  /-- `decay_t<T>` ([meta.trans.other]). -/
  decay : Ty → Ty
  /-- `T&` ([meta.trans.ref], `add_lvalue_reference_t`). -/
  lref : Ty → Ty
  /-- `const T&`. -/
  constLRef : Ty → Ty
  /-- `initializer_list<U>&` for a given `U` ([initializer.list.syn]). -/
  initListLRef : Ty → Ty
  /-- `T` is a specialization of `in_place_type_t` ([utility.inplace]). -/
  isInPlaceTypeSpec : Ty → Bool
  /-- `T` is a specialization of `in_place_index_t` ([utility.inplace]). -/
  isInPlaceIndexSpec : Ty → Bool
  /-- `T` is `in_place_t` ([utility.inplace]). -/
  isInPlaceT : Ty → Bool

/-- The properties the draft's *Constraints*, *Mandates* and *Remarks*
elements attach to one declared function ([structure.specifications]/3). -/
structure DeclProps where
  /-- *Constraints*: when `false` the function does not participate in
  overload resolution. -/
  participates : Bool := true
  /-- *Mandates*: when `false` a program that uses the function is
  ill-formed. -/
  mandates : Bool := true
  /-- "defined as deleted" *Remarks*. -/
  deleted : Bool := false
  /-- "is trivial" *Remarks*. -/
  trivial : Bool := false
  /-- Value of the exception specification. -/
  noexcept : Bool := false
  /-- Whether the function is `explicit`. -/
  explicit : Bool := false
  /-- Whether the function is `constexpr`. -/
  constexpr : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- [structure.specifications]/3 (*Mandates*), [dcl.fct.def.delete]/2: the
status of a program that selects a function with the given properties. -/
def DeclProps.useConformance (d : DeclProps) : Conformance :=
  if d.mandates && !d.deleted then .wellFormed else .illFormed

/-- The result of a three-way comparison ([cmp.categories]): the values of
`strong_ordering` (`less`, `equivalent`/`equal`, `greater`) together with
`partial_ordering::unordered`. -/
inductive Cmp3 where
  | less | equivalent | greater | unordered
  deriving Repr, DecidableEq, Inhabited

/-- `a <=> b` for `size_t` values ([expr.spaceship]), as used on
`index()`. -/
def Cmp3.compareNat (a b : Nat) : Cmp3 :=
  if a < b then .less else if a = b then .equivalent else .greater

/-- The exception classes this unit throws or derives from: `exception`
([exception]), `bad_cast` ([bad.cast]), and the classes declared in
[variant.bad.access], [any.bad.any.cast], [expected.bad],
[expected.bad.void]. -/
inductive LibException where
  | exception
  | badCast
  | badVariantAccess
  | badAnyCast
  | badExpectedAccessVoid
  /-- `bad_expected_access<E>` for a non-void `E`. -/
  | badExpectedAccess
  deriving Repr, DecidableEq, Inhabited

/-- Direct public base class, from the class definitions in
[variant.bad.access], [any.bad.any.cast], [expected.bad],
[expected.bad.void] (and [bad.cast] for `bad_cast`). -/
def LibException.base : LibException → Option LibException
  | .exception => none
  | .badCast => some .exception
  | .badVariantAccess => some .exception
  | .badAnyCast => some .badCast
  | .badExpectedAccessVoid => some .exception
  | .badExpectedAccess => some .badExpectedAccessVoid

/-- Whether a handler for `b` catches an exception of class `d`
([except.handle]/3: same class or unambiguous public base). The hierarchy
has depth at most 2 below `exception`. -/
def LibException.caughtBy (d b : LibException) : Bool :=
  d == b || d.base == some b || (d.base.bind LibException.base) == some b

#guard LibException.badVariantAccess.caughtBy .exception
#guard LibException.badAnyCast.caughtBy .badCast
#guard LibException.badAnyCast.caughtBy .exception
#guard LibException.badExpectedAccess.caughtBy .badExpectedAccessVoid
#guard LibException.badExpectedAccess.caughtBy .exception
#guard !LibException.badVariantAccess.caughtBy .badCast

/-- Every exception class of this unit is caught by a handler for
`std::exception`. -/
theorem LibException.caughtBy_exception (d : LibException) : d.caughtBy .exception = true := by
  cases d <;> decide

/-- A null-terminated byte string ([defns.ntbs]): the code units before the
terminating null; none of them is null. -/
structure Ntbs where
  units : List Nat
  noNull : ∀ u ∈ units, u ≠ 0

/-- An implementation-defined `what()` result for a `constexpr` `what`
([variant.bad.access]/2, [expected.bad]/5, [expected.bad.void]/1): an
implementation-defined NTBS which, during constant evaluation, is encoded
with the ordinary literal encoding ([lex.ccon], [lex.charset]); that
encoding is a parameter. -/
structure ConstexprWhat (ordinaryEncode : String → Option (List Nat)) where
  /-- The NTBS returned outside constant evaluation. -/
  runtime : Ntbs
  /-- The NTBS returned during constant evaluation. -/
  constantEvaluated : Ntbs
  /-- It is the ordinary-literal encoding of some character sequence. -/
  encoded : ∃ s, ordinaryEncode s = some constantEvaluated.units

/-- The reference kind of a reference type or of an implicit object
parameter's ref-qualifier ([dcl.ref]): lvalue reference `&` or rvalue
reference `&&`. Used by [variant.visit], [expected.un.obs], [expected.bad]. -/
inductive RefKind where
  | lvalue | rvalue
  deriving Repr, DecidableEq, Inhabited

/-- Result of an operation that may exit via an exception while leaving
observable state behind: the post-state and, if it threw, the exception. -/
abbrev Effect (ε σ : Type) := σ × Option ε

end CppStd.Utilities.Part04
