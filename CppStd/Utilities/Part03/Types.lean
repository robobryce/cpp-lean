import CppStd.Core

/-!
# [optional] Optional objects — types, traits and declarations

Vocabulary shared by the formalization of [optional] (draft
`source/utilities.tex`, lines 3481–5975): the type-level environment the
subclause depends on ([meta], [concepts], [utility]), the notion of a *valid
contained type*, the synopsis of header `<optional>`, and the shape of a
declaration-level specification (`Decl`).
-/

namespace CppStd.Utilities.Part03

open CppStd

/-! ## Type identity (needed for `is_same_v`) -/

mutual
/-- [meta.rel] `is_same`: structural identity of possibly cv-qualified types
(Core does not provide decidable equality on `QualType`). -/
def sameQual : QualType → QualType → Bool
  | .mk c t, .mk c' t' => c == c' && sameType t t'
/-- [meta.rel] `is_same` on unqualified types. -/
def sameType : CppType → CppType → Bool
  | .fundamental a, .fundamental b => a == b
  | .pointer a, .pointer b => sameQual a b
  | .reference k a, .reference k' b => k == k' && sameQual a b
  | .array a n, .array b m => sameQual a b && n == m
  | .function r ps v c rq ne, .function r' ps' v' c' rq' ne' =>
      sameQual r r' && sameQuals ps ps' && v == v' && c == c' && rq == rq' && ne == ne'
  | .class_ a, .class_ b => a == b
  | .enum a, .enum b => a == b
  | .memberPointer c m, .memberPointer c' m' => c == c' && sameQual m m'
  | _, _ => false
/-- [meta.rel] `is_same` lifted to type lists. -/
def sameQuals : List QualType → List QualType → Bool
  | [], [] => true
  | a :: as, b :: bs => sameQual a b && sameQuals as bs
  | _, _ => false
end

/-! ## Type transformations ([meta.trans], [dcl.ref]) -/

/-- [meta.trans.ref] `remove_reference_t`. -/
def removeRef (T : QualType) : QualType :=
  match T.ty with
  | .reference _ r => r
  | _ => T

/-- [meta.trans.ref] `add_lvalue_reference_t` / the type `T&` with reference
collapsing ([dcl.ref]/6). -/
def lref (T : QualType) : QualType :=
  .unqual (.reference .lvalue (removeRef T))

/-- [meta.trans.ref] `add_rvalue_reference_t` / the type `T&&` with reference
collapsing ([dcl.ref]/6): an lvalue reference stays an lvalue reference. -/
def rref (T : QualType) : QualType :=
  match T.ty with
  | .reference _ _ => T
  | _ => .unqual (.reference .rvalue T)

/-- [meta.trans.cv] `remove_cv_t`. -/
def removeCV (T : QualType) : QualType := T.removeCV

/-- [meta.trans.cv] `remove_const_t`. -/
def removeConst (T : QualType) : QualType := .mk { T.cv with const := false } T.ty

/-- [meta.trans.cv] `add_const_t` / the type `const T`: no effect on
reference and function types. -/
def addConst (T : QualType) : QualType :=
  if T.ty.isReference || T.ty.isFunction then T else T.addCV .c

/-- [meta.trans.other] `remove_cvref_t`. -/
def removeCVRef (T : QualType) : QualType := (removeRef T).removeCV

/-- [meta.unary.cat] `is_lvalue_reference_v`. -/
def isLvalueRef (T : QualType) : Bool :=
  match T.ty with
  | .reference .lvalue _ => true
  | _ => false

/-- "`T` is *cv* `bool`" as used in [optional.ctor]/23, /28, /33. -/
def isCvBool (T : QualType) : Bool :=
  match T.ty with
  | .fundamental .bool => true
  | _ => false

/-- "`T` is an object type other than an array of unknown bound"
([optional.optional.ref.general] synopsis, [optional.ref.iterators]/3, /5). -/
def isObjectNotUnboundedArray (T : QualType) : Bool :=
  T.ty.isObjectType && (match T.ty with | .array _ none => false | _ => true)

/-- "`T` is a non-array object type" ([optional.ref.observe]/7). -/
def isNonArrayObject (T : QualType) : Bool := T.ty.isObjectType && !T.ty.isArray

example : sameQual (lref (lref (.unqual (.fundamental .int))))
    (lref (.unqual (.fundamental .int))) = true := by decide
example : sameQual (rref (lref (.unqual (.fundamental .int))))
    (lref (.unqual (.fundamental .int))) = true := by decide
example : sameQual (removeCVRef (lref (.mk .c (.fundamental .int))))
    (.unqual (.fundamental .int)) = true := by decide
example : sameQual (addConst (lref (.unqual (.fundamental .int))))
    (lref (.unqual (.fundamental .int))) = true := by decide

/-! ## The type-level environment -/

/-- The six comparison operators used in [optional.relops] and
[optional.comp.with.t]. -/
inductive RelOp where
  | eq | ne | lt | gt | le | ge
  deriving Repr, DecidableEq, Inhabited

/-- Everything [optional] takes from other clauses about the types of a
program: the identity of the library classes involved and the values of the
type traits and concepts it mentions. Each field names the owning subclause;
[optional] only *uses* these, so they are parameters here. -/
structure Env where
  /-- The class `optional<T>` ([optional.optional], [optional.optional.ref]). -/
  optionalId : QualType → EntityId
  /-- If the class is a specialization of `optional`, its template argument. -/
  optionalArg : EntityId → Option QualType
  /-- `optionalArg` inverts `optionalId`: distinct arguments give distinct
  specializations ([temp.type]). -/
  optionalArg_id : ∀ T, ∃ T', optionalArg (optionalId T) = some T' ∧ sameQual T' T = true
  /-- `in_place_t` ([utility.inplace]). -/
  inPlaceId : EntityId
  /-- `nullopt_t` ([optional.nullopt]). -/
  nulloptId : EntityId
  /-- `bad_optional_access` ([optional.bad.access]). -/
  badOptionalAccessId : EntityId
  /-- `exception` ([exception]). -/
  exceptionId : EntityId
  /-- `in_place_t` and `nullopt_t` are distinct, and neither is a
  specialization of `optional`. -/
  tags_distinct : inPlaceId ≠ nulloptId
  inPlace_not_optional : optionalArg inPlaceId = none
  nullopt_not_optional : optionalArg nulloptId = none
  /-- `initializer_list<U>` ([initializer.list.syn]). -/
  initializerListId : QualType → EntityId
  /-- Complete type ([basic.types.general]/6). -/
  isComplete : QualType → Bool
  /-- `is_constructible_v<T, Args...>` ([meta.unary.prop]). -/
  isConstructible : QualType → List QualType → Bool
  /-- `is_nothrow_constructible_v<T, Args...>` ([meta.unary.prop]). -/
  isNothrowConstructible : QualType → List QualType → Bool
  /-- `is_trivially_constructible_v<T, Args...>` ([meta.unary.prop]). -/
  isTriviallyConstructible : QualType → List QualType → Bool
  /-- `is_convertible_v<From, To>` ([meta.rel]). -/
  isConvertible : QualType → QualType → Bool
  /-- `is_assignable_v<T, U>` ([meta.unary.prop]). -/
  isAssignable : QualType → QualType → Bool
  /-- `is_nothrow_assignable_v<T, U>` ([meta.unary.prop]). -/
  isNothrowAssignable : QualType → QualType → Bool
  /-- `is_trivially_assignable_v<T, U>` ([meta.unary.prop]). -/
  isTriviallyAssignable : QualType → QualType → Bool
  /-- `is_trivially_destructible_v<T>` ([meta.unary.prop]). -/
  isTriviallyDestructible : QualType → Bool
  /-- `is_swappable_v<T>` ([meta.unary.prop]). -/
  isSwappable : QualType → Bool
  /-- `is_nothrow_swappable_v<T>` ([meta.unary.prop]). -/
  isNothrowSwappable : QualType → Bool
  /-- `reference_constructs_from_temporary_v<T, U>` ([meta.unary.prop]). -/
  refConstructsFromTemporary : QualType → QualType → Bool
  /-- *Cpp17Destructible* (Table [tab:cpp17.destructible]). -/
  meetsDestructible : QualType → Bool
  /-- *Cpp17Swappable* ([swappable.requirements]). -/
  meetsSwappable : QualType → Bool
  /-- Structural type ([temp.param]). -/
  isStructural : QualType → Bool
  /-- `decay_t<T>` ([meta.trans.other]). -/
  decay : QualType → QualType
  /-- `invoke_result_t<F, Args...>` ([meta.trans.other]); `none` when the
  member `type` is absent. -/
  invokeResult : QualType → List QualType → Option QualType
  /-- `F` models `invocable<Args...>` ([concept.invocable]). -/
  modelsInvocable : QualType → List QualType → Bool
  /-- `T` models `copy_constructible` ([concept.copyconstructible]). -/
  modelsCopyConstructible : QualType → Bool
  /-- `T` models `move_constructible` ([concept.moveconstructible]). -/
  modelsMoveConstructible : QualType → Bool
  /-- `U` models `three_way_comparable_with<T>` ([cmp.concept]); arguments
  are `(T, U)`. -/
  threeWayComparableWith : QualType → QualType → Bool
  /-- `compare_three_way_result_t<T, U>` ([cmp.result]). -/
  compareThreeWayResult : QualType → QualType → Option QualType
  /-- The constructor of `T` selected for direct-non-list-initialization from
  arguments of the given types is a constexpr constructor
  ([dcl.constexpr]). -/
  ctorIsConstexpr : QualType → List QualType → Bool
  /-- The declaration `U u(e);` is well-formed for an expression `e` of the
  given type ([dcl.init.general]); used by `transform`. -/
  declInitWellFormed : QualType → QualType → Bool
  /-- The expression `a op b`, for `const` lvalues `a` and `b` of the given
  types, is well-formed and its result is convertible to `bool`
  ([expr.rel], [expr.eq], [over.match.oper]). -/
  relExprBool : RelOp → QualType → QualType → Bool
  /-- The expression `a op b` above is a core constant expression
  ([expr.const]). -/
  relExprConstant : RelOp → QualType → QualType → Bool
  /-- `a <=> b` is a core constant expression ([expr.const]). -/
  spaceshipConstant : QualType → QualType → Bool
  /-- `hash<T>` is enabled ([unord.hash]). -/
  hashEnabled : QualType → Bool
  /-- The unambiguous public base classes (transitively) of a class type
  ([class.derived]); the classes a `const T&` can bind to as `const B&`. -/
  publicBases : QualType → List EntityId

namespace Env
variable (E : Env)

/-- The type `optional<T>`. -/
def optionalOf (T : QualType) : QualType := .unqual (.class_ (E.optionalId T))

/-- The type `in_place_t` ([utility.inplace]). -/
def inPlaceT : QualType := .unqual (.class_ E.inPlaceId)

/-- The type `nullopt_t` ([optional.nullopt]). -/
def nulloptT : QualType := .unqual (.class_ E.nulloptId)

/-- The type `initializer_list<U>&`. -/
def initListRef (U : QualType) : QualType := lref (.unqual (.class_ (E.initializerListId U)))

/-- "`X` is a specialization of `optional`" (X cv-unqualified). -/
def isOptionalSpec (X : QualType) : Bool :=
  X.cv == CV.none &&
  match X.ty with
  | .class_ id => (E.optionalArg id).isSome
  | _ => false

/-- `is_same_v<X, in_place_t>`. -/
def isInPlaceT (X : QualType) : Bool := sameQual X E.inPlaceT

/-- `is_same_v<X, nullopt_t>`. -/
def isNulloptT (X : QualType) : Bool := sameQual X E.nulloptT

/-- `is_copy_constructible_v<T>` ([meta.unary.prop]):
`is_constructible_v<T, const T&>`. -/
def isCopyConstructible (T : QualType) : Bool := E.isConstructible T [lref (addConst T)]
/-- `is_move_constructible_v<T>`: `is_constructible_v<T, T&&>`. -/
def isMoveConstructible (T : QualType) : Bool := E.isConstructible T [rref T]
/-- `is_nothrow_move_constructible_v<T>`. -/
def isNothrowMoveConstructible (T : QualType) : Bool := E.isNothrowConstructible T [rref T]
/-- `is_trivially_copy_constructible_v<T>`. -/
def isTriviallyCopyConstructible (T : QualType) : Bool :=
  E.isTriviallyConstructible T [lref (addConst T)]
/-- `is_trivially_move_constructible_v<T>`. -/
def isTriviallyMoveConstructible (T : QualType) : Bool :=
  E.isTriviallyConstructible T [rref T]
/-- `is_copy_assignable_v<T>`: `is_assignable_v<T&, const T&>`. -/
def isCopyAssignable (T : QualType) : Bool := E.isAssignable (lref T) (lref (addConst T))
/-- `is_move_assignable_v<T>`: `is_assignable_v<T&, T&&>`. -/
def isMoveAssignable (T : QualType) : Bool := E.isAssignable (lref T) (rref T)
/-- `is_nothrow_move_assignable_v<T>`. -/
def isNothrowMoveAssignable (T : QualType) : Bool := E.isNothrowAssignable (lref T) (rref T)
/-- `is_trivially_copy_assignable_v<T>`. -/
def isTriviallyCopyAssignable (T : QualType) : Bool :=
  E.isTriviallyAssignable (lref T) (lref (addConst T))
/-- `is_trivially_move_assignable_v<T>`. -/
def isTriviallyMoveAssignable (T : QualType) : Bool :=
  E.isTriviallyAssignable (lref T) (rref T)

/-- [optional.syn]: the exposition-only concept *is-derived-from-optional*:
`requires(const T& t) { []<class U>(const optional<U>&){ }(t); }` — `T` is,
or is publicly and unambiguously derived from, a specialization of
`optional`. -/
def isDerivedFromOptional (T : QualType) : Bool :=
  E.isOptionalSpec (removeCVRef T) ||
  (E.publicBases (removeCVRef T)).any (fun b => (E.optionalArg b).isSome)

/-- [optional.optional.general]/2: `X` is a *valid contained type* for
`optional` if `X` is an lvalue reference type or a complete non-array object
type, and `remove_cvref_t<X>` is a type other than `in_place_t` or
`nullopt_t`. -/
def validContainedType (X : QualType) : Bool :=
  (isLvalueRef X || (E.isComplete X && X.ty.isObjectType && !X.ty.isArray)) &&
  !(E.isInPlaceT (removeCVRef X) || E.isNulloptT (removeCVRef X))

/-- [optional.optional.general]/2: instantiating `optional<T>` with a `T`
that is not a valid contained type makes the program ill-formed. -/
def instantiate (T : QualType) : Conformance :=
  if E.validContainedType T then .wellFormed else .illFormed

/-- [optional.optional.general]/2: "If `T` is an object type, `T` shall meet
the *Cpp17Destructible* requirements". -/
def containedTypeRequirement (T : QualType) : Prop :=
  T.ty.isObjectType = true → E.meetsDestructible T = true

/-- [optional.optional.general]/2: the requirement is decidable given `Env`. -/
instance (T : QualType) : Decidable (E.containedTypeRequirement T) := by
  unfold containedTypeRequirement; infer_instance

/-- [optional.optional.general]/2 with [res.on.functions]: violating the
*Cpp17Destructible* requirement on `T` is undefined behavior. -/
def instantiationBehavior (T : QualType) : BehaviorClass :=
  if E.containedTypeRequirement T then .defined else .undefined

/-- [optional.optional.general]/3, [optional.optional.ref.general]/3:
`optional<T>` is designated a structural type if `T` is a structural type;
every `optional<T&>` is. -/
def optionalIsStructural (T : QualType) : Bool := isLvalueRef T || E.isStructural T

/-- [optional.optional.ref.general]/2: each `optional<T&>` is a trivially
copyable class; for object `T` the triviality of the special members is that
of [optional.ctor]/7,12, [optional.dtor]/2, [optional.assign]/7,13. -/
def optionalIsTriviallyCopyable (T : QualType) : Bool :=
  isLvalueRef T ||
  (E.isTriviallyCopyConstructible T && E.isTriviallyMoveConstructible T &&
   E.isTriviallyCopyAssignable T && E.isTriviallyMoveAssignable T &&
   E.isTriviallyDestructible T)

/-- [optional.ctor]/1: the exposition-only variable template
*converts-from-any-cvref*`<T, W>`. -/
def convertsFromAnyCvref (T W : QualType) : Bool :=
  E.isConstructible T [lref W] || E.isConvertible (lref W) T ||
  E.isConstructible T [W] || E.isConvertible W T ||
  E.isConstructible T [lref (addConst W)] || E.isConvertible (lref (addConst W)) T ||
  E.isConstructible T [addConst W] || E.isConvertible (addConst W) T

/-- Two type arguments giving the same specialization of `optional` are the
same type: `optional` is injective on its argument ([temp.type]). -/
theorem optionalId_injective {T U : QualType} (h : E.optionalId T = E.optionalId U) :
    ∃ V, sameQual V T = true ∧ sameQual V U = true := by
  obtain ⟨T', hT, hT'⟩ := E.optionalArg_id T
  obtain ⟨U', hU, hU'⟩ := E.optionalArg_id U
  rw [h, hU] at hT
  have hEq : U' = T' := Option.some.inj hT
  exact ⟨T', hT', hEq ▸ hU'⟩

/-- `optional<T>` is a specialization of `optional`. -/
theorem isOptionalSpec_optionalOf (T : QualType) : E.isOptionalSpec (E.optionalOf T) = true := by
  obtain ⟨T', hT, _⟩ := E.optionalArg_id T
  simp [isOptionalSpec, optionalOf, QualType.unqual, QualType.cv, QualType.ty, hT, CV.none]

/-- `in_place_t` is not a specialization of `optional`. -/
theorem not_isOptionalSpec_inPlaceT : E.isOptionalSpec E.inPlaceT = false := by
  simp [isOptionalSpec, inPlaceT, QualType.unqual, QualType.cv, QualType.ty, CV.none,
    E.inPlace_not_optional]

/-- [optional.optional.general]/2: an array type is never a valid contained
type. -/
theorem not_valid_array (el : QualType) (n : Option Nat) (c : CV) :
    E.validContainedType (.mk c (.array el n)) = false := by
  simp [validContainedType, isLvalueRef, QualType.ty, CppType.isArray]

/-- [optional.optional.general]/2: an lvalue reference type is a valid
contained type unless it refers to `in_place_t` or `nullopt_t`. -/
theorem valid_lref (T : QualType)
    (h1 : E.isInPlaceT T.removeCV = false) (h2 : E.isNulloptT T.removeCV = false) :
    E.validContainedType (.unqual (.reference .lvalue T)) = true := by
  simp [validContainedType, isLvalueRef, QualType.ty, QualType.unqual, removeCVRef, removeRef,
    h1, h2]

end Env

/-! ## Declaration-level specifications -/

/-- The declaration-level elements of a library function specification
([structure.specifications]/3): *Constraints*, *Mandates*, and the
"see below" pieces a *Remarks* element fills in (deleted, `explicit(...)`,
`noexcept(...)`, triviality, constexpr-ness). -/
structure Decl where
  /-- *Constraints*: the function participates in overload resolution. -/
  participates : Bool := true
  /-- *Mandates*: if false, a program that calls it is ill-formed. -/
  mandates : Bool := true
  /-- The function is defined as deleted. -/
  deleted : Bool := false
  /-- The value of the *explicit-specifier* expression. -/
  explicit : Bool := false
  /-- The value of the exception specification. -/
  noexcept : Bool := false
  /-- The (special member) function is trivial. -/
  trivial : Bool := false
  /-- The function is a constexpr function. -/
  constexpr : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- Translation-time consequence of overload resolution selecting this
declaration: `none` if it is not a candidate ([temp.constr], *Constraints*);
ill-formed if it is deleted ([dcl.fct.def.delete]) or its *Mandates* fail. -/
def Decl.use (d : Decl) : Option Conformance :=
  if !d.participates then none
  else if d.deleted || !d.mandates then some .illFormed
  else some .wellFormed

/-- A constrained-out declaration is never selected. -/
theorem Decl.use_none_iff (d : Decl) : d.use = none ↔ d.participates = false := by
  unfold Decl.use; cases d.participates <;> simp <;> split <;> simp

/-- The cv- and ref-qualification of the implicit object parameter of a
member function ([dcl.fct]/6). -/
inductive ObjQual where
  /-- `&` (or unqualified non-const). -/
  | lref
  /-- `const &` (or unqualified const). -/
  | constLref
  /-- `&&`. -/
  | rref
  /-- `const &&`. -/
  | constRref
  deriving Repr, DecidableEq, Inhabited

/-- `decltype((val))` or `decltype(std::move(val))` — the type and value
category of the contained value as seen through `*this` with the given
qualification ([optional.observe], [optional.monadic]/1, /4, /7, /10). -/
def valExprType (T : QualType) : ObjQual → QualType
  | .lref => lref T
  | .constLref => lref (addConst T)
  | .rref => rref T
  | .constRref => rref (addConst T)

/-- The value category of `val` / `std::move(val)` for each qualification. -/
def valExprCategory : ObjQual → ValueCategory
  | .lref | .constLref => .lvalue
  | .rref | .constRref => .xvalue

/-! ## [optional.syn] Header `<optional>` synopsis -/

/-- `range_format` ([format.range.fmtkind]). -/
inductive RangeFormat where
  | disabled | map | set | sequence | string | debugString
  deriving Repr, DecidableEq

/-- [optional.syn]: `ranges::enable_view<optional<T>> = true`. `none` means
the header does not specialize the variable template for `X`. -/
def enableViewSpecialization (E : Env) (X : QualType) : Option Bool :=
  if E.isOptionalSpec X then some true else none

/-- [optional.syn]: `format_kind<optional<T>> = range_format::disabled`. -/
def formatKindSpecialization (E : Env) (X : QualType) : Option RangeFormat :=
  if E.isOptionalSpec X then some .disabled else none

/-- [optional.syn]: `ranges::enable_borrowed_range<optional<T&>> = true`. -/
def enableBorrowedRangeSpecialization (E : Env) (X : QualType) : Option Bool :=
  if X.cv == CV.none then
    match X.ty with
    | .class_ id =>
      match E.optionalArg id with
      | some T => if isLvalueRef T then some true else none
      | none => none
    | _ => none
  else none

/-- Kinds of operand of the non-member comparison operators of
[optional.syn]. -/
inductive Operand where
  /-- `const optional<T>&`. -/
  | optional
  /-- `nullopt_t`. -/
  | nullopt
  /-- `const U&` for a non-optional `U`. -/
  | value
  deriving Repr, DecidableEq

/-- Comparison operator names of [optional.syn]. -/
inductive CmpName where
  | rel (op : RelOp)
  | spaceship
  deriving Repr, DecidableEq

/-- A non-member comparison operator declared in [optional.syn]. -/
structure CmpDecl where
  name : CmpName
  lhs : Operand
  rhs : Operand
  /-- Declared `noexcept`. -/
  noexcept : Bool
  deriving Repr, DecidableEq

/-- [optional.syn]: the comparison operators declared by `<optional>`, in
synopsis order ([optional.relops], [optional.nullops],
[optional.comp.with.t]). -/
def synopsisComparisons : List CmpDecl :=
  [ ⟨.rel .eq, .optional, .optional, false⟩, ⟨.rel .ne, .optional, .optional, false⟩,
    ⟨.rel .lt, .optional, .optional, false⟩, ⟨.rel .gt, .optional, .optional, false⟩,
    ⟨.rel .le, .optional, .optional, false⟩, ⟨.rel .ge, .optional, .optional, false⟩,
    ⟨.spaceship, .optional, .optional, false⟩,
    ⟨.rel .eq, .optional, .nullopt, true⟩, ⟨.spaceship, .optional, .nullopt, true⟩,
    ⟨.rel .eq, .optional, .value, false⟩, ⟨.rel .eq, .value, .optional, false⟩,
    ⟨.rel .ne, .optional, .value, false⟩, ⟨.rel .ne, .value, .optional, false⟩,
    ⟨.rel .lt, .optional, .value, false⟩, ⟨.rel .lt, .value, .optional, false⟩,
    ⟨.rel .gt, .optional, .value, false⟩, ⟨.rel .gt, .value, .optional, false⟩,
    ⟨.rel .le, .optional, .value, false⟩, ⟨.rel .le, .value, .optional, false⟩,
    ⟨.rel .ge, .optional, .value, false⟩, ⟨.rel .ge, .value, .optional, false⟩,
    ⟨.spaceship, .optional, .value, false⟩ ]

#guard synopsisComparisons.length = 22
-- Every relational operator is declared for optional/optional and for both
-- mixed orders with a value; only `==` and `<=>` are declared with `nullopt`.
#guard [RelOp.eq, .ne, .lt, .gt, .le, .ge].all fun op =>
  synopsisComparisons.contains ⟨.rel op, .optional, .optional, false⟩ &&
  synopsisComparisons.contains ⟨.rel op, .optional, .value, false⟩ &&
  synopsisComparisons.contains ⟨.rel op, .value, .optional, false⟩
#guard (synopsisComparisons.filter (·.rhs == .nullopt)).map (·.name) = [.rel .eq, .spaceship]
#guard (synopsisComparisons.filter (·.noexcept)).all (·.rhs == .nullopt)

/-- Freestanding status of an entity ([freestanding.item]). -/
inductive Freestanding where
  /-- Declared and defined in a freestanding implementation. -/
  | freestanding
  /-- "freestanding-deleted": may be defined as deleted. -/
  | freestandingDeleted
  /-- Not required in a freestanding implementation. -/
  | hosted
  deriving Repr, DecidableEq

/-- Names of the members of `optional<T>` and `optional<T&>`
([optional.optional.general], [optional.optional.ref.general]). -/
inductive Member where
  | ctor | dtor | assign | emplace | swap | begin_ | end_
  | arrow | star | boolConv | hasValue | value | valueOr
  | andThen | transform | orElse | reset
  deriving Repr, DecidableEq

/-- How a "see below"/literal specifier is given in a class synopsis. -/
inductive Spec where
  | no | yes | seeBelow
  deriving Repr, DecidableEq

/-- One member declaration of a class synopsis. -/
structure MemberDecl where
  name : Member
  /-- Number of overloads declared with this shape (differing only in
  parameter types). -/
  overloads : Nat
  /-- Qualification of the implicit object parameter; `none` for
  constructors and the destructor. -/
  quals : List ObjQual
  noexcept : Spec
  explicit : Spec := .no
  freestanding : Freestanding := .freestanding
  deriving Repr, DecidableEq

/-- [optional.optional.general]: the member declarations of the primary
template `optional<T>`, grouped as in the synopsis. -/
def primarySynopsis : List MemberDecl :=
  [ -- [optional.ctor]
    { name := .ctor, overloads := 2, quals := [], noexcept := .yes },            -- (), (nullopt_t)
    { name := .ctor, overloads := 1, quals := [], noexcept := .no },             -- (const optional&)
    { name := .ctor, overloads := 1, quals := [], noexcept := .seeBelow },       -- (optional&&)
    { name := .ctor, overloads := 2, quals := [], noexcept := .no, explicit := .yes },      -- in_place
    { name := .ctor, overloads := 3, quals := [], noexcept := .no, explicit := .seeBelow }, -- U&&, optional<U>
    -- [optional.dtor]
    { name := .dtor, overloads := 1, quals := [], noexcept := .no },
    -- [optional.assign]
    { name := .assign, overloads := 1, quals := [.lref], noexcept := .yes },     -- nullopt_t
    { name := .assign, overloads := 1, quals := [.lref], noexcept := .no },      -- const optional&
    { name := .assign, overloads := 1, quals := [.lref], noexcept := .seeBelow },-- optional&&
    { name := .assign, overloads := 3, quals := [.lref], noexcept := .no },      -- U&&, optional<U>
    { name := .emplace, overloads := 2, quals := [.lref], noexcept := .no },
    -- [optional.swap]
    { name := .swap, overloads := 1, quals := [.lref], noexcept := .seeBelow },
    -- [optional.iterators]
    { name := .begin_, overloads := 1, quals := [.lref, .constLref], noexcept := .yes },
    { name := .end_, overloads := 1, quals := [.lref, .constLref], noexcept := .yes },
    -- [optional.observe]
    { name := .arrow, overloads := 1, quals := [.constLref, .lref], noexcept := .yes },
    { name := .star, overloads := 1, quals := [.constLref, .lref, .rref, .constRref],
      noexcept := .yes },
    { name := .boolConv, overloads := 1, quals := [.constLref], noexcept := .yes,
      explicit := .yes },
    { name := .hasValue, overloads := 1, quals := [.constLref], noexcept := .yes },
    { name := .value, overloads := 1, quals := [.constLref, .lref, .rref, .constRref],
      noexcept := .no, freestanding := .freestandingDeleted },
    { name := .valueOr, overloads := 1, quals := [.constLref, .rref], noexcept := .no },
    -- [optional.monadic]
    { name := .andThen, overloads := 1, quals := [.lref, .rref, .constLref, .constRref],
      noexcept := .no },
    { name := .transform, overloads := 1, quals := [.lref, .rref, .constLref, .constRref],
      noexcept := .no },
    { name := .orElse, overloads := 1, quals := [.rref, .constLref], noexcept := .no },
    -- [optional.mod]
    { name := .reset, overloads := 1, quals := [.lref], noexcept := .yes } ]

/-- [optional.optional.ref.general]: the member declarations of the partial
specialization `optional<T&>`. -/
def refSynopsis : List MemberDecl :=
  [ -- [optional.ref.ctor]
    { name := .ctor, overloads := 3, quals := [], noexcept := .yes },   -- (), (nullopt_t), copy
    { name := .ctor, overloads := 1, quals := [], noexcept := .no, explicit := .yes },  -- in_place
    { name := .ctor, overloads := 5, quals := [], noexcept := .seeBelow, explicit := .seeBelow },
    { name := .dtor, overloads := 1, quals := [], noexcept := .no },
    -- [optional.ref.assign]
    { name := .assign, overloads := 2, quals := [.lref], noexcept := .yes },
    { name := .emplace, overloads := 1, quals := [.lref], noexcept := .seeBelow },
    -- [optional.ref.swap]
    { name := .swap, overloads := 1, quals := [.lref], noexcept := .yes },
    -- [optional.ref.iterators]
    { name := .begin_, overloads := 1, quals := [.constLref], noexcept := .yes },
    { name := .end_, overloads := 1, quals := [.constLref], noexcept := .yes },
    -- [optional.ref.observe]
    { name := .arrow, overloads := 1, quals := [.constLref], noexcept := .yes },
    { name := .star, overloads := 1, quals := [.constLref], noexcept := .yes },
    { name := .boolConv, overloads := 1, quals := [.constLref], noexcept := .yes,
      explicit := .yes },
    { name := .hasValue, overloads := 1, quals := [.constLref], noexcept := .yes },
    { name := .value, overloads := 1, quals := [.constLref], noexcept := .no,
      freestanding := .freestandingDeleted },
    { name := .valueOr, overloads := 1, quals := [.constLref], noexcept := .no },
    -- [optional.ref.monadic]
    { name := .andThen, overloads := 1, quals := [.constLref], noexcept := .no },
    { name := .transform, overloads := 1, quals := [.constLref], noexcept := .no },
    { name := .orElse, overloads := 1, quals := [.constLref], noexcept := .no },
    -- [optional.ref.mod]
    { name := .reset, overloads := 1, quals := [.lref], noexcept := .yes } ]

/-- Number of member function declarations a synopsis stands for. -/
def declCount (s : List MemberDecl) : Nat :=
  (s.map fun d => d.overloads * max 1 d.quals.length).foldl (· + ·) 0

-- 9 constructors, destructor, 6 `operator=`, 2 `emplace`, `swap`, 4 iterator
-- functions, 14 observers, 10 monadic operations, `reset`.
#guard declCount primarySynopsis = 48
-- 9 constructors, destructor, 2 `operator=`, `emplace`, `swap`, `begin`,
-- `end`, 6 observers, 3 monadic operations, `reset`.
#guard declCount refSynopsis = 26
-- Only `value` is freestanding-deleted, in both class templates.
#guard (primarySynopsis ++ refSynopsis).all fun d =>
  (d.freestanding == .freestandingDeleted) == (d.name == .value)
-- Every observer of `optional<T&>` is a const member function: the
-- reference is shallow-const.
#guard refSynopsis.all fun d =>
  !(d.name ∈ [Member.arrow, .star, .value, .valueOr, .andThen, .transform, .orElse]) ||
    d.quals == [.constLref]

/-- [optional.optional.general]: the deduction guide `optional(T) ->
optional<T>`: the specialization deduced from an initializer whose decayed
type ([temp.deduct.call]: by-value parameter) is `T`. -/
def deductionGuide (E : Env) (argType : QualType) : QualType :=
  E.optionalOf (E.decay argType)

end CppStd.Utilities.Part03
