import CppStd.Memory.Part02.Deleter

/-!
# [unique.ptr.single] — synopsis and translation-time specification

The member types, the class synopsis as data, and for every member its
*Constraints*, *Mandates*, type-level *Preconditions* and declaration
properties. The run-time *Effects*/*Postconditions*/*Returns* are in
`CppStd.Memory.Part02.Single`.
-/

namespace CppStd.Memory.Part02

/-- A specialization `unique_ptr<T, D>` ([unique.ptr.single.general],
[unique.ptr.runtime.general]), identified by its template arguments. When
`T` is an array of unknown bound `X[]` this is the partial specialization
`unique_ptr<X[], D>` of [unique.ptr.runtime]. -/
structure Inst where
  T : QualType
  D : QualType

namespace Inst

/-- The specialization is `unique_ptr<T[], D>` ([unique.ptr.runtime.general]).
Arrays of known bound use the primary template. -/
def isArraySpec (i : Inst) : Bool := arrayForm i.T == .unknownBound

/-- `element_type` ([unique.ptr.single.general] synopsis:
`using element_type = T;`; for `unique_ptr<T[], D>`,
[unique.ptr.runtime.general], it is the array element type `T`). -/
def elementType (i : Inst) : QualType :=
  match i.T with
  | .mk c (.array e none) => e.addCV c
  | t => t

/-- `deleter_type` ([unique.ptr.single.general] synopsis:
`using deleter_type = D;`). -/
def deleterType (i : Inst) : QualType := i.D

/-- [unique.ptr.single.general]/4: "If the *qualified-id*
`remove_reference_t<D>::pointer` is valid and denotes a type, then
`unique_ptr<T, D>::pointer` shall be a synonym for
`remove_reference_t<D>::pointer`. Otherwise `unique_ptr<T, D>::pointer`
shall be a synonym for `element_type*`." -/
def pointer (env : TypeEnv) (i : Inst) : QualType :=
  match env.nestedPointer (removeReference i.D) with
  | some t => t
  | none => ptrTo i.elementType

/-- `unique_ptr<T>`: the specialization with the default template argument
`D = default_delete<T>` ([unique.ptr.single.general]/2,
[unique.ptr.dltr.general]/1). -/
def withDefaultDeleter (env : TypeEnv) (t : QualType) : Inst :=
  ⟨t, defaultDeleterFor env t⟩

/-- [unique.ptr.single.general]/1: "A program that instantiates the
definition of `unique_ptr<T, D>` is ill-formed if `T*` is an invalid
type." -/
def instantiationConformance (i : Inst) : Conformance :=
  if pointerTypeValid i.T then .wellFormed else .illFormed

/-- [unique.ptr.single.general]/2: the forms a client-supplied `D` may
take: "a function object type, lvalue reference to function, or lvalue
reference to function object type". -/
def deleterTypeFormOk (env : TypeEnv) (i : Inst) : Bool :=
  match i.D.ty with
  | .reference .lvalue r => r.ty.isFunction || env.isFunctionObjectType r
  | _ => env.isFunctionObjectType i.D

/-- [unique.ptr.single.general]/2–/4: the requirements on the template
arguments that the client shall satisfy (violation is undefined behavior
per [res.on.functions]):
* /2 `D` has one of the permitted forms and `d(ptr)` is valid for `d` of
  type `D` and `ptr` of type `pointer`;
* /3 if `D` is not a reference type it meets *Cpp17Destructible*;
* /4 `pointer` meets *Cpp17NullablePointer*.
That `d(ptr)` "has the effect of disposing of the pointer as appropriate
for that deleter" is the meaning given to `Sem.invoke`. -/
structure ClientRequirements (env : TypeEnv) (R : ReqEnv) (i : Inst) : Prop where
  form : i.deleterTypeFormOk env = true
  callValid : env.callValid i.D (i.pointer env) = true
  destructible : isRefType i.D = false → R.meets .destructible i.D
  nullablePointer : R.meets .nullablePointer (i.pointer env)

/-- [unique.ptr.general]/4, [unique.ptr.dltr.general]/2: "The template
parameter `T` of `unique_ptr` may be an incomplete type": whether
instantiating the class is well-formed does not depend on
`TypeEnv.isComplete`. -/
theorem instantiation_independent_of_completeness (i : Inst) :
    i.instantiationConformance = .wellFormed ↔ pointerTypeValid i.T = true := by
  unfold instantiationConformance
  cases pointerTypeValid i.T <;> simp

end Inst

/-! ## Synopsis as data -/

/-- The members declared in the synopses of [unique.ptr.single.general] and
[unique.ptr.runtime.general]. -/
inductive Member where
  | ctorDefault | ctorPtr | ctorPtrDeleterLvalue | ctorPtrDeleterRvalue
  | ctorMove | ctorNullptr | ctorConvert | ctorCopy
  | dtor
  | assignMove | assignConvert | assignNullptr | assignCopy
  | opStar | opArrow | opIndex | get | getDeleter | getDeleterConst | opBool
  | release | reset | resetNullptr | swap
  deriving Repr, DecidableEq

/-- The *noexcept-specifier* of a declaration in a synopsis ([except.spec]). -/
inductive NoexceptSpec where
  | yes
  | no
  /-- `noexcept(`*see below*`)`. -/
  | conditional
  deriving Repr, DecidableEq

/-- One member declaration of a class synopsis. -/
structure MemberDecl where
  member : Member
  isConstexpr : Bool
  isExplicit : Bool
  noexc : NoexceptSpec
  /-- Declared `= delete`. -/
  deleted : Bool
  /-- Declared as a member template. -/
  isTemplate : Bool
  deriving Repr, DecidableEq

namespace Single

/-- [unique.ptr.single.general]: the synopsis of the primary template
`unique_ptr<T, D>`, in declaration order. -/
def synopsis : List MemberDecl :=
  [ ⟨.ctorDefault, true, false, .yes, false, false⟩,
    ⟨.ctorPtr, true, true, .yes, false, false⟩,
    ⟨.ctorPtrDeleterLvalue, true, false, .yes, false, false⟩,
    ⟨.ctorPtrDeleterRvalue, true, false, .yes, false, false⟩,
    ⟨.ctorMove, true, false, .yes, false, false⟩,
    ⟨.ctorNullptr, true, false, .yes, false, false⟩,
    ⟨.ctorConvert, true, false, .yes, false, true⟩,
    ⟨.dtor, true, false, .yes, false, false⟩,
    ⟨.assignMove, true, false, .yes, false, false⟩,
    ⟨.assignConvert, true, false, .yes, false, true⟩,
    ⟨.assignNullptr, true, false, .yes, false, false⟩,
    ⟨.opStar, true, false, .conditional, false, false⟩,
    ⟨.opArrow, true, false, .yes, false, false⟩,
    ⟨.get, true, false, .yes, false, false⟩,
    ⟨.getDeleter, true, false, .yes, false, false⟩,
    ⟨.getDeleterConst, true, false, .yes, false, false⟩,
    ⟨.opBool, true, true, .yes, false, false⟩,
    ⟨.release, true, false, .yes, false, false⟩,
    ⟨.reset, true, false, .yes, false, false⟩,
    ⟨.swap, true, false, .yes, false, false⟩,
    ⟨.ctorCopy, false, false, .no, true, false⟩,
    ⟨.assignCopy, false, false, .no, true, false⟩ ]

/-- Look up a member in a synopsis. -/
def _root_.CppStd.Memory.Part02.MemberDecl.find? (syn : List MemberDecl) (m : Member) :
    Option MemberDecl :=
  List.find? (·.member == m) syn

/-- [unique.ptr.general]/4 and [unique.ptr.single.general] ("disable copy
from lvalue"): the copy operations are declared and deleted. -/
example : (MemberDecl.find? synopsis .ctorCopy).map (·.deleted) = some true ∧
    (MemberDecl.find? synopsis .assignCopy).map (·.deleted) = some true := by decide

/-! ## [unique.ptr.single.ctor] -/

/-- [unique.ptr.single.ctor]/1, /2:
`constexpr unique_ptr() noexcept; constexpr unique_ptr(nullptr_t) noexcept;`
*Constraints:* `is_pointer_v<deleter_type>` is `false` and
`is_default_constructible_v<deleter_type>` is `true`.
*Preconditions:* `D` meets *Cpp17DefaultConstructible*, and that
construction does not throw an exception. -/
def ctorDefault (env : TypeEnv) (R : ReqEnv) (i : Inst) : FnSpec where
  constraints := !isPointerV i.D && env.isDefaultConstructible i.D
  mandates := true
  expects := R.meets .defaultConstructible i.D ∧ ¬ R.mayThrow (.defaultConstruct i.D)
  isNoexcept := true
  isExplicit := false
  deleted := false

/-- [unique.ptr.single.ctor]/5, /6:
`constexpr explicit unique_ptr(type_identity_t<pointer> p) noexcept;`
with the same *Constraints* and *Preconditions* as the default
constructor. -/
def ctorPtr (env : TypeEnv) (R : ReqEnv) (i : Inst) : FnSpec :=
  { ctorDefault env R i with isExplicit := true }

/-- The two constructors of [unique.ptr.single.ctor]/9 taking a pointer and
a deleter. -/
inductive DeleterCtor where
  /-- `unique_ptr(type_identity_t<pointer> p, const D& d)`. -/
  | fromConstLvalue
  /-- `unique_ptr(type_identity_t<pointer> p, remove_reference_t<D>&& d)`. -/
  | fromRvalue
  deriving Repr, DecidableEq

/-- [unique.ptr.single.ctor]/9: the type of the parameter `d`
(`decltype(d)`): `const D&` for the first constructor (reference collapsing
applies when `D` is a reference type) and `remove_reference_t<D>&&` for the
second. -/
def deleterParamType (i : Inst) : DeleterCtor → QualType
  | .fromConstLvalue => addLvalueReference (addConst i.D)
  | .fromRvalue => rref (removeReference i.D)

/-- [unique.ptr.single.ctor]/9, /10, /13:
*Constraints:* `is_constructible_v<D, decltype(d)>` is `true`.
*Preconditions:* for the first constructor, if `D` is not a reference type,
`D` meets *Cpp17CopyConstructible* and such construction does not exit via
an exception; for the second, likewise with *Cpp17MoveConstructible*.
*Remarks:* if `D` is a reference type, the second constructor is defined as
deleted. -/
def ctorPtrDeleter (env : TypeEnv) (R : ReqEnv) (i : Inst) (c : DeleterCtor) : FnSpec where
  constraints := env.isConstructible i.D [deleterParamType i c]
  mandates := true
  expects :=
    isRefType i.D = false →
      match c with
      | .fromConstLvalue =>
          R.meets .copyConstructible i.D ∧ ¬ R.mayThrow (.construct i.D i.D .lvalue)
      | .fromRvalue =>
          R.meets .moveConstructible i.D ∧ ¬ R.mayThrow (.construct i.D i.D .xvalue)
  isNoexcept := true
  isExplicit := false
  deleted := c == .fromRvalue && isRefType i.D

/-- Whether a reference parameter of type `param` can bind directly to an
argument of type `arg` and value category `cat` when both refer to the same
type up to cv-qualification ([dcl.init.ref]/5): a non-const lvalue
reference binds only lvalues, a `const` lvalue reference binds anything, an
rvalue reference binds only rvalues; the referent must be at least as
cv-qualified. Used to resolve the two constructors of
[unique.ptr.single.ctor]/9 in the example of /14. -/
def canBind (param arg : QualType) (cat : ValueCategory) : Bool :=
  match param.ty with
  | .reference .lvalue r =>
      r.ty == arg.ty && decide (arg.cv ≤ r.cv) && (cat == .lvalue || r.cv == CV.c)
  | .reference .rvalue r =>
      r.ty == arg.ty && decide (arg.cv ≤ r.cv) && cat.isRvalue
  | _ => false

/-- Overload resolution between the two constructors of
[unique.ptr.single.ctor]/9 for a deleter argument of the given type and
value category: an rvalue prefers the rvalue-reference parameter
([over.ics.rank]/3.2.3). `none` when neither is viable. -/
def selectDeleterCtor (i : Inst) (arg : QualType) (cat : ValueCategory) : Option DeleterCtor :=
  if canBind (deleterParamType i .fromRvalue) arg cat then some .fromRvalue
  else if canBind (deleterParamType i .fromConstLvalue) arg cat then some .fromConstLvalue
  else none

/-- [unique.ptr.single.ctor]/13, /14: status of an initialization
`unique_ptr<T, D> p(ptr, d)` with a deleter argument of the given type and
value category: ill-formed if no constructor accepts the argument or the
selected one is deleted ([dcl.fct.def.delete]/2). -/
def deleterCtorCallConformance (i : Inst) (arg : QualType) (cat : ValueCategory) : Conformance :=
  match selectDeleterCtor i arg cat with
  | some .fromRvalue => if isRefType i.D then .illFormed else .wellFormed
  | some .fromConstLvalue => .wellFormed
  | none => .illFormed

/-- [unique.ptr.single.ctor]/15, /16:
`constexpr unique_ptr(unique_ptr&& u) noexcept;`
*Constraints:* `is_move_constructible_v<D>` is `true`.
*Preconditions:* if `D` is not a reference type, `D` meets
*Cpp17MoveConstructible*; construction of the deleter from an rvalue of
type `D` does not throw an exception. -/
def ctorMove (env : TypeEnv) (R : ReqEnv) (i : Inst) : FnSpec where
  constraints := env.isMoveConstructible i.D
  mandates := true
  expects := (isRefType i.D = false → R.meets .moveConstructible i.D) ∧
    ¬ R.mayThrow (.construct i.D i.D .xvalue)
  isNoexcept := true
  isExplicit := false
  deleted := false

/-- [unique.ptr.single.ctor]/19 third bullet (shared with
[unique.ptr.runtime.ctor]/6): "either `D` is a reference type and `E` is
the same type as `D`, or `D` is not a reference type and `E` is implicitly
convertible to `D`". -/
def deleterConvertible (env : TypeEnv) (e d : QualType) : Bool :=
  (isRefType d && e == d) || (!isRefType d && env.implicitlyConvertible e d)

/-- [unique.ptr.single.ctor]/20 (and, with `assign := true`,
[unique.ptr.single.asgn]/7): "If `E` is not a reference type, construction
[assignment] of the deleter from an rvalue of type `E` is well-formed and
does not throw an exception. Otherwise, `E` is a reference type and
construction [assignment] of the deleter from an lvalue of type `E` is
well-formed and does not throw an exception." -/
def convertExpects (R : ReqEnv) (d e : QualType) (assign : Bool) : Prop :=
  let cat : ValueCategory := if isRefType e then .lvalue else .xvalue
  let op : DeleterOp := if assign then .assign d e cat else .construct d e cat
  R.wellFormed op ∧ ¬ R.mayThrow op

/-- [unique.ptr.single.ctor]/19, /20:
`template<class U, class E> constexpr unique_ptr(unique_ptr<U, E>&& u) noexcept;`
*Constraints:* `unique_ptr<U, E>::pointer` is implicitly convertible to
`pointer`, `U` is not an array type, and the deleter condition
`deleterConvertible`. -/
def ctorConvert (env : TypeEnv) (R : ReqEnv) (i src : Inst) : FnSpec where
  constraints :=
    env.implicitlyConvertible (src.pointer env) (i.pointer env) &&
    !src.T.ty.isArray &&
    deleterConvertible env src.D i.D
  mandates := true
  expects := convertExpects R i.D src.D false
  isNoexcept := true
  isExplicit := false
  deleted := false

/-! ## [unique.ptr.single.asgn] -/

/-- [unique.ptr.single.asgn]/1, /2:
`constexpr unique_ptr& operator=(unique_ptr&& u) noexcept;`
*Constraints:* `is_move_assignable_v<D>` is `true`.
*Preconditions:* if `D` is not a reference type, `D` meets
*Cpp17MoveAssignable* and assignment of the deleter from an rvalue of type
`D` does not throw an exception; otherwise `remove_reference_t<D>` meets
*Cpp17CopyAssignable* and assignment of the deleter from an lvalue of type
`D` does not throw an exception. -/
def assignMove (env : TypeEnv) (R : ReqEnv) (i : Inst) : FnSpec where
  constraints := env.isMoveAssignable i.D
  mandates := true
  expects :=
    if isRefType i.D then
      R.meets .copyAssignable (removeReference i.D) ∧ ¬ R.mayThrow (.assign i.D i.D .lvalue)
    else
      R.meets .moveAssignable i.D ∧ ¬ R.mayThrow (.assign i.D i.D .xvalue)
  isNoexcept := true
  isExplicit := false
  deleted := false

/-- [unique.ptr.single.asgn]/6, /7:
`template<class U, class E> constexpr unique_ptr& operator=(unique_ptr<U, E>&& u) noexcept;`
*Constraints:* `unique_ptr<U, E>::pointer` is implicitly convertible to
`pointer`, `U` is not an array type, and `is_assignable_v<D&, E&&>` is
`true`. -/
def assignConvert (env : TypeEnv) (R : ReqEnv) (i src : Inst) : FnSpec where
  constraints :=
    env.implicitlyConvertible (src.pointer env) (i.pointer env) &&
    !src.T.ty.isArray &&
    env.isAssignable (addLvalueReference i.D) (addRvalueReference src.D)
  mandates := true
  expects := convertExpects R i.D src.D true
  isNoexcept := true
  isExplicit := false
  deleted := false

/-! ## [unique.ptr.single.observers] -/

/-- [unique.ptr.single.observers]/1, /2:
`constexpr add_lvalue_reference_t<T> operator*() const noexcept(noexcept(*declval<pointer>()));`
*Constraints:* `*declval<pointer>()` is a well-formed expression.
*Mandates:* `reference_converts_from_temporary_v<add_lvalue_reference_t<T>,
decltype(*declval<pointer>())>` is `false`. The run-time precondition /3
is `Single.DerefExpects`. -/
def opStar (env : TypeEnv) (i : Inst) : FnSpec where
  constraints := (env.derefType (i.pointer env)).isSome
  mandates :=
    match env.derefType (i.pointer env) with
    | some r => !env.refConvertsFromTemporary (addLvalueReference i.T) r
    | none => true
  expects := True
  isNoexcept := env.derefNoexcept (i.pointer env)
  isExplicit := false
  deleted := false

/-- [unique.ptr.single.general] synopsis: the return type of `operator*`,
`add_lvalue_reference_t<T>`. -/
def opStarReturnType (i : Inst) : QualType := addLvalueReference i.T

/-! ## [unique.ptr.single.modifiers] -/

/-- [unique.ptr.single.modifiers]/6:
`constexpr void swap(unique_ptr& u) noexcept;`
*Preconditions:* `get_deleter()` is swappable ([swappable.requirements])
and does not throw an exception under `swap`. -/
def swapMember (R : ReqEnv) (i : Inst) : FnSpec where
  constraints := true
  mandates := true
  expects := R.meets .swappable i.D ∧ ¬ R.mayThrow (.swap i.D)
  isNoexcept := true
  isExplicit := false
  deleted := false

end Single

end CppStd.Memory.Part02
