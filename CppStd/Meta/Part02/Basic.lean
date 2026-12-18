import CppStd.Core
import CppStd.Meta.Part02.TypeEq
import CppStd.Meta.Part02.Transforms

/-!
# Shared vocabulary of the type traits

Facts about class and enumeration types that `CppStd.Core`'s `CppType` does not
record (union-ness, completeness, base classes, triviality, ...) are supplied by
a `TypeEnv`. The well-formedness, noexcept and triviality of the unevaluated
expressions and variable definitions through which [meta.unary.prop] and
[meta.rel] define their predicates are supplied by `Lang`, so that each trait is
literally the draft's definition applied to those oracles.
-/

namespace CppStd.Meta.Part02

/-- A possibly cv-unqualified fundamental type as a `QualType`. -/
def fund (f : Fundamental) : QualType := .unqual (.fundamental f)

/-! ## Access and base classes ([class.derived], [class.access.base]) -/

/-- Access of a base class. -/
inductive Access where
  /-- `public` -/
  | pub
  /-- `protected` -/
  | prot
  /-- `private` -/
  | priv
  deriving Repr, DecidableEq, Inhabited

/-- A direct base class of a class. -/
structure Base where
  access : Access
  /-- declared with `virtual` -/
  virtual : Bool
  cls : EntityId
  deriving Repr, DecidableEq

/-! ## Facts about class and enumeration types -/

/-- Facts about a class type that `CppType.class_` does not record. -/
structure ClassInfo where
  /-- [class]: the class is a union -/
  isUnion : Bool
  /-- The class is complete ([defns.complete.type]). -/
  complete : Bool
  /-- Marked `final` ([class.pre]). -/
  isFinal : Bool
  /-- Direct base classes. -/
  bases : List Base
  /-- Has a virtual member function ([class.virtual]). -/
  hasVirtualMemberFunction : Bool
  /-- Has a non-static data member other than a subobject of zero size. -/
  hasNonZeroSizeDataMember : Bool
  /-- [class.virtual]: polymorphic class. -/
  isPolymorphic : Bool
  /-- [class.abstract]: abstract class. -/
  isAbstract : Bool
  /-- [dcl.init.aggr]: aggregate class. -/
  isAggregate : Bool
  /-- [term.structural.type]. -/
  isStructural : Bool
  /-- [term.trivially.copyable.type]. -/
  isTriviallyCopyable : Bool
  /-- [term.standard.layout.type]. -/
  isStandardLayout : Bool
  /-- [class.prop]: standard-layout struct (not a union). -/
  isStandardLayoutStruct : Bool
  /-- [class.dtor]: has a virtual destructor. -/
  hasVirtualDestructor : Bool
  /-- [term.implicit.lifetime.type]. -/
  isImplicitLifetime : Bool
  /-- [class.dtor]: has a trivial destructor. -/
  hasTrivialDestructor : Bool
  /-- [expr.alignof]: `alignof` of the class. -/
  alignment : Nat := 1
  /-- [meta.unary.prop]/7: any two objects with the same value have the same
  object representation. -/
  hasUniqueObjectRepresentation : Bool
  /-- The class is a specialization `reference_wrapper<X>` ([ref.wrap]). -/
  refWrapperOf : Option QualType := none
  deriving Repr, Inhabited

/-- Facts about an enumeration type that `CppType.enum` does not record. -/
structure EnumInfo where
  /-- The enumeration is complete ([dcl.enum]/6). -/
  complete : Bool
  /-- Scoped enumeration ([dcl.enum]/10). -/
  isScoped : Bool
  /-- Underlying type ([dcl.enum]/7). -/
  underlying : QualType
  deriving Repr, Inhabited

/-- Class and enumeration facts of a program. -/
structure TypeEnv where
  cls : EntityId → ClassInfo
  enm : EntityId → EnumInfo
  /-- An upper bound on the length of base-class chains of the environment's
  classes; the (acyclic) class hierarchy is searched up to this depth. -/
  depth : Nat := 0

namespace TypeEnv

/-- Information about a class type (`T` is a `class_`). -/
def classInfo (E : TypeEnv) (T : QualType) : Option ClassInfo :=
  match T.ty with
  | .class_ c => some (E.cls c)
  | _ => none

/-- Information about an enumeration type. -/
def enumInfo (E : TypeEnv) (T : QualType) : Option EnumInfo :=
  match T.ty with
  | .enum e => some (E.enm e)
  | _ => none

/-- [defns.complete.type]: `T` is a complete type. Arrays of unknown bound and
incompletely-defined class or enumeration types are incomplete. -/
def complete (E : TypeEnv) : QualType → Bool
  | .mk _ (.fundamental _) => true
  | .mk _ (.pointer _) | .mk _ (.reference _ _) | .mk _ (.memberPointer _ _) => true
  | .mk _ (.array _ none) => false
  | .mk _ (.array e (some _)) => complete E e
  | .mk _ (.function r ps _ _ _ _) => complete E r && ps.all (complete E)
  | .mk _ (.class_ c) => (E.cls c).complete
  | .mk _ (.enum e) => (E.enm e).complete

/-- [meta.unary.cat]: `T` is a union type. -/
def isUnion (E : TypeEnv) (T : QualType) : Bool :=
  (E.classInfo T).map (·.isUnion) |>.getD false

/-- `T` is a non-union class type ([meta.unary.cat] `is_class`). -/
def isClass (E : TypeEnv) (T : QualType) : Bool :=
  (E.classInfo T).map (!·.isUnion) |>.getD false

/-- `T` is a class type (union or non-union). -/
def isAnyClass (E : TypeEnv) (T : QualType) : Bool := (E.classInfo T).isSome

/-- [meta.unary.prop]: `T` is marked `final`. -/
def isFinal (E : TypeEnv) (T : QualType) : Bool :=
  (E.classInfo T).map (·.isFinal) |>.getD false

/-- [dcl.enum]: `T` is a scoped enumeration. -/
def isScopedEnum (E : TypeEnv) (T : QualType) : Bool :=
  (E.enumInfo T).map (·.isScoped) |>.getD false

end TypeEnv

/-! ## Preconditions of the tables ([meta.unary.prop], [meta.rel]) -/

section Preconditions
variable (E : TypeEnv)

/-- "T shall be a complete type". -/
def ShallBeComplete (T : QualType) : Prop := E.complete T = true

/-- "T shall be a complete type or cv `void`". -/
def CompleteOrVoid (T : QualType) : Prop := E.complete T = true ∨ isCvVoid T = true

/-- "T shall be a complete type, cv `void`, or an array of unknown bound". -/
def CompleteOrVoidOrUnbounded (T : QualType) : Prop :=
  E.complete T = true ∨ isCvVoid T = true ∨ isUnboundedArray T = true

/-- "T shall be an array type, a complete type, or cv `void`". -/
def ArrayOrCompleteOrVoid (T : QualType) : Prop :=
  T.ty.isArray = true ∨ E.complete T = true ∨ isCvVoid T = true

/-- "`remove_all_extents_t<T>` shall be a complete type or cv `void`". -/
def RemoveAllExtentsCompleteOrVoid (T : QualType) : Prop := CompleteOrVoid E (removeAllExtents T)

/-- "If `T` is a non-union class type, `T` shall be a complete type". -/
def CompleteIfNonUnionClass (T : QualType) : Prop := E.isClass T = true → E.complete T = true

/-- "If `T` is a class type, `T` shall be a complete type". -/
def CompleteIfClass (T : QualType) : Prop := E.isAnyClass T = true → E.complete T = true

/-- "`T` is an integral or enumeration type other than cv `bool`"
([meta.trans.sign]). -/
def IntegralOrEnumNotBool (T : QualType) : Prop :=
  (T.ty.isIntegral = true ∧ T.ty ≠ CppType.fundamental .bool) ∨ T.ty.isEnum = true

/-- "`Fn` and all types in `ArgTypes` shall be complete types, cv `void`, or
arrays of unknown bound". -/
def AllCompleteOrVoidOrUnbounded (Ts : List QualType) : Prop := ∀ T ∈ Ts, CompleteOrVoidOrUnbounded E T

end Preconditions

/-! ## The unevaluated operands through which the traits are defined -/

mutual
  /-- Expressions that appear (unevaluated) in the definitions of the traits. -/
  inductive Expr where
    /-- `declval<T>()` -/
    | declval (T : QualType)
    /-- `VAL<T>` ([meta.unary.prop]/5) -/
    | val (T : QualType)
    /-- `E(E1, E2, ...)`: function call -/
    | call (f : Expr) (args : ExprList)
    /-- `E1 = E2` -/
    | assign (lhs rhs : Expr)
    /-- `swap(E1, E2)` -/
    | swap (a b : Expr)
    /-- `INVOKE(E, E1, ...)` ([func.require]) -/
    | invoke (f : Expr) (args : ExprList)
    /-- `INVOKE<R>(E, E1, ...)` -/
    | invokeR (R : QualType) (f : Expr) (args : ExprList)
    /-- `get<N>(E)` -/
    | get (n : Nat) (e : Expr)
    /-- `false` -/
    | falseLit
    /-- `C ? E1 : E2` -/
    | cond (c t e : Expr)
    /-- `static_cast<T>(E)` -/
    | staticCast (T : QualType) (e : Expr)
    /-- `E.~U()`: pseudo-destructor call -/
    | pseudoDtor (U : QualType) (e : Expr)
  /-- A list of expressions. -/
  inductive ExprList where
    | nil
    | cons (e : Expr) (rest : ExprList)
  /-- Statements whose immediate context the traits inspect. -/
  inductive Stmt where
    /-- `T t(E1, E2, ...);` direct-initialization -/
    | init (T : QualType) (args : ExprList)
    /-- `T t = E;` copy-initialization -/
    | initCopy (T : QualType) (e : Expr)
    /-- `To test() { return E; }` ([meta.rel] `is_convertible`) -/
    | fnReturn (To : QualType) (e : Expr)
    /-- `E;` an expression statement (assignment, swap, INVOKE ...) -/
    | expr (e : Expr)
    deriving Repr, DecidableEq
end

deriving instance Repr, DecidableEq for Expr
deriving instance Repr, DecidableEq for ExprList

/-- A list of expressions from a `List`. -/
def ExprList.ofList : List Expr → ExprList
  | [] => .nil
  | e :: es => .cons e (ofList es)

/-- `declval<T>()`. -/
def declvalE (T : QualType) : Expr := .declval T

/-- [meta.unary.prop]/5: `VAL<T>` is an expression with the type and value
category of `declval<T>()` if `T` is a reference or function type, otherwise a
prvalue that initially has type `T`. -/
def valE (T : QualType) : Expr :=
  if T.ty.isReference || T.ty.isFunction then .declval T else .val T

/-- Value category of `VAL<T>`. -/
def valCategory (T : QualType) : ValueCategory :=
  match T.ty with
  | .reference .lvalue _ => .lvalue
  | .reference .rvalue _ => .xvalue
  | _ => .prvalue

/-- `T t(declval<Args>()...);`, the variable definition of
[meta.unary.prop]/9 (`is_constructible`). -/
def constructStmt (T : QualType) (Args : List QualType) : Stmt :=
  .init T (ExprList.ofList (Args.map declvalE))

/-- `INVOKE(declval<Fn>(), declval<ArgTypes>()...)`. -/
def invokeE (Fn : QualType) (ArgTypes : List QualType) : Expr :=
  .invoke (declvalE Fn) (ExprList.ofList (ArgTypes.map declvalE))

/-- `INVOKE<R>(declval<Fn>(), declval<ArgTypes>()...)`. -/
def invokeRE (R : QualType) (Fn : QualType) (ArgTypes : List QualType) : Expr :=
  .invokeR R (declvalE Fn) (ExprList.ofList (ArgTypes.map declvalE))

/-- The function type `X&()`. -/
def fnReturning (X : QualType) : QualType :=
  .mk {} (.function (.mk {} (CppType.reference RefKind.lvalue X)) [] false CV.none none false)

/-- `COND-RES(X, Y)` is `decltype(false ? declval<X&()>()() : declval<Y&()>()())`
([meta.trans.other]/2). -/
def condResE (X Y : QualType) : Expr :=
  .cond .falseLit (.call (declvalE (fnReturning X)) .nil) (.call (declvalE (fnReturning Y)) .nil)

/-- `ELEMS-OF(T)`: the pack `get<N>(declval<T>())` for `N < tuple_size_v<T>`
([meta.rel]/3). -/
def elemsOf (tupleSize : QualType → Option Nat) (T : QualType) : List Expr :=
  match tupleSize T with
  | some n => (List.range n).map (fun i => Expr.get i (declvalE T))
  | none => []

/-- `INVOKE(declval<Fn>(), ELEMS-OF(Tuple)...)`. -/
def invokeElems (tupleSize : QualType → Option Nat) (Fn T : QualType) : Expr :=
  .invoke (declvalE Fn) (ExprList.ofList (elemsOf tupleSize T))

/-! ## The semantic oracle -/

/-- Facts about unevaluated expressions owned by other subclauses
([expr] well-formedness and typing, [expr.unary.noexcept], [term.trivial.type],
[class.temporary], [basic.compound], [term.layout.compatible.type],
[tuple.helper]). Each trait of [meta.unary.prop] and [meta.rel] is defined by
applying these to the expressions written in the draft. -/
structure Lang where
  /-- Class and enumeration facts. -/
  env : TypeEnv
  /-- The immediate context of the statement is well-formed; access checking
  is performed as if in a context unrelated to the types involved. -/
  wf : Stmt → Bool
  /-- The statement is known not to throw any exceptions ([expr.unary.noexcept]). -/
  noThrow : Stmt → Bool
  /-- The statement is known to call no operation that is not trivial
  ([term.trivial.type,special]). -/
  trivial : Stmt → Bool
  /-- The initialization binds a reference to a temporary object whose lifetime
  is extended ([class.temporary]). -/
  bindsTemporary : Stmt → Bool
  /-- `decltype(E)`, if `E` is well-formed. -/
  typeOf : Expr → Option QualType
  /-- [func.require]: the expression is well-formed. -/
  wfExpr : Expr → Bool
  /-- The expression is known not to throw. -/
  noThrowExpr : Expr → Bool
  /-- `\exposconcept{tuple-like}<T>` ([tuple.helper]). -/
  tupleLike : QualType → Bool
  /-- `tuple_size_v<T>` ([tuple.helper]). -/
  tupleSize : QualType → Option Nat
  /-- An object of class `D` is pointer-interconvertible ([basic.compound]) with
  its subobject of the base class `B`. -/
  ptrInterconvertibleBase : EntityId → EntityId → Bool
  /-- `T` and `U` are layout-compatible ([term.layout.compatible.type]). -/
  layoutCompatible : QualType → QualType → Bool
  /-- [meta.unary.prop]/7: the set of scalar types with unique object
  representations is implementation-defined. -/
  uniqueRepr : QualType → Bool
  /-- [expr.alignof]: alignment of a fundamental type
  (`alignof(std::meta::info)` is used for pointer-like types). -/
  alignOf : Fundamental → Nat
  /-- [basic.compound]: each object of class `c` is pointer-interconvertible
  with its subobject of type `M` ([meta.member]/2). -/
  ptrInterconvertibleMember : EntityId → QualType → Bool
  /-- [class.mem]: two member pointers point to corresponding members of the
  common initial sequence ([meta.member]/4). -/
  correspondingMembers : EntityId → QualType → EntityId → QualType → Bool
  /-- [basic.life]: the object pointed to by the expression is within its
  lifetime ([meta.const.eval]/4). -/
  withinLifetime : Expr → Bool
  /-- [expr.const]: the expression is a constant subexpression ([meta.const.eval]/4). -/
  constantSubexpression : Expr → Bool
  /-- [expr.const]: the pointer is usable in constant expressions ([meta.const.eval]/5). -/
  usableInConstantExpressions : Expr → Bool
  /-- The complete object's lifetime began within the evaluation `E`
  ([meta.const.eval]/5). -/
  lifetimeBeganWithin : Expr → Expr → Bool

/-- Evaluation contexts relevant to [meta.const.eval]: a call is either
evaluated as a core constant expression or at runtime. -/
inductive EvalContext where
  /-- `if consteval` is taken: constant evaluation. -/
  | constantEvaluation
  /-- Runtime evaluation. -/
  | runtime
  deriving Repr, DecidableEq

namespace Lang

/-- Access to the type environment. -/
def E (L : Lang) : TypeEnv := L.env

/-- Well-formedness of the expressions of a list. -/
def wfAll (L : Lang) (es : List Expr) : Bool := es.all L.wfExpr

end Lang

/-! ## Trait records -/

/-- [meta.rqmts]/1: a `UnaryTypeTrait` as its predicate on the type argument,
with the preconditions stated for its argument. -/
structure UnaryTrait where
  /-- `X<T>::value` -/
  value : QualType → Bool
  /-- Preconditions on the template argument. -/
  pre : QualType → Prop := fun _ => True
  /-- [meta.unary.prop]/3: the semantics of `X` require that the argument is a
  complete type. -/
  needsComplete : QualType → Bool := fun _ => false

/-- [meta.rqmts]/2: a `BinaryTypeTrait`. -/
structure BinaryTrait where
  /-- `X<T, U>::value` -/
  value : QualType → QualType → Bool
  /-- Preconditions on the template arguments. -/
  pre : QualType → QualType → Prop := fun _ _ => True

/-- A trait `X<T, Args...>` with a pack ([meta.unary.prop], [meta.rel]). -/
structure VariadicTrait where
  /-- `X<T, Args...>::value` -/
  value : QualType → List QualType → Bool
  /-- Preconditions on the template arguments. -/
  pre : QualType → List QualType → Prop := fun _ _ => True
  /-- Whether the semantics of `X` require the (first) argument to be a
  complete type ([meta.unary.prop]/3). -/
  needsComplete : QualType → Bool := fun _ => false

/-- [meta.rqmts]/3: a `TransformationTrait`: `X<T>::type` is the modified type
(`none` when there is no member `type`). -/
structure TransformationTrait where
  /-- `X<T>::type`, if present. -/
  type : QualType → Option QualType
  /-- Preconditions on the template argument. -/
  pre : QualType → Prop := fun _ => True

/-- A type property query [meta.unary.prop.query]: `X<T>::value` is a number. -/
structure QueryTrait where
  /-- `X<T>::value` -/
  value : QualType → Nat
  /-- Preconditions on the template argument. -/
  pre : QualType → Prop := fun _ => True
  /-- Whether the semantics require a complete type ([meta.unary.prop]/3). -/
  needsComplete : QualType → Bool := fun _ => false

/-! ## Helper classes ([meta.help]) -/

/-- [meta.help]: `integral_constant<T, v>`. -/
structure IntegralConstant (α : Type) where
  /-- `static constexpr T value = v;` -/
  value : α
  deriving Repr

/-- [meta.help]: `bool_constant<B>` is `integral_constant<bool, B>`. -/
def boolConstant (B : Bool) : IntegralConstant Bool := ⟨B⟩

/-- `true_type` is `bool_constant<true>`. -/
def trueType : IntegralConstant Bool := boolConstant true

/-- `false_type` is `bool_constant<false>`. -/
def falseType : IntegralConstant Bool := boolConstant false

namespace UnaryTrait

/-- [meta.unary.general]/2: the base characteristic of a unary type trait is
`true_type` if the condition holds, otherwise `false_type`. -/
def base (X : UnaryTrait) (T : QualType) : IntegralConstant Bool :=
  boolConstant (X.value T)

/-- The `_v` variable template of the synopsis: `X_v<T>` is `X<T>::value`. -/
def v (X : UnaryTrait) (T : QualType) : Bool := X.value T

end UnaryTrait

namespace BinaryTrait

/-- [meta.rel]/2: the base characteristic of a binary type trait. -/
def base (X : BinaryTrait) (T U : QualType) : IntegralConstant Bool :=
  boolConstant (X.value T U)

/-- The `_v` variable template. -/
def v (X : BinaryTrait) (T U : QualType) : Bool := X.value T U

end BinaryTrait

/-- [meta.unary.prop.query]/2: the base characteristic of a type property
query is `integral_constant<size_t, Value>`. -/
def QueryTrait.base (X : QueryTrait) (T : QualType) : IntegralConstant Nat := ⟨X.value T⟩

end CppStd.Meta.Part02
