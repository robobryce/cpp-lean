import CppStd.Core

/-!
# [unique.ptr] — type-level vocabulary

Types, type traits and named requirements that the specification of
`unique_ptr` (draft `source/memory.tex`, [unique.ptr] … [unique.ptr.io]) refers
to but which are owned by other subclauses. Purely structural type
transformations are defined here; everything that depends on a program's
declarations (convertibility, constructibility, …) is a field of `TypeEnv`.
-/

namespace CppStd.Memory.Part02

/-! ## Structural equality of types -/

mutual
/-- "is the same type as" ([basic.types.general]) for possibly cv-qualified
types, used by the *Constraints* of [unique.ptr.single.ctor]/17 and
[unique.ptr.runtime.ctor]/2: structural equality of `CppStd.QualType`. -/
def qualTypeBeq : QualType → QualType → Bool
  | .mk c1 t1, .mk c2 t2 => c1 == c2 && cppTypeBeq t1 t2
/-- "is the same type as" for `CppStd.CppType`; see `qualTypeBeq`
([unique.ptr.single.ctor]/17). -/
def cppTypeBeq : CppType → CppType → Bool
  | .fundamental a, .fundamental b => a == b
  | .pointer a, .pointer b => qualTypeBeq a b
  | .reference k1 a, .reference k2 b => k1 == k2 && qualTypeBeq a b
  | .array a n, .array b m => n == m && qualTypeBeq a b
  | .function r1 p1 v1 c1 q1 n1, .function r2 p2 v2 c2 q2 n2 =>
      qualTypeBeq r1 r2 && qualTypeListBeq p1 p2 && v1 == v2 && c1 == c2 && q1 == q2 && n1 == n2
  | .class_ a, .class_ b => a == b
  | .enum a, .enum b => a == b
  | .memberPointer c1 m1, .memberPointer c2 m2 => c1 == c2 && qualTypeBeq m1 m2
  | _, _ => false
/-- Pointwise `qualTypeBeq` on parameter-type-lists; see `qualTypeBeq`
([unique.ptr.single.ctor]/17). -/
def qualTypeListBeq : List QualType → List QualType → Bool
  | [], [] => true
  | a :: as, b :: bs => qualTypeBeq a b && qualTypeListBeq as bs
  | _, _ => false
end

/-- Type identity as a `BEq` instance ([unique.ptr.single.ctor]/17 "the same
type as"). -/
instance : BEq QualType := ⟨qualTypeBeq⟩
/-- Type identity as a `BEq` instance ([unique.ptr.runtime.ctor]/2 "the same
type as"). -/
instance : BEq CppType := ⟨cppTypeBeq⟩

/-! ## Type transformations ([meta.trans], [dcl.ref], [dcl.ptr]) -/

/-- `T*` ([dcl.ptr]); used for `element_type*` in [unique.ptr.single.general]/4. -/
def ptrTo (t : QualType) : QualType := .unqual (.pointer t)

/-- `T&` formed directly, without reference collapsing ([dcl.ref]); used for
the parameter types of [unique.ptr.single.ctor]/9. -/
def lref (t : QualType) : QualType := .unqual (.reference .lvalue t)

/-- `T&&` formed directly, without reference collapsing ([dcl.ref]); used for
the parameter types of [unique.ptr.single.ctor]/9. -/
def rref (t : QualType) : QualType := .unqual (.reference .rvalue t)

/-- "`D` is a reference type" ([unique.ptr.single.general]/3,
[unique.ptr.single.ctor]/10). -/
def isRefType (q : QualType) : Bool := q.ty.isReference

/-- `remove_reference_t<T>` ([meta.trans.ref]), used in
[unique.ptr.single.general]/4 and [unique.ptr.single.ctor]/9. -/
def removeReference : QualType → QualType
  | .mk _ (.reference _ r) => r
  | t => t

/-- Referenceable type ([defns.referenceable]): an object type, a function
type without *cv-qualifier-seq* and *ref-qualifier*, or a reference type.
Needed by `add_lvalue_reference_t` in [unique.ptr.single.observers]/1. -/
def referenceable (q : QualType) : Bool :=
  match q.ty with
  | .function _ _ _ cv ref _ => cv == {} && ref.isNone
  | .reference .. => true
  | t => t.isObjectType

/-- `add_lvalue_reference_t<T>` ([meta.trans.ref]), with reference collapsing
([dcl.ref]/6): the return type of `operator*` in
[unique.ptr.single.general] and [unique.ptr.single.observers]. -/
def addLvalueReference (q : QualType) : QualType :=
  match q.ty with
  | .reference _ r => lref r
  | _ => if referenceable q then lref q else q

/-- `add_rvalue_reference_t<T>` ([meta.trans.ref]), with reference collapsing
([dcl.ref]/6); gives the type `E&&` of [unique.ptr.single.asgn]/6. -/
def addRvalueReference (q : QualType) : QualType :=
  match q.ty with
  | .reference .. => q
  | _ => if referenceable q then rref q else q

/-- `const T` ([basic.type.qualifier]); cv-qualifiers applied to a reference
or function type are ignored ([dcl.ref]/1, [dcl.fct]). Used for the
parameter type `const D&` of [unique.ptr.single.ctor]/9. -/
def addConst (q : QualType) : QualType :=
  if q.ty.isReference || q.ty.isFunction then q else .mk { q.cv with const := true } q.ty

/-- `remove_extent_t<T>` ([meta.trans.arr]), used by
[unique.ptr.create]/4 and /8. -/
def removeExtent : QualType → QualType
  | .mk c (.array e _) => e.addCV c
  | t => t

/-- `type_identity_t<T>` ([meta.trans.other]): the parameter type of the
constructors in [unique.ptr.single.general] is `type_identity_t<pointer>`,
i.e. `pointer` in a non-deduced context. -/
def typeIdentity (q : QualType) : QualType := q

/-- `is_pointer_v<T>` ([meta.unary.cat]), used by
[unique.ptr.single.ctor]/1 and /5. -/
def isPointerV (q : QualType) : Bool := q.ty.isPointer

/-- The three cases distinguished by [unique.ptr.create]: not an array type,
array of unknown bound, array of known bound ([dcl.array]). -/
inductive ArrayForm where
  | notArray
  | unknownBound
  | knownBound (n : Nat)
  deriving Repr, DecidableEq

/-- Classify a type per [dcl.array] for [unique.ptr.create]/1, /3, /5 and
the choice between [unique.ptr.single] and [unique.ptr.runtime]. -/
def arrayForm (q : QualType) : ArrayForm :=
  match q.ty with
  | .array _ none => .unknownBound
  | .array _ (some n) => .knownBound n
  | _ => .notArray

/-- "`T*` is an invalid type" ([unique.ptr.single.general]/1) is false:
there are no pointers to references ([dcl.ptr]/4, [dcl.ref]/5) and no
pointers to function types with a *cv-qualifier-seq* or *ref-qualifier*
([dcl.fct]). -/
def pointerTypeValid (q : QualType) : Bool :=
  match q.ty with
  | .reference .. => false
  | .function _ _ _ cv ref _ => cv == {} && ref.isNone
  | _ => true

/-- `V(*)[]`: pointer to array of unknown bound of `V` ([dcl.array]), the
shape used in the convertibility *Constraints* of
[unique.ptr.dltr.dflt1]/1 and [unique.ptr.runtime.ctor]/2. -/
def ptrToUnboundedArray (v : QualType) : QualType :=
  ptrTo (.unqual (.array v none))

/-! ## Environment: facts owned by other subclauses -/

/-- The program-dependent type relations and traits that [unique.ptr] uses.
Each field is owned by the subclause named in its docstring and is a
parameter of this formalization. -/
structure TypeEnv where
  /-- [basic.types.general]/5: the type is complete at the point of use. -/
  isComplete : QualType → Bool
  /-- [conv.general]/3: an expression of the first type is implicitly
  convertible to the second type (`is_convertible_v`, [meta.rel]). -/
  implicitlyConvertible : QualType → QualType → Bool
  /-- [meta.unary.prop]: `is_constructible_v<T, Args...>`. -/
  isConstructible : QualType → List QualType → Bool
  /-- [meta.unary.prop]: `is_assignable_v<T, U>`. -/
  isAssignable : QualType → QualType → Bool
  /-- [meta.unary.prop]: `is_swappable_v<T>`. -/
  isSwappable : QualType → Bool
  /-- [temp.deduct]: the type denoted by the *qualified-id* `X::pointer`
  when it is valid and denotes a type ([unique.ptr.single.general]/4). -/
  nestedPointer : QualType → Option QualType
  /-- [function.objects]/1: the class has a function call operator, so it is
  a function object type. -/
  hasCallOperator : EntityId → Bool
  /-- [expr.call]: the expression `d(ptr)` for `d` of the first type and
  `ptr` of the second type is valid ([unique.ptr.single.general]/2). -/
  callValid : QualType → QualType → Bool
  /-- [expr.unary.op]/[over.match.oper]: `decltype(*declval<P>())` when
  `*declval<P>()` is a well-formed expression
  ([unique.ptr.single.observers]/1). -/
  derefType : QualType → Option QualType
  /-- [expr.unary.noexcept]: `noexcept(*declval<P>())`
  ([unique.ptr.single.general] synopsis). -/
  derefNoexcept : QualType → Bool
  /-- [meta.unary.prop]: `reference_converts_from_temporary_v<T, U>`. -/
  refConvertsFromTemporary : QualType → QualType → Bool
  /-- [meta.trans.other]: `common_type_t<T, U>` when it exists. -/
  commonType : QualType → QualType → Option QualType
  /-- [cmp.concept]: `three_way_comparable_with<T, U>`. -/
  threeWayComparableWith : QualType → QualType → Bool
  /-- [cmp.result]: `compare_three_way_result_t<T, U>` when it exists. -/
  compareThreeWayResult : QualType → QualType → Option QualType
  /-- [ostream.formatted]/[over.match.oper]: `os << v` is a valid expression
  for `os` of type `basic_ostream<E, T>` (first two arguments) and `v` of
  the third type ([unique.ptr.io]/1). -/
  streamInsertValid : QualType → QualType → QualType → Bool
  /-- [unique.ptr.dltr.dflt]: the class type that is the specialization
  `default_delete<T>` (for an array type `T`, the partial specialization of
  [unique.ptr.dltr.dflt1]). -/
  defaultDelete : QualType → EntityId

namespace TypeEnv

/-- `is_default_constructible_v<T>` ([meta.unary.prop]):
`is_constructible_v<T>` ([unique.ptr.single.ctor]/1). -/
def isDefaultConstructible (env : TypeEnv) (t : QualType) : Bool :=
  env.isConstructible t []

/-- `is_move_constructible_v<T>` ([meta.unary.prop]): for a referenceable
`T`, `is_constructible_v<T, T&&>`; otherwise `false`
([unique.ptr.single.ctor]/15). -/
def isMoveConstructible (env : TypeEnv) (t : QualType) : Bool :=
  referenceable t && env.isConstructible t [addRvalueReference t]

/-- `is_move_assignable_v<T>` ([meta.unary.prop]): for a referenceable `T`,
`is_assignable_v<T&, T&&>`; otherwise `false` ([unique.ptr.single.asgn]/1). -/
def isMoveAssignable (env : TypeEnv) (t : QualType) : Bool :=
  referenceable t && env.isAssignable (addLvalueReference t) (addRvalueReference t)

/-- [function.objects]/1: a function object type is an object type that can
be the type of the *postfix-expression* in a function call: a pointer to
function or a class type with a function call operator
([unique.ptr.single.general]/2). -/
def isFunctionObjectType (env : TypeEnv) (q : QualType) : Bool :=
  match q.ty with
  | .pointer p => p.ty.isFunction
  | .class_ c => env.hasCallOperator c
  | _ => false

/-- `U(*)[]` is convertible to `T(*)[]` ([unique.ptr.dltr.dflt1]/1, /3,
[unique.ptr.runtime.ctor]/2). -/
def arrayPtrConvertible (env : TypeEnv) (u t : QualType) : Bool :=
  env.implicitlyConvertible (ptrToUnboundedArray u) (ptrToUnboundedArray t)

/-- The type `default_delete<T>` ([unique.ptr.dltr.dflt]), the default
argument for `D` ([unique.ptr.single.general]/2). -/
def defaultDeleteType (env : TypeEnv) (t : QualType) : QualType :=
  .unqual (.class_ (env.defaultDelete t))

end TypeEnv

/-! ## Named requirements and operations on deleters -/

/-- The *Cpp17* named requirements ([utility.arg.requirements],
[nullablepointer.requirements], [swappable.requirements]) that [unique.ptr]
imposes on `D` and `pointer`. -/
inductive NamedReq where
  | defaultConstructible | moveConstructible | copyConstructible
  | moveAssignable | copyAssignable | destructible
  | nullablePointer | swappable
  deriving Repr, DecidableEq

/-- An operation on the stored deleter of a `unique_ptr<T, D>` whose
well-formedness and exception behaviour the *Preconditions* of
[unique.ptr.single.ctor], [unique.ptr.single.asgn] and
[unique.ptr.single.modifiers] speak about. -/
inductive DeleterOp where
  /-- Value-initialization of an object of type `D`
  ([unique.ptr.single.ctor]/2). -/
  | defaultConstruct (D : QualType)
  /-- Construction of a `D` from an expression of type `src` and the given
  value category ([unique.ptr.single.ctor]/10, /16, /18). -/
  | construct (D src : QualType) (cat : ValueCategory)
  /-- Assignment to an lvalue of type `D` from an expression of type `src`
  and the given value category ([unique.ptr.single.asgn]/2, /7). -/
  | assign (D src : QualType) (cat : ValueCategory)
  /-- `swap` of two deleters ([unique.ptr.single.modifiers]/6). -/
  | swap (D : QualType)

/-- Semantic (not syntactically checkable) facts about types and deleter
operations, owned by [utility.arg.requirements] and [except]; the
*Preconditions* elements of [unique.ptr] are stated over them. -/
structure ReqEnv where
  /-- The type meets the named requirement. -/
  meets : NamedReq → QualType → Prop
  /-- The operation is well-formed. -/
  wellFormed : DeleterOp → Prop
  /-- The operation can exit via an exception ([except.throw]). -/
  mayThrow : DeleterOp → Prop

/-! ## Function specifications ([structure.specifications]) -/

/-- The translation-time part of a library function specification
([structure.specifications]/3): *Constraints*, *Mandates*, *Preconditions*
that concern types, and the declaration's `noexcept`, `explicit`,
`constexpr` and `= delete` properties as shown in the synopsis. -/
structure FnSpec where
  /-- *Constraints*: if `false` the function does not participate in
  overload resolution ([structure.specifications]/3.1). -/
  constraints : Bool
  /-- *Mandates*: if `false` the program is ill-formed
  ([structure.specifications]/3.2). -/
  mandates : Bool
  /-- *Preconditions* on the template arguments; if they do not hold the
  behavior is undefined ([structure.specifications]/3.3, [res.on.expects]). -/
  expects : Prop
  /-- Whether the declaration is `noexcept`. -/
  isNoexcept : Bool
  /-- Whether the declaration is `explicit`. -/
  isExplicit : Bool
  /-- Whether the function is defined as deleted. -/
  deleted : Bool

namespace FnSpec

/-- [structure.specifications]/3.1: the function participates in overload
resolution. -/
def viable (s : FnSpec) : Bool := s.constraints

/-- Status of a program that selects this function
([structure.specifications]/3.2, [dcl.fct.def.delete]/2): ill-formed if a
*Mandates* condition fails or the function is deleted. -/
def conformance (s : FnSpec) : Conformance :=
  if s.mandates && !s.deleted then .wellFormed else .illFormed

/-- [structure.specifications]/3.3: calling the function when its
*Preconditions* do not hold is undefined behavior. -/
def behavior (s : FnSpec) [Decidable s.expects] : BehaviorClass :=
  if s.expects then .defined else .undefined

end FnSpec

end CppStd.Memory.Part02
