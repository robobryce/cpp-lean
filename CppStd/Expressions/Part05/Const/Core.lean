import CppStd.Expressions.Part05.Common

/-!
# [expr.const.core] Core constant expressions
-/

namespace CppStd.Expressions.Part05

/-! ## Constexpr-unknown representation ([expr.const.core]/1) -/

/-- The class-type facts that the definition of constexpr-unknown
representation needs; a parameter ([class]). -/
structure TypeFacts where
  /-- Whether a class is a union. -/
  isUnion : EntityId → Bool
  /-- Non-static data members of a class, by type. -/
  members : EntityId → List QualType
  /-- Base classes of a class, by type. -/
  bases : EntityId → List QualType
  deriving Inhabited

/-- [expr.const.core]/1: a type has constexpr-unknown representation if it is
a union, `std::meta::info`, a pointer or pointer-to-member type,
volatile-qualified, a class type with a non-static data member of reference
type, or has a base class or non-static member whose type has
constexpr-unknown representation. -/
inductive CKR (F : TypeFacts) : QualType → Prop where
  /-- It is a union. -/
  | union (c : EntityId) : CKR F (.mk {} (.class_ c))
  /-- It is `std::meta::info`. -/
  | metaInfo : CKR F (.mk {} (.fundamental .metaInfo))
  /-- It is a pointer type. -/
  | pointer (q : QualType) (cv : CV) : CKR F (.mk cv (.pointer q))
  /-- It is a pointer-to-member type. -/
  | memberPointer (c : EntityId) (q : QualType) (cv : CV) : CKR F (.mk cv (.memberPointer c q))
  /-- It is volatile-qualified. -/
  | volatile (t : CppType) (cv : CV) : cv.volatile = true → CKR F (.mk cv t)
  /-- It is a class type with a non-static data member of reference type. -/
  | refMember (c : EntityId) (r : QualType) (cv : CV) :
      r.ty.isReference → r ∈ F.members c → CKR F (.mk cv (.class_ c))
  /-- It has a base class whose type has constexpr-unknown representation. -/
  | base (c : EntityId) (b : QualType) (cv : CV) : CKR F b → b ∈ F.bases c → CKR F (.mk cv (.class_ c))
  /-- It has a non-static member whose type has constexpr-unknown
  representation. -/
  | member (c : EntityId) (m : QualType) (cv : CV) : CKR F m → m ∈ F.members c → CKR F (.mk cv (.class_ c))

/-- `int` does not have constexpr-unknown representation. -/
example (F : TypeFacts) : ¬CKR F (.mk {} (.fundamental .int)) := by
  intro h
  cases h <;> simp_all

/-- A pointer type has constexpr-unknown representation. -/
example (F : TypeFacts) : CKR F (.mk {} (.pointer (.mk {} (.fundamental .int)))) := .pointer _ _

/-- `volatile int` has constexpr-unknown representation. -/
example (F : TypeFacts) : CKR F (.mk CV.v (.fundamental .int)) := .volatile _ _ rfl

/-! ## Core constant expressions ([expr.const.core]/2) -/

/-- Where an evaluation step comes from: the program being evaluated, or the
body of a member function of `std::allocator<T>` ([expr.const.core]/6). -/
inductive EventSource where
  /-- Evaluated program code. -/
  | program
  /-- The body of a member function of `std::allocator<T>` as defined in
  [allocator.members]; its evaluation is ignored. -/
  | allocatorBody
  deriving Repr, DecidableEq, Inhabited

/-- The cases of an lvalue-to-rvalue conversion that [expr.const.core]/2
allows. -/
inductive LvalueToRvalueCase where
  /-- Applied to a glvalue of type `cv std::nullptr_t`. -/
  | nullptrT
  /-- Applied to a non-volatile glvalue that refers to an object usable in
  constant expressions. -/
  | usableObject
  /-- Applied to a non-volatile glvalue of literal type that refers to a
  non-volatile object whose lifetime began within the evaluation. -/
  | lifetimeWithin
  /-- None of the above: the conversion disqualifies the expression. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- The floating-point anomalies that disqualify an arithmetic expression. -/
inductive FPAnomaly where
  /-- All operands are finite and the result is not finite. -/
  | nonFiniteResult
  /-- An operand is a signaling NaN. -/
  | signalingNaNOperand
  /-- No operand is NaN and the result is NaN. -/
  | nanResultWithoutNaNOperand
  deriving Repr, DecidableEq, Inhabited

/-- The equality-comparison condition of [expr.const.core]/2: the pointer
values of the two operands are associated with different evaluations and
either both can point to the same offset within the same potentially
non-unique object, or one points to an object whose type has
constexpr-unknown representation. -/
structure NonUniquePtrEq where
  /-- The two pointer values are associated with different evaluations. -/
  differentEvaluations : Bool
  /-- Both can point to the same offset within the same potentially
  non-unique object. -/
  sameOffsetPossible : Bool
  /-- One operand points to an object whose type has constexpr-unknown
  representation. -/
  ckrOperand : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Whether the equality comparison of potentially non-unique objects is
non-constant. -/
def NonUniquePtrEq.disqualifies (c : NonUniquePtrEq) : Bool :=
  c.differentEvaluations && (c.sameOffsetPossible || c.ckrOperand)

/-- [expr.const.core]/2 example: `+"foo" == "foo"` and `f() == f()` are
non-constant (different evaluations, same offset possible), `p == p` is fine
(same evaluation), `"foo" == "bar" + 0` is fine (different offsets), and
`il1.begin() == (void *)il2.begin()` is non-constant. -/
example : (NonUniquePtrEq.mk true true false).disqualifies = true := by decide
example : (NonUniquePtrEq.mk false true false).disqualifies = false := by decide
example : (NonUniquePtrEq.mk true false false).disqualifies = false := by decide
example : (NonUniquePtrEq.mk true false true).disqualifies = true := by decide

/-- The conditions on a `new-expression` that [expr.const.core]/2 allows. -/
inductive NewCase where
  /-- The selected allocation function is a replaceable global allocation
  function and the storage is deallocated within the evaluation. -/
  | replaceableGlobal (deallocatedWithin : Bool)
  /-- The selected allocation function is a non-allocating form with an
  allocated type `T`, the placement argument points to an object
  transparently replaceable by the created object (or its first element for
  arrays), and to storage whose duration began within the evaluation. -/
  | placement (transparentlyReplaceable : Bool) (durationBeganWithin : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.core]/2: a `new-expression` is allowed only in the two
cases above, with the stated conditions. -/
def NewCase.allowed : NewCase → Bool
  | .replaceableGlobal d => d
  | .placement t w => t && w

/-- The conditions on a `delete-expression` and the allocator calls. -/
inductive DeallocationCase where
  /-- A `delete-expression` is allowed if it deallocates storage allocated
  within the evaluation. -/
  | deleteExpr (allocatedWithin : Bool)
  /-- `std::allocator<T>::allocate` is allowed if the storage is deallocated
  within the evaluation. -/
  | allocate (deallocatedWithin : Bool)
  /-- `std::allocator<T>::deallocate` is allowed if it deallocates storage
  allocated within the evaluation. -/
  | deallocate (allocatedWithin : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.core]/2: the stated condition. -/
def DeallocationCase.allowed : DeallocationCase → Bool
  | .deleteExpr a => a
  | .allocate d => d
  | .deallocate a => a

/-- The kinds of evaluation step that would make an expression not a core
constant expression unless one of the stated exceptions applies
([expr.const.core]/2, in order). Each carries the facts deciding whether it
is allowed. -/
inductive CoreEvent where
  /-- An evaluation of `this`, unless in a constexpr function being evaluated
  as part of `E`, in a default member initializer for an object being
  initialized as part of `E`, or as the postfix-expression of a
  class-member-access. -/
  | thisEval (exception : Bool) (src : EventSource)
  /-- Control flow through a declaration of a block variable with static or
  thread storage duration, unless the variable is usable in constant
  expressions. -/
  | staticOrThreadLocal (usable : Bool) (src : EventSource)
  /-- An invocation of a non-constexpr function. -/
  | nonConstexprCall (src : EventSource)
  /-- An invocation of an undefined constexpr function. -/
  | undefinedConstexprCall (src : EventSource)
  /-- An invocation of an instantiated constexpr function that is not
  constexpr-suitable. -/
  | notSuitableCall (src : EventSource)
  /-- An invocation of a virtual function for an object whose dynamic type is
  constexpr-unknown. -/
  | virtualOnUnknown (src : EventSource)
  /-- An expression that would exceed the implementation-defined limits. -/
  | limitExceeded (src : EventSource)
  /-- An operation that would have undefined or erroneous behavior as
  specified in [intro] through the core language chapters. -/
  | undefinedBehavior (src : EventSource)
  /-- A floating-point arithmetic expression with one of the anomalies. -/
  | fpAnomaly (a : FPAnomaly) (src : EventSource)
  /-- An lvalue-to-rvalue conversion; allowed only in three cases. -/
  | lvalueToRvalue (c : LvalueToRvalueCase) (src : EventSource)
  /-- An lvalue-to-rvalue conversion applied to a glvalue referring to a
  non-active member of a union or a subobject thereof. -/
  | nonActiveUnionMember (src : EventSource)
  /-- An lvalue-to-rvalue conversion applied to an object with an
  indeterminate value. -/
  | indeterminateValue (src : EventSource)
  /-- An invocation of an implicitly-defined copy/move constructor or
  assignment for a union whose active member is mutable, unless the
  lifetime of the union began within `E`. -/
  | unionMutableCopy (lifetimeBeganWithin : Bool) (src : EventSource)
  /-- In a lambda, a reference to `this` or to an automatic variable defined
  outside the lambda, where the reference would be an odr-use. -/
  | lambdaOdrUse (src : EventSource)
  /-- A conversion from a `void*` prvalue to `T*` where `T` is not `void`,
  unless the pointer is null or points to an object similar to `T`. -/
  | voidPointerCast (allowed : Bool) (src : EventSource)
  /-- A `reinterpret_cast`. -/
  | reinterpretCast (src : EventSource)
  /-- Pointer arithmetic where one operand points to the first element of an
  array of unknown bound and the other is a non-zero integral value. -/
  | unknownBoundArithmetic (src : EventSource)
  /-- A modification of an object, unless to a non-volatile lvalue of
  literal type referring to a non-volatile object whose lifetime began
  within `E`. -/
  | modification (allowed : Bool) (src : EventSource)
  /-- A destructor invocation or pseudo-destructor call for an object whose
  lifetime did not begin within `E`. -/
  | destruction (lifetimeBeganWithin : Bool) (src : EventSource)
  /-- A `new-expression`, unless in one of the two allowed cases. -/
  | newExpr (c : NewCase) (src : EventSource)
  /-- A `delete-expression`, `allocate` or `deallocate` call, unless the
  storage is allocated/deallocated within `E`. -/
  | deallocation (c : DeallocationCase) (src : EventSource)
  /-- A construction of an exception object, unless it and all its copies are
  destroyed within `E`. -/
  | exceptionObject (destroyedWithin : Bool) (src : EventSource)
  /-- A `throw-expression` with no operand, unless there is a currently
  handled exception constructed within `E`. -/
  | rethrow (handledConstructedWithin : Bool) (src : EventSource)
  /-- An await-expression. -/
  | await (src : EventSource)
  /-- A yield-expression. -/
  | yieldExpr (src : EventSource)
  /-- A three-way, relational or equality operator where the result is
  unspecified. -/
  | unspecifiedComparison (src : EventSource)
  /-- An equality operator comparing pointers to potentially non-unique
  objects under the conditions of [expr.const.core]/2. -/
  | nonUniquePointerEq (c : NonUniquePtrEq) (src : EventSource)
  /-- A `dynamic_cast` or `typeid` on a glvalue referring to an object whose
  dynamic type is constexpr-unknown. -/
  | dynamicCastOrTypeid (src : EventSource)
  /-- A `dynamic_cast`, `typeid` or `new-expression` that would throw an
  exception where no definition of the exception type is reachable. -/
  | throwingWithoutDefinition (src : EventSource)
  /-- An expression that would produce an injected declaration, unless `E`
  is the corresponding expression of a consteval-block-declaration. -/
  | injectedDeclaration (isConstevalBlock : Bool) (src : EventSource)
  /-- An asm-declaration. -/
  | asm (src : EventSource)
  /-- An invocation of the `va_arg` macro. -/
  | vaArg (src : EventSource)
  /-- A non-constant library call. -/
  | nonConstantLibCall (src : EventSource)
  /-- A `goto` statement. -/
  | goto (src : EventSource)
  deriving Repr, DecidableEq, Inhabited

open CoreEvent LvalueToRvalueCase EventSource

/-- [expr.const.core]/2: whether an evaluation step makes the expression not
a core constant expression. -/
def CoreEvent.disqualifies : CoreEvent → Bool
  | thisEval e _ => !e
  | staticOrThreadLocal u _ => !u
  | nonConstexprCall _ => true
  | undefinedConstexprCall _ => true
  | notSuitableCall _ => true
  | virtualOnUnknown _ => true
  | limitExceeded _ => true
  | undefinedBehavior _ => true
  | fpAnomaly _ _ => true
  | lvalueToRvalue c _ => c == .other
  | nonActiveUnionMember _ => true
  | indeterminateValue _ => true
  | unionMutableCopy w _ => !w
  | lambdaOdrUse _ => true
  | voidPointerCast a _ => !a
  | reinterpretCast _ => true
  | unknownBoundArithmetic _ => true
  | modification a _ => !a
  | destruction w _ => !w
  | newExpr c _ => !c.allowed
  | deallocation c _ => !c.allowed
  | exceptionObject d _ => !d
  | rethrow h _ => !h
  | await _ => true
  | yieldExpr _ => true
  | unspecifiedComparison _ => true
  | nonUniquePointerEq c _ => c.disqualifies
  | dynamicCastOrTypeid _ => true
  | throwingWithoutDefinition _ => true
  | injectedDeclaration b _ => !b
  | asm _ => true
  | vaArg _ => true
  | nonConstantLibCall _ => true
  | goto _ => true

/-- [expr.const.core]/6: for the purposes of determining whether `E` is a
core constant expression, the evaluation of the body of a member function of
`std::allocator<T>` is ignored. -/
def ignoreAllocatorBody (events : List CoreEvent) : List CoreEvent :=
  events.filter fun e => !(match e with
    | thisEval _ .allocatorBody => true
    | staticOrThreadLocal _ .allocatorBody => true
    | nonConstexprCall .allocatorBody => true
    | undefinedConstexprCall .allocatorBody => true
    | notSuitableCall .allocatorBody => true
    | virtualOnUnknown .allocatorBody => true
    | limitExceeded .allocatorBody => true
    | undefinedBehavior .allocatorBody => true
    | fpAnomaly _ .allocatorBody => true
    | lvalueToRvalue _ .allocatorBody => true
    | nonActiveUnionMember .allocatorBody => true
    | indeterminateValue .allocatorBody => true
    | unionMutableCopy _ .allocatorBody => true
    | lambdaOdrUse .allocatorBody => true
    | voidPointerCast _ .allocatorBody => true
    | reinterpretCast .allocatorBody => true
    | unknownBoundArithmetic .allocatorBody => true
    | modification _ .allocatorBody => true
    | destruction _ .allocatorBody => true
    | newExpr _ .allocatorBody => true
    | deallocation _ .allocatorBody => true
    | exceptionObject _ .allocatorBody => true
    | rethrow _ .allocatorBody => true
    | await .allocatorBody => true
    | yieldExpr .allocatorBody => true
    | unspecifiedComparison .allocatorBody => true
    | nonUniquePointerEq _ .allocatorBody => true
    | dynamicCastOrTypeid .allocatorBody => true
    | throwingWithoutDefinition .allocatorBody => true
    | injectedDeclaration _ .allocatorBody => true
    | asm .allocatorBody => true
    | vaArg .allocatorBody => true
    | nonConstantLibCall .allocatorBody => true
    | goto .allocatorBody => true
    | _ => false)

/-- [expr.const.core]/2: an expression `E` is a core constant expression
unless its evaluation would evaluate one of the listed constructs; the
evaluation is summarized by the list of steps it performs. -/
def isCoreConstant (events : List CoreEvent) : Bool :=
  !(ignoreAllocatorBody events).any CoreEvent.disqualifies

/-- An evaluation with no disqualifying step is a core constant expression. -/
example : isCoreConstant [lvalueToRvalue .usableObject .program, thisEval true .program] = true := by
  decide
/-- An invocation of a non-constexpr function is not. -/
example : isCoreConstant [nonConstexprCall .program] = false := by
  simp [isCoreConstant, ignoreAllocatorBody, CoreEvent.disqualifies]
/-- A `reinterpret_cast` is not. -/
example : isCoreConstant [reinterpretCast .program] = false := by
  simp [isCoreConstant, ignoreAllocatorBody, CoreEvent.disqualifies]
/-- An lvalue-to-rvalue conversion not in one of the three cases is not. -/
example : isCoreConstant [lvalueToRvalue .other .program] = false := by
  simp [isCoreConstant, ignoreAllocatorBody, CoreEvent.disqualifies]
/-- [expr.const.core]/6: the allocator body's non-constexpr calls are
ignored. -/
example : isCoreConstant [nonConstexprCall .allocatorBody] = true := by
  simp [isCoreConstant, ignoreAllocatorBody, CoreEvent.disqualifies]
example : isCoreConstant [nonConstexprCall .allocatorBody, nonConstexprCall .program] = false := by
  decide

/-! ## Implementation-defined and unspecified cases ([expr.const.core]/3–4) -/

/-- The outcome of deciding whether an expression is a core constant
expression, including the cases the draft leaves open. -/
inductive CoreConstancy where
  /-- `E` is a core constant expression. -/
  | core
  /-- `E` is not a core constant expression. -/
  | notCore
  /-- [expr.const.core]/3: `E` satisfies the constraints but has
  runtime-undefined behavior; whether it is a core constant expression is
  implementation-defined. -/
  | implementationDefined
  /-- [expr.const.core]/4: `E` satisfies the constraints but would evaluate an
  operation with undefined behavior as specified in the library chapters or
  invoke `va_start`; whether it is a core constant expression is
  unspecified. -/
  | unspecified
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.core]/3–4: classify an evaluation. -/
def coreConstancy (events : List CoreEvent) (runtimeUndefined : Bool) (libraryUndefined : Bool)
    (vaStart : Bool) : CoreConstancy :=
  if !isCoreConstant events then .notCore
  else if runtimeUndefined then .implementationDefined
  else if libraryUndefined || vaStart then .unspecified
  else .core

/-- Examples of [expr.const.core]/3–4. -/
example : coreConstancy [] false false false = .core := by decide
example : coreConstancy [] true false false = .implementationDefined := by decide
example : coreConstancy [] false false true = .unspecified := by decide
example : coreConstancy [goto .program] true false false = .notCore := by decide

/-- [expr.const.core]/3 stated with its behavior class. -/
theorem coreConstancy_runtimeUndefined_behavior (events : List CoreEvent) :
    coreConstancy events true false false = .implementationDefined ↔ isCoreConstant events := by
  simp [coreConstancy]

/-! ## The examples of [expr.const.core]/5 -/

/-- The examples: `A(true).m` is `42`; `A(false).m` reads `x`, which is not
constant; `f1`'s `constexpr int x = k` is an error since the lifetime of `k`
began outside the initializer of `x`, while `f2` is fine since its `x` is not
`constexpr`; `incr(k)` is not a core constant expression when `k`'s lifetime
began outside, but `h(1)` is a core constant expression since the lifetime of
`k` begins inside `h(1)`. -/
def exampleA (b : Bool) : List CoreEvent :=
  if b then [] else [lvalueToRvalue .other .program]

/-- `A(true).m` is a core constant expression. -/
example : isCoreConstant (exampleA true) = true := by
  simp [exampleA, isCoreConstant, ignoreAllocatorBody, CoreEvent.disqualifies]
/-- `A(false).m` is not. -/
example : isCoreConstant (exampleA false) = false := by
  simp [exampleA, isCoreConstant, ignoreAllocatorBody, CoreEvent.disqualifies]

/-- `constexpr int x = k;` inside `f1(k)`: the initialization of `x` is not
a core constant expression because the lifetime of `k` began outside. -/
def exampleF1 (lifetimeOfKBeganWithin : Bool) : List CoreEvent :=
  [lvalueToRvalue (if lifetimeOfKBeganWithin then .lifetimeWithin else .other) .program]

example : isCoreConstant (exampleF1 false) = false := by
  simp [exampleF1, isCoreConstant, ignoreAllocatorBody, CoreEvent.disqualifies]
/-- In `h(1)` the lifetime of `k` begins inside the evaluation. -/
example : isCoreConstant (exampleF1 true) = true := by
  simp [exampleF1, isCoreConstant, ignoreAllocatorBody, CoreEvent.disqualifies]

/-! ## Union copies and structured bindings ([expr.const.core]/7–8) -/

/-- [expr.const.core]/7: for the purposes of determining whether `E` is a
core constant expression, the evaluation of a call to a trivial copy/move
constructor or assignment of a union is considered to copy/move the active
member of the union, if any. -/
def unionCopySemantics (copiesActive : Bool) (active : Option Nat) : List Nat :=
  if copiesActive then active.toList else []

/-- The copy copies the active member, if any. -/
example : unionCopySemantics true (some 3) = [3] := by decide
example : unionCopySemantics true none = [] := by decide
/-- Without the rule nothing would be copied. -/
example : unionCopySemantics false (some 3) = [] := by decide

/-- [expr.const.core]/8: the semantics of evaluating an id-expression naming
a structured binding `v`. -/
inductive StructuredBindingRef where
  /-- `v` is an lvalue referring to the object bound to an invented
  reference `r`: the behavior is as if `r` were nominated. -/
  | inventedReference
  /-- `v` names an array element: the behavior is that of `e[i]`. -/
  | arrayElement (i : Nat)
  /-- `v` names a class member: the behavior is that of `e.m`. -/
  | member (m : String)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.core]/8: the expression a structured binding denotes. -/
def StructuredBindingRef.denotes : StructuredBindingRef → String
  | .inventedReference => "r"
  | .arrayElement i => "e[" ++ toString i ++ "]"
  | .member m => "e." ++ m

/-- Example: `constexpr auto [v0, v1] = A{2, 3};` — `v0 + v1 == 5` is
equivalent to `e[0] + e[1]` where `e` is the constexpr array. -/
example : (StructuredBindingRef.arrayElement 0).denotes = "e[0]" := by decide
example : (StructuredBindingRef.member "m").denotes = "e.m" := by decide
/-- `constexpr auto [m] = S(1);` fails: `m` denotes `e.m`, a mutable
subobject of a constexpr object, so the lvalue-to-rvalue conversion on it
is not one of the allowed cases. -/
def mutableMemberLvalueToRvalue (eIsConstexpr : Bool) (mIsMutable : Bool) : LvalueToRvalueCase :=
  if eIsConstexpr && mIsMutable then .other else .usableObject

example : (mutableMemberLvalueToRvalue true true) = .other := by decide
example : (mutableMemberLvalueToRvalue true false) = .usableObject := by decide

/-! ## Constexpr-unknown dynamic types ([expr.const.core]/9) -/

/-- The dynamic type of an object referred to across the constant evaluation,
whose lifetime did not begin within it. -/
inductive DynamicType where
  /-- The object is usable in constant expressions: its dynamic type is
  known. -/
  | known (ty : QualType)
  /-- The object is not usable in constant expressions: its dynamic type is
  constexpr-unknown. -/
  | constexprUnknown
  deriving Inhabited

/-- [expr.const.core]/9: for an object whose lifetime did not begin within
the evaluation of `E`, the dynamic type is constexpr-unknown unless the
object is usable in constant expressions. -/
def dynamicType (usable : Bool) (ty : QualType) : DynamicType :=
  if usable then .known ty else .constexprUnknown

/-- A reference not usable in constant expressions is treated as binding to
an unspecified object of the referenced type whose lifetime includes the
entire constant evaluation and whose dynamic type is constexpr-unknown. -/
def referencedDynamicType (usable : Bool) (ty : QualType) : DynamicType :=
  dynamicType usable ty

/-- Example: `swam.phelps()` is fine (`swam` usable), `swam.lochte()` is an
error (virtual call on a constexpr-unknown dynamic type) when `swam` is not
usable, and `typeid(trident)` for a reference to such an object is
constexpr-unknown. -/
example : dynamicType true (.mk {} (.fundamental .int)) = .known (.mk {} (.fundamental .int)) := by
  simp [dynamicType]
example : dynamicType false (.mk {} (.fundamental .int)) = .constexprUnknown := by simp [dynamicType]
example : referencedDynamicType false (.mk {} (.fundamental .int)) = .constexprUnknown := by
  simp [referencedDynamicType, dynamicType]

/-- A virtual function invocation on an object of constexpr-unknown dynamic
type disqualifies the evaluation. -/
def virtualCallEvent (usable : Bool) (ty : QualType) : CoreEvent :=
  match dynamicType usable ty with
  | .known _ => thisEval true .program
  | .constexprUnknown => virtualOnUnknown .program

example : (virtualCallEvent false (.mk {} (.fundamental .int))).disqualifies = true := by decide
example : (virtualCallEvent true (.mk {} (.fundamental .int))).disqualifies = false := by decide

end CppStd.Expressions.Part05
