import CppStd.Core

/-!
# [coro.generator] Range generators — type-level content

[generator.syn], [coro.generator.class]: the template parameters of
`std::generator`, the exposition-only types *value* and *reference*, the
member type `yielded`, the *Mandates* of the class template, and the
type-level facts of the `promise_type` and *iterator* synopses.
-/

namespace CppStd.Ranges.Part09

/-! ## Type transformations owned by [meta] -/

/-- [meta.unary.cat] `is_void_v<T>`: `T` is *cv* `void`. -/
def isVoid (q : QualType) : Bool := q.ty.isVoid

/-- "`T` is `void`" in the sense of `same_as<T, void>` ([concept.same]): the
cv-unqualified type `void`. Used by [coro.generator.class]/1 and
[coro.generator.promise]/17 for `Allocator`. -/
def isExactlyVoid (q : QualType) : Bool := q.ty.isVoid && decide (q.cv = {})

/-- [meta.unary.cat] `is_reference_v<T>`. -/
def isReference (q : QualType) : Bool := q.ty.isReference

/-- [meta.unary.cat] `is_rvalue_reference_v<T>`. -/
def isRvalueReference (q : QualType) : Bool :=
  match q.ty with
  | .reference .rvalue _ => true
  | _ => false

/-- [meta.unary.cat] `is_lvalue_reference_v<T>`. -/
def isLvalueReference (q : QualType) : Bool :=
  match q.ty with
  | .reference .lvalue _ => true
  | _ => false

/-- [meta.trans.ref] `remove_reference_t<T>`. -/
def removeReference (q : QualType) : QualType :=
  match q.ty with
  | .reference _ r => r
  | _ => q

/-- [meta.trans.other] `remove_cvref_t<T>`. -/
def removeCVRef (q : QualType) : QualType := (removeReference q).removeCV

/-- [defns.referenceable]: an object type, a function type without
cv-qualifiers or ref-qualifier, or a reference type. -/
def isReferenceable (q : QualType) : Bool :=
  match q.ty with
  | .fundamental .void => false
  | .function _ _ _ cv ref _ => decide (cv = {}) && ref.isNone
  | _ => true

/-- [meta.trans.ref] `add_rvalue_reference_t<T>` (the meaning of `T&&` for a
template argument `T`, with reference collapsing per [dcl.ref]/6). -/
def addRvalueRef (q : QualType) : QualType :=
  match q.ty with
  | .reference _ _ => q
  | _ => if isReferenceable q then .mk {} (.reference .rvalue q) else q

/-- [meta.trans.ref] `add_lvalue_reference_t<T>` (the meaning of `T&`, with
reference collapsing per [dcl.ref]/6). -/
def addLvalueRef (q : QualType) : QualType :=
  match q.ty with
  | .reference _ r => .mk {} (.reference .lvalue r)
  | _ => if isReferenceable q then .mk {} (.reference .lvalue q) else q

/-- [meta.trans.cv] `add_const_t<T>` (the meaning of `const T`): no effect on
reference and function types. -/
def addConst (q : QualType) : QualType :=
  if q.ty.isReference || q.ty.isFunction then q else q.addCV .c

/-- [meta.trans.ptr] `add_pointer_t<T>`: `remove_reference_t<T>*` when `T` is
referenceable or *cv* `void`, otherwise `T`. -/
def addPointer (q : QualType) : QualType :=
  if isReferenceable q || isVoid q then .mk {} (.pointer (removeReference q)) else q

/-- [meta.trans.other] `conditional_t<B, T, F>`. -/
def conditional (b : Bool) (t f : QualType) : QualType := if b then t else f

/-- The type `void`. -/
def voidT : QualType := .mk {} (.fundamental .void)

/-! ## [generator.syn] -/

/-- [generator.syn], [coro.generator.class]: the template arguments of a
specialization `generator<Ref, Val, Allocator>`. `Val` and `Allocator` default
to `void`. -/
structure GeneratorArgs where
  Ref : QualType
  Val : QualType := voidT
  Allocator : QualType := voidT

/-- [generator.syn]: `std::pmr::generator<Ref, Val>` is
`std::generator<Ref, Val, polymorphic_allocator<>>`. The type
`polymorphic_allocator<>` ([mem.poly.allocator.class]) is a parameter. -/
def pmrGenerator (polymorphicAllocator : QualType) (Ref : QualType) (Val : QualType := voidT) :
    GeneratorArgs :=
  { Ref := Ref, Val := Val, Allocator := polymorphicAllocator }

namespace GeneratorArgs

/-! ## [coro.generator.class] synopsis -/

/-- [coro.generator.class] synopsis: exposition-only *value* is
`conditional_t<is_void_v<Val>, remove_cvref_t<Ref>, Val>`. -/
def value (a : GeneratorArgs) : QualType :=
  conditional (isVoid a.Val) (removeCVRef a.Ref) a.Val

/-- [coro.generator.class] synopsis: exposition-only *reference* is
`conditional_t<is_void_v<Val>, Ref&&, Ref>`. -/
def reference (a : GeneratorArgs) : QualType :=
  conditional (isVoid a.Val) (addRvalueRef a.Ref) a.Ref

/-- [coro.generator.class] synopsis: `yielded` is
`conditional_t<is_reference_v<reference>, reference, const reference&>`. -/
def yielded (a : GeneratorArgs) : QualType :=
  conditional (isReference a.reference) a.reference (addLvalueRef (addConst a.reference))

/-- [coro.generator.class]/1: `RRef` denotes `remove_reference_t<reference>&&`
if *reference* is a reference type, and *reference* otherwise. -/
def rref (a : GeneratorArgs) : QualType :=
  if isReference a.reference then addRvalueRef (removeReference a.reference) else a.reference

/-- [coro.generator.promise] synopsis: the type of the exposition-only member
`value_` is `add_pointer_t<yielded>`. -/
def promiseValueMemberType (a : GeneratorArgs) : QualType := addPointer a.yielded

/-- [coro.generator.iterator] synopsis: `iterator::value_type` is *value*. -/
def iteratorValueType (a : GeneratorArgs) : QualType := a.value

end GeneratorArgs

/-! ## Entities owned by other subclauses, as parameters -/

/-- Type-level facts that [coro.generator] refers to but that are defined
elsewhere in the draft. Each field names its owning subclause. -/
structure TypeEnv where
  /-- [allocator.traits.types]: `allocator_traits<A>::pointer`. -/
  allocatorPointer : QualType → QualType
  /-- [allocator.traits.types]: `allocator_traits<A>::rebind_alloc<U>`. -/
  rebindAlloc : QualType → QualType → QualType
  /-- [allocator.requirements]: the type meets the *Cpp17Allocator*
  requirements. -/
  meetsAllocatorRequirements : QualType → Prop
  /-- [concept.copyconstructible]: the type models `copy_constructible`. -/
  copyConstructible : QualType → Prop
  /-- [concept.commonref]: `common_reference_with<T, U>` is modeled. -/
  commonReferenceWith : QualType → QualType → Prop
  /-- [concept.constructible]: `constructible_from<T, Arg>`. -/
  constructibleFrom : QualType → QualType → Prop
  /-- [concept.convertible]: `convertible_to<From, To>`. -/
  convertibleTo : QualType → QualType → Prop
  /-- [concept.default.init]: `default_initializable<T>`. -/
  defaultInitializable : QualType → Prop
  /-- [meta.unary.prop]: `is_nothrow_copy_constructible_v<T>`. -/
  nothrowCopyConstructible : QualType → Bool
  /-- [range.refinements]: the type models `ranges::input_range`. -/
  inputRange : QualType → Prop
  /-- [range.range]: `ranges::range_reference_t<R>`. -/
  rangeReference : QualType → QualType
  /-- [support.types.layout]: `ptrdiff_t`, an implementation-defined signed
  integer type. -/
  ptrdiffT : Fundamental
  ptrdiffT_signed : ptrdiffT.isSignedInteger = true
  /-- [default.allocator]: the type `allocator<void>`. -/
  stdAllocatorVoid : QualType

/-! ## [coro.generator.class] paragraphs 1–4 -/

/-- [coro.generator.class]/1, first bullet: if `Allocator` is not `void`,
`allocator_traits<Allocator>::pointer` is a pointer type. -/
def mandatesAllocatorPointer (env : TypeEnv) (a : GeneratorArgs) : Prop :=
  isExactlyVoid a.Allocator = false → (env.allocatorPointer a.Allocator).ty.isPointer = true

/-- [coro.generator.class]/1, second bullet: *value* is a cv-unqualified
object type. -/
def mandatesValue (a : GeneratorArgs) : Prop :=
  a.value.cv = {} ∧ a.value.ty.isObjectType = true

/-- [coro.generator.class]/1, third bullet: *reference* is either a reference
type, or a cv-unqualified object type that models `copy_constructible`. -/
def mandatesReference (env : TypeEnv) (a : GeneratorArgs) : Prop :=
  isReference a.reference = true ∨
    (a.reference.cv = {} ∧ a.reference.ty.isObjectType = true ∧
      env.copyConstructible a.reference)

/-- [coro.generator.class]/1, fourth bullet: each of
`common_reference_with<reference&&, value&>`,
`common_reference_with<reference&&, RRef&&>` and
`common_reference_with<RRef&&, const value&>` is modeled. -/
def mandatesCommonReference (env : TypeEnv) (a : GeneratorArgs) : Prop :=
  env.commonReferenceWith (addRvalueRef a.reference) (addLvalueRef a.value) ∧
  env.commonReferenceWith (addRvalueRef a.reference) (addRvalueRef a.rref) ∧
  env.commonReferenceWith (addRvalueRef a.rref) (addLvalueRef (addConst a.value))

/-- [coro.generator.class]/1: the *Mandates* of `generator<Ref, Val, Allocator>`;
a specialization that violates them is ill-formed ([structure.specifications]). -/
def mandates (env : TypeEnv) (a : GeneratorArgs) : Requirement where
  holds := mandatesAllocatorPointer env a ∧ mandatesValue a ∧ mandatesReference env a ∧
    mandatesCommonReference env a
  onViolation := .illFormed

/-- [coro.generator.class]/2: if `Allocator` is not `void`, it shall meet the
*Cpp17Allocator* requirements. -/
def allocatorRequirement (env : TypeEnv) (a : GeneratorArgs) : Prop :=
  isExactlyVoid a.Allocator = false → env.meetsAllocatorRequirements a.Allocator

/-- [coro.generator.class]/2 with [res.on.functions]/2: instantiating
`generator` with an `Allocator` that does not meet the requirements has
undefined behavior. -/
def allocatorRequirementBehavior (requirementMet : Bool) : BehaviorClass :=
  if requirementMet then .defined else .undefined

/-- Range-related concepts that [coro.generator.class] speaks about
([range.range], [range.view], [range.refinements], [concepts.object]). -/
inductive RangeConcept where
  | range | inputRange | view | movable | copyable | forwardRange | commonRange
  deriving Repr, DecidableEq

/-- Concept implications used below: `view` subsumes `range` and `movable`
([range.view]); `input_range` and `forward_range` subsume `range`,
`forward_range` subsumes `input_range` ([range.refinements]); `copyable`
subsumes `movable` ([concepts.object]). -/
def RangeConcept.implies : RangeConcept → List RangeConcept
  | .view => [.range, .movable]
  | .inputRange => [.range]
  | .forwardRange => [.inputRange, .range]
  | .copyable => [.movable]
  | .commonRange => [.range]
  | .range | .movable => []

/-- [coro.generator.class]/3: specializations of `generator` model `view` and
`input_range` (and hence what those subsume). The synopsis excludes the
others listed: the copy constructor is deleted (not `copyable`), *iterator*
is move-only (not a `forward_range`), and `end()` returns
`default_sentinel_t`, which is not the iterator type (not a `common_range`). -/
def generatorModels : RangeConcept → Bool
  | .view | .inputRange | .range | .movable => true
  | .copyable | .forwardRange | .commonRange => false

/-- [coro.generator.class]/3: `view` and `input_range` are modeled. -/
theorem generatorModels_view_inputRange :
    generatorModels .view = true ∧ generatorModels .inputRange = true := ⟨rfl, rfl⟩

/-- [coro.generator.class]/3: the set of modeled concepts is closed under
concept subsumption. -/
theorem generatorModels_closed (c d : RangeConcept) (hc : generatorModels c = true)
    (hd : d ∈ c.implies) : generatorModels d = true := by
  cases c <;> cases d <;> revert hc hd <;> decide

/-- [coro.generator.class]/4: the behavior of a program that adds a
specialization for `generator` is undefined. `addsSpecialization` records
whether the program declares an explicit or partial specialization of
`std::generator`. -/
def specializationBehavior (addsSpecialization : Bool) : BehaviorClass :=
  if addsSpecialization then .undefined else .defined

/-- [coro.generator.class]/4. -/
theorem specializationBehavior_undefined : specializationBehavior true = .undefined := rfl

/-! ## Properties and examples of *value*, *reference*, `yielded` -/

/-- [coro.generator.class] synopsis: `yielded` is a reference type whenever
*reference* is referenceable (as [coro.generator.class]/1 requires: it is a
reference type or an object type). -/
theorem yielded_isReference (a : GeneratorArgs) (h : isReferenceable a.reference = true) :
    isReference a.yielded = true := by
  unfold GeneratorArgs.yielded conditional
  split
  · assumption
  · rename_i hr
    revert h hr
    generalize a.reference = r
    cases r with
    | mk cv ty =>
      cases ty <;>
        simp [isReference, isReferenceable, addLvalueRef, addConst, QualType.ty, QualType.addCV,
          CppType.isReference, CppType.isFunction, QualType.cv] <;>
        (intros; split <;> simp_all)

/-- [coro.generator.class] synopsis: when `Val` is `void`, *value* is
`remove_cvref_t<Ref>` and so is cv-unqualified. -/
theorem value_cv_of_void (a : GeneratorArgs) (h : isVoid a.Val = true) : a.value.cv = {} := by
  simp [GeneratorArgs.value, conditional, h, removeCVRef, QualType.removeCV, QualType.cv]

/-- [coro.generator.class] synopsis: when `Val` is not `void`, *value* is
`Val` and *reference* is `Ref`. -/
theorem value_reference_of_nonvoid (a : GeneratorArgs) (h : isVoid a.Val = false) :
    a.value = a.Val ∧ a.reference = a.Ref := by
  simp [GeneratorArgs.value, GeneratorArgs.reference, conditional, h]

section Examples

private def intT : QualType := .mk {} (.fundamental .int)
private def constIntT : QualType := .mk .c (.fundamental .int)
private def lref (q : QualType) : QualType := .mk {} (.reference .lvalue q)
private def rvref (q : QualType) : QualType := .mk {} (.reference .rvalue q)
private def stringT : QualType := .mk {} (.class_ ⟨1⟩)
private def stringViewT : QualType := .mk {} (.class_ ⟨2⟩)

/-- `generator<int>` ([coroutine.generator.overview]/2 example): *value* is
`int`, *reference* is `int&&`, `yielded` is `int&&`. -/
example : (GeneratorArgs.mk intT voidT voidT).value = intT := rfl
example : (GeneratorArgs.mk intT voidT voidT).reference = rvref intT := rfl
example : (GeneratorArgs.mk intT voidT voidT).yielded = rvref intT := rfl
example : (GeneratorArgs.mk intT voidT voidT).rref = rvref intT := rfl
example : (GeneratorArgs.mk intT voidT voidT).promiseValueMemberType =
    .mk {} (.pointer intT) := rfl

/-- `generator<const int&>`: *value* is `int`, *reference* and `yielded` are
`const int&`, `RRef` is `const int&&`. -/
example : (GeneratorArgs.mk (lref constIntT) voidT voidT).value = intT := rfl
example : (GeneratorArgs.mk (lref constIntT) voidT voidT).reference = lref constIntT := rfl
example : (GeneratorArgs.mk (lref constIntT) voidT voidT).yielded = lref constIntT := rfl
example : (GeneratorArgs.mk (lref constIntT) voidT voidT).rref = rvref constIntT := rfl

/-- `generator<string_view, string>`: *value* is `string`, *reference* is
`string_view` (not a reference), `yielded` is `const string_view&`, `RRef` is
`string_view`. -/
example : (GeneratorArgs.mk stringViewT stringT voidT).value = stringT := rfl
example : (GeneratorArgs.mk stringViewT stringT voidT).reference = stringViewT := rfl
example : (GeneratorArgs.mk stringViewT stringT voidT).yielded =
    lref (.mk .c (.class_ ⟨2⟩)) := rfl
example : (GeneratorArgs.mk stringViewT stringT voidT).rref = stringViewT := rfl

/-- `pmr::generator<int>` only changes the allocator argument. -/
example : (pmrGenerator stringT intT).yielded = (GeneratorArgs.mk intT voidT voidT).yielded := rfl

end Examples

/-! ## [coro.generator.promise] synopsis: the `yield_value` overload set -/

/-- [coro.generator.promise] synopsis: the five `yield_value` overloads, with
the template arguments that the constraints mention: the other generator's
arguments `R2, V2, Alloc2`, or the range type `R`. -/
inductive YieldOverload where
  /-- `suspend_always yield_value(yielded val) noexcept` -/
  | value
  /-- `auto yield_value(const remove_reference_t<yielded>& lval)` -/
  | lvalueCopy
  /-- `yield_value(elements_of<generator<R2, V2, Alloc2>&&, Unused>) noexcept` -/
  | generatorRvalue (other : GeneratorArgs)
  /-- `yield_value(elements_of<generator<R2, V2, Alloc2>&, Unused>) noexcept` -/
  | generatorLvalue (other : GeneratorArgs)
  /-- `yield_value(elements_of<R, Alloc>)` -/
  | range (R : QualType)

namespace YieldOverload

/-- [coro.generator.promise] synopsis: the *requires-clause* of each
`yield_value` overload. -/
def constraints (env : TypeEnv) (a : GeneratorArgs) : YieldOverload → Prop
  | .value => True
  | .lvalueCopy =>
      isRvalueReference a.yielded = true ∧
      env.constructibleFrom (removeCVRef a.yielded)
        (addLvalueRef (addConst (removeReference a.yielded)))
  | .generatorRvalue other | .generatorLvalue other => other.yielded = a.yielded
  | .range R => env.inputRange R ∧ env.convertibleTo (env.rangeReference R) a.yielded

/-- [coro.generator.promise] synopsis: which overloads are declared
`noexcept`. -/
def isNoexcept : YieldOverload → Bool
  | .value | .generatorRvalue _ | .generatorLvalue _ => true
  | .lvalueCopy | .range _ => false

/-- [coro.generator.promise] synopsis: the type of the function parameter that
receives the operand, where it is not an `elements_of` specialization. -/
def operandParameterType (a : GeneratorArgs) : YieldOverload → Option QualType
  | .value => some a.yielded
  | .lvalueCopy => some (addLvalueRef (addConst (removeReference a.yielded)))
  | _ => none

/-- [coro.generator.promise]/9, /12, /14 (and [expr.yield] for the first
overload, whose awaitable is `suspend_always`): a *yield-expression* that
calls `yield_value` has type `void`. -/
def yieldExpressionType : YieldOverload → QualType
  | .value | .lvalueCopy | .generatorRvalue _ | .generatorLvalue _ | .range _ => voidT

end YieldOverload

/-- For `generator<int>` the copying overload takes `const int&`. -/
example : YieldOverload.operandParameterType (GeneratorArgs.mk intT voidT voidT) .lvalueCopy =
    some (lref constIntT) := rfl

/-! ## [coro.generator.iterator] synopsis -/

/-- [coro.generator.iterator] synopsis: `iterator::difference_type` is
`ptrdiff_t`. -/
def iteratorDifferenceType (env : TypeEnv) : QualType := .mk {} (.fundamental env.ptrdiffT)

/-- [coro.generator.iterator] synopsis: the exception specification of
`operator*` is `noexcept(is_nothrow_copy_constructible_v<reference>)`. -/
def iteratorDerefNoexcept (env : TypeEnv) (a : GeneratorArgs) : Bool :=
  env.nothrowCopyConstructible a.reference

end CppStd.Ranges.Part09
