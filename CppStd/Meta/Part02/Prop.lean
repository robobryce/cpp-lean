import CppStd.Meta.Part02.Cat

/-!
# Type properties ([meta.unary.prop])
-/

namespace CppStd.Meta.Part02

/-! ## [meta.unary.prop]/1-3: implementation latitude -/

/-- [meta.unary.prop]/2: it is unspecified whether the library defines full or
partial specializations of any of the templates of [meta.unary.prop]. -/
def librarySpecializationsUnspecified (L : Lang) (X : UnaryTrait) : BehaviorClass :=
  .unspecified

/-- [meta.unary.prop]/3: instantiating a template of [meta.unary.prop] with a
class template specialization may cause its implicit instantiation if and only
if the semantics of the template require a complete type. -/
structure TraitInstantiation (L : Lang) where
  /-- Whether the implementation instantiates `X` with `T`. -/
  instantiates : (X : UnaryTrait) → QualType → Bool
  /-- `T` is a specialization of a class template. -/
  isTemplateSpecialization : QualType → Bool
  iff_instantiates : ∀ {X T}, isTemplateSpecialization T = true →
    (instantiates X T = true ↔ X.needsComplete T = true)

/-- [meta.unary.prop]/3: an implementation that instantiates exactly when the
trait needs a complete type. -/
def TraitInstantiation.mkStd (L : Lang) (isSpec : QualType → Bool) : TraitInstantiation L :=
  { instantiates := fun X T => X.needsComplete T, isTemplateSpecialization := isSpec,
    iff_instantiates := fun _ => Iff.rfl }

/-! ## Traits that need a complete argument -/

/-- The semantics of a trait whose precondition is "complete type, cv `void`, or
array of unknown bound" require completeness unless `T` is cv `void` or of
unknown bound. -/
def needsCompleteUnlessVoidOrUnbounded (T : QualType) : Bool := !isCvVoid T && !isUnboundedArray T

/-- The semantics of a trait whose precondition is "complete type or cv `void`"
require completeness unless `T` is cv `void`. -/
def needsCompleteUnlessVoid (T : QualType) : Bool := !isCvVoid T

/-! ## The type properties of Table [meta.unary.prop] -/

section Traits
variable (L : Lang)

/-- [meta.unary.prop] `is_const<T>`: `T` is const-qualified. -/
@[simp] def isConst : UnaryTrait :=
  { value := fun T => T.cv.const }

/-- [meta.unary.prop] `is_volatile<T>`. -/
@[simp] def isVolatile : UnaryTrait :=
  { value := fun T => T.cv.volatile }

/-- [term.trivially.copyable.type]: a scalar type, an array of trivially
copyable type, or a class type whose copy operations are all trivial
(recorded by the environment for class types). -/
def triviallyCopyable (L : Lang) : QualType → Bool
  | .mk _ (.class_ c) => (L.E.cls c).isTriviallyCopyable
  | .mk _ (.array e _) => triviallyCopyable L e
  | .mk _ t => t.isScalar

/-- [meta.unary.prop] `is_trivially_copyable<T>`. -/
@[simp] def isTriviallyCopyable : UnaryTrait :=
  { value := triviallyCopyable L
    pre := RemoveAllExtentsCompleteOrVoid L.E
    needsComplete := needsCompleteUnlessVoid }

def standardLayout (L : Lang) : QualType → Bool
  | .mk _ (.class_ c) => (L.E.cls c).isStandardLayout
  | .mk _ (.array e _) => standardLayout L e
  | T => T.ty.isScalar

/-- [meta.unary.prop] `is_standard_layout<T>` ([term.standard.layout.type]). -/
@[simp] def isStandardLayout : UnaryTrait :=
  { value := standardLayout L
    pre := RemoveAllExtentsCompleteOrVoid L.E
    needsComplete := needsCompleteUnlessVoid }

/-- [class.prop] etc.: `is_empty<B>` is false for `B` not empty; a class is
empty ([meta.unary.prop] `is_empty`) if it is a non-union class with no
non-static data members other than zero-size subobjects, no virtual member
functions, no virtual base classes, and all bases `B` have `is_empty_v<B>`. -/
def isEmptyClass (L : Lang) : Nat → EntityId → Bool
  | 0, _ => false
  | d + 1, c =>
    let info := L.E.cls c
    !info.isUnion && !info.hasNonZeroSizeDataMember && !info.hasVirtualMemberFunction &&
      !(info.bases.any (·.virtual)) && info.bases.all fun b => isEmptyClass L d b.cls

/-- [meta.unary.prop] `is_empty<T>`. The depth bound makes the recursion on the
(acyclic) class hierarchy well-founded; a class is empty iff it is empty at
depth `n` for the length `n` of its longest base chain. -/
def isEmptyDepth (L : Lang) (d : Nat) : UnaryTrait :=
  { value := fun T => match T.ty with
      | .class_ c => isEmptyClass L d c
      | _ => false
    pre := CompleteIfNonUnionClass L.E
    needsComplete := L.E.isClass }

/-- [meta.unary.prop] `is_polymorphic<T>` ([class.virtual]). -/
@[simp] def isPolymorphic : UnaryTrait :=
  { value := fun T => (L.E.classInfo T).map (·.isPolymorphic) |>.getD false
    pre := CompleteIfNonUnionClass L.E
    needsComplete := L.E.isClass }

/-- [meta.unary.prop] `is_abstract<T>` ([class.abstract]). -/
@[simp] def isAbstract : UnaryTrait :=
  { value := fun T => (L.E.classInfo T).map (·.isAbstract) |>.getD false
    pre := CompleteIfNonUnionClass L.E
    needsComplete := L.E.isClass }

/-- [meta.unary.prop] `is_final<T>` ([class.pre]); a union is a class type that
can be marked `final`. -/
@[simp] def isFinal : UnaryTrait :=
  { value := fun T => (L.E.classInfo T).map (·.isFinal) |>.getD false
    pre := CompleteIfClass L.E
    needsComplete := L.E.isAnyClass }

/-- [meta.unary.prop] `is_aggregate<T>` ([dcl.init.aggr]). -/
@[simp] def isAggregate : UnaryTrait :=
  { value := fun T => (L.E.classInfo T).map (·.isAggregate) |>.getD false
    pre := ArrayOrCompleteOrVoid L.E
    needsComplete := needsCompleteUnlessVoid }

def structural (L : Lang) : QualType → Bool
  | .mk _ (.class_ c) => (L.E.cls c).isStructural
  | .mk _ (.array e _) => structural L e
  | T => T.ty.isScalar

/-- [meta.unary.prop] `is_structural<T>` ([term.structural.type]). -/
@[simp] def isStructural : UnaryTrait :=
  { value := structural L
    pre := RemoveAllExtentsCompleteOrVoid L.E
    needsComplete := needsCompleteUnlessVoid }

/-- Signedness of arithmetic types: `T(-1) < T(0)` for the arithmetic types,
as determined by the implementation ([basic.fundamental]). -/
structure SignFacts where
  /-- Widths and signedness of the integer types. -/
  impl : Implementation
  /-- A floating-point type can represent negative values (`-1 < 0`). -/
  fpNegative : Fundamental → Bool
  /-- Signed integer types represent `-1`, so `-1 < 0`. -/
  signedNegative : ∀ f, f.isSignedInteger = true → f ≠ .bool → impl.isSigned f = true
  /-- Unsigned integer types do not represent `-1`; `T(-1)` wraps to the
  maximum, so `-1 < 0` is false. -/
  unsignedNotNegative : ∀ f, f.isUnsignedInteger = true → impl.isSigned f = false

/-- `T(-1) < T(0)` for an arithmetic type `T` ([meta.unary.prop] `is_signed`). -/
def minusOneLessZero (S : SignFacts) (T : QualType) : Bool :=
  match T.ty with
  | .fundamental f =>
    if f.isFloatingPoint then S.fpNegative f
    else if f = .bool then false  -- `bool(-1)` is `true`, `bool(0)` is `false`
    else S.impl.isSigned f
  | _ => false

/-- [meta.unary.prop] `is_signed<T>`: if `is_arithmetic_v<T>`, the result of
`T(-1) < T(0)`; otherwise `false`. -/
def isSigned (S : SignFacts) : UnaryTrait :=
  { value := fun T => if (isArithmetic L.E).value T then minusOneLessZero S T else false }

/-- `T(0) < T(-1)` for an arithmetic type `T`. -/
def zeroLessMinusOne (S : SignFacts) (T : QualType) : Bool :=
  match T.ty with
  | .fundamental f =>
    if f = .bool then true  -- `bool(0)` is `false`, `bool(-1)` is `true`
    else if f.isFloatingPoint then S.fpNegative f
    else !(S.impl.isSigned f)
  | _ => false

/-- [meta.unary.prop] `is_unsigned<T>`: if `is_arithmetic_v<T>`, the result of
`T(0) < T(-1)`; otherwise `false`. -/
def isUnsigned (S : SignFacts) : UnaryTrait :=
  { value := fun T => if (isArithmetic L.E).value T then zeroLessMinusOne S T else false }

/-- [meta.unary.prop] `is_bounded_array<T>`. -/
@[simp] def isBoundedArrayTrait : UnaryTrait :=
  { value := isBoundedArray }

/-- [meta.unary.prop] `is_unbounded_array<T>`. -/
@[simp] def isUnboundedArrayTrait : UnaryTrait :=
  { value := isUnboundedArray }

/-- [meta.unary.prop] `is_scoped_enum<T>` ([dcl.enum]). -/
@[simp] def isScopedEnum : UnaryTrait :=
  { value := L.E.isScopedEnum }

/-- [meta.unary.prop] /9 `is_constructible<T, Args...>`: `false` for a function
type or cv `void` `T`, otherwise `T t(declval<Args>()...)` is well-formed. -/
@[simp] def isConstructible : VariadicTrait :=
  { value := fun T Args =>
      match T.ty with
      | .function _ _ _ _ _ _ => false
      | .fundamental .void => false
      | _ => L.wf (constructStmt T Args)
    pre := fun T Args => CompleteOrVoidOrUnbounded L.E T ∧ AllCompleteOrVoidOrUnbounded L.E Args
    needsComplete := fun T => needsCompleteUnlessVoidOrUnbounded T }

/-- [meta.unary.prop] `is_default_constructible<T>` is `is_constructible_v<T>`. -/
@[simp] def isDefaultConstructible : UnaryTrait :=
  { value := fun T => (isConstructible L).value T []
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [defns.referenceable] guard: a trait defined "for a referenceable type `T`"
yields `false` otherwise. -/
def ifReferenceable (f : QualType → Bool) (T : QualType) : Bool :=
  if referenceable T then f T else false

/-- [meta.unary.prop] `is_copy_constructible<T>`: for a referenceable type `T`,
`is_constructible_v<T, const T&>`, otherwise `false`. -/
@[simp] def isCopyConstructible : UnaryTrait :=
  { value := ifReferenceable fun T => (isConstructible L).value T [.mk {} (.reference .lvalue (.mk CV.c (removeReference T).ty))]
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_move_constructible<T>`. -/
@[simp] def isMoveConstructible : UnaryTrait :=
  { value := ifReferenceable fun T => (isConstructible L).value T [.mk {} (.reference .rvalue (removeReference T))]
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_assignable<T, U>`: `declval<T>() = declval<U>()` is
well-formed as an unevaluated operand. -/
@[simp] def isAssignable : BinaryTrait :=
  { value := fun T U => L.wf (.expr (.assign (declvalE T) (declvalE U)))
    pre := fun T U => CompleteOrVoidOrUnbounded L.E T ∧ CompleteOrVoidOrUnbounded L.E U }

/-- [meta.unary.prop] `is_copy_assignable<T>`: for a referenceable `T`,
`is_assignable_v<T&, const T&>`. -/
@[simp] def isCopyAssignable : UnaryTrait :=
  { value := ifReferenceable fun T => (isAssignable L).value (.mk {} (.reference .lvalue T))
      (.mk {} (.reference .lvalue (.mk CV.c (removeReference T).ty)))
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_move_assignable<T>`. -/
@[simp] def isMoveAssignable : UnaryTrait :=
  { value := ifReferenceable fun T => (isAssignable L).value (.mk {} (.reference .lvalue T))
      (.mk {} (.reference .rvalue (removeReference T)))
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_swappable_with<T, U>`: both `swap(declval<T>(), declval<U>())`
and `swap(declval<U>(), declval<T>())` are well-formed in an overload-resolution
context for swappable values ([swappable.requirements]). -/
@[simp] def isSwappableWith : BinaryTrait :=
  { value := fun T U => L.wf (.expr (.swap (declvalE T) (declvalE U))) &&
      L.wf (.expr (.swap (declvalE U) (declvalE T)))
    pre := fun T U => CompleteOrVoidOrUnbounded L.E T ∧ CompleteOrVoidOrUnbounded L.E U }

/-- [meta.unary.prop] `is_swappable<T>`: for a referenceable `T`,
`is_swappable_with_v<T&, T&>`. -/
@[simp] def isSwappable : UnaryTrait :=
  { value := ifReferenceable fun T => (isSwappableWith L).value (.mk {} (.reference .lvalue T)) (.mk {} (.reference .lvalue T))
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_destructible<T>`: `T` is a reference type, or a
complete object type for which `declval<U&>().~U()` is well-formed, where `U`
is `remove_all_extents_t<T>`. -/
@[simp] def isDestructible : UnaryTrait :=
  { value := fun T =>
      if T.ty.isReference then true
      else if L.E.complete T && T.ty.isObjectType then
        let U := removeAllExtents T
        L.wf (.expr (.pseudoDtor U (declvalE (.mk {} (.reference .lvalue U)))))
      else false
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_trivially_constructible<T, Args...>`: `is_constructible_v<T, Args...>`
and the variable definition calls no non-trivial operation. -/
@[simp] def isTriviallyConstructible : VariadicTrait :=
  { value := fun T Args => (isConstructible L).value T Args && L.trivial (constructStmt T Args)
    pre := fun T Args => CompleteOrVoidOrUnbounded L.E T ∧ AllCompleteOrVoidOrUnbounded L.E Args }

/-- [meta.unary.prop] `is_trivially_default_constructible<T>`. -/
@[simp] def isTriviallyDefaultConstructible : UnaryTrait :=
  { value := fun T => (isTriviallyConstructible L).value T []
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_trivially_copy_constructible<T>`. -/
@[simp] def isTriviallyCopyConstructible : UnaryTrait :=
  { value := ifReferenceable fun T => (isTriviallyConstructible L).value T [.mk {} (.reference .lvalue (.mk CV.c (removeReference T).ty))]
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_trivially_move_constructible<T>`. -/
@[simp] def isTriviallyMoveConstructible : UnaryTrait :=
  { value := ifReferenceable fun T => (isTriviallyConstructible L).value T [.mk {} (.reference .rvalue (removeReference T))]
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_trivially_assignable<T, U>`: `is_assignable_v<T, U>` and
the assignment is known to call no non-trivial operation. -/
@[simp] def isTriviallyAssignable : BinaryTrait :=
  { value := fun T U => (isAssignable L).value T U && L.trivial (.expr (.assign (declvalE T) (declvalE U)))
    pre := fun T U => CompleteOrVoidOrUnbounded L.E T ∧ CompleteOrVoidOrUnbounded L.E U }

/-- [meta.unary.prop] `is_trivially_copy_assignable<T>`. -/
@[simp] def isTriviallyCopyAssignable : UnaryTrait :=
  { value := ifReferenceable fun T => (isTriviallyAssignable L).value (.mk {} (.reference .lvalue T))
      (.mk {} (.reference .lvalue (.mk CV.c (removeReference T).ty)))
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_trivially_move_assignable<T>`. -/
@[simp] def isTriviallyMoveAssignable : UnaryTrait :=
  { value := ifReferenceable fun T => (isTriviallyAssignable L).value (.mk {} (.reference .lvalue T))
      (.mk {} (.reference .rvalue (removeReference T)))
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_trivially_destructible<T>`: `is_destructible_v<T>` and
`remove_all_extents_t<T>` is a non-class type or a class with a trivial
destructor. -/
@[simp] def isTriviallyDestructible : UnaryTrait :=
  { value := fun T => (isDestructible L).value T &&
      match (removeAllExtents T).ty with
      | .class_ c => (L.E.cls c).hasTrivialDestructor
      | _ => true
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_nothrow_constructible<T, Args...>`. -/
@[simp] def isNothrowConstructible : VariadicTrait :=
  { value := fun T Args => (isConstructible L).value T Args && L.noThrow (constructStmt T Args)
    pre := fun T Args => CompleteOrVoidOrUnbounded L.E T ∧ AllCompleteOrVoidOrUnbounded L.E Args }

/-- [meta.unary.prop] `is_nothrow_default_constructible<T>`. -/
@[simp] def isNothrowDefaultConstructible : UnaryTrait :=
  { value := fun T => (isNothrowConstructible L).value T []
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_nothrow_copy_constructible<T>`. -/
@[simp] def isNothrowCopyConstructible : UnaryTrait :=
  { value := ifReferenceable fun T => (isNothrowConstructible L).value T [.mk {} (.reference .lvalue (.mk CV.c (removeReference T).ty))]
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_nothrow_move_constructible<T>`. -/
@[simp] def isNothrowMoveConstructible : UnaryTrait :=
  { value := ifReferenceable fun T => (isNothrowConstructible L).value T [.mk {} (.reference .rvalue (removeReference T))]
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_nothrow_assignable<T, U>`. -/
@[simp] def isNothrowAssignable : BinaryTrait :=
  { value := fun T U => (isAssignable L).value T U && L.noThrow (.expr (.assign (declvalE T) (declvalE U)))
    pre := fun T U => CompleteOrVoidOrUnbounded L.E T ∧ CompleteOrVoidOrUnbounded L.E U }

/-- [meta.unary.prop] `is_nothrow_copy_assignable<T>`. -/
@[simp] def isNothrowCopyAssignable : UnaryTrait :=
  { value := ifReferenceable fun T => (isNothrowAssignable L).value (.mk {} (.reference .lvalue T))
      (.mk {} (.reference .lvalue (.mk CV.c (removeReference T).ty)))
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_nothrow_move_assignable<T>`. -/
@[simp] def isNothrowMoveAssignable : UnaryTrait :=
  { value := ifReferenceable fun T => (isNothrowAssignable L).value (.mk {} (.reference .lvalue T))
      (.mk {} (.reference .rvalue (removeReference T)))
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_nothrow_swappable_with<T, U>`. -/
@[simp] def isNothrowSwappableWith : BinaryTrait :=
  { value := fun T U => (isSwappableWith L).value T U &&
      L.noThrow (.expr (.swap (declvalE T) (declvalE U))) && L.noThrow (.expr (.swap (declvalE U) (declvalE T)))
    pre := fun T U => CompleteOrVoidOrUnbounded L.E T ∧ CompleteOrVoidOrUnbounded L.E U }

/-- [meta.unary.prop] `is_nothrow_swappable<T>`. -/
@[simp] def isNothrowSwappable : UnaryTrait :=
  { value := ifReferenceable fun T => (isNothrowSwappableWith L).value (.mk {} (.reference .lvalue T)) (.mk {} (.reference .lvalue T))
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

/-- [meta.unary.prop] `is_nothrow_destructible<T>`. -/
@[simp] def isNothrowDestructible : UnaryTrait :=
  { value := fun T => (isDestructible L).value T &&
      if T.ty.isReference then true
      else L.noThrow (.expr (.pseudoDtor (removeAllExtents T) (declvalE (.mk {} (.reference .lvalue (removeAllExtents T))))))
    pre := CompleteOrVoidOrUnbounded L.E
    needsComplete := needsCompleteUnlessVoidOrUnbounded }

def implicitLifetime (L : Lang) : QualType → Bool
  | .mk _ (.class_ c) => (L.E.cls c).isImplicitLifetime
  | .mk _ (.array e _) => implicitLifetime L e
  | T => T.ty.isScalar

/-- [meta.unary.prop] `is_implicit_lifetime<T>` ([term.implicit.lifetime.type]). -/
@[simp] def isImplicitLifetime : UnaryTrait :=
  { value := implicitLifetime L
    pre := ArrayOrCompleteOrVoid L.E
    needsComplete := needsCompleteUnlessVoid }

/-- [meta.unary.prop] `has_virtual_destructor<T>` ([class.dtor]). -/
@[simp] def hasVirtualDestructor : UnaryTrait :=
  { value := fun T => (L.E.classInfo T).map (·.hasVirtualDestructor) |>.getD false
    pre := CompleteIfNonUnionClass L.E
    needsComplete := L.E.isClass }

/-- [meta.unary.prop] /10 `has_unique_object_representations<T>`: for arrays
the result for `remove_all_extents_t<T>`, otherwise `T` is trivially copyable
and any two objects with the same value have the same object representation
(a property of scalar types that is implementation-defined, and of class types
recorded by the environment). -/
def uniqueObjectRepr (L : Lang) (U : QualType) : Bool :=
  triviallyCopyable L U &&
    match U.ty with
    | .class_ c => (L.E.cls c).hasUniqueObjectRepresentation
    | _ => L.uniqueRepr U

/-- [meta.unary.prop] /10 `has_unique_object_representations<T>`: for arrays
the result for `remove_all_extents_t<T>`, otherwise `T` is trivially copyable
and any two objects with the same value have the same object representation
(a property of scalar types that is implementation-defined, and of class types
recorded by the environment). -/
@[simp] def hasUniqueObjectRepresentations : UnaryTrait :=
  { value := fun T => uniqueObjectRepr L (removeAllExtents T)
    pre := RemoveAllExtentsCompleteOrVoid L.E
    needsComplete := needsCompleteUnlessVoid }

/-- [meta.unary.prop] `reference_constructs_from_temporary<T, U>`: `T` is a
reference type and `T t(VAL<U>);` is well-formed and binds `t` to a temporary
whose lifetime is extended. -/
@[simp] def referenceConstructsFromTemporary : BinaryTrait :=
  { value := fun T U => T.ty.isReference && L.wf (.init T (ExprList.ofList [valE U])) &&
      L.bindsTemporary (.init T (ExprList.ofList [valE U]))
    pre := fun T U => CompleteOrVoidOrUnbounded L.E T ∧ CompleteOrVoidOrUnbounded L.E U }

/-- [meta.unary.prop] `reference_converts_from_temporary<T, U>`: `T t = VAL<U>;`. -/
@[simp] def referenceConvertsFromTemporary : BinaryTrait :=
  { value := fun T U => T.ty.isReference && L.wf (.initCopy T (valE U)) &&
      L.bindsTemporary (.initCopy T (valE U))
    pre := fun T U => CompleteOrVoidOrUnbounded L.E T ∧ CompleteOrVoidOrUnbounded L.E U }

end Traits

/-! ## Consequences -/

section Consequences
variable (L : Lang)

/-- `is_constructible_v<T>` is `false` for function types and cv `void`. -/
theorem isConstructible_function_void (T : QualType) :
    (T.ty.isFunction || isCvVoid T) → (isConstructible L).value T [] = false := by
  intro h
  cases T with
  | mk c t =>
    cases t with
    | function _ _ _ _ _ _ => simp
    | fundamental f => cases f <;> simp_all [isCvVoid, CppType.isFunction]
    | _ => simp_all [isCvVoid, CppType.isFunction]

/-- The `noexcept` and `trivial` traits imply their base traits. -/
theorem nothrowConstructible_constructible (T : QualType) (Args : List QualType) :
    (isNothrowConstructible L).value T Args = true → (isConstructible L).value T Args = true := by
  simp only [isNothrowConstructible, Bool.and_eq_true]; exact fun h => h.1

theorem triviallyConstructible_constructible (T : QualType) (Args : List QualType) :
    (isTriviallyConstructible L).value T Args = true → (isConstructible L).value T Args = true := by
  simp only [isTriviallyConstructible, Bool.and_eq_true]; exact fun h => h.1

theorem nothrowAssignable_assignable (T U : QualType) :
    (isNothrowAssignable L).value T U = true → (isAssignable L).value T U = true := by
  simp only [isNothrowAssignable, Bool.and_eq_true]; exact fun h => h.1

theorem nothrowDestructible_destructible (T : QualType) :
    (isNothrowDestructible L).value T = true → (isDestructible L).value T = true := by
  simp only [isNothrowDestructible, Bool.and_eq_true]; exact fun h => h.1

/-- A trait with a "for a referenceable type `T`" clause is `false` for
non-referenceable types (functions with cv-qualifiers or ref-qualifier). -/
theorem notReferenceable_false (f : QualType → Bool) (T : QualType) (h : referenceable T = false) :
    ifReferenceable f T = false := by simp [ifReferenceable, h]

/- [meta.unary.prop]/6 example. -/
#guard (isConst).value (QualType.mk CV.cv (CppType.fundamental .int)) = true
#guard (isConst).value (QualType.mk {} (.pointer (QualType.mk CV.c (.fundamental .int)))) = false
#guard (isConst).value (QualType.mk {} (.reference .lvalue (QualType.mk CV.c (.fundamental .int)))) = false
#guard (isConst).value (QualType.mk {} (.array (QualType.mk {} (CppType.fundamental .int)) (some 3))) = false
#guard (isConst).value (QualType.mk CV.c (.array (QualType.mk {} (CppType.fundamental .int)) (some 3))) = true

/- [meta.unary.prop]/7 example. -/
#guard removeConst (QualType.mk CV.cv (.fundamental .int)) == QualType.mk CV.v (.fundamental .int)
#guard removeConst (QualType.mk CV.c (.pointer (QualType.mk CV.c (.fundamental .int)))) ==
  QualType.mk {} (.pointer (QualType.mk CV.c (.fundamental .int)))
#guard removeConst (QualType.mk {} (.reference .lvalue (QualType.mk CV.c (.fundamental .int)))) ==
  QualType.mk {} (.reference .lvalue (QualType.mk CV.c (.fundamental .int)))
#guard removeConst (QualType.mk CV.c (.array (QualType.mk {} (CppType.fundamental .int)) (some 3))) ==
  QualType.mk {} (.array (QualType.mk {} (CppType.fundamental .int)) (some 3))

/-- [meta.unary.prop]/8 example: `is_final` for `int`, `struct P final`,
`union U1`, `union U2 final`. -/
def exampleClassInfo : ClassInfo where
  isUnion := false
  complete := true
  isFinal := false
  bases := []
  hasVirtualMemberFunction := false
  hasNonZeroSizeDataMember := false
  isPolymorphic := false
  isAbstract := false
  isAggregate := false
  isStructural := false
  isTriviallyCopyable := false
  isStandardLayout := false
  isStandardLayoutStruct := false
  hasVirtualDestructor := false
  isImplicitLifetime := false
  hasTrivialDestructor := false
  hasUniqueObjectRepresentation := false

/-- `int`, `struct P final` (entity 1), `union U1` (entity 2), `union U2 final` (entity 3). -/
def exampleEnv : TypeEnv where
  cls := fun c =>
    if c.id = 1 then { exampleClassInfo with isFinal := true }
    else if c.id = 2 then { exampleClassInfo with isUnion := true }
    else { exampleClassInfo with isUnion := true, isFinal := true }
  enm := fun _ => { complete := true, isScoped := false, underlying := fund .int }

def exampleLang : Lang where
  env := exampleEnv
  wf := fun _ => true
  noThrow := fun _ => true
  trivial := fun _ => false
  bindsTemporary := fun _ => false
  typeOf := fun _ => none
  wfExpr := fun _ => true
  noThrowExpr := fun _ => true
  tupleLike := fun _ => false
  tupleSize := fun _ => none
  ptrInterconvertibleBase := fun _ _ => false
  layoutCompatible := fun _ _ => false
  uniqueRepr := fun _ => true
  alignOf := fun _ => 1
  ptrInterconvertibleMember := fun _ _ => false
  correspondingMembers := fun _ _ _ _ => false
  withinLifetime := fun _ => false
  constantSubexpression := fun _ => false
  usableInConstantExpressions := fun _ => false
  lifetimeBeganWithin := fun _ _ => false

#guard (isFinal exampleLang).value (fund .int) = false
#guard (isFinal exampleLang).value (.mk {} (.class_ ⟨1⟩)) = true
#guard (isFinal exampleLang).value (.mk {} (.class_ ⟨2⟩)) = false
#guard (isFinal exampleLang).value (.mk {} (.class_ ⟨3⟩)) = true
#guard (isUnion exampleLang.E).value (.mk {} (.class_ ⟨3⟩)) = true

/-- An empty class is empty; adding a non-zero-size data member or a virtual
member function makes it non-empty; emptiness is inherited through bases. -/
theorem isEmptyClass_empty (d : Nat) :
    isEmptyClass exampleLang (d + 1) (⟨1⟩ : EntityId) = true := by
  have h : exampleLang.E.cls (⟨1⟩ : EntityId) = { exampleClassInfo with isFinal := true } := rfl
  simp only [isEmptyClass]
  rw [h]
  simp [exampleClassInfo]

end Consequences

end CppStd.Meta.Part02
