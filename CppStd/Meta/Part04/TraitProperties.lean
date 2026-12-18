import CppStd.Meta.Part04.Common
import CppStd.Meta.Part04.Traits
import CppStd.Meta.Part04.TraitCategories
import CppStd.Meta.Part04.TraitTransform

/-!
# [meta.reflection.traits] Type properties, relationships and the trait oracle

[meta.reflection.traits]/4 (Table): each trait function returns `S::value`
(resp. a reflection of `S::type`) for the specialization `S` of its
associated class template, where the template arguments are the types
represented by the call arguments. This file derives those values from the
types: the primary and composite categories ([meta.unary.cat],
[meta.unary.comp]) and the transformations ([meta.trans]) are functions of
`CppType` alone; the type properties ([meta.unary.prop]) and relationships
([meta.rel]) that depend on class definitions or on overload resolution are
facts about the program collected in `TraitFacts`, with the "same result as"
rows of the draft's tables derived from the primitive ones.
`TraitConformance` ties the oracle of `Model` to this semantics.
-/

namespace CppStd.Meta.Part04

open Info

/-! ## The types denoted by the arguments -/

/-- The type denoted by a reflection `r` with `is_type(r)`: `T` for `^^T` or
a reflection of an alias to `T` (after `dealias`); the type of the reflection
denoted by a template-id naming a class or alias-template specialization
([meta.reflection] `is_type`, `dealias`). -/
def Model.denotedType (m : Model) (r : Info) : Option QualType :=
  match r.dealias with
  | ⟨.type q⟩ => some q
  | ⟨.templateId _ tmpl args⟩ => (m.instantiate ⟨tmpl⟩ args.toList).bind Info.qualTypeOf
  | _ => none

/-- The template arguments `T...` of the specialization `S`: the types
denoted by the call arguments, if they are all types. -/
def typesOf (m : Model) (args : List Info) : Option (List QualType) := args.mapM m.denotedType

theorem typesOf_type (m : Model) (T : QualType) : typesOf m [⟨.type T⟩] = some [T] := by
  simp [typesOf, Model.denotedType, Info.dealias]

theorem typesOf_nil (m : Model) : typesOf m [] = some [] := by simp [typesOf]

theorem typesOf_pair (m : Model) (T U : QualType) : typesOf m [⟨.type T⟩, ⟨.type U⟩] = some [T, U] := by
  simp [typesOf, Model.denotedType, Info.dealias]

theorem typesOf_alias (m : Model) (id : EntityId) (T : QualType) : typesOf m [⟨.typeAlias id (.type T)⟩] = some [T] := by
  simp [typesOf, Model.denotedType, Info.dealias]

/-- A reflection that is not a type denotes no type. -/
theorem denotedType_of_not_isType (m : Model) (r : Info) (h : isType r = false) : m.denotedType r = none := by
  rw [Model.denotedType]
  cases hD : r.dealias with
  | mk c =>
    cases c with
    | type q => simp only [isType, hD, Info.construct] at h; exact absurd h (by simp)
    | templateId z t a => simp only [isType, hD, Info.construct] at h; exact absurd h (by simp)
    | _ => rfl

/-! ## Facts about the program that the type properties query -/

/-- Facts about class and enumeration types and about overload resolution that
the type-property and relationship traits of [meta.unary.prop] and [meta.rel]
query and that `Model` does not otherwise record; each field names the
subclause owning the concept. -/
structure TraitFacts where
  /-- Whether a class is a union ([class], [basic.compound]). -/
  isUnion : EntityId → Bool
  /-- Whether a class is marked `final` ([class.pre]). -/
  isFinal : EntityId → Bool
  /-- Whether a class is polymorphic ([class.virtual]). -/
  isPolymorphic : EntityId → Bool
  /-- Whether a class type is trivially copyable ([term.trivially.copyable.type]). -/
  isTriviallyCopyableClass : EntityId → Bool
  /-- Whether a class type is standard-layout ([term.standard.layout.type]). -/
  isStandardLayoutClass : EntityId → Bool
  /-- Whether a non-union class is empty ([meta.unary.prop] `is_empty`). -/
  isEmptyClass : EntityId → Bool
  /-- Whether a class is an aggregate ([dcl.init.aggr]). -/
  isAggregateClass : EntityId → Bool
  /-- Whether a class is an implicit-lifetime class ([term.implicit.lifetime.type]). -/
  isImplicitLifetimeClass : EntityId → Bool
  /-- Whether a class has a virtual destructor ([class.dtor]). -/
  hasVirtualDestructor : EntityId → Bool
  /-- Whether a class has a trivial destructor ([class.dtor], [term.trivial.type]). -/
  hasTrivialDestructor : EntityId → Bool
  /-- Whether a class type has unique object representations ([meta.unary.prop]/4). -/
  hasUniqueObjectRepresentationsClass : EntityId → Bool
  /-- The scalar types with unique object representations; implementation-defined
  ([meta.unary.prop]/4). -/
  hasUniqueObjectRepresentationsScalar : CppType → Bool
  /-- Whether an enumeration is scoped ([dcl.enum]). -/
  isScopedEnum : EntityId → Bool
  /-- The underlying type of an enumeration ([dcl.enum]); `none` when
  incomplete. -/
  underlyingType : EntityId → Option QualType
  /-- `T(-1) < T(0)` for an arithmetic type `T` ([meta.unary.prop] `is_signed`). -/
  negOneLtZero : Fundamental → Bool
  /-- `T(0) < T(-1)` for an arithmetic type `T` (`is_unsigned`). -/
  zeroLtNegOne : Fundamental → Bool
  /-- The signed integer type with smallest rank for which `sizeof(T) ==
  sizeof(type)`, with the cv-qualifiers of `T` ([meta.trans.sign],
  [conv.rank], [expr.sizeof]). -/
  smallestSigned : QualType → QualType
  /-- The unsigned integer type with smallest rank of the size of `T`
  ([meta.trans.sign]). -/
  smallestUnsigned : QualType → QualType
  /-- Whether a class is a specialization of `reference_wrapper<X>` and `X`
  ([refwrap]). -/
  referenceWrapperOf : EntityId → Option QualType
  /-- `is_constructible_v<T, Args...>`: `T t(declval<Args>()...)` is well-formed
  ([meta.unary.prop]/3). -/
  isConstructible : QualType → List QualType → Bool
  /-- `is_trivially_constructible_v<T, Args...>`: constructible and the
  initialization calls no operation that is not trivial. -/
  isTriviallyConstructible : QualType → List QualType → Bool
  /-- `is_nothrow_constructible_v<T, Args...>`: constructible and known not to
  throw ([expr.unary.noexcept]). -/
  isNothrowConstructible : QualType → List QualType → Bool
  /-- `is_assignable_v<T, U>`: `declval<T>() = declval<U>()` is well-formed. -/
  isAssignable : QualType → QualType → Bool
  /-- `is_trivially_assignable_v<T, U>`. -/
  isTriviallyAssignable : QualType → QualType → Bool
  /-- `is_nothrow_assignable_v<T, U>`. -/
  isNothrowAssignable : QualType → QualType → Bool
  /-- `is_swappable_with_v<T, U>`: both `swap(declval<T>(), declval<U>())`
  expressions are well-formed ([swappable.requirements]). -/
  isSwappableWith : QualType → QualType → Bool
  /-- `is_nothrow_swappable_with_v<T, U>`. -/
  isNothrowSwappableWith : QualType → QualType → Bool
  /-- `is_destructible_v<T>`. -/
  isDestructible : QualType → Bool
  /-- `is_nothrow_destructible_v<T>`. -/
  isNothrowDestructible : QualType → Bool
  /-- `reference_constructs_from_temporary_v<T, U>`: `T t = VAL<U>;` binds a
  temporary ([meta.unary.prop]). -/
  referenceConstructsFromTemporary : QualType → QualType → Bool
  /-- `reference_converts_from_temporary_v<T, U>`. -/
  referenceConvertsFromTemporary : QualType → QualType → Bool
  /-- `is_nothrow_convertible_v<From, To>`: convertible and the conversion is
  known not to throw ([meta.rel]). -/
  isNothrowConvertible : CppType → CppType → Bool
  /-- `is_layout_compatible_v<T, U>` ([term.layout.compatible.type]). -/
  isLayoutCompatible : QualType → QualType → Bool
  /-- Whether each object of `Derived` is pointer-interconvertible with its
  `Base` subobject and `Derived` is unambiguously derived from `Base`
  ([basic.compound], [meta.rel]). -/
  isPointerInterconvertibleBaseOf : EntityId → EntityId → Bool
  /-- `is_invocable_v<F, Args...>`: `INVOKE(declval<F>(), declval<Args>()...)`
  is well-formed ([func.require]). -/
  isInvocable : QualType → List QualType → Bool
  /-- `is_nothrow_invocable_v<F, Args...>`. -/
  isNothrowInvocable : QualType → List QualType → Bool
  /-- The result of `INVOKE(declval<F>(), declval<Args>()...)` is implicitly
  convertible to `R` (for `INVOKE<R>`, [func.require]). -/
  invokeResultConvertible : QualType → QualType → List QualType → Bool
  /-- `std::common_type<T...>::type`, if the specialization has a member `type`
  ([meta.trans.other]). -/
  commonType : List QualType → Option QualType
  /-- `std::common_reference<T...>::type`, if any. -/
  commonReference : List QualType → Option QualType
  /-- `decltype(INVOKE(declval<F>(), declval<Args>()...))` when the expression is
  well-formed (`invoke_result`, [meta.trans.other]). -/
  invokeResultType : QualType → List QualType → Option QualType
  /-- `std::tuple_size<T>::value` for `dealias(type)`; `none` when absent
  ([tuple.helper], [meta.reflection.traits]/10). -/
  tupleSize : QualType → Option Nat
  /-- `std::tuple_element<I, T>::type`; `none` when absent
  ([meta.reflection.traits]/11). -/
  tupleElement : Nat → QualType → Option QualType
  /-- `std::variant_size<T>::value`; `none` when absent ([variant.helper],
  [meta.reflection.traits]/12). -/
  variantSize : QualType → Option Nat
  /-- `std::variant_alternative<I, T>::type`; `none` when absent
  ([meta.reflection.traits]/13). -/
  variantAlternative : Nat → QualType → Option QualType
  /-- `std::type_order<T1, T2>::value` ([meta.rqmts], [meta.reflection.traits]/14). -/
  typeOrder : QualType → QualType → Ordering
  deriving Inhabited

/-! ## Reference and value forms used by the derived traits -/

/-- `const T&` for a referenceable non-reference `T`. -/
def constLvalueRef (T : QualType) : QualType :=
  .mk {} (.reference .lvalue (.mk (T.cv.union CV.c) T.ty))

/-- `T&` for a referenceable non-reference `T`. -/
def lvalueRef (T : QualType) : QualType := .mk {} (.reference .lvalue T)

/-- `T&&` for a referenceable non-reference `T`. -/
def rvalueRef (T : QualType) : QualType := .mk {} (.reference .rvalue T)

/-- [defns.referenceable]: whether the "for a referenceable type `T`" clause
of the property tables applies to `T`. -/
def referenceable (T : QualType) : Bool := isReferenceable T.ty

/-! ## Primary categories and composite categories -/

/-- The primary category a boolean trait of [meta.unary.cat] tests;
`none` for composite, property and relationship traits. -/
def BoolTrait.primary? : BoolTrait → Option PrimaryCategory
  | .IsVoidType => some .void
  | .IsNullPointerType => some .nullPointer
  | .IsIntegralType => some .integral
  | .IsFloatingPointType => some .floatingPoint
  | .IsArrayType => some .array
  | .IsPointerType => some .pointer
  | .IsLvalueReferenceType => some .lvalueReference
  | .IsRvalueReferenceType => some .rvalueReference
  | .IsMemberObjectPointerType => some .memberObjectPointer
  | .IsMemberFunctionPointerType => some .memberFunctionPointer
  | .IsEnumType => some .enum
  | .IsUnionType => some .union
  | .IsClassType => some .class_
  | .IsFunctionType => some .function
  | .IsReflectionType => some .reflection
  | _ => none

/-- Every primary category is the category of exactly one boolean trait. -/
theorem BoolTrait.primary?_injective (t t' : BoolTrait) (c : PrimaryCategory)
    (h : t.primary? = some c) (h' : t'.primary? = some c) : t = t' := by
  cases t <;> cases t' <;>
    simp_all [BoolTrait.primary?] <;>
    exact absurd (h.trans h'.symm) (by decide)


/-! ## Type properties ([meta.unary.prop]) -/

/-- `S::value` of the unary type-property traits for the type `T`
([meta.unary.prop], Table), derived from `T` and the facts `f`. -/
def unaryValue (m : Model) (f : TraitFacts) : BoolTrait → QualType → Bool
  | .IsReferenceType, T => isReferenceType T
  | .IsArithmeticType, T => isArithmeticType T
  | .IsFundamentalType, T => isFundamentalType T
  | .IsObjectType, T => isObjectType T
  | .IsScalarType, T => isScalarType T
  | .IsCompoundType, T => isCompoundType T
  | .IsMemberPointerType, T => isMemberPointerType T
  | .IsConstType, T => isConstType T
  | .IsVolatileType, T => isVolatileType T
  | .IsTriviallyCopyableType, T =>
    match removeAllExtents T with
    | .mk _ (.class_ c) => f.isTriviallyCopyableClass c
    | U => isScalarType U
  | .IsStandardLayoutType, T =>
    match removeAllExtents T with
    | .mk _ (.class_ c) => f.isStandardLayoutClass c
    | U => isScalarType U
  | .IsEmptyType, T =>
    match T with
    | .mk _ (.class_ c) => !f.isUnion c && f.isEmptyClass c
    | _ => false
  | .IsPolymorphicType, T =>
    match T with
    | .mk _ (.class_ c) => f.isPolymorphic c
    | _ => false
  | .IsAbstractType, T =>
    match T with
    | .mk _ (.class_ c) => m.isAbstract c
    | _ => false
  | .IsFinalType, T =>
    match T with
    | .mk _ (.class_ c) => f.isFinal c
    | _ => false
  | .IsAggregateType, T =>
    match T with
    | .mk _ (.class_ c) => f.isAggregateClass c
    | .mk _ (.array _ _) => true
    | _ => false
  | .IsStructuralType, T => m.isStructuralType T
  | .IsSignedType, T =>
    match T with
    | .mk _ (.fundamental ft) => ft.isArithmetic && f.negOneLtZero ft
    | _ => false
  | .IsUnsignedType, T =>
    match T with
    | .mk _ (.fundamental ft) => ft.isArithmetic && f.zeroLtNegOne ft
    | _ => false
  | .IsBoundedArrayType, T =>
    match T with
    | .mk _ (.array _ (some _)) => true
    | _ => false
  | .IsUnboundedArrayType, T =>
    match T with
    | .mk _ (.array _ none) => true
    | _ => false
  | .IsScopedEnumType, T =>
    match T with
    | .mk _ (.enum e) => f.isScopedEnum e
    | _ => false
  | .IsDefaultConstructibleType, T => f.isConstructible T []
  | .IsCopyConstructibleType, T => referenceable T && f.isConstructible T [constLvalueRef T]
  | .IsMoveConstructibleType, T => referenceable T && f.isConstructible T [rvalueRef T]
  | .IsCopyAssignableType, T => referenceable T && f.isAssignable (lvalueRef T) (constLvalueRef T)
  | .IsMoveAssignableType, T => referenceable T && f.isAssignable (lvalueRef T) (rvalueRef T)
  | .IsSwappableType, T => referenceable T && f.isSwappableWith (lvalueRef T) (lvalueRef T)
  | .IsDestructibleType, T => f.isDestructible T
  | .IsTriviallyDefaultConstructibleType, T => f.isTriviallyConstructible T []
  | .IsTriviallyCopyConstructibleType, T => referenceable T && f.isTriviallyConstructible T [constLvalueRef T]
  | .IsTriviallyMoveConstructibleType, T => referenceable T && f.isTriviallyConstructible T [rvalueRef T]
  | .IsTriviallyCopyAssignableType, T => referenceable T && f.isTriviallyAssignable (lvalueRef T) (constLvalueRef T)
  | .IsTriviallyMoveAssignableType, T => referenceable T && f.isTriviallyAssignable (lvalueRef T) (rvalueRef T)
  | .IsTriviallyDestructibleType, T =>
    f.isDestructible T &&
      match removeAllExtents T with
      | .mk _ (.class_ c) => f.hasTrivialDestructor c
      | _ => true
  | .IsNothrowDefaultConstructibleType, T => f.isNothrowConstructible T []
  | .IsNothrowCopyConstructibleType, T => referenceable T && f.isNothrowConstructible T [constLvalueRef T]
  | .IsNothrowMoveConstructibleType, T => referenceable T && f.isNothrowConstructible T [rvalueRef T]
  | .IsNothrowCopyAssignableType, T => referenceable T && f.isNothrowAssignable (lvalueRef T) (constLvalueRef T)
  | .IsNothrowMoveAssignableType, T => referenceable T && f.isNothrowAssignable (lvalueRef T) (rvalueRef T)
  | .IsNothrowSwappableType, T => referenceable T && f.isNothrowSwappableWith (lvalueRef T) (lvalueRef T)
  | .IsNothrowDestructibleType, T => f.isNothrowDestructible T
  | .IsImplicitLifetimeType, T =>
    match T with
    | .mk _ (.array _ _) => true
    | .mk _ (.class_ c) => f.isImplicitLifetimeClass c
    | _ => isScalarType T
  | .HasVirtualDestructor, T =>
    match T with
    | .mk _ (.class_ c) => f.hasVirtualDestructor c
    | _ => false
  | .HasUniqueObjectRepresentations, T =>
    match removeAllExtents T with
    | .mk _ (.class_ c) => f.hasUniqueObjectRepresentationsClass c && f.isTriviallyCopyableClass c
    | .mk _ u => f.hasUniqueObjectRepresentationsScalar u && isScalarType (.unqual u)
  | _, _ => false

/-! ## Relationships between types ([meta.rel]) -/

/-- [meta.rel] `is_same_v<T, U>`: `T` and `U` name the same type with the same
cv-qualifications. -/
def sameType (T U : QualType) : Bool := T == U

theorem sameType_refl (T : QualType) : sameType T T = true := by simp [sameType]

theorem sameType_symm (T U : QualType) : sameType T U = sameType U T := by
  simp only [sameType]
  by_cases h : T = U
  · subst h; rfl
  · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

theorem sameType_trans (T U V : QualType) (h : sameType T U = true) (h' : sameType U V = true) :
    sameType T V = true := by
  simp only [sameType, beq_iff_eq] at h h' ⊢
  rw [h, h']

/-- [meta.rel] `is_base_of_v<B, D>`: `B` is a base class of `D` (ignoring
cv-qualifiers and access), or `B` and `D` are not unions and name the same
class type. -/
def isBaseOfType (m : Model) (f : TraitFacts) (B D : QualType) : Bool :=
  match B, D with
  | .mk _ (.class_ b), .mk _ (.class_ d) => m.isSelfOrBase d b && (!(b == d) || !f.isUnion b)
  | _, _ => false

/-- `D` has `b` as a direct virtual base class, or has a direct base class that
does ([class.mi], [class.derived]); `fuel` bounds the depth of the base
class graph. -/
def Model.hasVirtualBaseFuel (m : Model) : Nat → EntityId → EntityId → Bool
  | 0, _, _ => false
  | fuel + 1, d, b =>
      (m.baseSpecs d).any fun s =>
        (match s.base with
        | .mk _ (.class_ b') => b' == b
        | _ => false) && s.virtual
      || (m.baseSpecs d).any fun s =>
        match s.base with
        | .mk _ (.class_ x) => m.hasVirtualBaseFuel fuel x b
        | _ => false

/-- [meta.rel] `is_virtual_base_of_v<B, D>`: `B` is a virtual base class of
`D`, ignoring cv-qualifiers; a class is never a virtual base of itself. -/
def isVirtualBaseOfType (m : Model) (B D : QualType) : Bool :=
  match B, D with
  | .mk _ (.class_ b), .mk _ (.class_ d) => m.hasVirtualBaseFuel m.allClasses.length d b
  | _, _ => false

/-- [meta.rel] `is_pointer_interconvertible_base_of_v<B, D>`. -/
def isPointerInterconvertibleBaseOfType (f : TraitFacts) (B D : QualType) : Bool :=
  match B, D with
  | .mk _ (.class_ b), .mk _ (.class_ d) => (b == d && !f.isUnion b) || f.isPointerInterconvertibleBaseOf d b
  | _, _ => false

/-- [func.require] `INVOKE<R>(f, args...)` is well-formed: `INVOKE(f, args...)`
is well-formed and, unless `R` is `void`, its result is implicitly convertible
to `R`. -/
def isInvocableR (f : TraitFacts) (R : QualType) (Fn : QualType) (args : List QualType) : Bool :=
  f.isInvocable Fn args && (R.ty.isVoid || f.invokeResultConvertible R Fn args)

/-- [func.require] `is_nothrow_invocable_r_v<R, F, Args...>`. -/
def isNothrowInvocableR (f : TraitFacts) (R : QualType) (Fn : QualType) (args : List QualType) : Bool :=
  f.isNothrowInvocable Fn args && (R.ty.isVoid || f.invokeResultConvertible R Fn args)

/-- `S::value` of the binary relationship traits for `T`, `U` ([meta.rel]). -/
def binaryValue (m : Model) (f : TraitFacts) : BoolTrait → QualType → QualType → Bool
  | .IsSameType, T, U => sameType T U
  | .IsBaseOfType, B, D => isBaseOfType m f B D
  | .IsVirtualBaseOfType, B, D => isVirtualBaseOfType m B D
  | .IsConvertibleType, F, To => m.isConvertible F.ty To.ty
  | .IsNothrowConvertibleType, F, To => f.isNothrowConvertible F.ty To.ty
  | .IsLayoutCompatibleType, T, U => f.isLayoutCompatible T U
  | .IsPointerInterconvertibleBaseOfType, B, D => isPointerInterconvertibleBaseOfType f B D
  | .IsAssignableType, T, U => f.isAssignable T U
  | .IsSwappableWithType, T, U => f.isSwappableWith T U
  | .IsTriviallyAssignableType, T, U => f.isTriviallyAssignable T U
  | .IsNothrowAssignableType, T, U => f.isNothrowAssignable T U
  | .IsNothrowSwappableWithType, T, U => f.isNothrowSwappableWith T U
  | .ReferenceConstructsFromTemporary, T, U => f.referenceConstructsFromTemporary T U
  | .ReferenceConvertsFromTemporary, T, U => f.referenceConvertsFromTemporary T U
  | _, _, _ => false

/-- `S::value` of the traits taking a `reflection_range` of type arguments
after their `info` parameters ([meta.unary.prop], [meta.rel]). -/
def variadicValue (_m : Model) (f : TraitFacts) : BoolTrait → QualType → List QualType → Bool
  | .IsConstructibleType, T, args => f.isConstructible T args
  | .IsTriviallyConstructibleType, T, args => f.isTriviallyConstructible T args
  | .IsNothrowConstructibleType, T, args => f.isNothrowConstructible T args
  | .IsInvocableType, Fn, args => f.isInvocable Fn args
  | .IsNothrowInvocableType, Fn, args => f.isNothrowInvocable Fn args
  | .IsInvocableRType, R, Fn :: args => isInvocableR f R Fn args
  | .IsNothrowInvocableRType, R, Fn :: args => isNothrowInvocableR f R Fn args
  | _, _, _ => false

/-- `S::value` for the boolean trait `t` with template arguments `ts`
([meta.reflection.traits]/4): a primary category, a unary property, a binary
relationship or a variadic trait according to the signature of `t`. -/
def boolValue (m : Model) (f : TraitFacts) : BoolTrait → List QualType → Bool
  | t, [T] =>
    match t.primary? with
    | some c => isPrimary f.isUnion c T
    | none => unaryValue m f t T
  | t, [T, U] => binaryValue m f t T U
  | t, T :: args => variadicValue m f t T args
  | _, _ => false

/-- A call of a boolean trait with a single type argument whose category is
`c` yields `isPrimary`. -/
theorem boolValue_primary (m : Model) (f : TraitFacts) (t : BoolTrait) (c : PrimaryCategory) (T : QualType)
    (h : t.primary? = some c) : boolValue m f t [T] = isPrimary f.isUnion c T := by
  show (match t.primary? with
    | some c => isPrimary f.isUnion c T
    | none => unaryValue m f t T) = _
  rw [h]

theorem boolValue_same (m : Model) (f : TraitFacts) (T U : QualType) :
    boolValue m f .IsSameType [T, U] = (T == U) := by simp [boolValue, binaryValue, sameType]

/-! ## Transformations ([meta.trans]) -/

/-- `S::type` of the transformation traits for the template arguments `ts`
([meta.trans]); a call whose arguments do not match the signature of the
trait has no member `type` and throws ([meta.reflection.traits]/3). -/
def infoValue (_m : Model) (f : TraitFacts) : InfoTrait → List QualType → MetaResult QualType
  | .RemoveConst, [T] => .ok (removeConst T)
  | .RemoveVolatile, [T] => .ok (removeVolatile T)
  | .RemoveCv, [T] => .ok (removeCv T)
  | .AddConst, [T] => .ok (addConst T)
  | .AddVolatile, [T] => .ok (addVolatile T)
  | .AddCv, [T] => .ok (addCv T)
  | .RemoveReference, [T] => .ok (removeReference T)
  | .AddLvalueReference, [T] => .ok (addLvalueReference T)
  | .AddRvalueReference, [T] => .ok (addRvalueReference T)
  | .MakeSigned, [T] => makeSigned f.smallestSigned T
  | .MakeUnsigned, [T] => makeUnsigned f.smallestUnsigned T
  | .RemoveExtent, [T] => .ok (removeExtentQual T)
  | .RemoveAllExtents, [T] => .ok (removeAllExtents T)
  | .RemovePointer, [T] => .ok (removePointer T)
  | .AddPointer, [T] => .ok (addPointer T)
  | .RemoveCvref, [T] => .ok (removeCvref T)
  | .Decay, [T] => .ok (decay T)
  | .CommonType, args => (f.commonType args).map MetaResult.ok |>.getD .throwsMetaException
  | .CommonReference, args => (f.commonReference args).map MetaResult.ok |>.getD .throwsMetaException
  | .UnderlyingType, [T] =>
    match T with
    | .mk _ (.enum e) => (f.underlyingType e).map MetaResult.ok |>.getD .throwsMetaException
    | _ => .throwsMetaException
  | .InvokeResult, Fn :: args => (f.invokeResultType Fn args).map MetaResult.ok |>.getD .throwsMetaException
  | .UnwrapReference, [T] => .ok (unwrapReference f.referenceWrapperOf T)
  | .UnwrapRefDecay, [T] => .ok (unwrapRefDecay f.referenceWrapperOf T)
  | _, _ => .throwsMetaException

/-- `underlying_type(^^T)` throws unless `T` is an enumeration type
([meta.trans.other] Mandates). -/
theorem infoValue_underlyingType_not_enum (m : Model) (f : TraitFacts) (T : QualType)
    (h : ¬ ∃ e, T.ty = .enum e) : infoValue m f .UnderlyingType [T] = .throwsMetaException := by
  cases T with
  | mk cv t =>
    cases t with
    | enum e => exact absurd ⟨e, rfl⟩ h
    | _ => simp [infoValue]

/-- `common_type(args)` throws when the specialization has no member `type`. -/
theorem infoValue_commonType_none (m : Model) (f : TraitFacts) (args : List QualType)
    (h : f.commonType args = none) : infoValue m f .CommonType args = .throwsMetaException := by
  simp [infoValue, h]

theorem infoValue_commonReference_none (m : Model) (f : TraitFacts) (args : List QualType)
    (h : f.commonReference args = none) : infoValue m f .CommonReference args = .throwsMetaException := by
  simp [infoValue, h]

/-- `invoke_result` throws when `INVOKE` is ill-formed. -/
theorem infoValue_invokeResult_none (m : Model) (f : TraitFacts) (Fn : QualType) (args : List QualType)
    (h : f.invokeResultType Fn args = none) : infoValue m f .InvokeResult (Fn :: args) = .throwsMetaException := by
  simp [infoValue, h]

/-! ## The oracle of a conformant model -/

/-- The value a call of the boolean trait `t` with arguments `args` has in a
model whose oracle follows this semantics; a non-type argument throws. -/
def boolSem (m : Model) (f : TraitFacts) (t : BoolTrait) (args : List Info) : MetaResult Bool :=
  match typesOf m args with
  | some ts => .ok (boolValue m f t ts)
  | none => .throwsMetaException

/-- The result a call of the transformation `t` with arguments `args` has. -/
def infoSem (m : Model) (f : TraitFacts) (t : InfoTrait) (args : List Info) : MetaResult Info :=
  match typesOf m args with
  | some ts => (infoValue m f t ts).map (fun U => ⟨.type U⟩)
  | none => .throwsMetaException

/-- [meta.reflection.traits]/5: a transformation returns a reflection that
represents a type and never a type alias. -/
theorem infoSem_ok_isType (m : Model) (f : TraitFacts) (t : InfoTrait) (args : List Info) (r : Info)
    (h : infoSem m f t args = .ok r) : r.isType = true ∧ r.isTypeAlias = false := by
  rw [infoSem] at h
  cases ht : typesOf m args with
  | none =>
    rw [ht] at h
    split at h <;> simp_all
  | some ts =>
    rw [ht] at h
    have h' : MetaResult.map (fun U => ⟨.type U⟩) (infoValue m f t ts) = .ok r := h
    cases hv : infoValue m f t ts with
    | throwsMetaException =>
      rw [hv] at h'
      simp only [MetaResult.map] at h'
      simp at h'
    | ok U =>
      rw [hv] at h'
      simp only [MetaResult.map] at h'
      have hr : r = ⟨.type U⟩ := (MetaResult.ok.inj h').symm
      rw [hr]
      exact ⟨Info.isType_type U, rfl⟩

/-- [meta.reflection.traits]/4 (Table): a model with the facts `f` is
*trait-conformant* when, for arguments that are all types, `S::value` and
`S::type` are the values specified in [meta.unary], [meta.rel] and [meta.trans]
as formalized by `boolSem` and `infoSem`, and the facts satisfy the
implications the draft states between them. -/
structure TraitConformance (m : Model) (f : TraitFacts) : Prop where
  boolTrait_spec : ∀ t args, traitArgsOk args = true → m.boolTrait t args = boolSem m f t args
  infoTrait_spec : ∀ t args, traitArgsOk args = true → m.infoTrait t args = infoSem m f t args
  /-- `is_nothrow_constructible_v<T, Args...>` implies `is_constructible_v<T, Args...>`. -/
  nothrow_constructible : ∀ T args, f.isNothrowConstructible T args = true → f.isConstructible T args = true
  /-- `is_trivially_constructible_v<T, Args...>` implies `is_constructible_v<T, Args...>`. -/
  trivially_constructible : ∀ T args, f.isTriviallyConstructible T args = true → f.isConstructible T args = true
  /-- `is_nothrow_assignable_v<T, U>` implies `is_assignable_v<T, U>`. -/
  nothrow_assignable : ∀ T U, f.isNothrowAssignable T U = true → f.isAssignable T U = true
  /-- `is_trivially_assignable_v<T, U>` implies `is_assignable_v<T, U>`. -/
  trivially_assignable : ∀ T U, f.isTriviallyAssignable T U = true → f.isAssignable T U = true
  /-- `is_nothrow_swappable_with_v<T, U>` implies `is_swappable_with_v<T, U>`. -/
  nothrow_swappable : ∀ T U, f.isNothrowSwappableWith T U = true → f.isSwappableWith T U = true
  /-- `is_nothrow_invocable_v<F, Args...>` implies `is_invocable_v<F, Args...>`. -/
  nothrow_invocable : ∀ Fn args, f.isNothrowInvocable Fn args = true → f.isInvocable Fn args = true
  /-- `is_nothrow_convertible_v<From, To>` implies `is_convertible_v<From, To>` ([meta.rel]). -/
  nothrow_convertible : ∀ F To, f.isNothrowConvertible F To = true → m.isConvertible F To = true
  /-- `is_nothrow_destructible_v<T>` implies `is_destructible_v<T>`. -/
  nothrow_destructible : ∀ T, f.isNothrowDestructible T = true → f.isDestructible T = true
  /-- [basic.fundamental]: the signed integer types satisfy `T(-1) < T(0)` and
  not `T(0) < T(-1)`. -/
  signed_integer : ∀ ft, ft.isSignedInteger = true → f.negOneLtZero ft = true ∧ f.zeroLtNegOne ft = false
  /-- The unsigned integer types satisfy `T(0) < T(-1)` and not `T(-1) < T(0)`. -/
  unsigned_integer : ∀ ft, ft.isUnsignedInteger = true → f.zeroLtNegOne ft = true ∧ f.negOneLtZero ft = false
  /-- Floating-point types satisfy both comparisons. -/
  floating_point : ∀ ft, ft.isFloatingPoint = true → f.negOneLtZero ft = true ∧ f.zeroLtNegOne ft = true
  /-- [meta.unary.prop]/4: a type with unique object representations is
  trivially copyable. -/
  unique_representations_trivially_copyable : ∀ c, f.hasUniqueObjectRepresentationsClass c = true →
    f.isTriviallyCopyableClass c = true
  /-- [class.derived]: a class is never a base class of itself. -/
  no_self_base : ∀ c s, s ∈ m.baseSpecs c → s.base.ty ≠ .class_ c
  /-- [dcl.enum]: the underlying type of an enumeration is an integral type. -/
  underlying_type_integral : ∀ e, ∀ q ∈ f.underlyingType e, q.ty.isIntegral = true
  /-- [meta.trans.sign]: the implementation-defined choice preserves cv-qualifiers. -/
  smallestSigned_cv : ∀ T, (f.smallestSigned T).cv = T.cv
  smallestUnsigned_cv : ∀ T, (f.smallestUnsigned T).cv = T.cv

/-- [meta.reflection.traits]/2, /4: in a conformant model, a call with type
arguments returns the value derived from the types; it throws otherwise. -/
theorem BoolTrait.query_conforms (m : Model) (f : TraitFacts) (h : TraitConformance m f) (t : BoolTrait) (args : List Info) :
    BoolTrait.query m t args =
      if traitArgsOk args = true then boolSem m f t args else .throwsMetaException := by
  by_cases hk : traitArgsOk args = true
  · rw [BoolTrait.query, hk, MetaResult.guard_true, MetaResult.bind_ok, h.boolTrait_spec t args hk, ite_eq_left rfl]
  · have hk' : traitArgsOk args = false := by simp [hk]
    rw [BoolTrait.query_throws m t args hk']
    simp [hk']

/-- In a conformant model, a transformation call with type arguments returns a
reflection of the derived type; it throws otherwise. -/
theorem InfoTrait.query_conforms (m : Model) (f : TraitFacts) (h : TraitConformance m f) (t : InfoTrait) (args : List Info) :
    InfoTrait.query m t args =
      if traitArgsOk args = true then infoSem m f t args else .throwsMetaException := by
  by_cases hk : traitArgsOk args = true
  · rw [InfoTrait.query, hk, MetaResult.guard_true, MetaResult.bind_ok, h.infoTrait_spec t args hk, ite_eq_left rfl]
  · have hk' : traitArgsOk args = false := by simp [hk]
    rw [InfoTrait.query_throws m t args hk']
    simp [hk']

/-- A primary-category call on `^^T` returns `std::is_X<T>::value`. -/
theorem BoolTrait.query_primary (m : Model) (f : TraitFacts) (h : TraitConformance m f) (t : BoolTrait)
    (c : PrimaryCategory) (ht : t.primary? = some c) (T : QualType) :
    BoolTrait.query m t [⟨.type T⟩] = .ok (isPrimary f.isUnion c T) := by
  rw [BoolTrait.query_conforms m f h t [⟨.type T⟩]]
  have hk : traitArgsOk [⟨.type T⟩] = true := by
    simp only [traitArgsOk, List.all_cons, List.all_nil, Info.isType_type, Bool.and_true]
  rw [hk, ite_eq_left rfl]
  simp only [boolSem, typesOf_type, boolValue_primary m f t c T ht]

/-- [meta.unary.cat]/3: `S::value` for a primary category does not depend on
the cv-qualification of `T`. -/
theorem BoolTrait.query_primary_cv (m : Model) (f : TraitFacts) (h : TraitConformance m f) (t : BoolTrait)
    (c : PrimaryCategory) (ht : t.primary? = some c) (cv cv' : CV) (x : CppType) :
    BoolTrait.query m t [⟨.type (.mk cv x)⟩] = BoolTrait.query m t [⟨.type (.mk cv' x)⟩] := by
  rw [BoolTrait.query_primary m f h t c ht, BoolTrait.query_primary m f h t c ht, isPrimary_cv]

/-- A unary-property call on `^^T` returns `std::is_X<T>::value` as derived
by `unaryValue`. -/
theorem BoolTrait.query_unary (m : Model) (f : TraitFacts) (h : TraitConformance m f) (t : BoolTrait)
    (ht : t.primary? = none) (T : QualType) :
    BoolTrait.query m t [⟨.type T⟩] = .ok (unaryValue m f t T) := by
  rw [BoolTrait.query_conforms m f h t [⟨.type T⟩]]
  have hk : traitArgsOk [⟨.type T⟩] = true := by
    simp only [traitArgsOk, List.all_cons, List.all_nil, Info.isType_type, Bool.and_true]
  rw [hk, ite_eq_left rfl]
  simp only [boolSem, typesOf_type]
  exact congrArg MetaResult.ok (by simp [boolValue, ht])

/-- A binary-relationship call on `^^T`, `^^U` returns `std::X<T, U>::value`. -/
theorem BoolTrait.query_binary (m : Model) (f : TraitFacts) (h : TraitConformance m f) (t : BoolTrait)
    (T U : QualType) : BoolTrait.query m t [⟨.type T⟩, ⟨.type U⟩] = .ok (binaryValue m f t T U) := by
  rw [BoolTrait.query_conforms m f h t [⟨.type T⟩, ⟨.type U⟩]]
  have hk : traitArgsOk [⟨.type T⟩, ⟨.type U⟩] = true := by
    simp only [traitArgsOk, List.all_cons, List.all_nil, Info.isType_type, Bool.and_true]
  rw [hk, ite_eq_left rfl]
  simp only [boolSem, typesOf_pair]
  exact congrArg MetaResult.ok rfl

/-- A transformation call on `^^T` returns a reflection of `std::X<T>::type`. -/
theorem InfoTrait.query_trans (m : Model) (f : TraitFacts) (h : TraitConformance m f) (t : InfoTrait)
    (T U : QualType) (hu : infoValue m f t [T] = .ok U) :
    InfoTrait.query m t [⟨.type T⟩] = .ok ⟨.type U⟩ := by
  rw [InfoTrait.query_conforms m f h t [⟨.type T⟩]]
  have hk : traitArgsOk [⟨.type T⟩] = true := by
    simp only [traitArgsOk, List.all_cons, List.all_nil, Info.isType_type, Bool.and_true]
  rw [hk, ite_eq_left rfl]
  simp only [infoSem, typesOf_type, hu, MetaResult.map]

/-- [meta.reflection.traits]/5: a successful transformation call returns a
reflection of a type, never of a type alias. -/
theorem InfoTrait.query_ok_isType (m : Model) (f : TraitFacts) (h : TraitConformance m f) (t : InfoTrait)
    (args : List Info) (r : Info) (hk : traitArgsOk args = true) (hq : InfoTrait.query m t args = .ok r) :
    r.isType = true ∧ r.isTypeAlias = false := by
  rw [InfoTrait.query_conforms m f h t args, hk, ite_eq_left rfl] at hq
  exact infoSem_ok_isType m f t args r hq

/-! ### The `Returns` clauses of the individual functions

The functions with a `size_t` result and those whose associated class
template may be ill-formed throw in that case ([meta.reflection.traits]/2). -/

/-- [meta.reflection.traits]/6: `rank(type)` is `std::rank<T>::value` for the
type `T` represented by `dealias(type)`. -/
def rankQuery (m : Model) (r : Info) : MetaResult Nat :=
  match m.denotedType r with
  | some T => .ok (rank T.ty)
  | none => .throwsMetaException

theorem rankQuery_type (m : Model) (T : QualType) : rankQuery m ⟨.type T⟩ = .ok (rank T.ty) := by
  simp [rankQuery, Model.denotedType, Info.dealias]

/-- `extent(type, i)` is `std::extent<T, I>::value`. -/
def extentQuery (m : Model) (r : Info) (i : Nat) : MetaResult Nat :=
  match m.denotedType r with
  | some T => .ok (extent i T.ty)
  | none => .throwsMetaException

theorem extentQuery_type (m : Model) (T : QualType) (i : Nat) : extentQuery m ⟨.type T⟩ i = .ok (extent i T.ty) := by
  simp [extentQuery, Model.denotedType, Info.dealias]

/-- `tuple_size(type)` throws unless `dealias(type)` names a type for which
`std::tuple_size<T>` has a `value`. -/
def tupleSizeQuery (f : TraitFacts) (m : Model) (r : Info) : MetaResult Nat :=
  match m.denotedType r with
  | some T => (f.tupleSize T).map MetaResult.ok |>.getD .throwsMetaException
  | none => .throwsMetaException

/-- `tuple_element(index, type)` throws unless `std::tuple_element<I, T>::type`
exists; the result never represents an alias. -/
def tupleElementQuery (f : TraitFacts) (m : Model) (index : Nat) (r : Info) : MetaResult Info :=
  match m.denotedType r with
  | some T =>
    match f.tupleElement index T with
    | some U => .ok ⟨.type U⟩
    | none => .throwsMetaException
  | none => .throwsMetaException

/-- `variant_size(type)`. -/
def variantSizeQuery (f : TraitFacts) (m : Model) (r : Info) : MetaResult Nat :=
  match m.denotedType r with
  | some T => (f.variantSize T).map MetaResult.ok |>.getD .throwsMetaException
  | none => .throwsMetaException

/-- `variant_alternative(index, type)`. -/
def variantAlternativeQuery (f : TraitFacts) (m : Model) (index : Nat) (r : Info) : MetaResult Info :=
  match m.denotedType r with
  | some T =>
    match f.variantAlternative index T with
    | some U => .ok ⟨.type U⟩
    | none => .throwsMetaException
  | none => .throwsMetaException

/-- `type_order(type1, type2)` is `std::type_order<T1, T2>::value`, an
implementation-defined total order ([meta.rqmts]); it throws for a non-type. -/
def typeOrderQuery (f : TraitFacts) (m : Model) (r1 r2 : Info) : MetaResult Ordering :=
  match m.denotedType r1, m.denotedType r2 with
  | some T1, some T2 => .ok (f.typeOrder T1 T2)
  | _, _ => .throwsMetaException

theorem typeOrderQuery_throws (f : TraitFacts) (m : Model) (r1 r2 : Info) (h : ¬ r1.isType = true) :
    typeOrderQuery f m r1 r2 = .throwsMetaException := by
  rw [typeOrderQuery, denotedType_of_not_isType m r1 (by simp [h])]

/-- The results of the `info`-returning queries represent types, never
aliases. -/
theorem tupleElementQuery_isType (f : TraitFacts) (m : Model) (index : Nat) (r : Info) (u : Info)
    (h : tupleElementQuery f m index r = .ok u) : u.isType = true ∧ u.isTypeAlias = false := by
  cases hd : m.denotedType r with
  | none => rw [tupleElementQuery, hd] at h; simp at h
  | some T =>
    rw [tupleElementQuery, hd] at h
    have h' : (match f.tupleElement index T with
      | some U => MetaResult.ok (⟨.type U⟩ : Info)
      | none => MetaResult.throwsMetaException) = .ok u := h
    cases hf : f.tupleElement index T with
    | none => rw [hf] at h'; simp at h'
    | some U =>
      rw [hf] at h'
      have h'' : MetaResult.ok (⟨.type U⟩ : Info) = .ok u := h'
      rw [← MetaResult.ok.inj h'']
      exact ⟨Info.isType_type U, rfl⟩

/- `std::rank<T>::value` and `std::extent<T, I>::value` agree with the draft's
example: `int[2][3]` has rank 2 and extents 2 and 3. -/
#guard rankQuery default ⟨.type (.mk {} (.array (.mk {} (.array (.unqual (.fundamental .int)) (some 3))) (some 2)))⟩
    == .ok 2
#guard extentQuery default ⟨.type (.mk {} (.array (.mk {} (.array (.unqual (.fundamental .int)) (some 3))) (some 2)))⟩ 0
    == .ok 2
#guard extentQuery default ⟨.type (.mk {} (.array (.mk {} (.array (.unqual (.fundamental .int)) (some 3))) (some 2)))⟩ 1
    == .ok 3
#guard extentQuery default ⟨.type (.mk {} (.array (.mk {} (.array (.unqual (.fundamental .int)) (some 3))) (some 2)))⟩ 2
    == .ok 0


/-! ### The example of [meta.reflection.traits]/6 -/

namespace TraitsExample

/-- Facts in which no class has any special property. -/
def facts : TraitFacts where
  isUnion := fun _ => false
  isFinal := fun _ => false
  isPolymorphic := fun _ => false
  isTriviallyCopyableClass := fun _ => false
  isStandardLayoutClass := fun _ => false
  isEmptyClass := fun _ => false
  isAggregateClass := fun _ => false
  isImplicitLifetimeClass := fun _ => false
  hasVirtualDestructor := fun _ => false
  hasTrivialDestructor := fun _ => false
  hasUniqueObjectRepresentationsClass := fun _ => false
  hasUniqueObjectRepresentationsScalar := fun _ => false
  isScopedEnum := fun _ => false
  underlyingType := fun _ => none
  negOneLtZero := fun _ => false
  zeroLtNegOne := fun _ => false
  smallestSigned := fun T => T
  smallestUnsigned := fun T => T
  referenceWrapperOf := fun _ => none
  isConstructible := fun _ _ => false
  isTriviallyConstructible := fun _ _ => false
  isNothrowConstructible := fun _ _ => false
  isAssignable := fun _ _ => false
  isTriviallyAssignable := fun _ _ => false
  isNothrowAssignable := fun _ _ => false
  isSwappableWith := fun _ _ => false
  isNothrowSwappableWith := fun _ _ => false
  isDestructible := fun _ => false
  isNothrowDestructible := fun _ => false
  referenceConstructsFromTemporary := fun _ _ => false
  referenceConvertsFromTemporary := fun _ _ => false
  isNothrowConvertible := fun _ _ => false
  isLayoutCompatible := fun _ _ => false
  isPointerInterconvertibleBaseOf := fun _ _ => false
  isInvocable := fun _ _ => false
  isNothrowInvocable := fun _ _ => false
  invokeResultConvertible := fun _ _ _ => false
  commonType := fun _ => none
  commonReference := fun _ => none
  invokeResultType := fun _ _ => none
  tupleSize := fun _ => none
  tupleElement := fun _ _ => none
  variantSize := fun _ => none
  variantAlternative := fun _ _ => none
  typeOrder := fun _ _ => .eq

/-- `t` is a reflection of `int` and `u` a reflection of an alias to `int`. -/
def t : Info := ⟨.type (.unqual (.fundamental .int))⟩
def aliasId : EntityId := ⟨7⟩
def u : Info := ⟨.typeAlias aliasId (.type (.unqual (.fundamental .int)))⟩

/- `t == u` is `false`: identity of reflections is identity of the construct. -/
#guard (t == u) = false

/- `is_same_type(t, u)` is `true`: both denote `int`. -/
#guard boolSem default facts .IsSameType [t, u] == .ok true

/- `t == dealias(u)` is `true`. -/
#guard (t == dealias u) = true

/- Primary categories derived from `CppType`. -/
#guard boolValue default facts .IsIntegralType [.unqual (.fundamental .int)] = true
#guard boolValue default facts .IsClassType [.mk CV.c (.class_ ⟨1⟩)] = true
#guard boolValue default facts .IsUnionType [.unqual (.class_ ⟨1⟩)] = false

end TraitsExample

end CppStd.Meta.Part04
