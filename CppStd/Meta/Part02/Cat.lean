import CppStd.Meta.Part02.Basic

/-!
# Unary type traits: primary and composite type categories

[meta.unary.general], [meta.unary.cat], [meta.unary.comp].
-/

namespace CppStd.Meta.Part02

/-- `simp` with the definitions of `CppStd.Core` that decide a statement about
the categories of a concrete type (the trait definitions are `@[simp]`). -/
macro "catdefs" : tactic =>
  `(tactic| simp [CppType.isFunction, CppType.isReference, CppType.isVoid, CppType.isObjectType, CppType.isScalar, CppType.isPointer, CppType.isMemberPointer, CppType.isEnum, CppType.isClass, CppType.isArithmetic, CppType.isIntegral, CppType.isNullptrT, CppType.isArray, CppType.isFloatingPoint, Fundamental.isIntegral, Fundamental.isCharacter, Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.isFloatingPoint, beq_iff_eq, Option.some.injEq, Bool.or_true, Bool.or_false, Bool.false_or, Bool.true_or, List.any_cons, List.any_nil])

/-! ## [meta.unary.general] -/

/-- [meta.unary.general]/1: the unary type traits, by the subclause whose
table defines their predicate. -/
inductive UnaryGroup where
  /-- [meta.unary.cat] -/
  | category
  /-- [meta.unary.comp] -/
  | composite
  /-- [meta.unary.prop] -/
  | property
  deriving Repr, DecidableEq, Inhabited

/-- [meta.unary.general]/2: every template in [meta.unary] is a
`UnaryTypeTrait` whose base characteristic is `true_type` if the condition
holds and `false_type` otherwise. -/
def UnaryTrait.isUnaryTypeTrait (X : UnaryTrait) : Prop :=
  ∀ T, X.base T = boolConstant (X.value T) ∧
    (X.value T = true → X.base T = trueType) ∧ (X.value T = false → X.base T = falseType)

/-- Every `UnaryTrait` record satisfies [meta.unary.general]/2. -/
theorem unaryTrait_spec (X : UnaryTrait) : X.isUnaryTypeTrait := by
  intro T
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩ <;>
    simp only [UnaryTrait.base, h, trueType, falseType, boolConstant]

/-! ## [meta.unary.cat]: primary type categories -/

/-- The primary type categories of Table [meta.unary.cat]. -/
inductive PrimaryCategory where
  /-- `is_void` -/
  | void
  /-- `is_null_pointer` -/
  | nullPointer
  /-- `is_integral` -/
  | integral
  /-- `is_floating_point` -/
  | floatingPoint
  /-- `is_array` -/
  | array
  /-- `is_pointer` -/
  | pointer
  /-- `is_lvalue_reference` -/
  | lvalueReference
  /-- `is_rvalue_reference` -/
  | rvalueReference
  /-- `is_member_object_pointer` -/
  | memberObjectPointer
  /-- `is_member_function_pointer` -/
  | memberFunctionPointer
  /-- `is_enum` -/
  | enum
  /-- `is_union` -/
  | union
  /-- `is_class` -/
  | class_
  /-- `is_function` -/
  | function
  /-- `is_reflection` -/
  | reflection
  deriving Repr, DecidableEq, Inhabited

/-- All primary categories, in the order of Table [meta.unary.cat]. -/
def PrimaryCategory.all : List PrimaryCategory :=
  [.void, .nullPointer, .integral, .floatingPoint, .array, .pointer, .lvalueReference,
    .rvalueReference, .memberObjectPointer, .memberFunctionPointer, .enum, .union, .class_,
    .function, .reflection]

/-- The primary category of a fundamental type ([meta.unary.cat] conditions). -/
@[simp] def fundCategory (f : Fundamental) : Option PrimaryCategory :=
  if f = .void then some .void
    else if f = .nullptrT then some .nullPointer
    else if f = .metaInfo then some .reflection
    else if f.isIntegral then some .integral
    else if f.isFloatingPoint then some .floatingPoint
    else none

/-- The primary category of a `CppType` ([meta.unary.cat] conditions, with the
descriptions of [basic.types.general] and [basic.compound]). -/
@[simp] def CppType.primaryCategoryOf : CppType → Option PrimaryCategory
  | .fundamental f => fundCategory f
  | .pointer _ => some .pointer
  | .reference .lvalue _ => some .lvalueReference
  | .reference .rvalue _ => some .rvalueReference
  | .array _ _ => some .array
  | .function _ _ _ _ _ _ => some .function
  | .class_ _ => none
  | .enum _ => some .enum
  | .memberPointer _ m => if m.ty.isFunction then some .memberFunctionPointer else some .memberObjectPointer

/-- The union-or-not of a class type is not recorded in `CppType`; it is
supplied by the type environment. -/
def unionOf (E : TypeEnv) (c : EntityId) : Bool := (E.cls c).isUnion

/-- The primary category of a type, given the class facts `E`
([meta.unary.cat]/1: the categories correspond to the descriptions in
[basic.types]). -/
@[simp] def primaryCategoryOfTy (E : TypeEnv) : CppType → Option PrimaryCategory
  | .fundamental f => fundCategory f
  | .class_ c => some (if (E.cls c).isUnion then .union else .class_)
  | .pointer _ => some .pointer
  | .reference .lvalue _ => some .lvalueReference
  | .reference .rvalue _ => some .rvalueReference
  | .array _ _ => some .array
  | .function _ _ _ _ _ _ => some .function
  | .enum _ => some .enum
  | .memberPointer _ m => if m.ty.isFunction then some .memberFunctionPointer else some .memberObjectPointer

@[simp] theorem QualType.ty_mk (c : CV) (t : CppType) : (QualType.mk c t).ty = t := rfl
@[simp] theorem QualType.cv_mk (c : CV) (t : CppType) : (QualType.mk c t).cv = c := rfl

/-- See `primaryCategoryOfTy`. -/
@[simp] def primaryCategory (E : TypeEnv) (T : QualType) : Option PrimaryCategory := primaryCategoryOfTy E T.ty

/-- The primary category ignores top-level cv-qualifiers. -/
theorem primaryCategory_addCV (E : TypeEnv) (T : QualType) (q : CV) :
    primaryCategory E (T.addCV q) = primaryCategory E T := by
  simp only [QualType.addCV, primaryCategory, QualType.ty_mk]

/-- The trait of a primary category: `X<T>::value` is `true` iff `T` has that
primary category. -/
@[simp] def categoryTrait (E : TypeEnv) (c : PrimaryCategory) : UnaryTrait :=
  { value := fun T => primaryCategory E T == some c }

/-- [meta.unary.cat] `is_void<T>`: `T` is `void`. -/
@[simp] def isVoid (E : TypeEnv) : UnaryTrait := categoryTrait E .void

/-- [meta.unary.cat] `is_null_pointer<T>`: `T` is `nullptr_t`. -/
@[simp] def isNullPointer (E : TypeEnv) : UnaryTrait := categoryTrait E .nullPointer

/-- [meta.unary.cat] `is_integral<T>`: `T` is an integral type. -/
@[simp] def isIntegral (E : TypeEnv) : UnaryTrait := categoryTrait E .integral

/-- [meta.unary.cat] `is_floating_point<T>`. -/
@[simp] def isFloatingPoint (E : TypeEnv) : UnaryTrait := categoryTrait E .floatingPoint

/-- [meta.unary.cat] `is_array<T>`: array type of known or unknown extent
(`std::array` is not an array type). -/
@[simp] def isArray (E : TypeEnv) : UnaryTrait := categoryTrait E .array

/-- [meta.unary.cat] `is_pointer<T>`: includes pointers to functions, but not
pointers to non-static members. -/
@[simp] def isPointer (E : TypeEnv) : UnaryTrait := categoryTrait E .pointer

/-- [meta.unary.cat] `is_lvalue_reference<T>`. -/
@[simp] def isLvalueReference (E : TypeEnv) : UnaryTrait := categoryTrait E .lvalueReference

/-- [meta.unary.cat] `is_rvalue_reference<T>`. -/
@[simp] def isRvalueReference (E : TypeEnv) : UnaryTrait := categoryTrait E .rvalueReference

/-- [meta.unary.cat] `is_member_object_pointer<T>`: pointer to data member. -/
@[simp] def isMemberObjectPointer (E : TypeEnv) : UnaryTrait := categoryTrait E .memberObjectPointer

/-- [meta.unary.cat] `is_member_function_pointer<T>`. -/
@[simp] def isMemberFunctionPointer (E : TypeEnv) : UnaryTrait := categoryTrait E .memberFunctionPointer

/-- [meta.unary.cat] `is_enum<T>`. -/
@[simp] def isEnum (E : TypeEnv) : UnaryTrait := categoryTrait E .enum

/-- [meta.unary.cat] `is_union<T>`. -/
@[simp] def isUnion (E : TypeEnv) : UnaryTrait := categoryTrait E .union

/-- [meta.unary.cat] `is_class<T>`: non-union class type. -/
@[simp] def isClass (E : TypeEnv) : UnaryTrait := categoryTrait E .class_

/-- [meta.unary.cat] `is_function<T>`. -/
@[simp] def isFunction (E : TypeEnv) : UnaryTrait := categoryTrait E .function

/-- [meta.unary.cat] `is_reflection<T>`: `T` is `std::meta::info`. -/
@[simp] def isReflection (E : TypeEnv) : UnaryTrait := categoryTrait E .reflection

/-- The primary type category traits in the order of Table [meta.unary.cat]. -/
def primaryTraits (E : TypeEnv) : List UnaryTrait :=
  PrimaryCategory.all.map (categoryTrait E)

/-- [meta.unary.cat]/2: applying a primary category trait to `T` and to
`cv T` yields the same result. -/
theorem categoryTrait_cv (E : TypeEnv) (c : PrimaryCategory) (T : QualType) (q : CV) :
    (categoryTrait E c).value (T.addCV q) = (categoryTrait E c).value T := by
  simp only [categoryTrait, primaryCategory_addCV]

/-- The condition of a primary category trait holds exactly for types of that
category. -/
theorem categoryTrait_iff (E : TypeEnv) (c : PrimaryCategory) (T : QualType) :
    (categoryTrait E c).value T = true ↔ primaryCategory E T = some c := by
  simp only [categoryTrait, beq_iff_eq]

/-- Every type has a primary category ([meta.unary.cat]/3): the categories
form a complete taxonomy. -/
theorem primaryCategory_mem_of (E : TypeEnv) (T : QualType) (c : PrimaryCategory)
    (hc : c ∈ PrimaryCategory.all) {c' : CppType} (hT : T.ty = c')
    (hc' : primaryCategoryOfTy E c' = some c) :
    ∃ c ∈ PrimaryCategory.all, primaryCategory E T = some c :=
  ⟨c, hc, by rw [primaryCategory, hT, hc']⟩

/-- Every fundamental type has a primary category. -/
theorem fundCategory_mem (f : Fundamental) : ∃ c ∈ PrimaryCategory.all, fundCategory f = some c := by
  have mk' (c : PrimaryCategory) (h : c ∈ PrimaryCategory.all) (h' : fundCategory f = some c) :
      ∃ c ∈ PrimaryCategory.all, fundCategory f = some c := ⟨c, h, h'⟩
  cases f with
  | void => exact mk' .void (by decide) (by catdefs)
  | nullptrT => exact mk' .nullPointer (by decide) (by catdefs)
  | metaInfo => exact mk' .reflection (by decide) (by catdefs)
  | float | double | longDouble | extFloat _ => exact mk' .floatingPoint (by decide) (by catdefs)
  | _ => exact mk' .integral (by decide) (by catdefs)

/-- Every type has a primary category ([meta.unary.cat]/3: the categories
form a complete taxonomy). -/
theorem primaryCategory_mem (E : TypeEnv) (T : QualType) :
    ∃ c ∈ PrimaryCategory.all, primaryCategory E T = some c := by
  cases hT : T.ty with
  | fundamental f =>
    obtain ⟨c, hc, hp⟩ := fundCategory_mem f
    exact ⟨c, hc, by rw [primaryCategory, hT, primaryCategoryOfTy, hp]⟩
  | class_ k =>
    cases h : (E.cls k).isUnion with
    | false => exact primaryCategory_mem_of E T .class_ (by decide) hT (by simp only [primaryCategoryOfTy, CppType.primaryCategoryOf]; rw [h]; catdefs)
    | true => exact primaryCategory_mem_of E T .union (by decide) hT (by simp only [primaryCategoryOfTy, CppType.primaryCategoryOf]; rw [h]; catdefs)
  | pointer p => exact primaryCategory_mem_of E T .pointer (by decide) hT (by catdefs)
  | reference k p =>
    cases k with
    | lvalue => exact primaryCategory_mem_of E T .lvalueReference (by decide) hT (by catdefs)
    | rvalue => exact primaryCategory_mem_of E T .rvalueReference (by decide) hT (by catdefs)
  | array e b => exact primaryCategory_mem_of E T .array (by decide) hT (by catdefs)
  | function _ _ _ _ _ _ => exact primaryCategory_mem_of E T .function (by decide) hT (by catdefs)
  | enum e => exact primaryCategory_mem_of E T .enum (by decide) hT (by catdefs)
  | memberPointer c m =>
    cases h : m.ty.isFunction with
    | true => exact primaryCategory_mem_of E T .memberFunctionPointer (by decide) hT (by simp only [primaryCategoryOfTy, CppType.primaryCategoryOf]; rw [h]; catdefs)
    | false => exact primaryCategory_mem_of E T .memberObjectPointer (by decide) hT (by simp only [primaryCategoryOfTy, CppType.primaryCategoryOf]; rw [h]; catdefs)

/-- [meta.unary.cat]/4 (note): for any type `T`, exactly one of the primary
type categories has a `value` member that evaluates to `true`. -/
theorem primaryCategory_unique (E : TypeEnv) (T : QualType) :
    ∃ c, c ∈ PrimaryCategory.all ∧ (categoryTrait E c).value T = true ∧
      ∀ d, d ∈ PrimaryCategory.all ∧ (categoryTrait E d).value T = true → d = c := by
  obtain ⟨c, hc, hp⟩ := primaryCategory_mem E T
  refine ⟨c, hc, (categoryTrait_iff E c T).2 hp, fun d ⟨_, hd⟩ => ?_⟩
  exact Option.some.inj ((categoryTrait_iff E d T).1 hd ▸ hp)

/-! ## [meta.unary.comp]: composite type categories -/

/-- The composite type categories of Table [meta.unary.comp]. -/
inductive CompositeCategory where
  /-- `is_reference` -/
  | reference
  /-- `is_arithmetic` -/
  | arithmetic
  /-- `is_fundamental` -/
  | fundamental
  /-- `is_object` -/
  | object
  /-- `is_scalar` -/
  | scalar
  /-- `is_compound` -/
  | compound
  /-- `is_member_pointer` -/
  | memberPointer
  deriving Repr, DecidableEq, Inhabited

/-- The primary categories that make up each composite category ([meta.unary.comp]
Table, [basic.types.general]/8-9, [basic.fundamental], [basic.compound]). -/
@[simp] def CompositeCategory.where : CompositeCategory → List PrimaryCategory
  | .reference => [.lvalueReference, .rvalueReference]
  | .arithmetic => [.integral, .floatingPoint]
  | .fundamental => [.void, .nullPointer, .integral, .floatingPoint, .reflection]
  | .object => [.nullPointer, .integral, .floatingPoint, .array, .pointer, .memberObjectPointer,
      .memberFunctionPointer, .enum, .union, .class_, .reflection]
  | .scalar => [.nullPointer, .integral, .floatingPoint, .pointer, .memberObjectPointer,
      .memberFunctionPointer, .enum, .reflection]
  | .compound => [.array, .function, .pointer, .lvalueReference, .rvalueReference,
      .memberObjectPointer, .memberFunctionPointer, .enum, .union, .class_]
  | .memberPointer => [.memberObjectPointer, .memberFunctionPointer]

/-- The composite category trait `X<T>::value`: `T`'s primary category is one
of the categories composing the composite one ([meta.unary.comp] conditions,
with the descriptions of [basic.types.general] and [basic.compound]). -/
@[simp] def compositeTrait (E : TypeEnv) (c : CompositeCategory) : UnaryTrait :=
  { value := fun T => c.where.any fun k => primaryCategory E T == some k }

/-- [meta.unary.comp] `is_reference<T>`: lvalue or rvalue reference. -/
@[simp] def isReference (E : TypeEnv) : UnaryTrait := compositeTrait E .reference

/-- [meta.unary.comp] `is_arithmetic<T>`. -/
@[simp] def isArithmetic (E : TypeEnv) : UnaryTrait := compositeTrait E .arithmetic

/-- [meta.unary.comp] `is_fundamental<T>`. -/
@[simp] def isFundamental (E : TypeEnv) : UnaryTrait := compositeTrait E .fundamental

/-- [meta.unary.comp] `is_object<T>`. -/
@[simp] def isObject (E : TypeEnv) : UnaryTrait := compositeTrait E .object

/-- [meta.unary.comp] `is_scalar<T>`. -/
@[simp] def isScalar (E : TypeEnv) : UnaryTrait := compositeTrait E .scalar

/-- [meta.unary.comp] `is_compound<T>`. -/
@[simp] def isCompound (E : TypeEnv) : UnaryTrait := compositeTrait E .compound

/-- [meta.unary.comp] `is_member_pointer<T>`. -/
@[simp] def isMemberPointer (E : TypeEnv) : UnaryTrait := compositeTrait E .memberPointer

/-- The composite category traits in the order of Table [meta.unary.comp]. -/
def compositeTraits (E : TypeEnv) : List UnaryTrait :=
  [.reference, .arithmetic, .fundamental, .object, .scalar, .compound, .memberPointer].map
    (compositeTrait E)

/-- [meta.unary.comp]/2: applying a composite category trait to `T` and to
`cv T` yields the same result. -/
theorem compositeTrait_cv (E : TypeEnv) (c : CompositeCategory) (T : QualType) (q : CV) :
    (compositeTrait E c).value (T.addCV q) = (compositeTrait E c).value T := by
  simp only [compositeTrait, primaryCategory_addCV]

/-! ### Consequences of the definitions of the composite categories -/

/-- [basic.types.general]/8-9 via Table [meta.unary.comp]: `is_arithmetic_v<T>` is
`is_integral_v<T> || is_floating_point_v<T>`. -/
theorem isArithmetic_iff (E : TypeEnv) (T : QualType) :
    (isArithmetic E).value T = ((isIntegral E).value T || (isFloatingPoint E).value T) := by
  obtain ⟨p, _, hp⟩ := primaryCategory_mem E T
  simp only [isArithmetic, isIntegral, isFloatingPoint, compositeTrait, categoryTrait]
  rw [hp]
  cases p <;> decide

/-- [basic.types.general]/9: scalar types are arithmetic, enumeration, pointer,
pointer-to-member, `std::meta::info` or `std::nullptr_t` types; as a
consequence `is_scalar_v<T>` is the disjunction of the corresponding primary
categories. -/
theorem isScalar_iff (E : TypeEnv) (T : QualType) :
    (isScalar E).value T =
      ((isArithmetic E).value T || (isEnum E).value T || (isPointer E).value T ||
        (isMemberPointer E).value T || (isReflection E).value T || (isNullPointer E).value T) := by
  rw [isArithmetic_iff]
  obtain ⟨p, _, hp⟩ := primaryCategory_mem E T
  simp only [isScalar, isEnum, isPointer, isMemberPointer, isReflection, isNullPointer, isIntegral,
    isFloatingPoint, compositeTrait, categoryTrait]
  rw [hp]
  cases p <;> decide

/-- [basic.types.general]/8: `is_object_v<T>` is false for function, reference
and cv `void` types and true otherwise. -/
theorem isObject_iff (E : TypeEnv) (T : QualType) :
    (isObject E).value T =
      (!((isFunction E).value T) && !((isReference E).value T) && !((isVoid E).value T)) := by
  obtain ⟨p, _, hp⟩ := primaryCategory_mem E T
  simp only [isObject, isFunction, isReference, isVoid, compositeTrait, categoryTrait]
  rw [hp]
  cases p <;> decide

/-- [meta.unary.comp]/1: `is_member_pointer_v<T>` is `is_member_object_pointer_v<T> ||
is_member_function_pointer_v<T>`. -/
theorem isMemberPointer_iff (E : TypeEnv) (T : QualType) :
    (isMemberPointer E).value T =
      ((isMemberObjectPointer E).value T || (isMemberFunctionPointer E).value T) := by
  obtain ⟨p, _, hp⟩ := primaryCategory_mem E T
  simp only [isMemberPointer, isMemberObjectPointer, isMemberFunctionPointer, compositeTrait,
    categoryTrait]
  rw [hp]
  cases p <;> decide

/-- [meta.unary.comp]/1: `is_reference_v<T>` is `is_lvalue_reference_v<T> ||
is_rvalue_reference_v<T>`. -/
theorem isReference_iff (E : TypeEnv) (T : QualType) :
    (isReference E).value T =
      ((isLvalueReference E).value T || (isRvalueReference E).value T) := by
  obtain ⟨p, _, hp⟩ := primaryCategory_mem E T
  simp only [isReference, isLvalueReference, isRvalueReference, compositeTrait, categoryTrait]
  rw [hp]
  cases p <;> decide

/-- [basic.fundamental]: `is_fundamental_v<T>` is `is_void_v<T> ||
is_null_pointer_v<T> || is_arithmetic_v<T> || is_reflection_v<T>` (`std::meta::info`
is a type described in [basic.fundamental]). -/
theorem isFundamental_iff (E : TypeEnv) (T : QualType) :
    (isFundamental E).value T =
      ((isVoid E).value T || (isNullPointer E).value T || (isArithmetic E).value T ||
        (isReflection E).value T) := by
  obtain ⟨p, _, hp⟩ := primaryCategory_mem E T
  simp only [isFundamental, isVoid, isNullPointer, isArithmetic, isReflection, compositeTrait,
    categoryTrait]
  rw [hp]
  cases p <;> decide

end CppStd.Meta.Part02
