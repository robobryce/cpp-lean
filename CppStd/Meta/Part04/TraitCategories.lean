import CppStd.Meta.Part04.Common

/-!
# [meta.reflection.traits] Primary and composite type categories

The trait functions `is_void_type` … `is_reflection_type` and
`is_reference_type` … `is_member_pointer_type` return
`std::is_X<T>::value` for the type `T` represented by their argument
([meta.reflection.traits]/4, Table). This file derives those values from
`CppType` ([meta.unary.cat], [meta.unary.comp]) and gives the property queries
`rank` and `extent` of [meta.reflection.traits]/7–8.
-/

namespace CppStd.Meta.Part04

open Info

/-! ## Primary type categories ([meta.unary.cat]) -/

/-- The primary type categories of [meta.unary.cat] (Table). Exactly one of
them holds of any type ([meta.unary.cat]/4). -/
inductive PrimaryCategory where
  /-- `is_void`: `T` is `void`. -/
  | void
  /-- `is_null_pointer`: `T` is `std::nullptr_t`. -/
  | nullPointer
  /-- `is_integral`: `T` is an integral type. -/
  | integral
  /-- `is_floating_point`. -/
  | floatingPoint
  /-- `is_array`: array of known or unknown extent; `std::array` is not an
  array type. -/
  | array
  /-- `is_pointer`: includes pointers to functions, not pointers to non-static
  members. -/
  | pointer
  /-- `is_lvalue_reference`. -/
  | lvalueReference
  /-- `is_rvalue_reference`. -/
  | rvalueReference
  /-- `is_member_object_pointer`: pointer to data member. -/
  | memberObjectPointer
  /-- `is_member_function_pointer`. -/
  | memberFunctionPointer
  /-- `is_enum`. -/
  | enum
  /-- `is_union`: `T` is a union type. -/
  | union
  /-- `is_class`: `T` is a non-union class type. -/
  | class_
  /-- `is_function`. -/
  | function
  /-- `is_reflection`: `T` is `std::meta::info`. -/
  | reflection
  deriving Repr, DecidableEq, Inhabited

/-- The primary type category of a type. Everything is determined by the
structure of the type except the union / non-union distinction, which is the
fact `isUnion` about the class ([class.derived]). -/
def primaryCategory (isUnion : EntityId → Bool) : CppType → PrimaryCategory
  | .fundamental .void => .void
  | .fundamental .nullptrT => .nullPointer
  | .fundamental .metaInfo => .reflection
  | .fundamental f => if f.isIntegral then .integral else .floatingPoint
  | .array .. => .array
  | .pointer .. => .pointer
  | .reference .lvalue _ => .lvalueReference
  | .reference .rvalue _ => .rvalueReference
  | .memberPointer _ (.mk _ (.function ..)) => .memberFunctionPointer
  | .memberPointer _ _ => .memberObjectPointer
  | .enum .. => .enum
  | .class_ c => if isUnion c then .union else .class_
  | .function .. => .function

/-- `std::is_X<T>::value` for the primary category `X`: whether `T` (after
dealiasing) has primary category `X`. -/
def isPrimary (isUnion : EntityId → Bool) (c : PrimaryCategory) (T : QualType) : Bool :=
  primaryCategory isUnion T.ty == c

theorem isPrimary_iff (u : EntityId → Bool) (c : PrimaryCategory) (T : QualType) :
    isPrimary u c T = true ↔ primaryCategory u T.ty = c := by
  simp [isPrimary, beq_iff_eq]

/-- The category of `T` holds of `T`. -/
theorem isPrimary_self (u : EntityId → Bool) (T : QualType) :
    isPrimary u (primaryCategory u T.ty) T = true := by
  simp [isPrimary]

/-- [meta.unary.cat]/4: at most one primary category holds of `T`. -/
theorem isPrimary_unique (u : EntityId → Bool) (T : QualType) (c c' : PrimaryCategory)
    (h : isPrimary u c T = true) (h' : isPrimary u c' T = true) : c = c' := by
  rw [isPrimary_iff] at h h'
  rw [← h, ← h']

/-- [meta.unary.cat]/3: applying a primary category to `T` and to
cv-qualified `T` yields the same result. -/
theorem isPrimary_cv (u : EntityId → Bool) (c : PrimaryCategory) (cv cv' : CV) (t : CppType) :
    isPrimary u c (.mk cv t) = isPrimary u c (.mk cv' t) := rfl

/-- The primary category does not depend on cv-qualification. -/
theorem primaryCategory_cv (u : EntityId → Bool) (cv cv' : CV) (t : CppType) :
    primaryCategory u (QualType.mk cv t).ty = primaryCategory u (QualType.mk cv' t).ty := rfl

/-- A pointer to a function type is a pointer-to-member-function; one to any
other type is a pointer-to-member-object. -/
theorem primaryCategory_memberPointer (u : EntityId → Bool) (c : EntityId) (m : QualType)
    (hm : m.ty.isFunction = false) : primaryCategory u (.memberPointer c m) = .memberObjectPointer := by
  cases m with
  | mk cm tm =>
    cases tm with
    | function _ _ _ _ _ _ => exact Bool.noConfusion hm
    | _ => rfl

/-- A pointer to a function type is a pointer-to-member-function. -/
theorem primaryCategory_memberPointer_function (u : EntityId → Bool) (c : EntityId) (m : QualType)
    (hm : m.ty.isFunction = true) : primaryCategory u (.memberPointer c m) = .memberFunctionPointer := by
  cases m with
  | mk cm tm =>
    cases tm with
    | function _ _ _ _ _ _ => rfl
    | _ => exact Bool.noConfusion hm

/-- A class is a union or a non-union class. -/
theorem primaryCategory_class (u : EntityId → Bool) (c : EntityId) :
    (primaryCategory u (.class_ c) = .union ∨ primaryCategory u (.class_ c) = .class_) :=
  if h : u c = true then by simp [primaryCategory, h] else by simp [primaryCategory, h]

/-- The primary category of a fundamental type other than `void`,
`std::nullptr_t` and `std::meta::info` is integral or floating-point. -/
theorem primaryCategory_fundamental (u : EntityId → Bool) (f : Fundamental)
    (h : ¬ (f = .void ∨ f = .nullptrT ∨ f = .metaInfo)) :
    primaryCategory u (.fundamental f) = .integral ∨ primaryCategory u (.fundamental f) = .floatingPoint := by
  cases f <;> simp_all [primaryCategory]

/-- Any primary category other than union and class is false of a class type. -/
theorem isPrimary_class_ne (u : EntityId → Bool) (c : EntityId) (cv : CV) (c' : PrimaryCategory)
    (h1 : c' ≠ .union) (h2 : c' ≠ .class_) : isPrimary u c' (.mk cv (.class_ c)) = false := by
  simp only [isPrimary, primaryCategory, QualType.ty]
  split
  · simp [Ne.symm h1]
  · simp [Ne.symm h2]

/-! ## Composite type categories ([meta.unary.comp]) -/

/-- `is_reference_type(^^T)`: `T` is an lvalue or rvalue reference type. -/
def isReferenceType (T : QualType) : Bool := T.ty.isReference

/-- `is_arithmetic_type(^^T)`: integral or floating-point ([basic.fundamental]). -/
def isArithmeticType (T : QualType) : Bool := T.ty.isArithmetic

/-- `is_fundamental_type(^^T)`: a fundamental type ([basic.fundamental]);
  `std::meta::info` is a fundamental type. -/
def isFundamentalType (T : QualType) : Bool :=
  match T.ty with
  | .fundamental _ => true
  | _ => false

/-- `is_compound_type(^^T)`: a compound type ([basic.compound]): not
fundamental. -/
def isCompoundType (T : QualType) : Bool := !isFundamentalType T

/-- `is_object_type(^^T)`: an object type ([term.object.type]). -/
def isObjectType (T : QualType) : Bool := T.ty.isObjectType

/-- `is_scalar_type(^^T)`: a scalar type ([term.scalar.type]): arithmetic,
enumeration, pointer, pointer-to-member, `std::meta::info` or `std::nullptr_t`. -/
def isScalarType (T : QualType) : Bool := T.ty.isScalar

/-- `is_member_pointer_type(^^T)`: pointer to non-static member. -/
def isMemberPointerType (T : QualType) : Bool := T.ty.isMemberPointer

/-- `is_reference` is the disjunction of the two reference primary categories. -/
theorem isReferenceType_eq (u : EntityId → Bool) (T : QualType) :
    (isPrimary u .lvalueReference T || isPrimary u .rvalueReference T) = isReferenceType T := by
  cases T with
  | mk cv t =>
    cases t with
    | fundamental f => cases f <;> rfl
    | class_ c => rw [isPrimary_class_ne u c cv .lvalueReference (by decide) (by decide), isPrimary_class_ne u c cv .rvalueReference (by decide) (by decide)]; rfl
    | reference k r => cases k <;> rfl
    | memberPointer c m => cases m with | mk cm tm => cases tm <;> rfl
    | _ => rfl

/-- `is_arithmetic` is the disjunction of the integral and floating-point
primary categories. -/
theorem isArithmeticType_eq (u : EntityId → Bool) (T : QualType) :
    (isPrimary u .integral T || isPrimary u .floatingPoint T) = isArithmeticType T := by
  cases T with
  | mk cv t =>
    cases t with
    | fundamental f => cases f <;> rfl
    | class_ c => rw [isPrimary_class_ne u c cv .integral (by decide) (by decide), isPrimary_class_ne u c cv .floatingPoint (by decide) (by decide)]; rfl
    | reference k r => cases k <;> rfl
    | memberPointer c m => cases m with | mk cm tm => cases tm <;> rfl
    | _ => rfl

/-- `is_fundamental` is `void`, `std::nullptr_t`, `std::meta::info` or arithmetic. -/
theorem isFundamentalType_eq (u : EntityId → Bool) (T : QualType) :
    (isPrimary u .void T || isPrimary u .nullPointer T || isPrimary u .reflection T
      || isArithmeticType T) = isFundamentalType T := by
  cases T with
  | mk cv t =>
    cases t with
    | fundamental f => cases f <;> rfl
    | class_ c => rw [isPrimary_class_ne u c cv .void (by decide) (by decide), isPrimary_class_ne u c cv .nullPointer (by decide) (by decide), isPrimary_class_ne u c cv .reflection (by decide) (by decide)]; rfl
    | reference k r => cases k <;> rfl
    | memberPointer c m => cases m with | mk cm tm => cases tm <;> rfl
    | _ => rfl

/-- `is_object` holds iff `T` is not a function type, a reference type or
(cv) `void`. -/
theorem isObjectType_eq (u : EntityId → Bool) (T : QualType) :
    (!(isPrimary u .function T || isReferenceType T || isPrimary u .void T)) = isObjectType T := by
  cases T with
  | mk cv t =>
    cases t with
    | fundamental f => cases f <;> rfl
    | class_ c => rw [isPrimary_class_ne u c cv .function (by decide) (by decide), isPrimary_class_ne u c cv .void (by decide) (by decide)]; rfl
    | reference k r => cases k <;> rfl
    | memberPointer c m => cases m with | mk cm tm => cases tm <;> rfl
    | _ => rfl

/-- `is_member_pointer` is the disjunction of the two member-pointer primary
categories. -/
theorem isMemberPointerType_eq (u : EntityId → Bool) (T : QualType) :
    (isPrimary u .memberObjectPointer T || isPrimary u .memberFunctionPointer T) = isMemberPointerType T := by
  cases T with
  | mk cv t =>
    cases t with
    | fundamental f => cases f <;> rfl
    | class_ c => rw [isPrimary_class_ne u c cv .memberObjectPointer (by decide) (by decide), isPrimary_class_ne u c cv .memberFunctionPointer (by decide) (by decide)]; rfl
    | reference k r => cases k <;> rfl
    | memberPointer c m => cases m with | mk cm tm => cases tm <;> rfl
    | _ => rfl

/-- [basic.types.general]/9: `is_scalar` holds iff `T` is arithmetic, an
enumeration, a pointer, a pointer-to-member, `std::meta::info` or
`std::nullptr_t`. -/
theorem isScalarType_eq (u : EntityId → Bool) (T : QualType) :
    (isArithmeticType T || isPrimary u .enum T || isPrimary u .pointer T || isMemberPointerType T
      || isPrimary u .reflection T || isPrimary u .nullPointer T) = isScalarType T := by
  cases T with
  | mk cv t =>
    cases t with
    | fundamental f => cases f <;> rfl
    | class_ c => rw [isPrimary_class_ne u c cv .enum (by decide) (by decide), isPrimary_class_ne u c cv .pointer (by decide) (by decide), isPrimary_class_ne u c cv .reflection (by decide) (by decide), isPrimary_class_ne u c cv .nullPointer (by decide) (by decide)]; rfl
    | reference k r => cases k <;> rfl
    | memberPointer c m => cases m with | mk cm tm => cases tm <;> rfl
    | _ => rfl
/-! ## Type property queries ([meta.unary.prop.query], [meta.reflection.traits]/7–8) -/

/-- `std::rank<T>::value`: the number of dimensions of an array type, `0`
otherwise ([meta.unary.prop.query]). -/
def rankQual : QualType → Nat
  | .mk _ (.array e _) => rankQual e + 1
  | _ => 0

/-- `std::rank<T>::value`. -/
def rank (t : CppType) : Nat := rankQual (.unqual t)

/-- `std::extent<T, I>::value` for a possibly cv-qualified type: the bound of
the `I`-th (zero-based) dimension of `T`; `0` if `T` is not an array type, has
rank at most `I`, or if `I` is 0 and `T` is "array of unknown bound of `U`"
([meta.unary.prop.query]). -/
def extentQual : Nat → QualType → Nat
  | 0, .mk _ (.array _ (some n)) => n
  | 0, _ => 0
  | i + 1, .mk _ (.array e _) => extentQual i e
  | _ + 1, _ => 0

/-- `std::extent<T, I>::value`. -/
def extent (i : Nat) (t : CppType) : Nat := extentQual i (.unqual t)

/-- The rank does not depend on cv-qualification. -/
theorem rankQual_cv (cv : CV) (t : CppType) :
    rankQual (QualType.mk cv t) = rankQual (QualType.unqual t) := by
  cases t <;> rfl

/-- The extent does not depend on cv-qualification. -/
theorem extentQual_cv (i : Nat) (cv : CV) (t : CppType) :
    extentQual i (QualType.mk cv t) = extentQual i (QualType.unqual t) := by
  cases i with
  | zero =>
    cases t with
    | array e bound => cases bound <;> rfl
    | _ => rfl
  | succ i => cases t <;> rfl

theorem rank_array (e : QualType) (n : Option Nat) : rank (.array e n) = rank e.ty + 1 := by
  cases e with
  | mk cv ty =>
    show rankQual (QualType.mk cv ty) + 1 = rankQual (QualType.unqual ty) + 1
    rw [rankQual_cv]



/-- Non-array types have rank 0. -/
theorem rank_not_array (t : CppType) (h : ¬ t.isArray) : rank t = 0 := by
  cases t with
  | array e n => exact absurd rfl h
  | _ => rfl

/-- `extent` is 0 for a non-array type. -/
theorem extent_not_array (i : Nat) (t : CppType) (h : ¬ t.isArray) : extent i t = 0 := by
  cases t with
  | array e n => exact absurd rfl h
  | _ => cases i <;> rfl

/-- The extent of dimension `I + 1` of an array is the extent of dimension
`I` of its element type. -/
theorem extent_succ_array (i : Nat) (e : QualType) (n : Option Nat) :
    extent (i + 1) (.array e n) = extent i e.ty := by
  cases e with
  | mk cv ty =>
    show extentQual i (QualType.mk cv ty) = extentQual i (QualType.unqual ty)
    rw [extentQual_cv]

/-- The extent of a dimension beyond the rank is 0. -/
theorem extent_zero_of_le (i : Nat) (t : CppType) (h : rank t ≤ i) : extent i t = 0 := by
  cases i with
  | zero =>
    cases t with
    | array e n =>
      cases n with
      | none => rfl
      | some k => simp only [rank, rankQual, QualType.unqual] at h; omega
    | _ => rfl
  | succ i =>
    cases t with
    | array e n =>
      rw [rank_array] at h
      rw [Nat.succ_le_succ_iff] at h
      rw [extent_succ_array]
      exact extent_zero_of_le i e.ty h
    | _ => rfl

/-- The extent of dimension 0 of an array of known bound is that bound. -/
theorem extent_zero_array (e : QualType) (n : Nat) : extent 0 (.array e (some n)) = n := rfl

/-- The extent of dimension 0 of an array of unknown bound is 0. -/
theorem extent_zero_unbounded (e : QualType) : extent 0 (.array e none) = 0 := rfl

/-- The extent of a cv-qualified type does not depend on the qualifiers. -/
theorem extent_cv (i : Nat) (cv : CV) (t : CppType) : extentQual i (QualType.mk cv t) = extent i t :=
  extentQual_cv i cv t

/-- The rank of a cv-qualified type does not depend on the qualifiers. -/
theorem rank_cv (cv : CV) (t : CppType) : rankQual (QualType.mk cv t) = rank t :=
  rankQual_cv cv t

/-! ### The examples of [meta.unary.prop.query]/4–5 -/

#guard rank (.fundamental .int) = 0
#guard rank (.array (.unqual (.fundamental .int)) (some 2)) = 1
#guard rank (.array (.unqual (.array (.unqual (.fundamental .int)) (some 4))) none) = 2

#guard extent 0 (.fundamental .int) = 0
#guard extent 0 (.array (.unqual (.fundamental .int)) (some 2)) = 2
#guard extent 0 (.array (.unqual (.array (.unqual (.fundamental .int)) (some 4))) (some 2)) = 2
#guard extent 0 (.array (.unqual (.array (.unqual (.fundamental .int)) (some 4))) none) = 0
#guard extent 1 (.fundamental .int) = 0
#guard extent 1 (.array (.unqual (.fundamental .int)) (some 2)) = 0
#guard extent 1 (.array (.unqual (.array (.unqual (.fundamental .int)) (some 4))) (some 2)) = 4
#guard extent 1 (.array (.unqual (.array (.unqual (.fundamental .int)) (some 4))) none) = 4

end CppStd.Meta.Part04
