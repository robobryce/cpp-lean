import CppStd.Core

/-!
# Type-level metafunctions used by [iterator.requirements]

The iterator subclause computes associated types with the transformations of
[meta.unary.prop] and [meta.type.syn]. They are not in `CppStd.Core`; they are
defined here as minimal local definitions over `CppStd.QualType`. Facts that
need information outside the type syntax (member lookup, conversions between
types, concept satisfaction) are oracles of `CppStd.Iterators.Part02.Lang`.
-/

namespace CppStd.Iterators.Part02

open CppStd

/-! ## Type-level transformations of [meta.type.syn] and predicates of [meta.unary.prop] -/

/-- `remove_reference_t<T>` ([meta.trans.ref]): the referent type of a
reference type, otherwise `T`. -/
def removeReference (q : QualType) : QualType :=
  match QualType.ty q with
  | .reference _ r => r
  | _ => q

/-- `remove_cvref_t<T>` ([meta.trans.cv]): `remove_cv_t<remove_reference_t<T>>`. -/
def removeCVRef (q : QualType) : QualType := (removeReference q).removeCV

/-- `remove_extent_t<T>` ([meta.trans.arr]): for an array type, its element
type; otherwise `T`. -/
def removeExtent (q : QualType) : QualType :=
  match QualType.ty q with
  | .array e _ => e
  | _ => q

/-- `add_pointer_t<T>` ([meta.trans.ptr]): `remove_reference_t<T>*`. -/
def addPointer (q : QualType) : QualType := QualType.unqual (.pointer (removeReference q))

/-- `decay_t<T>` ([meta.type.decay]): arrays decay to pointers to their
elements, functions to pointers to functions, top-level cv is removed. -/
def decay (q : QualType) : QualType :=
  match QualType.ty q with
  | .array e _ => QualType.unqual (.pointer e)
  | .function ret ps v cv r n => QualType.unqual (.pointer (QualType.mk {} (.function ret ps v cv r n)))
  | _ => q.removeCV

/-- `is_object_v<T>` ([meta.unary.prop]): `T` is not a function, reference or
(possibly cv-qualified) `void`. -/
def isObject (q : QualType) : Bool := CppType.isObjectType (QualType.ty q)

/-- `is_array_v<T>` ([meta.unary.prop]). -/
def isArray (q : QualType) : Bool := CppType.isArray (QualType.ty q)

/-- `is_reference_v<T>` ([meta.unary.prop]). -/
def isReference (q : QualType) : Bool := CppType.isReference (QualType.ty q)

/-- `is_lvalue_reference_v<T>` ([meta.unary.prop]). -/
def isLvalueReference (q : QualType) : Bool :=
  match QualType.ty q with
  | .reference .lvalue _ => true
  | _ => false

/-- `is_void_v<T>` ([meta.unary.prop]). -/
def isVoid (q : QualType) : Bool := CppType.isVoid (QualType.ty q)

/-- `make_signed_t<T>` ([meta.make.sig]): the corresponding signed integer type;
`none` if `T` is not an integral type (or is `bool`, for which the result is
unspecified in [basic.fundamental]; the draft's use
`make_signed_t<decltype(a - b)>` in [incrementable.traits] presumes an integral
type anyway). -/
def makeSignedFundamental (f : Fundamental) : Option Fundamental :=
  match f with
  | .char => some .signedChar
  | .signedChar | .short | .int | .long | .longLong => some f
  | .extSigned _ => some f
  | .unsignedChar => some .signedChar | .unsignedShort => some .short | .unsignedInt => some .int
  | .unsignedLong => some .long | .unsignedLongLong => some .longLong
  | .extUnsigned i => some (.extSigned i)
  | _ => none

def makeSigned (q : QualType) : Option QualType :=
  match QualType.ty q with
  | .fundamental f => (makeSignedFundamental f).map (fun g => QualType.mk (QualType.cv q) (.fundamental g))
  | _ => none

/-- `integral` concept ([concept.integral]) = `is_integral_v<I>`. -/
def isIntegral (q : QualType) : Bool := CppType.isIntegral (QualType.ty q)

/-- `is_signed_v<I>` ([meta.unary.prop]): true for signed integer types. -/
def isSignedType (q : QualType) : Bool :=
  match QualType.ty q with
  | .fundamental f => f.isSignedInteger
  | _ => false

/-- `is_unsigned_v<I>` ([meta.unary.prop]). -/
def isUnsignedType (q : QualType) : Bool :=
  match QualType.ty q with
  | .fundamental f => f.isUnsignedInteger
  | _ => false

/-- `signed_integral<I>` ([concept.integral]) = `integral<I> && is_signed_v<I>`. -/
def signedIntegral (q : QualType) : Bool := isIntegral q && isSignedType q

/-- `unsigned_integral<I>` ([concept.integral]). -/
def unsignedIntegral (q : QualType) : Bool := isIntegral q && isUnsignedType q

/-- `bool` (possibly cv-qualified), excluded from integer-likeness. -/
def isCvBool (q : QualType) : Bool :=
  match QualType.ty q with
  | .fundamental .bool => true
  | _ => false

theorem isCvBool_eq {q : QualType} (h : isCvBool q = true) : QualType.ty q = .fundamental .bool := by
  cases q with
  | mk cv t =>
    cases t with
    | fundamental f => cases f <;> simp_all [isCvBool, QualType.ty]
    | _ => simp [isCvBool, QualType.ty] at h

/-- cv-qualified `bool` is integral but neither signed nor unsigned. -/
theorem isCvBool_integral {q : QualType} (h : isCvBool q = true) : isIntegral q = true := by
  show CppType.isIntegral (QualType.ty q) = true
  rw [isCvBool_eq h]; rfl

/-- A reference to a reference is ill-formed ([dcl.ref]); `removeReference` is
idempotent on types that do not contain one. -/
def noRefRef (q : QualType) : Bool :=
  match QualType.ty q with
  | .reference _ r => isReference r
  | _ => false

/-! ### Consequences -/

theorem removeCV_eq (q : QualType) : q.removeCV = QualType.mk {} (QualType.ty q) := rfl
theorem ty_removeCV (q : QualType) : QualType.ty q.removeCV = QualType.ty q := rfl
theorem cv_removeCV (q : QualType) : QualType.cv q.removeCV = CV.none := rfl
theorem removeCV_idem (q : QualType) : q.removeCV.removeCV = q.removeCV := rfl

theorem removeReference_idem {q : QualType} (h : noRefRef q = false) :
    removeReference (removeReference q) = removeReference q := by
  cases q with
  | mk cv t =>
    cases t with
    | reference _ r =>
      simp only [noRefRef, QualType.ty] at h
      cases r with
      | mk cr tr =>
        cases tr with
        | reference _ _ =>
          simp only [isReference, CppType.isReference, QualType.ty] at h; exact absurd h (by simp)
        | _ => simp only [removeReference, QualType.ty]
    | _ => simp only [removeReference, QualType.ty]

/-- `remove_cvref_t` is idempotent on well-formed types. -/
theorem removeCVRef_idem {q : QualType} (h : noRefRef q = false) :
    removeCVRef (removeCVRef q) = removeCVRef q := by
  unfold removeCVRef
  cases q with
  | mk cv t =>
    cases t with
    | reference _ r =>
      simp only [noRefRef, QualType.ty] at h
      cases r with
      | mk cr tr =>
        cases tr with
        | reference _ _ =>
          simp only [isReference, CppType.isReference, QualType.ty] at h; exact absurd h (by simp)
        | _ => simp only [removeReference, QualType.removeCV, QualType.ty]
    | _ => simp only [removeReference, QualType.removeCV, QualType.ty]

/-- `remove_cvref_t` strips all cv-qualifiers. -/
theorem removeCVRef_strips_cv (q : QualType) : QualType.cv (removeCVRef q) = CV.none := cv_removeCV _

/-- `remove_cvref_t` keeps a non-reference type's underlying type. -/
theorem removeCVRef_nonref {q : QualType} (h : isReference q = false) :
    removeCVRef q = q.removeCV := by
  unfold removeCVRef
  cases q with
  | mk cv t =>
    cases t with
    | reference _ _ => simp [isReference, CppType.isReference, QualType.ty] at h
    | _ => simp only [removeReference, QualType.ty]

/-- Reference types are never object types. -/
theorem isObject_not_reference {q : QualType} (h : isReference q = true) : isObject q = false := by
  unfold isObject
  cases q with
  | mk cv t =>
    cases t with
    | reference _ _ => rfl
    | _ => simp only [isReference, CppType.isReference, QualType.ty] at h; simp at h

/-- Pointers to object types are object types themselves; used by the
`incrementable_traits<T*>` partial specialization. -/
theorem isObject_pointer {t : QualType} : isObject (QualType.unqual (.pointer t)) = true := by
  unfold isObject
  simp only [CppType.isObjectType, CppType.isFunction, CppType.isReference, CppType.isVoid, QualType.ty,
    QualType.unqual, Bool.not_false, Bool.and_true]

/-- Lvalue references are not object types, so `T&` is excluded from the
pointer specializations of the traits templates. -/
theorem isObject_lvalueRef {t : QualType} : isObject (QualType.unqual (.reference .lvalue t)) = false :=
  isObject_not_reference (by simp [isReference, CppType.isReference, QualType.ty, QualType.unqual])

theorem makeSigned_integral {q : QualType} (h : (makeSigned q).isSome = true) :
    ∃ f, QualType.ty q = .fundamental f ∧ f.isIntegral = true ∧ f ≠ .bool := by
  cases q with
  | mk cv t =>
    cases t with
    | fundamental f =>
      simp only [makeSigned, QualType.ty, Option.isSome_map] at h
      refine ⟨f, rfl, ?_, ?_⟩
      · cases f <;> simp_all [makeSignedFundamental, Fundamental.isIntegral, Fundamental.isCharacter,
          Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, Fundamental.isStandardSigned,
          Fundamental.isStandardUnsigned]
      · cases f <;> simp_all [makeSignedFundamental]
    | _ => simp only [makeSigned, QualType.ty] at h; simp at h

theorem makeSigned_signed {q r : QualType} (h : makeSigned q = some r) : isSignedType r = true := by
  cases q with
  | mk cv t =>
    cases t with
    | fundamental f =>
      cases f with
      | void | nullptrT | bool | char8T | char16T | char32T | wcharT | float | double | longDouble | extFloat _ | metaInfo =>
          simp [makeSigned, QualType.ty, makeSignedFundamental] at h
      | char | signedChar | short | int | long | longLong | extSigned _ | unsignedChar | unsignedShort
        | unsignedInt | unsignedLong | unsignedLongLong | extUnsigned _ =>
          simp only [makeSigned, QualType.ty, makeSignedFundamental, Option.map_some, Option.some.injEq] at h
          subst h; rfl
    | _ => simp only [makeSigned, QualType.ty] at h; simp at h

end CppStd.Iterators.Part02
