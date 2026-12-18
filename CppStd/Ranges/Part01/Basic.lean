import CppStd.Core
import CppStd.Ranges.Part01.TypeEq

/-!
# [ranges.general], type vocabulary and the `<ranges>` integer-like helpers

* Table [tab:range.summary] ([ranges.general]/2).
* The type transformations of [meta.trans] that [range.access] and
  [range.req] apply (`remove_cv_t`, `remove_reference_t`, `remove_cvref_t`,
  `remove_all_extents_t`, `extent_v`, `add_pointer_t`), as minimal local
  definitions.
* Integer-like types ([iterator.concept.winc]) as an implementation
  parameter, and *make-unsigned-like-t*, *to-unsigned-like*,
  *make-signed-like-t* ([ranges.syn]/1–2).
-/

namespace CppStd.Ranges.Part01

/-! ## [ranges.general] -/

/-- [ranges.general]/2: the subclauses summarized by Table
[tab:range.summary]. -/
inductive Subclause where
  | rangeAccess | rangeReq | rangeUtility | rangeFactories | rangeAdaptors | coroGenerator
  deriving Repr, DecidableEq

/-- Headers named in Table [tab:range.summary] and [range.access.general]/1. -/
inductive Header where
  | ranges | generator | iterator
  deriving Repr, DecidableEq

/-- [ranges.general]/2: a row of Table [tab:range.summary]. -/
structure SummaryRow where
  subclause : Subclause
  /-- The stable label of the subclause. -/
  label : String
  title : String
  header : Header
  deriving Repr, DecidableEq

/-- [ranges.general]/2, Table [tab:range.summary] "Ranges library summary":
range and view requirements, range primitives (`<ranges>`) and range
generators (`<generator>`). -/
def rangeSummary : List SummaryRow :=
  [ ⟨.rangeAccess,    "range.access",    "Range access",     .ranges⟩,
    ⟨.rangeReq,       "range.req",       "Requirements",     .ranges⟩,
    ⟨.rangeUtility,   "range.utility",   "Range utilities",  .ranges⟩,
    ⟨.rangeFactories, "range.factories", "Range factories",  .ranges⟩,
    ⟨.rangeAdaptors,  "range.adaptors",  "Range adaptors",   .ranges⟩,
    ⟨.coroGenerator,  "coro.generator",  "Range generators", .generator⟩ ]

/-- [ranges.general]/1–2: what a component of the Clause deals with. -/
inductive ComponentKind where
  | rangeRequirements | viewRequirements | rangePrimitives | rangeGenerators | rangeComponents
  deriving Repr, DecidableEq

/-- [ranges.general]/2: the component kinds each summarized subclause
describes ("range and view requirements, and components for range primitives
and range generators"). -/
def Subclause.describes : Subclause → List ComponentKind
  | .rangeAccess => [.rangePrimitives]
  | .rangeReq => [.rangeRequirements, .viewRequirements]
  | .rangeUtility | .rangeFactories | .rangeAdaptors => [.rangeComponents]
  | .coroGenerator => [.rangeGenerators]

#guard rangeSummary.length = 6
#guard (rangeSummary.map (·.subclause)).eraseDups.length = 6
#guard (rangeSummary.filter (·.header = .ranges)).map (·.label) =
  ["range.access", "range.req", "range.utility", "range.factories", "range.adaptors"]

/-- [ranges.general]/2: every kind of component the paragraph lists is
described by some row of the table. -/
theorem summary_covers (k : ComponentKind) :
    ∃ r ∈ rangeSummary, k ∈ r.subclause.describes := by
  cases k <;> simp [rangeSummary, Subclause.describes]

/-! ## Type transformations ([meta.trans], owned by [meta]) -/

mutual
/-- [meta.trans.cv] `remove_cv_t` on the type part: cv-qualification of an
array type is that of its elements ([basic.type.qualifier]/3), so the
qualifiers are stripped through array types. -/
def stripCVType : CppType → CppType
  | .array e n => .array (stripCVQual e) n
  | t => t
/-- [meta.trans.cv] `remove_cv_t`. -/
def stripCVQual : QualType → QualType
  | .mk _ t => .mk {} (stripCVType t)
end

/-- [meta.trans.cv] `remove_cv_t<T>`. -/
abbrev removeCV (T : QualType) : QualType := stripCVQual T

/-- [meta.trans.ref] `remove_reference_t<T>`. -/
def removeReference : QualType → QualType
  | .mk _ (.reference _ r) => r
  | q => q

/-- [meta.trans.other] `remove_cvref_t<T>`. -/
def removeCVRef (T : QualType) : QualType := removeCV (removeReference T)

/-- [meta.unary.cat] `is_lvalue_reference_v<T>`. -/
def isLvalueReference : QualType → Bool
  | .mk _ (.reference .lvalue _) => true
  | _ => false

/-- [meta.unary.cat] `is_rvalue_reference_v<T>`. -/
def isRvalueReference : QualType → Bool
  | .mk _ (.reference .rvalue _) => true
  | _ => false

mutual
/-- [meta.trans.arr] `remove_all_extents_t` (on the type part). -/
def allExtentsType (cv : CV) : CppType → QualType
  | .array e _ => allExtentsQual cv e
  | t => .mk cv t
/-- [meta.trans.arr] `remove_all_extents_t`; qualifiers of enclosing array
types are those of the element. -/
def allExtentsQual (cv : CV) : QualType → QualType
  | .mk c t => allExtentsType (cv.union c) t
end

/-- [meta.trans.arr] `remove_all_extents_t<T>`. -/
def removeAllExtents (T : QualType) : QualType := allExtentsQual {} T

/-- [term.array.type]: `T` is an array type. -/
def isArrayType (T : QualType) : Bool := T.ty.isArray

/-- [term.array.type] / [dcl.array]: `T` is an array of unknown bound. -/
def isArrayOfUnknownBound : QualType → Bool
  | .mk _ (.array _ none) => true
  | _ => false

/-- [meta.unary.prop.query] `extent_v<T>`: the bound of the first dimension
(`0` for non-arrays and arrays of unknown bound). -/
def extent : QualType → Nat
  | .mk _ (.array _ (some n)) => n
  | _ => 0

/-- The element type of an array type, carrying the array's own qualifiers
([basic.type.qualifier]/3); `none` for non-arrays. -/
def arrayElement : QualType → Option QualType
  | .mk c (.array e _) => some (e.addCV c)
  | _ => none

/-- "`T` is a class or enumeration type" ([range.access.begin]/2.5 and
siblings). -/
def isClassOrEnum (T : QualType) : Bool := T.ty.isClass || T.ty.isEnum

/-- [meta.trans.ptr] `add_pointer_t<T>` for a referenceable or `void` type:
pointer to `remove_reference_t<T>`. -/
def addPointer (T : QualType) : CppType := .pointer (removeReference T)

/-- "pointer to object type" ([basic.compound]/3): a pointer whose pointee is
an object type. -/
def isPointerToObject : CppType → Bool
  | .pointer q => q.ty.isObjectType
  | _ => false

#guard removeCV (.mk .c (.fundamental .int)) = .mk {} (.fundamental .int)
#guard removeCV (.mk {} (.array (.mk .c (.fundamental .int)) (some 3))) =
  .mk {} (.array (.mk {} (.fundamental .int)) (some 3))
#guard removeAllExtents (.mk {} (.array (.mk {} (.array (.mk .c (.fundamental .int)) (some 2))) none)) =
  .mk .c (.fundamental .int)
#guard extent (.mk {} (.array (.mk {} (.fundamental .int)) (some 7))) = 7
#guard removeCVRef (.mk {} (.reference .rvalue (.mk .cv (.fundamental .int)))) =
  .mk {} (.fundamental .int)

/-- `remove_cv_t` yields a cv-unqualified type. -/
theorem removeCV_cv (T : QualType) : (removeCV T).cv = {} := by
  cases T; simp [removeCV, stripCVQual, QualType.cv]

/-! ## Integer-like types ([iterator.concept.winc]) -/

/-- The implementation's integer-like types. [iterator.concept.winc]/2–4 make
the set of integer-class types implementation-defined and [ranges.syn]/1–2
leave the unsigned/signed counterparts of integer-class types unspecified;
they are parameters here, with the constraints the draft imposes as fields. -/
structure IntegerModel where
  /-- Widths and signedness of the integral types ([basic.fundamental]). -/
  impl : Implementation
  /-- `ptrdiff_t` ([support.types.layout]): an implementation-defined signed
  integer type. -/
  ptrdiffT : Fundamental
  ptrdiff_signed : ptrdiffT.isSignedInteger = true
  /-- `size_t` ([support.types.layout]): an implementation-defined unsigned
  integer type. -/
  sizeT : Fundamental
  size_unsigned : sizeT.isUnsignedInteger = true
  /-- [meta.trans.sign] `make_unsigned_t` on integral types that are not
  signed or unsigned integer types (character types): "the unsigned integer
  type with smallest rank for which `sizeof(T) == sizeof(type)`". -/
  sameSizeUnsigned : Fundamental → Fundamental
  sameSizeUnsigned_spec : ∀ f, f.isIntegral = true →
    (sameSizeUnsigned f).isUnsignedInteger = true ∧
    impl.width (sameSizeUnsigned f) = impl.width f
  /-- [meta.trans.sign] `make_signed_t` on character types. -/
  sameSizeSigned : Fundamental → Fundamental
  sameSizeSigned_spec : ∀ f, f.isIntegral = true →
    (sameSizeSigned f).isSignedInteger = true ∧
    impl.width (sameSizeSigned f) = impl.width f
  /-- [iterator.concept.winc]/2: the implementation-defined set of
  integer-class types. -/
  isIntegerClass : CppType → Bool
  /-- [iterator.concept.winc]/3: signed-integer-class or
  unsigned-integer-class. -/
  classSigned : CppType → Bool
  /-- [iterator.concept.winc]/3: the width `N` of an integer-class type. -/
  classWidth : CppType → Nat
  /-- Integer-class types are distinct from the integral types. -/
  class_not_fundamental : ∀ f, isIntegerClass (.fundamental f) = false
  /-- [iterator.concept.winc]/3: "The width of an integer-class type is
  greater than that of every integral type of the same signedness." -/
  class_width_gt : ∀ t f, isIntegerClass t = true → f.isIntegral = true →
    impl.isSigned f = classSigned t → impl.width f < classWidth t
  /-- [ranges.syn]/1: the "corresponding unspecified unsigned-integer-like
  type of the same width" of an integer-class type. -/
  unsignedClassOf : CppType → CppType
  unsignedClassOf_spec : ∀ t, isIntegerClass t = true →
    isIntegerClass (unsignedClassOf t) = true ∧ classSigned (unsignedClassOf t) = false ∧
    classWidth (unsignedClassOf t) = classWidth t
  /-- [ranges.syn]/2: the "corresponding unspecified signed-integer-like type
  of the same width". -/
  signedClassOf : CppType → CppType
  signedClassOf_spec : ∀ t, isIntegerClass t = true →
    isIntegerClass (signedClassOf t) = true ∧ classSigned (signedClassOf t) = true ∧
    classWidth (signedClassOf t) = classWidth t

namespace IntegerModel
variable (M : IntegerModel)

/-- [iterator.concept.winc]/4: "A type `I` other than cv `bool` is
*integer-like* if it models `integral<I>` or if it is an integer-class
type." (Stated on the cv-unqualified type.) -/
def isIntegerLike : CppType → Bool
  | .fundamental f => f.isIntegral && f != .bool
  | t => M.isIntegerClass t

/-- [iterator.concept.winc]/4: *signed-integer-like*. -/
def isSignedIntegerLike : CppType → Bool
  | .fundamental f => f.isIntegral && f != .bool && M.impl.isSigned f
  | t => M.isIntegerClass t && M.classSigned t

/-- [iterator.concept.winc]/4: *unsigned-integer-like*. -/
def isUnsignedIntegerLike : CppType → Bool
  | .fundamental f => f.isIntegral && f != .bool && !M.impl.isSigned f
  | t => M.isIntegerClass t && !M.classSigned t

/-- Width of an integer-like type ([basic.fundamental],
[iterator.concept.winc]/3). -/
def widthOf : CppType → Nat
  | .fundamental f => M.impl.width f
  | t => M.classWidth t

/-- [ranges.syn]/1: "*make-unsigned-like-t*`<X>` denotes `make_unsigned_t<X>`
if `X` is an integer type; otherwise, it denotes a corresponding unspecified
unsigned-integer-like type of the same width as `X`." For integral `X`,
`make_unsigned_t` is given by [meta.trans.sign]. -/
def makeUnsignedLike : CppType → CppType
  | .fundamental f =>
    if f.isUnsignedInteger then .fundamental f
    else if f.isSignedInteger then .fundamental f.toUnsigned
    else .fundamental (M.sameSizeUnsigned f)
  | t => M.unsignedClassOf t

/-- [ranges.syn]/2: "*make-signed-like-t*`<X>` for an integer-like type `X`
denotes `make_signed_t<X>` if `X` is an integer type; otherwise, it denotes a
corresponding unspecified signed-integer-like type of the same width as
`X`." -/
def makeSignedLike : CppType → CppType
  | .fundamental f =>
    if f.isSignedInteger then .fundamental f
    else if f.isUnsignedInteger then .fundamental f.toSigned
    else .fundamental (M.sameSizeSigned f)
  | t => M.signedClassOf t

/-- [basic.fundamental]/2,11: an unsigned integer type is integral, is not
`bool`, and is unsigned under every implementation. -/
theorem unsigned_facts (f : Fundamental) (h : f.isUnsignedInteger = true) :
    f.isIntegral = true ∧ (f != .bool) = true ∧ M.impl.isSigned f = false := by
  cases f <;> simp_all [Fundamental.isUnsignedInteger, Fundamental.isStandardUnsigned,
    Fundamental.isIntegral, Fundamental.isSignedInteger, Fundamental.isStandardSigned,
    Fundamental.isCharacter, Implementation.isSigned]

/-- [basic.fundamental]/1–2: a signed integer type is integral, not `bool`,
signed, and has a corresponding unsigned integer type. -/
theorem signed_facts (f : Fundamental) (h : f.isSignedInteger = true) :
    f.isIntegral = true ∧ (f != .bool) = true ∧ M.impl.isSigned f = true ∧
    f.toUnsigned.isUnsignedInteger = true ∧ f.isUnsignedInteger = false := by
  cases f <;> simp_all [Fundamental.isUnsignedInteger, Fundamental.isStandardUnsigned,
    Fundamental.isIntegral, Fundamental.isSignedInteger, Fundamental.isStandardSigned,
    Fundamental.isCharacter, Implementation.isSigned, Fundamental.toUnsigned]

/-- [basic.fundamental]/2: the signed type corresponding to an unsigned
integer type, and the round trip back. -/
theorem toSigned_facts (f : Fundamental) (h : f.isUnsignedInteger = true) :
    f.toSigned.isSignedInteger = true ∧ f.toSigned.toUnsigned = f := by
  cases f <;> simp_all [Fundamental.isUnsignedInteger, Fundamental.isStandardUnsigned,
    Fundamental.isSignedInteger, Fundamental.isStandardSigned,
    Fundamental.toUnsigned, Fundamental.toSigned]

/-- [ranges.syn]/1: for an integer-like `X`, *make-unsigned-like-t*`<X>` is
an unsigned-integer-like type of the same width as `X`. -/
theorem makeUnsignedLike_spec (X : CppType) (h : M.isIntegerLike X = true) :
    M.isUnsignedIntegerLike (M.makeUnsignedLike X) = true ∧
    M.widthOf (M.makeUnsignedLike X) = M.widthOf X := by
  cases X with
  | fundamental f =>
    simp only [isIntegerLike, Bool.and_eq_true] at h
    simp only [makeUnsignedLike]
    by_cases hu : f.isUnsignedInteger = true
    · have := M.unsigned_facts f hu
      simp [hu, isUnsignedIntegerLike, widthOf, this]
    · by_cases hs : f.isSignedInteger = true
      · have hf := M.signed_facts f hs
        have := M.unsigned_facts _ hf.2.2.2.1
        simp [hu, hs, isUnsignedIntegerLike, widthOf, this, M.impl.width_unsigned]
      · have hf := M.sameSizeUnsigned_spec f h.1
        have := M.unsigned_facts _ hf.1
        simp [hu, hs, isUnsignedIntegerLike, widthOf, this, hf.2]
  | pointer q | reference k q | array e n | function r p v c q n | class_ i | enum i
  | memberPointer c m =>
    simp only [isIntegerLike] at h
    have := M.unsignedClassOf_spec _ h
    generalize hu : M.unsignedClassOf _ = u at this
    have hnf : ∀ f, u ≠ .fundamental f := by
      intro f hf; rw [hf, M.class_not_fundamental] at this; simp at this
    simp only [makeUnsignedLike, hu]
    cases u with
    | fundamental f => exact absurd rfl (hnf f)
    | _ => simp [isUnsignedIntegerLike, widthOf, this]

/-- [ranges.syn]/2: for an integer-like `X`, *make-signed-like-t*`<X>` is a
signed-integer-like type of the same width as `X`. -/
theorem makeSignedLike_spec (X : CppType) (h : M.isIntegerLike X = true) :
    M.isSignedIntegerLike (M.makeSignedLike X) = true ∧
    M.widthOf (M.makeSignedLike X) = M.widthOf X := by
  cases X with
  | fundamental f =>
    simp only [isIntegerLike, Bool.and_eq_true] at h
    simp only [makeSignedLike]
    by_cases hs : f.isSignedInteger = true
    · have := M.signed_facts f hs
      simp [hs, isSignedIntegerLike, widthOf, this]
    · by_cases hu : f.isUnsignedInteger = true
      · have hf := toSigned_facts f hu
        have := M.signed_facts _ hf.1
        have hw : M.impl.width f.toSigned = M.impl.width f := by
          have := M.impl.width_unsigned f.toSigned
          rw [hf.2] at this; exact this.symm
        simp [hu, hs, isSignedIntegerLike, widthOf, this, hw]
      · have hf := M.sameSizeSigned_spec f h.1
        have := M.signed_facts _ hf.1
        simp [hu, hs, isSignedIntegerLike, widthOf, this, hf.2]
  | pointer q | reference k q | array e n | function r p v c q n | class_ i | enum i
  | memberPointer c m =>
    simp only [isIntegerLike] at h
    have := M.signedClassOf_spec _ h
    generalize hu : M.signedClassOf _ = u at this
    have hnf : ∀ f, u ≠ .fundamental f := by
      intro f hf; rw [hf, M.class_not_fundamental] at this; simp at this
    simp only [makeSignedLike, hu]
    cases u with
    | fundamental f => exact absurd rfl (hnf f)
    | _ => simp [isSignedIntegerLike, widthOf, this]

end IntegerModel

/-! ## Conversions between integer-like types -/

/-- [iterator.concept.winc]/6 (and [conv.integral]/3): the result of
converting `x` to an integer-like type of width `w` "is the unique value of
the destination type that is congruent to the source modulo `2^N`". -/
def convertValue (signed : Bool) (w : Nat) (x : Int) : Int :=
  if signed then (x + 2 ^ (w - 1)) % 2 ^ w - 2 ^ (w - 1) else x % 2 ^ w

/-- [ranges.syn]/1: "*to-unsigned-like*`(x)` is `x` explicitly converted to
*make-unsigned-like-t*`<X>`": the value, for `X` of width `w`. -/
def toUnsignedLike (w : Nat) (x : Int) : Int := convertValue false w x

/-- Range of representable values of an integer-like type of the given
signedness and width ([iterator.concept.winc]/3, [basic.fundamental]/1–2). -/
def representableIn (signed : Bool) (w : Nat) (v : Int) : Prop :=
  if signed then -(2 ^ (w - 1) : Int) ≤ v ∧ v < 2 ^ (w - 1) else 0 ≤ v ∧ v < 2 ^ w

/-- [iterator.concept.winc]/3: representability is decidable. -/
instance (s : Bool) (w : Nat) (v : Int) : Decidable (representableIn s w v) := by
  unfold representableIn; split <;> infer_instance

/-- `2^w` is positive (the modulus of [iterator.concept.winc]/6). -/
theorem two_pow_pos (w : Nat) : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)

/-- [ranges.syn]/1: *to-unsigned-like*`(x)` is representable in the unsigned
type of the same width. -/
theorem toUnsignedLike_representable (w : Nat) (x : Int) :
    representableIn false w (toUnsignedLike w x) := by
  simp only [representableIn, toUnsignedLike, convertValue, Bool.false_eq_true, ite_false]
  exact ⟨Int.emod_nonneg _ (Int.ne_of_gt (two_pow_pos w)), Int.emod_lt_of_pos _ (two_pow_pos w)⟩

/-- [ranges.syn]/1 with [iterator.concept.winc]/6: *to-unsigned-like*`(x)` is
congruent to `x` modulo `2^w`. -/
theorem toUnsignedLike_congr (w : Nat) (x : Int) :
    toUnsignedLike w x % 2 ^ w = x % 2 ^ w := by
  simp [toUnsignedLike, convertValue, Int.emod_emod_of_dvd]

/-- [ranges.syn]/1: converting a non-negative value that fits (in particular
a non-negative `end - begin` difference of the same width) does not change
it. -/
theorem toUnsignedLike_id (w : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ w) :
    toUnsignedLike w x = x := by
  simp [toUnsignedLike, convertValue, Int.emod_eq_of_lt h0 h1]

/-- [iterator.concept.winc]/6: the converted value is unique: a representable
value congruent to the source is the conversion result (unsigned case). -/
theorem toUnsignedLike_unique (w : Nat) (x y : Int) (hy : representableIn false w y)
    (hc : y % 2 ^ w = x % 2 ^ w) : y = toUnsignedLike w x := by
  simp only [representableIn, Bool.false_eq_true, ite_false] at hy
  simp only [toUnsignedLike, convertValue, Bool.false_eq_true, ite_false]
  rw [← hc, Int.emod_eq_of_lt hy.1 hy.2]

/-- Conversion to a signed integer-like type of width `w ≥ 1` yields a
representable value ([iterator.concept.winc]/6); used by `ranges::ssize`
([range.prim.ssize]/2). -/
theorem convertValue_signed_representable (w : Nat) (hw : 0 < w) (x : Int) :
    representableIn true w (convertValue true w x) := by
  have hp : (2 : Int) ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    have : w = (w - 1) + 1 := by omega
    conv => lhs; rw [this, Int.pow_succ]
    omega
  simp only [representableIn, convertValue, ite_true]
  have h1 := Int.emod_nonneg (x + 2 ^ (w - 1)) (Int.ne_of_gt (two_pow_pos w))
  have h2 := Int.emod_lt_of_pos (x + 2 ^ (w - 1)) (two_pow_pos w)
  omega

/-- A value already representable in the signed destination is unchanged by
the conversion ([range.prim.ssize]/2: `static_cast<D>(ranges::size(t))`
preserves every size that fits). -/
theorem convertValue_signed_id (w : Nat) (hw : 0 < w) (x : Int)
    (h : representableIn true w x) : convertValue true w x = x := by
  have hp : (2 : Int) ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    have : w = (w - 1) + 1 := by omega
    conv => lhs; rw [this, Int.pow_succ]
    omega
  simp only [representableIn, ite_true] at h
  simp only [convertValue, ite_true]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

#guard toUnsignedLike 8 (-1) = 255
#guard toUnsignedLike 16 5 = 5
#guard convertValue true 8 200 = -56
#guard convertValue true 64 12 = 12

end CppStd.Ranges.Part01
