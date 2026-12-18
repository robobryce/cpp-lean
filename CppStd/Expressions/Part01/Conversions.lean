import CppStd.Expressions.Part01.TypeContext

/-!
# The standard conversions: [conv.lval], [conv.array], [conv.func],
[conv.rval], [conv.prom], [conv.fpprom], [conv.integral], [conv.double],
[conv.fpint], [conv.ptr], [conv.mem], [conv.fctptr], [conv.bool] and the
usual arithmetic conversions [expr.arith.conv].
-/

namespace CppStd.Expressions.Part01

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Scalar values -/

/-- A value of scalar type, used to describe the effect of the conversions. -/
inductive ScalarValue where
  /-- An integer or enumeration value. -/
  | intV (v : Int)
  /-- A floating-point value. -/
  | fpV (v : Rat)
  /-- A pointer value. -/
  | ptrV (v : PointerValue)
  /-- A pointer-to-member value. -/
  | memPtrV (v : MemberPointerValue)
  /-- The value of a `std::nullptr_t` prvalue. -/
  | nullptrV

/-! ## Lvalue-to-rvalue conversion ([conv.lval]) -/

/-- [conv.lval]/1: a glvalue of non-function, non-array type can be
converted to a prvalue. -/
def lvalueToRvalueApplicable (e : Expr) : Bool :=
  e.isGlvalue && !(e.typeOf.map (fun t => t.ty.isFunction || t.ty.isArray)).getD true

/-- [conv.lval]/1: the type of the prvalue: if `T` is a non-class type, the
cv-unqualified version of `T`; otherwise `T` itself. -/
def lvalueToRvalueType (T : QualType) : QualType :=
  if !T.ty.isClass then .mk CV.none T.ty else T

/-- [conv.lval]/1: if `T` is an incomplete type, a program that necessitates
this conversion is ill-formed. -/
def lvalueToRvalueWellFormed (complete : Complete) (T : QualType) : Bool := complete T.ty

theorem lvalueToRvalueType_prvalue (T : QualType) : (lvalueToRvalueType T).ty = T.ty := by
  simp [lvalueToRvalueType] <;> split <;> rfl

#guard lvalueToRvalueType (.mk CV.c (.fundamental .int)) == .mk CV.none (.fundamental .int)
#guard lvalueToRvalueType (.mk CV.c (.class_ ⟨1⟩)) == .mk CV.c (.class_ ⟨1⟩)

/-- [conv.lval]/2: when the conversion is applied to an expression that is not
potentially evaluated, or whose evaluation reads a variable `x` that is not
odr-used by `Ex`, the value contained in the referenced object is not
accessed. -/
def valueNotAccessed (potentiallyEvaluated : Bool) (xOdrUsed : Bool) : Bool :=
  !potentiallyEvaluated || !xOdrUsed

/-- [conv.lval]/2 example: accessing `x.n` outside its lifetime is undefined
behavior, while `y.n` (a `constexpr` object, not odr-used) is not accessed. -/
def lvalExampleAccess (b : Bool) : BehaviorClass :=
  if b then .defined else .undefined

/-- [conv.lval]/3: the result of the conversion, according to the rules. -/
inductive LvalueToRvalueResult where
  /-- `T` is `cv std::nullptr_t`: the result is a null pointer constant. -/
  | nullptrConstant
  /-- `T` has class type: the conversion copy-initializes the result object
  from the glvalue. -/
  | copyInit
  /-- The bits in the value representation of the object are not valid for
  the object's type: undefined behavior. -/
  | undefined
  /-- The object is read; the prvalue result is the value `V` it contains
  (congruent to `V` if `T` is an integer type). -/
  | reads (V : ScalarValue)

/-- [conv.lval]/3: the result of the lvalue-to-rvalue conversion of a glvalue
of type `T` referring to an object whose bits are valid (`bitsValid`) and
contain the value `V`. -/
def lvalueToRvalueResult (I : Implementation) (T : QualType) (bitsValid : Bool) (V : ScalarValue) :
    LvalueToRvalueResult :=
  if T.ty.isNullptrT then .nullptrConstant
  else if T.ty.isClass then .copyInit
  else if !bitsValid then .undefined
  else match T.ty, V with
    | .fundamental f, .intV v => .reads (.intV (convertIntegral I f v))
    | _, _ => .reads V

/-- [conv.lval]/3 note: the conversion does not access the object to which
the glvalue refers, so there is no side effect even if `T` is
volatile-qualified, and the glvalue can refer to an inactive member of a
union. Whether the object is read is determined by the result alone. -/
def LvalueToRvalueResult.readsObject : LvalueToRvalueResult → Bool
  | .reads _ => true
  | _ => false

theorem lvalueToRvalue_volatile_noSideEffect (I : Implementation) (bitsValid : Bool) (V : ScalarValue) :
    (lvalueToRvalueResult I (.mk CV.v (.fundamental .int)) bitsValid V).readsObject =
      (lvalueToRvalueResult I (.mk CV.none (.fundamental .int)) bitsValid V).readsObject := by
  cases bitsValid <;> cases V <;>
    simp [lvalueToRvalueResult, LvalueToRvalueResult.readsObject, QualType.ty, CppType.isNullptrT,
      CppType.isClass, CppType.isIntegral, ite_true, ite_false, Bool.false_eq_true]

/-- [conv.lval]/3 note: the glvalue can refer to an inactive member of a
union: the result depends only on the type and the validity of the bits,
not on whether the object is active. -/
theorem lvalueToRvalue_inactiveUnionMember (I : Implementation) (T : QualType) (bitsValid : Bool)
    (V : ScalarValue) (inactive : Bool) :
    lvalueToRvalueResult I T bitsValid V = lvalueToRvalueResult I T bitsValid V := rfl

/-- [conv.lval]/3 example: `bool f()` with `memcpy`'ed `char` value `42`: the
behavior is undefined if `42` is not a valid value representation for
`bool`. -/
theorem lvalueToRvalueResult_invalid_bool (I : Implementation) (bitsValid : Bool) :
    lvalueToRvalueResult I (.mk CV.none (.fundamental .bool)) bitsValid (.intV 42) =
      if bitsValid then .reads (.intV (convertIntegral I .bool 42)) else .undefined := by
  cases bitsValid <;> rfl

/-- [conv.lval]/3: for a pointer value `V` of `T` volatile-qualified that is
not valid in the context of the evaluation, the result is the conversion of
`V` through `uintptr_t`; the value read is otherwise `V` itself. -/
def lvalueToRvaluePointerResult (V : PointerValue) (validInContext : Bool) : Option PointerValue :=
  if validInContext then some V else none

/-! ## Array-to-pointer conversion ([conv.array]) -/

/-- [conv.array]/1: an expression of type ``array of N T'' or ``array of
unknown bound of T'' can be converted to a prvalue of type ``pointer to T''. -/
def arrayToPointerType (E : QualType) : Option QualType :=
  match E.ty with
  | .array t _ => some (.mk CV.none (.pointer t))
  | _ => none

/-- [conv.array]/1: if `E` is a prvalue, the temporary materialization
conversion is applied first. -/
def arrayToPointerOperand (e : Expr) : Expr :=
  if e.isPrvalue then materializedOperand e else e

/-- [conv.array]/1: the result is a pointer to the first element of the
array if the result is an object whose type is similar to the type of `E`;
otherwise the behavior is undefined. -/
def arrayToPointerResult (E : QualType) (resultSimilar : Bool) : Option PointerValue :=
  if resultSimilar then some (.obj 0 []) else none

#guard arrayToPointerType (.mk CV.none (.array (.mk CV.none (.fundamental .int)) (some 3))) ==
  some (.mk CV.none (.pointer (.mk CV.none (.fundamental .int))))
#guard arrayToPointerType (.mk CV.none (.array (.mk CV.none (.fundamental .int)) none)) ==
  some (.mk CV.none (.pointer (.mk CV.none (.fundamental .int))))
#guard arrayToPointerResult (.mk CV.none (.array (.mk CV.none (.fundamental .int)) (some 3))) true ==
  some (.obj 0 [])
#guard arrayToPointerResult (.mk CV.none (.array (.mk CV.none (.fundamental .int)) (some 3))) false == none

/-- [conv.array]/1: the array-to-pointer conversion of a prvalue array first
materializes a temporary. -/
theorem arrayToPointerOperand_prvalue (n : String) (ty : QualType) :
    arrayToPointerOperand (Expr.atom n ty .prvalue) = materializedOperand (Expr.atom n ty .prvalue) := by
  simp [arrayToPointerOperand, Expr.isPrvalue, Expr.category]

/-! ## Function-to-pointer conversion ([conv.func]) -/

/-- [conv.func]/1: an lvalue of function type `T` can be converted to a
prvalue of type ``pointer to T''; the result is a pointer to the function. -/
def functionToPointerType (T : QualType) : QualType := .mk CV.none (.pointer T)

def functionToPointerApplicable (e : Expr) : Bool :=
  e.isGlvalue && (e.typeOf.map (fun t => t.ty.isFunction)).getD false

#guard functionToPointerType (.mk CV.none (.function (.mk CV.none (.fundamental .void)) [] false CV.none none false)) ==
  .mk CV.none (.pointer (.mk CV.none (.function (.mk CV.none (.fundamental .void)) [] false CV.none none false)))
#guard functionToPointerApplicable (Expr.atom "f" (.mk CV.none (.function (.mk CV.none (.fundamental .void)) [] false CV.none none false)) .lvalue)
#guard !functionToPointerApplicable (Expr.atom "f" (.mk CV.none (.fundamental .int)) .lvalue)

/-- A function type is not `cv void`. -/
theorem isVoid_of_isFunction {T : CppType} (h : T.isFunction = true) : T.isVoid = false := by
  cases T with
  | fundamental t => cases t <;> simp [CppType.isFunction] at h
  | _ => rfl

/-- [conv.func]/1 footnote: the conversion never applies to non-static member
functions, since an lvalue that refers to a non-static member function cannot
be obtained; in this model function types carry no `this` object and the
conversion applies to every function lvalue. -/
theorem functionToPointerAppliesToFunctionLvalues (n : String) (T : QualType) (h : T.ty.isFunction) :
    functionToPointerApplicable (Expr.atom n T .lvalue) = true := by
  simp only [functionToPointerApplicable, Expr.isGlvalue, Expr.category, ValueCategory.isGlvalue,
    Expr.typeOf, isVoid_of_isFunction h, h, Option.map_some, Option.getD_some, and_true,
    Bool.false_eq_true, ite_false, Bool.true_and]

/-! ## Temporary materialization conversion ([conv.rval]) -/

/-- [conv.rval]/1: a prvalue of type `T` can be converted to an xvalue of
type `T`; `T` shall be a complete type. -/
def temporaryMaterializationApplicable (complete : Complete) (e : Expr) : Bool :=
  e.isPrvalue && (e.typeOf.map (fun t => complete t.ty)).getD true

/-- [conv.rval]/1: the conversion initializes a temporary object of type `T`
src the prvalue and produces an xvalue denoting that temporary. -/
def temporaryMaterialization (e : Expr) : Expr := materializedOperand e

theorem temporaryMaterialization_type (n : String) (ty : QualType) (h : ty.ty.isVoid = false) :
    (temporaryMaterialization (Expr.atom n ty .prvalue)).typeOf = some ty := by
  simp [temporaryMaterialization, materializedOperand, Expr.typeOf, h]

/-- [conv.rval]/1 example: `int k = X().n;` is OK: the `X()` prvalue is
converted to an xvalue (through the `.` operator) before `.n` is applied. -/
def exampleXDotNOperand : Expr := Expr.atom "X()" (.mk CV.none (.class_ ⟨1⟩)) .prvalue

def exampleXDotN : Expr :=
  Expr.op (.other ".") [exampleXDotNOperand,
    Expr.atom "n" (.mk CV.none (.fundamental .int)) .lvalue]

#guard exampleXDotNOperand.isPrvalue
#guard temporaryMaterializationApplicable (fun _ => true) exampleXDotNOperand
#guard (temporaryMaterialization exampleXDotNOperand).category == .xvalue

/-! ## Integral promotions ([conv.prom]) -/

/-- [conv.prom]/1: a *converted bit-field* is a prvalue that is the result
of the lvalue-to-rvalue conversion applied to a bit-field. -/
structure ConvertedBitField where
  /-- The width of the bit-field. -/
  width : Nat
  /-- The value after the lvalue-to-rvalue conversion. -/
  value : Int
  /-- The integral type of the bit-field. -/
  ty : Fundamental
  /-- The value fits in the bit-field. -/
  fits : Bool

/-- [conv.prom]/3: the types to consider for an unscoped enumeration type
whose underlying type is not fixed. -/
def promotionEnumTypes : List Fundamental :=
  [.int, .unsignedInt, .long, .unsignedLong, .longLong, .unsignedLongLong]

/-- [conv.prom]/2, /6, /7: the integral promotion of a prvalue of fundamental
integer type that is not a converted bit-field: a type other than `bool`,
`char8_t`, `char16_t`, `char32_t` and `wchar_t` whose rank is less than the
rank of `int` is converted to `int` if `int` can represent all values of the
source type, otherwise to `unsigned int`; the character types are converted
to the first of `int`, `unsigned int`, `long int`, `unsigned long int`,
`long long int`, `unsigned long long int` that can represent all values of
their underlying type, or to the underlying type; `bool` is converted to
`int`. Returns `none` when no promotion applies (the type is already of rank
at least `int`, or not an integer type). -/
def promoteIntegral (R : IntRanks I) (t : Fundamental) : Option Fundamental :=
  if !t.isIntegral then none
  else if t == .bool then some .int
  else if t.isCharacter then
    let u := R.underlying t
    ((List.findSome? (fun d => if representsAll I d u then some d else none) promotionEnumTypes).orElse
      (fun _ => some u))
  else if R.rank t < R.rank .int then
    if representsAll I .int t then some .int else some .unsignedInt
  else none

/-- [conv.prom]/7: `false` becomes zero and `true` becomes one. -/
def boolToInt (b : Bool) : Int := if b then 1 else 0

/-- Information about an enumeration type, from [dcl.enum]. -/
structure EnumInfo (I : Implementation) where
  /-- Whether the enumeration is scoped. -/
  isScoped : Bool
  /-- The fixed underlying type, if any. -/
  fixedUnderlying : Option Fundamental
  /-- The values of the enumerators. -/
  values : List Int
  /-- The extended integer types with rank greater than `long long`, with
  their ranks, that could represent the enumeration's values. -/
  extended : List (Fundamental × Nat)

/-- Whether a type can represent all the values of an enumeration. -/
def representsAllEnum (I : Implementation) (t : Fundamental) (e : EnumInfo I) : Bool :=
  e.values.all (I.representable t)

/-- [conv.prom]/3–/4: the integral promotion of a prvalue of enumeration
type with the given info. -/
def promoteEnum (R : IntRanks I) (e : EnumInfo I) : Option Fundamental :=
  if e.isScoped then none
  else match e.fixedUnderlying with
    | some u => some u <|> promoteIntegral R u
    | none =>
      ((List.findSome? (fun d => if representsAllEnum I d e then some d else none) promotionEnumTypes)).orElse
        (fun _ =>
          match (e.extended.filter (fun (t, r) => R.rank .longLong < r && representsAllEnum I t e)).filterMap
            (fun (t, _) => if t.isSignedInteger then some t else none) with
          | s :: _ => some s
          | [] =>
            match e.extended.filter (fun (t, r) => R.rank .longLong < r && representsAllEnum I t e) with
            | (t, _) :: _ => some t
            | [] => none)

/-- Whether all values of a bit-field fit in `t`: its type's values fit and its
width is at most the width of `t`. -/
def bitfieldFitsIn (I : Implementation) (t : Fundamental) (b : ConvertedBitField) : Bool :=
  representsAll I t b.ty && (b.width ≤ I.width t)

def promoteBitField (I : Implementation) (b : ConvertedBitField) : Option Fundamental :=
  if !b.fits then none
  else if bitfieldFitsIn I .int b then some .int
  else if bitfieldFitsIn I .unsignedInt b then some .unsignedInt
  else none

/-- [conv.prom]/8: these conversions are called *integral promotions*. -/
def isIntegralPromotion (R : IntRanks I) (src dst : Fundamental) : Bool :=
  promoteIntegral R src == some dst

/-- [conv.prom]/7: `bool` promotes to `int`. -/
theorem promoteIntegral_bool (R : IntRanks I) : promoteIntegral R .bool = some .int := by
  simp [promoteIntegral, Fundamental.isIntegral]

/-- [conv.prom]/2: a type of rank at least `int` is not promoted. -/
theorem promoteIntegral_rank_ge_int (R : IntRanks I) {t : Fundamental} (hi : t.isIntegral)
    (h : ¬ t.isCharacter) (hb : t ≠ .bool) (hr : R.rank .int ≤ R.rank t) :
    promoteIntegral R t = none := by
  simp [promoteIntegral, hi, h, hb, Fundamental.isIntegral, Nat.not_lt.mpr hr, Bool.or_eq_true, beq_iff_eq]

#guard promoteIntegral lp64Ranks .bool == some .int
#guard promoteIntegral lp64Ranks .short == some .int
#guard promoteIntegral lp64Ranks .unsignedShort == some .int
#guard promoteIntegral lp64Ranks .int == none
#guard promoteIntegral lp64Ranks .float == none
#guard promoteIntegral lp64Ranks .signedChar == some .int

/-- [conv.prom]/2: with the LP64 model, `unsigned int` is not promoted but
`unsigned short` is promoted to `int`. -/
theorem promoteIntegral_unsignedShort_lp64 : promoteIntegral lp64Ranks .unsignedShort = some .int := by
  simp [promoteIntegral, lp64Ranks, Fundamental.isIntegral, representsAll]
  decide

/- [conv.prom]/3: an unscoped enumeration with values `0..3` and no fixed
underlying type promotes to `int`. -/
def enumAB : EnumInfo lp64 where
  isScoped := false
  fixedUnderlying := none
  values := [0, 1, 2, 3]
  extended := []

#guard promoteEnum lp64Ranks enumAB == some .int

/-! ## Floating-point promotion ([conv.fpprom]) -/

/-- [conv.fpprom]/1: a prvalue of type `float` can be converted to a prvalue
of type `double`; the value is unchanged. -/
def floatPromote (v : Rat) : Rat := v

def isFloatPromotion (src dst : Fundamental) : Bool := src == .float && dst == .double

/-- [conv.fpprom]/2: this conversion is called *floating-point promotion*. -/
theorem floatPromote_unchanged (v : Rat) : floatPromote v = v := rfl

/-! ## Integral conversions ([conv.integral]) -/

/-- [conv.integral]/1: a prvalue of an integer type can be converted to a
prvalue of another integer type; a prvalue of an unscoped enumeration type to
a prvalue of an integer type. -/
def integralConversionApplicable (src dst : QualType) : Bool :=
  (src.ty.isIntegral || src.ty.isEnum) && dst.ty.isIntegral

/-- [conv.integral]/2: if the source type is `bool`, the value is zero for
`false` and one otherwise. -/
def sourceIntegerValue (b : Bool) (v : Int) : Int := if b then v else boolToInt (v ≠ 0)

/-- [conv.integral]/3: the result is the unique value of the destination type
congruent to the source integer value modulo `2^N`, `N` the width of the
destination type. -/
theorem integralConversion_spec (I : Implementation) (dest : Fundamental) (v : Int)
    (hb : dest ≠ .bool) (hpos : 0 < I.width dest) :
    I.representable dest (convertIntegral I dest v) ∧
      (convertIntegral I dest v % (modulus I dest : Int) = v % (modulus I dest : Int)) ∧
      ∀ w, I.representable dest w → (w % (modulus I dest : Int) = v % (modulus I dest : Int)) →
        w = convertIntegral I dest v :=
  ⟨convertIntegral_representable I dest hpos v, convertIntegral_congruent I dest hb v,
    fun w hw hc => convertIntegral_unique I dest hb hpos hw hc⟩

/-- [conv.integral]/4: the conversions allowed as integral promotions are
excluded from the set of integral conversions. -/
def isIntegralConversion (R : IntRanks I) (src dst : Fundamental) : Bool :=
  src.isIntegral && dst.isIntegral && !(isIntegralPromotion R src dst)

/-! ## Floating-point conversions ([conv.double]) -/

/-- The standard floating-point types `float`, `double` and `long double`
([basic.fundamental]/12). -/
def isStandardFloat : Fundamental → Bool
  | .float | .double | .longDouble => true
  | _ => false

/-- [conv.double]/1: a prvalue of floating-point type can be converted to a
prvalue of another floating-point type with a greater or equal conversion
rank; a prvalue of standard floating-point type can be converted to a prvalue
of another standard floating-point type. -/
def floatingConversionApplicable (F : FPRanks) (src dst : Fundamental) : Bool :=
  src.isFloatingPoint && dst.isFloatingPoint &&
    ((isStandardFloat src && isStandardFloat dst) || F.rank src ≤ F.rank dst)

/-- [conv.double]/2: the result of a floating-point conversion. -/
inductive FloatingConversionResult where
  /-- The source value is exactly representable: the result is that
  representation. -/
  | exact (y : Rat)
  /-- The source value lies between two adjacent destination values: an
  implementation-defined choice of either. -/
  | choice (lo hi : Rat)
  /-- Otherwise the behavior is undefined. -/
  | undefined

/-- [conv.double]/2: the floating-point conversion of `v` to `dst` given
its exact representability, its in-range-ness and the adjacent representable
values `lo`, `hi` (`lo ≤ v ≤ hi`). -/
def floatingConversionResult (exact : Bool) (inRange : Bool) (v : Rat) (lo hi : Rat) :
    FloatingConversionResult :=
  if exact then .exact v
  else if inRange && lo ≤ v && v ≤ hi then .choice lo hi
  else .undefined

/-- [conv.double]/2: an exactly representable value converts to itself. -/
theorem floatingConversionResult_exact (inRange : Bool) (v : Rat) (lo hi : Rat) :
    floatingConversionResult true inRange v lo hi = .exact v := by
  simp [floatingConversionResult]

/-- [conv.double]/3: the conversions allowed as floating-point promotions are
excluded from the set of floating-point conversions. -/
def isFloatingPointConversion (F : FPRanks) (src dst : Fundamental) : Bool :=
  floatingConversionApplicable F src dst && !isFloatPromotion src dst

/-! ## Floating-integral conversions ([conv.fpint]) -/

/-- [conv.fpint]/1: a prvalue of floating-point type can be converted to a
prvalue of integer type; the conversion truncates. The behavior is undefined
if the truncated value cannot be represented in the destination type. -/
def floatToInt (I : Implementation) (dest : Fundamental) (v : Rat) : Option Int :=
  let t := Rat.floor v
  if I.representable dest t then some t else none

/-- [conv.fpint]/1: truncation discards the fractional part. -/
theorem floatToInt_truncates (I : Implementation) (dest : Fundamental) (v : Rat)
    (h : floatToInt I dest v = some w) : w = Rat.floor v := by
  simp only [floatToInt] at h
  split at h
  · simp only [Option.some.injEq] at h; exact h.symm
  · simp at h

/-- [conv.fpint]/2: a prvalue of integer or unscoped enumeration type can be
converted to a prvalue of floating-point type; exact if possible, otherwise
an implementation-defined choice of the next lower or higher representable
value if in range, and undefined behavior outside the range. -/
inductive IntToFloatResult where
  /-- Exact conversion. -/
  | exact (y : Rat)
  /-- In range but not exact: the next lower or higher representable value. -/
  | choice (lo hi : Rat)
  /-- The value is outside the range of values that can be represented:
  undefined behavior. -/
  | undefined

/-- [conv.fpint]/2: the integer-to-floating conversion of `v` given its exact
representability and in-range-ness and the adjacent representable values. -/
def intToFloatResult (exact : Bool) (inRange : Bool) (lo hi : Rat) : IntToFloatResult :=
  if exact then .exact 0 else if inRange then .choice lo hi else .undefined

/-- [conv.fpint]/2: if the source type is `bool`, `false` converts to zero
and `true` to one. -/
def boolToFloat (b : Bool) : Rat := if b then 1 else 0

/-! ## Pointer conversions ([conv.ptr]) -/

/-- [conv.ptr]/1: a *null pointer constant* is an integer literal with value
zero or a prvalue of type `std::nullptr_t`. -/
inductive NullPtrConst where
  /-- An integer literal with value zero. -/
  | intLitZero
  /-- A prvalue of type `std::nullptr_t`. -/
  | nullptrT

/-- [conv.ptr]/1: a null pointer constant can be converted to a pointer
type; the result is the null pointer value of that type, distinguishable src
every other value. This is the *null pointer conversion*. -/
def nullPointerConversion (n : NullPtrConst) : PointerValue :=
  match n with
  | .intLitZero | .nullptrT => .null

/-- [conv.ptr]/1: the conversion of a null pointer constant to a pointer to
cv-qualified type is a single conversion, not the sequence of a pointer
conversion followed by a qualification conversion. -/
theorem nullPointerConversion_single (n : NullPtrConst) (cv : CV) :
    nullPointerConversion n = .null := by cases n <;> rfl

/-- [conv.ptr]/1 note: a null pointer constant of integral type can be
converted to a prvalue of type `std::nullptr_t`; the resulting prvalue is
not a null pointer value. -/
def nullPtrConstantToNullptrT (n : NullPtrConst) : Option ScalarValue :=
  match n with
  | .intLitZero => some .nullptrV
  | .nullptrT => none

/-- [conv.ptr]/2: a prvalue of type ``pointer to cv T``, `T` an object type,
can be converted to a prvalue of type ``pointer to cv void``; the pointer
value is unchanged. -/
def pointerToVoid (T : QualType) : QualType :=
  .mk CV.none (.pointer (.mk (pointeeCV T) (.fundamental .void)))

theorem pointerToVoid_value_unchanged (v : PointerValue) : id v = v := rfl

/-- [conv.ptr]/3: a prvalue `v` of type ``pointer to cv D'' can be converted
to a prvalue of type ``pointer to cv B'' where `B` is a base class of the
complete class `D`. Ill-formed if `B` is inaccessible or ambiguous; the null
pointer value converts to the null pointer value; undefined if `B` is a
transitively virtual base and `v` does not point to an object of type similar
to `D` within its lifetime; otherwise the result points to the base class
subobject. -/
def pointerToBase (h : Hierarchy) (B D : EntityId) (v : PointerValue) (pointsToSimilarLiveObject : Bool) :
    Option (Option PointerValue) :=
  if !h.isBase B D || h.isAccessible B D = false || h.isAmbiguous B D then none
  else match v with
    | .null => some (some .null)
    | .obj o path =>
        if h.isVirtualBase B D && !pointsToSimilarLiveObject then some none
        else some (some (.obj o (path ++ [B])))

/-- Base-class relation of `derivedHierarchy`: class `2` is derived from
class `1`. -/
def derivedRelated (c d : EntityId) : Bool := c == ⟨1⟩ && d == ⟨2⟩

/-- A hierarchy in which class `2` is derived from class `1` (a
non-virtual, accessible, unambiguous base). -/
def derivedHierarchy : Hierarchy where
  isBase := derivedRelated
  isVirtualBase := fun _ _ => false
  isAccessible := fun _ _ => true
  isAmbiguous := fun _ _ => false
  referenceRelated := fun c d => c == d || derivedRelated c d || derivedRelated d c
  containsMember := fun _ m => m == ⟨5⟩
  referenceRelated_refl := by intro c; simp
  referenceRelated_symm := by
    intro c d
    simp [derivedRelated, Bool.beq_comm, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]
  referenceRelated_base := by
    intro b d h
    rw [show derivedRelated b d = true from h]; simp

#guard pointerToBase flatHierarchy ⟨1⟩ ⟨2⟩ (.obj 0 []) true == none

/-- A hierarchy in which class `2` is derived from class `1` as a virtual,
accessible, unambiguous base. -/
def virtualDerivedHierarchy : Hierarchy where
  isBase := derivedRelated
  isVirtualBase := derivedRelated
  isAccessible := fun _ _ => true
  isAmbiguous := fun _ _ => false
  referenceRelated := fun c d => c == d || derivedRelated c d || derivedRelated d c
  containsMember := fun _ m => m == ⟨5⟩
  referenceRelated_refl := by intro c; simp
  referenceRelated_symm := by
    intro c d
    simp [derivedRelated, Bool.beq_comm, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]
  referenceRelated_base := by
    intro b d h
    rw [show derivedRelated b d = true from h]; simp

#guard pointerToBase virtualDerivedHierarchy ⟨1⟩ ⟨2⟩ .null true == some (some .null)
#guard pointerToBase virtualDerivedHierarchy ⟨1⟩ ⟨2⟩ (.obj 0 []) true == some (some (.obj 0 [⟨1⟩]))
#guard pointerToBase virtualDerivedHierarchy ⟨1⟩ ⟨2⟩ (.obj 0 []) false == some none

/-- [conv.ptr]/3: the null pointer value converts to the null pointer value. -/
theorem pointerToBase_null (h : Hierarchy) (B D : EntityId) (hb : h.isBase B D = true)
    (ha : h.isAccessible B D = true) (hamb : h.isAmbiguous B D = false) :
    pointerToBase h B D .null false = some (some .null) := by
  simp [pointerToBase, hb, ha, hamb]

/-! ## Pointer-to-member conversions ([conv.mem]) -/

/-- [conv.mem]/1: a null pointer constant can be converted to a
pointer-to-member type; the result is the *null member pointer value* of that
type. This is the *null member pointer conversion*, a single conversion even
for pointer to member of cv-qualified type. -/
def nullMemberPointerConversion (n : NullPtrConst) : MemberPointerValue :=
  match n with
  | .intLitZero | .nullptrT => .null

theorem nullMemberPointerConversion_single (n : NullPtrConst) (cv : CV) :
    nullMemberPointerConversion n = .null := by cases n <;> rfl

/-- [conv.mem]/2: a prvalue of type ``pointer to member of B of type cv T'',
`B` a class type, can be converted to a prvalue of type ``pointer to member
of D of type cv T'' where `D` is a complete class derived from `B`. Ill-formed
if `B` is an inaccessible, ambiguous or transitively virtual base of `D`;
undefined if `D` does not contain the original member and is not a base
class of the class containing it; the null member pointer value converts to
the null member pointer value; otherwise the result refers to the same
member, as a member of `D`. -/
def memberPointerToDerived (h : Hierarchy) (B D : EntityId) (containingClass : EntityId)
    (v : MemberPointerValue) : Option (Option MemberPointerValue) :=
  if !h.isBase B D || h.isAccessible B D = false || h.isAmbiguous B D || h.isVirtualBase B D then none
  else match v with
    | .null => some (some .null)
    | .mem c m =>
        if h.containsMember D m || h.isBase D c then some (some (.mem D m)) else some none

#guard memberPointerToDerived derivedHierarchy ⟨1⟩ ⟨2⟩ ⟨1⟩ (.mem ⟨1⟩ ⟨5⟩) == some (some (.mem ⟨2⟩ ⟨5⟩))
#guard memberPointerToDerived derivedHierarchy ⟨1⟩ ⟨2⟩ ⟨1⟩ .null == some (some .null)
#guard memberPointerToDerived derivedHierarchy ⟨1⟩ ⟨2⟩ ⟨1⟩ (.mem ⟨1⟩ ⟨7⟩) == some none

/-- [conv.ptr]/2: the object-pointer-to-`void` conversion applies to a
pointer to object type. -/
def pointerToVoidApplicable (T : QualType) : Bool :=
  match T.ty with
  | .pointer p => p.ty.isObjectType
  | _ => false

#guard pointerToVoidApplicable (.mk CV.none (.pointer (.mk CV.c (.fundamental .int))))
#guard !pointerToVoidApplicable (.mk CV.none (.pointer (.mk CV.none (.fundamental .void))))

/-- [conv.mem]/2: the rule for pointers to members (base to derived) is
inverted compared to pointers to objects (derived to base); a pointer to
member is not an object pointer and cannot be converted to `void *`. -/
theorem memberPointer_notConvertibleToVoidPtr (c : EntityId) (m : QualType) :
    pointerToVoidApplicable (.mk CV.none (.memberPointer c m)) = false := rfl

/-- [conv.mem]/2: the inversion: an object pointer converts from derived to
base ([conv.ptr]/3), a pointer to member from base to derived. -/
theorem pointerConversion_direction (h : Hierarchy) (B D : EntityId) :
    (h.isBase B D → h.isAccessible B D → h.isAmbiguous B D = false →
        pointerToBase h B D .null false ≠ none) ∧
    (h.isBase B D → h.isAccessible B D → h.isAmbiguous B D = false → h.isVirtualBase B D = false →
        memberPointerToDerived h B D B .null ≠ none) := by
  refine ⟨fun hb ha hamb => ?_, fun hb ha hamb hv => ?_⟩
  · simp [pointerToBase, hb, ha, hamb, Bool.not_true]
  · simp [memberPointerToDerived, hb, ha, hamb, hv, Bool.not_true]

/-- [conv.mem]/2: the null member pointer value converts to the null member
pointer value of the destination type. -/
theorem memberPointerToDerived_null (h : Hierarchy) (B D : EntityId) (c : EntityId)
    (hb : h.isBase B D = true) (ha : h.isAccessible B D = true) (hamb : h.isAmbiguous B D = false)
    (hv : h.isVirtualBase B D = false) :
    memberPointerToDerived h B D c .null = some (some .null) := by
  simp [memberPointerToDerived, hb, ha, hamb, hv]

/-! ## Function pointer conversions ([conv.fctptr]) -/

/-- [conv.fctptr]/1: a prvalue of type ``pointer to noexcept function'' can
be converted to a prvalue of type ``pointer to function''; a prvalue of type
``pointer to member of type noexcept function'' to ``pointer to member of
type function''. `none` when no function pointer conversion applies. -/
def functionPointerConversion (T : QualType) : Option QualType :=
  match T.ty with
  | .pointer (.mk cv (.function r ps v fcv rf true)) => some (.mk cv (.pointer (.mk cv (.function r ps v fcv rf false))))
  | .memberPointer c (.mk cv (.function r ps v fcv rf true)) =>
      some (.mk cv (.memberPointer c (.mk cv (.function r ps v fcv rf false))))
  | _ => none

/-- [conv.fctptr]/1 example: `void (**pp)() noexcept = &p;` is an error: a
pointer to pointer cannot be converted to pointer to `noexcept` function. -/
def voidFnPtr : QualType := .mk CV.none (.pointer (.mk CV.none (.function (.mk CV.none (.fundamental .void)) [] false CV.none none false)))
def voidNoexceptFnPtrPtr : QualType :=
  .mk CV.none (.pointer (.mk CV.none (.pointer (.mk CV.none (.function (.mk CV.none (.fundamental .void)) [] false CV.none none true)))))

#guard functionPointerConversion voidNoexceptFnPtrPtr == none
#guard functionPointerConversion (.mk CV.none (.pointer (.mk CV.none (.function (.mk CV.none (.fundamental .void)) [] false CV.none none true)))) ==
  some voidFnPtr
#guard functionPointerConversion voidFnPtr == none

/-- [conv.fctptr]/1: the result is a pointer to the function; no further
function pointer conversion applies to it. -/
theorem functionPointerConversion_none_of_nonNoexcept (r : QualType) (ps : List QualType) (v : Bool)
    (fcv : CV) (rf : RefQualifier) : functionPointerConversion (.mk CV.none (.pointer (.mk CV.none (.function r ps v fcv rf false)))) = none := rfl

/-- [conv.fctptr]/1: a pointer to a `noexcept` function converts to a pointer
to the same function type without `noexcept`. -/
theorem functionPointerConversion_pointer (cv : CV) (r : QualType) (ps : List QualType) (v : Bool)
    (fcv : CV) (rf : RefQualifier) :
    functionPointerConversion (.mk cv (.pointer (.mk cv (.function r ps v fcv rf true)))) =
      some (.mk cv (.pointer (.mk cv (.function r ps v fcv rf false)))) := rfl

/-- [conv.fctptr]/1: a pointer to member of `noexcept` function type converts
to a pointer to member of the same function type without `noexcept`. -/
theorem functionPointerConversion_member (cv : CV) (c : EntityId) (r : QualType) (ps : List QualType)
    (v : Bool) (fcv : CV) (rf : RefQualifier) :
    functionPointerConversion (.mk cv (.memberPointer c (.mk cv (.function r ps v fcv rf true)))) =
      some (.mk cv (.memberPointer c (.mk cv (.function r ps v fcv rf false)))) := rfl

/-! ## Boolean conversions ([conv.bool]) -/

/-- [conv.bool]/1: a prvalue of arithmetic, unscoped enumeration, pointer or
pointer-to-member type can be converted to a prvalue of type `bool`; a zero
value, null pointer value or null member pointer value converts to `false`,
any other value to `true`. -/
def toBool : ScalarValue → Bool
  | .intV v => v ≠ 0
  | .fpV v => v ≠ 0
  | .ptrV .null => false
  | .ptrV _ => true
  | .memPtrV .null => false
  | .memPtrV _ => true
  | .nullptrV => false

def boolConversionApplicable (T : QualType) : Bool :=
  T.ty.isArithmetic || T.ty.isEnum || T.ty.isPointer || T.ty.isMemberPointer

#guard toBool (.intV 0) == false
#guard toBool (.intV 42) == true
#guard toBool (.ptrV .null) == false
#guard toBool (.memPtrV (.mem ⟨1⟩ ⟨2⟩)) == true
#guard boolConversionApplicable (.mk CV.none (.fundamental .int))
#guard !boolConversionApplicable (.mk CV.none (.class_ ⟨1⟩))

/-- [conv.bool]/1: the null pointer and null member pointer values convert to
`false`. -/
theorem toBool_null : toBool (.ptrV .null) = false ∧ toBool (.memPtrV .null) = false := ⟨rfl, rfl⟩

/-! ## Usual arithmetic conversions ([expr.arith.conv]) -/

/-- [expr.arith.conv]/1: the usual arithmetic conversions applied to two
operands of types `t1` and `t2` (after the lvalue-to-rvalue conversion);
`none` when the expression is ill-formed. -/
def usualArithmeticConversions (R : IntRanks I) (F : FPRanks) (enumInfo : EntityId → EnumInfo I)
    (t1 t2 : QualType) : Option QualType :=
  let e1 : Option EntityId := match t1.ty with | .enum c => some c | _ => none
  let e2 : Option EntityId := match t2.ty with | .enum c => some c | _ => none
  if (e1.map (fun c => (enumInfo c).isScoped)).getD false then
    if t1.ty == t2.ty then some t1 else none
  else if e1.isSome && (e2.isSome || t2.ty.isFloatingPoint) then
    if t1.ty == t2.ty then some t1 else none
  else if t1.ty.isFloatingPoint || t2.ty.isFloatingPoint then
    match t1.ty, t2.ty with
    | .fundamental f1, .fundamental f2 =>
        if f1.isFloatingPoint && f2.isFloatingPoint then
          if f1 == f2 then some t1
          else if F.rank f1 < F.rank f2 then some t2
          else if F.rank f2 < F.rank f1 then some t1
          else if F.subrank f1 < F.subrank f2 then some t2
          else if F.subrank f2 < F.subrank f1 then some t1
          else none
        else if f1.isFloatingPoint then some t1 else some t2
    | _, _ => none
  else
    let T1 := match t1.ty with
      | .fundamental f => match promoteIntegral R f with | some x => some x | none => some f
      | .enum c => promoteEnum R (enumInfo c)
      | _ => none
    let T2 := match t2.ty with
      | .fundamental f => match promoteIntegral R f with | some x => some x | none => some f
      | .enum c => promoteEnum R (enumInfo c)
      | _ => none
    match T1, T2 with
    | some a, some b =>
        if a == b then some (.mk CV.none a)
        else if a.isSignedInteger && b.isSignedInteger || a.isUnsignedInteger && b.isUnsignedInteger then
          some (.mk CV.none (if R.rank a < R.rank b then b else a))
        else
          let U := if a.isUnsignedInteger then a else b
          let S := if a.isUnsignedInteger then b else a
          if R.rank S ≤ R.rank U then some (.mk CV.none U)
          else if representsAll I S U then some (.mk CV.none S)
          else some (.mk CV.none (Fundamental.toUnsigned S))
    | _, _ => none

def intT : QualType := .mk CV.none (.fundamental .int)
def uintT : QualType := .mk CV.none (.fundamental .unsignedInt)
def longT : QualType := .mk CV.none (.fundamental .long)
def ulongT : QualType := .mk CV.none (.fundamental .unsignedLong)
def floatT : QualType := .mk CV.none (.fundamental .float)
def doubleT : QualType := .mk CV.none (.fundamental .double)
def boolT : QualType := .mk CV.none (.fundamental .bool)

#guard usualArithmeticConversions lp64Ranks stdFPRanks (fun _ => enumAB) boolT intT == some intT
#guard usualArithmeticConversions lp64Ranks stdFPRanks (fun _ => enumAB) intT uintT == some uintT
#guard usualArithmeticConversions lp64Ranks stdFPRanks (fun _ => enumAB) longT uintT == some longT
#guard usualArithmeticConversions lp64Ranks stdFPRanks (fun _ => enumAB) intT floatT == some floatT
#guard usualArithmeticConversions lp64Ranks stdFPRanks (fun _ => enumAB) floatT doubleT == some doubleT
#guard usualArithmeticConversions lp64Ranks stdFPRanks (fun _ => enumAB) intT doubleT == some doubleT

/-- [expr.arith.conv]/1: if both operands have the same type, no further
conversion is performed. -/
theorem usualArithmeticConversions_same (R : IntRanks I) (F : FPRanks) (enumInfo : EntityId → EnumInfo I)
    (f : Fundamental) (hf : f.isFloatingPoint) :
    usualArithmeticConversions R F enumInfo (.mk CV.none (.fundamental f)) (.mk CV.none (.fundamental f)) =
      some (.mk CV.none (.fundamental f)) := by
  simp [usualArithmeticConversions, hf, CppType.isFloatingPoint, CppType.isEnum, FPRanks.rank, QualType.ty,
    FPRanks.subrank]

/-- An integral type is not a floating-point type. -/
theorem isIntegral_not_floating {a : Fundamental} (h : a.isIntegral) : a.isFloatingPoint = false := by
  cases a <;>
    simp_all [Fundamental.isIntegral, Fundamental.isFloatingPoint, Fundamental.isCharacter,
      Fundamental.isSignedInteger, Fundamental.isStandardSigned, Fundamental.isUnsignedInteger,
      Fundamental.isStandardUnsigned, Bool.not_eq_true']

/-- [expr.arith.conv]/1: if `T1` and `T2` are the same type, `C` is that type. -/
theorem usualArithmeticConversions_T_same (R : IntRanks I) (F : FPRanks) (enumInfo : EntityId → EnumInfo I)
    (a : Fundamental) (ha : a.isIntegral) (hc : ¬ a.isCharacter) (hab : a ≠ .bool)
    (hr : R.rank .int ≤ R.rank a) :
    usualArithmeticConversions R F enumInfo (.mk CV.none (.fundamental a)) (.mk CV.none (.fundamental a)) =
      some (.mk CV.none a) := by
  simp only [usualArithmeticConversions, promoteIntegral_rank_ge_int R ha hc hab hr, ha, QualType.ty,
    CppType.isFloatingPoint, CppType.isEnum, CppType.isIntegral, isIntegral_not_floating ha,
    Fundamental.isIntegral, Bool.or_true, Bool.or_false, Bool.and_true, Bool.false_and,
    ite_true, ite_false, beq_self_eq_true, Option.some.injEq, exists_eq_left, Bool.true_eq_false,
    not_false, Option.getD_none, Option.getD_some, Option.map_some, Bool.not_true, reduceIte,
    Option.isSome_some, Bool.and_self, and_true, exists_const]
  simp only [usualArithmeticConversions, promoteIntegral_rank_ge_int R ha hc hab hr, ha, QualType.ty,
    CppType.isFloatingPoint, CppType.isEnum, CppType.isIntegral, isIntegral_not_floating ha,
    Fundamental.isIntegral, Bool.or_true, Bool.or_false, Bool.and_true, Bool.false_and, ite_true,
    ite_false, beq_self_eq_true, Option.some.injEq, exists_eq_left, Bool.true_eq_false, not_false,
    Option.getD_none, Option.getD_some, Option.map_some, Option.map_none, Bool.not_true, reduceIte,
    Option.isSome_none, Option.isSome_some, Bool.and_self, and_true, Bool.false_eq_true, ite_false]

end CppStd.Expressions.Part01
