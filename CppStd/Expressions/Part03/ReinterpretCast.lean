import CppStd.Expressions.Part03.StaticCast

/-!
# [expr.reinterpret.cast] Reinterpret cast
-/

namespace CppStd.Expressions.Part03

open CppStd.Grammar

#guard rules.find? "reinterpret-cast-expression" == some ⟨"reinterpret-cast-expression", "expr.reinterpret.cast",
  [[.t "reinterpret_cast", .t "<", .nt "type-id", .t ">", .t "(", .nt "expression", .t ")"]]⟩

/-- The conversions that can be performed with `reinterpret_cast`
([expr.reinterpret.cast]/2–10). -/
inductive ReinterpretCastKind where
  /-- [expr.reinterpret.cast]/2: a value of integral, enumeration, pointer or
  pointer-to-member type converted to its own type: the value is unchanged. -/
  | toSameType
  /-- [expr.reinterpret.cast]/3: a pointer, or `std::nullptr_t`, converted to
  an integral type large enough to hold all its value representations. -/
  | pointerToIntegral (isNullptrT : Bool)
  /-- [expr.reinterpret.cast]/4: an integral or enumeration value converted
  to a pointer. -/
  | integralToPointer
  /-- [expr.reinterpret.cast]/5: a function pointer to a function pointer of
  a different type; the value is unchanged. -/
  | functionPointer
  /-- [expr.reinterpret.cast]/6: an object pointer to an object pointer of a
  different type; `static_cast<cv T*>(static_cast<cv void*>(v))`. -/
  | objectPointer
  /-- [expr.reinterpret.cast]/7: a function pointer to an object pointer or
  back: conditionally supported, implementation-defined meaning. -/
  | functionObjectPointer
  /-- [expr.reinterpret.cast]/8: the null pointer value is converted to the
  null pointer value of the destination type. -/
  | nullPointer
  /-- [expr.reinterpret.cast]/9: a pointer to member converted to a pointer
  to member of another class when both member types are function types or
  both are object types. -/
  | memberPointer
  /-- [expr.reinterpret.cast]/10: a glvalue of type `T1` designating an
  object or function `x` cast to reference to `T2` when pointer to `T1` can
  be converted to pointer to `T2`: the result is that of
  `*reinterpret_cast<T2*>(p)`. -/
  | glvalueToReference
  deriving Repr, DecidableEq, Inhabited

/-- Why a `reinterpret_cast` is ill-formed. -/
inductive ReinterpretCastError where
  /-- [expr.reinterpret.cast]/2: the cast casts away constness. -/
  | castsAwayConstness
  /-- [expr.reinterpret.cast]/3 note: a `reinterpret_cast` cannot convert to
  `std::nullptr_t`. -/
  | toNullptrT
  /-- None of the conversions of [expr.reinterpret.cast] applies. -/
  | noConversion
  /-- [expr.reinterpret.cast]/9: the member types are not both function types
  or both object types. -/
  | mixedMemberTypes
  deriving Repr, DecidableEq, Inhabited

/-- [expr.reinterpret.cast]/1: the value category of the result. -/
def reinterpretCastCategory (T : QualType) : ValueCategory :=
  if T.ty.isReference then
    match T.ty with
    | .reference .lvalue _ => .lvalue
    | .reference .rvalue r => if r.ty.isFunction then .lvalue else .xvalue
    | _ => .prvalue
  else .prvalue

/-- Whether the operand, after the standard conversions of
[expr.reinterpret.cast]/1, has the given kind. Here `v` is the operand with
lvalue-to-rvalue, array-to-pointer and function-to-pointer conversions already
applied. -/
def isObjectPointerType (q : QualType) : Bool :=
  match q.ty with
  | .pointer p => p.ty.isObjectType
  | _ => false

def isFunctionPointerType (q : QualType) : Bool :=
  match q.ty with
  | .pointer p => p.ty.isFunction
  | _ => false

/-- Whether an integral type is large enough to distinguish all value
representations of a pointer type: an implementation fact. -/
structure ReinterpretFacts where
  /-- Integral types that can hold every pointer value representation. -/
  holdsPointers : Fundamental → Bool
  /-- The implementation supports function pointer / object pointer
  conversions in both directions ([expr.reinterpret.cast]/7). -/
  supportsFnObjPtr : Bool
  deriving Inhabited

/-- The example implementation: `long` and `unsigned long` hold pointers;
function/object pointer conversions are supported. -/
def exampleReinterpretFacts : ReinterpretFacts :=
  ⟨fun f => f == .long || f == .unsignedLong || f == .longLong || f == .unsignedLongLong, true⟩

/-- [expr.reinterpret.cast]/1–10: well-formedness of `reinterpret_cast<T>(v)`. -/
def checkReinterpretCast (F : ReinterpretFacts) (T : QualType) (v : QualType) :
    Except ReinterpretCastError ReinterpretCastKind :=
  if T.ty.isNullptrT then throw .toNullptrT
  else if beqQualType T v then return .toSameType
  else if T.ty.isIntegral && (v.ty.isPointer || v.ty.isMemberPointer || v.ty.isNullptrT) then
    if v.ty.isNullptrT || (match T.ty with
      | .fundamental f => F.holdsPointers f
      | _ => false) then return (.pointerToIntegral v.ty.isNullptrT)
    else throw .noConversion
  else if T.ty.isPointer && (v.ty.isIntegral || v.ty.isEnum) then return .integralToPointer
  else if isFunctionPointerType T && isFunctionPointerType v then return .functionPointer
  else if isObjectPointerType T && isObjectPointerType v then return .objectPointer
  else if (isFunctionPointerType T && isObjectPointerType v || isObjectPointerType T && isFunctionPointerType v)
      && F.supportsFnObjPtr then return .functionObjectPointer
  else if T.ty.isMemberPointer && v.ty.isMemberPointer then
    match T.ty, v.ty with
    | .memberPointer _ m2, .memberPointer _ m1 =>
      if (m1.ty.isFunction && m2.ty.isFunction) || (m1.ty.isObjectType && m2.ty.isObjectType) then
        return .memberPointer
      else throw .mixedMemberTypes
    | _, _ => throw .noConversion
  else throw .noConversion

/-- [expr.reinterpret.cast]/2: a cast to the operand's own type is always
possible and yields the operand's value. -/
theorem checkReinterpretCast_same (F : ReinterpretFacts) (T : QualType) (h : T.ty.isNullptrT = false)
    (he : beqQualType T T = true) : checkReinterpretCast exampleReinterpretFacts T T = Except.ok .toSameType := by
  simp [checkReinterpretCast, h, he]; rfl

/-- [expr.reinterpret.cast]/3 note: no conversion to `std::nullptr_t`. -/
theorem checkReinterpretCast_toNullptrT (F : ReinterpretFacts) (T : QualType) (v : QualType)
    (h : T.ty.isNullptrT = true) : checkReinterpretCast exampleReinterpretFacts T v = Except.error .toNullptrT := by
  simp [checkReinterpretCast, h]; rfl

/-- A function pointer type returning `void`. -/
def voidFnPtr : QualType := QualType.ptrTo (.mk {} (CppType.function (.mk {} (CppType.fundamental .void)) [] false {} none false))

/-- A function pointer type returning `int`. -/
def intFnPtr : QualType := QualType.ptrTo (.mk {} (CppType.function (.mk {} (CppType.fundamental .int)) [] false {} none false))

/-- A pointer to member data of `int` in class `n`. -/
def intMemPtr (n : Nat) : QualType := .mk {} (CppType.memberPointer (cls n) (.mk {} (CppType.fundamental .int)))

/-! [expr.reinterpret.cast]/5: a function pointer of one type can be converted
to a function pointer of another type; the value is unchanged. -/
#guard result? (checkReinterpretCast exampleReinterpretFacts intFnPtr voidFnPtr) == some ReinterpretCastKind.functionPointer

/-! [expr.reinterpret.cast]/6: an object pointer to an object pointer. -/
#guard result? (checkReinterpretCast exampleReinterpretFacts (QualType.ptrTo (.mk {} (CppType.fundamental .int)))
    (QualType.ptrTo (.mk {} (CppType.fundamental .double)))) == some ReinterpretCastKind.objectPointer

/-! [expr.reinterpret.cast]/7: function pointer to object pointer is
conditionally supported by the example implementation. -/
#guard result? (checkReinterpretCast exampleReinterpretFacts (QualType.ptrTo (.mk {} (CppType.fundamental .int))) voidFnPtr) ==
  some ReinterpretCastKind.functionObjectPointer

/-! A cast to `std::nullptr_t` is ill-formed. -/
#guard err? (checkReinterpretCast exampleReinterpretFacts (.mk {} (CppType.fundamental .nullptrT))
    (QualType.ptrTo (.mk {} (CppType.fundamental .int)))) == some ReinterpretCastError.toNullptrT

/-! [expr.reinterpret.cast]/9: a pointer to data member of `X` to pointer to
data member of `Y`. -/
#guard result? (checkReinterpretCast exampleReinterpretFacts (intMemPtr 2) (intMemPtr 1)) == some ReinterpretCastKind.memberPointer

/-! [expr.reinterpret.cast]/9: mixing a member function pointer with a data
member pointer is ill-formed. -/
#guard err? (checkReinterpretCast exampleReinterpretFacts (intMemPtr 2)
    (.mk {} (CppType.memberPointer (cls 1) (.mk {} (CppType.function (.mk {} (CppType.fundamental .void)) [] false {} none false))))) ==
  some ReinterpretCastError.mixedMemberTypes

/-! [expr.reinterpret.cast]/3: a pointer to an integral type large enough. -/
#guard result? (checkReinterpretCast exampleReinterpretFacts (.mk {} (CppType.fundamental .long))
    (QualType.ptrTo (.mk {} (CppType.fundamental .int)))) == some (ReinterpretCastKind.pointerToIntegral false)

/-! `std::nullptr_t` to an integral type: same meaning as `(void*)0` to the
integral type. -/
#guard result? (checkReinterpretCast exampleReinterpretFacts (.mk {} (CppType.fundamental .long))
    (.mk {} (CppType.fundamental .nullptrT))) == some (ReinterpretCastKind.pointerToIntegral true)

/-! [expr.reinterpret.cast]/4: an integral value to a pointer. -/
#guard result? (checkReinterpretCast exampleReinterpretFacts (QualType.ptrTo (.mk {} (CppType.fundamental .int)))
    (.mk {} (CppType.fundamental .long))) == some ReinterpretCastKind.integralToPointer

/-! No conversion between class types. -/
#guard err? (checkReinterpretCast exampleReinterpretFacts (.mk {} (CppType.class_ 2)) (.mk {} (CppType.class_ 1))) ==
  some ReinterpretCastError.noConversion

/-- [expr.reinterpret.cast]/1: the result category. -/
theorem reinterpretCastCategory_prvalue (T : QualType) (h : T.ty.isReference = false) :
    reinterpretCastCategory T = .prvalue := by simp [reinterpretCastCategory, h]

end CppStd.Expressions.Part03
