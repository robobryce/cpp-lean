import CppStd.Expressions.Part03.ReinterpretCast

/-!
# [expr.const.cast] Const cast
-/

namespace CppStd.Expressions.Part03

open CppStd.Grammar

#guard rules.find? "const-cast-expression" == some ⟨"const-cast-expression", "expr.const.cast",
  [[.t "const_cast", .t "<", .nt "type-id", .t ">", .t "(", .nt "expression", .t ")"]]⟩

/-- The conversions that can be performed with `const_cast`
([expr.const.cast]/3–4). -/
inductive ConstCastKind where
  /-- [expr.const.cast]/3: a prvalue of similar object pointer type `T1` to
  `T2`, with every `P¹ᵢ` the same as `P²ᵢ`. -/
  | pointerQual
  /-- [expr.const.cast]/3: a prvalue of similar pointer to data member type. -/
  | memberPointerQual
  /-- [expr.const.cast]/4: an lvalue of type `T1` to lvalue of type `T2`. -/
  | lvalueRef
  /-- [expr.const.cast]/4: a glvalue of type `T1` to xvalue of type `T2`. -/
  | xvalueRef
  /-- [expr.const.cast]/4: a prvalue of class or array type `T1` to xvalue of
  type `T2`; the temporary materialization conversion is performed. -/
  | prvalueToXvalue
  deriving Repr, DecidableEq, Inhabited

/-- Why a `const_cast` is ill-formed. -/
inductive ConstCastError where
  /-- [expr.const.cast]/2 and /6: a `const_cast` shall not cast away
  constness. -/
  | castsAwayConstness
  /-- None of the conversions of [expr.const.cast]/3–4 applies (in
  particular, conversions between pointers to functions or to member
  functions). -/
  | noConversion
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.cast]/1: the value category of the result. -/
def constCastCategory (T : QualType) : ValueCategory :=
  if T.ty.isReference then
    match T.ty with
    | .reference .lvalue _ => .lvalue
    | .reference .rvalue _ => .xvalue
    | _ => .prvalue
  else .prvalue

/-- Whether two types are *similar* ([conv.qual]/4), as a decision procedure
built on `beqQualType`: the same `P_i`s and cv-unqualified `U`; arrays are
similar when their elements are. `depth` bounds the array nesting examined. -/
def similarB : Nat → QualType → QualType → Bool
  | 0, _, _ => true
  | d + 1, .mk _ (.array a _), .mk _ (.array b _) => similarB d a b
  | d + 1, T1, T2 => (qualLevels T1 == qualLevels T2) && similarU d (qualU T1) (qualU T2)
where
  /-- The `U`s of two decompositions are the same type ignoring cv-qualification;
  array types are compared through their element types ([conv.qual]/4). -/
  similarU : Nat → CppType → CppType → Bool
    | 0, _, _ => true
    | d + 1, .array a _, .array b _ => similarB d a b
    | _ + 1, u1, u2 => beqQualType (.mk {} u1) (.mk {} u2)

/-- The destination type is a pointer to data member or an object pointer. -/
def isDataPointer (T : QualType) : Bool :=
  match T.ty with
  | .pointer p => p.ty.isObjectType
  | .memberPointer _ m => m.ty.isObjectType
  | _ => false

/-- [expr.const.cast]/3: the operand type of a pointer/member-pointer
`const_cast`, if the conversion is permitted. -/
def constCastPointerOk (T1 T2 : QualType) : Bool :=
  isDataPointer T2 && isDataPointer T1 && similarB 4 T1 T2

/-- [expr.const.cast]/4: the reference forms are permitted exactly when the
corresponding pointer conversion is; a prvalue operand needs a class or array
type for the xvalue form. -/
def checkConstCast (T : QualType) (e : Expr) : Except ConstCastError ConstCastKind :=
  match T.ty with
  | .reference .lvalue r =>
    if e.isLvalue && constCastPointerOk (QualType.ptrTo e.ty) (QualType.ptrTo r) then return .lvalueRef
    else throw .noConversion
  | .reference .rvalue r =>
    if e.isGlvalue && constCastPointerOk (QualType.ptrTo e.ty) (QualType.ptrTo r) then return .xvalueRef
    else if e.isPrvalue && (e.ty.ty.isClass || e.ty.ty.isArray) &&
        constCastPointerOk (QualType.ptrTo e.ty) (QualType.ptrTo r) then return .prvalueToXvalue
    else throw .noConversion
  | _ =>
    if constCastPointerOk e.ty T then
      if (e.ty.ty.isMemberPointer && T.ty.isMemberPointer) then return .memberPointerQual
      else return .pointerQual
    else throw .noConversion

/-- [expr.const.cast]/1: an lvalue reference target gives an lvalue. -/
theorem constCastCategory_lvalue (r : QualType) : constCastCategory (.mk {} (.reference .lvalue r)) = .lvalue := by
  simp [constCastCategory, CppType.isReference, QualType.ty]

/-- [expr.const.cast]/1: an rvalue reference to object type gives an xvalue. -/
theorem constCastCategory_xvalue (r : QualType) : constCastCategory (.mk {} (.reference .rvalue r)) = .xvalue := by
  simp [constCastCategory, CppType.isReference, QualType.ty]

/-- [expr.const.cast]/1: a non-reference target gives a prvalue. -/
theorem constCastCategory_prvalue (T : QualType) (h : T.ty.isReference = false) :
    constCastCategory T = .prvalue := by simp [constCastCategory, h]

/-- [expr.const.cast]/5 note: a write through the result of a `const_cast`
that casts away constness can produce undefined behavior, depending on the
type of the object ([dcl.type.cv]). -/
def constCastWriteUB (originallyConst : Bool) : Option BehaviorClass :=
  if originallyConst then some .undefined else none

theorem constCastWriteUB_const : constCastWriteUB true = some BehaviorClass.undefined := by simp [constCastWriteUB]

theorem constCastWriteUB_nonconst : constCastWriteUB false = none := by simp [constCastWriteUB]

/-- The example of [expr.const.cast]/4: `typedef int *A[3]; typedef const int
*const CA[3]; auto&& r2 = const_cast<A&&>(CA{});` is well-formed: a prvalue
of array type `CA` converted to an xvalue of `A` with temporary materialization. -/
def A : QualType := .mk {} (.array (.mk {} (.pointer (.mk {} (CppType.fundamental .int)))) (some 3))
def CA : QualType := .mk {} (.array (.mk CV.c (.pointer (.mk CV.c (CppType.fundamental .int)))) (some 3))

#guard result? (checkConstCast (.mk {} (.reference .rvalue A)) (Expr.ofType CA .prvalue)) == some ConstCastKind.prvalueToXvalue

/-! `const_cast<const int*>(pi)` is permitted and yields the same pointer. -/
#guard result? (checkConstCast (QualType.ptrTo (.mk CV.c (CppType.fundamental .int))) (Expr.ofType (QualType.ptrTo (.mk {} (CppType.fundamental .int))) .prvalue)) ==
  some ConstCastKind.pointerQual

/-! `const_cast<int*>(pci)`: adding const is not casting away constness; the
conversion is permitted. -/
#guard result? (checkConstCast (QualType.ptrTo (.mk {} (CppType.fundamental .int))) (Expr.ofType (QualType.ptrTo (.mk CV.c (CppType.fundamental .int))) .prvalue)) ==
  some ConstCastKind.pointerQual

/-! `const_cast<int&>(ci)`: an lvalue of type `const int` to lvalue of `int`. -/
#guard result? (checkConstCast (.mk {} (.reference .lvalue (.mk {} (CppType.fundamental .int)))) (Expr.ofType (.mk CV.c (CppType.fundamental .int)) .lvalue)) ==
  some ConstCastKind.lvalueRef

/-! A prvalue of scalar type has no xvalue form: no temporary materialization
for `int`. -/
#guard err? (checkConstCast (.mk {} (.reference .rvalue (.mk {} (CppType.fundamental .int)))) (Expr.ofType (.mk CV.c (CppType.fundamental .int)) .prvalue)) ==
  some ConstCastError.noConversion

/-! Pointers to functions are not covered ([expr.const.cast]/8 note). -/
#guard err? (checkConstCast (QualType.ptrTo (.mk {} (CppType.function (.mk {} (CppType.fundamental .void)) [] false {} none false)))
    (Expr.ofType (QualType.ptrTo (.mk {} (CppType.function (.mk {} (CppType.fundamental .void)) [] false {} none false))) .prvalue)) ==
  some ConstCastError.noConversion

/-! Pointers to member functions are not covered either. -/
#guard err? (checkConstCast (.mk {} (CppType.memberPointer (cls 1) (.mk {} (CppType.function (.mk {} (CppType.fundamental .void)) [] false {} none false))))
    (Expr.ofType (.mk {} (CppType.memberPointer (cls 1) (.mk {} (CppType.function (.mk CV.c (CppType.fundamental .void)) [] false {} none false)))) .prvalue)) ==
  some ConstCastError.noConversion

/-! A write through a `const_cast` that cast away constness is undefined
behavior when the original object is `const`; writing to a non-const object
through the result is fine. -/
#guard constCastWriteUB true == some BehaviorClass.undefined
#guard constCastWriteUB false == none

end CppStd.Expressions.Part03
