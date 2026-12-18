import CppStd.Expressions.Part03.Typeid

/-!
# [expr.static.cast] Static cast
-/

namespace CppStd.Expressions.Part03

open CppStd.Grammar

#guard rules.find? "static-cast-expression" == some ⟨"static-cast-expression", "expr.static.cast",
  [[.t "static_cast", .t "<", .nt "type-id", .t ">", .t "(", .nt "expression", .t ")"]]⟩

/-- The conversions that can be performed with `static_cast`
([expr.static.cast]/2–12). -/
inductive StaticCastKind where
  /-- [expr.static.cast]/2: `cv1 B` lvalue (or xvalue) to reference to `cv2 D`,
  `D` derived from `B`; the result refers to the enclosing `D` object. -/
  | downcastRef (B D : EntityId)
  /-- [expr.static.cast]/3: lvalue `T1` to rvalue reference to `T2`
  reference-compatible with `T1`. -/
  | lvalueToRvalueRef
  /-- [expr.static.cast]/4: conversion to `cv void`; a discarded-value
  expression with no result. -/
  | toVoid
  /-- [expr.static.cast]/5: direct-initialization of `T` from `E` (via an
  implicit conversion sequence, a viable constructor, or aggregate
  initialization from the first element). -/
  | directInit
  /-- [expr.static.cast]/6: scoped enumeration to an integral type, via the
  underlying type. -/
  | scopedEnumToIntegral
  /-- [expr.static.cast]/6: scoped enumeration to a floating-point type. -/
  | scopedEnumToFloat
  /-- [expr.static.cast]/7: integral or enumeration value to a complete
  enumeration type. -/
  | toEnum
  /-- [expr.static.cast]/8: floating-point to floating-point. -/
  | floatToFloat
  /-- [expr.static.cast]/9: pointer to `cv1 B` to pointer to `cv2 D`. -/
  | ptrDowncast (B D : EntityId)
  /-- [expr.static.cast]/10: pointer to member of `D` to pointer to member of
  base `B`. -/
  | memberPtrConv (D B : EntityId)
  /-- [expr.static.cast]/11: pointer to `cv1 void` to pointer to `cv2 T`. -/
  | voidPtrToObject
  deriving Repr, DecidableEq, Inhabited

/-- Why a `static_cast` is ill-formed. -/
inductive StaticCastError where
  /-- `B` is a transitively virtual base of `D`. -/
  | virtualBase (B D : EntityId)
  /-- No valid standard conversion from pointer to `D` to pointer to `B`
  exists: `B` is not an accessible unambiguous base of `D`. -/
  | noStdConvPtrUp (B D : EntityId)
  /-- `cv2` is less cv-qualified than `cv1`. -/
  | castsAwayConstness
  /-- The destination is an inaccessible or ambiguous base class
  ([expr.static.cast]/3). -/
  | inaccessibleOrAmbiguousBase (B D : EntityId)
  /-- None of the conversions of [expr.static.cast] applies. -/
  | noConversion
  /-- The enumeration is incomplete. -/
  | incompleteEnum
  deriving Repr, DecidableEq, Inhabited

/-- [expr.static.cast]/1: the value category of the result. -/
def staticCastCategory (T : QualType) : ValueCategory :=
  if T.ty.isReference then
    match T.ty with
    | .reference .lvalue _ => .lvalue
    | .reference .rvalue r => if r.ty.isFunction then .lvalue else .xvalue
    | _ => .prvalue
  else .prvalue

/-- Whether `cv2` is the same cv-qualification as, or greater than, `cv1`. -/
def cvAtLeast (cv1 cv2 : CV) : Bool := cv1.const ≤ cv2.const && cv1.volatile ≤ cv2.volatile

/-- [expr.static.cast]/2, /3, /4, /9, /10, /11: the checks shared by the
reference, pointer and pointer-to-member downcasts. -/
def downcastCheck (E : Env) (B D : EntityId) : Except StaticCastError Unit :=
  if E.graph.isVirtualBase B D then throw (.virtualBase B D)
  else if !(E.graph.hasStdConvPtrUp B D) then throw (.noStdConvPtrUp B D)
  else return ()

/-- [expr.static.cast]/5: whether an implicit conversion sequence from `e`
to `T` exists, or direct-initialization would find a viable function, or `T`
is an aggregate whose first element accepts `e`. Modelled by a predicate on
the environment covering the conversions that are *not* among the explicit
conversions of [expr.static.cast]/6–11: class-to-class conversions and the
floating/integral conversions, which are never performed by the rules below. -/
def Env.hasImplicitConv (E : Env) (T : QualType) (e : Expr) : Bool :=
  (T.ty.isClass && e.ty.ty.isClass && CppType.classId? T.ty = CppType.classId? e.ty.ty) ||
  (T.ty.isFloatingPoint && (e.ty.ty.isIntegral || (e.ty.ty.isEnum && !E.isScopedEnum e.ty))) ||
  (T.ty.isIntegral && e.ty.ty.isFloatingPoint)

/-- [expr.static.cast]/1–11: well-formedness of `static_cast<T>(e)`, and the
conversion performed. -/
def checkStaticCast (E : Env) (T : QualType) (e : Expr) : Except StaticCastError StaticCastKind :=
  match T.ty with
  | .reference kind r =>
    if e.isLvalue || (kind == .rvalue && e.isXvalue) then
      match CppType.classId? r.ty, CppType.classId? ((QualType.referent? e.ty).getD e.ty).ty with
      | some d, some b =>
        if E.graph.isBase b d then
          if cvAtLeast (QualType.cv e.ty) (QualType.cv r) then (downcastCheck E b d).map (fun _ => StaticCastKind.downcastRef b d)
          else throw .castsAwayConstness
        else if kind == .rvalue then
          if E.graph.isBase d b || d == b then
            if E.graph.hasStdConvPtrUp d b then return .lvalueToRvalueRef
            else throw (.inaccessibleOrAmbiguousBase d b)
          else throw .noConversion
        else throw .noConversion
      | _, _ => throw .noConversion
    else throw .noConversion
  | _ =>
    if T.ty.isVoid then return .toVoid
    else if E.hasImplicitConv T e then return .directInit
    else
      let v := Expr.ofType (QualType.unqualified e.ty) .prvalue
      if v.ty.ty.isEnum && E.isScopedEnum v.ty then
        if T.ty.isIntegral then return .scopedEnumToIntegral
        else if T.ty.isFloatingPoint then return .scopedEnumToFloat
        else throw .noConversion
      else if v.ty.ty.isIntegral || v.ty.ty.isFloatingPoint then
        if T.ty.isEnum then return .toEnum
        else if v.ty.ty.isFloatingPoint && T.ty.isFloatingPoint then return .floatToFloat
        else throw .noConversion
      else match v.ty.ty, T.ty with
        | .pointer p, .pointer q =>
          match CppType.classId? p.ty, CppType.classId? q.ty with
          | some b, some d =>
            if E.graph.isBase b d then
              if cvAtLeast (QualType.cv p) (QualType.cv q) then
                (downcastCheck E b d).map (fun _ => StaticCastKind.ptrDowncast b d)
              else throw .castsAwayConstness
            else throw .noConversion
          | _, _ =>
            if p.ty.isVoid && q.ty.isObjectType && cvAtLeast (QualType.cv p) (QualType.cv q) then
              return .voidPtrToObject
            else throw .noConversion
        | .memberPointer d m, .memberPointer b m' =>
          if E.graph.isBase b d && beqQualType m m' && cvAtLeast (QualType.cv m) (QualType.cv m') then
            (downcastCheck E b d).map (fun _ => StaticCastKind.memberPtrConv d b)
          else throw .noConversion
        | _, _ => throw .noConversion

/-- [expr.static.cast]/4: a conversion to `cv void` is always allowed and is
a discarded-value expression. -/
theorem checkStaticCast_void (E : Env) (e : Expr) (T : QualType) (h : T.ty.isVoid = true) :
    checkStaticCast E T e = Except.ok .toVoid := by
  cases hT : T.ty with
  | fundamental f =>
    cases f <;> simp [checkStaticCast, hT, CppType.isVoid] at h ⊢ <;> rfl
  | _ => simp [checkStaticCast, hT, CppType.isVoid] at h

/-- [expr.static.cast]/1: `static_cast<T>` to an lvalue reference type yields
an lvalue. -/
theorem staticCastCategory_lvalueRef (r : QualType) :
    staticCastCategory (.mk {} (.reference .lvalue r)) = .lvalue := by
  simp [staticCastCategory, CppType.isReference, QualType.ty]

/-- [expr.static.cast]/1: `static_cast<T>` to an rvalue reference to object
type yields an xvalue. -/
theorem staticCastCategory_xvalue (r : QualType) (h : r.ty.isFunction = false) :
    staticCastCategory (.mk {} (.reference .rvalue r)) = .xvalue := by
  cases r <;> simp only [QualType.ty] at h <;> simp [staticCastCategory, CppType.isReference, QualType.ty, h]

/-- [expr.static.cast]/1: an rvalue reference to function type yields an
lvalue. -/
theorem staticCastCategory_rvalueRefFunction (r : QualType) (h : r.ty.isFunction = true) :
    staticCastCategory (.mk {} (.reference .rvalue r)) = .lvalue := by
  cases r <;> simp only [QualType.ty] at h <;> simp [staticCastCategory, CppType.isReference, QualType.ty, h]

/-- [expr.static.cast]/1: a non-reference `T` yields a prvalue. -/
theorem staticCastCategory_prvalue (T : QualType) (h : T.ty.isReference = false) :
    staticCastCategory T = .prvalue := by simp [staticCastCategory, h]

/-- Undefined behaviors of `static_cast` ([expr.static.cast]/2, /7, /8, /9, /10). -/
inductive StaticCastUB where
  /-- The operand does not actually refer to a base class subobject of an
  object of type `D`. -/
  | notASubobjectOfDerived (B D : EntityId)
  /-- The value is outside the range of the enumeration values (enumeration
  without fixed underlying type). -/
  | enumOutOfRange (v : Int)
  /-- A floating-point value that cannot be represented in the destination
  type and is not between two adjacent destination values. -/
  | floatOutOfRange
  /-- The pointer does not point to a `B` that is a base class subobject of
  a `D` object. -/
  | wrongDerivedType (B D : EntityId)
  /-- `B` neither contains the original member nor is a base class of the
  class containing it. -/
  | doesNotContainMember (B D : EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.static.cast]/7: converting an integral value to an enumeration
without a fixed underlying type is undefined unless the value is within the
range of the enumeration values. -/
def toEnumUB (fixed : Bool) (lo hi : Int) (v : Int) : Option StaticCastUB :=
  if fixed then none
  else if lo ≤ v && v ≤ hi then none else some (.enumOutOfRange v)

theorem toEnumUB_fixed (lo hi : Int) (v : Int) : toEnumUB true lo hi v = none := by simp [toEnumUB]

theorem toEnumUB_in_range (lo hi : Int) (v : Int) (h1 : lo ≤ v) (h2 : v ≤ hi) :
    toEnumUB false lo hi v = none := by simp [toEnumUB, h1, h2]

theorem toEnumUB_out_of_range (lo hi : Int) (v : Int) (h : v < lo) :
    toEnumUB false lo hi v = some (.enumOutOfRange v) := by
  simp [toEnumUB]; omega

/-- [expr.static.cast]/2: a downcast to reference is undefined unless the
operand is actually a base class subobject of a `D` object. -/
def downcastRefUB (isSubobjectOf : Bool) (B D : EntityId) : Option StaticCastUB :=
  if isSubobjectOf then none else some (.notASubobjectOfDerived B D)

/-! ### Examples -/

/-! The example graph: `D` (2) : public `B` (1); `V` (4) is a virtual base of
`E` (3). -/
def scGraph : ClassGraph where
  classList := [cls 1, cls 2, cls 3, cls 4]
  info := fun c =>
    match c.id with
    | 2 => { bases := [⟨cls 1, .publ, false⟩] }
    | 3 => { bases := [⟨cls 4, .publ, true⟩] }
    | _ => {}

def scEnv : Env := { graph := scGraph, enumInfo := fun c => if c.id = 9 then { isScoped := true } else {} }

/-! `struct B { }; struct D : public B { }; D d; B& br = d;`
`static_cast<D&>(br)` is well-formed and is a downcast to reference. -/
#guard result? (checkStaticCast scEnv (.mk {} (.reference .lvalue (.mk {} (.class_ 2)))) (Expr.ofType (.mk {} (.class_ 1)) .lvalue)) ==
  some (StaticCastKind.downcastRef (cls 1) (cls 2))

/-! `static_cast<void>(x)` is allowed for any `x`. -/
#guard result? (checkStaticCast scEnv (.mk {} (.fundamental .void)) (Expr.ofType (.mk {} (.class_ 1)) .lvalue)) == some StaticCastKind.toVoid

/-! `static_cast<int>(e)` for a scoped enumeration `e` is a scoped-enum to
integral conversion. -/
#guard result? (checkStaticCast scEnv (.mk {} (.fundamental .int)) (Expr.ofType (.mk {} (.enum 9)) .prvalue)) ==
  some StaticCastKind.scopedEnumToIntegral

/-! `static_cast<double>(e)` for a scoped enumeration `e`. -/
#guard result? (checkStaticCast scEnv (.mk {} (.fundamental .double)) (Expr.ofType (.mk {} (.enum 9)) .prvalue)) ==
  some StaticCastKind.scopedEnumToFloat

/-! `static_cast<int>(3.5)` is not a static conversion of [expr.static.cast]/6–11
(integral conversions are implicit and handled by direct-initialization
instead). -/
#guard result? (checkStaticCast scEnv (.mk {} (.fundamental .int)) (Expr.ofType (.mk {} (.fundamental .double)) .prvalue)) ==
  some StaticCastKind.directInit

/-! `static_cast<float>(1.5)` is a floating-point to floating-point conversion. -/
#guard result? (checkStaticCast scEnv (.mk {} (.fundamental .float)) (Expr.ofType (.mk {} (.fundamental .double)) .prvalue)) ==
  some StaticCastKind.floatToFloat

/-! A pointer downcast `static_cast<D*>(bp)`. -/
#guard result? (checkStaticCast scEnv (QualType.ptrTo (.mk {} (.class_ 2))) (Expr.ofType (QualType.ptrTo (.mk {} (.class_ 1))) .prvalue)) ==
  some (StaticCastKind.ptrDowncast (cls 1) (cls 2))

/-! A downcast to a class with a virtual base path is ill-formed. -/
#guard err? (checkStaticCast scEnv (QualType.ptrTo (.mk {} (.class_ 3))) (Expr.ofType (QualType.ptrTo (.mk {} (.class_ 4))) .prvalue)) ==
  some (StaticCastError.virtualBase (cls 4) (cls 3))

/-! `static_cast<void*>(p)` back to `T*`: an object pointer from `void*`. -/
#guard result? (checkStaticCast scEnv (QualType.ptrTo (.mk {} (.class_ 2))) (Expr.ofType (QualType.ptrTo (.mk {} (.fundamental .void))) .prvalue)) ==
  some StaticCastKind.voidPtrToObject

/-! No conversion from a class prvalue to a pointer. -/
#guard err? (checkStaticCast scEnv (QualType.ptrTo (.mk {} (.class_ 2))) (Expr.ofType (.mk {} (.class_ 1)) .prvalue)) ==
  some StaticCastError.noConversion

/-! The enum-range check. -/
#guard toEnumUB false 0 3 2 == none
#guard toEnumUB false 0 3 7 == some (.enumOutOfRange 7)
#guard toEnumUB true 0 3 7 == none

end CppStd.Expressions.Part03
