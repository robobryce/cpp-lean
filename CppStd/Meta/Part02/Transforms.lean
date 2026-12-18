import CppStd.Meta.Part02.TypeEq

/-!
# Type-level functions used by the type traits

Executable versions of the type transformations of [meta.trans.cv],
[meta.trans.ref], [meta.trans.arr], [meta.trans.ptr] and parts of
[meta.trans.other], on the `QualType` of `CppStd.Core`. The trait records of
those subclauses (with their preconditions and the table data) live in
`CppStd.Meta.Part02.Trans`; this file holds the functions so that other files
(preconditions of [meta.unary.prop] use `remove_all_extents_t`) can use them.
-/

namespace CppStd.Meta.Part02

/-! ## Predicates on types -/

/-- `T` is `void` or cv `void`. -/
def isCvVoid (T : QualType) : Bool := T.ty == (.fundamental .void : CppType)

/-- `T` is an array of unknown bound. -/
def isUnboundedArray (T : QualType) : Bool :=
  match T.ty with
  | .array _ none => true
  | _ => false

/-- `T` is an array of known bound. -/
def isBoundedArray (T : QualType) : Bool :=
  match T.ty with
  | .array _ (some _) => true
  | _ => false

/-- [defns.referenceable]: an object type, a function type without
cv-qualifiers or ref-qualifier, or a reference type. -/
def referenceable (T : QualType) : Bool :=
  match T.ty with
  | .function _ _ _ cv ref _ => cv = CV.none && ref.isNone
  | _ => T.ty.isObjectType || T.ty.isReference

/-! ## cv-qualifier modifications ([meta.trans.cv]) -/

/-- `remove_const_t<T>`: `T` with any top-level const-qualifier removed. -/
def removeConst (T : QualType) : QualType := ⟨{ T.cv with const := false }, T.ty⟩

/-- `remove_volatile_t<T>`. -/
def removeVolatile (T : QualType) : QualType := ⟨{ T.cv with volatile := false }, T.ty⟩

/-- `remove_cv_t<T>`: `T` with all top-level cv-qualifiers removed. -/
def removeCV (T : QualType) : QualType := ⟨CV.none, T.ty⟩

/-- `const T`. `const` has no effect on a reference or function type, and
leaves an already const-qualified type unchanged. -/
def addConst (T : QualType) : QualType :=
  if T.ty.isReference || T.ty.isFunction then T else ⟨{ T.cv with const := true }, T.ty⟩

/-- `volatile T`. -/
def addVolatile (T : QualType) : QualType :=
  if T.ty.isReference || T.ty.isFunction then T else ⟨{ T.cv with volatile := true }, T.ty⟩

/-- `add_cv_t<T>` = `add_const_t<add_volatile_t<T>>`. -/
def addCV (T : QualType) : QualType := addConst (addVolatile T)

/-! ## Reference modifications ([meta.trans.ref]) -/

/-- `remove_reference_t<T>`. -/
def removeReference (T : QualType) : QualType :=
  match T.ty with
  | .reference _ r => r
  | _ => T

/-- Reference collapsing ([dcl.ref]): an rvalue reference to `T1&` is `T1&`. -/
def collapse (outer : RefKind) (inner : RefKind) : RefKind :=
  if outer == .rvalue && inner == .rvalue then .rvalue else .lvalue

/-- Add a reference of kind `k` to the referenceable type `T`, applying
reference collapsing. -/
def addRef (k : RefKind) (T : QualType) : QualType :=
  match T.ty with
  | .reference k1 r => .mk {} (.reference (collapse k k1) r)
  | _ => .mk {} (.reference k T)

/-- `add_lvalue_reference_t<T>`: `T&` if `T` is referenceable, else `T`. -/
def addLvalueReference (T : QualType) : QualType :=
  if referenceable T then addRef .lvalue T else T

/-- `add_rvalue_reference_t<T>`: `T&&` if `T` is referenceable, else `T`. -/
def addRvalueReference (T : QualType) : QualType :=
  if referenceable T then addRef .rvalue T else T

/-- `remove_cvref_t<T>` = `remove_cv_t<remove_reference_t<T>>`. -/
def removeCVRef (T : QualType) : QualType := removeCV (removeReference T)

/-! ## Array modifications ([meta.trans.arr]) -/

/-- `remove_extent_t<T>`: the element type of an array type, else `T`. -/
def removeExtent (T : QualType) : QualType :=
  match T.ty with
  | .array e _ => e
  | _ => T

/-- `remove_all_extents_t<T>`: strip array dimensions until none is left. -/
def removeAllExtents (T : QualType) : QualType :=
  match T with
  | .mk _ (.array e _) => removeAllExtents e
  | _ => T

/-! ## Pointer modifications ([meta.trans.ptr]) -/

/-- `remove_pointer_t<T>`: the pointee of a (possibly cv-qualified) pointer
type, else `T`. -/
def removePointer (T : QualType) : QualType :=
  match T.ty with
  | .pointer p => p
  | _ => T

/-- `add_pointer_t<T>`: `remove_reference_t<T>*` if `T` is referenceable or
cv `void`, else `T`. -/
def addPointer (T : QualType) : QualType :=
  if referenceable T || isCvVoid T then .mk {} (.pointer (removeReference T)) else T

/-! ## Other transformations computable from the type alone ([meta.trans.other]) -/

/-- `type_identity_t<T>`. -/
def typeIdentity (T : QualType) : QualType := T

/-- `decay_t<T>`. -/
def decay (T : QualType) : QualType :=
  let U := removeReference T
  if U.ty.isArray then .mk {} (.pointer (removeExtent U))
  else if U.ty.isFunction then addPointer U
  else removeCV U

/-- `enable_if<B, T>::type`: present only if `B` is `true`. -/
def enableIf (b : Bool) (T : QualType) : Option QualType := if b then some T else none

/-- `conditional<B, T, F>::type`. -/
def conditional (b : Bool) (T F : QualType) : QualType := if b then T else F

/-- `void_t<...>`: always `void`. -/
def voidT (_Ts : List QualType) : QualType := (.fundamental .void : CppType)

/-! ## Examples of [meta.trans] as checks -/

#guard removeConst (.mk CV.cv ((.fundamental .int : CppType))) == .mk CV.v ((.fundamental .int : CppType))
#guard removeConst (.mk {} (.pointer (.mk CV.c ((.fundamental .int : CppType))))) ==
  .mk {} (.pointer (.mk CV.c ((.fundamental .int : CppType))))
#guard removeConst (.mk CV.c ((.fundamental .int : CppType))) == removeConst (.mk CV.c ((.fundamental .int : CppType)))
#guard removeVolatile (.mk CV.cv ((.fundamental .int : CppType))) == .mk CV.c ((.fundamental .int : CppType))
#guard removeCV (.mk CV.cv ((.fundamental .int : CppType))) == (.fundamental .int : CppType)
#guard removeCV (.mk {} (.pointer (.mk CV.cv ((.fundamental .int : CppType))))) ==
  .mk {} (.pointer (.mk CV.cv ((.fundamental .int : CppType))))
#guard removeReference (.mk {} (.reference .lvalue (.mk CV.c ((.fundamental .int : CppType))))) ==
  .mk CV.c ((.fundamental .int : CppType))
#guard addLvalueReference ((.fundamental .int : CppType)) == .mk {} (.reference .lvalue ((.fundamental .int : CppType)))
#guard addRvalueReference (addLvalueReference ((.fundamental .int : CppType))) ==
  .mk {} (.reference .lvalue ((.fundamental .int : CppType)))
-- a function type is referenceable ([defns.referenceable])
#guard addLvalueReference (.mk CV.c (.function ((.fundamental .void : CppType)) [] false CV.none none false)) ==
  .mk {} (.reference .lvalue (.mk CV.c (.function ((.fundamental .void : CppType)) [] false CV.none none false)))
-- `const` has no effect on a reference or function type
#guard addConst (.mk {} (.reference .lvalue ((.fundamental .int : CppType)))) ==
  .mk {} (.reference .lvalue ((.fundamental .int : CppType)))
#guard addConst (.mk {} (.function ((.fundamental .void : CppType)) [] false CV.none none false)) ==
  .mk {} (.function ((.fundamental .void : CppType)) [] false CV.none none false)
#guard addConst (.mk CV.c ((.fundamental .int : CppType))) == .mk CV.c ((.fundamental .int : CppType))
#guard removeExtent (.mk {} (.array (.mk CV.c ((.fundamental .int : CppType))) (some 3))) ==
  .mk CV.c ((.fundamental .int : CppType))
#guard removePointer (.mk CV.c (.pointer (.mk CV.c ((.fundamental .int : CppType))))) ==
  .mk CV.c ((.fundamental .int : CppType))
#guard addPointer (.mk {} (.reference .lvalue ((.fundamental .int : CppType)))) ==
  .mk {} (.pointer ((.fundamental .int : CppType)))
#guard addPointer ((.fundamental .void : CppType)) == .mk {} (.pointer ((.fundamental .void : CppType)))
#guard decay (.mk {} (.array ((.fundamental .int : CppType)) (some 3))) == .mk {} (.pointer ((.fundamental .int : CppType)))
#guard decay (.mk CV.c ((.fundamental .int : CppType))) == (.fundamental .int : CppType)
#guard decay (.mk {} (.reference .lvalue (.mk CV.c ((.fundamental .int : CppType))))) ==
  (.fundamental .int : CppType)
#guard enableIf false ((.fundamental .int : CppType)) == none
#guard conditional true ((.fundamental .int : CppType)) ((.fundamental .void : CppType)) == (.fundamental .int : CppType)

end CppStd.Meta.Part02
