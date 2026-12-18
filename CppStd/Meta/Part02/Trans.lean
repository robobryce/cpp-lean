import CppStd.Meta.Part02.Rel

/-!
# Transformations between types ([meta.trans])
-/

namespace CppStd.Meta.Part02

/-! ## [meta.trans.general] -/

/-- [meta.trans.general]/1: [meta.trans] contains templates that transform a
type to another following a predefined rule. -/
def isTransformation (X : TransformationTrait) : Prop := ∀ T, (∃ U, X.type T = some U) ∨ X.type T = none

/-- [meta.trans.general]/2: every template of [meta.trans] is a
`TransformationTrait`: `X<T>::type` is the modified type, absent if the
transformation is ill-formed. -/
theorem TransformationTrait.total_or_absent (X : TransformationTrait) : isTransformation X := by
  intro T
  rcases Option.eq_none_or_eq_some (X.type T) with h | ⟨U, h⟩
  · exact Or.inr h
  · exact Or.inl ⟨U, h⟩

/-- Wrap a total type function as a `TransformationTrait`. -/
def TransformationTrait.total (f : QualType → QualType) (pre : QualType → Prop := fun _ => True) :
    TransformationTrait :=
  { type := fun T => some (f T), pre := pre }

/-! ## [meta.trans.cv]: const-volatile modifications -/

/-- [meta.trans.cv]/1 `remove_const<T>`. -/
def removeConstT : TransformationTrait := TransformationTrait.total removeConst

/-- [meta.trans.cv] `remove_volatile<T>`. -/
def removeVolatileT : TransformationTrait := TransformationTrait.total removeVolatile

/-- [meta.trans.cv] `remove_cv<T>`. -/
def removeCvT : TransformationTrait := TransformationTrait.total removeCV

/-- [meta.trans.cv] `add_const<T>`: `const T`; `const` has no effect when `T`
is a reference, function, or top-level const-qualified type. -/
def addConstT : TransformationTrait := TransformationTrait.total addConst

/-- [meta.trans.cv] `add_volatile<T>`. -/
def addVolatileT : TransformationTrait := TransformationTrait.total addVolatile

/-- [meta.trans.cv] `add_cv<T>` denotes `add_const_t<add_volatile_t<T>>`. -/
def addCvT : TransformationTrait := TransformationTrait.total addCV

theorem addCvT_spec (T : QualType) : addCvT.type T = some (addConst (addVolatile T)) := by
  simp [addCvT, TransformationTrait.total, addCV]

-- Table examples of [meta.trans.cv].
#guard (removeConstT.type (QualType.mk CV.cv (CppType.fundamental .int))).map (·.cv) = some CV.v
#guard removeConst (QualType.mk {} (.pointer (QualType.mk CV.c (CppType.fundamental .int)))) =
  QualType.mk {} (.pointer (QualType.mk CV.c (CppType.fundamental .int)))
#guard (removeVolatileT.type (QualType.mk CV.cv (CppType.fundamental .int))).map (·.cv) = some CV.c
#guard removeVolatile (QualType.mk {} (.pointer (QualType.mk CV.v (CppType.fundamental .int)))) =
  QualType.mk {} (.pointer (QualType.mk CV.v (CppType.fundamental .int)))
#guard (removeCvT.type (QualType.mk CV.cv (CppType.fundamental .int))).map (·.cv) = some CV.none
#guard removeCV (QualType.mk {} (.pointer (QualType.mk CV.cv (CppType.fundamental .int)))) =
  QualType.mk {} (.pointer (QualType.mk CV.cv (CppType.fundamental .int)))

/-! ## [meta.trans.ref]: reference modifications -/

/-- [meta.trans.ref]/1 `remove_reference<T>`. -/
def removeReferenceT : TransformationTrait := TransformationTrait.total removeReference

/-- [meta.trans.ref] `add_lvalue_reference<T>`: `T&` if `T` is referenceable,
otherwise `T` (reference collapsing). -/
def addLvalueReferenceT : TransformationTrait := TransformationTrait.total addLvalueReference

/-- [meta.trans.ref] `add_rvalue_reference<T>`: `T&&` if `T` is referenceable,
otherwise `T`; for `T1&` the result is `T1&` (reference collapsing). -/
def addRvalueReferenceT : TransformationTrait := TransformationTrait.total addRvalueReference

@[simp] theorem addLvalueReference_reference (T : QualType) :
    addLvalueReference (QualType.mk {} (.reference .lvalue T)) = QualType.mk {} (.reference .lvalue T) := by
  simp [addLvalueReference, addRef, referenceable, collapse]

@[simp] theorem addRvalueReference_lvalue (T : QualType) :
    addRvalueReference (QualType.mk {} (.reference .lvalue T)) = QualType.mk {} (.reference .lvalue T) := by
  simp [addRvalueReference, addRef, referenceable, collapse]

/-! ## [meta.trans.sign]: sign modifications -/

/-- [meta.trans.sign]/1 `make_signed<T>`: for a cv-unqualified integer type
`f`: `f` if signed, `toSigned f` if unsigned, otherwise the signed integer
type with smallest rank of the same width; cv-qualifiers are preserved. -/
def makeSignedFund (I : Implementation) (f : Fundamental) : Fundamental :=
  if f.isSignedInteger then f
  else if f.isUnsignedInteger then f.toSigned
  else
    match [Fundamental.signedChar, .short, .int, .long, .longLong].find? (fun s => I.width s = I.width f) with
    | some s => s
    | none => .int

/-- [meta.trans.sign] `make_unsigned<T>`: the unsigned counterpart. -/
def makeUnsignedFund (I : Implementation) (f : Fundamental) : Fundamental :=
  if f.isUnsignedInteger then f
  else if f.isSignedInteger then f.toUnsigned
  else
    match [Fundamental.unsignedChar, .unsignedShort, .unsignedInt, .unsignedLong, .unsignedLongLong].find?
      (fun s => I.width s = I.width f) with
    | some s => s
    | none => .unsignedInt

/-- The integer type underlying `T` for [meta.trans.sign]: for an enumeration
its underlying type ([dcl.enum]). -/
def integralUnderlying (E : TypeEnv) (T : QualType) : Option Fundamental :=
  match (removeCV T).ty with
  | .fundamental f => if f.isIntegral && f != .bool then some f else none
  | .enum e => match (E.enm e).underlying.ty with
    | .fundamental f => some f
    | _ => none
  | _ => none

variable (I : Implementation)

/-- [meta.trans.sign] `make_signed<T>`; `none` unless `T` is an integral or
enumeration type other than cv `bool`. -/
def makeSigned (E : TypeEnv) : TransformationTrait :=
  { type := fun T => (integralUnderlying E T).map fun f => .mk T.cv (makeSignedFund I f)
    pre := fun T => IntegralOrEnumNotBool T }

/-- [meta.trans.sign] `make_unsigned<T>`. -/
def makeUnsigned (E : TypeEnv) : TransformationTrait :=
  { type := fun T => (integralUnderlying E T).map fun f => .mk T.cv (makeUnsignedFund I f)
    pre := fun T => IntegralOrEnumNotBool T }

/-- `make_signed` of a signed type is the type itself; of an unsigned type it
is the corresponding signed type with the same cv-qualifiers. -/
theorem makeSigned_signed (E : TypeEnv) (c : CV) (f : Fundamental) (h : f.isSignedInteger = true) :
    (makeSigned I E).type (.mk c (.fundamental f)) = some (.mk c (.fundamental f)) := by
  cases f <;> simp_all [makeSigned, integralUnderlying, removeCV, makeSignedFund, Fundamental.isIntegral,
    Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, Fundamental.isCharacter,
    Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.toSigned]

theorem makeSigned_unsigned (E : TypeEnv) (c : CV) (f : Fundamental) (h : f.isUnsignedInteger = true) :
    (makeSigned I E).type (.mk c (.fundamental f)) = some (.mk c (.fundamental f.toSigned)) := by
  cases f <;> simp_all [makeSigned, integralUnderlying, removeCV, makeSignedFund, Fundamental.isIntegral,
    Fundamental.isSignedInteger, Fundamental.isUnsignedInteger, Fundamental.isCharacter,
    Fundamental.isStandardSigned, Fundamental.isStandardUnsigned, Fundamental.toSigned]

/-- `make_signed` has no member for cv `bool` (Mandates). -/
theorem makeSigned_bool (E : TypeEnv) (c : CV) : (makeSigned I E).type (.mk c (.fundamental .bool)) = none := by
  simp [makeSigned, integralUnderlying, removeCV, Fundamental.isIntegral, beq_iff_eq]

/-- The corresponding signed type has the same width ([basic.fundamental]/2). -/
theorem Implementation.width_signed (I : Implementation) (t : Fundamental) : I.width t.toSigned = I.width t := by
  cases t with
  | unsignedChar => exact (I.width_unsigned .signedChar).symm
  | unsignedShort => exact (I.width_unsigned .short).symm
  | unsignedInt => exact (I.width_unsigned .int).symm
  | unsignedLong => exact (I.width_unsigned .long).symm
  | unsignedLongLong => exact (I.width_unsigned .longLong).symm
  | extUnsigned i => exact (I.width_unsigned (Fundamental.extSigned i)).symm
  | _ => rfl

/-- Unsigned types have the same width as the corresponding signed type, so
`make_signed` preserves `sizeof`. -/
theorem makeSigned_width (f : Fundamental) (h : f.isUnsignedInteger = true) :
    I.width (makeSignedFund I f) = I.width f := by
  cases f <;> simp_all [makeSignedFund, Implementation.width_signed, Fundamental.isUnsignedInteger,
    Fundamental.isSignedInteger, Fundamental.isStandardUnsigned, Fundamental.isStandardSigned,
    Fundamental.isCharacter]

/-! ## [meta.trans.arr]: array modifications -/

/-- [meta.trans.arr]/1 `remove_extent<T>`. -/
def removeExtentT : TransformationTrait := TransformationTrait.total removeExtent

/-- [meta.trans.arr] `remove_all_extents<T>`. -/
def removeAllExtentsT : TransformationTrait := TransformationTrait.total removeAllExtents

-- [meta.trans.arr]/2 example.
#guard removeExtentT.type (fund .int) = some (fund .int)
#guard removeExtentT.type (QualType.mk {} (.array (fund .int) (some 2))) = some (fund .int)
#guard removeExtentT.type (QualType.mk {} (.array (QualType.mk {} (.array (fund .int) (some 3))) (some 2))) =
  some (QualType.mk {} (.array (fund .int) (some 3)))
#guard removeExtentT.type (QualType.mk {} (.array (QualType.mk {} (.array (fund .int) (some 3))) none)) =
  some (QualType.mk {} (.array (fund .int) (some 3)))

-- [meta.trans.arr]/3 example.
#guard removeAllExtentsT.type (fund .int) = some (fund .int)
#guard removeAllExtentsT.type (QualType.mk {} (.array (fund .int) (some 2))) = some (fund .int)
#guard removeAllExtentsT.type (QualType.mk {} (.array (QualType.mk {} (.array (fund .int) (some 3))) (some 2))) =
  some (fund .int)
#guard removeAllExtentsT.type (QualType.mk {} (.array (QualType.mk {} (.array (fund .int) (some 3))) none)) =
  some (fund .int)

/-- For "array of `const U`", `remove_extent_t` is `const U` (tail note). -/
theorem removeExtent_const (e : QualType) (n : Option Nat) (c : CV) :
    removeExtent (.mk c (.array e n)) = e := rfl

/-! ## [meta.trans.ptr]: pointer modifications -/

/-- [meta.trans.ptr]/1 `remove_pointer<T>`. -/
def removePointerT : TransformationTrait := TransformationTrait.total removePointer

/-- [meta.trans.ptr] `add_pointer<T>`: `remove_reference_t<T>*` if `T` is
referenceable or cv `void`, otherwise `T`. -/
def addPointerT : TransformationTrait := TransformationTrait.total addPointer

/-- `add_pointer_t<T>` is referenceable whenever `T` is referenceable or
cv `void` (a cv- or ref-qualified function type is left unchanged). -/
theorem addPointer_referenceable (T : QualType) (h : referenceable T || isCvVoid T) :
    referenceable (addPointer T) = true := by
  unfold addPointer
  split
  · exact rfl
  · simp_all

/-! ## [meta.trans.other]: other transformations -/

/-- [meta.trans.other] `type_identity<T>`. -/
def typeIdentityT : TransformationTrait := TransformationTrait.total typeIdentity

/-- [meta.trans.other] `remove_cvref<T>` denotes `remove_cv_t<remove_reference_t<T>>`. -/
def removeCvrefT : TransformationTrait := TransformationTrait.total removeCVRef

theorem removeCvrefT_spec (T : QualType) :
    removeCvrefT.type T = removeCvT.type (removeReference T) := rfl

/-- [meta.trans.other] `decay<T>` ([conv.lval], [conv.array], [conv.func]). -/
def decayT : TransformationTrait := TransformationTrait.total decay

/-- [meta.trans.other] `enable_if<B, T = void>`: no member `type` when `B` is
`false`. -/
def enableIfT (b : Bool) (T : QualType := voidT []) : TransformationTrait :=
  { type := fun _ => enableIf b T }

/-- [meta.trans.other] `conditional<B, T, F>`. -/
def conditionalT (b : Bool) (T F : QualType) : TransformationTrait :=
  TransformationTrait.total (fun _ => conditional b T F)

theorem conditionalT_true (T F : QualType) : (conditionalT true T F).type T = some T := rfl
theorem conditionalT_false (T F : QualType) : (conditionalT false T F).type T = some F := rfl
theorem enableIfT_false (T : QualType) : (enableIfT false T).type T = none := rfl

section
variable (L : Lang)

/-- `CREF(A)` is `add_lvalue_reference_t<const remove_reference_t<A>>`. -/
def cref (A : QualType) : QualType :=
  addLvalueReference (.mk CV.c (removeReference A).ty)

/-- `COPYCV(FROM, TO)` is `TO` with the addition of `FROM`'s top-level
cv-qualifiers: `COPYCV(const int, volatile short)` is `const volatile short`. -/
def copyCV (src dst : QualType) : QualType := .mk (dst.cv.union src.cv) dst.ty

#guard copyCV (QualType.mk CV.c (CppType.fundamental .int)) (QualType.mk CV.v (CppType.fundamental .short)) =
  QualType.mk CV.cv (CppType.fundamental .short)

/-- `COND-RES(X, Y)` is `decltype(false ? declval<X&()>()() : declval<Y&()>()())`,
as a type when well-formed. -/
def condRes (L : Lang) (X Y : QualType) : Option QualType := L.typeOf (condResE X Y)

/-- Whether `t` is an lvalue reference type. -/
def isLvalueRef (t : CppType) : Bool :=
  match t with
  | .reference .lvalue _ => true
  | _ => false

/-- Whether `t` is an rvalue reference type. -/
def isRvalueRef (t : CppType) : Bool :=
  match t with
  | .reference .rvalue _ => true
  | _ => false

/-- [meta.trans.other]/4 `COMMON-REF(A, B)`, with a fuel bound since bullet 2
refers to bullet 1 for `X&`, `Y&` and bullet 4 to bullet 3 with swapped
arguments. -/
def commonRefAux : Nat → QualType → QualType → Option QualType
  | 0, _, _ => none
  | fuel + 1, A, B =>
    let X := removeReference A
    let Y := removeReference B
    if isLvalueRef A.ty && isLvalueRef B.ty then
      match condRes L (copyCV X Y) (copyCV Y X) with
      | some r => if r.ty.isReference then some r else none
      | none => none
    else
      let C := (commonRefAux fuel (.mk {} (.reference .lvalue X)) (.mk {} (.reference .lvalue Y))).map
        (fun r => .mk {} (.reference .rvalue (removeReference r)))
      if isRvalueRef A.ty && isRvalueRef B.ty then
        match C with
        | some C => if (isConvertible L).value A C && (isConvertible L).value B C then some C else none
        | none => none
      else
        let D := commonRefAux fuel (.mk {} (.reference .lvalue (.mk CV.c X.ty))) (.mk {} (.reference .lvalue Y))
        if isRvalueRef A.ty && isLvalueRef B.ty then
          match D with
          | some D => if (isConvertible L).value A D then some D else none
          | none => none
        else if isLvalueRef A.ty && isRvalueRef B.ty then
          commonRefAux fuel B A
        else none

/-- [meta.trans.other]/4 `COMMON-REF(A, B)`. -/
def commonRef (A B : QualType) : Option QualType := commonRefAux L 2 A B

/-- `decay_t` is idempotent. -/
theorem decay_idem (T : QualType) (h : (removeReference T).ty.isReference = false) :
    decay (decay T) = decay T := by
  cases T with
  | mk c t =>
    cases t with
    | reference k r =>
      cases r with
      | mk c' t' =>
        cases t' with
        | reference k' r' => simp [CppType.isReference, removeReference, QualType.ty_mk] at h
        | function _ _ _ cv ref _ => cases cv with | mk a b => cases a <;> cases b <;> cases ref <;> rfl
        | _ => rfl
    | function _ _ _ cv ref _ => cases cv with | mk a b => cases a <;> cases b <;> cases ref <;> rfl
    | _ => rfl

/-- The oracle produces no reference-to-reference types (which cannot be
written in C++), so `decay` is idempotent on its results. -/
def Lang.normalTypes (L : Lang) : Prop :=
  ∀ e a, L.typeOf e = some a → (removeReference a).ty.isReference = false

/-- `decay_t<decltype(false ? declval<D1>() : declval<D2>())>`. -/
def ternaryCommon (D1 D2 : QualType) : Option QualType :=
  (L.typeOf (.cond .falseLit (declvalE D1) (declvalE D2))).map decay

/-- `common_type_t<D1, D2>` for decayed `D1`, `D2` ([meta.trans.other]/5, third
and fourth bullets). -/
def commonTypeDecayed (D1 D2 : QualType) : Option QualType :=
  match ternaryCommon L D1 D2 with
  | some C => some C
  | none => (condRes L (cref D1) (cref D2)).map decay

/-- [meta.trans.other]/5 `common_type<T1, T2>`. -/
def commonTypePair (T1 T2 : QualType) : Option QualType :=
  commonTypeDecayed L (decay T1) (decay T2)

/-- [meta.trans.other]/5 `common_type<T...>`. -/
def commonType : List QualType → Option QualType
  | [] => none
  | [T0] => commonTypePair L T0 T0
  | T1 :: T2 :: R =>
    match commonTypePair L T1 T2 with
    | some C => commonType (C :: R)
    | none => none
  termination_by Ts => Ts.length
  decreasing_by all_goals simp

/-- [meta.trans.other] `basic_common_reference<T1, T2, T1Ref, T2Ref>`: unless
specialized, there is no member `type`. -/
def basicCommonReference : TransformationTrait :=
  { type := fun _ => none }

/-- [meta.trans.other]/6 `common_reference<T...>`. -/
def commonReference : List QualType → Option QualType
  | [] => none
  | [T0] => some T0
  | [T1, T2] =>
    match commonRef L T1 T2 with
    | some R =>
      if T1.ty.isReference && T2.ty.isReference &&
          (isConvertible L).value (addPointer T1) (addPointer R) &&
          (isConvertible L).value (addPointer T2) (addPointer R) then some R
      else if L.wfExpr (condResE T1 T2) then L.typeOf (condResE T1 T2)
      else commonType L [T1, T2]
    | none =>
      if L.wfExpr (condResE T1 T2) then L.typeOf (condResE T1 T2)
      else commonType L [T1, T2]
  | _ :: R => commonReference R

/-- [meta.trans.other] `underlying_type<T>`: the underlying type of an
enumeration; no member `type` otherwise. -/
def underlyingType (E : TypeEnv) : TransformationTrait :=
  { type := fun T => match T.ty with
      | .enum e => some (E.enm e).underlying
      | _ => none
    pre := fun T => ∀ e, T.ty = .enum e → (E.enm e).complete = true }

/-- [meta.trans.other] `invoke_result<Fn, ArgTypes...>`: the type of
`INVOKE(declval<Fn>(), declval<ArgTypes>()...)` when well-formed; access
checking is performed as if from an unrelated context and only the immediate
context is considered. -/
def invokeResult (Fn : QualType) (Args : List QualType) : Option QualType :=
  if L.wfExpr (invokeE Fn Args) then L.typeOf (invokeE Fn Args) else none

/-- [meta.trans.other] `apply_result<Fn, Tuple>`. -/
def applyResult (Fn T : QualType) : Option QualType :=
  if L.tupleLike (removeReference T) && L.wfExpr (.invoke (declvalE Fn) (ExprList.ofList (elemsOfSpec L T))) then
    L.typeOf (.invoke (declvalE Fn) (ExprList.ofList (elemsOfSpec L T)))
  else none

/-- [meta.trans.other] `unwrap_reference<T>`: `X&` for a
`reference_wrapper<X>` specialization, otherwise `T`. -/
def unwrapReference (E : TypeEnv) (T : QualType) : QualType :=
  match T.ty with
  | .class_ c => match (E.cls c).refWrapperOf with
    | some X => addLvalueReference X
    | none => T
  | _ => T

/-- [meta.trans.other] `unwrap_ref_decay<T>` is `unwrap_reference_t<decay_t<T>>`. -/
def unwrapRefDecay (E : TypeEnv) (T : QualType) : QualType := unwrapReference E (decay T)

/-- [meta.trans.other]/7: `invoke_result` has no member `type` exactly when the
`INVOKE` expression is ill-formed. -/
theorem invokeResult_none_iff (Fn : QualType) (Args : List QualType) :
    invokeResult L Fn Args = none ↔ L.wfExpr (invokeE Fn Args) = false ∨ L.typeOf (invokeE Fn Args) = none := by
  simp only [invokeResult]; split <;> simp_all

/-- [meta.trans.other]/9: `common_type<>` has no member `type`; a pack of one
type gives `common_type_t<T0, T0>`. -/
theorem commonType_nil : commonType L [] = none := by simp [commonType]
theorem commonType_single (T0 : QualType) : commonType L [T0] = commonTypePair L T0 T0 := by simp [commonType]

/-- `common_type_t<T1, T2, R...>` is `common_type_t<C, R...>` where `C` is
`common_type_t<T1, T2>`, when the latter exists ([meta.trans.other]/5). -/
theorem commonType_cons (T1 T2 : QualType) (R : List QualType) :
    commonType L (T1 :: T2 :: R) =
      (match commonTypePair L T1 T2 with
       | some C => commonType L (C :: R)
       | none => none) := by simp [commonType]

/-- [meta.trans.other]/6: `common_reference<>` has no member `type`;
`common_reference<T0>` is `T0`. -/
theorem commonReference_nil : commonReference L [] = none := rfl
theorem commonReference_single (T0 : QualType) : commonReference L [T0] = some T0 := rfl

/-- [meta.trans.other]/8: a program may specialize `common_type<T1, T2>` for
decayed types; the specialization's `type` must be a cv-unqualified
non-reference type to which both are explicitly convertible, and symmetric. -/
structure CommonTypeSpecialization (L : Lang) (T1 T2 : QualType) (C : QualType) : Prop where
  decayed : T1 = decay T1 ∧ T2 = decay T2
  cv_unqualified_nonreference : C.cv = CV.none ∧ C.ty.isReference = false
  convertible : (isConvertible L).value T1 C = true ∧ (isConvertible L).value T2 C = true
  symmetric : commonTypePair L T1 T2 = commonTypePair L T2 T1

/-- The default `common_type` yields a decayed type whenever it exists
(bullets 2–4 all produce decayed types). -/
theorem commonTypeDecayed_decayed (hL : L.normalTypes) (D1 D2 : QualType) (C : QualType)
    (h : commonTypeDecayed L D1 D2 = some C) : C = decay C := by
  simp only [commonTypeDecayed] at h
  split at h
  · rename_i hcr
    simp only [ternaryCommon, Option.map_eq_some_iff] at hcr
    obtain ⟨a, ha, rfl⟩ := hcr
    simp only [Option.some.injEq] at h
    subst h
    exact (decay_idem a (hL _ _ ha)).symm
  · simp only [condRes, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, hC⟩ := h
    subst hC
    exact (decay_idem a (hL _ _ ha)).symm

end

end CppStd.Meta.Part02
