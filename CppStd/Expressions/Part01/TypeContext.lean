import CppStd.Expressions.Part01.ValueCategory

/-!
# [expr.type], [expr.context], [conv.general]: types, contexts and the general
rules of standard conversions
-/

namespace CppStd.Expressions.Part01

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Type ([expr.type]) -/

/-- [expr.type]/1: after a reference type is adjusted to its referent, the
result designates the object or function `X` that the reference denotes if a
pointer to `X` would be valid in the context of the evaluation; otherwise the
behavior is undefined ([expr.type.reference.lifetime]). -/
def referenceResult (pointerToXValid : Bool) : BehaviorClass :=
  if pointerToXValid then .defined else .undefined

/-- [expr.type]/1 note: before the lifetime of the reference has started or
after it has ended the behavior is undefined. -/
theorem referenceResult_lifetime (pointerToXValid : Bool) (h : pointerToXValid = false) :
    referenceResult pointerToXValid = .undefined := by simp [referenceResult, h]

/-- [expr.type]/2: a prvalue initially of type `cv T`, where `T` is a
cv-unqualified non-class, non-array type, has type `T` (the qualifiers are
dropped) prior to any further analysis. -/
def adjustPrvalueCV (e : Expr) : Expr :=
  match e with
  | Expr.atom n ty .prvalue =>
      if (ty.cv.const || ty.cv.volatile) && !(ty.ty.isClass || ty.ty.isArray) then
        Expr.atom n (.mk CV.none ty.ty) .prvalue
      else Expr.atom n ty .prvalue
  | e => e

theorem adjustPrvalueCV_category (e : Expr) : (adjustPrvalueCV e).category = e.category := by
  cases e with
  | op o a => rfl
  | atom n ty c =>
      cases c with
      | lvalue => simp [adjustPrvalueCV, Expr.category]
      | xvalue => simp [adjustPrvalueCV, Expr.category]
      | prvalue =>
          by_cases h : (ty.cv.const || ty.cv.volatile) && !(ty.ty.isClass || ty.ty.isArray)
          · simp only [adjustPrvalueCV, h, Bool.and_true, ite_true, Expr.category]
          · simp only [adjustPrvalueCV, ite_eq_right h, Expr.category]

#guard (adjustPrvalueCV (Expr.atom "x" (.mk CV.c (.fundamental .int)) .prvalue)).typeOf =
  some (.mk CV.none (.fundamental .int))
#guard (adjustPrvalueCV (Expr.atom "x" (.mk CV.c (.class_ ⟨1⟩)) .prvalue)).typeOf =
  some (.mk CV.c (.class_ ⟨1⟩))

/-- [expr.type]/3: the composite pointer type of two operands. The operands
are given by their types `T1`, `T2` and by whether they are null pointer
constants. -/
def isPointerToVoid (T : QualType) : Bool :=
  match T.ty with
  | .pointer p => p.ty.isVoid
  | _ => false

/-- The cv-qualifiers on the pointee of a pointer type. -/
def pointeeCV (T : QualType) : CV :=
  match T.ty with
  | .pointer p => p.cv
  | _ => CV.none

/-- The pointee type of a pointer type. -/
def pointee (T : QualType) : Option QualType :=
  match T.ty with
  | .pointer p => some p
  | _ => none

/-- Whether `T` is ``pointer to function'' and the function type is
`noexcept`-qualified (the function type's last component). -/
def isPointerToFunction (T : QualType) : Bool :=
  match T.ty with
  | .pointer p => p.ty.isFunction
  | _ => false

/-- Whether `T` is ``pointer to noexcept function''. -/
def isPointerToNoexceptFunction (T : QualType) : Bool :=
  match T.ty with
  | .pointer (.mk _ (.function _ _ _ _ _ nx)) => nx
  | _ => false

/-- The function type of ``pointer to function'' with the `noexcept`
specification removed. -/
def functionWithoutNoexcept (T : QualType) : Option QualType :=
  match T.ty with
  | .pointer (.mk cv (.function r ps v fcv rf _)) => some (.mk cv (.function r ps v fcv rf false))
  | _ => none

/-- [dcl.init.ref]: two types `cv1 T1` and `cv2 T2` are *reference-related*
if `T1` is similar to `T2` ([conv.qual]) or `T1` is a base class of `T2`.
The similarity check is the canonical same-shape check at the common length
of the maximal decompositions ([conv.qual]/2). -/
def typeRefRelated (h : Hierarchy) (a b : QualType) : Bool :=
  QualType.similarAtCommonLength a b ||
    match a.ty, b.ty with
    | .class_ c1, .class_ c2 => h.referenceRelated c1 c2
    | _, _ => false

/-- Reference-relatedness is reflexive. -/
theorem typeRefRelated_refl (h : Hierarchy) (a : QualType) : typeRefRelated h a a = true := by
  have hrefl := Decomp.sameShape_take_refl (decompose a) (commonLength a a)
  simp only [typeRefRelated, QualType.similarAtCommonLength, hrefl, Bool.true_or]

/-- Reference-related types are similar or related by class hierarchy. -/
theorem typeRefRelated_base {h : Hierarchy} {a b : QualType}
    (hsim : QualType.similarAtCommonLength a b = false) (hrel : typeRefRelated h a b = true) :
    ∃ c1 c2, a.ty = .class_ c1 ∧ b.ty = .class_ c2 ∧ h.referenceRelated c1 c2 = true := by
  simp only [typeRefRelated, hsim, Bool.false_or] at hrel
  split at hrel
  · rename_i c1 c2 h1 h2
    exact ⟨c1, c2, h1, h2, hrel⟩
  · simp at hrel

/-- Whether `T` is ``pointer to member of C1 of type function''. -/
def memberPointerFunction (T : QualType) : Option (EntityId × Bool) :=
  match T.ty with
  | .memberPointer c (.mk _ (.function _ _ _ _ _ nx)) => some (c, nx)
  | _ => none

/-- Whether `T` is ``pointer to member of C of type U''. -/
def memberPointerMember (T : QualType) : Option (EntityId × QualType) :=
  match T.ty with
  | .memberPointer c u => some (c, u)
  | _ => none

/-- [expr.type]/3: the composite pointer type of two operands of types `T1`
and `T2` that are null pointer constants (`npc1`, `npc2`) or of pointer or
pointer-to-member type; `none` when a program that necessitates its
determination is ill-formed. The class relationships are those of `h`. -/
def compositePointerType (h : Hierarchy) (T1 T2 : QualType) (npc1 npc2 : Bool) : Option QualType :=
  if npc1 && npc2 then some (.mk CV.none (.fundamental .nullptrT))
  else if npc1 then some T2
  else if npc2 then some T1
  else if isPointerToVoid T1 && (pointee T2).map (fun p => p.ty.isObjectType || p.ty.isVoid) == some true then
    some (.mk CV.none (.pointer (.mk ((pointeeCV T1).union (pointeeCV T2)) (.fundamental .void))))
  else if isPointerToVoid T2 && (pointee T1).map (fun p => p.ty.isObjectType || p.ty.isVoid) == some true then
    some (.mk CV.none (.pointer (.mk ((pointeeCV T1).union (pointeeCV T2)) (.fundamental .void))))
  else if isPointerToNoexceptFunction T1 && isPointerToFunction T2 &&
      (functionWithoutNoexcept T1 == some T2) then some T2
  else if isPointerToNoexceptFunction T2 && isPointerToFunction T1 &&
      (functionWithoutNoexcept T2 == some T1) then some T1
  else match pointee T1, pointee T2 with
    | some c1, some c2 =>
        if typeRefRelated h c1 c2 then qualCombined T1 T2
        else if typeRefRelated h c2 c1 then qualCombined T2 T1
        else none
    | _, _ =>
      match memberPointerFunction T1, memberPointerFunction T2 with
      | some (c1, true), some (c2, false) =>
          if h.referenceRelated c1 c2 then some T2 else if h.referenceRelated c2 c1 then some T1 else none
      | some (c1, false), some (c2, true) =>
          if h.referenceRelated c1 c2 then some T1 else if h.referenceRelated c2 c1 then some T2 else none
      | _, _ =>
        match memberPointerMember T1, memberPointerMember T2 with
        | some (c1, u1), some (c2, u2) =>
            if QualType.similarAtCommonLength u1 u2 then
              if h.referenceRelated c1 c2 then qualCombined T2 T1
              else if h.referenceRelated c2 c1 then qualCombined T1 T2
              else none
            else none
        | _, _ => none

/-- A hierarchy without any class relationships: no base classes, no
reference-relatedness beyond identity. -/
def flatHierarchy : Hierarchy where
  isBase := fun _ _ => false
  isVirtualBase := fun _ _ => false
  isAccessible := fun _ _ => false
  isAmbiguous := fun _ _ => false
  referenceRelated := fun c d => c == d
  containsMember := fun _ _ => false
  referenceRelated_refl := by intro c; simp
  referenceRelated_symm := by intro c d; simp [Bool.beq_comm]
  referenceRelated_base := by intro b d h; contradiction

/-- [expr.type]/3 example: the composite pointer type of `void *` and
`const int *` is ``pointer to const void``; of `int **` and `const int **` it
is ``pointer to const pointer to const int''; of a null pointer constant and
`const int *` it is `const int *`. -/
def voidPtr : QualType := .mk CV.none (.pointer (.mk CV.none (.fundamental .void)))
def constIntPtr : QualType := .mk CV.none (.pointer (.mk CV.c (.fundamental .int)))

#guard compositePointerType flatHierarchy voidPtr constIntPtr false false ==
  some (.mk CV.none (.pointer (.mk CV.c (.fundamental .void))))
#guard compositePointerType flatHierarchy voidPtr constIntPtr true false == some constIntPtr

/- [expr.type]/3 example: the composite pointer type of `int **` and
`const int **` is ``pointer to const pointer to const int''; of `void *` and
`const int *` it is ``pointer to const void''. -/
#guard compositePointerType flatHierarchy intPtrPtr constIntPtrPtr false false ==
  some (.mk CV.none (.pointer (.mk CV.c (.pointer (.mk CV.c (.fundamental .int))))))
#guard compositePointerType flatHierarchy voidPtr constIntPtr false false ==
  some (.mk CV.none (.pointer (.mk CV.c (.fundamental .void))))

/-! ## Standard conversion sequences ([conv.general]/1) -/

/-- [conv.general]/1: a *standard conversion sequence* is a sequence of
standard conversions in the following order: zero or one lvalue-to-rvalue,
array-to-pointer or function-to-pointer conversion; zero or one promotion or
conversion; zero or one function pointer conversion; zero or one
qualification conversion. -/
structure StandardConversionSequence where
  /-- Lvalue-to-rvalue conversion applied. -/
  lvalue : Bool := false
  /-- Array-to-pointer or function-to-pointer conversion applied. -/
  arrayOrFunction : Bool := false
  /-- Integral or floating-point promotion, integral, floating-point,
  floating-integral, pointer, pointer-to-member or boolean conversion. -/
  promotionOrConversion : Option ConvKind := none
  /-- Function pointer conversion applied ([conv.fctptr]). -/
  functionPointer : Bool := false
  /-- Qualification conversion applied ([conv.qual]). -/
  qualification := false
  /-- At most one of the first set is applied. -/
  lvalue_xor_arrayOrFunction : !(lvalue && arrayOrFunction)

/-- The kinds of conversion of the second set of [conv.general]/1. -/
inductive ConvKind where
  | integralPromotion | floatingPointPromotion | integralConversion | floatingPointConversion
  | floatingIntegralConversion | pointerConversion | pointerToMemberConversion | booleanConversion

/-- [conv.general]/1: the empty standard conversion sequence. -/
def emptyConversionSequence : StandardConversionSequence where
  lvalue_xor_arrayOrFunction := by decide

/-! ## Context dependence ([expr.context]) -/

/-- [expr.context]/1: an *unevaluated operand* is not evaluated; a non-static
class member can be named in it and naming an object or function does not
require a definition; it is a full-expression. -/
structure UnevaluatedOperand where
  /-- The expression that is the operand. -/
  expr : Expr
  /-- An unevaluated operand is not evaluated: evaluation is the empty
  action, with no side effects and no result. -/
  eval : Bool := false
  /-- A non-static class member can be named in it. -/
  canNameNonStaticMember : Bool := true

/-- [expr.context]/2: a *discarded-value expression* is an expression that
only appears for its side effects. The array-to-pointer and
function-to-pointer conversions are not applied; the lvalue-to-rvalue
conversion is applied if and only if the expression is a glvalue of
volatile-qualified type and is one of the listed forms; the temporary
materialization conversion is applied if the (possibly converted) expression
is a prvalue of object type. -/
def appliesLvalueToRvalue (e : Expr) : Bool :=
  e.isGlvalue && (e.typeOf.map (fun t => t.cv.volatile)).getD false

/-- [expr.context]/2: the forms among which the lvalue-to-rvalue conversion
of a volatile glvalue is applied. -/
def isDiscardLvalueForm : Expr → Bool
  | Expr.op (.other "()") [e] => isDiscardLvalueForm e
  | Expr.atom _ _ _ => true
  | Expr.op (.other "[]") _ => true
  | Expr.op (.other ".") _ => true
  | Expr.op (.other "*") _ => true
  | Expr.op (.other ".*") _ => true
  | Expr.op (.other "?:") [_, a, b] => isDiscardLvalueForm a && isDiscardLvalueForm b
  | Expr.op (.other ",") [_, b] => isDiscardLvalueForm b
  | _ => false

/-- [expr.context]/2: the conversions applied to a discarded-value
expression, as the standard conversion sequence applied. -/
def discardedValueSequence (e : Expr) : StandardConversionSequence :=
  { lvalue := appliesLvalueToRvalue e && isDiscardLvalueForm e
    arrayOrFunction := false
    promotionOrConversion := none
    functionPointer := false
    qualification := false
    lvalue_xor_arrayOrFunction := by simp }

/-- [expr.context]/2: the temporary materialization conversion is applied if
the (possibly converted) expression is a prvalue of object type. -/
def discardedValueMaterializes (e : Expr) : Bool :=
  (e.typeOf.map (fun t => t.ty.isObjectType)).getD false && (e.isPrvalue || appliesLvalueToRvalue e)

/-! ## Standard conversions, general ([conv.general]) -/

/-- [conv.general]/2: the contexts in which expressions are implicitly
converted and their destination types. -/
inductive ConversionContext where
  /-- Operand of an operator; the destination type is dictated by the
  operator ([expr.compound]). -/
  | operand (destination : QualType)
  /-- Condition of an `if` or iteration statement; destination `bool`. -/
  | condition
  /-- Expression of a `switch` statement; destination integral. -/
  | switchCondition
  /-- Source expression of an initialization (including function arguments and
  `return`); destination is the type of the entity initialized. -/
  | initialization (destination : QualType)

/-- [conv.general]/2: the destination type of a context, where it is
determined by the context alone. -/
def ConversionContext.destination : ConversionContext → Option QualType
  | .operand t => some t
  | .condition => some (.mk CV.none (.fundamental .bool))
  | .switchCondition => none
  | .initialization t => some t

/-- [conv.general]/3: copy-initialization `T t = E` being well-formed, a
parameter of the unit ([dcl.init]). -/
abbrev CopyInitWellFormed := QualType → Expr → Bool

/-- [conv.general]/3: an expression `E` can be *implicitly converted* to a
type `T` if and only if the declaration `T t = E;` is well-formed, for some
invented temporary variable `t`. -/
def implicitlyConvertible (wf : CopyInitWellFormed) (T : QualType) (E : Expr) : Bool := wf T E

/-- [conv.general]/3: the defining property of implicit convertibility. -/
theorem implicitlyConvertible_iff (wf : CopyInitWellFormed) (T : QualType) (E : Expr) :
    implicitlyConvertible wf T E = true ↔ wf T E = true := Iff.rfl

/-- [conv.general]/4: an expression `E` is *contextually converted to `bool`*
and is well-formed in such a context if and only if `bool t(E);` is
well-formed, for some invented temporary variable `t` (direct-initialization,
a parameter [dcl.init]). -/
def contextuallyConvertedToBool (directInit : CopyInitWellFormed) (E : Expr) : Bool :=
  directInit (.mk CV.none (.fundamental .bool)) E

/-- The type `T` whose cv-qualified or reference-qualified version is a
conversion function's return type; `none` for other return types. -/
def referencedType (ret : QualType) : Option QualType :=
  match ret.ty with
  | .reference _ r => some (.mk CV.none r.ty)
  | _ => if ret.cv = CV.none || true then some (.mk CV.none ret.ty) else none

/-- [conv.general]/5: an expression `E` of class type `C` appearing in a
context requiring one of a set of types is *contextually implicitly converted*
to the unique type `T` allowed by the context among the cv `T` or reference
to cv `T` return types of `C`'s non-explicit conversion functions (given as
`conversions`: explicit flag and return type). -/
def contextualConversion (allowed : QualType → Bool) (conversions : List (Bool × QualType)) : Option QualType :=
  let candidates :=
    conversions.filterMap (fun (expl, ret) =>
      if expl then none
      else match referencedType ret with
        | some t => if allowed t then some t else none
        | none => none)
  if candidates.length = 1 then candidates[0]? else none

/-- [conv.general]/5: the candidate types of the contextual conversion. -/
def contextualCandidates (allowed : QualType → Bool) (conversions : List (Bool × QualType)) : List QualType :=
  conversions.filterMap (fun (expl, ret) =>
    if expl then none
    else match referencedType ret with
      | some t => if allowed t then some t else none
      | none => none)

/-- [conv.general]/5: the contextual conversion is determined when it
exists: there is exactly one such `T`. -/
theorem contextualConversion_unique (allowed : QualType → Bool) (conversions : List (Bool × QualType))
    (a b : QualType) (ha : contextualConversion allowed conversions = some a)
    (hb : contextualConversion allowed conversions = some b) : a = b := by
  have h : ∀ x, contextualConversion allowed conversions = some x →
      contextualCandidates allowed conversions = [x] := by
    intro x hx
    simp only [contextualConversion, contextualCandidates] at hx ⊢
    split at hx
    · rename_i hlen
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hlen
      rw [hy, List.getElem?_eq_some_iff] at hx
      simp only [List.length_singleton, Nat.zero_lt_succ, List.getElem_cons_zero, Option.some.injEq,
        true_and] at hx
      obtain ⟨_, hxy⟩ := hx
      rw [hy, hxy]
    · simp at hx
  have h1 := h a ha
  have h2 := h b hb
  rw [h1] at h2
  simp only [List.cons.injEq] at h2
  exact h2.1

/-- [conv.general]/6: the effect of any implicit conversion is that of the
corresponding declaration and initialization followed by use of the temporary
as the result; the result is an lvalue if `T` is an lvalue reference type or
an rvalue reference to function type, an xvalue if `T` is an rvalue reference
to object type, and a prvalue otherwise. -/
def conversionResultCategory (T : QualType) : ValueCategory :=
  match T.ty with
  | .reference .lvalue _ => .lvalue
  | .reference .rvalue r => if r.ty.isFunction then .lvalue else .xvalue
  | _ => .prvalue

/- [conv.general]/6 checks: the result category for lvalue references,
rvalue references to object type, rvalue references to function type and
non-reference types. -/
#guard conversionResultCategory (.mk CV.none (.reference .lvalue (.mk CV.none (.fundamental .int)))) == .lvalue
#guard conversionResultCategory (.mk CV.none (.reference .rvalue (.mk CV.none (.fundamental .int)))) == .xvalue
#guard conversionResultCategory (.mk CV.none (.reference .rvalue (.mk CV.none (.function (.mk CV.none (.fundamental .int)) [] false CV.none none false)))) == .lvalue
#guard conversionResultCategory (.mk CV.none (.fundamental .int)) == .prvalue

/-- [conv.general]/6: the expression `E` is used as a glvalue if and only if
the initialization uses it as a glvalue. -/
def usesAsGlvalue (initUsesGlvalue : Bool) (E : Expr) : Bool := E.isGlvalue && initUsesGlvalue

/-- [conv.general]/7: an *implicit conversion sequence* consists of a standard
conversion sequence followed by a user-defined conversion followed by another
standard conversion sequence. -/
structure ImplicitConversionSequence where
  /-- First standard conversion sequence. -/
  first : StandardConversionSequence
  /-- The user-defined conversion (a conversion function or converting
  constructor), identified by its name; `none` when the sequence is purely
  standard. -/
  userDefined : Option String
  /-- Second standard conversion sequence. -/
  second : StandardConversionSequence

/-- [conv.general]/8: in some contexts certain conversions are suppressed:
the lvalue-to-rvalue conversion is not applied to the operand of unary `&`
([expr.unary.op]). -/
def lvalueToRvalueApplied (op : Operator) : Bool :=
  op != .other "&"

/- [conv.general]/8: the operand of `&` keeps its glvalue category. -/
theorem addr_operand_keepsGlvalue (n : String) (ty : QualType) :
    (Expr.atom n ty .lvalue).isGlvalue = true ∧ lvalueToRvalueApplied (.other "&") = false := by
  simp [Expr.isGlvalue, Expr.category, ValueCategory.isGlvalue, lvalueToRvalueApplied]

end CppStd.Expressions.Part01
