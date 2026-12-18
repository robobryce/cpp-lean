import CppStd.Expressions.Part05.Common

/-!
# [expr.cond] Conditional operator
-/

namespace CppStd.Expressions.Part05

/-! ## Evaluation -/

variable {σ tag : Type}

/-- [expr.cond]/1: `E1 ? E2 : E3` evaluates `E1` (contextually converted to
`bool`); if it is `true` the result is the value of `E2`, otherwise that of
`E3`. Only one of `E2` and `E3` is evaluated. -/
def condEval (e₂ e₃ : Eval σ tag α) : Bool → Eval σ tag α
  | true => e₂
  | false => e₃

/-- [expr.cond]/1: only the second expression is evaluated when the
condition is `true`: the trace of the conditional is the trace of `E2`. -/
theorem condEval_true (e₂ e₃ : Eval σ tag α) (s : σ) :
    condEval e₂ e₃ true s = e₂ s := rfl

/-- [expr.cond]/1: only the third expression is evaluated when the condition
is `false`. -/
theorem condEval_false (e₂ e₃ : Eval σ tag α) (s : σ) :
    condEval e₂ e₃ false s = e₃ s := rfl

/-- [expr.cond]/1: the first expression is sequenced before the second or
third expression: evaluating `E1` (as a `Bool`) and then the conditional, the
trace is that of `E1` followed by that of the selected operand, evaluated in
the state left by `E1`. -/
theorem cond_sequenced (e₁ : Eval σ tag Bool) (e₂ e₃ : Eval σ tag α) (s : σ) :
    ((Eval.bind e₁ (condEval e₂ e₃)) s).1.2 =
      (e₁ s).1.2 ++ (condEval e₂ e₃ (e₁ s).1.1 (e₁ s).2).1.2 := by
  simp [Eval.bind, condEval]

/-- [expr.cond]/1: conditional expressions group right-to-left, so
`a ? b : c ? d : e` is `a ? b : (c ? d : e)`: the value is `b` if `a`, else
`d` or `e` according to `c`. -/
theorem cond_nested_right (a c : Bool) (b d e : α) (s : σ) :
    Eval.value (tag := Unit)
      (condEval (Eval.pure (tag := Unit) b)
        (condEval (Eval.pure (tag := Unit) d) (Eval.pure (tag := Unit) e) c) a) s =
      if a then b else if c then d else e := by
  cases a <;> cases c <;> simp [condEval, Eval.pure, Eval.value]

/-! ## Result type and value category -/

/-- The outcome of applying [expr.cond]/2–7 to operands `E2` and `E3`. -/
inductive CondOutcome where
  /-- [expr.cond]/2 first bullet: exactly one operand is a (possibly
  parenthesized) throw-expression; the result has the type and value category
  of the other operand and is a bit-field if that operand is. -/
  | throwOther (other : TypedExpr)
  /-- [expr.cond]/2 second bullet: both operands have type `void`; the result
  is a `void` prvalue. -/
  | voidVoid
  /-- [expr.cond]/5: both operands are glvalues of the same value category
  and type; the result has that type and category, and is a bit-field if
  either operand is. -/
  | sameGlvalue (ty : QualType) (cat : ValueCategory) (bitfield : Bool)
  /-- [expr.cond]/7: the result is a prvalue of the given (common) type. -/
  | prvalue (ty : QualType)
  deriving Inhabited

/-- [expr.cond]/2: whether [expr.cond]/2 applies: either the second or the
third operand has type `void`. -/
def condHasVoid (E2 E3 : TypedExpr) : Bool := E2.isVoid || E3.isVoid

/-- [expr.cond]/2: whether an operand is a (possibly parenthesized)
throw-expression; a parameter of this subclause ([expr.throw]). -/
structure ThrowParams where
  /-- Whether the expression is a throw-expression. -/
  isThrow : TypedExpr → Bool

/-- [expr.cond]/2: if either operand has type `void`, exactly one of the
following holds: one operand is a throw-expression (and not both), or both
have type `void`. -/
def condVoidRequirement (T : ThrowParams) (E2 E3 : TypedExpr) : Requirement :=
  ⟨condHasVoid E2 E3 →
    ((T.isThrow E2 != T.isThrow E3) || (E2.isVoid && E3.isVoid)), .illFormed⟩

/-- [expr.cond]/2: the outcome when one operand has type `void`. -/
def condVoidOutcome (T : ThrowParams) (E2 E3 : TypedExpr) : Option CondOutcome :=
  if T.isThrow E2 && !T.isThrow E3 then some (.throwOther E3)
  else if T.isThrow E3 && !T.isThrow E2 then some (.throwOther E2)
  else if E2.isVoid && E3.isVoid then some .voidVoid
  else none

/-- [expr.cond]/3: if both operands are glvalue bit-fields of the same value
category and types `cv1 T`, `cv2 T`, they are considered to have type
`cv T` where `cv` is the union of `cv1` and `cv2`. -/
def condUnifyBitfields (E2 E3 : TypedExpr) : TypedExpr × TypedExpr :=
  if E2.bitfield && E3.bitfield && E2.isGlvalue && E3.isGlvalue &&
      E2.sameValueCategory E3 && E2.unqualified == E3.unqualified then
    (⟨.mk (E2.cv.union E3.cv) E2.ty.ty, E2.cat, E2.bitfield⟩,
     ⟨.mk (E2.cv.union E3.cv) E3.ty.ty, E3.cat, E3.bitfield⟩)
  else (E2, E3)

/-- [expr.cond]/4: whether [expr.cond]/4 applies: the operands have different
types and either has (possibly cv-qualified) class type, or both are glvalues
of the same value category and the same type except for cv-qualification. -/
def condIcsApplies (E2 E3 : TypedExpr) : Bool :=
  (E2.ty != E3.ty && (E2.isClassType || E3.isClassType)) ||
    (E2.isGlvalue && E3.isGlvalue && E2.sameValueCategory E3 && E2.unqualified == E3.unqualified)

variable (P : ConvParams) (H : ClassHierarchy) (T : ThrowParams)

/-- [expr.cond]/4: the outcome of the implicit-conversion-sequence attempt:
`ill-formed` if both sequences can be formed (or one formed is the ambiguous
conversion sequence), `unchanged` if none can be formed, otherwise the
operand to convert (the second or the third). -/
inductive CondIcsOutcome where
  /-- Both sequences can be formed, or one is ambiguous: ill-formed. -/
  | illFormed
  /-- No conversion sequence can be formed: operands are left unchanged. -/
  | unchanged
  /-- Exactly one sequence can be formed; it is applied to the second
  operand (the conversion to the target type determined for `E3`). -/
  | convertSecond
  /-- Exactly one sequence can be formed; it is applied to the third operand. -/
  | convertThird
  deriving Repr, DecidableEq, Inhabited

/-- [expr.cond]/4: the implicit conversion sequence from `E1` to the target
type determined for `E2`: `none` if it cannot be formed, `ambiguous` for the
ambiguous conversion sequence, `unique` otherwise. -/
def condTarget' (P : ConvParams) (H : ClassHierarchy) (E1 E2 : TypedExpr) : Option QualType :=
  (P.condTarget E1 E2).orElse fun _ => P.condTargetClass H E1 E2

/-- [expr.cond]/4: the implicit conversion sequence from `E1` to the target
type determined for `E2`: `none` if no target type exists or it cannot be
formed, `ambiguous` for the ambiguous conversion sequence, `unique`
otherwise. -/
def condIcs (P : ConvParams) (H : ClassHierarchy) (E1 E2 : TypedExpr) : ICSResult :=
  match condTarget' P H E1 E2 with
  | some t => P.ics E1 t
  | none => .none

/-- [expr.cond]/4: the result of the conversion attempt, from the two
conversion sequences. -/
def condIcsOutcomeOf (s23 s32 : ICSResult) : CondIcsOutcome :=
  match s23, s32 with
  | .none, .none => .unchanged
  | .unique, .none => .convertSecond
  | .none, .unique => .convertThird
  | _, _ => .illFormed

/-- [expr.cond]/4: the conversion attempt for operands `E2`, `E3`. -/
def condIcsAttempt (P : ConvParams) (H : ClassHierarchy) (E2 E3 : TypedExpr) : CondIcsOutcome :=
  condIcsOutcomeOf (condIcs P H E2 E3) (condIcs P H E3 E2)

/-- [expr.cond]/4: both operands form an implicit conversion sequence to each
other's target type: ill-formed. -/
example : condIcsOutcomeOf .unique .unique = .illFormed := rfl
/-- [expr.cond]/4: an ambiguous conversion sequence is like a formed one. -/
example : condIcsOutcomeOf .ambiguous .none = .illFormed := rfl
/-- [expr.cond]/4: no sequence can be formed: operands unchanged. -/
example : condIcsOutcomeOf .none .none = .unchanged := rfl
/-- [expr.cond]/4: exactly one sequence can be formed: it is applied. -/
example : condIcsOutcomeOf .unique .none = .convertSecond := rfl
example : condIcsOutcomeOf .none .unique = .convertThird := rfl

/-- [expr.cond]/5: whether the operands are glvalues of the same value
category and the same type. -/
def condSameGlvalue (E2 E3 : TypedExpr) : Bool :=
  E2.isGlvalue && E3.isGlvalue && E2.sameValueCategory E3 && E2.ty == E3.ty

/-- [expr.cond]/6: whether overload resolution is used: the operands do not
have the same type and either has (possibly cv-qualified) class type. -/
def condOverloadApplies (E2 E3 : TypedExpr) : Bool :=
  !(E2.ty == E3.ty) && (E2.isClassType || E3.isClassType)

/-- [expr.const]/7: the kind of the second and third operands after the
array-to-pointer and function-to-pointer conversions. -/
inductive CondOperands where
  /-- Same type; the result is of that type, copy-initialized from the
  selected operand. -/
  | sameType (ty : QualType)
  /-- Arithmetic or enumeration type; the usual arithmetic conversions give
  the common type. -/
  | arithmetic
  /-- One or both have pointer type; the composite pointer type is the
  result. -/
  | pointer
  /-- One or both have pointer-to-member type; the composite pointer type is
  the result. -/
  | memberPointer
  /-- Both are `std::nullptr_t`, or one is and the other is a null pointer
  constant; the result is `std::nullptr_t`. -/
  | nullptr
  /-- None of the above holds: ill-formed. -/
  | none
  deriving Inhabited

/-- [expr.cond]/7: classify the converted operands. -/
def condClassify (P : ConvParams) (E2 E3 : TypedExpr) : CondOperands :=
  if E2.ty == E3.ty then .sameType E2.ty
  else if P.isArithmeticOrUnscopedEnum E2.ty && P.isArithmeticOrUnscopedEnum E3.ty then .arithmetic
  else if E2.ty.ty.isPointer || E3.ty.ty.isPointer then .pointer
  else if E2.ty.ty.isMemberPointer || E3.ty.ty.isMemberPointer then .memberPointer
  else if isNullptrT E2 && isNullptrT E3 then .nullptr
  else .none
where
  /-- Whether an operand has type `std::nullptr_t` ([basic.fundamental]). -/
  isNullptrT (e : TypedExpr) : Bool :=
    match e.ty.ty with
    | .fundamental .nullptrT => true
    | _ => false

/-- [expr.cond]/7: the result type after the final conversions, `none` when
none of the required cases holds. -/
def condFinalType (P : ConvParams) (E2 E3 : TypedExpr) : Option QualType :=
  match condClassify P E2 E3 with
  | .sameType ty => some ty
  | .arithmetic => P.uac E2.ty E3.ty
  | .pointer => P.compositePtrType E2.ty E3.ty
  | .memberPointer => P.compositePtrType E2.ty E3.ty
  | .nullptr => some E2.ty
  | .none => none

/-- [expr.cond]/5–7 once no operand is converted. -/
def condNoConversion (P : ConvParams) (E2 E3 : TypedExpr) : Option CondOutcome :=
  if condSameGlvalue E2 E3 then some (.sameGlvalue E2.ty E2.cat (E2.bitfield || E3.bitfield))
  else
    let (F2, F3) := (P.arrayFuncConvert E2, P.arrayFuncConvert E3)
    match P.overloadBinary "?:" F2 F3 with
    | some (t2, t3) =>
        if condOverloadApplies F2 F3 then condFinalType P ⟨t2, .prvalue, false⟩ ⟨t3, .prvalue, false⟩ |>.map .prvalue
        else condFinalType P F2 F3 |>.map .prvalue
    | none => if condOverloadApplies F2 F3 then none else condFinalType P F2 F3 |>.map .prvalue

/-- [expr.cond]/2–7: the outcome of the conditional operator for the
operand expressions `E2` and `E3` (the value of the condition only selects
which operand is evaluated). The parameter `applyICS` applies a formed
implicit conversion sequence to an operand ([over.best.ics]). -/
def condOutcome (P : ConvParams) (H : ClassHierarchy) (T : ThrowParams)
    (applyICS : TypedExpr → QualType → TypedExpr) (E2 E3 : TypedExpr) : Option CondOutcome :=
  if condHasVoid E2 E3 then
    condVoidOutcome T E2 E3
  else
    let (E2', E3') := condUnifyBitfields E2 E3
    if condIcsApplies E2' E3' then
      match condIcsAttempt P H E2' E3' with
      | .illFormed => none
      | .unchanged => condNoConversion P E2' E3'
      | .convertSecond =>
        condNoConversion P (applyICS E2' (Option.getD (condTarget' P H E2' E3') E3'.ty)) E3'
      | .convertThird =>
        condNoConversion P E2' (applyICS E3' (Option.getD (condTarget' P H E3' E2') E2'.ty))
    else condNoConversion P E2' E3'

/-- [expr.cond]/4, [expr.cond]/6: the program is ill-formed if both implicit
conversion sequences can be formed (or one is ambiguous), or if overload
resolution fails for operands of different types with a class type involved. -/
def condWellFormedRequirement (P : ConvParams) (H : ClassHierarchy) (T : ThrowParams)
    (E2 E3 : TypedExpr) : Requirement :=
  ⟨condOutcome P H T (fun e _ => e) E2 E3 ≠ none, .illFormed⟩

/-! ## Checks -/

open Grammar

/-- [expr.cond]/1: conditional expressions group right-to-left. -/
example : groupsRightToLeft rules (rules.find? "conditional-expression").get! = true := by rfl

/-- [expr.cond]/2: `true ? x : throw` has the type and category of `x`. -/
example : condVoidOutcome ⟨fun _ => false⟩ (.prvalue (.fundamental .void)) (TypedExpr.lvalue (.fundamental .int)) =
    none := by rfl
example : condVoidOutcome ⟨fun e => e.isVoid⟩ (.prvalue (.fundamental .void)) (TypedExpr.lvalue (.fundamental .int)) =
    some (.throwOther (TypedExpr.lvalue (.fundamental .int))) := by rfl
/-- [expr.cond]/2 second bullet: two `void` operands give a `void` prvalue. -/
example : condVoidOutcome ⟨fun _ => false⟩ (.prvalue (.fundamental .void)) (.prvalue (.fundamental .void)) =
    some .voidVoid := by rfl

/-- [expr.cond]/3: two lvalue bit-fields `const int` and `volatile int` are
considered to have type `const volatile int`. -/
example : (condUnifyBitfields ⟨.mk CV.c (.fundamental .int), .lvalue, true⟩
      ⟨.mk CV.v (.fundamental .int), .lvalue, true⟩).1.ty =
    .mk (CV.c.union CV.v) (.fundamental .int) := rfl
/-- [expr.cond]/3: prvalue bit-fields are not unified. -/
example : (condUnifyBitfields ⟨.mk CV.c (.fundamental .int), .prvalue, true⟩
      ⟨.mk CV.v (.fundamental .int), .prvalue, true⟩).1.ty =
    .mk CV.c (.fundamental .int) := rfl

end CppStd.Expressions.Part05
