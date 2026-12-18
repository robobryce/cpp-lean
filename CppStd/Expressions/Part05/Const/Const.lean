import CppStd.Expressions.Part05.Const.Core

/-!
# [expr.const.const] Constant expressions
-/

namespace CppStd.Expressions.Part05

/-! ## Consteval-only values and immediate objects ([expr.const.const]/1–3) -/

/-- What a pointer designates. -/
inductive PtrTarget where
  /-- An immediate function. -/
  | immediateFunction
  /-- An immediate object, or one past its end. -/
  | immediateObject
  /-- Something else. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- The kind of a value ([basic.fundamental]), for the definition of a
consteval-only value. -/
inductive ValueKind where
  /-- A reflection value (`std::meta::info`); `isNull` tells whether it is
  the null reflection value. -/
  | reflection (isNull : Bool)
  /-- A pointer or pointer-to-member; `target` tells what it designates. -/
  | pointerOrMember (target : PtrTarget)
  /-- Any other value. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.const]/1: a consteval-only value is a reflection value that
is not the null reflection value, or a pointer or pointer-to-member that
points to an immediate function or to or past the end of an immediate
object. -/
def ValueKind.isConstevalOnly : ValueKind → Bool
  | .reflection isNull => !isNull
  | .pointerOrMember .immediateFunction => true
  | .pointerOrMember .immediateObject => true
  | .pointerOrMember .other => false
  | .other => false

/-- A null reflection value is not consteval-only. -/
example : (ValueKind.reflection true).isConstevalOnly = false := by decide
/-- `^^int` is. -/
example : (ValueKind.reflection false).isConstevalOnly = true := by decide
/-- A pointer to an immediate function is. -/
example : (ValueKind.pointerOrMember .immediateFunction).isConstevalOnly = true := by decide

/-- [expr.const.const]/2: an object is an immediate object if its complete
object has a constituent value that is consteval-only, or a constituent
reference that refers to an immediate object or immediate function. -/
inductive ImmediateObject where
  /-- The complete object has a constituent value that is consteval-only. -/
  | constevalOnlyConstituent (v : ValueKind) : v.isConstevalOnly = true → ImmediateObject
  /-- The complete object has a constituent reference to an immediate object
  or immediate function. -/
  | constituentReference (t : PtrTarget) : ImmediateObject

/-- [expr.const.const]/3: every immediate object shall be the object
associated with a constexpr variable (or a subobject thereof), a template
parameter object (or a subobject thereof), or an object whose lifetime begins
and ends during the evaluation of a core constant expression. -/
inductive ImmediateObjectKind where
  /-- The object associated with a constexpr variable or a subobject thereof. -/
  | constexprVariable
  /-- A template parameter object ([temp.param]) or a subobject thereof. -/
  | templateParameterObject
  /-- An object whose lifetime begins and ends during the evaluation of a
  core constant expression. -/
  | lifetimeWithinCoreConstant
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.const]/3: the requirement that an immediate object has one
of the three allowed kinds; violation is ill-formed. -/
def immediateObjectRequirement (_o : ImmediateObject) (kind : Option ImmediateObjectKind) :
    Requirement := ⟨kind.isSome = true, .illFormed⟩

/-- [expr.const.const]/3 example: `auto a = plus1;` is an error (an immediate
object not associated with a constexpr variable), `constexpr auto b =
plus1;` is fine, and `auto c = C<plus1()>();` is fine (template parameter
object). -/
def examplePlus1 (isConstexprVariable : Bool) (isTemplateParameterObject : Bool) (lifetimeWithin : Bool) :
    Option ImmediateObjectKind :=
  if isConstexprVariable then some .constexprVariable
  else if isTemplateParameterObject then some .templateParameterObject
  else if lifetimeWithin then some .lifetimeWithinCoreConstant
  else none

/-- The immediate object wrapping `plus1` (a pointer to an immediate function). -/
def immediatePlus1 : ImmediateObject := .constevalOnlyConstituent (.pointerOrMember .immediateFunction) (by decide)

/-- `auto a = plus1;` is ill-formed. -/
example : ¬(immediateObjectRequirement immediatePlus1
    (examplePlus1 false false false)).holds := by
  unfold immediateObjectRequirement examplePlus1
  decide
/-- `constexpr auto b = plus1;` is fine. -/
example : (immediateObjectRequirement immediatePlus1
    (examplePlus1 true false false)).holds := by
  unfold immediateObjectRequirement examplePlus1
  decide
/-- `auto c = C<plus1()>();` is fine. -/
example : (immediateObjectRequirement immediatePlus1
    (examplePlus1 false true false)).holds := by
  unfold immediateObjectRequirement examplePlus1
  decide
/-- `auto d = ^^int;` is an error, `auto e = C<^^char>();` is fine. -/
example : (examplePlus1 false false false).isNone = true := by decide

/-- [expr.const.const]/3: each expression `E` that odr-uses a variable that
declares or refers to an immediate object shall be in an immediate function
context; a diagnostic is required only if the innermost declaration that
contains `E` or the defining declaration of the variable is reachable from
the other. -/
def odrUseRequirement (inImmediateFunctionContext : Bool) (reachable : Bool) : Requirement :=
  ⟨inImmediateFunctionContext, if reachable then .illFormed else .illFormedNDR⟩

/-- [expr.const.const]/3: violating the rule in a reachable context requires
a diagnostic; otherwise no diagnostic is required. -/
example : (odrUseRequirement false true).onViolation = .illFormed := by decide
example : (odrUseRequirement false false).onViolation = .illFormedNDR := by decide

/-! ## Constant expressions ([expr.const.const]/4–6) -/

/-- The result object of a prvalue, with its constituent values. -/
structure ResultObject where
  /-- For a glvalue, whether it refers to or points to an unspecified object
  ([expr.const.const]/5 note); for a prvalue, whether some constituent value
  is a pointer to an unspecified object. -/
  refersToUnspecified : Bool
  /-- Whether some constituent value is an invalid pointer value
  ([basic.compound]). -/
  hasInvalidPointer : Bool
  /-- Whether some constituent value is indeterminate or erroneous
  ([basic.indet]). -/
  hasIndeterminate : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.const]/4: a core constant expression is a constant expression
unless it is a prvalue whose result object has a constituent value that is an
invalid pointer value or is indeterminate or erroneous; and, per the note in
[expr.const.const]/5, a glvalue that refers to or points to an unspecified
object is not a constant expression. -/
def isConstantExprOf (isPrvalue : Bool) (result : ResultObject) (isCore : Bool) : Bool :=
  isCore && !result.refersToUnspecified &&
    (!isPrvalue || !(result.hasInvalidPointer || result.hasIndeterminate))

/-- A glvalue core constant expression referring to a specified object is a
constant expression. -/
example : isConstantExprOf false ⟨false, true, true⟩ true = true := by decide
/-- A glvalue referring to an unspecified object is not. -/
example : isConstantExprOf false ⟨true, false, false⟩ true = false := by decide
/-- A prvalue with an invalid pointer constituent is not. -/
example : isConstantExprOf true ⟨false, true, false⟩ true = false := by decide
/-- A prvalue with an indeterminate constituent is not. -/
example : isConstantExprOf true ⟨false, false, true⟩ true = false := by decide
/-- A prvalue with good constituents is. -/
example : isConstantExprOf true ⟨false, false, false⟩ true = true := by decide
/-- Not a core constant expression implies not a constant expression. -/
example : isConstantExprOf false ⟨false, false, false⟩ false = false := by decide

/-- [expr.const.const]/5: a constant expression is an immediate constant
expression if it is a glvalue that refers to an immediate object or immediate
function, or a prvalue whose result object (if any) is an immediate object. -/
def isImmediateConstantExpr (isGlvalue : Bool) (refersToImmediate : Bool) (isPrvalue : Bool)
    (resultIsImmediate : Bool) : Bool :=
  isGlvalue && refersToImmediate || isPrvalue && resultIsImmediate

/-- [expr.const.const]/5 note: a glvalue core constant expression that refers
to or points to an unspecified object is not a constant expression, and so
not an immediate constant expression either. -/
theorem immediateConstant_not_unspecified : isConstantExprOf false ⟨true, false, false⟩ true = false := by
  decide

/-- [expr.const.const]/5 example: `constexpr auto e = g();` has a
consteval-only value (an immediate constant expression). -/
example : isImmediateConstantExpr false false true true = true := by decide
/-- A glvalue referring to an immediate function is an immediate constant
expression. -/
example : isImmediateConstantExpr true true false false = true := by decide
/-- An ordinary prvalue is not. -/
example : isImmediateConstantExpr false false true false = false := by decide

/-- [expr.const.const]/6: an integral constant expression is an expression
of integral or unscoped enumeration type, implicitly converted to a prvalue,
where the converted expression is a core constant expression. -/
def isIntegralConstantExpr (isIntegralOrUnscopedEnum : Bool) (convertedToPrvalue : Bool)
    (isCore : Bool) : Bool :=
  isIntegralOrUnscopedEnum && convertedToPrvalue && isCore

/-- `constexpr int n = 5;` used as an array bound is an integral constant
expression. -/
example : isIntegralConstantExpr true true true = true := by decide
/-- A floating-point expression is not. -/
example : isIntegralConstantExpr false true true = false := by decide

/-- [expr.const.const]/7: if an expression of literal class type is used where
an integral constant expression is required, it is contextually implicitly
converted to an integral or unscoped enumeration type and the selected
conversion function shall be `constexpr`; if several conversion functions
are candidates the conversion is ambiguous and the program is ill-formed. -/
def literalClassConversion (candidates : List (QualType × Bool)) : Requirement :=
  ⟨((candidates.filter fun c => c.1.ty.isIntegral || c.1.ty.isEnum).length == 1 &&
    (candidates.all fun c => c.2)) = true, .illFormed⟩

/-- [expr.const.const]/7 example: `struct A` with `constexpr operator int()`
and `constexpr operator long()` — `alignas(a)` and `int n : a` are errors:
ambiguous conversion. -/
def exampleAmbig : List (QualType × Bool) :=
  [(.mk {} (.fundamental .int), true), (.mk {} (.fundamental .long), true)]

/-- Both conversion functions are `constexpr`, but there are two integral
candidates: the conversion is ambiguous. -/
example : ¬(literalClassConversion exampleAmbig).holds := by
  unfold literalClassConversion exampleAmbig
  decide

/-- A class with a single `constexpr operator int` converts fine. -/
example : (literalClassConversion [(.mk {} (.fundamental .int), true)]).holds := by
  unfold literalClassConversion
  decide

/-- A single non-`constexpr` conversion function is ill-formed. -/
example : ¬(literalClassConversion [(.mk {} (.fundamental .int), false)]).holds := by
  unfold literalClassConversion
  decide

/-! ## Converted constant expressions ([expr.const.const]/8–9) -/

/-- The conversions an implicit conversion sequence of a converted constant
expression may contain ([expr.const.const]/8). -/
inductive AllowedConv where
  /-- User-defined conversions. -/
  | userDefined
  /-- Lvalue-to-rvalue conversions ([conv.lval]). -/
  | lvalueToRvalue
  /-- Array-to-pointer conversions ([conv.array]). -/
  | arrayToPointer
  /-- Function-to-pointer conversions ([conv.func]). -/
  | functionToPointer
  /-- Qualification conversions ([conv.qual]). -/
  | qualification
  /-- Integral promotions ([conv.prom]). -/
  | integralPromotion
  /-- Integral conversions ([conv.integral]) other than narrowing
  conversions. -/
  | integralConversion (narrowing : Bool)
  /-- Floating-point promotions ([conv.fpprom]). -/
  | fpPromotion
  /-- Floating-point conversions ([conv.double]) where the source value can
  be represented exactly in the destination type. -/
  | fpConversion (exact : Bool)
  /-- Null pointer conversions from `std::nullptr_t` ([conv.ptr]). -/
  | nullPointer
  /-- Null member pointer conversions from `std::nullptr_t` ([conv.mem]). -/
  | nullMemberPointer
  /-- Function pointer conversions ([conv.fctptr]). -/
  | functionPointer
  /-- Some other conversion, which is not allowed. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [expr.const.const]/8: whether a conversion is allowed. -/
def AllowedConv.allowed : AllowedConv → Bool
  | .integralConversion n => !n
  | .fpConversion e => e
  | .other => false
  | _ => true

/-- A narrowing integral conversion is not allowed. -/
example : (AllowedConv.integralConversion true).allowed = false := by decide
/-- A non-narrowing one is. -/
example : (AllowedConv.integralConversion false).allowed = true := by decide
/-- A floating-point conversion that cannot represent the value exactly is
not allowed. -/
example : (AllowedConv.fpConversion false).allowed = false := by decide
/-- `0.5` cannot be represented exactly as `int`. -/
example : (AllowedConv.fpConversion false).allowed = false := by decide

/-- [expr.const.const]/8: a converted constant expression of type `T` is an
expression implicitly converted to `T` where the converted expression is a
constant expression, the conversion sequence contains only the allowed
conversions, and the reference binding (if any) binds directly. -/
def isConvertedConstantExpr (convs : List AllowedConv) (isConstant : Bool)
    (bindsDirectly : Bool) : Bool :=
  isConstant && convs.all AllowedConv.allowed && bindsDirectly

/-- `int` to `long` (integral conversion, non-narrowing) in a `new` expression. -/
example : isConvertedConstantExpr [.integralPromotion, .integralConversion false] true true = true := by
  decide
/-- A narrowing conversion is not. -/
example : isConvertedConstantExpr [.integralConversion true] true true = false := by decide
/-- A reference binding that does not bind directly is not. -/
example : isConvertedConstantExpr [(.userDefined)] true false = false := by decide

/-- [expr.const.const]/9: a contextually converted constant expression of
type `bool` is an expression contextually converted to `bool` where the
converted expression is a constant expression and the conversion sequence
contains only the conversions above. -/
def isContextuallyConvertedBool (convs : List AllowedConv) (isConstant : Bool) : Bool :=
  isConstant && convs.all AllowedConv.allowed

/-- A `constexpr operator bool()` makes a class type contextually convertible
in a constant expression. -/
example : isContextuallyConvertedBool [.userDefined] true = true := by decide
example : isContextuallyConvertedBool [.other] true = false := by decide

end CppStd.Expressions.Part05
