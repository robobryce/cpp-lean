import CppStd.Expressions.Part04.Common

/-!
# Explicit type conversion (cast notation) ([expr.cast])
-/

namespace CppStd.Expressions.Part04

variable (P : ExprParams)

/-- [expr.cast]/1: the result of the expression `(T) cast-expression` is of
type `T`; an lvalue if `T` is an lvalue reference type or an rvalue reference
to function type, an xvalue if `T` is an rvalue reference to object type, and
a prvalue otherwise. -/
def castResultCategory (T : QualType) : ValueCategory :=
  match T.ty with
  | .reference RefKind.lvalue _ => .lvalue
  | .reference RefKind.rvalue (.mk _ (.function _ _ _ _ _ _)) => .lvalue
  | .reference RefKind.rvalue _ => .xvalue
  | _ => .prvalue

def castResult (T : QualType) : TypedExpr := ⟨T, castResultCategory T⟩

theorem castResult_type (T : QualType) : (castResult T).ty = T := rfl

theorem castResult_lvalueRef (r : QualType) :
    castResultCategory (.mk {} (.reference RefKind.lvalue r)) = .lvalue := rfl

theorem castResult_rvalueRefToFunction (f : QualType) (hf : f.ty.isFunction = true) :
    castResultCategory (.mk {} (.reference RefKind.rvalue f)) = .lvalue := by
  cases f with
  | mk cv t => cases t with
    | function _ _ _ _ _ _ => rfl
    | _ => simp [QualType.ty, CppType.isFunction] at hf

theorem castResult_rvalueRefToObject (T : QualType) (h : T.ty.isFunction = false) :
    castResultCategory (.mk {} (.reference RefKind.rvalue T)) = .xvalue := by
  cases T with
  | mk cv t => cases t with
    | function _ _ _ _ _ _ => simp [QualType.ty, CppType.isFunction] at h
    | _ => rfl

theorem castResult_nonReference (T : QualType) (h : ¬ T.ty.isReference) :
    castResultCategory T = .prvalue := by
  rcases T with ⟨cv, t⟩
  cases t with
  | reference _ _ => simp [QualType.ty, CppType.isReference] at h
  | _ => rfl

/-- [expr.cast]/2: an explicit type conversion can be expressed using
functional notation, a type conversion operator (`dynamic_cast`, `static_cast`,
`reinterpret_cast`, `const_cast`), or the cast notation. -/
inductive ExplicitConversionNotation where
  /-- Functional notation (`T(expr)`). -/
  | functional
  /-- A named conversion operator. -/
  | dynamicCast | staticCast | reinterpretCast | constCast
  /-- The cast notation `(T) expr`. -/
  | castNotation
  deriving DecidableEq, Repr

/-- [expr.cast]/3: any type conversion not mentioned below and not explicitly
defined by the user is ill-formed. -/
inductive CastInterpretation where
  /-- A `const_cast`. -/
  | constCast
  /-- A `static_cast`. -/
  | staticCast
  /-- A `static_cast` followed by a `const_cast`. -/
  | staticThenConst
  /-- A `reinterpret_cast`. -/
  | reinterpretCast
  /-- A `reinterpret_cast` followed by a `const_cast`. -/
  | reinterpretThenConst
  /-- A conversion explicitly defined by the user ([class.conv]). -/
  | userDefined
  /-- No valid interpretation: ill-formed. -/
  | illFormed
  deriving DecidableEq, Repr

/-- [expr.cast]/4: the list of conversions that can be performed using the
cast notation; if a conversion can be interpreted in more than one way, the
interpretation that appears first in the list is used, even if a cast
resulting from that interpretation is ill-formed. -/
def CastInterpretation.order : List CastInterpretation :=
  [.constCast, .staticCast, .staticThenConst, .reinterpretCast, .reinterpretThenConst]

/-- [expr.cast]/4: the first applicable interpretation in the list. -/
def CastInterpretation.select (applicable : CastInterpretation → Bool) : CastInterpretation :=
  match CastInterpretation.order.filter applicable with
  | i :: _ => i
  | [] => .illFormed

theorem select_constCast_first (applicable : CastInterpretation → Bool)
    (h : applicable .constCast = true) : CastInterpretation.select applicable = .constCast := by
  simp [CastInterpretation.select, CastInterpretation.order, h]

/-- [expr.cast]/4: if a `static_cast` followed by a `const_cast` is used and
the conversion can be interpreted in more than one way as such, the conversion
is ill-formed. -/
def staticThenConstAmbiguous (ways : Nat) : Prop := ways ≤ 1

/-- [expr.cast]/4: in performing a `static_cast` in the listed situations the
conversion is valid even if the base class is inaccessible. -/
inductive InaccessibleBaseConversion where
  /-- A pointer to an object of derived class type (or an lvalue or rvalue of
  derived class type) may be explicitly converted to a pointer (or reference)
  to an unambiguous base class type. -/
  | derivedToBase
  /-- A pointer to member of derived class type may be explicitly converted to
  a pointer to member of an unambiguous non-virtual base class type. -/
  | memberPointerToBase
  /-- A pointer to an object of an unambiguous non-virtual base class type, a
  glvalue of such a class type, or a pointer to member of such a base class
  type may be explicitly converted to a pointer, a reference, or a pointer to
  member of a derived class type. -/
  | baseToDerived
  deriving DecidableEq, Repr

/-- [expr.cast]/4: a candidate interpretation of a cast: whether it is
applicable to the operand/destination pair, and whether the base class is
accessible. The cast notation accepts the three `InaccessibleBaseConversion`
cases regardless of accessibility. -/
structure CastCandidate where
  /-- The interpretation. -/
  interpretation : CastInterpretation
  /-- Whether the types are convertible under this interpretation. -/
  convertible : Bool
  /-- Whether the base class involved is accessible (for `static_cast`
  derived/base conversions). -/
  baseAccessible : Bool
  /-- Which of the inaccessible-base conversions this is, if any. -/
  inaccessibleBase : Option InaccessibleBaseConversion
  deriving Repr

/-- [expr.cast]/4: the cast notation performs a `static_cast` in the listed
situations even if the base class is inaccessible. -/
def CastCandidate.applicableInCastNotation (c : CastCandidate) : Bool :=
  c.convertible && (c.baseAccessible || c.inaccessibleBase.isSome)

theorem CastCandidate.applicable_inaccessibleBase (i : CastInterpretation) (b : InaccessibleBaseConversion) :
    (⟨i, true, false, some b⟩ : CastCandidate).applicableInCastNotation = true := by
  simp [CastCandidate.applicableInCastNotation, Option.isSome]

theorem CastCandidate.notApplicable_inaccessibleOther (i : CastInterpretation) :
    (⟨i, true, false, none⟩ : CastCandidate).applicableInCastNotation = false := by
  simp [CastCandidate.applicableInCastNotation, Option.isSome]

/-- [expr.cast]/5: the operand of a cast using the cast notation can be a
prvalue of type "pointer to incomplete class type", and the destination type
can be "pointer to incomplete class type"; if both the operand and
destination types are class types and one or both are incomplete, it is
unspecified whether the `static_cast` or the `reinterpret_cast` interpretation
is used, even if there is an inheritance relationship between the two
classes. -/
def CastInterpretation.unspecifiedWithIncomplete (operandIncomplete destinationIncomplete : Bool) :
    Bool := operandIncomplete || destinationIncomplete

def IncompleteClassCast.choice : CastInterpretation → CastInterpretation → Bool
  | .staticCast, .reinterpretCast => true
  | .reinterpretCast, .staticCast => true
  | _, _ => false

end CppStd.Expressions.Part04
