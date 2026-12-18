import CppStd.Expressions.Part04.Mul

/-!
# Three-way comparison operator ([expr.spaceship])
-/

namespace CppStd.Expressions.Part04

open ArithImpl

variable (A : ArithImpl)

/-- [expr.spaceship]/1: the three-way comparison operator groups left-to-right. -/
inductive SpaceshipExpr where
  /-- `p <=> q`. -/
  | mk (p q : TypedExpr)

/-- [expr.spaceship]/2: the expression `p <=> q` is a prvalue indicating
whether `p` is less than, equal to, greater than, or incomparable with `q`. -/
def SpaceshipExpr.resultCategory : ValueCategory := .prvalue

/-- Whether a type is `bool`. -/
def isBoolType (q : QualType) : Bool :=
  match q.ty with
  | .fundamental .bool => true
  | _ => false

/-- [expr.spaceship]/3: if one of the operands is of type `bool` and the other
is not, the program is ill-formed. -/
def SpaceshipExpr.boolMismatch (p q : TypedExpr) : Bool :=
  isBoolType p.ty != isBoolType q.ty

/-- [expr.spaceship]/4: if both operands have arithmetic types, or one operand
has integral type and the other operand has unscoped enumeration type, the
usual arithmetic conversions are applied to the operands. -/
def SpaceshipExpr.arithmeticOperands (p q : TypedExpr) : Bool :=
  (p.ty.ty.isArithmetic && q.ty.ty.isArithmetic) ||
  (p.ty.ty.isIntegral && A.isArithmeticOrUnscopedEnum q.ty && q.ty.ty.isEnum) ||
  (q.ty.ty.isIntegral && A.isArithmeticOrUnscopedEnum p.ty && p.ty.ty.isEnum)

/-- [expr.spaceship]/4: if a narrowing conversion is required, other than from
an integral type to a floating-point type, the program is ill-formed. -/
def SpaceshipExpr.narrowingIllFormed (narrowing integralToFloating : Bool) : Prop :=
  narrowing → integralToFloating

/-- [expr.spaceship]/4: if the operands have integral type, the result is of
type `std::strong_ordering`: `equal` if both operands are arithmetically
equal, `less` if the first operand is arithmetically less than the second, and
`greater` otherwise. -/
def SpaceshipExpr.integralCompare (a b : Int) : StrongOrdering :=
  if a < b then .less else if a = b then .equal else .greater

theorem integralCompare_less (a b : Int) (h : a < b) : SpaceshipExpr.integralCompare a b = .less := by
  simp [SpaceshipExpr.integralCompare, h]

theorem integralCompare_equal (a b : Int) (h : a = b) : SpaceshipExpr.integralCompare a b = .equal := by
  simp [SpaceshipExpr.integralCompare, h]

theorem integralCompare_greater (a b : Int) (h : b < a) : SpaceshipExpr.integralCompare a b = .greater := by
  simp only [SpaceshipExpr.integralCompare]
  rw [if_neg (show ¬ a < b by omega), if_neg (show ¬ a = b by omega)]

/-- [expr.spaceship]/4: otherwise, the operands have floating-point type, and
the result is of type `std::partial_ordering`: `less` if `a` is less than `b`,
`greater` if `a` is greater than `b`, `equivalent` if `a` is equivalent to
`b`, and `unordered` otherwise. -/
def SpaceshipExpr.floatingCompare (a b : FP) : PartialOrdering := FP.compare a b

theorem floatingCompare_less (a b : FP) (h : FP.lt a b = true) :
    SpaceshipExpr.floatingCompare a b = .less := (FP.compare_lt a b).mpr h

theorem floatingCompare_unordered (a b : FP) (h : a.isNaN || b.isNaN) :
    SpaceshipExpr.floatingCompare a b = .unordered := FP.compare_unordered_iff a b |>.mpr h

/-- [expr.spaceship]/4: the result type of the built-in `<=>` for arithmetic
operands. -/
inductive SpaceshipResultType where
  /-- `std::strong_ordering` for integral operands. -/
  | strong
  /-- `std::partial_ordering` for floating-point operands. -/
  | partialOrdering
  deriving DecidableEq, Repr

/-- [expr.spaceship]/5: if both operands have the same enumeration type `E`,
the operator yields the result of converting the operands to the underlying
type of `E` and applying `<=>` to the converted operands. -/
def SpaceshipExpr.enumCompare (_underlying : EntityId → Fundamental) (_e : EntityId)
    (a b : Int) : StrongOrdering := SpaceshipExpr.integralCompare a b

/-- [expr.spaceship]/6: if at least one of the operands is of object pointer
type and the other operand is of object pointer or array type, array-to-pointer,
pointer and qualification conversions are performed on both operands to bring
them to their composite pointer type; after the conversions, the operands shall
have the same type, `p <=> q` is of type `std::strong_ordering` and the result
is defined by comparing the pointers. -/
def SpaceshipExpr.pointerOperands (p q : QualType) : Bool :=
  (p.ty.isPointer || q.ty.isPointer) &&
    (match p.ty, q.ty with
    | .pointer p', .pointer q' => p'.ty.isObjectType && q'.ty.isObjectType
    | .pointer p', .array _e _ => p'.ty.isObjectType
    | .array _e _, .pointer q' => q'.ty.isObjectType
    | _, _ => false)

/-- [expr.spaceship]/6: `p <=> q` for pointers of a common type: `equal` if
`p` and `q` compare equal; otherwise `less` if `q` compares greater than `p`
and `greater` if `p` compares greater than `q`; otherwise the result is
unspecified. -/
def SpaceshipExpr.pointerCompare (specified : Bool) (eq lt gt : Bool) : Option StrongOrdering :=
  if eq then some .equal
  else if lt then some .less
  else if gt then some .greater
  else if specified then some .equal else none

theorem pointerCompare_equal (specified lt gt : Bool) :
    SpaceshipExpr.pointerCompare specified true lt gt = some .equal := by
  simp [SpaceshipExpr.pointerCompare]

theorem pointerCompare_less (specified eq gt : Bool) (he : eq = false) :
    SpaceshipExpr.pointerCompare specified eq true gt = some .less := by
  simp [SpaceshipExpr.pointerCompare, he]

/-- [expr.spaceship]/6: for pointers to elements of the same array, the
comparison is specified by the subscripts. -/
def Ptr.spaceship (p q : Ptr) : Option StrongOrdering :=
  if p.sameArray q then
    match p, q with
    | .elem _ _ i, .elem _ _ j =>
        if i = j then some .equal else if i < j then some .less else some .greater
    | _, _ => none
  else none

theorem Ptr_spaceship_self (q : QualType) (arr i : Nat) :
    Ptr.spaceship (.elem q arr i) (.elem q arr i) = some .equal := by
  simp [Ptr.spaceship, Ptr.sameArray]

theorem Ptr_spaceship_lt (q : QualType) (arr i j : Nat) (h : i < j) :
    Ptr.spaceship (.elem q arr i) (.elem q arr j) = some .less := by
  simp [Ptr.spaceship, Ptr.sameArray, h, Nat.ne_of_lt h]

/-- [expr.spaceship]/7: otherwise, the program is ill-formed. -/
def SpaceshipExpr.illFormed (p q : TypedExpr) : Prop :=
  ¬(SpaceshipExpr.arithmeticOperands A p q ∨
    (p.ty = q.ty ∧ p.ty.ty.isEnum) ∨
    SpaceshipExpr.pointerOperands p.ty q.ty)

/-- [expr.spaceship]/8: the three comparison category types are not
predefined; if a standard library declaration of such a class type does not
precede a use of that type — even an implicit use — the program is ill-formed. -/
def ComparisonCategoryType.declaredBefore (use : Nat) (declaration : Option Nat) : Bool :=
  match declaration with
  | some d => d < use
  | none => false

theorem declaredBefore_none (use : Nat) :
    ComparisonCategoryType.declaredBefore use none = false := rfl

/-- [expr.spaceship]/8: well-formedness of a use of a comparison category
type. -/
def ComparisonCategoryType.useWellFormed (use : Nat) (declaration : Option Nat) : Prop :=
  ComparisonCategoryType.declaredBefore use declaration = true

end CppStd.Expressions.Part04
