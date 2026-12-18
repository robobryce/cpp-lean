import CppStd.Expressions.Part04.Integral

/-!
# Unary expressions ([expr.unary])

Formalization of the subclauses [expr.unary.general], [expr.unary.op] and
[expr.pre.incr]. An expression is modelled by `TypedExpr` (a type together
with a value category); operand values by `Value`. The integral operators are
computed relative to an `ArithImpl` structure, which supplies the widths,
signedness and ranks of the fundamental types.
-/

namespace CppStd.Expressions.Part04

open ArithImpl

/-! ### Integral promotion of expression types -/

variable (A : ArithImpl)

/-- The type of an operand after integral promotion ([conv.prom]), as applied
by the operators of this clause. Integral and enumeration operands are
promoted; every other operand keeps its type. -/
def promoted (q : QualType) : QualType :=
  match q.ty with
  | .fundamental f => .mk q.cv (.fundamental (A.promote f))
  | .enum e => .mk q.cv (.fundamental (A.enumPromoted e))
  | _ => q

theorem promoted_integral (q : QualType) (h : q.ty.isIntegral) :
    (promoted A q).ty.isIntegral := by
  rcases q with ⟨cv, t⟩
  cases t with
  | fundamental f => exact A.promote_integral f h
  | _ => exact absurd h (by simp only [QualType.ty, CppType.isIntegral]; decide)

/-! ### [expr.unary.general] General -/

/-- The unary operators ([expr.unary.general]/1). -/
inductive UnaryOp where
  /-- `*`: indirection ([expr.unary.op]/1). -/
  | deref
  /-- `&`: address-of ([expr.unary.op]/3). -/
  | addrOf
  /-- `+`: unary plus ([expr.unary.op]/7). -/
  | plus
  /-- `-`: unary minus ([expr.unary.op]/8). -/
  | minus
  /-- `!`: logical negation ([expr.unary.op]/9). -/
  | not
  /-- `~`: ones' complement ([expr.unary.op]/10). -/
  | compl
  deriving DecidableEq

/-- [expr.unary.general]/1: unary expressions group right-to-left. The
operand of a unary operator is itself a (cast-)expression, so the
`unary-operator` applies to the whole operand; the decomposition is unique. -/
structure UnaryExpr where
  /-- The operator. -/
  op : UnaryOp
  /-- The operand. -/
  operand : TypedExpr
  /-- The operand of a unary operator is a cast-expression. -/
  operand_isCast : Bool

/-- [expr.unary.general]/1: the forms of `unary-expression`. -/
inductive UnaryForm where
  /-- `unary-operator cast-expression`. -/
  | operator (op : UnaryOp) (operand : TypedExpr)
  /-- `++ cast-expression`. -/
  | preIncr (operand : TypedExpr)
  /-- `-- cast-expression`. -/
  | preDecr (operand : TypedExpr)
  /-- `await-expression`. -/
  | await (operand : TypedExpr)
  /-- `sizeof unary-expression` or `sizeof (nofun-type-id)`. -/
  | sizeof (operand : Option TypedExpr) (ty : Option QualType)
  /-- `alignof (nofun-type-id)`. -/
  | alignof (ty : QualType)
  /-- `noexcept ( expression )`. -/
  | noexcept (operand : TypedExpr)
  /-- `new-expression`. -/
  | new (allocated : QualType)
  /-- `delete-expression`. -/
  | delete (operand : TypedExpr) (isArray : Bool)
  /-- `reflect-expression`. -/
  | reflect (name : String)

/-- [expr.unary.general]/1: the operand of a unary operator is itself a
`cast-expression`, which is to the right of the operator. -/
def UnaryExpr.innermostOperand : UnaryExpr → TypedExpr
  | ⟨_, e, _⟩ => e

/-- [expr.unary.general]/1: the set of unary operators (`unary-operator`). -/
def UnaryOperatorSet : List String := ["*", "&", "+", "-", "!", "~"]

theorem unaryOperatorSet_complete : ∀ op : UnaryOp,
    (match op with
      | .deref => "*"
      | .addrOf => "&"
      | .plus => "+"
      | .minus => "-"
      | .not => "!"
      | .compl => "~") ∈ UnaryOperatorSet := by
  intro op
  cases op <;> decide

/-! ### [expr.unary.op] Unary operators -/

/-- [expr.unary.op]/1: the operand of unary `*` shall be a prvalue of type
"pointer to `T`" where `T` is an object or function type; the operator yields
an lvalue of type `T`. -/
def derefResult (e : TypedExpr) : Option TypedExpr :=
  match e.ty.ty with
  | .pointer p =>
      if e.isPrvalue && (p.ty.isObjectType || p.ty.isFunction) then
        some ⟨p, .lvalue⟩
      else none
  | _ => none

theorem derefResult_lvalue (e : TypedExpr) (r : TypedExpr) (h : derefResult e = some r) :
    r.isLvalue := by
  unfold derefResult at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- [expr.unary.op]/2: each of `&`, `+`, `-`, `!`, `~` yields a prvalue. -/
def UnaryOp.yieldsPrvalue : UnaryOp → Bool
  | .deref => false
  | _ => true

/-- [expr.unary.op]/2: the operand of each of these operators is a prvalue. -/
def UnaryOp.takesPrvalue : UnaryOp → Bool := UnaryOp.yieldsPrvalue

/-- [expr.unary.op]/3: the operand of unary `&` shall be an lvalue of some
type `T`. -/
def addrOfOperandValid (e : TypedExpr) : Bool := e.isLvalue

/-- [expr.unary.op]/3: the result type of `&` when the operand is not a
qualified-id naming a non-static member: "pointer to `T`". -/
def addrOfType (T : QualType) : QualType := .mk {} (.pointer T)

/-- [expr.unary.op]/3: the result type of `&` when the operand is a
qualified-id naming a non-static member `m` of class `C`: "pointer to member
of class `C` of type `T`". -/
def memberPointerType (C : EntityId) (T : QualType) : QualType := .mk {} (.memberPointer C T)

/-- [expr.unary.op]/4: a pointer to member is only formed when an explicit `&`
is used and its operand is a qualified-id or splice-expression not enclosed
in parentheses. -/
def formsMemberPointer (explicitAmpersand operandIsUnparenthesizedQualifiedId : Bool) : Bool :=
  explicitAmpersand && operandIsUnparenthesizedQualifiedId

/-- [expr.unary.op]/5: the operand of `&` shall not be a bit-field. -/
def addrOfNotBitField (e : TypedExpr) (isBitField : TypedExpr → Bool) : Bool :=
  e.isLvalue && !isBitField e

/-- [expr.unary.op]/5: whether `&` on an lvalue of incomplete class type with
`operator&()` has the built-in meaning is unspecified. -/
def addrOfUnspecified (e : TypedExpr) (classComplete : EntityId → Bool)
    (hasOperatorAmpersand : EntityId → Bool) : Bool :=
  match e.ty.ty with
  | .class_ c => !classComplete c && hasOperatorAmpersand c
  | _ => false

/-- [expr.unary.op]/7: the operand of unary `+` shall be a prvalue of
arithmetic, unscoped enumeration or pointer type; integral promotion is
performed on integral or enumeration operands and the type of the result is
the type of the promoted operand. -/
def unaryPlusType (e : TypedExpr) : Option QualType :=
  if e.isPrvalue && (A.isArithmeticOrUnscopedEnum e.ty || e.ty.ty.isPointer) then
    some (promoted A e.ty)
  else none

/-- [expr.unary.op]/7: the result is the value of the argument. -/
def unaryPlusValue (v : Value) : Value := v

/-- [expr.unary.op]/8: the operand of unary `-` shall be a prvalue of
arithmetic or unscoped enumeration type. -/
def unaryMinusType (e : TypedExpr) : Option QualType :=
  if e.isPrvalue && A.isArithmeticOrUnscopedEnum e.ty then some (promoted A e.ty) else none

/-- [expr.unary.op]/8: the result is the negative of its operand. For an
unsigned promoted operand the negative is computed by subtracting its value
from `2^n`, where `n` is the number of bits in the promoted operand. -/
def unaryMinusValue (t : Fundamental) (v : Int) : Int := A.neg t v

/-- [expr.unary.op]/9: the operand of `!` is contextually converted to `bool`;
the result is `true` if the converted operand is `false` and `false`
otherwise. The type of the result is `bool`. -/
def logicalNotType : QualType := .unqual (.fundamental .bool)

def logicalNot (b : Bool) : Bool := !b

/-- [expr.unary.op]/10: the operand of `~` shall be a prvalue of integral or
unscoped enumeration type; integral promotions are performed and the type of
the result is the type of the promoted operand. -/
def complType (e : TypedExpr) : Option QualType :=
  if e.isPrvalue && A.isIntegralOrUnscopedEnum e.ty then some (promoted A e.ty) else none

/-- [expr.unary.op]/10: given the coefficients `x_i` of the base-2
representation of the promoted operand `x`, the coefficient `r_i` of the
result is `1` if `x_i` is `0` and `0` otherwise. -/
def complValue (t : Fundamental) (x : Int) : Int := A.compl t x

/-- [expr.unary.op]/10: the result is the ones' complement of the operand
(where operand and result are considered as unsigned): applying `~` twice
recovers the operand. -/
theorem complValue_twice (t : Fundamental) (_ht : isIntegerType t) (x : Int) :
    A.compl t (A.compl t x) = A.wrap t x := by
  have h1 : 0 ≤ x % 2 ^ A.width t := Int.emod_nonneg _ (by have := A.pow_pos t; omega)
  have h2 : x % 2 ^ A.width t < 2 ^ A.width t := Int.emod_lt_of_pos _ (by have := A.pow_pos t; omega)
  have e2 : (2 ^ A.width t - 1 - x % 2 ^ A.width t) % 2 ^ A.width t
      = 2 ^ A.width t - 1 - x % 2 ^ A.width t := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have key : ∀ r : Int, 0 ≤ r → r < 2 ^ A.width t →
      2 ^ A.width t - 1 - (2 ^ A.width t - 1 - r) = r := by
    intro r hr _; omega
  have e3 : (2 ^ A.width t - 1 - (2 ^ A.width t - 1 - x % 2 ^ A.width t)) % 2 ^ A.width t
      = x % 2 ^ A.width t := by
    rw [key _ h1 h2, Int.emod_emod]
  unfold ArithImpl.compl
  rw [A.wrap_emod t, e2, A.wrap_congr t _ _ e3]

/-- [expr.unary.op]/10: the grammar ambiguity when `~` is followed by a
type-name is resolved by treating `~` as the operator rather than as the start
of an unqualified-id naming a destructor. -/
def tildeIsOperator (followedByTypeName : Bool) : Bool := followedByTypeName

/-! ### [expr.pre.incr] Increment and decrement -/

/-- [expr.pre.incr]/1: the operand of prefix `++` or `--` shall not be of type
`cv bool`. -/
def preIncrOperandValid (e : TypedExpr) : Bool :=
  !(match e.ty.ty with | .fundamental .bool => true | _ => false)

/-- [expr.pre.incr]/1: an operand with volatile-qualified type is deprecated. -/
def preIncrDeprecated (e : TypedExpr) : Bool := e.ty.cv.volatile

/-- [expr.pre.incr]/1: `++x` is otherwise equivalent to `x += 1` and `--x` is
equivalent to `x -= 1`. -/
def preIncr (A : ArithImpl) (t : Fundamental) (x : Int) : Int := A.wrap t (x + 1)
def preDecr (A : ArithImpl) (t : Fundamental) (x : Int) : Int := A.wrap t (x - 1)

theorem preIncr_eq_addAssign (t : Fundamental) (x : Int) :
    preIncr A t x = A.wrap t (x + 1) := rfl

/-- [expr.pre.incr]/1: `++x` and `--x` yield an lvalue designating the
incremented object. -/
def preIncrResult (e : TypedExpr) : TypedExpr := ⟨e.ty, .lvalue⟩

end CppStd.Expressions.Part04
