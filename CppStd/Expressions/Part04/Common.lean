import CppStd.Core
import CppStd.Core
/-!
# Shared vocabulary for [expr.unary]–[expr.rel]

Typed expressions, the conversion facts that [expr.unary]–[expr.rel] take
from [conv], [expr.arith.conv] and [expr.type] (parameters here, since those
subclauses are formalized in other units), a model of floating-point values,
the comparison category types and a model of pointer values used by the
pointer arithmetic and comparison rules.
-/

namespace CppStd.Expressions.Part04

open CppStd

/-! ## Typed expressions ([expr.prop]) -/

/-- The static type and the value category of an expression, which is all the
operators of this clause need to know about an operand ([expr.prop]/1–2,
[basic.lval]/1). -/
structure TypedExpr where
  /-- Type of the expression ([expr.prop]/1). -/
  ty : QualType
  /-- Value category of the expression ([basic.lval]/1). -/
  cat : ValueCategory

namespace TypedExpr

def isLvalue (e : TypedExpr) : Bool := e.cat == .lvalue
def isXvalue (e : TypedExpr) : Bool := e.cat == .xvalue
def isPrvalue (e : TypedExpr) : Bool := e.cat == .prvalue
def isGlvalue (e : TypedExpr) : Bool := e.cat.isGlvalue
def isRvalue (e : TypedExpr) : Bool := e.cat.isRvalue

/-- An expression of unqualified type `t` and category `c`. -/
def of (t : CppType) (c : ValueCategory) : TypedExpr where
  ty := .unqual t
  cat := c

/-- The cv-unqualified type of the expression ([basic.type.qualifier]/1). -/
def unqualified (e : TypedExpr) : QualType := e.ty.removeCV

theorem removeCV_idem (q : QualType) : q.removeCV.removeCV = q.removeCV := rfl

/-- [expr.prop]/...: for a prvalue of non-class type the cv-qualifiers are
dropped from the type ([basic.type.qualifier] prvalues). -/
def prvalueType (t : QualType) : QualType :=
  if t.ty.isClass then t else t.removeCV

theorem removeCV_ty (q : QualType) : (q.removeCV).ty = q.ty := rfl

theorem prvalueType_idem (t : QualType) : prvalueType (prvalueType t) = prvalueType t := by
  unfold prvalueType
  split
  · rfl
  · rename_i h
    rw [removeCV_ty]
    simp only [h]
    exact removeCV_idem t

/-- A prvalue of non-class type has an unqualified type. -/
theorem prvalueType_nonclass {t : QualType} (h : ¬ t.ty.isClass) : prvalueType t = t.removeCV := by
  simp [prvalueType, h]

end TypedExpr

/-! ## Conversion facts owned by [conv] and [expr.type] -/

/-- Conversions specified in [conv] (unit expressions-01) that the operators of
this clause rely on. They are parameters here; the fields are the properties
of them that the draft states in [conv.qual] and [conv.bool]. -/
structure ConvParams where
  /-- [conv.qual]/2: whether two types are similar. -/
  similar : QualType → QualType → Bool
  similar_refl : ∀ t, similar t t = true
  similar_symm : ∀ a b, similar a b = true → similar b a = true
  similar_trans : ∀ a b c, similar a b = true → similar b c = true → similar a c = true
  /-- [conv.qual]/2: adding cv-qualifiers to the top level keeps a type similar
  to the original one. -/
  similar_addCV : ∀ (t : QualType) (c : CV), similar t (t.addCV c) = true
  /-- [conv.qual]/2: two pointer types are similar exactly when their pointees
  are similar (minimal recursive clause of the definition). -/
  similar_pointer : ∀ cv₁ cv₂ a b,
      similar (QualType.mk cv₁ (.pointer a)) (QualType.mk cv₂ (.pointer b)) = similar a b
  /-- [conv.bool]/1: contextual conversion to `bool` of a prvalue: succeeds
  for arithmetic, pointer and pointer-to-member operands and yields `false`
  only for zero, a null pointer and a null member pointer. -/
  contextualBool : TypedExpr → Option Bool
  contextualBool_nonzero : ∀ e, e.ty.ty.isArithmetic →
      contextualBool e = some true ∨ contextualBool e = some false

/-- Parameters of overload resolution and the composite pointer type. -/
structure ExprParams extends ConvParams where
  /-- [expr.type]/... composite pointer type of two pointer types, if one exists. -/
  compositePtrType : QualType → QualType → Option QualType
  /-- [expr.type]/... composite type exists for two identical pointer types. -/
  compositePtrType_same : ∀ t, (t.ty.isPointer || t.ty.isMemberPointer) → compositePtrType t t = some t
  /-- [expr.new]/... `std::size_t` and the types named below are typedefs; here the
  fundamental types they denote. -/
  sizeT : Fundamental
  sizeT_unsigned : sizeT.isUnsignedInteger = true
  /-- [support.types.layout] `std::ptrdiff_t`. -/
  ptrdiffT : Fundamental
  ptrdiffT_signed : ptrdiffT.isSignedInteger = true
  /-- [dcl.enum]/7: whether an enumeration type is scoped, and the type its
  values are converted to by integral promotion. -/
  isScopedEnum : EntityId → Bool
  enumPromoted : EntityId → Fundamental
  enumPromoted_integral : ∀ e, (enumPromoted e).isIntegral = true
  /-- [basic.types]/... completeness of class and enumeration types, which is
  a property of the point of the program. -/
  classComplete : EntityId → Bool
  /-- [class.abstract]: whether a class type is abstract. -/
  isAbstract : EntityId → Bool
  /-- [basic.align]: whether a type has new-extended alignment. -/
  hasExtendedAlignment : QualType → Bool
  /-- Alignment of a type as an implementation-defined quantity
  ([expr.alignof]/1). -/
  alignOf : QualType → Nat

namespace ExprParams

/-- Arithmetic type or unscoped enumeration type ([expr.mul]/2 etc.). -/
def isArithmeticOrUnscopedEnum (P : ExprParams) (q : QualType) : Bool :=
  q.ty.isArithmetic || (match q.ty with
    | .enum e => !P.isScopedEnum e
    | _ => false)

/-- Integral type or unscoped enumeration type ([expr.shift]/1 etc.). -/
def isIntegralOrUnscopedEnum (P : ExprParams) (q : QualType) : Bool :=
  q.ty.isIntegral || (match q.ty with
    | .enum e => !P.isScopedEnum e
    | _ => false)

/-- Whether a type is complete ([basic.types]/...): `void`, array of unknown
  bound, undefined classes and incomplete enumeration types are not. -/
def isComplete (P : ExprParams) : QualType → Bool
  | .mk _ (.fundamental .void) => false
  | .mk _ (.fundamental _) => true
  | .mk _ (.array _ none) => false
  | .mk _ (.array e (some _)) => P.isComplete e
  | .mk _ (.class_ c) => P.classComplete c
  | .mk _ (.enum e) => P.classComplete e
  | .mk _ _ => true

/-- A complete object type ([term.complete.object.type]): complete and an object type. -/
def isCompleteObject (P : ExprParams) (q : QualType) : Bool :=
  P.isComplete q && q.ty.isObjectType

/-- "Completely-defined object type" ([expr.add]/3): object type whose
subobjects (pointee) are completely defined too. -/
def isCompletelyDefinedObject (P : ExprParams) : QualType → Bool
  | .mk _ (.pointer p) => P.isCompleteObject p && P.isCompletelyDefinedObject p
  | q => P.isCompleteObject q

end ExprParams

/-! ## Comparison category types ([cmp.categories]) -/

/-- The values of `std::strong_ordering` ([cmp.strongord]). -/
inductive StrongOrdering where
  | less | equal | greater
  deriving Repr, DecidableEq, Inhabited

/-- The values of `std::partial_ordering` ([cmp.partialord]). -/
inductive PartialOrdering where
  | less | equivalent | greater | unordered
  deriving Repr, DecidableEq, Inhabited

/-- The values of `std::weak_ordering` ([cmp.weakord]). -/
inductive WeakOrdering where
  | less | equivalent | greater
  deriving Repr, DecidableEq, Inhabited

/-! ## Floating-point values ([basic.fundamental]/12) -/

/-- A floating-point value: a finite number, an infinity or NaN. The
representation of finite values is left to IEEE-754 ([expr.float] defers to
IEC 60559); here a finite value is just its exact rational value. -/
inductive FP where
  /-- A finite value. -/
  | num (q : Rat)
  /-- Negative infinity. -/
  | negInf
  /-- Positive infinity. -/
  | posInf
  /-- Not a number. -/
  | nan
  deriving Repr, DecidableEq

namespace FP

def isNaN : FP → Bool
  | .nan => true
  | _ => false

/-- A negative value (negative finite, or negative infinity). -/
@[simp] theorem isNaN_num (x : Rat) : FP.isNaN (.num x) = false := rfl
@[simp] theorem isNaN_negInf : FP.isNaN .negInf = false := rfl
@[simp] theorem isNaN_posInf : FP.isNaN .posInf = false := rfl
@[simp] theorem isNaN_nan : FP.isNaN .nan = true := rfl


def isNegative : FP → Bool
  | .num q => q < 0
  | .negInf => true
  | .posInf => false
  | .nan => false

/-- [expr.rel]/6 for floating-point operands: `a < b`. False if either
operand is NaN ([expr.reqr]... IEC 60559 comparisons). -/
def lt (a b : FP) : Bool :=
  if a.isNaN || b.isNaN then false
  else match a, b with
    | .num x, .num y => x < y
    | .num _, .posInf => true
    | .negInf, .num _ | .negInf, .posInf => true
    | _, _ => false

/-- The comparison table of `lt`: IEC 60559 "less than" with NaN unordered
  and `−∞ < x < +∞` for every finite `x`. -/
@[simp] theorem lt_num_num (x y : Rat) : FP.lt (.num x) (.num y) = decide (x < y) := by
  simp [lt]
@[simp] theorem lt_num_negInf (x : Rat) : FP.lt (.num x) .negInf = false := by simp [lt]
@[simp] theorem lt_num_posInf (x : Rat) : FP.lt (.num x) .posInf = true := by simp [lt]
@[simp] theorem lt_num_nan (x : Rat) : FP.lt (.num x) .nan = false := by simp [lt]
@[simp] theorem lt_negInf_num (y : Rat) : FP.lt .negInf (.num y) = true := by simp [lt]
@[simp] theorem lt_negInf_negInf : FP.lt .negInf .negInf = false := by simp [lt]
@[simp] theorem lt_negInf_posInf : FP.lt .negInf .posInf = true := by simp [lt]
@[simp] theorem lt_negInf_nan : FP.lt .negInf .nan = false := by simp [lt]
@[simp] theorem lt_posInf_num (y : Rat) : FP.lt .posInf (.num y) = false := by simp [lt]
@[simp] theorem lt_posInf_negInf : FP.lt .posInf .negInf = false := by simp [lt]
@[simp] theorem lt_posInf_posInf : FP.lt .posInf .posInf = false := by simp [lt]
@[simp] theorem lt_posInf_nan : FP.lt .posInf .nan = false := by simp [lt]
@[simp] theorem lt_nan_num (y : Rat) : FP.lt .nan (.num y) = false := by simp [lt]
@[simp] theorem lt_nan_negInf : FP.lt .nan .negInf = false := by simp [lt]
@[simp] theorem lt_nan_posInf : FP.lt .nan .posInf = false := by simp [lt]
@[simp] theorem lt_nan_nan : FP.lt .nan .nan = false := by simp [lt]

/-- `a > b`. -/
def gt (a b : FP) : Bool := lt b a

/-- [expr.spaceship]/4: `a` is equivalent to `b`: they compare equal; for
  finite values this is equality (so `+0` and `−0` are equivalent, a sign
  of zero not being modelled). -/
def equivalent (a b : FP) : Bool :=
  match a, b with
  | .num x, .num y => x == y
  | .nan, _ | _, .nan => false
  | .negInf, .negInf | .posInf, .posInf => true
  | _, _ => false

@[simp] theorem equivalent_num_num (x y : Rat) : FP.equivalent (.num x) (.num y) = (x == y) := rfl
@[simp] theorem equivalent_num_negInf (x : Rat) : FP.equivalent (.num x) .negInf = false := by simp [equivalent]
@[simp] theorem equivalent_num_posInf (x : Rat) : FP.equivalent (.num x) .posInf = false := by simp [equivalent]
@[simp] theorem equivalent_num_nan (x : Rat) : FP.equivalent (.num x) .nan = false := by simp [equivalent]
@[simp] theorem equivalent_negInf_num (y : Rat) : FP.equivalent .negInf (.num y) = false := by simp [equivalent]
@[simp] theorem equivalent_negInf_negInf : FP.equivalent .negInf .negInf = true := by simp [equivalent]
@[simp] theorem equivalent_negInf_posInf : FP.equivalent .negInf .posInf = false := by simp [equivalent]
@[simp] theorem equivalent_negInf_nan : FP.equivalent .negInf .nan = false := by simp [equivalent]
@[simp] theorem equivalent_posInf_num (y : Rat) : FP.equivalent .posInf (.num y) = false := by simp [equivalent]
@[simp] theorem equivalent_posInf_negInf : FP.equivalent .posInf .negInf = false := by simp [equivalent]
@[simp] theorem equivalent_posInf_posInf : FP.equivalent .posInf .posInf = true := by simp [equivalent]
@[simp] theorem equivalent_posInf_nan : FP.equivalent .posInf .nan = false := by simp [equivalent]
@[simp] theorem equivalent_nan_num (y : Rat) : FP.equivalent .nan (.num y) = false := by simp [equivalent]
@[simp] theorem equivalent_nan_negInf : FP.equivalent .nan .negInf = false := by simp [equivalent]
@[simp] theorem equivalent_nan_posInf : FP.equivalent .nan .posInf = false := by simp [equivalent]
@[simp] theorem equivalent_nan_nan : FP.equivalent .nan .nan = false := by simp [equivalent]

/-- Three-way comparison of floating-point values ([expr.spaceship]/4): the
`std::partial_ordering` value and whether it is `unordered`. -/
def compare (a b : FP) : PartialOrdering :=
  if a.isNaN || b.isNaN then .unordered
  else if lt a b then .less
  else if lt b a then .greater
  else .equivalent


theorem lt_nan (a b : FP) (h : (a.isNaN || b.isNaN) = true) : lt a b = false := by
  cases a <;> cases b <;> simp_all

theorem equivalent_nan (a b : FP) (h : (a.isNaN || b.isNaN) = true) : equivalent a b = false := by
  cases a <;> cases b <;> simp_all

theorem lt_asymm (a b : FP) (h : lt a b = true) : lt b a = false := by
  cases a <;> cases b <;> try simp_all
  all_goals (rename_i x y; exact Std.not_gt_of_lt h)

theorem lt_not_eq (a b : FP) (h : lt a b = true) : a != b := by
  cases a <;> cases b <;> try simp_all
  all_goals (
    rename_i x y
    intro heq
    subst heq
    exact absurd h (by simp))

theorem no_nan_eq (a b : FP) (hn : ¬ (a.isNaN || b.isNaN) = true) (h1 : ¬ lt a b = true)
    (h2 : ¬ lt b a = true) : equivalent a b = true := by
  cases a <;> cases b <;> try simp_all
  all_goals (
    rename_i x y
    try simp only [decide_eq_false_iff_not] at h1 h2
    try simp only [beq_iff_eq, FP.num.injEq]
    exact Rat.le_antisymm (Rat.not_lt.mp h2) (Rat.not_lt.mp h1))

theorem not_nan_of_lt (a b : FP) (h : lt a b = true) : (a.isNaN || b.isNaN) = false := by
  cases hnan : (a.isNaN || b.isNaN) with
  | false => rfl
  | true => have := lt_nan a b hnan; simp [this] at h

theorem equivalent_false_of_ne (a b : FP) (h : a != b) : equivalent a b = false := by
  cases a <;> cases b <;> simp_all
  all_goals (
    rename_i x y
    simp only [beq_iff_eq, FP.num.injEq, ne_eq] at h ⊢
    exact fun e => h e.symm)

theorem compare_lt (a b : FP) : compare a b = .less ↔ lt a b = true := by
  unfold compare
  split
  · rename_i hn; rw [lt_nan a b hn]; simp
  · split
    · rename_i h1; simp [h1]
    · rename_i h1; split
      · rename_i h2; rw [lt_asymm b a h2]; simp
      · rename_i h1 h2; have := no_nan_eq a b ‹_› h1 h2; simp [h1]

theorem compare_gt (a b : FP) : compare a b = .greater ↔ lt b a = true := by
  unfold compare
  split
  · rename_i hn; rw [Bool.or_comm] at hn; rw [lt_nan b a hn]; simp
  · split
    · rename_i h1; rw [lt_asymm a b h1]; simp
    · split
      · rename_i h1 h2; simp [h2]
      · rename_i h1 h2; have := no_nan_eq a b ‹_› h1 h2; simp [h2]

theorem compare_unordered_iff (a b : FP) : compare a b = .unordered ↔ (a.isNaN || b.isNaN) = true := by
  unfold compare
  split
  · rename_i hn; exact iff_of_true rfl hn
  · rename_i hn
    have hf : (a.isNaN || b.isNaN) = false := by revert hn; cases (a.isNaN || b.isNaN) <;> simp
    split
    · rename_i h1; simp [not_nan_of_lt a b h1]
    · split
      · rename_i h1 h2; simp [hf]
      · rename_i h1 h2; have := no_nan_eq a b hn h1 h2
        rw [Bool.or_eq_false_iff] at hf; simp [hf]

theorem compare_eq_iff (a b : FP) : compare a b = .equivalent ↔ equivalent a b = true := by
  unfold compare
  split
  · rename_i hn; simp [equivalent_nan a b hn]
  · split
    · rename_i h1
      have hne : a != b := by simpa using (by simpa using lt_not_eq a b h1 : a ≠ b)
      rw [equivalent_false_of_ne a b hne]; simp
    · split
      · rename_i h1
        have hne : a != b := by simpa using ((by simpa using lt_not_eq b a h1 : b ≠ a).symm)
        rw [equivalent_false_of_ne a b hne]; simp
      · rename_i h1 h2; exact iff_of_true rfl (no_nan_eq a b ‹_› h1 h2)

end FP

/-! ### Pointer values and arrays -/

/-- Arrays are identified by a natural number; `Arrays` gives the number of
elements of each array. -/
def Arrays := Nat → Nat

/-- A pointer value ([basic.compound]/...): either a null pointer or a
pointer to the element at index `i` of array `arr`. -/
inductive Ptr where
  /-- The null pointer ([conv.ptr]/...). -/
  | null (pointee : QualType)
  /-- Pointer to element `i` of the array `arr`. -/
  | elem (pointee : QualType) (arr : Nat) (i : Nat)

namespace Ptr

/-- The type of the pointed-to object. -/
def pointee : Ptr → QualType
  | .null p => p
  | .elem p _ _ => p

/-- Whether this is the null pointer value. -/
def isNull : Ptr → Bool
  | .null _ => true
  | _ => false

/-- [expr.unary.op]/3: dereference succeeds for a non-null pointer to an
element in bounds of its array. -/
def deref (as : Arrays) (p : Ptr) : Option (Nat × Nat) :=
  match p with
  | .elem _ arr i => if i < as arr then some (arr, i) else none
  | _ => none

/-- [expr.add]/3–4: pointer arithmetic `p + n`, moving the element index. -/
def offset (p : Ptr) (n : Int) : Ptr :=
  match p with
  | .elem q arr i =>
      if 0 ≤ (i : Int) + n then .elem q arr (Int.toNat ((i : Int) + n)) else .null q
  | q => q

/-- Structural equality of pointer values ignoring the pointee type. -/
def beq (p q : Ptr) : Bool :=
  match p, q with
  | .null _, .null _ => true
  | .elem _ a i, .elem _ b j => decide (a = b) && decide (i = j)
  | _, _ => false

/-- Whether two pointers designate elements of the same array. -/
def sameArray (p q : Ptr) : Bool :=
  match p, q with
  | .elem _ a _, .elem _ b _ => decide (a = b)
  | _, _ => false

/-- [expr.rel]/...: `p < q` for pointers to the same array. -/
def lt (p q : Ptr) : Option Bool :=
  if p.sameArray q then
    some (match p, q with
      | .elem _ _ i, .elem _ _ j => decide (i < j)
      | _, _ => false)
  else none

/-- [expr.rel]/...: `p == q` for pointers to the same array (or both null). -/
def eq (p q : Ptr) : Option Bool :=
  match p, q with
  | .null _, .null _ => some true
  | .elem _ a i, .elem _ b j => if decide (a = b) then some (decide (i = j)) else none
  | _, _ => some false

end Ptr

/-! ### Values of expressions -/

/-- A value of an expression: an integral, floating, pointer or `bool` value. -/
inductive Value where
  /-- An integral value of type `t` ([basic.fundamental]/...). -/
  | integral (t : Fundamental) (v : Int)
  /-- A floating-point value of type `t`. -/
  | floating (t : Fundamental) (v : FP)
  /-- A pointer value. -/
  | pointer (p : Ptr)
  /-- A `bool` value. -/
  | bool (b : Bool)
