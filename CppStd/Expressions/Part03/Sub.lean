import CppStd.Expressions.Part03.Classes
import CppStd.Grammar
import CppStd.Expressions.Part03.Sequencing

/-!
# [expr.sub] Subscripting
-/

namespace CppStd.Expressions.Part03

open CppStd.Grammar

/-! ## Grammar -/

#guard rules.find? "subscript-expression" ==
  some ⟨"subscript-expression", "expr.sub",
    [[.nt "postfix-expression", .t "[", .opt (.nt "expression-list"), .t "]"]]⟩

/-! ## Sequencing ([expr.sub]/1) -/

/-- Evaluation events of a subscript expression with a user-defined
subscript operator function `S`. -/
inductive SubEvent where
  /-- Evaluation of the postfix-expression. -/
  | postfix
  /-- Initialization of the object parameter of `S`. -/
  | objectParamInit
  /-- Evaluation of the `i`-th expression of the expression-list. -/
  | arg (i : Nat)
  /-- Evaluation of the default argument for parameter `i`. -/
  | defaultArg (i : Nat)
  /-- Initialization of the `i`-th non-object parameter of `S`. -/
  | paramInit (i : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.sub]/1: the sequencing of a subscript expression. -/
structure SubscriptSequencing extends SeqOrder SubEvent where
  /-- The postfix-expression is sequenced before each expression in the
  expression-list. -/
  postfix_before_arg : ∀ i, before .postfix (.arg i)
  /-- ... and before any default argument. -/
  postfix_before_default : ∀ i, before .postfix (.defaultArg i)
  /-- The initialization of the object parameter is sequenced before each
  expression in the expression-list ... -/
  objectParam_before_arg : ∀ i, before .objectParamInit (.arg i)
  /-- ... and before any default argument. -/
  objectParam_before_default : ∀ i, before .objectParamInit (.defaultArg i)
  /-- The initialization of a non-object parameter is indeterminately
  sequenced with respect to that of any other non-object parameter. -/
  params_indet : ∀ i j, i ≠ j → SeqOrder.indet toSeqOrder (.paramInit i) (.paramInit j)

namespace SubscriptSequencing

variable (S : SubscriptSequencing)

/-- No argument is sequenced before the postfix expression. -/
theorem arg_not_before_postfix (i : Nat) : ¬ S.before (.arg i) .postfix :=
  S.asymm (S.postfix_before_arg i)

/-- No default argument is sequenced before the object parameter. -/
theorem default_not_before_objectParam (i : Nat) : ¬ S.before (.defaultArg i) .objectParamInit :=
  S.asymm (S.objectParam_before_default i)

/-- Every argument is sequenced after the object parameter is initialized. -/
theorem arg_after_objectParam (i : Nat) : S.before .objectParamInit (.arg i) :=
  S.objectParam_before_arg i

/-- Arguments with distinct indices are distinct events. -/
theorem arg_inj (i j : Nat) (h : SubEvent.arg i = SubEvent.arg j) : i = j := by
  injection h with h

/-- Two distinct non-object parameters are initialized in some order, never
  interleaved: one is sequenced before the other. -/
theorem params_total (i j : Nat) (h : i ≠ j) :
    S.before (.paramInit i) (.paramInit j) ∨ S.before (.paramInit j) (.paramInit i) :=
  S.params_indet i j h

end SubscriptSequencing

/-! ## The built-in subscript operator ([expr.sub]/2) -/

/-- Why a use of the built-in subscript operator is ill-formed. -/
inductive SubscriptError where
  /-- The expression-list is not a single assignment-expression. -/
  | notSingleIndex
  /-- Neither operand is a glvalue of array type or a prvalue of pointer type. -/
  | noArrayOrPointer
  /-- The other operand is not a prvalue of unscoped enumeration or integral type. -/
  | badIndexType
  /-- `T` is not a completely-defined object type. -/
  | incompleteElement
  deriving Repr, DecidableEq, Inhabited

/-- An operand usable as the "array of T" / "pointer to T" side, with the
value category the result has. -/
def arrayOperand? (e : Expr) : Option (QualType × ValueCategory) :=
  match e.ty.ty with
  | .array T _ => if e.isGlvalue then some (T, if e.isLvalue then .lvalue else .xvalue) else none
  | .pointer p => if e.isPrvalue then some (p, .lvalue) else none
  | _ => none

/-- The operand usable as the index: a prvalue of unscoped enumeration or
integral type. -/
def indexOperand? (E : Env) (e : Expr) : Bool :=
  e.isPrvalue && E.isUnscopedEnumOrIntegral e.ty

/-- `T` is a completely-defined object type ([basic.types], [basic.defs]). -/
def isCompleteObjectType (E : Env) (T : QualType) : Bool :=
  T.ty.isObjectType && (match T.ty with
    | .class_ c => E.graph.isComplete c
    | _ => true)

/-- [expr.sub]/2: the built-in subscript operator. -/
def builtinSubscript (E : Env) (e₁ e₂ : Expr) : Except SubscriptError (QualType × ValueCategory) :=
  match arrayOperand? e₁, arrayOperand? e₂ with
  | some (T, cat), none => do
      if indexOperand? E e₂ then
        if isCompleteObjectType E T then return (T, cat) else throw .incompleteElement
      else throw .badIndexType
  | none, some (T, cat) => do
      if indexOperand? E e₁ then
        if isCompleteObjectType E T then return (T, cat) else throw .incompleteElement
      else throw .badIndexType
  | some _, some _ => throw .badIndexType
  | none, none => throw .noArrayOrPointer

/-- [expr.sub]/3: subscripting is a commutative operation (except for
sequencing). -/
theorem builtinSubscript_comm (E : Env) (e₁ e₂ : Expr) :
    builtinSubscript E e₁ e₂ = builtinSubscript E e₂ e₁ := by
  simp only [builtinSubscript]
  cases h₁ : arrayOperand? e₁ <;> cases h₂ : arrayOperand? e₂ <;> rfl

/-- `E1[E2]` is `*((E1)+(E2))`: the result of the built-in subscript operator is
the lvalue (or xvalue) designated by dereferencing the pointer to `T` obtained
from the array/pointer operand and the index. -/
def deref (p : QualType) (cat : ValueCategory) : Except SubscriptError (QualType × ValueCategory) :=
  match p.ty with
  | .pointer T => return (T, cat)
  | _ => throw .noArrayOrPointer

theorem builtinSubscript_deref (E : Env) (e₁ e₂ : Expr) (T : QualType) (cat : ValueCategory)
    (h : arrayOperand? e₁ = some (T, cat)) (h₂ : arrayOperand? e₂ = none)
    (hi : indexOperand? E e₂ = true) (hc : isCompleteObjectType E T = true) :
    builtinSubscript E e₁ e₂ = deref (QualType.ptrTo T) cat := by
  simp only [builtinSubscript, h, h₂, hi, hc, if_true, deref, QualType.ptrTo]
  cases indexOperand? E e₁ <;> rfl

/-- An index operand is never an array or pointer operand. -/
theorem indexOperand_not_array (E : Env) (e : Expr) (hi : indexOperand? E e = true) :
    arrayOperand? e = none := by
  simp only [indexOperand?] at hi
  simp only [arrayOperand?]
  cases h : e.ty with | mk c t =>
  cases t <;> simp_all [Env.isUnscopedEnumOrIntegral, Expr.isPrvalue, QualType.ty]

/-- The environment of the examples: class `1` is complete, class `2` is not. -/
def exampleEnv : Env where
  graph :=
    { classList := [1, 2]
      info := fun c => { complete := c == 1, polymorphic := false, members := [], bases := [] } }
  enumInfo := fun _ => {}

/-- Example ([expr.sub]/2 footnote): for an array `x` of a complete class
type, `x[0]` is an lvalue of that class type (so `&x[0]` is well-formed). -/
example : builtinSubscript exampleEnv (Expr.ofType (.mk {} (.array (.mk {} (CppType.class_ 1)) (some 3))) .lvalue)
    (Expr.ofType (.mk {} (CppType.fundamental .int)) .prvalue) =
  Except.ok ((.mk {} (CppType.class_ 1), .lvalue)) := rfl

/-- ... but for an array of an incomplete class type `x[0]` is ill-formed even
though only the address is taken. -/
example : builtinSubscript exampleEnv (Expr.ofType (.mk {} (.array (.mk {} (CppType.class_ 2)) (some 3))) .lvalue)
    (Expr.ofType (.mk {} (CppType.fundamental .int)) .prvalue) =
  Except.error .incompleteElement := rfl

/-- An xvalue array operand gives an xvalue result. -/
example : builtinSubscript exampleEnv (Expr.ofType (.mk {} (.array (.mk {} (CppType.fundamental .int)) (some 3))) .xvalue)
    (Expr.ofType (.mk {} (CppType.fundamental .int)) .prvalue) =
  Except.ok ((.mk {} (CppType.fundamental .int), .xvalue)) := rfl

/-- A pointer operand gives an lvalue result, whichever operand is the pointer. -/
example : builtinSubscript exampleEnv (Expr.ofType (QualType.ptrTo (.mk {} (CppType.fundamental .int))) .prvalue)
    (Expr.ofType (.mk {} (CppType.fundamental .int)) .prvalue) =
  Except.ok ((.mk {} (CppType.fundamental .int), .lvalue)) := rfl

example : (builtinSubscript exampleEnv (Expr.ofType (.mk {} (CppType.fundamental .int)) .prvalue)
    (Expr.ofType (QualType.ptrTo (.mk {} (CppType.fundamental .int))) .prvalue)) =
  Except.ok ((.mk {} (CppType.fundamental .int), .lvalue)) := rfl

end CppStd.Expressions.Part03
