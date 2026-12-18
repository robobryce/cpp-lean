import CppStd.Expressions.Part05.Common
import CppStd.Expressions.Part05.Bits

/-!
# [expr.assign] Assignment and compound assignment operators
-/

namespace CppStd.Expressions.Part05

/-! ## The operators -/

/-- The binary operators that compound assignment is built on. -/
inductive BinOp where
  /-- `*` -/
  | mul | div | mod
  /-- `+` -/
  | add | sub
  /-- `>>`, `<<` -/
  | shr | shl
  /-- `&`, `^`, `|` -/
  | and_ | xor | or_
  deriving Repr, DecidableEq, Inhabited

/-- The assignment operators ([expr.assign] grammar, `assignment-operator`). -/
inductive AssignOp where
  /-- Simple assignment `=`. -/
  | assign
  /-- `*=`, `/=`, `%=`, `+=`, `-=`, `>>=`, `<<=`, `&=`, `^=`, `|=`. -/
  | compound (op : BinOp)
  deriving Repr, DecidableEq, Inhabited

/-- Spelling of an assignment operator. -/
def AssignOp.spelling : AssignOp → String
  | .assign => "="
  | .compound .mul => "*="
  | .compound .div => "/="
  | .compound .mod => "%="
  | .compound .add => "+="
  | .compound .sub => "-="
  | .compound .shr => ">>="
  | .compound .shl => "<<="
  | .compound .and_ => "&="
  | .compound .xor => "^="
  | .compound .or_ => "|="

/-- The eleven assignment operators of the grammar. -/
def assignmentOperators : List AssignOp :=
  [.assign, .compound .mul, .compound .div, .compound .mod, .compound .add, .compound .sub,
    .compound .shr, .compound .shl, .compound .and_, .compound .xor, .compound .or_]

/-- Every spelling is distinct. -/
example : (assignmentOperators.map AssignOp.spelling).eraseDups.length = 11 := by decide

/-- [expr.assign]/7: whether the operator is a compound assignment. -/
def AssignOp.isCompound : AssignOp → Bool
  | .assign => false
  | .compound _ => true

/-! ## Result, operand requirements -/

/-- [expr.assign]/1: the result is an lvalue of the type of the left operand,
referring to the left operand; it is a bit-field if the left operand is. -/
def assignResult (lhs : TypedExpr) : TypedExpr := ⟨lhs.ty, .lvalue, lhs.bitfield⟩

/-- [expr.assign]/1: the result is an lvalue referring to the left operand. -/
example : (assignResult (TypedExpr.lvalue (.fundamental .int))).cat = .lvalue := rfl
/-- [expr.assign]/1: a bit-field left operand gives a bit-field result. -/
example : (assignResult ⟨.mk {} (.fundamental .int), .lvalue, true⟩).bitfield = true := rfl

/-- [expr.assign]/1: a modifiable lvalue ([basic.lval]): an lvalue that is
not const-qualified and does not have array type. -/
def isModifiableLvalue (e : TypedExpr) : Bool :=
  e.isLvalue && !e.ty.cv.const && !e.ty.ty.isArray

/-- [expr.assign]/1: all assignment operators require a modifiable lvalue as
their left operand. -/
def modifiableLvalueRequirement (op : AssignOp) (lhs : TypedExpr) : Requirement :=
  ⟨isModifiableLvalue lhs = true, .illFormed⟩

/-- [expr.assign]/7: for `+=` and `-=`, `E1` shall have arithmetic type or be
a pointer to a possibly cv-qualified completely-defined object type; in all
other cases, `E1` shall have arithmetic type. -/
def compoundOperandOk (op : AssignOp) (lhs : TypedExpr) : Bool :=
  match op with
  | .assign => true
  | .compound .add => lhs.ty.ty.isArithmetic || lhs.ty.ty.isPointer
  | .compound .sub => lhs.ty.ty.isArithmetic || lhs.ty.ty.isPointer
  | .compound _ => lhs.ty.ty.isArithmetic

/-- [expr.assign]/7 stated as a requirement. -/
def compoundOperandRequirement (op : AssignOp) (lhs : TypedExpr) : Requirement :=
  ⟨compoundOperandOk op lhs = true, .illFormed⟩

/-! ## Sequencing ([expr.assign]/1) -/

variable {σ tag : Type}

/-- The events of an assignment, in the order the draft requires: the value
computation of the right operand, then of the left operand, then the side
effect (the assignment), then the value computation of the assignment
expression. -/
inductive AssignEvent where
  /-- Value computation of the right operand. -/
  | rightValue
  /-- Value computation of the left operand. -/
  | leftValue
  /-- The assignment side effect itself. -/
  | assignment
  /-- Value computation of the assignment expression. -/
  | resultValue
  deriving Repr, DecidableEq, Inhabited

/-- [expr.assign]/1: the required sequencing as a list of events. -/
def assignOrder : List AssignEvent := [.rightValue, .leftValue, .assignment, .resultValue]

/-- Lifts the tags of an evaluation into a sum with `AssignEvent`, so that the
assignment's own events can be recorded in the same trace. -/
def Eval.relabel (e : Eval σ tag α) : Eval σ (AssignEvent ⊕ tag) α :=
  fun s => let r := e s; ((r.1.1, r.1.2.map Sum.inr), r.2)

/-- Evaluation of an assignment: the right operand is evaluated (its value
computation) before the left operand, the assignment is sequenced after the
value computation of both operands and before the value computation of the
assignment expression. The result is the value of the left operand after the
assignment. -/
def assignEvalRaw (lhs : Eval σ (AssignEvent ⊕ tag) β) (rhs : Eval σ (AssignEvent ⊕ tag) α)
    (store : β → α → β) : Eval σ (AssignEvent ⊕ tag) β :=
  Eval.bind rhs fun v =>
    Eval.bind lhs fun l =>
      Eval.bind (Eval.tell (Sum.inl .assignment)) fun _ => Eval.pure (store l v)

/-- See the sentence above; the operands' own tags are lifted into the sum. -/
def assignEval (lhs : Eval σ tag β) (rhs : Eval σ tag α) (store : β → α → β) :
    Eval σ (AssignEvent ⊕ tag) β :=
  assignEvalRaw (Eval.relabel lhs) (Eval.relabel rhs) store

/-- [expr.assign]/1: the trace of an assignment is the right operand's trace,
then the left operand's, then the assignment event; the right operand is
sequenced before the left operand, and the assignment after both. -/
theorem assignEval_trace (lhs : Eval σ tag β) (rhs : Eval σ tag α) (store : β → α → β) (s : σ) :
    (assignEval lhs rhs store s).1.2 =
      (rhs s).1.2.map Sum.inr ++ (lhs (rhs s).2).1.2.map Sum.inr ++ [Sum.inl .assignment] := by
  simp [assignEval, assignEvalRaw, Eval.bind, Eval.tell, Eval.pure, Eval.relabel]

/-- [expr.assign]/1: the value of the assignment expression is the stored
value of the left operand. -/
theorem assignEval_value (lhs : Eval σ tag β) (rhs : Eval σ tag α) (store : β → α → β) (s : σ) :
    (assignEval lhs rhs store s).1.1 = store (lhs (rhs s).2).1.1 (rhs s).1.1 := by
  simp [assignEval, assignEvalRaw, Eval.bind, Eval.tell, Eval.pure, Eval.relabel]

/-- [expr.assign]/7: `E1 op= E2` is `E1 = E1 op E2` with `E1` evaluated only
once: the left operand is read (once) and the same value is both the left
argument of the operation and the object assigned to. -/
def compoundEval (f : α → α → α) (lhs : Eval σ tag α) (rhs : Eval σ tag α)
    (store : α → α → α) : Eval σ (AssignEvent ⊕ tag) α :=
  assignEval lhs rhs (fun l v => store l (f l v))

/-- [expr.assign]/7 note: the object designated by `E1` is accessed twice
(read and written) but evaluated once: the trace of the compound assignment
contains the left operand's trace once. -/
theorem compoundEval_trace (f : α → α → α) (lhs : Eval σ tag α) (rhs : Eval σ tag α)
    (store : α → α → α) (s : σ) :
    (compoundEval f lhs rhs store s).1.2 =
      (rhs s).1.2.map Sum.inr ++ (lhs (rhs s).2).1.2.map Sum.inr ++ [Sum.inl .assignment] := by
  simp [compoundEval, assignEval_trace]


/-- [expr.assign]/7: the value of `E1 op= E2` is the stored `E1 op E2`. -/
theorem compoundEval_value (f : α → α → α) (lhs : Eval σ tag α) (rhs : Eval σ tag α)
    (store : α → α → α) (s : σ) :
    (compoundEval f lhs rhs store s).1.1 =
      store (lhs (rhs s).2).1.1 (f (lhs (rhs s).2).1.1 (rhs s).1.1) := by
  simp [compoundEval, assignEval_value]

/-- [expr.assign]/7: a left operand tagged with the `leftValue` event is
evaluated exactly once by a compound assignment. -/
def taggedLeft (lhs : Eval σ tag α) : Eval σ (AssignEvent ⊕ tag) α :=
  Eval.bind (Eval.tell (Sum.inl .leftValue)) fun _ => Eval.relabel lhs

/-- Number of occurrences of an assignment event in a trace. -/
def countEvent (e : AssignEvent) : List (AssignEvent ⊕ tag) → Nat
  | [] => 0
  | Sum.inl e' :: l => (e' == e).toNat + countEvent e l
  | _ :: l => countEvent e l

/-- Operand tags contribute no assignment events. -/
theorem countEvent_map_inr (e : AssignEvent) (l : List tag) : countEvent e (l.map Sum.inr) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [countEvent, ih]

theorem countEvent_append (e : AssignEvent) (l m : List (AssignEvent ⊕ tag)) :
    countEvent e (l ++ m) = countEvent e l + countEvent e m := by
  induction l with
  | nil => simp [countEvent]
  | cons x l ih =>
      cases x with
      | inl e' => simp [countEvent, ih, Nat.add_assoc]
      | inr t => simp [countEvent, ih]

theorem compound_left_once (f : α → α → α) (lhs : Eval σ tag α) (rhs : Eval σ tag α)
    (store : α → α → α) (s : σ) :
    countEvent .leftValue
        (assignEvalRaw (taggedLeft lhs) (Eval.relabel rhs) (fun l v => store l (f l v)) s).1.2 = 1 := by
  simp only [assignEvalRaw, Eval.bind, Eval.tell, Eval.pure, taggedLeft]
  rw [countEvent_append, countEvent_append]
  simp only [Eval.relabel]
  rw [countEvent_append, countEvent_map_inr, countEvent_append]
  simp [countEvent, countEvent_map_inr]

/-! ## The stored value ([expr.assign]/3–6) -/

/-- The value stored by a simple assignment. -/
inductive StoredValue (α : Type) where
  /-- The value congruent to `V` ([basic.fundamental]) when the object is of
  integer type. -/
  | congruent (v : α)
  /-- `reinterpret_cast<T>(reinterpret_cast<std::uintptr_t>(V))` when the
  left operand is a volatile glvalue of pointer type `T` and `V` is a
  pointer value not valid in the context of the evaluation. -/
  | uintptrCast (v : α)
  /-- `V` otherwise. -/
  | asIs (v : α)
  deriving Inhabited

/-- [expr.assign]/3: which of the three cases applies for a left operand of
the given type and a right value with the given validity. -/
def storedValueCase (lhs : TypedExpr) (valid : Bool) : StoredValue Unit :=
  if lhs.ty.ty.isIntegral then .congruent ()
  else if lhs.isVolatile && lhs.isGlvalue && lhs.ty.ty.isPointer && !valid then .uintptrCast ()
  else .asIs ()

/-- [expr.assign]/3: for an `int` object, the stored value is congruent to
`V`: the value of `V` modulo `2^N` in the two's complement representation of
width `N` ([basic.fundamental]/4). -/
def congruentValue (N : Nat) (v : Int) : Nat := ((v % 2 ^ N).toNat)

/-- The congruent value is the value of the two's complement representation. -/
example : congruentValue 8 (-1) = 255 := by decide
example : congruentValue 8 300 = 44 := by decide

/-- [expr.assign]/3: a volatile pointer glvalue with an invalid pointer value
gets the `uintptr_t` rewrite; with a valid value it is stored as is. -/
example : storedValueCase (TypedExpr.lvalue (.fundamental .int)) true = .congruent () := by rfl
example : storedValueCase (TypedExpr.lvalue (.pointer (.mk {} (.fundamental .int)))) false =
    .asIs () := rfl
example : storedValueCase ⟨.mk CV.v (.pointer (.mk {} (.fundamental .int))), .lvalue, false⟩ false =
    .uintptrCast () := rfl

/-- [expr.assign]/4: if the right operand is an expression, it is implicitly
converted to the cv-unqualified type of the left operand. -/
def assignTarget (lhs : TypedExpr) : QualType := lhs.ty.removeCV

/-- [expr.assign]/4: the target type is the cv-unqualified type of the left
operand. -/
example : assignTarget ⟨.mk CV.cv (.fundamental .int), .lvalue, false⟩ =
    .mk {} (.fundamental .int) := rfl

/-- [expr.assign]/5: when the left operand is a bit-field that cannot
represent the value of the expression, the resulting value of the bit-field
is implementation-defined. -/
def bitfieldStoreBehavior : BehaviorClass := .implementationDefined

/-- [expr.assign]/6: an assignment whose left operand is of a
volatile-qualified type is deprecated unless the (possibly parenthesized)
assignment is a discarded-value expression or an unevaluated operand. -/
def volatileAssignDeprecated (lhs : TypedExpr) (discarded unevaluated : Bool) : Bool :=
  lhs.isVolatile && !discarded && !unevaluated

/-- [expr.assign]/6 example: `volatile int v; v = 1;` as a discarded-value
expression is not deprecated; `int x = (v = 1);` is. -/
example : volatileAssignDeprecated ⟨.mk CV.v (.fundamental .int), .lvalue, false⟩ true false = false := by
  decide
example : volatileAssignDeprecated ⟨.mk CV.v (.fundamental .int), .lvalue, false⟩ false false = true := by
  decide
example : volatileAssignDeprecated (TypedExpr.lvalue (.fundamental .int)) false false = false := by
  decide

/-- [expr.assign]/8: if the value being stored is read via another object
overlapping the first and the overlap is not exact or the two objects do not
have the same type, the behavior is undefined. -/
def overlapBehavior (exactOverlap sameType : Bool) : BehaviorClass :=
  if exactOverlap && sameType then .defined else .undefined

/-- [expr.assign]/8 examples. -/
example : overlapBehavior true true = .defined := by rfl
example : overlapBehavior false true = .undefined := by rfl
example : overlapBehavior true false = .undefined := by rfl

/-- [expr.assign]/9: the two forms of a braced-init-list on the right-hand
side. -/
inductive BracedRhs where
  /-- Assignment to a scalar of type `T`: `B` shall have at most a single
  element and `x = B` means `x = t` with `T t = B`. -/
  | scalar (_ty : QualType) (elements : List Nat)
  /-- Assignment to an object of class type: `B` is passed as the argument to
  the assignment operator function selected by overload resolution. -/
  | classType (B : List Nat)
  deriving Inhabited

/-- [expr.assign]/9: for a scalar, the braced-init-list shall have at most a
single element. -/
def bracedScalarRequirement (T : QualType) (elements : List Nat) : Requirement :=
  ⟨elements.length ≤ 1, .illFormed⟩

/-- [expr.assign]/9: `a = b = { 1 }` means `a = b = 1`: the invented
temporary `t` is the single element. -/
def bracedScalarValue (elements : List Nat) : Option Nat := elements[0]?

/-- [expr.assign]/9 examples. -/
example : bracedScalarValue [1] = some 1 := by decide
example : (bracedScalarRequirement (.mk {} (.fundamental .int)) [1]).holds := by
  simp [bracedScalarRequirement]
example : ¬(bracedScalarRequirement (.mk {} (.fundamental .int)) [1, 2]).holds := by
  simp [bracedScalarRequirement]

/-! ## Grammar -/

open Grammar

/-- [expr.assign]/1: the assignment operator and compound assignment operators
all group right-to-left (`a = b = c` is `a = (b = c)`). -/
example : groupsRightToLeft rules (rules.find? "assignment-expression").get! = true := by decide
/-- [expr.assign] grammar: the rule has four alternatives, the last being the
operator form. -/
example : (rules.find? "assignment-expression").get!.alts.length = 4 := by decide

end CppStd.Expressions.Part05
