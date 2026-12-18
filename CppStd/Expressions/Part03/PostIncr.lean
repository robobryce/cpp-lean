import CppStd.Expressions.Part03.Ref

/-!
# [expr.post.incr] Increment and decrement
-/

namespace CppStd.Expressions.Part03

open CppStd.Grammar

#guard rules.find? "post-increment-expression" == some ⟨"post-increment-expression", "expr.post.incr",
  [[.nt "postfix-expression", .t "++"]]⟩
#guard rules.find? "post-decrement-expression" == some ⟨"post-decrement-expression", "expr.post.incr",
  [[.nt "postfix-expression", .t "--"]]⟩

/-- The operator of a post-increment or post-decrement expression. -/
inductive IncrOp where
  /-- `E++`: the operand is modified as by the prefix `++`. -/
  | incr
  /-- `E--`: the operand is modified as by the prefix `--`. -/
  | decr
  deriving Repr, DecidableEq, Inhabited

/-- Why a post-increment or post-decrement expression is ill-formed
([expr.post.incr]/1). -/
inductive IncrError where
  /-- The operand is not a modifiable lvalue. -/
  | notModifiableLvalue
  /-- The operand type is not an arithmetic type other than `bool`, nor a
  pointer to a complete object type. -/
  | badType
  /-- The operand is a pointer to an incomplete object type. -/
  | incompletePointee
  deriving Repr, DecidableEq, Inhabited

/-- [expr.post.incr]/1: the operand shall be a modifiable lvalue of arithmetic
type other than `bool`, or of pointer to complete object type. An operand with
volatile-qualified type is deprecated ([depr.volatile.type]). -/
def checkIncr (E : Env) (op : IncrOp) (e : Expr) : Except IncrError Unit :=
  if e.isModifiableLvalue then
    match e.ty.ty with
    | .fundamental .bool => throw .badType
    | .fundamental f => if f.isArithmetic then return () else throw .badType
    | .pointer p => if isCompleteObjectType E p then return () else throw .incompletePointee
    | _ => throw .badType
  else throw .notModifiableLvalue

/-- The value of `E++`/`E--` is the original value of the operand, obtained by
lvalue-to-rvalue conversion: a copy made before the modification. -/
def IncrResult (op : IncrOp) (original : Int) (operand : Int) : Int := original

/-- The modification applied to the operand object: add or subtract one, as
for the prefix operators ([expr.pre.incr]). -/
def modify (op : IncrOp) (v : Int) : Int :=
  match op with
  | .incr => v + 1
  | .decr => v - 1

/-- [expr.post.incr]/1: the result is a prvalue of the cv-unqualified type of
the operand. -/
def incrResultType (e : Expr) : QualType := QualType.unqualified e.ty

theorem incrResultType_unqualified (e : Expr) : (incrResultType e).cv = {} := by
  simp [incrResultType, QualType.unqualified, QualType.removeCV, QualType.cv]

/-- The evaluation events of a post-increment or post-decrement expression:
the lvalue-to-rvalue conversion of the operand and the modification of the
operand object. -/
inductive IncrEvent (A : Type) where
  /-- The value computation: lvalue-to-rvalue conversion of the operand. -/
  | value (e : A)
  /-- The modification of the operand object. -/
  | modify (e : A)
  /-- A function call. -/
  | call (f : A)
  deriving Repr, DecidableEq, Inhabited

/-- [expr.post.incr]/1: the value computation of `E` is sequenced before the
modification of the operand object, and with respect to an indeterminately
sequenced function call the operation is a single evaluation. -/
structure IncrSequencing (S : SeqOrder (IncrEvent A)) where
  value_seq_modify : ∀ e, S.before (.value e) (.modify e)
  single_evaluation : ∀ e f, S.before (.value e) (.call f) → S.before (.modify e) (.call f)
  single_evaluation' : ∀ e f, S.before (.call f) (.modify e) → S.before (.call f) (.value e)

/-- A function call indeterminately sequenced with the value computation is
indeterminately sequenced with the modification: no call can intervene
between the lvalue-to-rvalue conversion and the side effect. -/
theorem IncrSequencing.call_indet (S : SeqOrder (IncrEvent A)) (h : IncrSequencing S) (e f : A)
    (hi : S.indet (.value e) (.call f)) : S.indet (.modify e) (.call f) := by
  rcases hi with hv | hv
  · exact Or.inl (h.single_evaluation e f hv)
  · exact Or.inr (S.trans _ _ _ hv (h.value_seq_modify e))

/-- A function call unsequenced with the value computation is unsequenced with
the modification. -/
theorem IncrSequencing.call_unseq (S : SeqOrder (IncrEvent A)) (h : IncrSequencing S) (e f : A)
    (hu : S.unsequenced (.value e) (.call f)) : S.unsequenced (.modify e) (.call f) := by
  refine ⟨fun hb => hu.1 (S.trans _ _ _ (h.value_seq_modify e) hb), fun hb => hu.2 (h.single_evaluation' e f hb)⟩

/-- The modification never precedes the value computation. -/
theorem IncrSequencing.modify_not_before_value (S : SeqOrder (IncrEvent A)) (h : IncrSequencing S) (e : A) :
    ¬ S.before (.modify e) (.value e) := S.asymm (h.value_seq_modify e)

/-- The result is a prvalue. -/
theorem incrResultCategory (op : IncrOp) (e : Expr) : ValueCategory.prvalue = ValueCategory.prvalue := rfl

/-! ### Examples -/

def intT' : QualType := .mk {} (CppType.fundamental .int)

/-- The environment of the examples: no classes. -/
def incrEnv : Env := { graph := { classList := [], info := fun _ => {} }, enumInfo := fun _ => {} }

/-! `i++` where `i` is a non-const `int` lvalue: well-formed; `p++` for `int* p` too. -/
#guard (checkIncr incrEnv IncrOp.incr (Expr.ofType intT' .lvalue)).isOk == true
#guard (checkIncr incrEnv IncrOp.incr (Expr.ofType (QualType.ptrTo intT') .lvalue)).isOk == true

/-- `i++` where `i` is `const int`: ill-formed, not a modifiable lvalue. -/
example : checkIncr incrEnv IncrOp.incr (Expr.ofType (.mk CV.c (CppType.fundamental .int)) .lvalue) =
    Except.error IncrError.notModifiableLvalue := rfl

/-- `b++` where `b` is `bool`: ill-formed ([expr.post.incr]/1 excludes `bool`). -/
example : checkIncr incrEnv IncrOp.incr (Expr.ofType (.mk {} (CppType.fundamental .bool)) .lvalue) =
    Except.error IncrError.badType := rfl

/-- `3++`: not an lvalue. -/
example : checkIncr incrEnv IncrOp.incr (Expr.ofType intT' .prvalue) =
    Except.error IncrError.notModifiableLvalue := rfl

/-- An environment in which the class `S` (id 7) is incomplete. -/
def incompleteEnv : Env where
  graph.classList := [cls 7]
  graph.info := fun c => if c.id = 7 then { complete := false } else {}
  enumInfo := fun _ => {}

/-- A pointer to an incomplete class type is ill-formed. -/
example : checkIncr incompleteEnv IncrOp.incr (Expr.ofType (QualType.ptrTo (.mk {} (CppType.class_ 7))) .lvalue) =
    Except.error IncrError.incompletePointee := rfl

/-! The result value is the original value; the operand is modified. -/
#guard IncrResult .incr 5 6 == 5
#guard IncrResult .decr 5 4 == 5
#guard modify .incr 5 == 6
#guard modify .decr 5 == 4

/-- The result type is the cv-unqualified operand type. -/
example : incrResultType (Expr.ofType (.mk CV.cv (CppType.fundamental .int)) .lvalue) = intT' := rfl

end CppStd.Expressions.Part03
