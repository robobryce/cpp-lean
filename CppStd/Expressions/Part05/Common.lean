import CppStd.Core
import CppStd.Grammar

/-!
# Shared vocabulary for [expr.eq]–[expr.const.defns]

Typed expressions, the conversions and overload-resolution facts that this
clause takes from [conv], [expr.type], [over.match] (parameters here, since
those subclauses are owned by other units), an evaluation monad that records
which subexpressions are evaluated and in what order (used for the sequencing
rules), and helpers for reading the draft's grammar rules.
-/

namespace CppStd.Expressions.Part05

open CppStd

/-! ## Typed expressions ([expr.prop]) -/

/-- What the operators of this clause need to know about an operand: its
static type ([expr.prop]/1), its value category ([basic.lval]/1) and whether
it designates a bit-field ([dcl.struct.bitfield]). -/
structure TypedExpr where
  /-- Type of the expression. -/
  ty : QualType
  /-- Value category of the expression. -/
  cat : ValueCategory
  /-- Whether the expression designates a bit-field. -/
  bitfield : Bool := false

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

/-- A prvalue of unqualified type `t`. -/
def prvalue (t : CppType) : TypedExpr := of t .prvalue

/-- An lvalue of unqualified type `t`. -/
def lvalue (t : CppType) : TypedExpr := of t .lvalue

/-- The cv-unqualified type of the expression ([basic.type.qualifier]/1). -/
def unqualified (e : TypedExpr) : QualType := e.ty.removeCV

/-- The cv-qualifiers of the expression's type. -/
def cv (e : TypedExpr) : CV := e.ty.cv

/-- Whether the expression has a volatile-qualified type. -/
def isVolatile (e : TypedExpr) : Bool := e.ty.cv.volatile

/-- Whether the expression's type is (possibly cv-qualified) `T` for a
class type `T`. -/
def isClassType : TypedExpr → Bool
  | ⟨.mk _ (.class_ _), _, _⟩ => true
  | _ => false

/-- Whether the expression's type is (possibly cv-qualified) `void`. -/
def isVoid : TypedExpr → Bool
  | ⟨.mk _ (.fundamental .void), _, _⟩ => true
  | _ => false

/-- Whether both expressions have (possibly differently cv-qualified) class
type, and the class types are the same ([expr.cond]/4: "same class type
(ignoring cv-qualification)"). -/
def sameClassType (a b : TypedExpr) : Bool :=
  match a.ty.ty, b.ty.ty with
  | .class_ c, .class_ c' => c == c'
  | _, _ => false

/-- Glvalues of the same value category ([expr.cond]/3, /5). -/
def sameValueCategory (a b : TypedExpr) : Bool := a.cat == b.cat

end TypedExpr

/-! ## Conversion facts owned by [conv], [expr.type], [over.match] -/

/-! ## Structural equality of types -/

mutual
  /-- Structural equality of `CppType`s ([basic.fundamental]): two types are
  the same type when they have the same shape, the same cv-qualifiers on
  their component types, and their component types are the same. -/
  def beqC : CppType → CppType → Bool
    | .fundamental a, .fundamental b => a == b
    | .pointer q, .pointer q' => beqQ q q'
    | .reference k q, .reference k' q' => (k == k' && beqQ q q')
    | .array q n, .array q' n' => (n == n' && beqQ q q')
    | .function r ps v c q n, .function r' ps' v' c' q' n' =>
        (beqQ r r' && (beqLQ ps ps' && (v == v' && (c == c' && (q == q' && n == n')))))
    | .class_ a, .class_ b => a == b
    | .enum a, .enum b => a == b
    | .memberPointer a q, .memberPointer b q' => (a == b && beqQ q q')
    | _, _ => false

  /-- Structural equality of `QualType`s: same cv-qualifiers and same type. -/
  def beqQ : QualType → QualType → Bool
    | .mk c t, .mk c' t' => (c == c' && beqC t t')

  /-- Pointwise structural equality of type lists. -/
  def beqLQ : List QualType → List QualType → Bool
    | [], [] => true
    | q :: l, q' :: m => (beqQ q q' && beqLQ l m)
    | _, _ => false
end

instance : BEq CppType := ⟨beqC⟩
instance : BEq QualType := ⟨beqQ⟩
instance : BEq (List QualType) := ⟨beqLQ⟩

/-- Equality from the generic `BEq` of a type with decidable equality. -/
theorem eq_of_beq_true {α : Type} [DecidableEq α] (a b : α) (h : (a == b) = true) : a = b :=
  of_decide_eq_true h

mutual
  /-- Two types are the same type when their structural equality holds. -/
  theorem beqC_eq : ∀ (a b : CppType), beqC a b = true → a = b
    | .fundamental x, .fundamental y, h => by rw [eq_of_beq_true x y h]
    | .pointer q, .pointer q', h => by rw [beqQ_eq _ _ h]
    | .reference k q, .reference k' q', h => by
        simp only [beqC, Bool.and_eq_true_iff] at h
        rw [eq_of_beq_true k k' h.1, beqQ_eq _ _ h.2]
    | .array q n, .array q' n', h => by
        simp only [beqC, Bool.and_eq_true_iff] at h
        rw [show n = n' from by simp_all, beqQ_eq _ _ h.2]
    | .function r ps v c q n, .function r' ps' v' c' q' n', h => by
        simp only [beqC, Bool.and_eq_true_iff] at h
        rw [beqQ_eq _ _ h.1, beqLQ_eq _ _ h.2.1, eq_of_beq_true v v' h.2.2.1,
          eq_of_beq_true c c' h.2.2.2.1, show q = q' from by simp_all, eq_of_beq_true n n' h.2.2.2.2.2]
    | .class_ x, .class_ y, h => by rw [eq_of_beq_true x y h]
    | .enum x, .enum y, h => by rw [eq_of_beq_true x y h]
    | .memberPointer a q, .memberPointer b q', h => by
        simp only [beqC, Bool.and_eq_true_iff] at h
        rw [eq_of_beq_true a b h.1, beqQ_eq _ _ h.2]
    | a, b, h => by
        cases a <;> cases b <;> (simp only [beqC, Bool.and_eq_true_iff] at h)
        all_goals first
            | rw [eq_of_beq_true _ _ h]
            | rw [beqQ_eq _ _ h]
            | rw [eq_of_beq_true _ _ h.1, beqQ_eq _ _ h.2]
            | (rename_i e₁ b₁ e₂ b₂; rw [show b₁ = b₂ from by simp_all, beqQ_eq _ _ h.2])
            | (rename_i r₁ ps₁ v₁ c₁ q₁ n₁ r₂ ps₂ v₂ c₂ q₂ n₂
               rw [beqQ_eq _ _ h.1, beqLQ_eq _ _ h.2.1, eq_of_beq_true _ _ h.2.2.1,
                 eq_of_beq_true _ _ h.2.2.2.1, show q₁ = q₂ from by simp_all, eq_of_beq_true _ _ h.2.2.2.2.2])
            | exact Bool.noConfusion h

  /-- Pointwise: two type lists are equal when their structural equality
  holds. -/
  theorem beqLQ_eq : ∀ (a b : List QualType), beqLQ a b = true → a = b
    | [], [], _ => rfl
    | q :: l, q' :: m, h => by
        simp only [beqLQ, Bool.and_eq_true_iff] at h
        rw [beqQ_eq _ _ h.1, beqLQ_eq _ _ h.2]
    | a, b, h => by
        cases a <;> cases b <;> (simp only [beqLQ, Bool.and_eq_true_iff] at h)
        all_goals first
            | rfl
            | rw [beqQ_eq _ _ h.1, beqLQ_eq _ _ h.2]
            | exact Bool.noConfusion h

  /-- Two qualified types are the same type when their structural equality
  holds. -/
  theorem beqQ_eq : ∀ (a b : QualType), beqQ a b = true → a = b
    | .mk c t, .mk c' t', h => by
        simp only [beqQ, Bool.and_eq_true_iff] at h
        rw [eq_of_beq_true c c' h.1, beqC_eq _ _ h.2]
end

mutual
  /-- `beqQ` is reflexive. -/
  theorem beqQ_refl : ∀ q : QualType, beqQ q q = true
    | .mk c t => by simp [beqQ, beqC_refl t]

  /-- `beqC` is reflexive. -/
  theorem beqC_refl : ∀ a : CppType, beqC a a = true
    | .fundamental x => by simp [beqC]
    | .pointer q => by simp [beqC, beqQ_refl q]
    | .reference k q => by simp [beqC, beqQ_refl q]
    | .array q n => by simp [beqC, beqQ_refl q]
    | .function r ps v c q n => by simp [beqC, beqQ_refl r, beqLQ_refl ps]
    | .class_ x => by simp [beqC]
    | .enum x => by simp [beqC]
    | .memberPointer a q => by simp [beqC, beqQ_refl q]

  /-- `beqLQ` is reflexive. -/
  theorem beqLQ_refl : ∀ l : List QualType, beqLQ l l = true
    | [] => rfl
    | q :: l => by simp [beqLQ, beqQ_refl q, beqLQ_refl l]
end

/-- Kind of an implicit conversion sequence that was found
([over.best.ics]/...): a unique sequence, or the ambiguous conversion
sequence. -/
inductive ICSResult where
  /-- A unique implicit conversion sequence can be formed. -/
  | unique
  /-- The ambiguous conversion sequence ([over.best.ics]/...). -/
  | ambiguous
  | none
  deriving Repr, DecidableEq, Inhabited

instance : LE ICSResult where
  le a b := match a, b with
    | .none, _ => true
    | _, .none => false
    | .ambiguous, _ => true
    | _, .ambiguous => false
    | .unique, .unique => true

/-- The conversions of [conv] and the composite types of [expr.type] that the
operators of this clause rely on. They are parameters: the fields state the
properties the draft gives them where this clause needs them. -/
structure ConvParams where
  /-- [conv.lval]/1: lvalue-to-rvalue conversion applied to a glvalue; the
  result is a prvalue of the same type. -/
  lvalueToRvalue : TypedExpr → TypedExpr
  lvalueToRvalue_cat : ∀ e, (lvalueToRvalue e).cat = .prvalue
  lvalueToRvalue_ty : ∀ e, (lvalueToRvalue e).ty = e.ty
  /-- [conv.func]/1: function-to-pointer conversion; the result is a prvalue
  of pointer-to-function type. -/
  functionToPointer : TypedExpr → TypedExpr
  functionToPointer_cat : ∀ e, (functionToPointer e).cat = .prvalue
  functionToPointer_isPtr : ∀ e, ((functionToPointer e).ty.ty.isPointer) = true
  /-- [conv.array]/1: array-to-pointer conversion; the result is a prvalue of
  pointer-to-element type. -/
  arrayToPointer : TypedExpr → TypedExpr
  arrayToPointer_cat : ∀ e, (arrayToPointer e).cat = .prvalue
  arrayToPointer_isPtr : ∀ e, ((arrayToPointer e).ty.ty.isPointer) = true
  /-- [conv.bool]/1: contextual conversion to `bool` of a prvalue. -/
  contextualBool : TypedExpr → Option Bool
  /-- [expr.type]/...: composite pointer type of two pointer (or
  pointer-to-member) types, if one exists. -/
  compositePtrType : QualType → QualType → Option QualType
  compositePtrType_comm : ∀ a b, compositePtrType a b = compositePtrType b a
  compositePtrType_same : ∀ t, (t.ty.isPointer || t.ty.isMemberPointer) → compositePtrType t t = some t
  /-- [expr.arith.conv]/...: usual arithmetic conversions of two arithmetic
  (or unscoped enumeration) operand types; `none` when they do not apply. -/
  uac : QualType → QualType → Option QualType
  uac_comm : ∀ a b, uac a b = uac b a
  /-- [over.best.ics]/...: whether an implicit conversion sequence can be
  formed from an expression to a target type. -/
  ics : TypedExpr → QualType → ICSResult
  /-- [dcl.enum]/7: whether an enumeration type is scoped. -/
  isScopedEnum : EntityId → Bool
  /-- [over.match.oper], [over.built]: the conversions selected by overload
  resolution for a binary operator on operands of different (class-involving)
  types, if resolution succeeds. -/
  overloadBinary : String → TypedExpr → TypedExpr → Option (QualType × QualType)
  /-- [class.copy.elision] is not performed when deciding whether an
  expression is a constant expression ([expr.const.general]/1). -/
  copyElision : Bool

/-- [expr.cond]/4, third bullet: `E2` is a prvalue (or no reference-binding
sequence could be formed) and at least one operand has class type. Whether
`T1` and `T2` are the same class type and whether `T2` is a base class of
`T1` are parameters of the class hierarchy. -/
structure ClassHierarchy where
  /-- Whether class `b` is a base class of class `d` ([class.derived]). -/
  isBaseOf : EntityId → EntityId → Bool
  /-- Whether class `c` is a union ([class]). -/
  isUnion : EntityId → Bool
  deriving Inhabited

namespace ConvParams

variable (P : ConvParams)

/-- Integral type or unscoped enumeration type ([expr.bit.and]/1 etc.). -/
def isIntegralOrUnscopedEnum (P : ConvParams) (q : QualType) : Bool :=
  q.ty.isIntegral || (match q.ty with
    | .enum e => !P.isScopedEnum e
    | _ => false)

/-- Arithmetic type or unscoped enumeration type ([expr.eq]/8). -/
def isArithmeticOrUnscopedEnum (P : ConvParams) (q : QualType) : Bool :=
  q.ty.isArithmetic || (match q.ty with
    | .enum e => !P.isScopedEnum e
    | _ => false)

/-- [expr.eq]/1: the standard conversions applied to an operand of `==` or
`!=`: lvalue-to-rvalue and function-to-pointer always, array-to-pointer when
one of the operands (this one or the other) is a pointer or a null pointer
constant. -/
def eqConvert (P : ConvParams) (e : TypedExpr) (otherIsPtrOrNPC : Bool) : TypedExpr :=
  let e' := P.lvalueToRvalue (P.functionToPointer e)
  if e'.ty.ty.isPointer || otherIsPtrOrNPC then P.arrayToPointer e' else e'

/-- [expr.cond]/7, [expr.throw]/2, [expr.eq]/1: array-to-pointer and
function-to-pointer conversions. -/
def arrayFuncConvert (P : ConvParams) (e : TypedExpr) : TypedExpr :=
  P.arrayToPointer (P.functionToPointer e)

/-- [expr.cond]/4: the target type of an implicit conversion sequence from an
operand expression `E1` to a target related to the type of the operand
expression `E2`: "lvalue reference to T2" if `E2` is an lvalue (formed only if
the reference would bind directly), "rvalue reference to T2" if `E2` is an
xvalue. `none` when `E2` is a prvalue; the remaining cases need the
class-type structure ([expr.cond]/4, third bullet) and are given by
`condTargetClass`. -/
def condTarget (P : ConvParams) (E1 E2 : TypedExpr) : Option QualType :=
  if E2.isLvalue then
    if (P.ics E1 (.mk E2.cv (.reference .lvalue E2.ty))) != .none
      then some (.mk E2.cv (.reference .lvalue E2.ty)) else none
  else if E2.isXvalue then
    if (P.ics E1 (.mk E2.cv (.reference .rvalue E2.ty))) != .none
      then some (.mk E2.cv (.reference .rvalue E2.ty)) else none
  else none

/-- [expr.cond]/4 third bullet, for `E2` a prvalue: the target type is `T2`
if `T1` and `T2` are the same class type and `T2` is at least as cv-qualified
as `T1`; `cv1 T2` if `T2` is a base class of `T1`; otherwise the type `E2`
has after the lvalue-to-rvalue, array-to-pointer and function-to-pointer
conversions. -/
def condTargetClass (P : ConvParams) (H : ClassHierarchy) (E1 E2 : TypedExpr) :
    Option QualType :=
  if E1.isClassType && E2.isClassType then
    if E1.sameClassType E2 then
      if E1.cv ≤ E2.cv then some E2.ty else none
    else if match E1.ty.ty, E2.ty.ty with
      | .class_ d, .class_ b => H.isBaseOf b d
      | _, _ => false
    then some (.mk E1.cv E2.ty.ty)
    else some (P.arrayFuncConvert E2).ty
  else some (P.arrayFuncConvert E2).ty


end ConvParams

/-! ## Evaluation with a trace -/

/-- An evaluation of a subexpression: a transformer of a state `σ` producing a
value and the list of subexpressions (tags) it evaluated, in evaluation
order. -/
abbrev Eval (σ : Type) (tag : Type) (α : Type) := σ → (α × List tag) × σ

namespace Eval

variable {σ tag α β : Type}

/-- A pure value (no subexpression evaluated). -/
def pure (a : α) : Eval σ tag α := fun s => ((a, []), s)

/-- Sequence two evaluations; the trace of the first precedes the trace of the
second. -/
def bind (f : Eval σ tag α) (g : α → Eval σ tag β) : Eval σ tag β := fun s =>
  let ((a, ta), s') := f s
  let ((b, tb), s'') := g a s'
  ((b, ta ++ tb), s'')

/-- Emit one tag. -/
def tell (t : tag) : Eval σ tag Unit := fun s => (((), [t]), s)

/-- Map the value. -/
def map (f : α → β) (e : Eval σ tag α) : Eval σ tag β := fun s =>
  let ((a, t), s') := e s
  ((f a, t), s')

/-- The trace of an evaluation. -/
def trace (e : Eval σ tag α) (s : σ) : List tag := (e s).1.2

/-- The value of an evaluation. -/
def value (e : Eval σ tag α) (s : σ) : α := (e s).1.1

/-- The final state of an evaluation. -/
def state (e : Eval σ tag α) (s : σ) : σ := (e s).2

theorem trace_bind (f : Eval σ tag α) (g : α → Eval σ tag β) (s : σ) :
    trace (bind f g) s = trace f s ++ trace (g (value f s)) (state f s) := rfl

theorem value_bind (f : Eval σ tag α) (g : α → Eval σ tag β) (s : σ) :
    value (bind f g) s = value (g (value f s)) (state f s) := rfl

/-- Every tag produced by the first evaluation comes before every tag of the
second: the first expression is sequenced before the second
([intro.execution]). -/
theorem sequenced (f : Eval σ tag α) (g : α → Eval σ tag β) (s : σ) :
    ∃ l m, trace (bind f g) s = l ++ m ∧ l = trace f s ∧ m = trace (g (value f s)) (state f s) :=
  ⟨_, _, trace_bind f g s, rfl, rfl⟩

/-- `bind` is associative (with the same traces). -/
theorem bind_assoc (f : Eval σ tag α) (g : α → Eval σ tag β) (h : β → Eval σ tag γ) (s : σ) :
    (bind (bind f g) h) s = bind f (fun a => bind (g a) h) s := by
  simp only [bind]; apply Prod.ext <;> simp [List.append_assoc]

end Eval

/-! ## Reading the draft's grammar -/

open Grammar

/-- A binary-operator rule "groups left-to-right" when its recursive
alternative has the nonterminal itself as the left operand and a
*different* nonterminal as the right operand ([expr.eq]/1 etc.). -/
def groupsLeftToRight (r : Rule) : Bool :=
  r.alts.any fun alt =>
    match alt with
    | [.nt n, .t _, .nt m] => n == r.name && m != r.name
    | _ => false

/-- [expr.cond]/1, [expr.assign]/1: a rule "groups right-to-left" when an
alternative ends with a nonterminal that directly derives the rule's own
nonterminal (`assignment-expression` → `conditional-expression`,
`initializer-clause` → `assignment-expression`), so `a ? b : c ? d : e`
groups as `a ? b : (c ? d : e)`. -/
def groupsRightToLeft (g : Grammar) (r : Rule) : Bool :=
  r.alts.any fun alt =>
    match alt.getLast?, alt.head? with
    | some (.nt m), some (.nt n) =>
      m != r.name && n != r.name && (g.find? m).any (·.alts.any (· == [.nt r.name]))
    | _, _ => false

/-- Left-recursive binary chains `((a • b) • c)` built from an operand and a
list of operator/operand pairs; the shape a left-grouping rule gives to a
derivation of `a • b • c`. -/
inductive Chain (op α : Type) where
  /-- A lone operand. -/
  | leaf (a : α)
  /-- A left operand (itself a chain), an operator and a right operand. -/
  | node (l : Chain op α) (o : op) (a : α)
  deriving Repr, DecidableEq, Inhabited

namespace Chain

variable {op α : Type}

variable {op α : Type}

/-- Extend a chain `acc` with further operator/operand pairs. -/
def buildFrom : Chain op α → List (op × α) → Chain op α
  | acc, [] => acc
  | acc, (o, b) :: rest => buildFrom (.node acc o b) rest

/-- Build a chain by folding the pairs from the left: `build a [(⊕, b), (⊗, c)]`
is `((a ⊕ b) ⊗ c)`. -/
def build (a : α) (rest : List (op × α)) : Chain op α :=
  buildFrom (.leaf a) rest

@[simp] theorem buildFrom_nil (acc : Chain op α) : buildFrom acc [] = acc := rfl
@[simp] theorem buildFrom_cons (acc : Chain op α) (o : op) (b : α) (rest : List (op × α)) :
    buildFrom acc ((o, b) :: rest) = buildFrom (.node acc o b) rest := rfl
@[simp] theorem build_cons (a : α) (o : op) (b : α) (rest : List (op × α)) :
    build a ((o, b) :: rest) = buildFrom (.node (.leaf a) o b) rest := rfl

/-- Evaluate a chain with a left-associative operator. -/
def eval (f : α → op → α → α) : Chain op α → α
  | .leaf a => a
  | .node l o a => f (eval f l) o a

/-- Evaluating a chain is folding the operator from the left. -/
theorem eval_buildFrom (f : α → op → α → α) (acc : Chain op α) (rest : List (op × α)) :
    eval f (buildFrom acc rest) = rest.foldl (fun x p => f x p.1 p.2) (eval f acc) := by
  induction rest generalizing acc with
  | nil => simp
  | cons h t ih =>
    obtain ⟨o, b⟩ := h
    simp [buildFrom, eval, ih, List.foldl_cons]

theorem eval_build (f : α → op → α → α) (a : α) (rest : List (op × α)) :
    eval f (build a rest) = rest.foldl (fun x p => f x p.1 p.2) a := by
  simp [build, eval_buildFrom, eval]

/-- A left-grouping binary rule parses `a o₁ b o₂ c` as `(a o₁ b) o₂ c`, never
as `a o₁ (b o₂ c)`. -/
theorem build_two (f : α → op → α → α) (a b c : α) (o₁ o₂ : op) :
    eval f (build a [(o₁, b), (o₂, c)]) = f (f a o₁ b) o₂ c := by
  simp [build, eval]

end Chain


/-! ## Checks on the draft's grammar -/

open Grammar

/- [expr.eq]/1: `==` and `!=` group left-to-right. -/
#guard groupsLeftToRight (rules.find? "equality-expression").get!
/- [expr.bit.and]/1, [expr.xor]/1, [expr.or]/1: `&`, `^`, `|` group left-to-right. -/
#guard groupsLeftToRight (rules.find? "and-expression").get!
#guard groupsLeftToRight (rules.find? "exclusive-or-expression").get!
#guard groupsLeftToRight (rules.find? "inclusive-or-expression").get!
/- [expr.log.and]/1, [expr.log.or]/1: `&&`, `||` group left-to-right. -/
#guard groupsLeftToRight (rules.find? "logical-and-expression").get!
#guard groupsLeftToRight (rules.find? "logical-or-expression").get!
/- [expr.cond]/1: conditional expressions group right-to-left. -/
#guard groupsRightToLeft rules (rules.find? "conditional-expression").get!
/- [expr.assign]/1: assignment groups right-to-left. -/
#guard groupsRightToLeft rules (rules.find? "assignment-expression").get!
/- [expr.comma]/1: the comma operator groups left-to-right. -/
#guard groupsLeftToRight (rules.find? "expression").get!

end CppStd.Expressions.Part05
