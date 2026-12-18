import CppStd.Expressions.Part02.Prim

/-!
# [expr.prim.id.general] Names: general
-/

namespace CppStd.Expressions.Part02

/-! ## Grammar -/

/-- The forms of `id-expression` ([expr.prim.id.general]). -/
inductive IdExprKind where
  /-- `unqualified-id` -/
  | unqualified
  /-- `qualified-id` -/
  | qualified
  /-- `pack-index-expression` -/
  | packIndex
  deriving Repr, DecidableEq, Inhabited

def IdExprKind.grammar : IdExprKind → List CppStd.Grammar.Sym
  | .unqualified => [CppStd.Grammar.Sym.nt "unqualified-id"]
  | .qualified => [CppStd.Grammar.Sym.nt "qualified-id"]
  | .packIndex => [CppStd.Grammar.Sym.nt "pack-index-expression"]

def IdExprKind.witnesses : List IdExprKind := [.unqualified, .qualified, .packIndex]

theorem IdExprKind.witnesses_grammar :
    IdExprKind.witnesses.map IdExprKind.grammar = CppStd.Grammar.rule_expressions_1.alts := rfl

/-- The `id-expression` rule consists of exactly the three forms of `IdExprKind`. -/
theorem idExprKind_covers_rule : CoversRule IdExprKind.grammar CppStd.Grammar.rule_expressions_1 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [← IdExprKind.witnesses_grammar] at ha
    obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
    exact ⟨x, hx⟩
  · intro x
    cases x <;> simp only [IdExprKind.grammar] <;> decide

/-- [expr.prim.id.general]/1: an id-expression is a (restricted) primary
expression; it can appear after `.` and `->` ([expr.ref]). -/
def IdExprKind.toPrimary (e : ExprInfo) : PrimaryExpr := .id e

/-! ## [expr.prim.id.general]/2: implicit transformation to a class member access -/

/-- The facts about an id-expression `E` that the transformation rule of
[expr.prim.id.general]/2 depends on. -/
structure IdExprFacts where
  /-- `E` denotes a non-static non-type member of some class `C` (given by
  `memberClass`) at a point where the current class is `currentClass`. -/
  denotesNonStaticNonTypeMember : Bool
  memberClass : Option EntityId
  currentClass : Option EntityId
  /-- `E` is potentially evaluated ([defns.potentially.evaluated]). -/
  potentiallyEvaluated : Bool
  /-- `C` is `X` or a base class of `X`. -/
  memberClassIsCurrentOrBase : Bool
  /-- `E` is the id-expression of a class-member-access-expression. -/
  isClassMemberAccessId : Bool
  /-- `E` is the id-expression of a reflect-expression ([expr.reflect]). -/
  isReflectExprId : Bool
  /-- `E` is a qualified-id. -/
  isQualified : Bool
  /-- `E` is the un-parenthesized operand of the unary `&` operator. -/
  isUnparenthesizedOperandOfAmpersand : Bool
  /-- `E` occurs in the predicate of a precondition assertion of a constructor
  of `X` or a postcondition assertion of a destructor of `X`. -/
  inCtorPreOrDtorPost : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.id.general]/2: whether `E` is transformed into the
class-member-access-expression `(*this).E`. -/
def transformedToMemberAccess (f : IdExprFacts) : Bool :=
  f.denotesNonStaticNonTypeMember && f.currentClass.isSome &&
  (f.potentiallyEvaluated || f.memberClassIsCurrentOrBase) &&
  !f.isClassMemberAccessId && !f.isReflectExprId &&
  !(f.isQualified && f.isUnparenthesizedOperandOfAmpersand)

/-- A tiny expression AST, enough to express the transformation `E ↦ (*this).E`
and the rewriting of [expr.prim.id.general]/3. -/
inductive Expr where
  /-- An id-expression (or a member name). -/
  | id (name : String)
  /-- `this` -/
  | this
  /-- `*E` -/
  | deref (e : Expr)
  /-- `E.name` -/
  | memberAccess (obj : Expr) (name : String)
  /-- `(E)` -/
  | paren (e : Expr)
  deriving Repr, DecidableEq, Inhabited

/-- The transformation: `E` becomes `(*this).E`. -/
def transformToMemberAccess (E : Expr) : Expr :=
  .memberAccess (.deref .this) (match E with | .id n => n | .paren (.id n) => n | _ => "")

theorem transformToMemberAccess_shape (n : String) :
    transformToMemberAccess (.id n) = .memberAccess (.deref .this) n := rfl

/-- The transformation does not apply in the template definition context
([temp.dep.type]). -/
def transformationApplies (f : IdExprFacts) (inTemplateDefinitionContext : Bool) : Bool :=
  transformedToMemberAccess f && !inTemplateDefinitionContext

/-- If the transformation occurs in the predicate of a precondition assertion
of a constructor of `X` or a postcondition assertion of a destructor of `X`,
the expression is ill-formed: a diagnostic is required. As the draft's example
(`pre(sizeof(b) > 0)` is well-formed "because `b` is not potentially
evaluated") shows, the rule concerns occurrences that are potentially
evaluated. -/
def transformationIllFormed (f : IdExprFacts) : Requirement :=
  { holds := !(transformedToMemberAccess f && f.potentiallyEvaluated && f.inCtorPreOrDtorPost)
    onViolation := .illFormed }

theorem transformationIllFormed_violation (f : IdExprFacts)
    (h : (transformedToMemberAccess f && f.potentiallyEvaluated && f.inCtorPreOrDtorPost) = true) :
    (transformationIllFormed f).holds = false := by
  simp only [transformationIllFormed, h, Bool.not_true]

/-- A requirement that holds imposes no diagnostic. -/
theorem transformationIllFormed_holds (f : IdExprFacts) (h : (transformationIllFormed f).holds = true) :
    ¬ ((transformedToMemberAccess f && f.potentiallyEvaluated && f.inCtorPreOrDtorPost) = true) := by
  intro hc
  rw [transformationIllFormed_violation f hc] at h; exact absurd h (by simp)

/-! [expr.prim.id.general]/2 example, `struct C { bool b; C() pre(b)
pre(&this->b) pre(sizeof(b) > 0); }` -/
namespace TransformationExample


/-- The facts for `b` in `pre(b)`: denotes the non-static data member `b` of
`C`, the current class is `C`, potentially evaluated, not a member access. -/
def factsB : IdExprFacts :=
  { denotesNonStaticNonTypeMember := true, memberClass := some ⟨1⟩, currentClass := some ⟨1⟩,
    potentiallyEvaluated := true, memberClassIsCurrentOrBase := true,
    isClassMemberAccessId := false, isReflectExprId := false, isQualified := false,
    isUnparenthesizedOperandOfAmpersand := false, inCtorPreOrDtorPost := true }

/-- `b` is transformed to `(*this).b`. -/
example : transformedToMemberAccess factsB = true := by decide
/-- ... which in the precondition of the constructor `C()` is an error. -/
example : ¬ (transformationIllFormed factsB).holds := by
  simp [transformationIllFormed, transformedToMemberAccess, factsB]

/-- `&this->b`: the id-expression `b` is that of a class-member-access-expression. -/
def factsAccess : IdExprFacts := { factsB with isClassMemberAccessId := true }

/-- OK: no transformation. -/
example : transformedToMemberAccess factsAccess = false := by decide

/-- `sizeof(b) > 0`: `b` is not potentially evaluated, so the transformed
`(*this).b` is not ill-formed in the constructor's precondition. -/
example : (transformationIllFormed { factsB with potentiallyEvaluated := false }).holds := by
  simp [transformationIllFormed, transformedToMemberAccess, factsB]

end TransformationExample

/-- A class member access `x.m` naming a member of class `C` is ill-formed
if the class of `x` is neither `C` nor derived from `C` ([expr.ref]); the
note of [expr.prim.id.general]/2 records that this makes the transformed
expression ill-formed when `C` is neither the current class nor its base. -/
def classMemberAccessOk (objectClass : Option EntityId) (memberClass : EntityId)
    (isSameOrDerivedFrom : EntityId → EntityId → Bool) : Bool :=
  match objectClass with
  | some o => isSameOrDerivedFrom o memberClass
  | none => false

/-- If the id-expression occurs within a static or explicit object member
function, the class member access is ill-formed (there is no `*this`). -/
def transformedAccessInMemberFunction (f : IdExprFacts) (kind : MemberFunctionKind) : Bool :=
  !(transformedToMemberAccess f && kind != .implicitObject)

example : transformedAccessInMemberFunction TransformationExample.factsB .static = false := by decide
example : transformedAccessInMemberFunction TransformationExample.factsB .implicitObject = true := by decide

/-! ## [expr.prim.id.general]/3: variant members of anonymous unions -/

/-- A member designation `o.x`, `N::x`, ... as a path of names from the
lookup context to the member. -/
def MemberPath := List String

/-- Insert `u` immediately before the last name of a nonempty path. -/
def insertBeforeLast (u : String) : List String → List String
  | [] => []
  | [a] => [u, a]
  | a :: rest => a :: insertBeforeLast u rest

theorem insertBeforeLast_nil (u : String) : insertBeforeLast u [] = [] := rfl
theorem insertBeforeLast_singleton (u a : String) : insertBeforeLast u [a] = [u, a] := rfl
theorem insertBeforeLast_cons_cons (u a b : String) (rest : List String) :
    insertBeforeLast u (a :: b :: rest) = a :: insertBeforeLast u (b :: rest) := rfl

theorem insertBeforeLast_ne_nil (u : String) : ∀ {l : List String}, l ≠ [] → insertBeforeLast u l ≠ [] := by
  intro l
  induction l with
  | nil => intro h; contradiction
  | cons a rest ih =>
    match rest with
    | [] => intro _; rw [insertBeforeLast_singleton]; exact List.cons_ne_nil _ _
    | b :: rest' =>
      intro _
      rw [insertBeforeLast_cons_cons]
      exact List.cons_ne_nil _ _

theorem insertBeforeLast_length (u : String) : ∀ {l : List String}, l ≠ [] →
    (insertBeforeLast u l).length = l.length + 1 := by
  intro l
  induction l with
  | nil => intro h; contradiction
  | cons a rest ih =>
    match rest with
    | [] => intro _; simp [insertBeforeLast_singleton]
    | b :: rest' =>
      intro _
      rw [insertBeforeLast_cons_cons]
      simp only [List.length_cons]
      rw [ih (by simp)]
      simp only [List.length_cons]

theorem insertBeforeLast_getLast? (u : String) (l : List String) :
    (insertBeforeLast u l).getLast? = l.getLast? := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    match rest with
    | [] => simp [insertBeforeLast_singleton]
    | b :: rest' =>
      rw [insertBeforeLast_cons_cons,
        List.getLast?_cons_of_ne_nil (insertBeforeLast_ne_nil u (by simp)), ih,
        List.getLast?_cons_cons]

/-- The position of the inserted name: everything before it is the original
path minus its last name. -/
theorem insertBeforeLast_init (u : String) : ∀ {l : List String}, l ≠ [] →
    ∃ p, insertBeforeLast u l = p ++ [u] ++ l.getLast?.toList ∧
      p ++ l.getLast?.toList = l := by
  intro l
  induction l with
  | nil => intro h; contradiction
  | cons a rest ih =>
    match rest with
    | [] =>
      intro _
      exact ⟨[], rfl, rfl⟩
    | b :: rest' =>
      intro _
      obtain ⟨p, hp, hp'⟩ := ih (by simp)
      refine ⟨a :: p, ?_, ?_⟩
      · rw [insertBeforeLast_cons_cons, hp]; simp
      · simp [hp']

/-- [expr.prim.id.general]/3: if the anonymous union `U` is a non-static data
member, `E` refers to `M` as a member of the lookup context of the terminal
name of `E`; otherwise `E` is a class member access designating `M` of the
anonymous union variable for `U`. In both cases `u` (the union member or
variable) is inserted in front of the terminal name: `o.x` is `o.u.x` and
`N::x` is `N::u.x`. -/
def rewriteVariantMember (path : MemberPath) (u : String) : MemberPath :=
  insertBeforeLast u path

theorem rewriteVariantMember_length {path : MemberPath} (u : String) (h : path ≠ []) :
    (rewriteVariantMember path u).length = path.length + 1 := insertBeforeLast_length u h

theorem rewriteVariantMember_terminal (path : MemberPath) (u : String) :
    (rewriteVariantMember path u).getLast? = path.getLast? := insertBeforeLast_getLast? u path

/-- Example: `o.x` is interpreted as `o.u.x`. -/
example : rewriteVariantMember ["o", "x"] "u" = ["o", "u", "x"] := rfl
/-- Example: `N::x` is interpreted as `N::u.x`. -/
example : rewriteVariantMember ["N", "x"] "u" = ["N", "u", "x"] := rfl
/-- The terminal name is preserved. -/
example : (rewriteVariantMember ["o", "x"] "u").getLast? = some "x" := by decide

/-- Under the second interpretation `E` no longer denotes a non-static data
member: the path to the member now goes through the union variable. -/
theorem rewriteVariantMember_not_nil {path : MemberPath} (u : String) (h : path ≠ []) :
    rewriteVariantMember path u ≠ [] := insertBeforeLast_ne_nil u h

/-- The inserted union name sits right before the terminal name. -/
theorem rewriteVariantMember_init {path : MemberPath} (u : String) (h : path ≠ []) :
    ∃ p, rewriteVariantMember path u = p ++ [u] ++ path.getLast?.toList ∧
      p ++ path.getLast?.toList = path :=
  insertBeforeLast_init u h

/-! ## [expr.prim.id.general]/4: uses of expressions designating non-static members -/

/-- The syntactic position of an id-expression or splice-expression designating
a non-static data member or implicit object member function. -/
inductive MemberUseContext where
  /-- The expression is the object expression of a class member access. -/
  | objectExpression
  /-- The expression is the member of a class member access whose object
  expression refers to the member's class (`true`) or a class derived from it
  (`true`), or neither (`false`). -/
  | memberAccess (objectRefersToMembersClassOrDerived : Bool)
  /-- The expression is the operand of the unary `&` operator forming a
  pointer to member. -/
  | pointerToMember
  /-- The expression is an unevaluated operand ([term.unevaluated.operand]). -/
  | unevaluatedOperand
  /-- Any other use. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.id.general]/4: an expression designating a non-static data
member (`isDataMember`) or an implicit object member function can only be used
as part of a class member access, to form a pointer to member, or (data members
only) in an unevaluated operand. -/
def memberUseOk (isDataMember : Bool) (c : MemberUseContext) : Bool :=
  match c with
  | .objectExpression => false
  | .memberAccess ok => ok
  | .pointerToMember => true
  | .unevaluatedOperand => isDataMember
  | .other => false

/-- Example ([expr.prim.id.general]/4): `sizeof(S::m)` and `sizeof(S::m + 42)`
are OK (unevaluated), `int S::*k = &[:^^S::m:]` is OK (pointer to member). -/
example : memberUseOk true (.unevaluatedOperand) = true := by decide
example : memberUseOk false (.unevaluatedOperand) = false := by decide
example : memberUseOk true .pointerToMember = true := by decide
example : memberUseOk true .other = false := by decide
/-- `x.m` where `x` is of an unrelated class type is ill-formed. -/
example : memberUseOk true (.memberAccess false) = false := by decide

/-- Every permitted use is one of the three listed. -/
theorem memberUseOk_iff (isDataMember : Bool) (c : MemberUseContext) :
    memberUseOk isDataMember c = true ↔
      (∃ ok, c = MemberUseContext.memberAccess ok ∧ ok = true) ∨ c = .pointerToMember ∨
        (isDataMember = true ∧ c = .unevaluatedOperand) := by
  cases c <;> simp [memberUseOk]

/-! ## [expr.prim.id.general]/5 -/

/-- The operand position of a splice-expression designating a direct base
class relationship: it shall appear only as the second operand of a class
member access ([expr.ref]). -/
inductive SpliceOperandPosition where
  /-- Second operand of `.` or `->`. -/
  | classMemberAccessSecondOperand
  /-- Any other position (first operand, operand of another operator, ...). -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.id.general]/5. -/
def directBaseSpliceUseOk : SpliceOperandPosition → Bool
  | .classMemberAccessSecondOperand => true
  | .other => false

theorem directBaseSpliceUseOk_iff (p : SpliceOperandPosition) :
    directBaseSpliceUseOk p = true ↔ p = .classMemberAccessSecondOperand := by
  cases p <;> simp [directBaseSpliceUseOk]

/-! ## [expr.prim.id.general]/6: overload sets -/

/-- [expr.prim.id.general]/6, [over.match], [over.over]: an id-expression that
denotes an overload set names the unique function selected by overload
resolution. -/
structure OverloadResolution (F : Type) where
  /-- The declarations the id-expression denotes. -/
  overloadSet : List F
  /-- The function overload resolution selects. -/
  selected : F
  /-- The selected function is in the overload set, and it is the only one
  selected: overload resolution is unique. -/
  selects : selected ∈ overloadSet
  /-- Constraints ([temp.constr.decl]) of the selected function are
  satisfied: a function with a trailing requires-clause whose constraint is
  not satisfied is never selected, neither for a call, for taking its address
  nor in `decltype`. -/
  constraintsSatisfied : Bool

/-- [expr.prim.id.general]/6: the result of an id-expression denoting an
overload set is the selected function, provided overload resolution succeeds. -/
def resolveOverloadSet [DecidableEq F] (r : OverloadResolution F) (f : F) : Bool :=
  r.selected == f && r.constraintsSatisfied && r.overloadSet.contains r.selected

/-- A function `g` with unsatisfied constraints (e.g. `requires false`) is never selected. -/
theorem neverSelectedWhenUnsatisfied [DecidableEq F] (r : OverloadResolution F) (g : F)
    (h : r.constraintsSatisfied = false) : resolveOverloadSet r g = false := by
  simp [resolveOverloadSet, h]

end CppStd.Expressions.Part02
