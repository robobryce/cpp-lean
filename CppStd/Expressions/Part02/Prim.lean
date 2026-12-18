import CppStd.Expressions.Part02.Basic
import CppStd.Grammar

/-!
# [expr.prim] Primary expressions: grammar, literals, `this`, parentheses
-/

namespace CppStd.Expressions.Part02

/-! ## Grammar coverage -/

/-- The AST `α` covers the grammar rule `r` via `f` when every alternative of
the rule is the image of exactly one AST constructor and every image is an
alternative of the rule: the AST and the grammar describe the same forms. -/
def CoversRule {α : Type} (f : α → List CppStd.Grammar.Sym) (r : CppStd.Grammar.Rule) : Prop :=
  (∀ a ∈ r.alts, ∃ x, f x = a) ∧ ∀ x, f x ∈ r.alts


/-! ## [expr.prim.grammar] -/

/-- Kinds of literal as far as [expr.prim.literal]/1 discriminates them. -/
inductive LiteralKind where
  /-- `string-literal` ([lex.string]). -/
  | stringLiteral
  /-- `user-defined-literal` ([lex.ext]); the value category is that of the
  corresponding operator call expression. -/
  | userDefinedLiteral (callCategory : ValueCategory)
  /-- Any other literal ([lex.literal]): integer, character, floating-point,
  boolean, `nullptr`. -/
  | ordinaryLiteral
  deriving DecidableEq, Inhabited

/-- The eight alternatives of `primary-expression`
([expr.prim.grammar]), each carrying the static information ([expr.type],
[basic.lval]) the draft attaches to it. -/
inductive PrimaryExpr where
  /-- `literal` -/
  | literal (k : LiteralKind) (ty : QualType)
  /-- `this`; the type is the one determined by [expr.prim.this]. -/
  | this (pointee : QualType)
  /-- `( expression )` -/
  | paren (e : ExprInfo)
  /-- `id-expression` -/
  | id (e : ExprInfo)
  /-- `lambda-expression`; the type is the closure type. -/
  | lambda (closureType : EntityId)
  /-- `fold-expression` -/
  | fold (e : ExprInfo)
  /-- `requires-expression` -/
  | requires
  /-- `splice-expression` -/
  | splice (e : ExprInfo)
  deriving Inhabited

/-- The grammar alternative each `PrimaryExpr` constructor represents. -/
def PrimaryExpr.grammar : PrimaryExpr → List CppStd.Grammar.Sym
  | .literal .. => [CppStd.Grammar.Sym.nt "literal"]
  | .this .. => [CppStd.Grammar.Sym.t "this"]
  | .paren .. => [CppStd.Grammar.Sym.t "(", CppStd.Grammar.Sym.nt "expression", CppStd.Grammar.Sym.t ")"]
  | .id .. => [CppStd.Grammar.Sym.nt "id-expression"]
  | .lambda .. => [CppStd.Grammar.Sym.nt "lambda-expression"]
  | .fold .. => [CppStd.Grammar.Sym.nt "fold-expression"]
  | .requires => [CppStd.Grammar.Sym.nt "requires-expression"]
  | .splice .. => [CppStd.Grammar.Sym.nt "splice-expression"]

/-- One witness per constructor of `PrimaryExpr`. -/
def PrimaryExpr.witnesses : List PrimaryExpr :=
  [.literal .ordinaryLiteral default, .this default, .paren default, .id default,
    .lambda default, .fold default, .requires, .splice default]

/-- The images of the witnesses, in order, are the alternatives of the
generated grammar rule. -/
theorem PrimaryExpr.witnesses_grammar' :
    PrimaryExpr.witnesses.map PrimaryExpr.grammar = CppStd.Grammar.rule_expressions_0.alts := rfl

/-- [expr.prim.grammar]: the `primary-expression` rule has exactly the eight
alternatives represented by `PrimaryExpr`. -/
theorem primaryExpr_covers_rule :
    CoversRule PrimaryExpr.grammar CppStd.Grammar.rule_expressions_0 := by
  constructor
  · intro a ha
    rw [← PrimaryExpr.witnesses_grammar'] at ha
    obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
    exact ⟨x, hx⟩
  · intro x
    cases x <;> simp only [PrimaryExpr.grammar] <;> decide

/-! ## [expr.prim.literal] -/

/-- [expr.prim.literal]/1: the value category of a literal. A string-literal
is an lvalue designating the corresponding string literal object
([lex.string]); a user-defined-literal has the value category of the operator
call it stands for ([lex.ext]); any other literal is a prvalue. -/
def LiteralKind.category : LiteralKind → ValueCategory
  | .stringLiteral => .lvalue
  | .userDefinedLiteral c => c
  | .ordinaryLiteral => .prvalue

/-- The type of a literal is determined by its form as specified in
[lex.literal]; the result is given by that subclause. -/
def LiteralKind.typeOf (typeOfForm : LiteralKind → QualType) (k : LiteralKind) : QualType :=
  typeOfForm k

theorem ordinary_literal_is_prvalue : LiteralKind.category .ordinaryLiteral = .prvalue := rfl

theorem string_literal_is_lvalue : LiteralKind.category .stringLiteral = .lvalue := rfl

/-- A string literal is a glvalue, as every lvalue is. -/
example : (LiteralKind.category .stringLiteral).isGlvalue = true := by decide

/-- A literal is a prvalue exactly when it is an ordinary literal or a
user-defined literal whose operator call is a prvalue. -/
theorem literal_prvalue_iff {k : LiteralKind} :
    LiteralKind.category k = .prvalue ↔
      k = .ordinaryLiteral ∨ k = .userDefinedLiteral .prvalue := by
  cases k <;> simp [LiteralKind.category]

/-! ## [expr.prim.this] -/

/-- The declaration a program point is part of, as far as the rules for `this`
discriminate. -/
inductive DeclContext where
  /-- Within a declaration of a member function or member function template of
  class `X` with cv-qualifier-seq `cv` ([expr.prim.this]/4). -/
  | memberFunction (kind : MemberFunctionKind) (cv : CV) (x : EntityId)
  /-- Within the optional default member initializer of a non-static data
  member of class `X` ([expr.prim.this]/5). -/
  | defaultMemberInitializer (x : EntityId)
  /-- Anything else. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- A program point: its enclosing scopes (innermost first) and the declaration
it is part of. -/
structure ProgramPoint where
  scopes : List Scope
  decl : DeclContext
  deriving Repr, DecidableEq

/-- [expr.prim.this]/1: `this` names a pointer to the object for which an
implicit object member function is invoked or a non-static data member's
initializer is evaluated; `/4`–`/5` give the type. In every member function
(implicit object, explicit object or static) the type and value category of
`this` are defined as in an implicit object member function. -/
def thisType (decl : DeclContext) : Option QualType :=
  match decl with
  | .memberFunction _ cv x => some (ptrTo (.mk cv (.class_ x)))
  | .defaultMemberInitializer x => some (ptrTo (.unqual (.class_ x)))
  | .other => none

/-- [expr.prim.this]/2: the current class at a program point. -/
def currentClassAt (p : ProgramPoint) : Option EntityId := currentClass p.scopes

/-- [expr.prim.this]/4–6: whether `this` may appear with declaration context
`decl` and current class `cur`. `this` is available only in a member function
declaration of the current class with an implicit object parameter, and in the
default member initializer of a non-static data member of the current class. -/
def thisAllowed (decl : DeclContext) (cur : Option EntityId) : Bool :=
  match decl with
  | .memberFunction .implicitObject _ x => cur == some x
  | .defaultMemberInitializer x => cur == some x
  | _ => false

/-- [expr.prim.this]/4–5: `this` is a prvalue of type "pointer to
cv-qualifier-seq X" (member function declaration) or "pointer to X" (default
member initializer); `none` where `this` shall not appear. -/
def thisResult (decl : DeclContext) (cur : Option EntityId) : Option ExprInfo :=
  if thisAllowed decl cur then (thisType decl).map fun t => ⟨t, .prvalue, false⟩ else none

/-- `this` is a prvalue whenever it may appear. -/
theorem thisResult_prvalue (decl : DeclContext) (cur : Option EntityId) (e : ExprInfo)
    (h : thisResult decl cur = some e) : e.category = .prvalue := by
  unfold thisResult at h
  split at h
  · cases hd : thisType decl with
    | none => rw [hd] at h; contradiction
    | some t => rw [hd] at h; simp only [Option.map_some, Option.some.injEq] at h; cases h; rfl
  · contradiction

/-- `this` may appear only in a declaration context of the kinds above. -/
theorem thisAllowed_of_memberFunction {kind k x cur} :
    thisAllowed (.memberFunction kind k x) cur = (kind == .implicitObject && cur == some x) := by
  cases kind <;> simp [thisAllowed]

/-- [expr.prim.this]/3: when `this` appears within the predicate of a contract
assertion and the current class encloses the contract assertion, `const` is
combined with the cv-qualifier-seq used to generate the resulting type. -/
def thisCvInContract (cv : CV) (inContractPredicate : Bool) (currentClassEnclosesContract : Bool) : CV :=
  if inContractPredicate && currentClassEnclosesContract then cv.union CV.c else cv

theorem thisCvInContract_adds_const :
    thisCvInContract (default : CV) true true = CV.c := by decide
theorem thisCvInContract_keeps_cv :
    thisCvInContract CV.v true false = CV.v := by decide

section ThisExample
/-- [expr.prim.this]/6 example: the four uses of `this` in `struct Outer`. -/
def outer : EntityId := ⟨1⟩

def inner : EntityId := ⟨2⟩

/-- `int a[sizeof(*this)];` — in class scope of `Outer`, not inside a member
function declaration. -/
def declA : ProgramPoint := ⟨[⟨.classScope, some outer⟩], .other⟩
/-- `unsigned int sz = sizeof(*this);` — in the default member initializer. -/
def declSz : ProgramPoint := ⟨[⟨.classScope, some outer⟩], .defaultMemberInitializer outer⟩
/-- `int b[sizeof(*this)];` — inside `void f()`. -/
def declB : ProgramPoint :=
  ⟨[⟨.functionParameter, none⟩, ⟨.classScope, some outer⟩], .memberFunction .implicitObject {} outer⟩
/-- `int c[sizeof(*this)];` — in `struct Inner`, which has no member function
containing the point. -/
def declC : ProgramPoint := ⟨[⟨.classScope, some inner⟩, ⟨.functionParameter, none⟩, ⟨.classScope, some outer⟩], .other⟩

/-- error: not inside a member function -/
example : thisResult declA.decl (currentClassAt declA) = none := by decide
/-- OK, in default member initializer; `this` is a prvalue of type `Outer*`. -/
example : thisResult declSz.decl (currentClassAt declSz) =
    some ⟨ptrTo (.unqual (.class_ outer)), .prvalue, false⟩ := rfl
/-- OK -/
example : (thisResult declB.decl (currentClassAt declB)).isSome = true := by decide
/-- error: not inside a member function of `Inner` (the current class is `Inner`). -/
example : thisResult declC.decl (currentClassAt declC) = none := by decide

/-- The current class at `c` is `Inner`, although `Outer` also encloses it. -/
example : currentClassAt declC = some inner := rfl

end ThisExample

/-- [expr.prim.this]/4: a `const` member function of `X` gives `this` the
type `const X*`; a static or explicit object member function of `X` may not use
`this`; in a member function of another class `this` may not be used either. -/
example : thisType (.memberFunction .implicitObject CV.c ⟨7⟩) = some (ptrTo (.mk CV.c (.class_ ⟨7⟩))) := rfl
example : thisResult (.memberFunction .static {} ⟨7⟩) (some ⟨7⟩) = none := by decide
example : thisResult (.memberFunction .explicitObject {} ⟨7⟩) (some ⟨7⟩) = none := by decide
example : thisResult (.memberFunction .implicitObject {} ⟨7⟩) (some ⟨8⟩) = none := by decide
/-- With a `volatile` member function, `this` has type `volatile X*`. -/
example : thisType (.memberFunction .implicitObject CV.v ⟨7⟩) = some (ptrTo (.mk CV.v (.class_ ⟨7⟩))) := rfl

/-! ## [expr.prim.paren] -/

/-- [expr.prim.paren]/1: a parenthesized expression `(E)` is a primary
expression whose type, result and value category are those of `E`. -/
def parenExpr (e : ExprInfo) : PrimaryExpr := .paren e

/-- The static information of a primary expression that does not need further
context: literals, `this`, parenthesized expressions, and a
`requires-expression`, which is a prvalue of type `bool` ([expr.prim.req.general]/2). -/
def PrimaryExpr.info : PrimaryExpr → Option ExprInfo
  | .literal k ty => some ⟨ty, k.category, false⟩
  | .this pointee => some ⟨ptrTo pointee, .prvalue, false⟩
  | .paren e => some e
  | .requires => some ⟨.unqual (.fundamental .bool), .prvalue, false⟩
  | _ => none

theorem paren_type (e : ExprInfo) : (parenExpr e).info = some e := rfl

/-- Parenthesizing twice changes nothing: type, value category and bit-fieldness
are identical to those of `E`. -/
theorem paren_twice (e : ExprInfo) : (parenExpr e).info = some e ∧ (parenExpr ((parenExpr e).info.get!)).info = some e := by
  simp [paren_type]

end CppStd.Expressions.Part02
