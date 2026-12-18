import CppStd.Statements.Part01.Semantics

/-!
# Preamble, labels, expression statements and blocks
([stmt.pre], [stmt.label], [stmt.expr], [stmt.block])
-/

namespace CppStd.Statements.Part01

/-! ## [stmt.pre] -/

/-- The alternatives of `statement` ([stmt.pre]/1), by kind. -/
inductive StmtKind where
  /-- `labeled-statement` -/
  | labeled
  /-- `expression-statement` -/
  | expression
  /-- `compound-statement` -/
  | compound
  /-- `selection-statement` -/
  | selection
  /-- `iteration-statement` -/
  | iteration
  /-- `expansion-statement` -/
  | expansion
  /-- `jump-statement` -/
  | jump
  /-- `assertion-statement` -/
  | assertion
  /-- `declaration-statement` -/
  | declaration
  /-- `try-block` -/
  | tryBlock
  deriving Repr, DecidableEq, Inhabited

/-- The grammar alternative of `statement` that `s` is ([stmt.pre]/1). -/
def Stmt.kind : Stmt E D → StmtKind
  | .labeled _ _ => .labeled
  | .expr _ _ => .expression
  | .block _ _ _ => .compound
  | .ifStmt _ _ _ _ _ _ | .constevalIf _ _ _ _ | .switch _ _ _ _ => .selection
  | .whileStmt _ _ _ | .doWhile _ _ _ | .forStmt _ _ _ _ _ | .rangedFor _ _ _ _ _ => .iteration
  | .expansion _ _ _ _ _ => .expansion
  | .goto _ _ | .break _ _ | .continue _ _ | .return _ _ | .coReturn _ _ => .jump
  | .assert _ _ _ _ => .assertion
  | .decl _ => .declaration
  | .tryBlock _ _ _ => .tryBlock

/-- The `attribute-specifier-seq` that appertains to a statement
([stmt.pre]/2: "The optional attribute-specifier-seq appertains to the
respective statement"). Declaration-statements carry none in the
grammar; their attributes are part of the declaration. -/
def Stmt.attrs : Stmt E D → AttributeSeq
  | .labeled _ s => s.attrs
  | .expr a _ | .block a _ _ | .ifStmt a _ _ _ _ _ | .constevalIf a _ _ _
  | .switch a _ _ _ | .whileStmt a _ _ | .doWhile a _ _ | .forStmt a _ _ _ _
  | .rangedFor a _ _ _ _ | .expansion a _ _ _ _ | .goto a _ | .break a _
  | .continue a _ | .return a _ | .coReturn a _ | .assert a _ _ _ | .tryBlock a _ _ => a
  | .decl _ => []

/-- Kinds of `init-statement` ([stmt.pre]/1): an `expression-statement`, a
`simple-declaration` or an `alias-declaration`. -/
def InitStatement.kind : InitStatement E D → StmtKind
  | .exprStmt _ => .expression
  | .simpleDecl _ | .aliasDecl _ => .declaration

/-- A `condition` that is an expression ([stmt.pre]/4). -/
def Condition.isExpression : Condition E D → Bool
  | .expr _ => true
  | _ => false

/-- A `condition` that is a `structured-binding-declaration`
([stmt.pre]/4). -/
def Condition.isStructuredBinding : Condition E D → Bool
  | .structured _ => true
  | _ => false

/-- A `condition` that is a declaration other than a structured binding
([stmt.pre]/4: "A condition that is neither an expression nor a
structured binding declaration is a declaration"). -/
def Condition.isDeclaration : Condition E D → Bool
  | .decl _ => true
  | _ => false

/-- Exactly one of the three kinds applies ([stmt.pre]/1, [stmt.pre]/4). -/
theorem Condition.kind_exclusive (c : Condition E D) :
    [c.isExpression, c.isStructuredBinding, c.isDeclaration].count true = 1 := by
  cases c <;> simp [Condition.isExpression, Condition.isStructuredBinding, Condition.isDeclaration]

/-- The `decl-specifier`s of a condition or `for-range-declaration`,
"including that of any structured-binding-declaration" ([stmt.pre]/9). -/
def DeclFacts.condSpecs (F : DeclFacts D) : Condition E D → List DeclSpecKind
  | .expr _ => []
  | .decl d => F.specifiers d
  | .structured d => F.specifiers d

/-- [stmt.pre]/9: every `decl-specifier` in the `decl-specifier-seq` of a
condition is a `type-specifier` or `constexpr`. -/
def DeclFacts.condSpecsAllowed (F : DeclFacts D) (c : Condition E D) : Bool :=
  (F.condSpecs c).all (fun k => k == .typeSpec || k == .constexpr)

/-- [stmt.pre]/9 for a `for-range-declaration`. -/
def DeclFacts.rangeSpecsAllowed (F : DeclFacts D) (d : ForRangeDecl D) : Bool :=
  (F.specifiers d.decl).all (fun k => k == .typeSpec || k == .constexpr)

/-- Facts about a `declarator` that [stmt.pre]/5 needs; owned by [dcl.decl]. -/
structure DeclaratorFacts (D : Type) where
  /-- Whether the declarator declares a function. -/
  isFunction : D → Bool
  /-- Whether the declarator declares an array. -/
  isArray : D → Bool

/-- Well-formedness of a `condition-declaration` ([stmt.pre]/5): "The
declarator shall not specify a function or an array. The
`decl-specifier-seq` shall not define a class or enumeration." -/
def Condition.wellFormedDecl (F : DeclFacts D) (DF : DeclaratorFacts D) (d : D) : Conformance :=
  if DF.isFunction d then .illFormed
  else if DF.isArray d then .illFormed
  else if F.definesClassOrEnum d then .illFormed
  else .wellFormed

/-- The `decision variable` of a condition ([stmt.pre]/6): the declared
variable of a `condition-declaration` or structured binding; an
expression condition has none. Represented by the declared declaration. -/
def Condition.decisionVariable : Condition E D → Option D
  | .expr _ => none
  | .decl d | .structured d => some d

/-- The value of a condition that is an expression is the value of the
expression, contextually converted to `bool` for statements other than
`switch`; if that conversion is ill-formed, the program is ill-formed
([stmt.pre]/7). `condValue` evaluates; this predicate states that the
conversion succeeds. -/
def Condition.conversionWF (H : Hooks E D St V) (c : Condition E D) (σ : St) : Prop :=
  match condValue H c σ with
  | some (_, v) => (H.toBool v).isSome
  | none => True

/-- [stmt.pre]/8: "If a condition can be syntactically resolved as either
an expression or a condition-declaration, it is interpreted as the
latter." A syntactically ambiguous condition carries both readings. -/
structure AmbiguousCondition (E D : Type) where
  /-- The reading as an expression. -/
  asExpression : E
  /-- The reading as a `condition-declaration`. -/
  asDeclaration : D

/-- Resolution of an ambiguous condition: it is a declaration
([stmt.pre]/8). -/
def AmbiguousCondition.resolve (a : AmbiguousCondition E D) : Condition E D := .decl a.asDeclaration

/-- The resolved condition is a declaration, not an expression. -/
theorem AmbiguousCondition.resolve_isDeclaration (a : AmbiguousCondition E D) :
    a.resolve.isDeclaration = true ∧ a.resolve.isExpression = false := by
  simp [AmbiguousCondition.resolve, Condition.isDeclaration, Condition.isExpression]

/-! ## [stmt.label] -/

/-- The `identifier` of a label, if it is an `identifier` label
([stmt.label]/1). -/
def Label.identifier : Label E → Option Identifier
  | .id _ n => some n
  | .case _ _ | .default _ => none

/-- Whether a label is a `case` or `default` label ([stmt.label]/1). -/
def Label.isCaseOrDefault : Label E → Bool
  | .case _ _ | .default _ => true
  | .id _ _ => false

/-- [stmt.label]/3: `J` labels `S` if `S` is the statement of a
`labeled-statement` `X` and `J` is the identifier of the label of `X`,
or `J` labels `X`. -/
inductive Labels (J : Identifier) : Stmt E D → Prop where
  /-- `J` is the identifier of the label of the `labeled-statement`
  whose statement is `S`. -/
  | direct {l : Label E} {s : Stmt E D} (h : l.identifier = some J) : Labels J s
  /-- `J` labels a `labeled-statement` whose statement is `S`. -/
  | indirect {l : Label E} {s : Stmt E D} (h : Labels J (Stmt.labeled l s)) : Labels J s

/-- The example of [stmt.label]/3: `a: b: while (0) { }` — both `a` and
`b` label the loop; `c: { d: switch (0) { ... } }` — unlike `c`, `d`
labels the `switch` statement. -/
private def loop : Stmt Nat Nat := .whileStmt [] (Condition.expr 0) (.block [] .nil [])
private def labeled (J : String) (s : Stmt Nat Nat) : Stmt Nat Nat := .labeled (.id [] J) s

example : Labels "a" loop := Labels.direct (l := .id [] "a") rfl

example : Labels "b" loop :=
  Labels.indirect (l := .id [] "a") (Labels.direct (l := .id [] "b") rfl)

/-- `c: { d: switch (0) { } }`: `c` labels the block and `d` the `switch`
statement, not the block. -/
example : Labels "c" (labeled "c" (.block [] (StmtList.ofList
  [labeled "d" (.switch [] none (Condition.expr 0) loop)]) [])) := Labels.direct (l := .id [] "c") rfl

/-- Whether every `case`/`default` label within `s` is enclosed, within
`s`, by a `switch` statement ([stmt.label]/4), computed by a scan that
tracks whether the statement is currently inside a `switch`. -/
def caseLabelsOK : Bool → Stmt E D → Bool
  | _, .labeled _ s => caseLabelsOK true s
  | _, .expr _ _ => true
  | inSwitch, .block _ ss _ => caseLabelsOKSeq inSwitch ss
  | inSwitch, .ifStmt _ _ _ _ t e =>
      true
      && caseLabelsOK inSwitch t && (match e with | some e => caseLabelsOK inSwitch e | none => true)
  | inSwitch, .constevalIf _ _ t e =>
      caseLabelsOKSeq inSwitch t && (match e with | some e => caseLabelsOK inSwitch e | none => true)
  | _, .switch _ _ _ b =>
      true && caseLabelsOK true b
  | inSwitch, .whileStmt _ _ b => caseLabelsOK inSwitch b
  | inSwitch, .doWhile _ b _ => caseLabelsOK inSwitch b
  | inSwitch, .forStmt _ _ _ _ b => caseLabelsOK inSwitch b
  | inSwitch, .rangedFor _ _ _ _ b =>
      true && caseLabelsOK inSwitch b
  | inSwitch, .expansion _ _ _ _ b =>
      true && caseLabelsOKSeq inSwitch b
  | _, .goto _ _ | _, .break _ _ | _, .continue _ _ | _, .return _ _ | _, .coReturn _ _
  | _, .assert _ _ _ _ | _, .decl _ => true
  | inSwitch, .tryBlock _ c hs =>
      caseLabelsOK inSwitch c && caseLabelsOKHandlers inSwitch hs
where
  /-- `caseLabelsOK` over a `statement-seq`. -/
  caseLabelsOKSeq (inSwitch : Bool) : StmtList E D → Bool
    | .nil => true
    | .cons s ss => caseLabelsOK inSwitch s && caseLabelsOKSeq inSwitch ss
  /-- `caseLabelsOK` over the handlers of a `try` block. -/
  caseLabelsOKHandlers (inSwitch : Bool) : HandlerList E D → Bool
    | .nil => true
    | .cons (.mk _ b) hs => caseLabelsOK inSwitch b && caseLabelsOKHandlers inSwitch hs

/-- All identifiers used as labels anywhere within `s` ("a label declared
in `S`", [stmt.label]/5). -/
def declaredLabels : Stmt E D → List Identifier
  | .labeled l s => l.identifier.toList ++ declaredLabels s
  | .block _ ss _ => declaredLabelsSeq ss
  | .ifStmt _ _ _ _ t e =>
      [] ++ declaredLabels t
      ++ (match e with | some e => declaredLabels e | none => [])
  | .constevalIf _ _ t e => declaredLabelsSeq t ++ (match e with | some e => declaredLabels e | none => [])
  | .switch _ _ _ b => declaredLabels b
  | .whileStmt _ _ b => declaredLabels b
  | .doWhile _ b _ => declaredLabels b
  | .forStmt _ _ _ _ b => declaredLabels b
  | .rangedFor _ _ _ _ b =>
      [] ++ declaredLabels b
  | .expansion _ _ _ _ b =>
      [] ++ declaredLabelsSeq b
  | .tryBlock _ c hs => declaredLabels c ++ declaredLabelsHandlers hs
  | .goto _ _ | .break _ _ | .continue _ _ | .return _ _ | .coReturn _ _
  | .assert _ _ _ _ | .decl _ | .expr _ _ => []
where
  /-- `declaredLabels` over a `statement-seq`. -/
  declaredLabelsSeq : StmtList E D → List Identifier
    | .nil => []
    | .cons s ss => declaredLabels s ++ declaredLabelsSeq ss
  /-- `declaredLabels` over a `handler-seq`. -/
  declaredLabelsHandlers : HandlerList E D → List Identifier
    | .nil => []
    | .cons (.mk _ b) hs => declaredLabels b ++ declaredLabelsHandlers hs

/-- The identifiers that `goto` statements within `s` target. -/
def gotoTargets : Stmt E D → List Identifier
  | .labeled _ s => gotoTargets s
  | .block _ ss _ => gotoTargetsSeq ss
  | .ifStmt _ _ _ _ t e =>
      [] ++ gotoTargets t
      ++ (match e with | some e => gotoTargets e | none => [])
  | .constevalIf _ _ t e => gotoTargetsSeq t ++ (match e with | some e => gotoTargets e | none => [])
  | .switch _ _ _ b => gotoTargets b
  | .whileStmt _ _ b => gotoTargets b
  | .doWhile _ b _ => gotoTargets b
  | .forStmt _ _ _ _ b => gotoTargets b
  | .rangedFor _ _ _ _ b =>
      [] ++ gotoTargets b
  | .expansion _ _ _ _ b =>
      [] ++ gotoTargetsSeq b
  | .tryBlock _ c hs => gotoTargets c ++ gotoTargetsHandlers hs
  | .goto _ t => [t]
  | .break _ _ | .continue _ _ | .return _ _ | .coReturn _ _
  | .assert _ _ _ _ | .decl _ | .expr _ _ => []
where
  /-- `gotoTargets` over a `statement-seq`. -/
  gotoTargetsSeq : StmtList E D → List Identifier
    | .nil => []
    | .cons s ss => gotoTargets s ++ gotoTargetsSeq ss
  /-- `gotoTargets` over a `handler-seq`. -/
  gotoTargetsHandlers : HandlerList E D → List Identifier
    | .nil => []
    | .cons (.mk _ b) hs => gotoTargets b ++ gotoTargetsHandlers hs

/-- [stmt.label]/5: a statement `S` is control-flow-limited if (a) every
`case`/`default` label within `S` is associated with a `switch`
statement within `S`, and (b) every label declared in `S` is referred to
only by a statement in `S`. Condition (b) is relative to the function
body `body` that contains `S`. -/
def ControlFlowLimited [DecidableEq E] [DecidableEq D] (body S : Stmt E D) : Prop :=
  caseLabelsOK false S = true ∧
    ∀ J ∈ declaredLabels S, ∀ x, Stmt.Within x body → J ∈ gotoTargets x → Stmt.Within x S

/-- The substatement of a `constexpr if` is control-flow-limited
([stmt.if]/2) in the sense of condition (a): a `case` label inside it is
not associated with a `switch` outside it, because the scan starts
outside any `switch`. -/
theorem controlFlowLimited_caseLabels [DecidableEq E] [DecidableEq D] {t : Stmt E D}
    (h : caseLabelsOK false t = true) : ControlFlowLimited t t :=
  ⟨h, fun _ _ _ hx _ => hx⟩

/-! ## [stmt.expr] -/

/-- The null statement: an `expression-statement` with the expression
missing ([stmt.expr]/1). -/
def Stmt.isNull : Stmt E D → Bool
  | .expr _ none => true
  | _ => false

/-- The expression of an `expression-statement`, if any. -/
def Stmt.exprExpression : Stmt E D → Option (Option E)
  | .expr _ e => some e
  | _ => none

/-- [stmt.expr]/1: executing an expression statement evaluates the
(discarded-value) expression, and the statement completes normally in
the state the evaluation produced; the value is discarded. -/
theorem Steps.expr_iff (H : Hooks E D St V) (a : AttributeSeq) (e : E) (σ : St) (r : Result St) :
    Steps H (.expr a (some e)) σ r ↔ ∃ v, H.eval e σ = some (r.state, v) ∧ r.isNormal = true := by
  constructor
  · intro h
    cases h with
    | expr _ _ _ _ _ he =>
      exact ⟨_, by simpa [Result.state] using he, rfl⟩
  · rintro ⟨v, he, hn⟩
    cases r with
    | normal σ' =>
      have he' : H.eval e σ = some (σ', v) := he
      exact Steps.expr _ _ _ _ _ _ he'
    | _ => simp [Result.isNormal] at hn

/-- The null statement completes normally in the same state
([stmt.expr]/1). -/
theorem Steps.exprNone_iff (H : Hooks E D St V) (a : AttributeSeq) (σ : St) (r : Result St) :
    Steps H (.expr a none) σ r ↔ r = .normal σ := by
  constructor
  · intro h; cases h with | exprNone _ _ => rfl
  · rintro rfl; exact Steps.exprNone _ _ _

/-- [stmt.expr]/1: "All side effects from an expression statement are
completed before the next statement is executed": in a sequence, the
next statement starts in the state produced by the expression
statement. -/
theorem StepsSeq.sideEffectsBeforeNext (H : Hooks E D St V) (a : AttributeSeq) (e : E)
    (ss : StmtList E D) (σ : St) (r : Result St)
    (h : StepsSeq H (.cons (.expr a (some e)) ss) σ r) :
    ∃ σ' v, H.eval e σ = some (σ', v) ∧ StepsSeq H ss σ' r := by
  cases h with
  | cons _ _ _ _ _ hstep hrest =>
    cases hstep with
    | expr _ _ _ _ _ he => exact ⟨_, _, he, hrest⟩
  | consJump _ _ _ _ hstep hne =>
    cases hstep with
    | expr _ _ _ _ _ he => simp [Result.isNormal] at hne

/-! ## [stmt.block] -/

/-- [stmt.block]/1: "A label at the end of a compound-statement is treated
as if it were followed by a null statement": the block with a trailing
`label-seq` behaves as the block with those labels attached to a null
statement appended to its `statement-seq`. -/
def Stmt.trailingLabelsAsNull : Stmt E D → Stmt E D
  | .block a ss ls => .block a (StmtList.append ss (StmtList.ofList (ls.map (fun l => .labeled l (.expr [] none))))) []
  | s => s

/-- The `statement-seq` consisting of a null statement labeled by each
label of `ls` ([stmt.block]/1). -/
def nullsOf (ls : List (Label E)) : StmtList E D :=
  StmtList.ofList (ls.map (fun l => .labeled l (.expr [] none)))

/-- A `statement-seq` of null statements (each labeled) completes normally
in its initial state. -/
theorem StepsSeq.nulls_normal (H : Hooks E D St V) : ∀ (ls : List (Label E)) (σ₀ : St) (r : Result St),
    StepsSeq H (nullsOf ls) σ₀ r → r = .normal σ₀ := by
  intro ls
  induction ls with
  | nil => intro σ₀ r h; cases h with | nil _ => rfl
  | cons l ls ih =>
      intro σ₀ r h
      cases h with
      | cons _ _ _ _ _ hstep hrest =>
          cases hstep with
          | labeled _ _ _ _ hnull => cases hnull with | exprNone _ _ => exact ih _ _ hrest
      | consJump _ _ _ _ hstep hne =>
          cases hstep with
          | labeled _ _ _ _ hnull => cases hnull with | exprNone _ _ => simp [Result.isNormal] at hne

/-- The trailing labels of a block do not affect execution: the block
executes as the block with the labels followed by a null statement
([stmt.block]/1). -/
theorem Steps.block_trailingLabels (H : Hooks E D St V) (a : AttributeSeq) (ss : StmtList E D)
    (ls : List (Label E)) (σ : St) (r : Result St) :
    Steps H (.block a ss ls) σ r ↔ Steps H (.block a (StmtList.append ss (nullsOf ls)) []) σ r := by
  have loop : ∀ (ls : List (Label E)) (σ' : St), StepsSeq H (nullsOf ls) σ' (.normal σ') := by
    intro ls
    induction ls with
    | nil => intro σ'; exact StepsSeq.nil _ _
    | cons l ls ih =>
        intro σ'
        exact StepsSeq.cons _ _ _ _ _ _ (Steps.labeled _ _ _ _ _ (Steps.exprNone _ _ _)) (ih σ')
  have strip : ∀ (ss₁ : StmtList E D) (σ₀ : St),
      StepsSeq H (StmtList.append ss₁ (nullsOf ls)) σ₀ r →
      (∃ σ', StepsSeq H ss₁ σ₀ (.normal σ') ∧ r = .normal σ') ∨
        (StepsSeq H ss₁ σ₀ r ∧ r.isNormal = false) := by
    intro ss₁
    refine StmtList.inductOn (P := fun l => ∀ σ₀, StepsSeq H (StmtList.append l (nullsOf ls)) σ₀ r →
      (∃ σ', StepsSeq H l σ₀ (.normal σ') ∧ r = .normal σ') ∨
        (StepsSeq H l σ₀ r ∧ r.isNormal = false)) ?_ ?_ ss₁
    · intro σ₀ h
      have hr := StepsSeq.nulls_normal H ls _ _ h
      exact Or.inl ⟨σ₀, StepsSeq.nil _ _, hr⟩
    · intro s ss ih σ₀ h
      cases h with
      | cons _ _ _ _ _ hstep hrest =>
          cases ih _ hrest with
          | inl h => obtain ⟨σ', hss, hr⟩ := h; exact Or.inl ⟨σ', StepsSeq.cons _ _ _ _ _ _ hstep hss, hr⟩
          | inr h => obtain ⟨hss, hn⟩ := h; exact Or.inr ⟨StepsSeq.cons _ _ _ _ _ _ hstep hss, hn⟩
      | consJump _ _ _ _ hstep hne => exact Or.inr ⟨StepsSeq.consJump _ _ _ _ _ hstep hne, hne⟩
  constructor
  · intro h
    cases h with
    | block _ _ _ _ _ hseq =>
      exact Steps.block _ _ _ _ _ _ (StepsSeq.appendIf hseq (fun σ' h => by rw [h]; exact loop ls σ') (fun _ => rfl))
  · intro h
    cases h with
    | block _ _ _ _ _ hseq =>
      cases strip ss σ hseq with
      | inl h => obtain ⟨σ', hss, hr⟩ := h; rw [hr]; exact Steps.block _ _ _ _ _ _ hss
      | inr h => obtain ⟨hss, _⟩ := h; exact Steps.block _ _ _ _ _ _ hss

/-! ### [stmt.pre]/1 and [stmt.pre]/6 -/

/-- [stmt.pre]/1: the optional attribute-specifier-seq appertains to the
respective statement; a labeled-statement has none of its own (its
attributes are those of its statement) and a declaration-statement has
none at this level. -/
theorem Stmt.attrs_appertains (s : Stmt E D) :
    Stmt.attrs s = match s with
      | .expr a _ | .block a _ _ | .ifStmt a _ _ _ _ _ | .constevalIf a _ _ _
      | .switch a _ _ _ | .whileStmt a _ _ | .doWhile a _ _ | .forStmt a _ _ _ _
      | .rangedFor a _ _ _ _ | .expansion a _ _ _ _ | .goto a _ | .break a _
      | .continue a _ | .return a _ | .coReturn a _ | .assert a _ _ _
      | .tryBlock a _ _ => a
      | .labeled _ t => t.attrs
      | .decl _ => [] := by
  cases s <;> rfl

/-- [stmt.pre]/1: an `init-statement` is an expression-statement, a
simple-declaration or an alias-declaration, each of which is a statement
on its own. -/
theorem InitStatement.toStmt_kind (i : InitStatement E D) : i.toStmt.kind = i.kind := by
  cases i <;> rfl

/-- [stmt.pre]/6: the value of a condition in a statement other than a
`switch` is the value of the expression (or of the decision variable),
contextually converted to `bool`. -/
def Condition.boolValue (H : Hooks E D St V) (c : Condition E D) (σ : St) : Option (St × Bool) :=
  match condValue H c σ with
  | some (σ', v) => (H.toBool v).map (fun b => (σ', b))
  | none => none

/-- [stmt.pre]/6: for a condition that is not an expression, the value is
the decision variable's value converted to `bool`. -/
theorem Condition.boolValue_of_decl {H : Hooks E D St V} {d : D} {σ σ' : St} {v : V} {b : Bool}
    (hi : H.initCondition d σ = some (σ', v)) (hb : H.toBool v = some b) :
    Condition.boolValue H (.decl d) σ = some (σ', b) := by
  simp [Condition.boolValue, condValue, hi, hb]

/-- [stmt.pre]/6: for an expression condition the value is the expression's
value converted to `bool`. -/
theorem Condition.boolValue_of_expr {H : Hooks E D St V} {e : E} {σ σ' : St} {v : V} {b : Bool}
    (he : H.eval e σ = some (σ', v)) (hb : H.toBool v = some b) :
    Condition.boolValue H (.expr e) σ = some (σ', b) := by
  simp [Condition.boolValue, condValue, he, hb]

/-- [stmt.pre]/6: if the contextual conversion to `bool` is ill-formed
(the value exists but has no conversion), the program is ill-formed. -/
def Condition.conversionConformance (H : Hooks E D St V) (c : Condition E D) (σ : St) : Conformance :=
  match condValue H c σ with
  | some (_, v) => if (H.toBool v).isSome then .wellFormed else .illFormed
  | none => .wellFormed

/-- [stmt.pre]/6: a well-formed conversion yields a boolean value whenever
the condition has a value. -/
theorem Condition.boolValue_isSome_of_wellFormed {H : Hooks E D St V} {c : Condition E D} {σ : St}
    (h : Condition.conversionConformance H c σ = .wellFormed) {σ' : St} {v : V}
    (hv : condValue H c σ = some (σ', v)) : (Condition.boolValue H c σ).isSome = true := by
  simp [Condition.conversionConformance, hv] at h
  simp [Condition.boolValue, hv, Option.isSome_iff_ne_none.mpr h]

/-- Inversion for `boolValue`: a boolean value comes from a condition value
with a successful conversion. -/
theorem Condition.boolValue_inv {H : Hooks E D St V} {c : Condition E D} {σ σ₁ : St} {b : Bool}
    (hc : Condition.boolValue H c σ = some (σ₁, b)) :
    ∃ v, condValue H c σ = some (σ₁, v) ∧ H.toBool v = some b := by
  cases hcr : condValue H c σ with
  | none => simp [Condition.boolValue, hcr] at hc
  | some p =>
      cases hb : H.toBool p.2 with
      | none => simp [Condition.boolValue, hcr, hb] at hc
      | some b' =>
          simp only [Condition.boolValue, hcr, hb, Option.map_some] at hc
          cases hc
          refine ⟨p.2, ?_, hb⟩
          cases p; rfl

/-- [stmt.pre]/6: a `true` value selects the first substatement of an `if`
([stmt.if]/1). -/
theorem Steps.ifTrue_of_boolValue {H : Hooks E D St V} {a : AttributeSeq} {cx : Bool}
    {_i : Option (InitStatement E D)} {c : Condition E D} {t : Stmt E D} {e : Option (Stmt E D)}
    {σ σ₁ : St} {r : Result St} (hc : Condition.boolValue H c σ = some (σ₁, true))
    (ht : Steps H t σ₁ r) : Steps H (.ifStmt a cx none c t e) σ r := by
  obtain ⟨v, hv, hb⟩ := Condition.boolValue_inv hc
  exact Steps.ifTrue _ _ _ _ _ _ _ _ _ _ hv hb ht

/-- [stmt.pre]/6: a `false` value with no `else` executes nothing. -/
theorem Steps.ifFalse_of_boolValue {H : Hooks E D St V} {a : AttributeSeq} {c : Condition E D}
    {t : Stmt E D} {σ σ₁ : St} (hc : Condition.boolValue H c σ = some (σ₁, false)) :
    Steps H (.ifStmt a false none c t none) σ (.normal σ₁) := by
  obtain ⟨v, hv, hb⟩ := Condition.boolValue_inv hc
  exact Steps.ifNoElse _ _ _ _ _ _ _ _ hv hb

/-- [stmt.switch]/2: for a `switch`, the value of the condition is the
value of the expression itself (no conversion to `bool`). -/
theorem condValue_of_expr (H : Hooks E D St V) (e : E) (σ : St) :
    condValue H (.expr e) σ = H.eval e σ := rfl

end CppStd.Statements.Part01
