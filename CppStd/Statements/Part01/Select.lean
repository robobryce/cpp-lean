import CppStd.Statements.Part01.Pre

/-!
# Selection statements: general, `if`, `switch`
([stmt.select], [stmt.select.general], [stmt.if], [stmt.switch])
-/

namespace CppStd.Statements.Part01

/-- [stmt.select]/1: selection statements (`if`, `if consteval`, `switch`)
choose one of several flows of control. -/
def Stmt.isSelection : Stmt E D → Bool
  | .ifStmt _ _ _ _ _ _ | .constevalIf _ _ _ _ | .switch _ _ _ _ => true
  | _ => false

/-- [stmt.iter]/1: iteration statements (`while`, `do`, `for`, range-based
`for`). -/
def Stmt.isIteration : Stmt E D → Bool
  | .whileStmt _ _ _ | .doWhile _ _ _ | .forStmt _ _ _ _ _ | .rangedFor _ _ _ _ _ => true
  | _ => false

/-- [stmt.expand]/1: expansion statements (`template for`). -/
def Stmt.isExpansion : Stmt E D → Bool
  | .expansion _ _ _ _ _ => true
  | _ => false

/-- [stmt.break]/2: a breakable statement is an iteration-statement, an
expansion-statement, or a `switch` statement. -/
def Stmt.isBreakable : Stmt E D → Bool
  | .whileStmt _ _ _ | .doWhile _ _ _ | .forStmt _ _ _ _ _ | .rangedFor _ _ _ _ _
  | .expansion _ _ _ _ _ | .switch _ _ _ _ => true
  | _ => false

/-- [stmt.cont]/2: a continuable statement is an iteration-statement or an
expansion-statement. -/
def Stmt.isContinuable : Stmt E D → Bool
  | s => s.isIteration || s.isExpansion

/-- Every breakable statement is an iteration statement, an expansion
statement or a `switch`; `switch` is breakable but not continuable. -/
theorem Stmt.isBreakable_spec (s : Stmt E D) (h : s.isBreakable = true) :
    s.isIteration = true ∨ s.isExpansion = true ∨ ∃ a i c b, s = Stmt.switch a i c b := by
  cases s <;> simp_all [Stmt.isBreakable, Stmt.isIteration, Stmt.isExpansion]

theorem Stmt.switch_breakable_not_continuable (a : AttributeSeq) (i : Option (InitStatement E D))
    (c : Condition E D) (b : Stmt E D) :
    (Stmt.switch a i c b).isBreakable = true ∧ (Stmt.switch a i c b).isContinuable = false := by
  simp [Stmt.isBreakable, Stmt.isContinuable, Stmt.isIteration, Stmt.isExpansion]

/-- The `then` substatement of an `if` statement. -/
def Stmt.ifThen : Stmt E D → Option (Stmt E D)
  | .ifStmt _ _ _ _ t _ => some t
  | _ => none

/-- The `else` substatement of an `if` statement, if present. -/
def Stmt.ifElse : Stmt E D → Option (Stmt E D)
  | .ifStmt _ _ _ _ _ (some e) => some e
  | _ => none

/-- [stmt.select.general]/2: each selection-statement and each substatement
of a selection-statement has a block scope ([basic.scope]): the number of
block scopes a selection statement introduces is one for itself plus one
per substatement. -/
def Stmt.selectionScopeCount : Stmt E D → Nat
  | .ifStmt _ _ _ _ _ e => 1 + (match e with | some _ => 2 | none => 1)
  | .constevalIf _ _ _ e => 1 + (match e with | some _ => 2 | none => 1)
  | .switch _ _ _ _ => 2
  | _ => 0

/-! ## [stmt.if] -/

/-- [stmt.if]/1: "In the second form of if statement (the one including
else), if the first substatement is also an if statement then that inner
if statement shall contain an else part": the `else` is associated with
the nearest un-elsed `if`. An `if` statement with an `else` whose
then-branch is an un-elsed `if` (possibly through labels) is ill-formed. -/
def danglingElseOK : Stmt E D → Bool
  | .labeled _ s => danglingElseOK s
  | .ifStmt _ _ _ _ _ none => true
  | .ifStmt _ _ _ _ t (some e) => !(isUnelsedIf t) && danglingElseOK t && danglingElseOK e
  | .constevalIf _ _ t (some e) => danglingLabelsOK t && danglingElseOK e
  | .block _ ss _ => danglingElseOKSeq ss
  | .switch _ _ _ b => danglingElseOK b
  | .whileStmt _ _ b => danglingElseOK b
  | .doWhile _ b _ => danglingElseOK b
  | .forStmt _ _ _ _ b => danglingElseOK b
  | .rangedFor _ _ _ _ b => danglingElseOK b
  | .expansion _ _ _ _ b => danglingLabelsOK b
  | .tryBlock _ c hs => danglingElseOK c && danglingElseOKHandlers hs
  | _ => true
where
  /-- An un-elsed `if` statement, possibly labeled. -/
  isUnelsedIf : Stmt E D → Bool
    | .labeled _ s => isUnelsedIf s
    | .ifStmt _ _ _ _ _ none => true
    | _ => false
  /-- `danglingElseOK` over a `statement-seq`. -/
  danglingElseOKSeq : StmtList E D → Bool
    | .nil => true
    | .cons s ss => danglingElseOK s && danglingElseOKSeq ss
  /-- `danglingElseOK` over a `handler-seq`. -/
  danglingElseOKHandlers : HandlerList E D → Bool
    | .nil => true
    | .cons (.mk _ b) hs => danglingElseOK b && danglingElseOKHandlers hs
  /-- `danglingElseOK` over a compound-statement stored as a
  `statement-seq` (no `else` can attach to a statement inside braces). -/
  danglingLabelsOK : StmtList E D → Bool
    | .nil => true
    | .cons s ss => danglingElseOK s && danglingLabelsOK ss

/-- [stmt.if]/1 as a conformance requirement. -/
def danglingElseConformance (s : Stmt E D) : Conformance :=
  if danglingElseOK s then .wellFormed else .illFormed

/-- For a parsed program the `else` always binds to the nearest un-elsed
`if`, so an `if` with an `else` whose then-branch is an un-elsed `if`
cannot arise; the check is nevertheless a syntactic requirement on the
parse ([stmt.if]/1). -/
theorem danglingElseOK_ifThenElse {a : AttributeSeq} {cx : Bool} {_i : Option (InitStatement E D)}
    {c : Condition E D} {t : Stmt E D} {e : Stmt E D} :
    danglingElseOK (.ifStmt a cx i c t (some e)) = (!(danglingElseOK.isUnelsedIf t) && danglingElseOK t && danglingElseOK e) := rfl

/-- [stmt.if]/2: an `if` statement whose `constexpr` flag is set is a
`constexpr if` statement; its condition shall be a constant expression. -/
def Stmt.isConstexprIf : Stmt E D → Bool
  | .ifStmt _ true _ _ _ _ => true
  | _ => false

/-- [stmt.if]/2: the discarded statement of a `constexpr if` statement,
given the value `v` of its converted condition: the first substatement if
`v` is `false`, otherwise the second substatement, if present. -/
def Stmt.discarded (H : Hooks E D St V) (v : V) : Stmt E D → Option (Stmt E D)
  | .ifStmt _ true _ _ t e =>
      match H.toBool v with
      | some false => some t
      | some true => e
      | none => none
  | _ => none

/-- [stmt.if]/2: each substatement of a `constexpr if` statement is a
control-flow-limited statement. -/
def constexprIfRequiresCFL (t : Stmt E D) (e : Option (Stmt E D)) : Conformance :=
  if caseLabelsOK false t = true && (match e with | some e => caseLabelsOK false e | none => true)
  then .wellFormed else .illFormed

/-- [stmt.if]/5: `if constexpr? ( init-statement condition ) statement` is
equivalent to `{ init-statement if constexpr? ( condition ) statement }`,
except that the init-statement is in the same scope as the condition. -/
def Stmt.desugarIfInit : Stmt E D → Stmt E D
  | .ifStmt a cx (some i) c t e => .block [] (StmtList.ofList [i.toStmt, .ifStmt a cx none c t e]) []
  | s => s

theorem initStmtAlwaysNormal {H : Hooks E D St V} {i : InitStatement E D} {σ : St} {r : Result St}
    (h : Steps H i.toStmt σ r) : r.isNormal = true := by
  cases i with
  | exprStmt e =>
      cases h with
      | expr _ _ _ _ _ he => rfl
      | exprNone _ _ => rfl
  | simpleDecl d => cases h with | decl _ _ _ _ => rfl
  | aliasDecl d => cases h with | decl _ _ _ _ => rfl

/-- Execution of an `if` with an init-statement: the init-statement runs
first and the `if` without it runs from the resulting state
([stmt.select.general]/1, [stmt.if]/5). -/
theorem Steps.ifInit_iff {H : Hooks E D St V} {a : AttributeSeq} {cx : Bool} {i : InitStatement E D}
    {c : Condition E D} {t : Stmt E D} {e : Option (Stmt E D)} {σ : St} {r : Result St} :
    Steps H (.ifStmt a cx (some i) c t e) σ r ↔
      Steps H (.block [] (StmtList.ofList [i.toStmt, .ifStmt a cx none c t e]) []) σ r := by
  constructor
  · intro h
    obtain ⟨σ', hi, hrest⟩ := Steps.ifInit_inv h
    exact Steps.block _ _ _ _ _ _ (StepsSeq.cons _ _ _ _ _ _ hi (StepsSeq.single hrest))
  · intro h
    cases StepsSeq.cons_inv (Steps.block_inv h) with
    | inl h =>
        obtain ⟨σ', hi, hrest⟩ := h
        cases StepsSeq.cons_inv hrest with
        | inl h =>
            obtain ⟨_, hrest, hnil⟩ := h
            rw [StepsSeq.nil_eq hnil]
            exact Steps.ifInit _ _ _ _ _ _ _ _ _ _ hi hrest
        | inr h =>
            obtain ⟨hrest, _⟩ := h
            exact Steps.ifInit _ _ _ _ _ _ _ _ _ _ hi hrest
    | inr h =>
        obtain ⟨hi, hn⟩ := h
        exact absurd (initStmtAlwaysNormal hi) (fun hnormal => by
          rw [hnormal] at hn; simp at hn)

/-- [stmt.if]/6: if a consteval if statement is evaluated in a context that
is manifestly constant-evaluated, the first substatement is executed;
otherwise the second substatement, if present. At run time the branch is
fixed by the `negated` flag (the meaning of the branch is determined at
compile time), so the first substatement runs exactly when the statement
is not negated. -/
theorem Steps.constevalIf_iff {H : Hooks E D St V} {a : AttributeSeq} {t : StmtList E D}
    {e : Option (Stmt E D)} {σ : St} {r : Result St} :
    Steps H (.constevalIf a false t e) σ r ↔ StepsSeq H t σ r := by
  constructor
  · intro h; cases h with | constevalThen _ _ _ _ _ h => exact h
  · intro h; exact Steps.constevalThen _ _ _ _ _ _ h

theorem Steps.constevalIfNegated_iff {H : Hooks E D St V} {a : AttributeSeq} {t : StmtList E D}
    {e : Option (Stmt E D)} {σ : St} {r : Result St} :
    Steps H (.constevalIf a true t e) σ r ↔ (match e with | none => r = .normal σ | some e => Steps H e σ r) := by
  cases e with
  | none =>
      constructor
      · intro h; cases h with | constevalElseNone _ _ _ => rfl
      · intro h; rw [h]; exact Steps.constevalElseNone _ _ _ _
  | some e =>
      show Steps H (Stmt.constevalIf a true t (some e)) σ r ↔ Steps H e σ r
      constructor
      · intro h; cases h with | constevalElse _ _ _ _ _ h => exact h
      · intro h; exact Steps.constevalElse _ _ _ _ _ _ h

/-- [stmt.if]/7: `if !consteval compound-statement` is equivalent to the
consteval if statement `if consteval { } else compound-statement`, and
`if !consteval compound-statement₁ else statement₂` to
`if consteval statement₂ else compound-statement₁` (the second form is
only well-formed when `statement₂` is a compound-statement). -/
def Stmt.desugarNotConsteval : Stmt E D → Stmt E D
  | .constevalIf a true t none => .constevalIf a false .nil (some (.block [] t []))
  | .constevalIf a true t (some (.block _ t₂ _)) => .constevalIf a false t₂ (some (.block [] t []))
  | s => s

/-- Execution equivalence: two statements are equivalent if, under any
hooks and from any state, one executes to a result exactly when the other
does ([stmt.if]/5, [stmt.if]/7, [stmt.switch]/7, [stmt.for]/1). -/
def Equivalent (s₁ s₂ : Stmt E D) : Prop :=
  ∀ {St V : Type} (H : Hooks E D St V) (σ : St) (r : Result St), Steps H s₁ σ r ↔ Steps H s₂ σ r

/-- `if !consteval compound-statement` executes exactly as its
equivalent form: neither executes anything at run time ([stmt.if]/7). -/
theorem equivalent_notConsteval {a : AttributeSeq} {t : StmtList E D} :
    Equivalent (.constevalIf a true t none) (.constevalIf a false .nil (some (.block [] t []))) := by
  intro _ _ H σ r
  show Steps H (Stmt.constevalIf a true t none) σ r ↔
    Steps H (Stmt.constevalIf a false StmtList.nil (some (Stmt.block [] t []))) σ r
  refine Iff.trans (Steps.constevalIfNegated_iff (e := none)) ?_
  split
  · rw [Steps.constevalIf_iff]
    constructor
    · intro h; rw [h]; exact StepsSeq.nil _ _
    · intro h; rw [StepsSeq.nil_eq h]
  · next h => exact absurd h (by simp)

/-- `if !consteval compound-statement₁ else compound-statement₂` executes
exactly as its equivalent form `if consteval compound-statement₂ else
compound-statement₁`: both execute `compound-statement₂` ([stmt.if]/7). -/
theorem equivalent_notConsteval_else {a : AttributeSeq} {t t₂ : StmtList E D} :
    Equivalent (.constevalIf a true t (some (.block [] t₂ [])))
      (.constevalIf a false t₂ (some (.block [] t []))) := by
  intro _ _ H σ r
  show Steps H (Stmt.constevalIf a true t (some (Stmt.block [] t₂ []))) σ r ↔
    Steps H (Stmt.constevalIf a false t₂ (some (Stmt.block [] t []))) σ r
  refine Iff.trans (Steps.constevalIfNegated_iff (e := some (Stmt.block [] t₂ []))) ?_
  rw [Steps.constevalIf_iff]
  constructor
  · intro h; cases h with | block _ _ _ _ _ h => exact h
  · intro h; exact Steps.block _ _ _ _ _ _ h

/-! ## [stmt.switch] -/

/-- [stmt.switch]/2: the `case` constants of the `switch` statement whose
body is `b`: the constant expressions of the `case` labels within `b`
that are associated with this `switch`, i.e. not within a nested `switch`
([stmt.switch]/4: "a case or default label is associated with the
smallest switch enclosing it"). -/
def caseConstants : Stmt E D → List E
  | .labeled (.case _ e) s => e :: caseConstants s
  | .labeled _ s => caseConstants s
  | .block _ ss _ => caseConstantsSeq ss
  | .ifStmt _ _ _ _ t e => caseConstants t ++ (match e with | some e => caseConstants e | none => [])
  | .constevalIf _ _ _ _ => []
  | .switch _ _ _ _ => []
  | .whileStmt _ _ b => caseConstants b
  | .doWhile _ b _ => caseConstants b
  | .forStmt _ _ _ _ b => caseConstants b
  | .rangedFor _ _ _ _ b => caseConstants b
  | .expansion _ _ _ _ _ => []
  | .tryBlock _ _ _ => []
  | _ => []
where
  /-- `caseConstants` over a `statement-seq`. -/
  caseConstantsSeq : StmtList E D → List E
    | .nil => []
    | .cons s ss => caseConstants s ++ caseConstantsSeq ss

/-- [stmt.switch]/2: "No two of the case constants in the same switch
shall have the same value after conversion." -/
def caseConstantsPairwiseOK (H : Hooks E D St V) : List E → Bool
  | [] => true
  | x :: xs =>
      !(xs.any (fun y => (H.constValue x).bind (fun vx => (H.constValue y).bind (H.valuesEqual vx)) = some true))
      && caseConstantsPairwiseOK H xs

/-- The example of [stmt.switch]/2: two `case` labels with the same
constant are ill-formed. -/
def caseConstantsDistinct (H : Hooks E D St V) (b : Stmt E D) : Bool :=
  caseConstantsPairwiseOK H (caseConstants b)

/-- [stmt.switch]/3: there shall be at most one `default` label within a
`switch` statement (counting the labels associated with it, as for
`case` constants). -/
def defaultCount : Stmt E D → Nat
  | .labeled (.default _) s => 1 + defaultCount s
  | .labeled _ s => defaultCount s
  | .block _ ss _ => defaultCountSeq ss
  | .ifStmt _ _ _ _ t e => defaultCount t + (match e with | some e => defaultCount e | none => 0)
  | .constevalIf _ _ _ _ => 0
  | .switch _ _ _ _ => 0
  | .whileStmt _ _ b => defaultCount b
  | .doWhile _ b _ => defaultCount b
  | .forStmt _ _ _ _ b => defaultCount b
  | .rangedFor _ _ _ _ b => defaultCount b
  | .expansion _ _ _ _ _ => 0
  | .tryBlock _ _ _ => 0
  | _ => 0
where
  /-- `defaultCount` over a `statement-seq`. -/
  defaultCountSeq : StmtList E D → Nat
    | .nil => 0
    | .cons s ss => defaultCount s + defaultCountSeq ss

/-- [stmt.switch]/3 as a conformance requirement. -/
def atMostOneDefault (b : Stmt E D) : Conformance :=
  if defaultCount b ≤ 1 then .wellFormed else .illFormed

/-- [stmt.switch]/2: the value of the condition shall be of integral type,
enumeration type, or class type; a class type is contextually implicitly
converted to an integral or enumeration type, and the result is converted
to the promoted type. The adjusted value is computed by the hook
`adjust`, which models these conversions; `none` means the condition was
ill-formed. -/
structure SwitchFacts (St V : Type) where
  /-- Applies the integral promotions to the condition value. -/
  adjust : V → Option V

/-- The value of the condition of a `switch` after adjustment
([stmt.switch]/2). -/
def switchValue (H : Hooks E D St V) (F : SwitchFacts St V) (c : Condition E D) (σ : St) :
    Option (St × V) :=
  match condValue H c σ with
  | some (σ', v) => (F.adjust v).map (fun v' => (σ', v'))
  | none => none

/-- [stmt.switch]/7: `switch ( init-statement condition ) statement` is
equivalent to `{ init-statement switch ( condition ) statement }`, except
that the init-statement is in the same scope as the condition. -/
def Stmt.desugarSwitchInit : Stmt E D → Stmt E D
  | .switch a (some i) c b => .block [] (StmtList.ofList [i.toStmt, .switch a none c b]) []
  | s => s

/-- Execution of a `switch` with an init-statement ([stmt.switch]/7). -/
theorem Steps.switchInit_iff {H : Hooks E D St V} {a : AttributeSeq} {i : InitStatement E D}
    {c : Condition E D} {b : Stmt E D} {σ : St} {r : Result St} :
    Steps H (.switch a (some i) c b) σ r ↔
      Steps H (.block [] (StmtList.ofList [i.toStmt, .switch a none c b]) []) σ r := by
  constructor
  · intro h
    cases Steps.switch_inv h with
    | inl h =>
        obtain ⟨σ', σ₁, v, rest, hi, hc, hs, r', hb, hr⟩ := h
        rw [hr]
        exact Steps.block _ _ _ _ _ _ (StepsSeq.cons _ _ _ _ _ _ hi (StepsSeq.single
          (Steps.switchEnter _ _ _ _ _ _ _ _ _ _ _ (Steps.exprNone _ _ _) hc hs hb)))
    | inr h =>
        obtain ⟨σ', σ₁, v, hi, hc, hs, hr⟩ := h
        rw [hr]
        exact Steps.block _ _ _ _ _ _ (StepsSeq.cons _ _ _ _ _ _ hi (StepsSeq.single
          (Steps.switchNoMatch _ _ _ _ _ _ _ _ _ (Steps.exprNone _ _ _) hc hs)))
  · intro h
    cases StepsSeq.cons_inv (Steps.block_inv h) with
    | inl h =>
        obtain ⟨σ', hi, hrest⟩ := h
        -- the inner switch is entered from σ' (or from a state reached normally);
        -- rebuild the outer switch around it
        have rebuild : ∀ r₀, Steps H (.switch a none c b) σ' r₀ →
            Steps H (.switch a (some i) c b) σ r₀ := by
          intro r₀ hs
          cases Steps.switch_inv hs with
          | inl h =>
              obtain ⟨σ₁, σ₂, v, rest, hinit, hc, hsel, r', hb, hr⟩ := h
              have hw := Result.normal.inj (Steps.exprNone_inv hinit)
              subst hw
              rw [hr]
              exact Steps.switchEnter _ _ (some i) _ _ _ _ _ _ _ _ hi hc hsel hb
          | inr h =>
              obtain ⟨σ₁, σ₂, v, hinit, hc, hsel, hr⟩ := h
              have hw := Result.normal.inj (Steps.exprNone_inv hinit)
              subst hw
              rw [hr]
              exact Steps.switchNoMatch _ _ (some i) _ _ _ _ _ _ hi hc hsel
        cases StepsSeq.cons_inv hrest with
        | inl h =>
            obtain ⟨_, hrest, hnil⟩ := h
            rw [StepsSeq.nil_eq hnil]
            exact rebuild _ hrest
        | inr h =>
            obtain ⟨hrest, _⟩ := h
            exact rebuild _ hrest
    | inr h =>
        obtain ⟨hi, hn⟩ := h
        exact absurd (initStmtAlwaysNormal hi) (fun hnormal => by
          rw [hnormal] at hn; simp at hn)


/-- [stmt.switch]/5: `case` and `default` labels in themselves do not alter
the flow of control; a `switch` ends when its entered body ends with a
plain `break`, which completes the `switch` normally. -/
theorem Steps.switch_brk_iff {H : Hooks E D St V} {a : AttributeSeq} {i : Option (InitStatement E D)}
    {c : Condition E D} {b rest : Stmt E D} {σ σ' σ₁ σ'' : St} {v : V}
    (hi : Steps H (initStmtOrSkip i) σ (.normal σ')) (hc : condValue H c σ' = some (σ₁, v))
    (hs : selectLabel H b v = some rest) :
    Steps H rest σ₁ (.brk none σ'') → Steps H (.switch a i c b) σ (.normal σ'') :=
  fun hb => Steps.switchEnter _ _ _ _ _ _ _ _ _ _ _ hi hc hs hb

/-! ### [stmt.if]/1: entering the first substatement via a label -/

/-- `b` is the statement of a labeled-statement `l:` that is a substatement
of `s` ([stmt.pre]/3, [stmt.label]/1). -/
inductive GotoTarget (l : Identifier) : Stmt E D → Stmt E D → Prop where
  /-- The labeled statement itself. -/
  | here : GotoTarget l (.labeled (.id _ l) s) s
  /-- Through a labeled-statement with another label. -/
  | label : GotoTarget l s b → GotoTarget l (.labeled l' s) b
  /-- Through a compound-statement's statement-seq. -/
  | block : x ∈ ss.toList → GotoTarget l x b → GotoTarget l (.block a ss ls) b
  /-- Through either substatement of a selection statement. -/
  | ifThen : GotoTarget l t b → GotoTarget l (.ifStmt a cx i c t e) b
  | ifElse : GotoTarget l e' b → GotoTarget l (.ifStmt a cx i c t (some e')) b
  /-- Through a substatement of an iteration statement. -/
  | body : GotoTarget l b' b → GotoTarget l (.whileStmt a c b') b
  | doBody : GotoTarget l b' b → GotoTarget l (.doWhile a b' e) b
  | forBody : GotoTarget l b' b → GotoTarget l (.forStmt a i c e b') b
  | rangeBody : GotoTarget l b' b → GotoTarget l (.rangedFor a i d x b') b
  /-- Through the compound-statement of a try-block or of a handler. -/
  | tryBody : GotoTarget l c b → GotoTarget l (.tryBlock a c hs) b
  | handler : x ∈ hs.bodies → GotoTarget l x b → GotoTarget l (.tryBlock a c hs) b

/-- Entry by fuel: the statement that a `goto` to identifier `l` enters,
searching the substatements ([stmt.pre]/3) but not init-statements,
conditions, or the bodies of `switch`, `consteval if`, range-based `for`
and expansion statements that cannot be entered. -/
def Stmt.gotoEntryFuel (l : Identifier) : Nat → Stmt E D → Option (Stmt E D)
  | _, .labeled (.id _ n) s => if n = l then some s else none
  | 0, _ => none
  | n + 1, .labeled _ s => s.gotoEntryFuel l n
  | n + 1, .block _ ss _ => ss.toList.findSome? (fun x => x.gotoEntryFuel l n)
  | n + 1, .ifStmt _ _ _ _ t e =>
      t.gotoEntryFuel l n |>.orElse (fun _ => match e with | some e' => e'.gotoEntryFuel l n | none => none)
  | n + 1, .tryBlock _ c hs =>
      c.gotoEntryFuel l n |>.orElse (fun _ => hs.bodies.findSome? (fun x => x.gotoEntryFuel l n))
  | n + 1, .whileStmt _ _ b => b.gotoEntryFuel l n
  | n + 1, .doWhile _ b _ => b.gotoEntryFuel l n
  | n + 1, .forStmt _ _ _ _ b => b.gotoEntryFuel l n
  | n + 1, .rangedFor _ _ _ _ b => b.gotoEntryFuel l n
  | _, _ => none

/-- The statement that a `goto` to identifier `l` enters within `s`: the
statement of the labeled-statement `l:` that is a substatement of `s`. -/
def Stmt.gotoEntry (l : Identifier) (s : Stmt E D) : Option (Stmt E D) :=
  Stmt.gotoEntryFuel l s.size s

/-- `List.findSome?` only depends on the list members. -/
theorem List.findSome?_congr {α β : Type} {f g : α → Option β} (l : List α) (h : ∀ x ∈ l, f x = g x) :
    l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.findSome?_cons]
      rw [← h x (List.mem_cons_self ..)]
      cases f x with
      | some _ => rfl
      | none => rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem Stmt.gotoEntry_eq (l : Identifier) (s : Stmt E D) :
    Stmt.gotoEntry l s = Stmt.gotoEntryFuel l s.size s := rfl

/-- [stmt.goto]/1: with at least the size of the statement as fuel, the
entry does not depend on the fuel. -/
theorem Stmt.gotoEntryFuel_stable (l : Identifier) : ∀ (m : Nat) (x : Stmt E D), x.size ≤ m →
    Stmt.gotoEntryFuel l m x = Stmt.gotoEntryFuel l x.size x := by
  intro m
  refine Nat.strongRecOn m ?_
  intro m ih x h
  obtain ⟨j, hj⟩ : ∃ j, x.size = j + 1 := ⟨x.size - 1, by have := Stmt.Stmt.size_pos x; omega⟩
  have hle : j ≤ m - 1 := by omega
  have hm : 0 < m := by omega
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hkj : j ≤ k := by omega
  rw [hk, hj]
  have sub : ∀ (y : Stmt E D), y ∈ x.nested → y.size ≤ j := by
    intro y hy; have := nested_size hy; rw [hj] at this; omega
  have key : ∀ (y : Stmt E D), y ∈ x.nested → Stmt.gotoEntryFuel l k y = Stmt.gotoEntryFuel l j y := by
    intro y hy
    rw [ih k (by omega) y (Nat.le_trans (sub y hy) hkj), ih j (by omega) y (sub y hy)]
  cases x with
  | labeled lab t =>
      cases lab with
      | id _ m => simp only [Stmt.gotoEntryFuel]
      | _ => simp only [Stmt.gotoEntryFuel]; rw [key t (by simp [Stmt.nested])]
  | block _ ss _ =>
      simp only [Stmt.gotoEntryFuel]
      exact List.findSome?_congr (l := ss.toList) (fun y hy => key y (by simp [Stmt.nested, hy]))
  | ifStmt _ _ _ _ t e =>
      cases e with
      | some e' =>
          simp only [Stmt.gotoEntryFuel]
          rw [key t (by simp [Stmt.nested]), key e' (by simp [Stmt.nested])]
      | none => simp only [Stmt.gotoEntryFuel]; rw [key t (by simp [Stmt.nested])]
  | tryBlock _ c hs =>
      simp only [Stmt.gotoEntryFuel]
      rw [key c (by simp [Stmt.nested])]
      congr 1
      funext _
      exact List.findSome?_congr (l := hs.bodies) (fun y hy => key y (by simp [Stmt.nested, hy]))
  | whileStmt _ _ b => simp only [Stmt.gotoEntryFuel]; rw [key b (by simp [Stmt.nested])]
  | doWhile _ b _ => simp only [Stmt.gotoEntryFuel]; rw [key b (by simp [Stmt.nested])]
  | forStmt _ _ _ _ b => simp only [Stmt.gotoEntryFuel]; rw [key b (by simp [Stmt.nested])]
  | rangedFor _ _ _ _ b => simp only [Stmt.gotoEntryFuel]; rw [key b (by simp [Stmt.nested])]
  | _ => rfl

/-- [stmt.if]/1: a `goto` into the first substatement of an `if` enters
that substatement; the condition is not evaluated and the second
substatement is not executed, because the entry is the substatement
itself rather than the `if` statement. -/
theorem Stmt.gotoEntry_ifThen (l : Identifier) (a : AttributeSeq) (cx : Bool) (i : Option (InitStatement E D))
    (c : Condition E D) (t : Stmt E D) (e : Option (Stmt E D)) {b : Stmt E D}
    (h : Stmt.gotoEntry l t = some b) : Stmt.gotoEntry l (.ifStmt a cx i c t e) = some b := by
  have ht : t.size ≤ (Stmt.ifStmt a cx i c t e).size := by
    have := nested_size (s := .ifStmt a cx i c t e) (x := t) (by simp [Stmt.nested]); omega
  rw [Stmt.gotoEntry_eq] at h ⊢
  obtain ⟨j, hj⟩ : ∃ j, (Stmt.ifStmt a cx i c t e).size = j + 1 :=
    ⟨(Stmt.ifStmt a cx i c t e).size - 1, by have := Stmt.Stmt.size_pos (Stmt.ifStmt a cx i c t e); omega⟩
  rw [hj]
  simp only [Stmt.gotoEntryFuel]
  have htj : t.size ≤ j := by
    have := nested_size (s := Stmt.ifStmt a cx i c t e) (x := t) (by simp [Stmt.nested])
    rw [hj] at this; omega
  rw [Stmt.gotoEntryFuel_stable l j t htj]
  rw [h]
  rfl

/-- [stmt.if]/1: entering the second substatement of an `if` via a label
also skips the condition and never executes the first substatement. -/
theorem Stmt.gotoEntry_ifElse (l : Identifier) (a : AttributeSeq) (cx : Bool) (i : Option (InitStatement E D))
    (c : Condition E D) (t : Stmt E D) (e' : Stmt E D) {b : Stmt E D}
    (ht : Stmt.gotoEntry l t = none) (h : Stmt.gotoEntry l e' = some b) :
    Stmt.gotoEntry l (.ifStmt a cx i c t (some e')) = some b := by
  rw [Stmt.gotoEntry_eq] at h ht ⊢
  obtain ⟨j, hj⟩ : ∃ j, (Stmt.ifStmt a cx i c t (some e')).size = j + 1 :=
    ⟨(Stmt.ifStmt a cx i c t (some e')).size - 1, by have := Stmt.Stmt.size_pos (Stmt.ifStmt a cx i c t (some e')); omega⟩
  rw [hj]
  simp only [Stmt.gotoEntryFuel]
  have htj : t.size ≤ j := by
    have := nested_size (s := Stmt.ifStmt a cx i c t (some e')) (x := t) (by simp [Stmt.nested])
    rw [hj] at this; omega
  have hej : e'.size ≤ j := by
    have := nested_size (s := Stmt.ifStmt a cx i c t (some e')) (x := e') (by simp [Stmt.nested])
    rw [hj] at this; omega
  rw [Stmt.gotoEntryFuel_stable l j t htj, Stmt.gotoEntryFuel_stable l j e' hej]
  rw [ht, h]
  rfl

/-- Inversion for `orElse`. -/
theorem Option.orElse_eq_some_inv {α : Type} {a : Option α} {b : Unit → Option α} {x : α}
    (h : a.orElse b = some x) : a = some x ∨ (a = none ∧ b () = some x) := by
  cases a with
  | some y => simp at h; exact Or.inl (by rw [h])
  | none => simp at h; exact Or.inr ⟨rfl, h⟩

set_option linter.unusedSimpArgs false in
/-- `List.findSome?` finds an element of the list. -/
theorem List.findSome?_mem {α β : Type} (f : α → Option β) : ∀ (l : List α) b, l.findSome? f = some b →
    ∃ x, x ∈ l ∧ f x = some b := by
  intro l
  induction l with
  | nil => intro b h; simp at h
  | cons x xs ih =>
      intro b h
      simp only [List.findSome?_cons] at h
      cases hx : f x with
      | some b' => rw [hx] at h; cases h; exact ⟨x, List.mem_cons_self .., hx⟩
      | none =>
          simp only [List.findSome?_cons, hx] at h
          obtain ⟨y, hy, fy⟩ := ih b h
          exact ⟨y, List.mem_cons_of_mem _ hy, fy⟩

/-- Entering at a label yields a `GotoTarget` of the statement ([stmt.label]/1,
[stmt.goto]/1). -/
theorem Stmt.gotoEntry_sound (l : Identifier) : ∀ (n : Nat) (s : Stmt E D), s.size ≤ n →
    ∀ b, Stmt.gotoEntryFuel l n s = some b → GotoTarget l s b := by
  intro n
  induction n with
  | zero => intro s h; exact absurd h (by have := Stmt.Stmt.size_pos s; omega)
  | succ k ih =>
      intro s h b hb
      obtain ⟨j, hj⟩ : ∃ j, s.size = j + 1 := ⟨s.size - 1, by have := Stmt.Stmt.size_pos s; omega⟩
      have hkJ : j ≤ k := by rw [hj] at h; omega
      have hb' : Stmt.gotoEntryFuel l (j + 1) s = some b := by
        rw [Stmt.gotoEntryFuel_stable l (j + 1) s (by rw [hj]; exact Nat.le_refl _),
            ← Stmt.gotoEntryFuel_stable l (k + 1) s h]
        exact hb
      have sub : ∀ (y : Stmt E D), y ∈ s.nested → y.size ≤ j := by
        intro y hy; have := nested_size hy; rw [hj] at this; omega
      have ihj : ∀ (y : Stmt E D), y ∈ s.nested → ∀ b, Stmt.gotoEntryFuel l j y = some b → GotoTarget l y b := by
        intro y hy b' hyb
        rw [Stmt.gotoEntryFuel_stable l j y (sub y hy)] at hyb
        exact ih y (by have := sub y hy; omega) b' (by
          rw [Stmt.gotoEntryFuel_stable l k y (by have := sub y hy; omega)]
          exact hyb)
      cases s with
      | labeled lab t =>
          cases lab with
          | id _ m =>
              simp only [Stmt.gotoEntryFuel] at hb'
              by_cases hm : m = l
              · simp only [hm, ite_true] at hb'
                have st := Option.some.inj hb'
                subst st
                subst hm
                exact GotoTarget.here
              · simp only [hm, ite_false] at hb'; exact absurd hb' (by simp)
          | _ => exact GotoTarget.label (ihj t (by simp [Stmt.nested]) b hb')
      | block a ss ls =>
          obtain ⟨x, hx, hx'⟩ := List.findSome?_mem _ _ b hb'
          exact GotoTarget.block hx (ihj x (by simp [Stmt.nested, hx]) b hx')
      | ifStmt a cx i c t e =>
          simp only [Stmt.gotoEntryFuel] at hb'
          cases ht : Stmt.gotoEntryFuel l j t with
          | some t' =>
              rw [ht] at hb'
              simp at hb'
              subst hb'
              exact GotoTarget.ifThen (ihj t (by simp [Stmt.nested]) t' ht)
          | none =>
              rw [ht] at hb'
              simp at hb'
              cases e with
              | some e' => exact GotoTarget.ifElse (ihj e' (by simp [Stmt.nested]) b hb')
              | none => simp at hb'
      | tryBlock a c hs =>
          simp only [Stmt.gotoEntryFuel] at hb'
          cases ht : Stmt.gotoEntryFuel l j c with
          | some c' =>
              rw [ht] at hb'
              simp at hb'
              subst hb'
              exact GotoTarget.tryBody (ihj c (by simp [Stmt.nested]) c' ht)
          | none =>
              rw [ht] at hb'
              rcases Option.orElse_eq_some_inv hb' with ⟨-, hb'⟩
              obtain ⟨x, hx, hx'⟩ := List.findSome?_mem _ _ b hb'
              exact GotoTarget.handler (by exact hx)
                (ihj x (by simp [Stmt.nested, hx]) b hx')
      | whileStmt _ _ b' => exact GotoTarget.body (ihj b' (by simp [Stmt.nested]) b hb')
      | doWhile _ b' _ => exact GotoTarget.doBody (ihj b' (by simp [Stmt.nested]) b hb')
      | forStmt _ _ _ _ b' => exact GotoTarget.forBody (ihj b' (by simp [Stmt.nested]) b hb')
      | rangedFor _ _ _ _ b' => exact GotoTarget.rangeBody (ihj b' (by simp [Stmt.nested]) b hb')
      | _ => simp only [Stmt.gotoEntryFuel] at hb'; exact absurd hb' (by simp)

/-- [stmt.goto]/1, [stmt.if]/1: the statement entered by a `goto` is the
statement of a labeled-statement with that identifier inside the target. -/
theorem Stmt.gotoEntry_sound' (l : Identifier) (s : Stmt E D) (b : Stmt E D)
    (h : Stmt.gotoEntry l s = some b) : GotoTarget l s b :=
  Stmt.gotoEntry_sound l s.size s (Nat.le_refl _) b h

/-! ### [stmt.switch]/2 and [stmt.switch]/4 -/

/-- The kinds of a `switch` condition's type ([stmt.switch]/2): integral,
enumeration, class, or anything else (ill-formed). -/
inductive ConditionKind where
  | integral
  | enumeration
  | classType
  | other
  deriving Repr, DecidableEq, Inhabited

/-- Typing facts for `switch` conditions ([stmt.switch]/2). -/
structure SwitchTyping (V : Type) where
  /-- The kind of the type of a value. -/
  kindOf : V → ConditionKind
  /-- Contextual implicit conversion of a class type to an integral or
  enumeration type. -/
  convert : V → Option V
  /-- Integral promotion. -/
  promote : V → V
  /-- A class-typed value converts to an integral or enumeration value. -/
  convert_kind : ∀ v v', convert v = some v' → kindOf v = .classType →
      kindOf v' = .integral ∨ kindOf v' = .enumeration
  /-- Every class-typed value has a conversion (otherwise the condition is
  ill-formed). -/
  converts : ∀ v, kindOf v = .classType → (convert v).isSome = true
  /-- Promotion preserves integral-or-enumeration kind. -/
  promote_kind : ∀ v, (kindOf v = .integral ∨ kindOf v = .enumeration) →
      kindOf (promote v) = .integral ∨ kindOf (promote v) = .enumeration

/-- [stmt.switch]/2: the *adjusted* value of the condition: a class type is
contextually implicitly converted to an integral or enumeration type,
which is then subject to integral promotions; `none` if the type is not
integral, enumeration or class. -/
def SwitchTyping.adjusted (T : SwitchTyping V) (v : V) : Option V :=
  match T.kindOf v with
  | .integral | .enumeration => some (T.promote v)
  | .classType => (T.convert v).map T.promote
  | .other => none

/-- [stmt.switch]/2: the adjusted value has integral or enumeration type. -/
theorem SwitchTyping.adjusted_kind (T : SwitchTyping V) {v v' : V} (h : T.adjusted v = some v') :
    T.kindOf v' = .integral ∨ T.kindOf v' = .enumeration := by
  unfold SwitchTyping.adjusted at h
  cases hk : T.kindOf v with
  | integral => rw [hk] at h; simp at h; subst h; exact T.promote_kind _ (Or.inl hk)
  | enumeration => rw [hk] at h; simp at h; subst h; exact T.promote_kind _ (Or.inr hk)
  | classType =>
      rw [hk] at h
      cases hc : T.convert v with
      | some w => rw [hc] at h; simp at h; subst h; exact T.promote_kind _ (T.convert_kind v w hc hk)
      | none => rw [hc] at h; simp at h
  | other => rw [hk] at h; simp at h

/-- [stmt.switch]/2: a value of integral, enumeration or class type always
has an adjusted value. -/
theorem SwitchTyping.adjusted_isSome (T : SwitchTyping V) {v : V} (h : T.kindOf v ≠ .other) :
    (T.adjusted v).isSome = true := by
  unfold SwitchTyping.adjusted
  cases hk : T.kindOf v with
  | integral | enumeration => simp
  | classType => simp [T.converts v hk]
  | other => exact absurd hk h

/-- [stmt.switch]/2: whether a `case` constant is a converted constant
expression of the adjusted type of the switch condition: its value, after
the same adjustment, compares equal to the adjusted condition value. -/
def caseConstantAdjusted (H : Hooks E D St V) (T : SwitchTyping V) (v : V) (k : E) : Bool :=
  (T.adjusted v).bind (fun va => (H.constValue k).bind (fun vk =>
    (T.adjusted vk).bind (fun vka => H.valuesEqual va vka))) = some true

/-- [stmt.switch]/2: a `case` constant of the adjusted type matches the
adjusted condition value. -/
theorem caseMatches_of_adjusted (H : Hooks E D St V) (T : SwitchTyping V) {v va : V} {k : E}
    (hcons : ∀ va vk vka, T.adjusted vk = some vka → H.valuesEqual va vka = some true →
      H.valuesEqual va vk = some true)
    (hv : T.adjusted v = some va) (h : caseConstantAdjusted H T v k) : caseMatches H va k := by
  have h' : caseConstantAdjusted H T v k = true := h
  cases hk : H.constValue k with
  | none =>
      simp only [caseConstantAdjusted, hk, hv, decide_eq_true_eq, Option.bind_some, Option.bind_none] at h'
      exact absurd h' (by simp)
  | some vk =>
      cases hka : T.adjusted vk with
      | none =>
          simp only [caseConstantAdjusted, hk, hka, hv, decide_eq_true_eq, Option.bind_some,
            Option.bind_none] at h'
          exact absurd h' (by simp)
      | some vka =>
          simp only [caseConstantAdjusted, hk, hka, hv, decide_eq_true_eq, Option.bind_some] at h'
          show decide ((H.constValue k).bind (H.valuesEqual va) = some true) = true
          exact decide_eq_true (by
            rw [hk, Option.bind_some]
            exact hcons va vk vka hka h')

/-- [stmt.switch]/2: all `case` constants of a switch body shall be of the
adjusted type. -/
def caseConstantsAllAdjusted (H : Hooks E D St V) (T : SwitchTyping V) (v : V) (b : Stmt E D) : Bool :=
  (caseConstants b).all (caseConstantAdjusted H T v)

/-- [stmt.switch]/4: a `case` or `default` label is associated with the
smallest enclosing `switch`; the constants of a nested `switch` are not
counted by the outer one. -/
theorem caseConstants_switch (a : AttributeSeq) (i : Option (InitStatement E D)) (c : Condition E D)
    (b : Stmt E D) : caseConstants (.switch a i c b) = [] := rfl

/-- [stmt.switch]/4: likewise for `default` labels. -/
theorem defaultCount_switch (a : AttributeSeq) (i : Option (InitStatement E D)) (c : Condition E D)
    (b : Stmt E D) : defaultCount (.switch a i c b) = 0 := rfl

/-- [stmt.switch]/4: a nested `switch` body is never entered when selecting
a label of the outer `switch`. -/
theorem enter_switch_none (a : AttributeSeq) (i : Option (InitStatement E D)) (c : Condition E D)
    (b : Stmt E D) (p : Label E → Bool) : enter (.switch a i c b) p = none := rfl

/-- [stmt.switch]/6: `case` and `default` labels do not alter the flow of
control: entering at a label keeps the following statements, which then
execute in sequence. -/
theorem StepsSeq.enter_continues (H : Hooks E D St V) (l : Label E) (s : Stmt E D) (ss : StmtList E D)
    (σ σ' : St) (r : Result St) (hs : Steps H s σ (.normal σ'))
    (hrest : StepsSeq H ss σ' r) : StepsSeq H (.cons (.labeled l s) ss) σ r :=
  StepsSeq.cons _ _ _ _ _ _ (Steps.labeled _ _ _ _ _ hs) hrest

end CppStd.Statements.Part01
