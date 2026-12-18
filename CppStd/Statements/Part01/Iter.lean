import CppStd.Statements.Part01.Select

/-!
# Iteration and expansion statements
([stmt.iter], [stmt.iter.general], [stmt.while], [stmt.do], [stmt.for],
[stmt.ranged], [stmt.expand])
-/

namespace CppStd.Statements.Part01

/-- The substatement of an iteration statement ([stmt.iter.general]/1). -/
def Stmt.iterationBody : Stmt E D → Option (Stmt E D)
  | .whileStmt _ _ b | .doWhile _ b _ | .forStmt _ _ _ _ b | .rangedFor _ _ _ _ b => some b
  | _ => none

/-- [stmt.iter.general]/2: "If the substatement in an iteration-statement is
a single statement and not a compound-statement, it is as if it was
rewritten to be a compound-statement containing the original statement." -/
def Stmt.bodyAsBlock : Stmt E D → Stmt E D
  | .whileStmt a c b => .whileStmt a c (wrap b)
  | .doWhile a b e => .doWhile a (wrap b) e
  | .forStmt a i c e b => .forStmt a i c e (wrap b)
  | .rangedFor a i d x b => .rangedFor a i d x (wrap b)
  | s => s
where
  /-- Wraps a statement in a block unless it already is one. -/
  wrap (b : Stmt E D) : Stmt E D :=
    match b with
    | .block _ _ _ => b
    | _ => .block [] (StmtList.ofList [b]) []

/-- A block with a single statement executes as that statement. -/
theorem Steps.block_single_iff {H : Hooks E D St V} {b : Stmt E D} {σ : St} {r : Result St} :
    Steps H (.block [] (StmtList.ofList [b]) []) σ r ↔ Steps H b σ r := by
  constructor
  · intro h
    cases StepsSeq.cons_inv (Steps.block_inv h) with
    | inl h => obtain ⟨_, hstep, hnil⟩ := h; rw [StepsSeq.nil_eq hnil]; exact hstep
    | inr h => obtain ⟨hstep, _⟩ := h; exact hstep
  · intro h; exact Steps.block _ _ _ _ _ _ (StepsSeq.single h)

/-- Inversion for a `while` statement ([stmt.while]/1, [stmt.break]/2,
[stmt.cont]/2): either the condition is `false`, or it is `true` and the
body ended normally or with a plain `continue` (the loop repeats), with a
plain `break` (the loop completes normally), or with a result that
leaves the loop. -/
theorem Steps.while_inv {H : Hooks E D St V} {a : AttributeSeq} {c : Condition E D} {b : Stmt E D}
    {σ : St} {r : Result St} (h : Steps H (.whileStmt a c b) σ r) :
    (∃ σ₁ v, condValue H c σ = some (σ₁, v) ∧ H.toBool v = some false ∧ r = .normal σ₁) ∨
    (∃ σ₁ v σ' r', condValue H c σ = some (σ₁, v) ∧ H.toBool v = some true ∧
      (r' = .normal σ' ∨ r' = .cont none σ') ∧ Steps H b σ₁ r' ∧ Steps H (.whileStmt a c b) σ' r) ∨
    (∃ σ₁ v σ', condValue H c σ = some (σ₁, v) ∧ H.toBool v = some true ∧
      Steps H b σ₁ (.brk none σ') ∧ r = .normal σ') ∨
    (∃ σ₁ v, condValue H c σ = some (σ₁, v) ∧ H.toBool v = some true ∧ r.isExit = true ∧
      Steps H b σ₁ r) := by
  cases h with
  | whileFalse a c b σ σ₁ v hc hb => exact Or.inl ⟨σ₁, v, hc, hb, rfl⟩
  | «while» a c b σ σ₁ v σ' r hc hb hbody hloop =>
      exact Or.inr (Or.inl ⟨σ₁, v, σ', .normal σ', hc, hb, Or.inl rfl, hbody, hloop⟩)
  | whileCont a c b σ σ₁ v σ' r hc hb hbody hloop =>
      exact Or.inr (Or.inl ⟨σ₁, v, σ', .cont none σ', hc, hb, Or.inr rfl, hbody, hloop⟩)
  | «whileBreak» a c b σ σ₁ v σ' hc hb hbody =>
      exact Or.inr (Or.inr (Or.inl ⟨σ₁, v, σ', hc, hb, hbody, rfl⟩))
  | «whileExit» a c b σ σ₁ v r hc hb hx hbody =>
      exact Or.inr (Or.inr (Or.inr ⟨σ₁, v, hc, hb, hx, hbody⟩))

/- [stmt.iter.general]/2: the equivalence of `while (c) b` with `while (c) { b }`
needs induction on the derivation, which the plain inductive `Steps` relation
does not support without fuel; the one-step decomposition is `Steps.while_inv`
together with `Steps.block_single_iff` (a block with one statement runs as
that statement). -/

/-- The identifier of a label, or the empty string for a `case` or
`default` label. -/
def Label.idName : Label E → Identifier
  | .id _ n => n
  | .case _ _ | .default _ => ""

/-- [stmt.while]/2: `while ( condition ) statement` is equivalent to
`label: { if ( condition ) { statement goto label ; } }`. The
equivalent form, with the label and the `goto` that restarts the loop. -/
def Stmt.whileDesugar (label : Label E) : Stmt E D → Stmt E D
  | .whileStmt _ c b =>
      .labeled label (.block [] (StmtList.ofList
        [.ifStmt [] false none c (.block [] (StmtList.ofList [b, .goto [] (label.idName)]) []) none]) [])
  | s => s

/-- [stmt.while]/1: the test takes place before each execution of the
substatement: a `false` condition executes nothing. -/
theorem Steps.whileFalse_iff {H : Hooks E D St V} {a : AttributeSeq} {c : Condition E D} {b : Stmt E D}
    {σ σ₁ : St} {v : V} (hc : condValue H c σ = some (σ₁, v)) (hb : H.toBool v = some false) :
    Steps H (.whileStmt a c b) σ (.normal σ₁) :=
  Steps.whileFalse _ _ _ _ _ _ _ hc hb

/-- [stmt.while]/1: a `true` condition with a body ending in a plain
`break` completes the loop normally ([stmt.break]/2). -/
theorem Steps.whileBreak_iff {H : Hooks E D St V} {a : AttributeSeq} {c : Condition E D} {b : Stmt E D}
    {σ σ₁ σ' : St} {v : V} (hc : condValue H c σ = some (σ₁, v)) (hb : H.toBool v = some true)
    (hbody : Steps H b σ₁ (.brk none σ')) : Steps H (.whileStmt a c b) σ (.normal σ') :=
  Steps.whileBreak _ _ _ _ _ _ _ _ hc hb hbody

/-- [stmt.cont]/2: a plain `continue` in a `while` body jumps to the loop's
condition. -/
theorem Steps.whileCont_iff {H : Hooks E D St V} {a : AttributeSeq} {c : Condition E D} {b : Stmt E D}
    {σ σ₁ σ' : St} {v : V} (hc : condValue H c σ = some (σ₁, v)) (hb : H.toBool v = some true)
    (hbody : Steps H b σ₁ (.cont none σ')) (hloop : Steps H (.whileStmt a c b) σ' r) :
    Steps H (.whileStmt a c b) σ r :=
  Steps.whileCont _ _ _ _ _ _ _ _ _ hc hb hbody hloop

/-- [stmt.while]/1: when the body leaves the loop with a `return`, `co_return`,
`goto` or a labelled `break`/`continue`, the loop is exited with that result. -/
theorem Steps.whileExit_iff {H : Hooks E D St V} {a : AttributeSeq} {c : Condition E D} {b : Stmt E D}
    {σ σ₁ : St} {v : V} {r : Result St} (hc : condValue H c σ = some (σ₁, v)) (hb : H.toBool v = some true)
    (hx : r.isExit = true) (hbody : Steps H b σ₁ r) : Steps H (.whileStmt a c b) σ r :=
  Steps.whileExit _ _ _ _ _ _ _ _ hc hb hx hbody


/-! ## [stmt.do] -/

/-- [stmt.do]/1: the expression of a `do` statement is contextually converted
to `bool`; if that conversion is ill-formed, the program is ill-formed. -/
def doExpressionWF (H : Hooks E D St V) (e : E) (σ : St) : Conformance :=
  match H.eval e σ with
  | some (_, v) => if (H.toBool v).isSome then .wellFormed else .illFormed
  | none => .wellFormed

/-- [stmt.do]/1: "The test takes place after each execution of the
statement": a `false` expression after the body completes the loop
normally. -/
theorem Steps.doWhileFalse_iff {H : Hooks E D St V} {a : AttributeSeq} {b : Stmt E D} {e : E}
    {σ σ' σ'' : St} {v : V} (hbody : Steps H b σ (.normal σ')) (he : H.eval e σ' = some (σ'', v))
    (hb : H.toBool v = some false) : Steps H (.doWhile a b e) σ (.normal σ'') :=
  Steps.doWhileFalse _ _ _ _ _ _ _ _ hbody he hb

/-- [stmt.do]/1 with a `continue`: the condition is still tested. -/
theorem Steps.doWhile_contFalse {H : Hooks E D St V} {a : AttributeSeq} {b : Stmt E D} {e : E}
    {σ σ' σ'' : St} {v : V} (hbody : Steps H b σ (.cont none σ')) (he : H.eval e σ' = some (σ'', v))
    (hb : H.toBool v = some false) : Steps H (.doWhile a b e) σ (.normal σ'') :=
  Steps.doWhileContFalse _ _ _ _ _ _ _ _ hbody he hb

/-- [stmt.break]/2 for `do`: a plain `break` in the body leaves the loop. -/
theorem Steps.doWhileBreak_eq {H : Hooks E D St V} {a : AttributeSeq} {b : Stmt E D} {e : E}
    {σ σ' : St} (hbody : Steps H b σ (.brk none σ')) : Steps H (.doWhile a b e) σ (.normal σ') :=
  Steps.doWhileBreak _ _ _ _ _ _ hbody

/-! ## [stmt.for] -/

/-- [stmt.for]/1: `for ( init-statement condition_opt ; expression_opt )
statement` is equivalent to `{ init-statement while ( condition )
{ statement expression ; } }`, except that the init-statement is in the
same scope as the condition and that a `continue` in the statement (not
enclosed in another iteration statement) executes `expression` before
re-evaluating `condition`. A missing condition is the implied `while
(true)`; `trueExpr` is the expression `true`. -/
def Stmt.forDesugar (trueExpr : E) : Stmt E D → Stmt E D
  | .forStmt _ i c e b =>
      .block [] (StmtList.ofList [i.toStmt,
        .whileStmt [] (c.getD (.expr trueExpr))
          (.block [] (StmtList.ofList ([b] ++ (match e with | some e => [.expr [] (some e)] | none => []))) [])]) []
  | s => s

/-- [stmt.for]/2: "Either or both of the condition and the expression can
be omitted. A missing condition makes the implied while clause equivalent
to `while (true)`": the condition test always succeeds. -/
theorem forCond_none (H : Hooks E D St V) (σ : St) : forCond H none σ = some σ := rfl

/-- A present condition is tested with the contextual conversion to
`bool`. -/
theorem forCond_some (H : Hooks E D St V) (c : Condition E D) (σ σ₁ : St) (v : V)
    (hc : condValue H c σ = some (σ₁, v)) (hb : H.toBool v = some true) : forCond H (some c) σ = some σ₁ := by
  simp [forCond, hc, hb]

/-- A `false` condition ends the loop normally. -/
theorem ForLoop.terminates (H : Hooks E D St V) (a : AttributeSeq) (c : Condition E D) (e : Option E)
    (b : Stmt E D) (σ σ₁ : St) (v : V) (hc : condValue H c σ = some (σ₁, v)) (hb : H.toBool v = some false) :
    ForLoop H a (some c) e b σ (.normal σ₁) :=
  ForLoop.testFalse _ _ _ _ _ _ _ _ hc hb

/-- The `for` statement runs its init-statement once, then the loop
([stmt.for]/1). -/
theorem Steps.forStmt_iff {H : Hooks E D St V} {a : AttributeSeq} {i : InitStatement E D}
    {c : Option (Condition E D)} {e : Option E} {b : Stmt E D} {σ : St} {r : Result St} :
    Steps H (.forStmt a i c e b) σ r ↔ ∃ σ', Steps H i.toStmt σ (.normal σ') ∧ ForLoop H a c e b σ' r := by
  constructor
  · intro h
    cases h with
    | forStmt _ _ _ _ _ _ σ' _ hi hloop => exact ⟨σ', hi, hloop⟩
  · rintro ⟨σ', hi, hloop⟩
    exact Steps.forStmt _ _ _ _ _ _ _ _ _ hi hloop

/-- The iteration expression is evaluated after each iteration, before
the next test ([stmt.for]/1). -/
theorem ForLoop.iterExpr_intro (H : Hooks E D St V) (a : AttributeSeq) (c : Option (Condition E D)) (e : E)
    (b : Stmt E D) (σ σ₁ σ' σ'' : St) (v : V) (hc : forCond H c σ = some σ₁)
    (hbody : Steps H b σ₁ (.normal σ')) (he : H.eval e σ' = some (σ'', v)) (r : Result St)
    (hnext : Steps H (.forStmt a (.exprStmt none) c (some e) b) σ'' r) :
    ForLoop H a c (some e) b σ r :=
  ForLoop.iterExpr _ _ _ _ _ _ _ _ _ _ _ hc he hbody hnext

/-! ## [stmt.ranged] -/

/-- [stmt.ranged]/2: how `begin-expr` and `end-expr` are determined for the
range `range` (`auto && range = for-range-initializer`). -/
inductive RangeForm where
  /-- `range` is a reference to an array type: `begin-expr` is `range` and
  `end-expr` is `range + N` (ill-formed if the array is of unknown bound
  or incomplete type). -/
  | array
  /-- `range` is a reference to a class type `C` where member lookup finds
  `begin` and `end`: `range.begin()` and `range.end()`. -/
  | member
  /-- Otherwise: `begin(range)` and `end(range)` via argument-dependent
  lookup; ordinary unqualified lookup is not performed. -/
  | free
  deriving Repr, DecidableEq, Inhabited

/-- Facts about a `for-range-initializer` and its range that
[stmt.ranged]/2 needs; owned by [expr], [over.match] and [dcl.array]. -/
structure RangeFacts (E D : Type) where
  /-- Whether the range has reference-to-array type, with its bound if
  known and its element type complete. -/
  arrayBound : D → Operand E → Option Nat
  /-- Whether the range has class type whose scope has member `begin` and
  `end` declarations. -/
  hasMemberBeginEnd : D → Operand E → Bool
  /-- Whether the range has array type ([stmt.ranged]/2 rules out
  `begin`/`end` lookup for arrays). -/
  isArray : D → Operand E → Bool

/-- [stmt.ranged]/2: the form of the range for a given declaration and
initializer. An array of unknown bound or incomplete type makes the
program ill-formed. -/
def RangeFacts.form (F : RangeFacts E D) (d : ForRangeDecl D) (x : Operand E) :
    Conformance × RangeForm :=
  if F.isArray d.decl x then
    match F.arrayBound d.decl x with
    | some _ => (.wellFormed, .array)
    | none => (.illFormed, .array)
  else if F.hasMemberBeginEnd d.decl x then (.wellFormed, .member)
  else (.wellFormed, .free)

/-- The exposition-only hidden declarations of a range-based `for`
([stmt.ranged]/2): `range`, `begin`, `end`. -/
structure RangeHidden (D : Type) where
  /-- `auto && range = for-range-initializer ;` -/
  range : D
  /-- `auto begin = begin-expr ;` -/
  begin_ : D
  /-- `auto end = end-expr ;` -/
  end_ : D

/-- [stmt.ranged]/2: the loop `for ( ; begin != end ; ++begin ) { for-range-declaration = *begin ; statement }`
that the range-based `for` expands to, given the hidden declarations and
hooks for the loop's expressions. -/
def rangedForLoop (h : RangeHidden D) (d : ForRangeDecl D) (b : Stmt E D)
    (notEq : E) (incr : Option E) (deref : E) : Stmt E D :=
  .forStmt [] (.simpleDecl h.begin_)
    (some (.expr notEq)) incr
    (.block [] (StmtList.ofList [(.decl d.decl), .expr [] (some deref), b]) [])

/-- A range loop with no elements left completes normally
([stmt.ranged]/2.2). -/
theorem RangeLoop.done_eq (H : Hooks E D St V) (b : Stmt E D) (σ σ' : St)
    (h : H.rangeStep σ = some (σ', false)) : RangeLoop H b σ (.normal σ') :=
  RangeLoop.done _ _ _ _ h

/-- A `break` in a range loop body leaves the loop ([stmt.break]/2). -/
theorem RangeLoop.break_eq (H : Hooks E D St V) (b : Stmt E D) (σ σ' σ'' : St)
    (h : H.rangeStep σ = some (σ', true)) (hbody : Steps H b σ' (.brk none σ'')) :
    RangeLoop H b σ (.normal σ'') :=
  RangeLoop.brk _ _ _ _ _ h hbody

/-- A range-based `for` whose range initialization fails (ill-formed
range) does not execute. -/
theorem Steps.rangedFor_iff {H : Hooks E D St V} {a : AttributeSeq} {i : Option (InitStatement E D)}
    {d : ForRangeDecl D} {x : Operand E} {b : Stmt E D} {σ : St} {r : Result St} :
    Steps H (.rangedFor a i d x b) σ r ↔
      ∃ σ' σ₁, Steps H (initStmtOrSkip i) σ (.normal σ') ∧ H.initRange d.decl x σ' = some σ₁ ∧
        RangeLoop H b σ₁ r := by
  constructor
  · intro h
    cases h with
    | rangedFor _ _ _ _ _ _ _ σ₁ _ hi hr hloop => exact ⟨_, σ₁, hi, hr, hloop⟩
  · rintro ⟨σ', σ₁, hi, hr, hloop⟩
    exact Steps.rangedFor _ _ _ _ _ _ _ _ _ _ hi hr hloop

/-! ## [stmt.expand] -/

/-- [stmt.iter.general]/3: a trivially empty iteration statement is one of
the forms `while ( expression ) ;`, `while ( expression ) { }`,
`do ; while ( expression ) ;`, `do { } while ( expression ) ;`,
`for ( init-statement expression_opt ; ) ;`, `for ( init-statement
expression_opt ; ) { }`. -/
def Stmt.isTriviallyEmpty : Stmt E D → Bool
  | .whileStmt _ _ (.expr _ none) | .whileStmt _ _ (.block _ .nil _)
  | .doWhile _ (.expr _ none) _ | .doWhile _ (.block _ .nil _) _
  | .forStmt _ _ _ none (.expr _ none) | .forStmt _ _ _ none (.block _ .nil _) => true
  | _ => false

/-- [stmt.iter.general]/3: a trivial infinite loop is a trivially empty
iteration statement whose controlling expression is a constant expression
evaluating to `true`. -/
def Stmt.isTrivialInfiniteLoop (H : Hooks E D St V) (e : E) (s : Stmt E D) : Bool :=
  s.isTriviallyEmpty &&
    (match H.constValue e with
      | some v => H.toBool v == some true
      | none => false)

/-- [stmt.expand]/1: an `expansion-initializer` is an expression or an
`expansion-init-list`. -/
def Operand.isExpansionList : Operand E → Bool
  | .braced _ => true
  | .expr _ => false

/-- [stmt.expand]/3: the three kinds of expansion statement. -/
inductive ExpansionKind where
  /-- Enumerating: the `expansion-initializer` is an `expansion-init-list`. -/
  | enumerating
  /-- Iterating: an `expansion-iterable` expression. -/
  | iterating
  /-- Destructuring: any other expression. -/
  | destructuring
  deriving Repr, DecidableEq, Inhabited

/-- [stmt.expand]/2: whether an expression is expansion-iterable: it does
not have array type and either `begin-expr`/`end-expr` are of the form
`range.begin()`/`range.end()` or the argument-dependent lookups for
`begin(range)`/`end(range)` each find a viable candidate. -/
structure ExpansionFacts (E D : Type) where
  /-- Whether the expression has array type. -/
  isArray : E → Bool
  /-- Whether the member form `range.begin()` / `range.end()` applies. -/
  memberBeginEnd : E → Bool
  /-- Whether argument-dependent lookup finds viable `begin` and `end`. -/
  adlBeginEnd : E → Bool

/-- [stmt.expand]/2. -/
def ExpansionFacts.expansionIterable (F : ExpansionFacts E D) (e : E) : Bool :=
  !F.isArray e && (F.memberBeginEnd e || F.adlBeginEnd e)

/-- [stmt.expand]/3: the kind of an expansion statement. -/
def ExpansionFacts.kind (F : ExpansionFacts E D) (x : Operand E) : ExpansionKind :=
  match x with
  | .braced _ => .enumerating
  | .expr e => if F.expansionIterable e then .iterating else .destructuring

/-- [stmt.expand]/4: the number of expansions `N`: the number of elements
of the `expression-list` for an enumerating statement; for an iterating
statement the distance from `begin` to `end`, computed by a constant
evaluation; for a destructuring statement the structured binding size of
the type of the expansion-initializer (given by hooks). -/
def ExpansionFacts.count (F : ExpansionFacts E D) (distance : E → Option Nat) (bindingSize : E → Option Nat)
    (x : Operand E) : Option Nat :=
  match x with
  | .braced es => some es.length
  | .expr e =>
      if F.expansionIterable e then distance e else bindingSize e

/-- [stmt.expand]/4, enumerating: the statement sequence `S₀ … Sₙ₋₁` where
`Sᵢ` is `{ for-range-declaration = Eᵢ ; compound-statement }`. -/
def enumerate (d : ForRangeDecl D) (init : E → D) (b : StmtList E D) : List E → StmtList E D
  | [] => .nil
  | e :: es => .cons (.block [] (.cons (.decl (init e)) (.cons (.block [] b []) .nil)) []) (enumerate d init b es)

/-- [stmt.expand]/4, destructuring: when `N` is `0` the statement is
equivalent to `{ init-statement auto && range = expansion-initializer ; }`. -/
def destructuringZero (init : Option (InitStatement E D)) (range : D) : Stmt E D :=
  .block [] (StmtList.ofList ((match init with | some i => [i.toStmt] | none => []) ++ [.decl range])) []

/-- [stmt.expand]/2: the compound-statement of an expansion statement is a
control-flow-limited statement. -/
def expansionRequiresCFL (b : StmtList E D) : Conformance :=
  if caseLabelsOK.caseLabelsOKSeq false b = true then .wellFormed else .illFormed

/-- An expansion statement runs its init-statement, then the body once per
expansion, as the hook `expansionRuns` specifies. -/
theorem Steps.expansion_iff {H : Hooks E D St V} {a : AttributeSeq} {i : Option (InitStatement E D)}
    {d : ForRangeDecl D} {x : Operand E} {b : StmtList E D} {σ : St} {r : Result St} :
    Steps H (.expansion a i d x b) σ r ↔
      ∃ σ' σ'', Steps H (initStmtOrSkip i) σ (.normal σ') ∧
        H.expansionRuns d.decl x b.toList σ' = some σ'' ∧ r = .normal σ'' := by
  constructor
  · intro h
    cases h with
    | expansion _ _ _ _ _ _ _ σ'' hi hr => exact ⟨_, σ'', hi, hr, rfl⟩
  · rintro ⟨σ', σ'', hi, hr, rfl⟩
    exact Steps.expansion _ _ _ _ _ _ _ _ _ hi hr

/-- The expression of a condition, if it is one. -/
def Condition.expression? : Condition E D → Option E
  | .expr e => some e
  | _ => none

/-- The controlling expression of a trivially empty iteration statement: the
expression of a `while`, `do` or `for` statement ([stmt.iter.general]/3). -/
def Stmt.controllingExpression : Stmt E D → Option E
  | .whileStmt _ c _ => c.expression?
  | .doWhile _ _ e => some e
  | .forStmt _ _ _ (some e) _ => some e
  | _ => none

/-- [stmt.iter.general]/3: the controlling expression of a trivially empty
`while` statement is its condition. -/
example [Inhabited E] : (Stmt.whileStmt (D := Unit) [] (.expr (default : E)) (.expr [] none)).controllingExpression = some default :=
  rfl

/-- [stmt.iter.general]/3: a `do` statement's controlling expression is its
expression. -/
example [Inhabited E] : (Stmt.doWhile (D := Unit) [] (.expr [] none) (default : E)).controllingExpression = some default :=
  rfl

/-- [stmt.iter.general]/3: the trivially empty forms are recognized and a
loop with a non-empty statement is not trivially empty. -/
example : (Stmt.forStmt (E := Unit) (D := Unit) [] (.exprStmt none) none none (.expr [] none)).isTriviallyEmpty = true := rfl
example [Inhabited E] : (Stmt.whileStmt (D := Unit) [] (.expr (default : E)) (.block [] .nil [])).isTriviallyEmpty = true := rfl
example [Inhabited E] : (Stmt.doWhile (D := Unit) [] (.expr [] none) (default : E)).isTriviallyEmpty = true := rfl
example [Inhabited E] : (Stmt.whileStmt (D := Unit) [] (.expr (default : E)) (.expr [] (default : E))).isTriviallyEmpty = false := rfl

/-- [stmt.iter.general]/3: a `while (true) ;` is a trivial infinite loop. -/
example [Inhabited E] (H : Hooks E Unit St V) (v : V) (hc : H.constValue default = some v) (hb : H.toBool v = some true) :
    (Stmt.whileStmt (D := Unit) [] (.expr (default : E)) (.expr [] none)).isTrivialInfiniteLoop H default = true := by
  simp [Stmt.isTrivialInfiniteLoop, Stmt.isTriviallyEmpty, hc, hb]

/-- Implementation choice for a trivial infinite loop: its statement is
replaced with a call to `std::this_thread::yield`; whether this
replacement occurs on freestanding implementations is
implementation-defined ([stmt.iter.general]/3). -/
structure TrivialLoopImpl (E D : Type) where
  /-- Whether the implementation is freestanding. -/
  freestanding : Bool
  /-- Whether the replacement is performed on this freestanding
  implementation. -/
  replaceOnFreestanding : Bool
  /-- The replacement statement: a call to `std::this_thread::yield`. -/
  yieldCall : Stmt E D

/-- Whether the trivial infinite loop's statement is replaced. -/
def TrivialLoopImpl.replaces (impl : TrivialLoopImpl E D) : Bool :=
  !impl.freestanding || impl.replaceOnFreestanding

/-- Replaces the (empty) statement of the loop with the `yield` call. -/
def TrivialLoopImpl.expandBody (impl : TrivialLoopImpl E D) : Stmt E D → Stmt E D
  | .whileStmt a c _ => .whileStmt a c impl.yieldCall
  | .doWhile a _ e => .doWhile a impl.yieldCall e
  | .forStmt a i c e _ => .forStmt a i c e impl.yieldCall
  | s => s

/-- [stmt.iter.general]/3: the statement of a trivial infinite loop is
replaced with a call to `std::this_thread::yield` on implementations that
perform the replacement. -/
def TrivialLoopImpl.expand (impl : TrivialLoopImpl E D) (H : Hooks E D St V) (e : E) (s : Stmt E D) :
    Stmt E D :=
  if s.isTrivialInfiniteLoop H e && impl.replaces
  then impl.expandBody s
  else s

/-- A statement that is not a trivial infinite loop is left unchanged. -/
theorem TrivialLoopImpl.expand_of_notTrivial (impl : TrivialLoopImpl E D) (H : Hooks E D St V) (e : E)
    (s : Stmt E D) (h : s.isTriviallyEmpty = false) : impl.expand H e s = s := by
  simp [TrivialLoopImpl.expand, Stmt.isTrivialInfiniteLoop, h, Bool.false_and]

/-! ### [stmt.expand]/5: the equivalent compound-statement -/

theorem StmtList.toList_append (E D : Type) (l₁ l₂ : StmtList E D) :
    (l₁.append l₂).toList = l₁.toList ++ l₂.toList := by
  refine StmtList.inductOn (P := fun l => (l.append l₂).toList = l.toList ++ l₂.toList) ?_
    (fun h t ih => ?_) l₁
  · simp [StmtList.append, StmtList.toList]
  · simp [StmtList.append, StmtList.toList, ih]

theorem StmtList.append_assoc (E D : Type) (l₁ l₂ l₃ : StmtList E D) :
    (l₁.append l₂).append l₃ = l₁.append (l₂.append l₃) := by
  refine StmtList.inductOn (P := fun l => (l.append l₂).append l₃ = l.append (l₂.append l₃)) ?_
    (fun h t ih => ?_) l₁
  · rfl
  · simp [StmtList.append, ih]

/-- The declared name of a for-range-declaration (either form). -/
def ForRangeDecl.name : ForRangeDecl D → D
  | .declarator x => x
  | .structured x => x

/-- Hooks that build the declarations of an expansion statement's equivalent
compound-statement ([stmt.expand]/5).  The expressions are left abstract;
the hooks only fix the shapes `range = (x)`, `begin = begin-expr`,
`iter = begin + i`, `d = *iter`, `d = vᵢ` and `auto&& u₀, …, uₙ₋₁ = x`. -/
structure DesugarHooks (E D : Type) where
  /-- `constexprᵒᵖᵗ decltype(auto) range = (x)`, from the declared name. -/
  rangeDecl : D → D
  /-- `constexprᵒᵖᵗ auto begin = begin-expr`. -/
  beginDecl : D → D
  /-- `constexprᵒᵖᵗ auto iter = begin + i`. -/
  iterDecl : D → Nat → D
  /-- `for-range-declaration = *iter`. -/
  derefDecl : D → D
  /-- `for-range-declaration = vᵢ` (`uᵢ`, or `static_cast<decltype(uᵢ&&)>(uᵢ)`
  when the expansion-initializer is not an lvalue). -/
  elementDecl : D → Nat → D
  /-- `for-range-declaration = Eᵢ` for the `i`-th element of an
  expression-list (enumerating). -/
  elementDeclOf : D → E → D
  /-- `constexprᵒᵖᵗ auto&& u₀, …, uₙ₋₁ = x`. -/
  bindingDecl : D → Nat → D

/-- [stmt.expand]/5: `constexpr` is present in the declarations of `range`,
`begin`, `iter` and the structured binding if and only if it is one of the
decl-specifiers of the for-range-declaration.  The decl-specifier-seq is
abstracted into a predicate on the declaration. -/
def constexprPresent (specHasConstexpr : D → Bool) (d : ForRangeDecl D) : Bool :=
  match d with
  | .declarator x => specHasConstexpr x
  | .structured x => specHasConstexpr x

theorem constexprPresent_of_mem {D : Type} {specHasConstexpr : D → Bool} {x : D}
    (h : specHasConstexpr x = true) :
    constexprPresent specHasConstexpr (.declarator x) = true ∧
      constexprPresent specHasConstexpr (.structured x) = true := by
  simp [constexprPresent, h]

/-- [stmt.expand]/5, iterating: the `i`-th instantiation
`{ auto iter = begin + i; for-range-declaration = *iter; compound-statement }`. -/
def iterBody {E D : Type} (dh : DesugarHooks E D) (d : ForRangeDecl D) (b : StmtList E D) (i : Nat) : Stmt E D :=
  .block [] (StmtList.ofList
    [.decl (dh.iterDecl d.name i), .decl (dh.derefDecl d.name), .block [] b []]) []

/-- [stmt.expand]/5, destructuring: the `i`-th instantiation
`{ for-range-declaration = vᵢ; compound-statement }`. -/
def elementBody {E D : Type} (dh : DesugarHooks E D) (d : ForRangeDecl D) (b : StmtList E D) (i : Nat) : Stmt E D :=
  .block [] (StmtList.ofList [.decl (dh.elementDecl d.name i), .block [] b []]) []

/-- [stmt.expand]/5: the compound-statement an expansion statement `S` is
equivalent to. -/
def expansionDesugar {E D : Type} (dh : DesugarHooks E D) (F : ExpansionFacts E D) (distance : E → Option Nat)
    (bindingSize : E → Option Nat) (init : Option (InitStatement E D))
    (d : ForRangeDecl D) (x : Operand E) (b : StmtList E D) : Stmt E D :=
  let initStmts : List (Stmt E D) := match init with | some i => [InitStatement.toStmt i] | none => []
  match x with
  | .braced es =>
      .block [] (StmtList.append (StmtList.ofList initStmts) (enumerate (E := E) d (dh.elementDeclOf d.name) b es)) []
  | .expr e =>
      if F.expansionIterable e then
        .block [] (StmtList.append (StmtList.ofList (initStmts ++
          [.decl (dh.rangeDecl d.name), .decl (dh.beginDecl d.name)]))
          (StmtList.ofList (match F.count distance bindingSize (.expr e) with
            | some n => (List.range n).map (iterBody dh d b)
            | none => []))) []
      else
        match F.count distance bindingSize (.expr e) with
        | some 0 => destructuringZero init (dh.rangeDecl d.name)
        | some n =>
            .block [] (StmtList.append (StmtList.ofList (initStmts ++ [.decl (dh.bindingDecl d.name n)]))
              (StmtList.ofList ((List.range n).map (elementBody dh d b)))) []
        | none => .block [] .nil []

/-- [stmt.expand]/5: the body of an enumerating expansion has one
instantiation per element of the expression-list. -/
theorem enumerate_length {E D : Type} (d : ForRangeDecl D) (init : E → D) (b : StmtList E D) (es : List E) :
    (enumerate d init b es).toList.length = es.length := by
  induction es with
  | nil => simp [enumerate, StmtList.toList]
  | cons e es ih => simp [enumerate, StmtList.toList, ih]

/-- [stmt.expand]/5: for an enumerating expansion statement the equivalent
compound-statement is `{ init-statement ; S₀ ; … ; Sₙ₋₁ }` with one
instantiation per element of the expression-list. -/
theorem expansionDesugar_braced {E D : Type} (dh : DesugarHooks E D) (F : ExpansionFacts E D)
    (distance : E → Option Nat) (bindingSize : E → Option Nat)
    (init : Option (InitStatement E D)) (d : ForRangeDecl D) (es : List E) (b : StmtList E D) :
    expansionDesugar dh F distance bindingSize init d (.braced es) b =
      .block [] (StmtList.append (StmtList.ofList (match init with | some i => [InitStatement.toStmt i] | none => []))
        (enumerate (E := E) d (dh.elementDeclOf d.name) b es)) [] ∧
      ((StmtList.append (StmtList.ofList (match init with | some i => [InitStatement.toStmt i] | none => []))
        (enumerate (E := E) d (dh.elementDeclOf d.name) b es)).toList.length =
        (match init with | some _ => 1 | none => 0) + es.length) := by
  refine ⟨rfl, ?_⟩
  rw [StmtList.toList_append (E := E) (D := D), StmtList.toList_ofList]
  have hl := enumerate_length (E := E) d (dh.elementDeclOf d.name) b es
  cases init <;> simp [hl] <;> omega

/-- [stmt.expand]/6: an enumerating expansion over two containers produces two
instantiations. -/
example (dh : DesugarHooks Unit Unit) (F : ExpansionFacts Unit Unit) (distance : Unit → Option Nat)
    (bindingSize : Unit → Option Nat) (d : ForRangeDecl Unit) (b : StmtList Unit Unit) :
    (expansionDesugar dh F distance bindingSize none d (.braced [(), ()]) b).size ≥ 2 := by
  rw [expansionDesugar]
  simp only [StmtList.ofList, StmtList.append, Stmt.size_block]
  rw [enumerate, enumerate, enumerate]
  simp only [StmtList.size, Stmt.size_decl, Stmt.size_block]
  omega

/-- [stmt.expand]/7: an iterating expansion over `std::array<int, 3>` has
`N = 3`, the distance from `begin` to `end`, and so three instantiations. -/
theorem ExpansionFacts.count_iterating {E D : Type} (F : ExpansionFacts E D) (distance : E → Option Nat)
    (bindingSize : E → Option Nat) (e : E) (n : Nat)
    (h : F.expansionIterable e = true) (hdist : distance e = some n) :
    F.count distance bindingSize (.expr e) = some n := by
  simp [ExpansionFacts.count, h, hdist]

/-- [stmt.expand]/8: a destructuring expansion over `struct S { int i; short s; }`
has the structured binding size `2`. -/
theorem ExpansionFacts.count_destructuring {E D : Type} (F : ExpansionFacts E D) (distance : E → Option Nat)
    (bindingSize : E → Option Nat) (e : E) (n : Nat)
    (h : F.expansionIterable e = false) (hb : bindingSize e = some n) :
    F.count distance bindingSize (.expr e) = some n := by
  simp [ExpansionFacts.count, h, hb]

/-- [stmt.expand]/5: a destructuring expansion with `N = 0` is equivalent to
`{ init-statement auto&& range = expansion-initializer ; }`. -/
theorem expansionDesugar_destructuring_zero {E D : Type} (dh : DesugarHooks E D) (F : ExpansionFacts E D)
    (distance : E → Option Nat) (bindingSize : E → Option Nat) (init : Option (InitStatement E D))
    (d : ForRangeDecl D) (e : E) (b : StmtList E D)
    (h : F.expansionIterable e = false) (h0 : F.count distance bindingSize (.expr e) = some 0) :
    expansionDesugar dh F distance bindingSize init d (.expr e) b =
      destructuringZero init (dh.rangeDecl d.name) := by
  simp [expansionDesugar, h, h0]

/-- [stmt.expand]/5: a destructuring expansion with `N > 0` is equivalent to
`{ init-statement auto&& u₀, …, uₙ₋₁ = x ; S₀ ; … ; Sₙ₋₁ }` with one
instantiation per bound element. -/
theorem expansionDesugar_destructuring_succ {E D : Type} (dh : DesugarHooks E D) (F : ExpansionFacts E D)
    (distance : E → Option Nat) (bindingSize : E → Option Nat) (init : Option (InitStatement E D))
    (d : ForRangeDecl D) (e : E) (b : StmtList E D) (n : Nat)
    (h : F.expansionIterable e = false) (hn : F.count distance bindingSize (.expr e) = some (n + 1)) :
    expansionDesugar dh F distance bindingSize init d (.expr e) b =
      .block [] (StmtList.append (StmtList.append
        (StmtList.ofList (match init with | some i => [InitStatement.toStmt i] | none => []))
        (StmtList.ofList [.decl (dh.bindingDecl d.name (n + 1))]))
        (StmtList.ofList ((List.range (n + 1)).map (elementBody dh d b)))) [] := by
  simp only [expansionDesugar, h, hn, Bool.false_eq_true, ite_false]
  rw [StmtList.ofList_append, StmtList.append_assoc]

end CppStd.Statements.Part01
