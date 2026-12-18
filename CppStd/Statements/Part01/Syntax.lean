import CppStd.Core

/-!
# Syntax of statements ([stmt.pre], [gram.stmt])

The abstract syntax of statements. Expressions (`E`) and declarations (`D`)
are owned by [expr] and [dcl] and are parameters here; everything the
statements clause says about them is stated through them.
-/

namespace CppStd.Statements.Part01

/-- Minimal model of an `attribute-specifier` ([dcl.attr.grammar]): a name
and its argument list. -/
structure Attribute where
  /-- The attribute's name, e.g. `nodiscard`. -/
  name : String
  /-- The attribute's arguments. -/
  args : List String
  deriving Repr, DecidableEq, Inhabited

/-- `attribute-specifier-seq` ([dcl.attr.grammar]). -/
abbrev AttributeSeq := List Attribute

/-- `identifier` ([lex.name]). -/
abbrev Identifier := String

/-- `label` ([stmt.label]/1). -/
inductive Label (E : Type) where
  /-- `attribute-specifier-seq opt identifier :` -/
  | id (attrs : AttributeSeq) (name : Identifier)
  /-- `attribute-specifier-seq opt case constant-expression :` -/
  | case (attrs : AttributeSeq) (constant : E)
  /-- `attribute-specifier-seq opt default :` -/
  | default (attrs : AttributeSeq)
  deriving Repr, DecidableEq

/-- Kinds of `decl-specifier` relevant to [stmt.pre]/8. -/
inductive DeclSpecKind where
  /-- A `type-specifier` ([dcl.type]). -/
  | typeSpec
  /-- The `constexpr` specifier. -/
  | constexpr
  /-- Any other `decl-specifier`. -/
  | other
  deriving Repr, DecidableEq, Inhabited

/-- Facts about a declaration that the statements clause relies on; the
owning subclauses are [dcl.pre], [dcl.decl], [dcl.spec.auto]. -/
structure DeclFacts (D : Type) where
  /-- The `decl-specifier`s of the declaration's `decl-specifier-seq`. -/
  specifiers : D → List DeclSpecKind
  /-- The type of the declared variable, as declared (before `auto`
  deduction). -/
  declaredType : D → QualType
  /-- Whether the `decl-specifier-seq` defines a class or enumeration. -/
  definesClassOrEnum : D → Bool
  /-- Whether the declaration is a structured-binding-declaration. -/
  isStructuredBinding : D → Bool

/-- `condition` ([stmt.pre]/1): an expression or a declaration. -/
inductive Condition (E D : Type) where
  /-- `expression` -/
  | expr (e : E)
  /-- `condition-declaration`: `decl-specifier-seq declarator
  brace-or-equal-initializer`, whose declared variable is the decision
  variable ([stmt.pre]/5). -/
  | decl (d : D)
  /-- A `structured-binding-declaration` with `initializer` ([stmt.pre]/4);
  its decision variable is specified in [dcl.struct.bind]. -/
  | structured (d : D)
  deriving Repr, DecidableEq

/-- `init-statement` ([stmt.pre]/1). -/
inductive InitStatement (E D : Type) where
  /-- `expression-statement` -/
  | exprStmt (e : Option E)
  /-- `simple-declaration` ([dcl.decl]). -/
  | simpleDecl (d : D)
  /-- `alias-declaration` ([dcl.pre]). -/
  | aliasDecl (d : D)
  deriving Repr, DecidableEq

/-- `for-range-declaration` ([stmt.pre]/1). -/
inductive ForRangeDecl (D : Type) where
  /-- `attribute-specifier-seq opt decl-specifier-seq declarator` -/
  | declarator (d : D)
  /-- `structured-binding-declaration` -/
  | structured (d : D)
  deriving Repr, DecidableEq

/-- `expr-or-braced-init-list` ([dcl.init.general]), used for
`for-range-initializer`, `expansion-initializer` and the operand of
`return` and `co_return`. -/
inductive Operand (E : Type) where
  /-- `expression` -/
  | expr (e : E)
  /-- `braced-init-list` / `expansion-init-list`: the `initializer-list`
  elements. -/
  | braced (elements : List E)
  deriving Repr, DecidableEq

mutual
/-- `handler` ([except.pre]): an optional `exception-declaration` (`none`
is `...`) and its `compound-statement`. -/
inductive Handler (E D : Type) where
  | mk (declaration : Option D) (body : Stmt E D)
/-- `statement-seq` ([stmt.block]/1), as its own type so that statements
form a plain mutual inductive type (nested `List (Stmt E D)` would defeat
structural recursion and the `induction` tactic). -/
inductive StmtList (E D : Type) where
  | nil : StmtList E D
  | cons (head : Stmt E D) (tail : StmtList E D)
/-- `handler-seq` ([except.pre]). -/
inductive HandlerList (E D : Type) where
  | nil : HandlerList E D
  | cons (head : Handler E D) (tail : HandlerList E D)
/-- Statements ([stmt.pre]/1, [stmt.label]–[stmt.contract.assert],
[except.pre]). The `attribute-specifier-seq` that the grammar allows in
front of a statement is the `attrs` field of each such form. -/
inductive Stmt (E : Type) (D : Type) where
  /-- `labeled-statement`: `label statement` ([stmt.label]/1). -/
  | labeled (label : Label E) (statement : Stmt E D)
  /-- `expression-statement`: `expression opt ;` ([stmt.expr]/1). -/
  | expr (attrs : AttributeSeq) (expression : Option E)
  /-- `compound-statement`: `{ statement-seq opt label-seq opt }`
  ([stmt.block]/1). -/
  | block (attrs : AttributeSeq) (statements : StmtList E D)
      (labels : List (Label E))
  /-- `if constexpr opt ( init-statement opt condition ) statement` and
  the form with `else statement` ([stmt.select.general]/1). -/
  | ifStmt (attrs : AttributeSeq) (isConstexpr : Bool)
      (init : Option (InitStatement E D)) (condition : Condition E D)
      (thenBranch : Stmt E D) (elseBranch : Option (Stmt E D))
  /-- `if ! opt consteval compound-statement else opt statement`
  ([stmt.if]/4); the first substatement is a compound-statement, so it is
  a `statement-seq`. -/
  | constevalIf (attrs : AttributeSeq) (negated : Bool)
      (thenBranch : StmtList E D) (elseBranch : Option (Stmt E D))
  /-- `switch ( init-statement opt condition ) statement` ([stmt.switch]). -/
  | switch (attrs : AttributeSeq) (init : Option (InitStatement E D))
      (condition : Condition E D) (body : Stmt E D)
  /-- `while ( condition ) statement` ([stmt.while]). -/
  | whileStmt (attrs : AttributeSeq) (condition : Condition E D) (body : Stmt E D)
  /-- `do statement while ( expression ) ;` ([stmt.do]). -/
  | doWhile (attrs : AttributeSeq) (body : Stmt E D) (expression : E)
  /-- `for ( init-statement condition opt ; expression opt ) statement`
  ([stmt.for]/1). -/
  | forStmt (attrs : AttributeSeq) (init : InitStatement E D)
      (condition : Option (Condition E D)) (expression : Option E)
      (body : Stmt E D)
  /-- `for ( init-statement opt for-range-declaration : for-range-initializer ) statement`
  ([stmt.ranged]/1). -/
  | rangedFor (attrs : AttributeSeq) (init : Option (InitStatement E D))
      (decl : ForRangeDecl D) (initializer : Operand E) (body : Stmt E D)
  /-- `template for ( init-statement opt for-range-declaration : expansion-initializer ) compound-statement`
  ([stmt.expand]/1). -/
  | expansion (attrs : AttributeSeq) (init : Option (InitStatement E D))
      (decl : ForRangeDecl D) (initializer : Operand E)
      (body : StmtList E D)
  /-- `goto identifier ;` ([stmt.goto]/1). -/
  | goto (attrs : AttributeSeq) (target : Identifier)
  /-- `break identifier opt ;` ([stmt.break]/1). -/
  | break (attrs : AttributeSeq) (label : Option Identifier)
  /-- `continue identifier opt ;` ([stmt.cont]/1). -/
  | continue (attrs : AttributeSeq) (label : Option Identifier)
  /-- `return expr-or-braced-init-list opt ;` ([stmt.return]/2); `none` is
  a `return` with no operand. -/
  | return (attrs : AttributeSeq) (operand : Option (Operand E))
  /-- `co_return expr-or-braced-init-list opt ;` ([stmt.return.coroutine]/1). -/
  | coReturn (attrs : AttributeSeq) (operand : Option (Operand E))
  /-- `contract_assert assertion-control-specifier opt attribute-specifier-seq opt ( conditional-expression ) ;`
  ([stmt.contract.assert]/1). The control specifier is an `id-expression`
  ([basic.contract.control]). -/
  | assert (attrs : AttributeSeq) (control : Option Identifier)
      (assertionAttrs : AttributeSeq) (predicate : E)
  /-- `declaration-statement`: `block-declaration` ([stmt.dcl]/1). -/
  | decl (d : D)
  /-- `try-block`: `try compound-statement handler-seq` ([except.pre]). -/
  | tryBlock (attrs : AttributeSeq) (compound : Stmt E D)
      (handlers : HandlerList E D)
end

/-- The statement an `init-statement` is equivalent to: an
expression-statement, or a declaration-statement for the two declaration
forms. -/
def InitStatement.toStmt : InitStatement E D → Stmt E D
  | .exprStmt e => .expr [] e
  | .simpleDecl d => .decl d
  | .aliasDecl d => .decl d

/-! ## Statement sequences -/

namespace StmtList

/-- Number of statements in a `statement-seq`. -/
def length : StmtList E D → Nat
  | .nil => 0
  | .cons _ t => length t + 1

/-- Concatenation of two statement sequences. -/
def append : StmtList E D → StmtList E D → StmtList E D
  | .nil, l => l
  | .cons h t, l => .cons h (append t l)

/-- A statement sequence as a plain list. -/
def toList : StmtList E D → List (Stmt E D)
  | .nil => []
  | .cons h t => h :: toList t

/-- A plain list of statements as a `statement-seq`. -/
def ofList : List (Stmt E D) → StmtList E D
  | [] => .nil
  | s :: ss => .cons s (ofList ss)

instance : Coe (List (Stmt E D)) (StmtList E D) := ⟨ofList⟩

/-- Induction on a `statement-seq` (`StmtList` is mutually inductive,
which the `induction` tactic does not support). -/
theorem inductOn {P : StmtList E D → Prop} (hnil : P StmtList.nil)
    (hcons : ∀ h t, P t → P (StmtList.cons h t)) (l : StmtList E D) : P l := by
  have helper : ∀ (n : Nat) (l : StmtList E D), l.toList.length = n → P l := by
    intro n
    induction n with
    | zero => intro l hl; cases l with
      | nil => exact hnil
      | cons h t => simp only [toList, List.length_cons] at hl; omega
    | succ m ih =>
        intro l hl
        cases l with
        | nil => simp only [toList] at hl; omega
        | cons h t =>
            simp only [toList, List.length_cons] at hl ⊢
            exact hcons h t (ih t (by omega))
  exact helper _ _ rfl




theorem ofList_toList (l : StmtList E D) : ofList (toList l) = l := by
  refine inductOn (P := fun l => ofList (toList l) = l) ?_ (fun h t ih => ?_) l
  · rfl
  · simp [toList, ofList, ih]

theorem toList_ofList (l : List (Stmt E D)) : toList (ofList l) = l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [toList, ofList, ih]

/-- Map a function over a statement sequence. -/
def map (f : Stmt E D → Stmt E D) : StmtList E D → StmtList E D
  | .nil => .nil
  | .cons h t => .cons (f h) (map f t)

theorem length_map (f : Stmt E D → Stmt E D) (l : StmtList E D) : (map f l).length = l.length := by
  refine inductOn (P := fun l => (map f l).length = l.length) ?_ (fun h t ih => ?_) l
  · rfl
  · simp [map, length, ih]

theorem ofList_append (l₁ l₂ : List (Stmt E D)) : ofList (l₁ ++ l₂) = append (ofList l₁) (ofList l₂) := by
  induction l₁ with
  | nil => rfl
  | cons h t ih => simp [ofList, append, ih]
end StmtList

namespace HandlerList

/-- The `compound-statement` of a handler. -/
def body : Handler E D → Stmt E D
  | .mk _ b => b

/-- The `compound-statement`s of the handlers of a `handler-seq`. -/
def bodies : HandlerList E D → List (Stmt E D)
  | .nil => []
  | .cons h t => body h :: bodies t

/-- Induction on a `handler-seq` (`HandlerList` is mutually inductive). -/
theorem inductOn {P : HandlerList E D → Prop} (hnil : P HandlerList.nil)
    (hcons : ∀ h t, P t → P (HandlerList.cons h t)) (l : HandlerList E D) : P l := by
  have helper : ∀ (n : Nat) (l : HandlerList E D), l.bodies.length = n → P l := by
    intro n
    induction n with
    | zero => intro l hl; cases l with
      | nil => exact hnil
      | cons h t => simp only [bodies, body, List.length_cons] at hl; omega
    | succ m ih =>
        intro l hl
        cases l with
        | nil => simp only [bodies] at hl; omega
        | cons h t =>
            simp only [bodies, body, List.length_cons] at hl ⊢
            exact hcons h t (ih t (by omega))
  exact helper _ _ rfl

end HandlerList

/-! ## Size and structural equality -/

/-- Size contribution of an optional init-statement: one node if present. -/
def initSize : Option (InitStatement E D) -> Nat
  | none => 0
  | some _ => 1


mutual
/-- Size of an optional statement (`none` counts as zero). -/
def optSize : Option (Stmt E D) → Nat
  | none => 0
  | some s => s.size

/-- Number of nodes of a statement tree; the measure on which `eqStmt`
recurses and which shows that `Encloses` is irreflexive. -/
def Stmt.size : Stmt E D → Nat
  | .labeled _ s => s.size + 1
  | .expr _ _ => 1
  | .block _ ss ls => ss.size + 2 * ls.length + 1
  | .ifStmt _ _ i _ t e =>
    1 + (initSize i) +
      t.size + (optSize e)
  | .constevalIf _ _ t e => 2 + t.size + optSize e
  | .switch _ i _ b => 1 + (initSize i) + b.size
  | .whileStmt _ _ b => 1 + b.size
  | .doWhile _ b _ => 1 + b.size
  | .forStmt _ _ _ _ b => 2 + b.size
  | .rangedFor _ i _ _ b => 1 + (initSize i) + b.size
  | .expansion _ i _ _ b => 2 + (initSize i) + b.size
  | .goto _ _ | .break _ _ | .continue _ _ | .return _ _ | .coReturn _ _
  | .assert _ _ _ _ | .decl _ => 1
  | .tryBlock _ c hs => 1 + c.size + hs.size
/-- Sum of the sizes of the statements of a sequence. -/
def StmtList.size : StmtList E D → Nat
  | .nil => 0
  | .cons h t => h.size + t.size
/-- Size of a handler: that of its compound statement. -/
def Handler.size : Handler E D → Nat
  | .mk _ b => b.size
/-- Sum of the sizes of the handlers of a `handler-seq`. -/
def HandlerList.size : HandlerList E D → Nat
  | .nil => 0
  | .cons h t => h.size + t.size
end

attribute [irreducible] Stmt.size StmtList.size Handler.size HandlerList.size

@[simp] theorem Handler.size_mk (d : Option D) (b : Stmt E D) : (Handler.mk d b).size = b.size := by
  simp [Handler.size]

@[simp] theorem initSize_none : initSize (E := E) (D := D) none = 0 := rfl
@[simp] theorem initSize_some (i : InitStatement E D) : initSize (some i) = 1 := rfl
@[simp] theorem optSize_none : optSize (E := E) (D := D) none = 0 := rfl
@[simp] theorem optSize_some (s : Stmt E D) : optSize (some s) = s.size := rfl
@[simp] theorem Stmt.size_decl (d : D) : (Stmt.decl (E := E) d).size = 1 := by simp [Stmt.size]
@[simp] theorem Stmt.size_labeled (l : Label E) (s : Stmt E D) : (Stmt.labeled l s).size = s.size + 1 := by
  simp [Stmt.size]
@[simp] theorem Stmt.size_expr (a : AttributeSeq) (e : Option E) : (Stmt.expr a (D := D) e).size = 1 := by simp [Stmt.size]
@[simp] theorem Stmt.size_block (a : AttributeSeq) (ss : StmtList E D) (ls : List (Label E)) :
    (Stmt.block a ss ls).size = ss.size + 2 * ls.length + 1 := by
  simp [Stmt.size]
@[simp] theorem Stmt.size_ifStmt (a : AttributeSeq) (cx : Bool) (i : Option (InitStatement E D))
    (c : Condition E D) (t : Stmt E D) (e : Option (Stmt E D)) :
    (Stmt.ifStmt a cx i c t e).size =
      1 + (initSize i) + t.size + (optSize e) := by
  simp [Stmt.size]
@[simp] theorem Stmt.size_constevalIf (a : AttributeSeq) (n : Bool) (t : StmtList E D) (e : Option (Stmt E D)) :
    (Stmt.constevalIf a n t e).size = 2 + t.size + optSize e := by
  simp [Stmt.size]
@[simp] theorem Stmt.size_switch (a : AttributeSeq) (i : Option (InitStatement E D)) (c : Condition E D)
    (b : Stmt E D) : (Stmt.switch a i c b).size =
      1 + (initSize i) + b.size := by
  simp [Stmt.size]
@[simp] theorem Stmt.size_whileStmt (a : AttributeSeq) (c : Condition E D) (b : Stmt E D) :
    (Stmt.whileStmt a c b).size = 1 + b.size := by
  simp [Stmt.size]
@[simp] theorem Stmt.size_doWhile (a : AttributeSeq) (b : Stmt E D) (e : E) :
    (Stmt.doWhile a b e).size = 1 + b.size := by
  simp [Stmt.size]
@[simp] theorem Stmt.size_forStmt (a : AttributeSeq) (i : InitStatement E D) (c : Option (Condition E D))
    (e : Option E) (b : Stmt E D) : (Stmt.forStmt a i c e b).size = 2 + b.size := by
  simp [Stmt.size]
@[simp] theorem Stmt.size_rangedFor (a : AttributeSeq) (i : Option (InitStatement E D)) (d : ForRangeDecl D)
    (x : Operand E) (b : Stmt E D) : (Stmt.rangedFor a i d x b).size =
      1 + (initSize i) + b.size := by
  simp [Stmt.size]
@[simp] theorem Stmt.size_expansion (a : AttributeSeq) (i : Option (InitStatement E D)) (d : ForRangeDecl D)
    (x : Operand E) (b : StmtList E D) : (Stmt.expansion a i d x b).size =
      2 + (initSize i) + b.size := by
  simp [Stmt.size]
@[simp] theorem Stmt.size_tryBlock (a : AttributeSeq) (c : Stmt E D) (hs : HandlerList E D) :
    (Stmt.tryBlock a c hs).size = 1 + c.size + hs.size := by
  simp [Stmt.size]
@[simp] theorem StmtList.size_nil : (StmtList.nil (E := E) (D := D)).size = 0 := by simp [StmtList.size]
@[simp] theorem StmtList.size_cons (h : Stmt E D) (t : StmtList E D) : (StmtList.cons h t).size = h.size + t.size := by
  simp [StmtList.size]
@[simp] theorem HandlerList.size_cons (h : Handler E D) (t : HandlerList E D) :
    (HandlerList.cons h t).size = h.size + t.size := by
  simp [HandlerList.size]

@[simp] theorem InitStatement.size_toStmt (i : InitStatement E D) : i.toStmt.size = 1 := by
  cases i <;> simp [InitStatement.toStmt]

variable [DecidableEq E] [DecidableEq D]

omit [DecidableEq E] [DecidableEq D] in
/-- A handler's compound-statement is no bigger than the handler-seq. -/
theorem HandlerList.mem_sizeBodies {x : Stmt E D} {hs : HandlerList E D} (h : x ∈ hs.bodies) :
    x.size ≤ hs.size := by
  induction hs using HandlerList.inductOn with
  | hnil => simp [HandlerList.bodies] at h
  | hcons h t ih =>
      simp only [HandlerList.bodies, List.mem_cons] at h
      rcases h with rfl | h
      · cases h with
        | mk d b =>
            rw [HandlerList.size_cons, HandlerList.body, Handler.size_mk]; omega
      · rw [HandlerList.size_cons]; exact Nat.le_trans (ih h) (by omega)

namespace Stmt

omit [DecidableEq E] [DecidableEq D] in
theorem mem_sizeList {x : Stmt E D} {ss : StmtList E D} (h : x ∈ ss.toList) : x.size ≤ ss.size := by
  refine StmtList.inductOn (P := fun ss => x ∈ ss.toList → x.size ≤ ss.size)
    (fun h => by cases h) (fun y ys ih h => ?_) ss h
  simp only [StmtList.toList, List.mem_cons] at h
  rcases h with rfl | h
  · rw [StmtList.size_cons]; simp
  · have := ih h; rw [StmtList.size_cons]; omega

omit [DecidableEq E] [DecidableEq D] in
/-- Every statement has at least one node. -/
theorem Stmt.size_pos (s : Stmt E D) : 0 < s.size := by
  cases s <;> simp [Stmt.size] <;> omega

/-- All statements that are the `statement` of a labeled statement, a
substatement, an init-statement or a `compound-statement` of a handler, as
direct subterms (the union of the substatements of [stmt.pre]/2 with the
statements [stmt.pre]/3 lists in its other cases). A trailing `label` of a
compound-statement is represented by the null statement it is treated as
labeling ([stmt.block]/1). -/
def nested : Stmt E D → List (Stmt E D)
  | .labeled _ s => [s]
  | .expr _ _ => []
  | .block _ ss ls => ss.toList ++ ls.map (fun l => .labeled l (.expr [] none))
  | .ifStmt _ _ i _ t e =>
      (match i with | some i => [i.toStmt] | none => []) ++ [t] ++
        (match e with | some e => [e] | none => [])
  | .constevalIf _ _ t e => t.toList ++ [.block [] t []] ++ (match e with | some e => [e] | none => [])
  | .switch _ i _ b => (match i with | some i => [i.toStmt] | none => []) ++ [b]
  | .whileStmt _ _ b => [b]
  | .doWhile _ b _ => [b]
  | .forStmt _ i _ _ b => [i.toStmt, b]
  | .rangedFor _ i _ _ b => (match i with | some i => [i.toStmt] | none => []) ++ [b]
  | .expansion _ i _ _ b =>
      (match i with | some i => [i.toStmt] | none => []) ++ b.toList ++ [.block [] b []]
  | .goto _ _ | .break _ _ | .continue _ _ | .return _ _ | .coReturn _ _
  | .assert _ _ _ _ | .decl _ => []
  | .tryBlock _ c hs => c :: hs.bodies

omit [DecidableEq E] [DecidableEq D] in
theorem nested_size {s : Stmt E D} {x} (h : x ∈ s.nested) : x.size < s.size := by
  cases s with
  | labeled l b =>
      simp [nested] at h
      rcases h with rfl
      simp <;> omega
  | block attrs ss ls =>
      simp [nested] at h
      rcases h with h | ⟨a, ha, rfl⟩
      · have := mem_sizeList (ss := ss) h; simp at this ⊢; omega
      · cases ls with
        | nil => cases ha
        | cons l ls' => simp <;> omega
  | ifStmt _ _ i c t e =>
      cases i with
      | some i =>
          cases e with
          | some e =>
              simp [nested] at h
              rcases h with rfl | rfl | rfl <;> (simp <;> omega)
          | none =>
              simp [nested] at h
              rcases h with rfl | rfl <;> simp <;> omega
      | none =>
          cases e with
          | some e =>
              simp [nested] at h
              rcases h with rfl | rfl <;> simp <;> omega
          | none =>
              simp [nested] at h
              rcases h with rfl
              simp <;> omega
  | constevalIf attrs n t e =>
      cases e with
      | some e =>
          simp [nested] at h
          rcases h with h | rfl | rfl <;> (try (have := mem_sizeList (ss := t) h)) <;> simp <;> omega
      | none =>
          simp [nested] at h
          rcases h with h | rfl <;> (try (have := mem_sizeList (ss := t) h)) <;> simp <;> omega
  | switch _ i c b =>
      cases i with
      | some i =>
          simp [nested] at h
          rcases h with rfl | rfl <;> simp <;> omega
      | none =>
          simp [nested] at h
          rcases h with rfl
          simp <;> omega
  | whileStmt _ _ b =>
      simp [nested] at h
      rcases h with rfl
      simp <;> omega
  | doWhile _ b _ =>
      simp [nested] at h
      rcases h with rfl
      simp <;> omega
  | forStmt _ i c e b =>
      simp [nested] at h
      rcases h with rfl | rfl <;> simp <;> omega
  | rangedFor _ i d x b =>
      cases i with
      | some i =>
          simp [nested] at h
          rcases h with rfl | rfl <;> simp <;> omega
      | none =>
          simp [nested] at h
          rcases h with rfl
          simp <;> omega
  | expansion _ i d x b =>
      cases i with
      | some i =>
          simp [nested] at h
          rcases h with rfl | h | rfl <;> (try (have := mem_sizeList (ss := b) h)) <;> simp <;> omega
      | none =>
          simp [nested] at h
          rcases h with h | rfl <;> (try (have := mem_sizeList (ss := b) h)) <;> simp <;> omega
  | tryBlock _ c hs =>
      simp [nested] at h
      rcases h with rfl | h
      · simp <;> omega
      · have hs' : ∀ h' ∈ hs.bodies, h'.size ≤ hs.size := by
          refine HandlerList.inductOn (P := fun hs => ∀ h' ∈ hs.bodies, h'.size ≤ hs.size)
            (fun h' h'mem => by simp [HandlerList.bodies] at h'mem) (fun h us ih h' h'mem => ?_) hs
          rcases h with ⟨d, b⟩
          rcases List.mem_cons.mp h'mem with rfl | h'mem
          · rw [HandlerList.size_cons, Handler.size_mk]; omega
          · rw [HandlerList.size_cons]; have := ih _ h'mem; omega
        have := hs' _ h; simp at this ⊢; omega
  | expr _ _ | goto _ _ | «break» _ _ | «continue» _ _ | «return» _ _ | coReturn _ _
  | assert _ _ _ _ | decl _ => simp [nested] at h

omit [DecidableEq E] [DecidableEq D] in
theorem inductOn {P : Stmt E D → Prop}
    (step : ∀ s : Stmt E D, (∀ x, x ∈ s.nested → P x) → P s) (s : Stmt E D) : P s := by
  have helper : ∀ (n : Nat) (s : Stmt E D), s.size ≤ n → P s := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih s hle
    exact step s (fun x hx => ih _ (Nat.lt_of_lt_of_le (nested_size hx) hle) x (Nat.le_refl _))
  exact helper _ _ (Nat.le_refl _)

end Stmt

mutual
/-- Structural equality of statements ([stmt.pre]/1): true when the two
statements have the same shape and all their expressions, declarations,
labels and attributes are equal. -/
def eqStmt : Stmt E D → Stmt E D → Bool
  | .labeled l s, .labeled l' s' => l == l' && eqStmt s s'
  | .expr a e, .expr a' e' => a == a' && e == e'
  | .block a ss ls, .block a' ss' ls' => a == a' && eqStmtList ss ss' && ls == ls'
  | .ifStmt a cx i c t e, .ifStmt a' cx' i' c' t' e' =>
      a == a' && cx == cx' && i == i' && c == c' && eqStmt t t' && optEqStmt e e'
  | .constevalIf a n t e, .constevalIf a' n' t' e' =>
      a == a' && n == n' && eqStmtList t t' && optEqStmt e e'
  | .switch a i c b, .switch a' i' c' b' => a == a' && i == i' && c == c' && eqStmt b b'
  | .whileStmt a c b, .whileStmt a' c' b' => a == a' && c == c' && eqStmt b b'
  | .doWhile a b e, .doWhile a' b' e' => a == a' && eqStmt b b' && e == e'
  | .forStmt a i c e b, .forStmt a' i' c' e' b' =>
      a == a' && i == i' && c == c' && e == e' && eqStmt b b'
  | .rangedFor a i d x b, .rangedFor a' i' d' x' b' =>
      a == a' && i == i' && d == d' && x == x' && eqStmt b b'
  | .expansion a i d x b, .expansion a' i' d' x' b' =>
      a == a' && i == i' && d == d' && x == x' && eqStmtList b b'
  | .goto a j, .goto a' j' => a == a' && j == j'
  | .break a j, .break a' j' => a == a' && j == j'
  | .continue a j, .continue a' j' => a == a' && j == j'
  | .return a o, .return a' o' => a == a' && o == o'
  | .coReturn a o, .coReturn a' o' => a == a' && o == o'
  | .assert a c aa p, .assert a' c' aa' p' => a == a' && c == c' && aa == aa' && p == p'
  | .decl d, .decl d' => d == d'
  | .tryBlock a c hs, .tryBlock a' c' hs' => a == a' && eqStmt c c' && eqHandlerList hs hs'
  | _, _ => false
/-- Structural equality of optional statements. -/
def optEqStmt : Option (Stmt E D) → Option (Stmt E D) → Bool
  | none, none => true
  | some a, some b => eqStmt a b
  | _, _ => false
/-- Structural equality of statement sequences. -/
def eqStmtList : StmtList E D → StmtList E D → Bool
  | .nil, .nil => true
  | .cons h t, .cons h' t' => eqStmt h h' && eqStmtList t t'
  | _, _ => false
/-- Structural equality of handlers. -/
def eqHandler : Handler E D → Handler E D → Bool
  | .mk d b, .mk d' b' => d == d' && eqStmt b b'
/-- Structural equality of handler sequences. -/
def eqHandlerList : HandlerList E D → HandlerList E D → Bool
  | .nil, .nil => true
  | .cons h t, .cons h' t' => eqHandler h h' && eqHandlerList t t'
  | _, _ => false
end

instance : BEq (Stmt E D) := ⟨eqStmt⟩
instance : BEq (StmtList E D) := ⟨eqStmtList⟩
instance : BEq (Handler E D) := ⟨eqHandler⟩

/-- Membership of a statement in a `statement-seq`. -/
def StmtList.mem (x : Stmt E D) : StmtList E D → Bool
  | .nil => false
  | .cons h t => eqStmt h x || mem x t

theorem eqStmt_refl : ∀ s : Stmt E D, eqStmt s s = true := by
  intro s
  induction s using Stmt.inductOn with
  | step s ih =>
      have h : ∀ x, x ∈ s.nested → eqStmt x x = true := ih
      have hl : ∀ l : StmtList E D, (∀ x, x ∈ l.toList → x ∈ s.nested) → eqStmtList l l = true := by
        refine StmtList.inductOn (P := fun l => (∀ x, x ∈ l.toList → x ∈ s.nested) → eqStmtList l l = true)
          ?_ ?_
        · intro _; simp [eqStmtList]
        · intro x xs ih2 hl'
          simp only [eqStmtList, ih2 (fun y hy => hl' y (show y ∈ x :: xs.toList from List.mem_cons_of_mem _ hy)), Bool.and_true]
          exact h x (hl' x (show x ∈ x :: xs.toList from List.mem_cons.mpr (Or.inl rfl)))
      cases s with
      | labeled l b => simp [eqStmt, h b (by simp [Stmt.nested])]
      | expr a e => simp [eqStmt]
      | block a ss ls =>
          simp only [eqStmt, beq_self_eq_true, Bool.and_true,
            hl ss (fun x hx => by simp [Stmt.nested, hx])]
      | ifStmt a cx i c t e =>
          simp only [eqStmt, beq_self_eq_true, Bool.and_true, h t (by simp [Stmt.nested])]
          cases e with
          | none => simp [optEqStmt]
          | some e => simp [optEqStmt, h e (by simp [Stmt.nested])]
      | constevalIf a n t e =>
          simp only [eqStmt, beq_self_eq_true, Bool.and_true,
            hl t (fun x hx => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx))))]
          cases e with
          | none => simp [optEqStmt]
          | some e => simp [optEqStmt, h e (by simp [Stmt.nested])]
      | switch a i c b => simp [eqStmt, h b (by simp [Stmt.nested])]
      | whileStmt a c b => simp [eqStmt, h b (by simp [Stmt.nested])]
      | doWhile a b e => simp [eqStmt, h b (by simp [Stmt.nested])]
      | forStmt a i c e b => simp [eqStmt, h b (by simp [Stmt.nested])]
      | rangedFor a i d x b => simp [eqStmt, h b (by simp [Stmt.nested])]
      | expansion a i d x b =>
          have hb : ∀ y, y ∈ b.toList → y ∈ (Stmt.expansion a i d x b).nested := by
            cases i with
            | some i => intro y hy; simp [Stmt.nested, hy]
            | none => intro y hy; simp [Stmt.nested, hy]
          simp only [eqStmt, beq_self_eq_true, Bool.and_true, hl b hb]
      | tryBlock a c hs =>
          have hhs : (∀ x, x ∈ hs.bodies → eqStmt x x = true) → eqHandlerList hs hs = true := by
            refine HandlerList.inductOn (P := fun hs => (∀ x, x ∈ hs.bodies → eqStmt x x = true) → eqHandlerList hs hs = true) ?_ ?_ hs
            · intro _; simp [eqHandlerList]
            · intro (.mk d b) xs ih2 hall
              have hb : eqStmt b b = true := by
                refine hall b ?_
                show b ∈ (HandlerList.cons (Handler.mk d b) xs).bodies
                exact List.mem_cons.mpr (Or.inl rfl)
              simp only [eqHandlerList, eqHandler, beq_self_eq_true, Bool.and_true, hb,
                ih2 (fun x hx => hall x (List.mem_cons.mpr (Or.inr hx)))]
          simp only [eqStmt, beq_self_eq_true, Bool.and_true, h c (by simp [Stmt.nested]),
            hhs (fun x hx => h x (by simpa only [Stmt.nested] using List.mem_cons.mpr (Or.inr hx)))]
      | goto a j => simp [eqStmt]
      | «break» a j => simp [eqStmt]
      | «continue» a j => simp [eqStmt]
      | «return» a o => simp [eqStmt]
      | coReturn a o => simp [eqStmt]
      | assert a c aa p => simp [eqStmt]
      | decl d => simp [eqStmt]

namespace Stmt

/-- [stmt.pre]/2: `IsSubstatement S1 S2` holds when S2 is a substatement of
S1: the `statement` of a labeled statement, any `statement` of a
compound-statement's `statement-seq`, a `statement` or
`compound-statement` of a selection statement, the `statement` of an
iteration statement, or the `compound-statement` of an expansion
statement, but never an `init-statement`. -/
inductive IsSubstatement : Stmt E D → Stmt E D → Prop where
  | labeled (l s) : IsSubstatement (.labeled l s) s
  | block {attrs ss ls} {s} (h : s ∈ ss.toList) : IsSubstatement (.block attrs ss ls) s
  | ifThen (a cx i c t e) : IsSubstatement (.ifStmt a cx i c t e) t
  | ifElse (a cx i c t e) : IsSubstatement (.ifStmt a cx i c t (some e)) e
  | constevalThen (a n t e) : IsSubstatement (.constevalIf a n t e) (.block [] t [])
  | constevalElse (a n t e) : IsSubstatement (.constevalIf a n t (some e)) e
  | switch (a i c b) : IsSubstatement (.switch a i c b) b
  | whileStmt (a c b) : IsSubstatement (.whileStmt a c b) b
  | doWhile (a b e) : IsSubstatement (.doWhile a b e) b
  | forStmt (a i c e b) : IsSubstatement (.forStmt a i c e b) b
  | rangedFor (a i d x b) : IsSubstatement (.rangedFor a i d x b) b
  | expansion (a i d x b) : IsSubstatement (.expansion a i d x b) (.block [] b [])

omit [DecidableEq E] [DecidableEq D] in
theorem IsSubstatement.nested {s₁ s₂ : Stmt E D} (h : IsSubstatement s₁ s₂) : s₂ ∈ s₁.nested := by
  induction h with
  | labeled l s => show s ∈ [s]; simp
  | @block attrs ss ls s h => show s ∈ ss.toList ++ ls.map (fun l => Stmt.labeled l (Stmt.expr [] none)); simp [h]
  | ifThen a cx i c t e =>
      show t ∈ (match i with | some i => [InitStatement.toStmt i] | none => []) ++ [t] ++
        (match e with | some e => [e] | none => [])
      simp
  | ifElse a cx i c t e =>
      show e ∈ (match i with | some i => [InitStatement.toStmt i] | none => []) ++ [t] ++ [e]
      simp
  | constevalThen a n t e =>
      show Stmt.block [] t [] ∈ t.toList ++ [Stmt.block [] t []] ++
        (match e with | some e => [e] | none => [])
      simp
  | constevalElse a n t e => show e ∈ t.toList ++ [Stmt.block [] t []] ++ [e]; simp
  | switch a i c b => show b ∈ (match i with | some i => [InitStatement.toStmt i] | none => []) ++ [b]; simp
  | whileStmt a c b => show b ∈ [b]; simp
  | doWhile a b e => show b ∈ [b]; simp
  | forStmt a i c e b => show b ∈ [InitStatement.toStmt i, b]; simp
  | rangedFor a i d x b =>
      show b ∈ (match i with | some i => [InitStatement.toStmt i] | none => []) ++ [b]; simp
  | expansion a i d x b =>
      show Stmt.block [] b [] ∈ (match i with | some i => [InitStatement.toStmt i] | none => []) ++
        b.toList ++ [Stmt.block [] b []]
      simp


/-- [stmt.pre]/3: `S1` encloses `S2` if S2 is a substatement of S1, or S1 is
a selection, iteration or expansion statement and S2 is its init-statement,
or S1 is a try-block and S2 is its compound-statement or one of its
handlers' compound-statements, or S1 encloses a statement S3 that encloses
S2. -/
inductive Encloses : Stmt E D → Stmt E D → Prop where
  | sub {s₁ s₂} : IsSubstatement s₁ s₂ → Encloses s₁ s₂
  | init {a cx i c t e} : Encloses (.ifStmt a cx (some i) c t e) i.toStmt
  | initSwitch {a i c b} : Encloses (.switch a (some i) c b) i.toStmt
  | initFor {a i c e b} : Encloses (.forStmt a i c e b) i.toStmt
  | initRanged {a i d x b} : Encloses (.rangedFor a (some i) d x b) i.toStmt
  | initExpansion {a i d x b} : Encloses (.expansion a (some i) d x b) i.toStmt
  | tryCompound {a c hs} : Encloses (.tryBlock a c hs) c
  | tryHandler {a c hs h} (hmem : h ∈ hs.bodies) : Encloses (.tryBlock a c hs) h
  | trans {s₁ s₂ s₃} : Encloses s₁ s₃ → Encloses s₃ s₂ → Encloses s₁ s₂

omit [DecidableEq E] [DecidableEq D] in
/-- Every statement enclosed by `s` is smaller than `s`. -/
theorem Encloses.size_lt {s₁ s₂ : Stmt E D} (h : Encloses s₁ s₂) : s₂.size < s₁.size := by
  induction h with
  | sub h => exact nested_size h.nested
  | @init a cx i c t e =>
      exact nested_size (x := InitStatement.toStmt i) (by
        show InitStatement.toStmt i ∈ [InitStatement.toStmt i] ++ [t] ++
          (match e with | some e => [e] | none => [])
        simp)
  | @initSwitch a i c b =>
      exact nested_size (x := InitStatement.toStmt i) (by
        show InitStatement.toStmt i ∈ [InitStatement.toStmt i] ++ [b]
        simp)
  | @initFor a i c e b =>
      exact nested_size (x := InitStatement.toStmt i) (by
        show InitStatement.toStmt i ∈ [InitStatement.toStmt i, b]
        simp)
  | @initRanged a i d x b =>
      exact nested_size (x := InitStatement.toStmt i) (by
        show InitStatement.toStmt i ∈ [InitStatement.toStmt i] ++ [b]
        simp)
  | @initExpansion a i d x b =>
      exact nested_size (x := InitStatement.toStmt i) (by
        show InitStatement.toStmt i ∈ [InitStatement.toStmt i] ++ b.toList ++ [Stmt.block [] b []]
        simp)
  | tryCompound => exact nested_size (by (rw [Stmt.nested]; simp))
  | tryHandler h => exact nested_size (by (rw [Stmt.nested]; simp [h]))
  | trans _ _ ih₁ ih₂ => omega

omit [DecidableEq E] [DecidableEq D] in
/-- No statement encloses itself. -/
theorem Encloses.irrefl (s : Stmt E D) : ¬ Encloses s s := fun h => by
  have := h.size_lt; omega

/-- [stmt.pre]/3: `S1` is enclosed by `S2` if `S2` encloses `S1`. -/
def EnclosedBy (s₁ s₂ : Stmt E D) : Prop := Encloses s₂ s₁

omit [DecidableEq E] [DecidableEq D] in
omit [DecidableEq E] [DecidableEq D] in
omit [DecidableEq E] [DecidableEq D] in
/-- "Within" (appearing inside a statement, possibly being the statement
itself): reflexive-transitive closure of `EnclosedBy`. -/
def Within (s : Stmt E D) (x : Stmt E D) : Prop := x = s ∨ EnclosedBy s x

omit [DecidableEq E] [DecidableEq D] in
theorem EnclosedBy.enclosedBy_trans {s₁ s₂ s₃ : Stmt E D} (h₁ : EnclosedBy s₁ s₂) (h₂ : EnclosedBy s₂ s₃) :
    EnclosedBy s₁ s₃ := Encloses.trans h₂ h₁

omit [DecidableEq E] [DecidableEq D] in
theorem EnclosedBy.not_self (s : Stmt E D) : ¬ EnclosedBy s s := Encloses.irrefl s

omit [DecidableEq E] [DecidableEq D] in
theorem EnclosedBy.antisymm {s₁ s₂ : Stmt E D} (h₁ : EnclosedBy s₁ s₂) (h₂ : EnclosedBy s₂ s₁) : s₁ = s₂ := by
  refine Classical.byContradiction (fun hne => ?_)
  have h1' : s₁.size < s₂.size := Encloses.size_lt (show Encloses s₂ s₁ from h₁)
  have h2' : s₂.size < s₁.size := Encloses.size_lt (show Encloses s₁ s₂ from h₂)
  omega

omit [DecidableEq E] [DecidableEq D] in
/-- Being within a statement is preserved by enclosure. -/
theorem Within.mono {s x y : Stmt E D} (hxy : EnclosedBy x y) (hx : Within s x) : Within s y := by
  rcases hx with rfl | hx
  · exact Or.inr hxy
  · exact Or.inr (hx.enclosedBy_trans hxy)

omit [DecidableEq E] [DecidableEq D] in
/-- Being within a statement is transitive. -/
theorem Within.trans {s x y : Stmt E D} (hxy : Within x y) (hx : Within s x) : Within s y := by
  rcases hxy with rfl | hxy
  · exact hx
  · exact hx.mono hxy
end Stmt

end CppStd.Statements.Part01
