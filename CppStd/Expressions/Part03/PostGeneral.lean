import CppStd.Expressions.Part03.Common
import CppStd.Grammar

/-!
# [expr.post.general] General
-/

namespace CppStd.Expressions.Part03

open CppStd.Grammar

/-! ## Grammar -/

/-! The grammar of this subclause as extracted from the draft: the twelve
alternatives of `postfix-expression` ([expr.post.general]/1) and the
nonterminals defined by the subclauses that follow. -/
#guard (rules.find? "postfix-expression").map (·.alts.length) == some 12
#guard (rules.find? "postfix-expression").map (·.alts.map (·.head?)) ==
  some [some (.nt "primary-expression"), some (.nt "subscript-expression"),
    some (.nt "function-call-expression"), some (.nt "type-conversion-expression"),
    some (.nt "class-member-access-expression"), some (.nt "post-increment-expression"),
    some (.nt "post-decrement-expression"), some (.nt "dynamic-cast-expression"),
    some (.nt "static-cast-expression"), some (.nt "reinterpret-cast-expression"),
    some (.nt "const-cast-expression"), some (.nt "typeid-expression")]
#guard rules.find? "expression-list" == some ⟨"expression-list", "expr.post.general", [[.nt "initializer-list"]]⟩

/-! ## Grouping -/

/-- A postfix operator: one alternative of `postfix-expression` other than
`primary-expression`, viewed as an operator on the postfix expression it is
applied to. -/
inductive PostfixOp where
  /-- `E[args]` -/
  | sub (args : List Expr)
  /-- `E(args)` -/
  | call (args : List Expr)
  /-- `E.name` (`arrow = false`) or `E->name` -/
  | member (arrow : Bool) (name : String)
  /-- `E++` -/
  | incr
  /-- `E--` -/
  | decr
  /-- `dynamic_cast<T>(v)`, `static_cast<T>(v)`, `reinterpret_cast<T>(v)`,
  `const_cast<T>(v)`: `kind` names the operator. -/
  | cast (kind : String) (T : QualType)
  /-- `typeid(v)` -/
  | typeid
  deriving Inhabited

/-- A postfix expression tree. -/
inductive Postfix where
  /-- The `primary-expression` alternative. -/
  | primary (e : Expr)
  /-- `postfix-expression [ expression-list opt ]` -/
  | sub (p : Postfix) (args : List Expr)
  /-- `postfix-expression ( expression-list opt )` -/
  | call (p : Postfix) (args : List Expr)
  /-- `postfix-expression . id-expression` or `postfix-expression -> id-expression` -/
  | member (p : Postfix) (arrow : Bool) (name : String)
  /-- `postfix-expression ++` -/
  | incr (p : Postfix)
  /-- `postfix-expression --` -/
  | decr (p : Postfix)
  /-- A named cast `kind<T>(p)` of a postfix expression. -/
  | cast (p : Postfix) (kind : String) (T : QualType)
  /-- `typeid ( expression )` -/
  | typeid (p : Postfix)
  deriving Inhabited

/-- Apply one postfix operator to a postfix expression. -/
def applyPostfix (p : Postfix) : PostfixOp → Postfix
  | .sub args => .sub p args
  | .call args => .call p args
  | .member arrow name => .member p arrow name
  | .incr => .incr p
  | .decr => .decr p
  | .cast kind T => .cast p kind T
  | .typeid => .typeid p

/-- [expr.post.general]/1: postfix expressions group left-to-right. A
primary expression `e` followed by operators `op₁ op₂ … opₙ` denotes
`((e op₁) op₂) … opₙ`: fold the operators onto `e` from the left. -/
def groupLeft (e : Expr) (ops : List PostfixOp) : Postfix :=
  ops.foldl applyPostfix (.primary e)

/-- The primary expression and the operator sequence of a postfix expression
tree. -/
def Postfix.ungroup (p : Postfix) : Expr × List PostfixOp :=
  match p with
  | .primary e => (e, [])
  | .sub q args => let (e, ops) := q.ungroup; (e, ops ++ [.sub args])
  | .call q args => let (e, ops) := q.ungroup; (e, ops ++ [.call args])
  | .member q arrow name => let (e, ops) := q.ungroup; (e, ops ++ [.member arrow name])
  | .incr q => let (e, ops) := q.ungroup; (e, ops ++ [.incr])
  | .decr q => let (e, ops) := q.ungroup; (e, ops ++ [.decr])
  | .cast q kind T => let (e, ops) := q.ungroup; (e, ops ++ [.cast kind T])
  | .typeid q => let (e, ops) := q.ungroup; (e, ops ++ [.typeid])

/-- Grouping is consistent with splitting the operator sequence: grouping
`ops₁ ++ ops₂` at once is grouping `ops₁` and then `ops₂` onto the result
(so `a.f(x).g(y)` is `(a.f(x)).g(y)`, never `a.(f(x).g(y))`). -/
theorem groupLeft_append (e : Expr) (ops₁ ops₂ : List PostfixOp) :
    groupLeft e (ops₁ ++ ops₂) = ops₂.foldl applyPostfix (groupLeft e ops₁) := by
  simp only [groupLeft]
  rw [List.foldl_append]

/-- `a.b.c` is `(a.b).c`. -/
example (a : Expr) : groupLeft a [.member false "b", .member false "c"] =
    .member (.member (.primary a) false "b") false "c" := rfl

/-- `a[i][j]` is `(a[i])[j]`. -/
example (a i j : Expr) : groupLeft a [.sub [i], .sub [j]] = .sub (.sub (.primary a) [i]) [j] := rfl

/-- `f(x)(y)` is `(f(x))(y)`. -/
example (f x y : Expr) : groupLeft f [.call [x], .call [y]] = .call (.call (.primary f) [x]) [y] := rfl

/-- `p->m(x)++` is `((p->m)(x))++`. -/
example (p x : Expr) : groupLeft p [.member true "m", .call [x], .incr] =
    .incr (.call (.member (.primary p) true "m") [x]) := rfl

/-- Grouping one operator at a time: the head operator is applied to the
primary expression first. -/
theorem groupLeft_cons (e : Expr) (op : PostfixOp) (ops : List PostfixOp) :
    groupLeft e (op :: ops) = ops.foldl applyPostfix (applyPostfix (.primary e) op) := rfl

theorem applyPostfix_ungroup (acc : Postfix) (op : PostfixOp) :
    (applyPostfix acc op).ungroup = (acc.ungroup.1, acc.ungroup.2 ++ [op]) := by
  cases acc <;> cases op <;> simp [applyPostfix, Postfix.ungroup]

theorem ungroup_foldl (ops : List PostfixOp) (acc : Postfix) :
    (ops.foldl applyPostfix acc).ungroup = (acc.ungroup.1, acc.ungroup.2 ++ ops) := by
  induction ops generalizing acc with
  | nil => simp
  | cons op ops ih =>
    rw [List.foldl_cons, ih, applyPostfix_ungroup]
    simp

/-- Grouping and ungrouping are inverse: the tree built from `e` and `ops`
has primary expression `e` and operator sequence `ops`. -/
theorem ungroup_groupLeft (e : Expr) (ops : List PostfixOp) :
    (groupLeft e ops).ungroup = (e, ops) := by
  simp only [groupLeft, Postfix.ungroup]
  exact ungroup_foldl ops (.primary e)

end CppStd.Expressions.Part03
