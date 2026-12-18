import CppStd.Expressions.Part02.LambdaCapture

/-!
# [expr.prim.fold] Fold expressions
-/

namespace CppStd.Expressions.Part02

/-! ## Grammar -/

/-- A `fold-operator` ([expr.prim.fold]): one of 32 binary operators. -/
inductive FoldOperator where
  | add | sub | mul | div | mod | xor | bitAnd | bitOr | shl | shr
  | addAssign | subAssign | mulAssign | divAssign | modAssign | xorAssign | bitAndAssign | bitOrAssign | shlAssign | shrAssign
  | assign | eq | ne | lt | gt | le | ge | logAnd | logOr | comma | dotStar | arrowStar
  deriving Repr, DecidableEq, Inhabited

/-- The spelling of a fold-operator, as it appears in the grammar. -/
def FoldOperator.spelling : FoldOperator → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .xor => "^" | .bitAnd => "&"
  | .bitOr => "|" | .shl => "<<" | .shr => ">>"
  | .addAssign => "+=" | .subAssign => "-=" | .mulAssign => "*=" | .divAssign => "/=" | .modAssign => "%="
  | .xorAssign => "^=" | .bitAndAssign => "&=" | .bitOrAssign => "|=" | .shlAssign => "<<=" | .shrAssign => ">>="
  | .assign => "=" | .eq => "==" | .ne => "!=" | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="
  | .logAnd => "&&" | .logOr => "||" | .comma => "," | .dotStar => ".*" | .arrowStar => "->*"

/-- `fold-operator` grammar: a single terminal. -/
def FoldOperator.grammar (op : FoldOperator) : List CppStd.Grammar.Sym := [CppStd.Grammar.Sym.t op.spelling]

/-- All fold-operators, in grammar order. -/
def FoldOperator.all : List FoldOperator :=
  [.add, .sub, .mul, .div, .mod, .xor, .bitAnd, .bitOr, .shl, .shr,
    .addAssign, .subAssign, .mulAssign, .divAssign, .modAssign, .xorAssign, .bitAndAssign, .bitOrAssign,
    .shlAssign, .shrAssign, .assign, .eq, .ne, .lt, .gt, .le, .ge, .logAnd, .logOr, .comma, .dotStar, .arrowStar]

/-- `FoldOperator.all` lists exactly the alternatives of `fold-operator`. -/
theorem FoldOperator.all_grammar :
    FoldOperator.all.map FoldOperator.grammar = CppStd.Grammar.rule_expressions_19.alts := by
  decide

/-- The AST covers the `fold-operator` grammar rule. -/
theorem foldOperator_covers_rule : CoversRule FoldOperator.grammar CppStd.Grammar.rule_expressions_19 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [← FoldOperator.all_grammar] at ha
    obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
    exact ⟨x, hx⟩
  · intro x
    cases x <;> simp only [FoldOperator.grammar, FoldOperator.spelling] <;> decide

/-- A `fold-expression` ([expr.prim.fold]). -/
inductive FoldExpr where
  /-- `( ... op e )` -/
  | unaryLeft (op : FoldOperator) (e : String)
  /-- `( e op ... )` -/
  | unaryRight (op : FoldOperator) (e : String)
  /-- `( e1 op ... op e2 )` -/
  | binary (op1 : FoldOperator) (e1 : String) (op2 : FoldOperator) (e2 : String)
  deriving Repr, DecidableEq, Inhabited

/-- `fold-expression` grammar. -/
def FoldExpr.grammar : FoldExpr → List CppStd.Grammar.Sym
  | .unaryLeft _op _ => [CppStd.Grammar.Sym.t "(", .t "...", .nt "fold-operator", .nt "cast-expression", .t ")"]
  | .unaryRight _op _ => [CppStd.Grammar.Sym.t "(", .nt "cast-expression", .nt "fold-operator", .t "...", .t ")"]
  | .binary _op1 _ _op2 _ => [CppStd.Grammar.Sym.t "(", .nt "cast-expression", .nt "fold-operator", .t "...",
      .nt "fold-operator", .nt "cast-expression", .t ")"]

/-- The three alternatives of `fold-expression`. -/
def FoldExpr.witnesses : List FoldExpr :=
  [.unaryRight .add "e", .unaryLeft .add "e", .binary .add "e1" .add "e2"]

theorem FoldExpr.witnesses_grammar :
    FoldExpr.witnesses.map FoldExpr.grammar = CppStd.Grammar.rule_expressions_18.alts := by decide

/-- The AST covers the `fold-expression` grammar rule. -/
theorem foldExpr_covers_rule : CoversRule FoldExpr.grammar CppStd.Grammar.rule_expressions_18 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [← FoldExpr.witnesses_grammar] at ha
    obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
    exact ⟨x, hx⟩
  · intro x
    cases x <;> simp only [FoldExpr.grammar] <;> decide

/-! ## [expr.prim.fold]/1–/2: unary folds -/

/-- [expr.prim.fold]/1: a fold expression performs a fold of a pack over a binary operator. -/
def FoldExpr.operator : FoldExpr → FoldOperator
  | .unaryLeft op _ => op
  | .unaryRight op _ => op
  | .binary op1 _ _ _ => op1

/-- The classification of fold expressions ([expr.prim.fold]/2–/3). -/
inductive FoldKind where
  /-- `( ... op e )` -/
  | unaryLeft
  /-- `( e op ... )` -/
  | unaryRight
  /-- `( e1 op ... op e2 )` with the pack in `e2`. -/
  | binaryLeft
  /-- `( e1 op ... op e2 )` with the pack in `e1`. -/
  | binaryRight
  deriving Repr, DecidableEq, Inhabited

/-- Whether a cast-expression contains an unexpanded pack ([temp.variadic]). -/
def containsUnexpandedPack (e : String) : Bool := e == "..."

/-- [expr.prim.fold]/2–/3: classification of a fold expression given which operands contain
an unexpanded pack. -/
def FoldExpr.kind (f : FoldExpr) : Except String FoldKind :=
  match f with
  | .unaryLeft _ e =>
      if containsUnexpandedPack e then .ok .unaryLeft
      else .error "the cast-expression of a unary fold shall contain an unexpanded pack"
  | .unaryRight _ e =>
      if containsUnexpandedPack e then .ok .unaryRight
      else .error "the cast-expression of a unary fold shall contain an unexpanded pack"
  | .binary op1 e1 op2 e2 =>
      if op1 != op2 then .error "op1 and op2 shall be the same fold-operator"
      else match containsUnexpandedPack e1, containsUnexpandedPack e2 with
        | false, true => .ok .binaryLeft
        | true, false => .ok .binaryRight
        | true, true => .error "exactly one of e1 and e2 shall contain an unexpanded pack"
        | false, false => .error "exactly one of e1 and e2 shall contain an unexpanded pack"

/-- [expr.prim.fold]/2: a unary fold's cast-expression shall contain an unexpanded pack. -/
def unaryFoldRequirement (e : String) : Requirement :=
  { holds := containsUnexpandedPack e = true, onViolation := .illFormed }

/-- [expr.prim.fold]/3: in a binary fold, `op1` and `op2` shall be the same fold-operator. -/
def binaryFoldSameOperatorRequirement (op1 op2 : FoldOperator) : Requirement :=
  { holds := op1 = op2, onViolation := .illFormed }

/-- [expr.prim.fold]/3: exactly one of `e1` and `e2` shall contain an unexpanded pack. -/
def binaryFoldOnePackRequirement (e1 e2 : String) : Requirement :=
  { holds := containsUnexpandedPack e1 ≠ containsUnexpandedPack e2, onViolation := .illFormed }

/-- [expr.prim.fold]/3: a binary fold with no unexpanded pack in either operand is ill-formed. -/
theorem kind_binary_none (op : FoldOperator) (e1 e2 : String) (h1 : containsUnexpandedPack e1 = false)
    (h2 : containsUnexpandedPack e2 = false) :
    FoldExpr.kind (.binary op e1 op e2) = .error "exactly one of e1 and e2 shall contain an unexpanded pack" := by
  simp only [FoldExpr.kind]
  generalize g1 : containsUnexpandedPack e1 = a
  generalize g2 : containsUnexpandedPack e2 = b
  rw [g1] at h1
  rw [g2] at h2
  cases a <;> cases b <;> simp_all

/-- [expr.prim.fold]/3: `e2` contains the pack makes a binary left fold; `e1` contains the
pack makes a binary right fold. -/
theorem kind_binary_iff (op : FoldOperator) (e1 e2 : String) :
    FoldExpr.kind (.binary op e1 op e2) = .ok .binaryLeft ↔ containsUnexpandedPack e2 = true ∧ containsUnexpandedPack e1 = false := by
  simp only [FoldExpr.kind]
  generalize h1 : containsUnexpandedPack e1 = a
  generalize h2 : containsUnexpandedPack e2 = b
  cases a <;> cases b <;> simp

namespace FoldExample

/-- `template<typename ...Args> bool f(Args ...args) { return (... && args); }` — unary right fold. -/
example : FoldExpr.kind (.unaryRight .logAnd "...") = .ok .unaryRight := by simp [FoldExpr.kind, containsUnexpandedPack]
/-- `(args + ...)`, `(args + ... + 0)` — unary left fold and binary right fold. -/
example : FoldExpr.kind (.unaryLeft .add "...") = .ok .unaryLeft := by simp [FoldExpr.kind, containsUnexpandedPack]
example : FoldExpr.kind (.binary .add "..." .add "0") = .ok .binaryRight := by
  simp only [FoldExpr.kind]
  rw [show containsUnexpandedPack "..." = true from by decide, show containsUnexpandedPack "0" = false from by decide]
  rfl
/-- `(0 + ... + args)` — binary left fold. -/
example : FoldExpr.kind (.binary .add "0" .add "...") = .ok .binaryLeft := by
  simp only [FoldExpr.kind]
  rw [show containsUnexpandedPack "..." = true from by decide, show containsUnexpandedPack "0" = false from by decide]
  rfl
/-- `(args && ... || 0)` — error: different operators. -/
example : FoldExpr.kind (.binary .logAnd "..." .logOr "0") = .error "op1 and op2 shall be the same fold-operator" := by simp [FoldExpr.kind]
/-- `(e1 + ... + e2)` with no pack — error. -/
example : FoldExpr.kind (.binary .add "x" .add "y") = .error "exactly one of e1 and e2 shall contain an unexpanded pack" :=
  kind_binary_none .add "x" "y" (by decide) (by decide)

end FoldExample

/-! ## [expr.prim.fold]/4: pack expansion -/

/-- [expr.prim.fold]/4: a fold expression is a pack expansion. -/
def FoldExpr.isPackExpansion (_f : FoldExpr) : Bool := true

/-- [temp.variadic]/12: the identity value of a fold-operator for an empty pack in a unary
fold: `&&` yields `true`, `||` yields `false`, and `,` yields `void()`; any other operator
makes the fold ill-formed with an empty pack. -/
def FoldOperator.identity? : FoldOperator → Option String
  | .logAnd => some "true"
  | .logOr => some "false"
  | .comma => some "void()"
  | _ => none

/-- The spelled-out form of a right fold `E1 op (E2 op ... op EN)` over a non-empty list. -/
def foldRightSpelling (op : String) : List String → String
  | [] => "∅"
  | [e] => e
  | e :: es => "(" ++ e ++ " " ++ op ++ " " ++ foldRightSpelling op es ++ ")"

/-- Auxiliary accumulator for the spelled-out form of a left fold. -/
def foldLeftSpellingAux (op : String) : String → List String → String
  | acc, [] => acc
  | acc, e :: es => foldLeftSpellingAux op ("(" ++ acc ++ " " ++ op ++ " " ++ e ++ ")") es

/-- The spelled-out form of a left fold `((E1 op E2) op ...) op EN` over a non-empty list. -/
def foldLeftSpelling (op : String) : List String → String
  | [] => "∅"
  | e :: es => foldLeftSpellingAux op e es

/-- [temp.variadic]/12: the instantiation of a fold expression over the elements `Es` of a pack,
as a flattened spelling `E1 op E2 op ... op EN` (parenthesization is determined by the
associativity of the operator; see `foldLeftSpelling` and `foldRightSpelling`). -/
def instantiateFold (f : FoldExpr) (Es : List String) : String :=
  match f with
  | .unaryLeft op _ => match Es with
    | [] => (op.identity?).getD "ill-formed"
    | _ => String.intercalate (" " ++ op.spelling ++ " ") Es
  | .unaryRight op _ => match Es with
    | [] => (op.identity?).getD "ill-formed"
    | _ => String.intercalate (" " ++ op.spelling ++ " ") Es
  | .binary op e1 _ e2 => if containsUnexpandedPack e1 then
      String.intercalate (" " ++ op.spelling ++ " ") (Es ++ [e2])
    else String.intercalate (" " ++ op.spelling ++ " ") (e1 :: Es)

/-- A binary fold instantiates to a left fold or right fold spelling depending on which
operand contains the pack. -/
theorem instantiateFold_binary (op : FoldOperator) (e1 e2 : String) (Es : List String)
    (h1 : containsUnexpandedPack e1 = false) :
    instantiateFold (.binary op e1 op e2) Es = String.intercalate (" " ++ op.spelling ++ " ") (e1 :: Es) := by
  simp [instantiateFold, h1]

namespace FoldInstantiateExample

/-- `(... + args)` with `args = 1, 2, 3` is `(1 + 2 + 3)`. -/
example : instantiateFold (.unaryLeft .add "...") ["1", "2", "3"] = "1 + 2 + 3" := rfl
/-- `(... + args)` is a left fold: `((1 + 2) + 3)`. -/
example : foldLeftSpelling "+" ["1", "2", "3"] = "((1 + 2) + 3)" := rfl
/-- `(args + ...)` is a right fold: `(1 + (2 + 3))`. -/
example : foldRightSpelling "+" ["1", "2", "3"] = "(1 + (2 + 3))" := rfl
/-- `(args + ... + 0)` with `args = 1, 2, 3` is `(1 + 2 + 3 + 0)`. -/
example : instantiateFold (.binary .add "..." .add "0") ["1", "2", "3"] = "1 + 2 + 3 + 0" := rfl
/-- `(0 + ... + args)` is `0 + 1 + 2 + 3`. -/
example : instantiateFold (.binary .add "0" .add "...") ["1", "2", "3"] = "0 + 1 + 2 + 3" := rfl
/-- Empty pack: `(... && args)` is `true`. -/
example : instantiateFold (.unaryLeft .logAnd "...") [] = "true" := by decide

end FoldInstantiateExample

end CppStd.Expressions.Part02
