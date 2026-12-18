import CppStd.Expressions.Part02.IdQual

/-!
# [expr.prim.lambda.general] Lambda expressions: general
-/

namespace CppStd.Expressions.Part02

/-! ## Grammar -/

/-- The alternatives of `lambda-expression` ([expr.prim.lambda.general]). -/
inductive LambdaExprKind where
  /-- `lambda-introducer opt{attribute-specifier-seq} lambda-declarator compound-statement` -/
  | plain
  /-- `lambda-introducer < template-parameter-list > opt{requires-clause} opt{attribute-specifier-seq} lambda-declarator compound-statement` -/
  | withTemplateParameters
  deriving Repr, DecidableEq, Inhabited

def LambdaExprKind.grammar : LambdaExprKind → List CppStd.Grammar.Sym
  | .plain =>
      [CppStd.Grammar.Sym.nt "lambda-introducer", .opt (CppStd.Grammar.Sym.nt "attribute-specifier-seq"),
        .nt "lambda-declarator", .nt "compound-statement"]
  | .withTemplateParameters =>
      [CppStd.Grammar.Sym.nt "lambda-introducer", .t "<", .nt "template-parameter-list", .t ">",
        .opt (.nt "requires-clause"), .opt (.nt "attribute-specifier-seq"), .nt "lambda-declarator",
        .nt "compound-statement"]

def LambdaExprKind.witnesses : List LambdaExprKind := [.plain, .withTemplateParameters]

theorem LambdaExprKind.witnesses_grammar :
    LambdaExprKind.witnesses.map LambdaExprKind.grammar = CppStd.Grammar.rule_expressions_7.alts := rfl

/-- The two alternatives of `lambda-expression` are exactly the two kinds above. -/
theorem lambdaExprKind_covers_rule :
    CoversRule LambdaExprKind.grammar CppStd.Grammar.rule_expressions_7 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [← LambdaExprKind.witnesses_grammar] at ha
    obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
    exact ⟨x, hx⟩
  · intro x
    cases x <;> simp only [LambdaExprKind.grammar] <;> decide

/-- A `lambda-specifier` ([expr.prim.lambda.general]). -/
inductive LambdaSpecifier where
  | consteval
  | constexpr
  | mutable
  | static
  deriving Repr, DecidableEq, Inhabited

/-- `lambda-specifier` is one of the four keywords. -/
theorem lambdaSpecifier_alts :
    CppStd.Grammar.rule_expressions_10.alts =
      [[CppStd.Grammar.Sym.t "consteval"], [CppStd.Grammar.Sym.t "constexpr"],
        [CppStd.Grammar.Sym.t "mutable"], [CppStd.Grammar.Sym.t "static"]] := rfl

/-- A parameter of a lambda-expression's parameter-declaration-clause. -/
structure ParamDecl where
  /-- The declared type of the parameter. -/
  ty : QualType
  /-- The type contains a generic parameter type placeholder `auto` or `auto&&` ([dcl.spec.auto]). -/
  hasPlaceholder : Bool
  /-- The parameter is an explicit object parameter ([dcl.fct]). -/
  isExplicitObjectParameter : Bool
  /-- The declarator-id of the parameter, if it is named. -/
  name : Option String := none
  /-- Whether the parameter has a default argument. -/
  hasDefaultArg : Bool := false
  deriving Inhabited

/-- A trailing return type. -/
inductive TrailingReturnType where
  /-- `-> T` -/
  | fixed (t : QualType)
  /-- No trailing-return-type: it is considered to be `-> auto`. -/
  | auto
  deriving Inhabited

/-- A lambda-declarator, abstracted from its grammar: the constructs that
[expr.prim.lambda] attaches meaning to. -/
structure LambdaDeclarator where
  /-- Whether the declarator has a parameter-declaration-clause `( ... )`. -/
  hasPDC : Bool
  /-- The parameter-declaration-clause, if any. -/
  params : List ParamDecl
  /-- The lambda-specifier-seq following the parameter-declaration-clause. -/
  specifiers : List LambdaSpecifier
  /-- The trailing-return-type (`auto` if absent). -/
  returnType : TrailingReturnType
  /-- Whether a `noexcept-specifier` is present. -/
  isNoexcept : Bool
  /-- Whether a function-contract-specifier-seq is present ([dcl.contract.func]). -/
  hasFunctionContracts : Bool
  deriving Inhabited

/-- `lambda-declarator` grammar: the alternative is selected by whether the declarator has a
parameter-declaration-clause, a lambda-specifier-seq, or only a noexcept-specifier. -/
def LambdaDeclarator.grammar (d : LambdaDeclarator) : List CppStd.Grammar.Sym :=
  if d.hasPDC then
    [CppStd.Grammar.Sym.t "(", .nt "parameter-declaration-clause", .t ")", .opt (.nt "lambda-specifier-seq"),
      .opt (.nt "noexcept-specifier"), .opt (.nt "attribute-specifier-seq"), .opt (.nt "trailing-return-type"),
      .opt (.nt "requires-clause"), .opt (.nt "function-contract-specifier-seq")]
  else if !d.specifiers.isEmpty then
    [CppStd.Grammar.Sym.nt "lambda-specifier-seq", .opt (.nt "noexcept-specifier"), .opt (.nt "attribute-specifier-seq"),
      .opt (.nt "trailing-return-type"), .opt (.nt "function-contract-specifier-seq")]
  else if d.isNoexcept then
    [CppStd.Grammar.Sym.nt "noexcept-specifier", .opt (.nt "attribute-specifier-seq"), .opt (.nt "trailing-return-type"),
      .opt (.nt "function-contract-specifier-seq")]
  else
    [CppStd.Grammar.Sym.opt (.nt "trailing-return-type"), .opt (.nt "function-contract-specifier-seq")]

/-- Representatives of the four alternatives of `lambda-declarator`. -/
def LambdaDeclarator.witnesses : List LambdaDeclarator :=
  [LambdaDeclarator.mk false [] [.constexpr] .auto false false,
    LambdaDeclarator.mk false [] [] .auto true false,
    LambdaDeclarator.mk false [] [] .auto false false,
    LambdaDeclarator.mk true [] [] .auto false false]

theorem LambdaDeclarator.witnesses_grammar :
    LambdaDeclarator.witnesses.map LambdaDeclarator.grammar = CppStd.Grammar.rule_expressions_9.alts := by
  simp [LambdaDeclarator.witnesses, LambdaDeclarator.grammar]
  decide

/-- The AST covers the `lambda-declarator` grammar rule. -/
theorem lambdaDeclarator_covers_rule : CoversRule LambdaDeclarator.grammar CppStd.Grammar.rule_expressions_9 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [← LambdaDeclarator.witnesses_grammar] at ha
    obtain ⟨x, _, hx⟩ := List.mem_map.mp ha
    exact ⟨x, hx⟩
  · intro x
    simp only [LambdaDeclarator.grammar]
    split
    · decide
    · split
      · decide
      · split
        · decide
        · decide

/-- `lambda-specifier-seq` is `lambda-specifier opt(lambda-specifier-seq)`. -/
def lambdaSpecifierSeqGrammar (_specs : List LambdaSpecifier) : List CppStd.Grammar.Sym :=
  [CppStd.Grammar.Sym.nt "lambda-specifier", .opt (.nt "lambda-specifier-seq")]

/-- The AST covers the `lambda-specifier-seq` grammar rule (for non-empty sequences). -/
theorem lambdaSpecifierSeq_covers_rule : CoversRule (fun _ : LambdaSpecifier => lambdaSpecifierSeqGrammar [])
    CppStd.Grammar.rule_expressions_11 := by
  constructor
  · intro a ha
    exact ⟨.constexpr, (List.mem_singleton.mp ha).symm⟩
  · intro x
    simp only [lambdaSpecifierSeqGrammar]
    decide

/-- A lambda-expression. -/
structure LambdaExpr where
  /-- Whether the lambda-introducer has a lambda-capture. -/
  hasCapture : Bool
  /-- Whether the lambda has a template-parameter-list. -/
  hasTemplateParameterList : Bool
  /-- The template-parameter-list, if any. -/
  templateParams : List String
  /-- Attributes following the requires-clause of a generic lambda. -/
  attrsAfterRequiresClause : List String
  /-- The lambda-declarator. -/
  declarator : LambdaDeclarator
  deriving Inhabited

/-! ## [expr.prim.lambda.general]/1–/2 -/

/-- [expr.prim.lambda.general]/1: a lambda-expression provides a concise way
to create a simple function object: the function object is the closure object
designated by the prvalue, which behaves like a function object
([function.objects]) through its function call operator. -/
structure ClosureObject where
  /-- The closure type of the lambda-expression. -/
  closureType : EntityId
  deriving Repr, DecidableEq, Inhabited

/-- The closure object created by evaluating a lambda-expression with the given closure type. -/
def LambdaExpr.closureObject (closureType : EntityId) : ClosureObject := ⟨closureType⟩

/-- [expr.prim.lambda.general]/2: a lambda-expression is a prvalue whose result
object is the closure object. -/
def LambdaExpr.category (_l : LambdaExpr) : ValueCategory := .prvalue

/-- The result object of the prvalue is the closure object. -/
inductive LambdaResult where
  | closureObject
  deriving Repr, DecidableEq, Inhabited

theorem lambda_is_prvalue (l : LambdaExpr) : l.category = .prvalue := rfl

/-! ## [expr.prim.lambda.general]/3: attributes after a requires-clause -/

/-- Where attributes that could belong to a requires-clause or to the
lambda-expression belong. -/
inductive AttributeOwner where
  /-- Attribute-specifier-seq of the lambda-expression. -/
  | lambdaExpression
  /-- End of the requires-clause. -/
  | requiresClause
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.lambda.general]/3: an ambiguity can arise because a
requires-clause can end in an attribute-specifier-seq, which collides with the
attribute-specifier-seq in a lambda-expression; in such cases any attributes
are treated as attribute-specifier-seq in the lambda-expression. -/
def resolveAttributeAmbiguity (_attrs : List String) : AttributeOwner := .lambdaExpression

/-- The resolution does not depend on the attributes. -/
theorem resolveAttributeAmbiguory_constant (a b : List String) :
    resolveAttributeAmbiguity a = resolveAttributeAmbiguity b := rfl

/-- The note: such ambiguous cases cannot have valid semantics because the
constraint expression would not have type `bool`: if the attributes belonged
to the requires-clause, the `(int)` that follows would be a call on the result
of the constraint-expression. -/
def requiresClauseValid (constraintType : QualType) : Bool :=
  match constraintType.ty with
  | .fundamental .bool => true
  | _ => false

/-- A constraint expression of type `int` (such as `T::operator int`) does
not make a valid requires-clause. -/
example : requiresClauseValid (.unqual (.fundamental .int)) = false := by decide

/-! ## [expr.prim.lambda.general]/4: lambda-specifier-seq -/

/-- The lambda-specifier-seq shall contain at most one of each lambda-specifier. -/
def LambdaSpecifier.seqAtMostOneEach (specs : List LambdaSpecifier) : Bool :=
  specs.length == specs.eraseDups.length

/-- `constexpr` and `consteval` shall not both appear. -/
def LambdaSpecifier.seqNotBothConstexprConsteval (specs : List LambdaSpecifier) : Bool :=
  !(specs.contains .constexpr && specs.contains .consteval)

/-- `mutable` and `static` shall not both appear. -/
def LambdaSpecifier.seqNotBothMutableStatic (specs : List LambdaSpecifier) : Bool :=
  !(specs.contains .mutable && specs.contains .static)

/-- [expr.prim.lambda.general]/4: well-formedness of a lambda-specifier-seq
given whether the lambda-declarator contains an explicit object parameter and
whether the lambda-expression has a lambda-capture. -/
def lambdaSpecifiersOk (specs : List LambdaSpecifier) (hasExplicitObjectParameter : Bool)
    (hasCapture : Bool) : Bool :=
  LambdaSpecifier.seqAtMostOneEach specs && LambdaSpecifier.seqNotBothConstexprConsteval specs &&
    (!hasExplicitObjectParameter || !(specs.contains .mutable || specs.contains .static)) &&
    LambdaSpecifier.seqNotBothMutableStatic specs && (!specs.contains .static || !hasCapture)

namespace LambdaSpecifierExample

/-- `[](auto a) { return a; }` -/
example : lambdaSpecifiersOk [] false false = true := by decide
/-- `[](...) constexpr mutable` — error: both `constexpr` and `consteval`... -/
example : lambdaSpecifiersOk [.constexpr, .consteval] false false = false := by decide
/-- `[=]() mutable { }` — OK. -/
example : lambdaSpecifiersOk [.mutable] false true = true := by decide
/-- `[]() static { }` without capture — OK. -/
example : lambdaSpecifiersOk [.static] false false = true := by decide
/-- `[=]() static { }` — error: `static` with a lambda-capture. -/
example : lambdaSpecifiersOk [.static] false true = false := by decide
/-- `[]() mutable static { }` — error. -/
example : lambdaSpecifiersOk [.mutable, .static] false false = false := by decide
/-- `[](this auto&&) mutable { }` — error: `mutable` with an explicit object parameter. -/
example : lambdaSpecifiersOk [.mutable] true false = false := by decide
/-- `[](this auto&&) static { }` — error. -/
example : lambdaSpecifiersOk [.static] true false = false := by decide
/-- `[]() constexpr constexpr { }` — error: repeated specifier. -/
example : lambdaSpecifiersOk [.constexpr, .constexpr] false false = false := by decide
/-- `[]() static constexpr { }` — OK: `static` and `constexpr` may combine. -/
example : lambdaSpecifiersOk [.static, .constexpr] false false = true := by decide

end LambdaSpecifierExample

theorem lambdaSpecifiersOk_and_true (specs : List LambdaSpecifier) (eo cap : Bool) :
    lambdaSpecifiersOk specs eo cap =
      (LambdaSpecifier.seqAtMostOneEach specs && LambdaSpecifier.seqNotBothConstexprConsteval specs &&
        (!eo || !(specs.contains .mutable || specs.contains .static)) &&
        LambdaSpecifier.seqNotBothMutableStatic specs && (!specs.contains .static || !cap)) := rfl

/-- Consequence of [expr.prim.lambda.general]/4: a lambda-specifier-seq containing `static`
requires that there be no lambda-capture. -/
theorem lambdaSpecifiersOk_static_no_capture {specs : List LambdaSpecifier} {eo cap : Bool}
    (h : lambdaSpecifiersOk specs eo cap = true) (hs : specs.contains .static = true) : cap = false := by
  rw [lambdaSpecifiersOk_and_true] at h
  simp only [Bool.and_eq_true] at h
  have h5 := h.2
  rw [hs] at h5
  simpa using h5

/-- Consequence: `constexpr` and `consteval` do not both occur. -/
theorem lambdaSpecifiersOk_not_both_constexpr_consteval {specs : List LambdaSpecifier} {eo cap : Bool}
    (h : lambdaSpecifiersOk specs eo cap = true) (hc : specs.contains .constexpr = true) :
    specs.contains .consteval = false := by
  rw [lambdaSpecifiersOk_and_true] at h
  simp only [Bool.and_eq_true] at h
  have h2 := h.1.1.1.2
  simp only [LambdaSpecifier.seqNotBothConstexprConsteval, hc, Bool.true_and, Bool.not_eq_true'] at h2
  exact h2

/-- Consequence: with an explicit object parameter no lambda-specifier is `mutable` or `static`. -/
theorem lambdaSpecifiersOk_explicitObject_no_mutable_static {specs : List LambdaSpecifier} {eo cap : Bool}
    (h : lambdaSpecifiersOk specs eo cap = true) (heo : eo = true) :
    (!specs.contains .mutable && !specs.contains .static) = true := by
  rw [lambdaSpecifiersOk_and_true] at h
  simp only [Bool.and_eq_true] at h
  have h3 := h.1.1.2
  simp [heo] at h3
  simpa using h3

/-- Consequence: every lambda-specifier occurs at most once. -/
theorem lambdaSpecifiersOk_nodup {specs : List LambdaSpecifier} {eo cap : Bool}
    (h : lambdaSpecifiersOk specs eo cap = true) : specs.length = specs.eraseDups.length := by
  rw [lambdaSpecifiersOk_and_true] at h
  simp only [Bool.and_eq_true] at h
  rw [LambdaSpecifier.seqAtMostOneEach, beq_iff_eq] at h
  exact h.1.1.1.1

/-! ## [expr.prim.lambda.general]/5: parameter-declaration-clause and return type -/

/-- [expr.prim.lambda.general]/5: the parameter-declaration-clause of a
lambda-expression is that of its lambda-declarator, if any, or empty otherwise. -/
def LambdaExpr.parameterDeclarations (l : LambdaExpr) : List ParamDecl :=
  if l.declarator.hasPDC then l.declarator.params else []

/-- If the lambda-declarator does not include a trailing-return-type, it is
considered to be `-> auto`. -/
def LambdaExpr.returnType (l : LambdaExpr) : TrailingReturnType := l.declarator.returnType

/-- [expr.prim.lambda.general]/5: the trailing return type is `auto` when absent. -/
theorem LambdaExpr.returnType_of_absent (l : LambdaExpr) (h : l.declarator.returnType = .auto) :
    l.returnType = .auto := h

/-- A `return` statement's operand. -/
inductive ReturnOperand where
  /-- `return e;` -/
  | expr (e : ExprInfo)
  /-- `return { 1, 2 };` -/
  | bracedInitList
  /-- `return;` -/
  | none
  deriving Inhabited

/-- A placeholder return type. -/
inductive Placeholder where
  /-- `auto` -/
  | auto
  /-- `auto&&` -/
  | autoRef
  deriving Repr, DecidableEq, Inhabited

/-- Deduction of a placeholder return type from a returned expression
([dcl.spec.auto]): `auto` yields the (adjusted) type of the expression; `auto&&`
yields `T&` for an lvalue of type `T`, `T&&` for an xvalue or prvalue. -/
def deducePlaceholder (p : Placeholder) (e : ExprInfo) : QualType :=
  match p with
  | .auto => (adjustExprType e).type
  | .autoRef => match e.category with
    | .lvalue => lrefTo e.type
    | .xvalue | .prvalue => rrefTo e.type

/-- Return type deduction from the return statements ([dcl.spec.auto]):
`auto` is deduced from the first return operand; deduction from a
braced-init-list is an error; with no return statements the type is `void`. -/
def deduceReturnType (r : TrailingReturnType) (returns : List ReturnOperand) : Except String QualType :=
  match r with
  | .fixed t => .ok t
  | .auto =>
      match returns with
      | [] => .ok (.unqual (.fundamental .void))
      | .bracedInitList :: _ => .error "deducing return type from braced-init-list"
      | .none :: _ => .ok (.unqual (.fundamental .void))
      | .expr e :: _ => .ok (deducePlaceholder .auto e)

/-- Example: `auto x1 = [](int i) { return i; };` — return type `int`. -/
example : deduceReturnType .auto [.expr ⟨intT, .prvalue, false⟩] = .ok intT := by
  have h : intT = CppStd.QualType.mk {} (.fundamental .int) := rfl
  simp [deduceReturnType, deducePlaceholder, h, adjustExprType.eq_def, CppStd.CppType.isClass]

/-- Example: `auto x2 = []{ return { 1, 2 }; };` — error. -/
example : deduceReturnType .auto [.bracedInitList] = .error "deducing return type from braced-init-list" := rfl

/-- Example: `auto x3 = [&]()->auto&& { return j; };` — return type `int&`,
since `j` is an lvalue. -/
example : deducePlaceholder .autoRef ⟨intT, .lvalue, false⟩ = lrefTo intT := rfl

/-- A fixed trailing return type is used as is. -/
example : deduceReturnType (.fixed intT) [.bracedInitList] = .ok intT := rfl

theorem deduceReturnType_fixed (t : QualType) (rs : List ReturnOperand) :
    deduceReturnType (.fixed t) rs = .ok t := rfl

/-- The return type is a function only of the declarator and the return
statements. -/
theorem deduceReturnType_deterministic (r : TrailingReturnType) (rs : List ReturnOperand) (a b : QualType)
    (h1 : deduceReturnType r rs = .ok a) (h2 : deduceReturnType r rs = .ok b) : a = b := by
  rw [h1] at h2; cases h2; rfl

/-! ## [expr.prim.lambda.general]/6: generic lambdas -/

/-- [expr.prim.lambda.general]/6: a lambda is a generic lambda if the
lambda-expression has any generic parameter type placeholders, or if the
lambda has a template-parameter-list. -/
def LambdaExpr.isGeneric (l : LambdaExpr) : Bool :=
  l.parameterDeclarations.any (·.hasPlaceholder) || l.hasTemplateParameterList

theorem isGeneric_iff (l : LambdaExpr) :
    l.isGeneric = true ↔
      (∃ p ∈ l.parameterDeclarations, p.hasPlaceholder = true) ∨ l.hasTemplateParameterList = true := by
  simp only [LambdaExpr.isGeneric, Bool.or_eq_true, List.any_eq_true]

namespace GenericLambdaExample

/-- A lambda with no template-parameter-list and the given parameters. -/
def mkLambda (params : List ParamDecl) : LambdaExpr :=
  LambdaExpr.mk false false [] [] (LambdaDeclarator.mk true params [] .auto false false)

/-- `[](int i, auto a) { return i; }` -/
def x : LambdaExpr := mkLambda [⟨intT, false, false, none, false⟩, ⟨(default : QualType), true, false, none, false⟩]
/-- `[](this auto self, int i) { return i; }` -/
def y : LambdaExpr := mkLambda [⟨(default : QualType), true, true, none, false⟩, ⟨intT, false, false, none, false⟩]
/-- `[]<class T>(int i) { return i; }` -/
def z : LambdaExpr := LambdaExpr.mk false true ["T"] [] (mkLambda [⟨intT, false, false, none, false⟩]).declarator
/-- `[](int i) { return i; }` — not generic. -/
def w : LambdaExpr := mkLambda [⟨intT, false, false, none, false⟩]

example : x.isGeneric = true := by decide
example : y.isGeneric = true := by decide
example : z.isGeneric = true := by decide
example : w.isGeneric = false := by decide
/-- A lambda-declarator without parameter-declaration-clause has no parameters. -/
example : (LambdaExpr.mk false false [] [] { (mkLambda [⟨intT, false, false, none, false⟩]).declarator with hasPDC := false }).parameterDeclarations = [] := by decide

end GenericLambdaExample

end CppStd.Expressions.Part02
