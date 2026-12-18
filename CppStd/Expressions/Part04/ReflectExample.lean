import CppStd.Expressions.Part04.Reflect

/-!
# Example for [expr.reflect]/7

The example for the parsing rule of [expr.reflect]/3: `^^` applies to the
longest sequence of tokens that could form a type-id (`int()` and `int&&`),
a type-id with a reference followed by another declarator operator is not a
valid type, and an unparenthesized reflect-expression representing a
template shall not be followed by `<`. The example is checked on a token
model with a parser for the operand forms that occur in it.
-/

namespace CppStd.Expressions.Part04

/-- Tokens of the example relevant to the parse of a reflect-expression. -/
inductive Token where
  /-- A type-name (`int`, `X`). -/
  | typeName (name : String)
  /-- A literal constant expression usable as a template argument (`true`). -/
  | constExpr (text : String)
  /-- Another id-expression (`xv`, `r`). -/
  | ident (name : String)
  /-- `(`. -/
  | lparen
  /-- `)`. -/
  | rparen
  /-- `<`. -/
  | lt
  /-- `>`. -/
  | gt
  /-- `&&`. -/
  | ampamp
  /-- `&`. -/
  | amp
  deriving DecidableEq, Repr

/-- The declarator operators that can follow a type-name in the type-ids of
the example: function declarator `()`, lvalue reference `&`, rvalue reference
`&&`. -/
inductive DeclaratorOp where
  /-- `()`: function taking no arguments. -/
  | function
  /-- `&`. -/
  | lvalueRef
  /-- `&&`. -/
  | rvalueRef
  deriving DecidableEq, Repr

/-- [expr.reflect]/3: the operand of `^^` after taking the longest possible
sequence of tokens that could syntactically form a reflect-expression. -/
inductive ReflectOperand where
  /-- A type-id: a type-name followed by declarator operators, forming a
  valid type. -/
  | typeId (base : String) (ops : List DeclaratorOp)
  /-- A simple-template-id `base<arg>`: a type-id denoting the specialization. -/
  | templateId (base : String) (arg : String)
  /-- A single type-name: a reflection-name, whose representation is
  determined by lookup ([expr.reflect]/4). -/
  | reflectionName (name : String)
  /-- The tokens taken cannot form a type: a reference is followed by another
  declarator operator. -/
  | invalidTypeId (base : String) (ops : List DeclaratorOp)
  /-- The tokens cannot begin a type-id or a reflection-name. -/
  | noOperand
  deriving DecidableEq, Repr

/-- [expr.reflect]/3: a declarator operator token. -/
def Token.declaratorOp : Token → Option DeclaratorOp
  | .amp => some .lvalueRef
  | .ampamp => some .rvalueRef
  | .lparen => some .function
  | _ => none

/-- Whether a sequence of declarator operators can be part of a type
([dcl.decl]): after a reference operator no further declarator operator may
follow (there are no references to references, to arrays of references or
pointers to references). -/
def DeclaratorOp.seqValid : List DeclaratorOp → Bool
  | [] => true
  | .lvalueRef :: ops => ops.isEmpty
  | .rvalueRef :: ops => ops.isEmpty
  | .function :: ops => (DeclaratorOp.seqValid ops)

/-- [expr.reflect]/3: the declarator operators of a type-id and the tokens
left after them: operators are taken as long as they could syntactically
continue the type-id; a `(` must be closed by the matching `)`. -/
def typeIdOps : List Token → List DeclaratorOp × List Token
  | .lparen :: .rparen :: rest => let (ops, r) := typeIdOps rest; (.function :: ops, r)
  | t :: rest =>
      match t.declaratorOp with
      | some op => let (ops, r) := typeIdOps rest; (op :: ops, r)
      | none => ([], t :: rest)
  | [] => ([], [])

/-- [expr.reflect]/3: the operand of `^^`: the longest possible sequence of
tokens that could syntactically form a reflect-expression, and the tokens
left after it. -/
def reflectOperand : List Token → ReflectOperand × List Token
  | .typeName base :: .lt :: .constExpr arg :: .gt :: rest =>
      let (ops, r) := typeIdOps rest
      if (DeclaratorOp.seqValid ops) then
        (if ops.isEmpty then .templateId base arg else .typeId base ops, r)
      else (.invalidTypeId base ops, r)
  | .typeName base :: rest =>
      let (ops, r) := typeIdOps rest
      if ops.isEmpty then (.reflectionName base, rest)
      else (if (DeclaratorOp.seqValid ops) then .typeId base ops else .invalidTypeId base ops, r)
  | ts => (.noOperand, ts)

/-- The type `int`, which the type-names of the example's type-ids denote. -/
def intType : QualType := .unqual (.fundamental .int)

/-- [expr.reflect]/5: the type denoted by a type-id of the example
(`int` followed by the declarator operators). -/
def DeclaratorOps.apply (ops : List DeclaratorOp) : QualType :=
  ops.foldr (fun op ty =>
    match op with
    | .function => .mk {} (.function ty [] false {} none false)
    | .lvalueRef => .mk {} (.reference .lvalue ty)
    | .rvalueRef => .mk {} (.reference .rvalue ty)) intType

theorem DeclaratorOps.apply_function : DeclaratorOps.apply [.function]
    = .mk {} (.function intType [] false {} none false) := rfl

theorem DeclaratorOps.apply_rvalueRef : DeclaratorOps.apply [.rvalueRef]
    = .mk {} (.reference .rvalue intType) := rfl

theorem DeclaratorOps.apply_lvalueRef : DeclaratorOps.apply [.lvalueRef]
    = .mk {} (.reference .lvalue intType) := rfl

/-- [expr.reflect]/5: a reflect-expression whose operand is a type-id
represents the type denoted by the type-id; other operands are represented
as determined by [expr.reflect]/4 and /6. -/
def ReflectOperand.representation : ReflectOperand → Option TypeIdReflection
  | .typeId _ ops => some (.type (DeclaratorOps.apply ops))
  | .templateId base arg => some (.type (.mk {} (.class_ ⟨(base ++ arg).length⟩)))
  | _ => none

/-- [expr.reflect]/3: an operand token (a literal, an id-expression, a
type-name or `(`) cannot directly follow a prvalue. -/
def Token.isOperandToken : Token → Bool
  | .typeName _ | .constExpr _ | .ident _ | .lparen => true
  | _ => false

/-- [expr.reflect]/3: whether a reflect-expression with the given operand,
followed by the tokens `rest`, is well-formed. The operand must form a type or
a reflection-name; an unparenthesized reflect-expression representing a
template shall not be followed by `<`; and an operand token cannot directly
follow the resulting prvalue. -/
def reflectExprWellFormed (representsTemplate : Bool) (parenthesized : Bool)
    (operand : ReflectOperand) (rest : List Token) : Bool :=
  (match operand with
  | .typeId _ _ | .templateId _ _ | .reflectionName _ => true
  | .invalidTypeId _ _ | .noOperand => false) &&
  (!representsTemplate || parenthesized || !(rest.head?.map (· == .lt) |>.getD false)) &&
  (parenthesized || !(rest.head?.map (·.isOperandToken) |>.getD false))

/-! ### Checks for the example -/

def tokInt : Token := .typeName "int"
def tokX : Token := .typeName "X"
def tokTrue : Token := .constExpr "true"
def tokXv : Token := .ident "xv"

/-- `std::meta::is_type(^^int())`: `^^` applies to the type-id `int()`. -/
theorem example_int_function :
    reflectOperand [tokInt, .lparen, .rparen] = (.typeId "int" [.function], []) := by
  rfl

/-- ... which is well-formed and represents the function type `int()`. -/
theorem example_int_function_wf :
    reflectExprWellFormed false false (ReflectOperand.typeId "int" [.function]) [] = true := by
  decide

theorem example_int_function_represents :
    (ReflectOperand.typeId "int" [.function]).representation
      = some (TypeIdReflection.type (.mk {} (.function intType [] false {} none false))) := rfl

/-- `r == ^^int && true`: `^^` applies to the type-id `int&&`. -/
theorem example_int_rvalue :
    reflectOperand [tokInt, .ampamp, tokTrue] = (.typeId "int" [.rvalueRef], [tokTrue]) := by
  rfl

/-- `r == ^^int && true` is an error: the prvalue `^^int&&` is directly
followed by the operand `true`. -/
theorem example_int_rvalue_error :
    reflectExprWellFormed false false (.typeId "int" [.rvalueRef]) [tokTrue] = false := by
  decide

/-- `r == ^^int & true`: `^^` applies to the type-id `int&`. -/
theorem example_int_lvalue :
    reflectOperand [tokInt, .amp, tokTrue] = (.typeId "int" [.lvalueRef], [tokTrue]) := by
  rfl

/-- `r == ^^int & true` is an error. -/
theorem example_int_lvalue_error :
    reflectExprWellFormed false false (.typeId "int" [.lvalueRef]) [tokTrue] = false := by
  decide

/-- `r == (^^int) && true` is OK: the reflect-expression `^^int` is
parenthesized, so `&&` is the logical operator. -/
theorem example_int_parenthesized :
    reflectOperand [tokInt] = (.reflectionName "int", []) := rfl

theorem example_int_parenthesized_wf :
    reflectExprWellFormed false true (.reflectionName "int") [.ampamp, tokTrue] = true := by
  decide

/-- `r == ^^int &&&& true`: the tokens `int &&&&` are taken as the type-id
and do not form a valid type. -/
theorem example_int_rvalue_rvalue :
    reflectOperand [tokInt, .ampamp, .ampamp, tokTrue]
      = (.invalidTypeId "int" [.rvalueRef, .rvalueRef], [tokTrue]) := by
  rfl

theorem example_int_rvalue_rvalue_error :
    reflectExprWellFormed false false (.invalidTypeId "int" [.rvalueRef, .rvalueRef]) [tokTrue]
      = false := by decide

/-- `^^X < xv`: only `X` is taken (a template-name is a reflection-name), and
`<` follows. -/
theorem example_X : reflectOperand [tokX, .lt, tokXv] = (.reflectionName "X", [.lt, tokXv]) := rfl

/-- `^^X < xv` is an error: an unparenthesized reflect-expression representing
a template is followed by `<`. -/
theorem example_X_error :
    reflectExprWellFormed true false (.reflectionName "X") [.lt, tokXv] = false := by decide

/-- `(^^X) < xv` is OK: the reflect-expression is parenthesized. -/
theorem example_X_parenthesized :
    reflectExprWellFormed true true (.reflectionName "X") [.lt, tokXv] = true := by decide

/-- `^^X<true> < xv`: the tokens `X<true>` form a simple-template-id, so `^^`
applies to the class template specialization `X<true>` and `<` is the
operator. -/
theorem example_X_true :
    reflectOperand [tokX, .lt, tokTrue, .gt, .lt, tokXv]
      = (.templateId "X" "true", [.lt, tokXv]) := by
  rfl

theorem example_X_true_wf :
    reflectExprWellFormed false false (ReflectOperand.templateId "X" "true") [.lt, tokXv] = true := by
  decide

/-- [expr.reflect]/3: a type-id whose declarator operators contain a
reference that is not last is not a valid type; hence `^^int&&* p` style
operands are ill-formed too. -/
theorem DeclaratorOps.ref_not_last_invalid (op : DeclaratorOp) (ops : List DeclaratorOp) :
    DeclaratorOp.seqValid (DeclaratorOp.rvalueRef :: op :: ops) = false
      ∧ DeclaratorOp.seqValid (DeclaratorOp.lvalueRef :: op :: ops) = false := by
  cases op <;> exact ⟨rfl, rfl⟩

/-- [expr.reflect]/3: appending a reference operator yields a valid sequence
exactly when no reference occurs earlier. -/
theorem DeclaratorOp.seqValid_append_rvalueRef (ops : List DeclaratorOp) :
    DeclaratorOp.seqValid (ops ++ [DeclaratorOp.rvalueRef])
      = !ops.any (fun op => op == .lvalueRef || op == .rvalueRef) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | function =>
      show DeclaratorOp.seqValid (ops ++ [DeclaratorOp.rvalueRef]) = _
      rw [ih, List.any_cons]
      simp
    | lvalueRef => simp [DeclaratorOp.seqValid, List.any_cons]
    | rvalueRef => simp [DeclaratorOp.seqValid, List.any_cons]

end CppStd.Expressions.Part04
