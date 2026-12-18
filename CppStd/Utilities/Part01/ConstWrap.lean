import CppStd.Utilities.Part01.Basic

/-!
# [const.wrap.class] Class template `constant_wrapper`
-/

namespace CppStd.Utilities.Part01

/-! ## The operators of *cw-operators* and `constant_wrapper` (synopsis) -/

/-- [const.wrap.class] synopsis: the unary operator function templates of
the exposition-only class *cw-operators*, including the increment and
decrement "pseudo-mutators". Each takes one *constexpr-param* `T` and
returns `constant_wrapper<(op T::value)>{}`. -/
inductive CwUnary where
  | plus | minus | compl | not | addressOf | deref
  | preInc | postInc | preDec | postDec
  deriving Repr, DecidableEq

/-- [const.wrap.class] synopsis: the binary operator function templates of
*cw-operators* (binary operators, comparisons, `,`, `->*`, compound
assignment pseudo-mutators) and the member `operator=` of
`constant_wrapper`. Each takes two *constexpr-param*s `L`, `R` and returns
`constant_wrapper<(L::value op R::value)>{}`. -/
inductive CwBinary where
  | add | sub | mul | div | mod
  | shl | shr | bitAnd | bitOr | bitXor
  | logAnd | logOr
  | spaceship | lt | le | eq | ne | gt | ge
  | comma | arrowStar
  | addAssign | subAssign | mulAssign | divAssign | modAssign
  | andAssign | orAssign | xorAssign | shlAssign | shrAssign
  | assign
  deriving Repr, DecidableEq

/-- [const.wrap.class] synopsis: how an operator is declared. -/
inductive CwForm where
  /-- `friend` function template of *cw-operators* (found by ADL). -/
  | friend
  /-- Member template of *cw-operators* with an explicit object parameter
  `this T`. -/
  | explicitObject
  /-- `const` member template of `constant_wrapper` itself. -/
  | wrapperMember
  deriving Repr, DecidableEq

/-- [const.wrap.class] synopsis: one row per operator declaration. -/
structure CwOperatorDecl where
  token : String
  arity : Nat
  form : CwForm
  /-- `= delete` (only `operator,`). -/
  deleted : Bool := false
  /-- Carries the *requires-clause*
  `!is_constructible_v<bool, decltype(L::value)> ||
   !is_constructible_v<bool, decltype(R::value)>` (only `&&` and `||`). -/
  requiresNotBothBool : Bool := false
  /-- All non-deleted operators are `constexpr` and `noexcept`. -/
  noexcept : Bool := true
  deriving Repr, DecidableEq

/-- [const.wrap.class] synopsis: declaration data of a unary operator. -/
def CwUnary.decl : CwUnary → CwOperatorDecl
  | .plus => { token := "+", arity := 1, form := .friend }
  | .minus => { token := "-", arity := 1, form := .friend }
  | .compl => { token := "~", arity := 1, form := .friend }
  | .not => { token := "!", arity := 1, form := .friend }
  | .addressOf => { token := "&", arity := 1, form := .friend }
  | .deref => { token := "*", arity := 1, form := .friend }
  | .preInc => { token := "++", arity := 1, form := .explicitObject }
  | .postInc => { token := "++(int)", arity := 1, form := .explicitObject }
  | .preDec => { token := "--", arity := 1, form := .explicitObject }
  | .postDec => { token := "--(int)", arity := 1, form := .explicitObject }

/-- [const.wrap.class] synopsis: declaration data of a binary operator. -/
def CwBinary.decl : CwBinary → CwOperatorDecl
  | .add => { token := "+", arity := 2, form := .friend }
  | .sub => { token := "-", arity := 2, form := .friend }
  | .mul => { token := "*", arity := 2, form := .friend }
  | .div => { token := "/", arity := 2, form := .friend }
  | .mod => { token := "%", arity := 2, form := .friend }
  | .shl => { token := "<<", arity := 2, form := .friend }
  | .shr => { token := ">>", arity := 2, form := .friend }
  | .bitAnd => { token := "&", arity := 2, form := .friend }
  | .bitOr => { token := "|", arity := 2, form := .friend }
  | .bitXor => { token := "^", arity := 2, form := .friend }
  | .logAnd => { token := "&&", arity := 2, form := .friend, requiresNotBothBool := true }
  | .logOr => { token := "||", arity := 2, form := .friend, requiresNotBothBool := true }
  | .spaceship => { token := "<=>", arity := 2, form := .friend }
  | .lt => { token := "<", arity := 2, form := .friend }
  | .le => { token := "<=", arity := 2, form := .friend }
  | .eq => { token := "==", arity := 2, form := .friend }
  | .ne => { token := "!=", arity := 2, form := .friend }
  | .gt => { token := ">", arity := 2, form := .friend }
  | .ge => { token := ">=", arity := 2, form := .friend }
  | .comma => { token := ",", arity := 2, form := .friend, deleted := true, noexcept := false }
  | .arrowStar => { token := "->*", arity := 2, form := .friend }
  | .addAssign => { token := "+=", arity := 2, form := .explicitObject }
  | .subAssign => { token := "-=", arity := 2, form := .explicitObject }
  | .mulAssign => { token := "*=", arity := 2, form := .explicitObject }
  | .divAssign => { token := "/=", arity := 2, form := .explicitObject }
  | .modAssign => { token := "%=", arity := 2, form := .explicitObject }
  | .andAssign => { token := "&=", arity := 2, form := .explicitObject }
  | .orAssign => { token := "|=", arity := 2, form := .explicitObject }
  | .xorAssign => { token := "^=", arity := 2, form := .explicitObject }
  | .shlAssign => { token := "<<=", arity := 2, form := .explicitObject }
  | .shrAssign => { token := ">>=", arity := 2, form := .explicitObject }
  | .assign => { token := "=", arity := 2, form := .wrapperMember }

/-- [const.wrap.class] synopsis: all unary operators, in declaration
order. -/
def CwUnary.all : List CwUnary :=
  [.plus, .minus, .compl, .not, .addressOf, .deref, .preInc, .postInc, .preDec, .postDec]

/-- [const.wrap.class] synopsis: all binary operators. -/
def CwBinary.all : List CwBinary :=
  [.add, .sub, .mul, .div, .mod, .shl, .shr, .bitAnd, .bitOr, .bitXor, .logAnd, .logOr,
   .spaceship, .lt, .le, .eq, .ne, .gt, .ge, .comma, .arrowStar,
   .addAssign, .subAssign, .mulAssign, .divAssign, .modAssign,
   .andAssign, .orAssign, .xorAssign, .shlAssign, .shrAssign, .assign]

/-- [const.wrap.class] synopsis: the operator declarations of
*cw-operators* (41) followed by `constant_wrapper::operator=`. -/
def cwOperatorDecls : List CwOperatorDecl :=
  CwUnary.all.map (·.decl) ++ CwBinary.all.map (·.decl)

/-- [const.wrap.class] synopsis: `CwUnary.all` lists every unary operator. -/
theorem CwUnary.mem_all (op : CwUnary) : op ∈ CwUnary.all := by cases op <;> decide
/-- [const.wrap.class] synopsis: `CwBinary.all` lists every binary operator. -/
theorem CwBinary.mem_all (op : CwBinary) : op ∈ CwBinary.all := by cases op <;> decide

#guard cwOperatorDecls.length = 42
#guard (cwOperatorDecls.filter (·.form == .friend)).length = 27
#guard (cwOperatorDecls.filter (·.form == .explicitObject)).length = 14
#guard (cwOperatorDecls.filter (·.form == .wrapperMember)).map (·.token) = ["="]
#guard (cwOperatorDecls.filter (·.deleted)).map (·.token) = [","]
#guard (cwOperatorDecls.filter (·.requiresNotBothBool)).map (·.token) = ["&&", "||"]
#guard cwOperatorDecls.all fun d => d.noexcept != d.deleted

/-! ## Constant evaluation, a parameter -/

/-- The language facilities `constant_wrapper` is specified in terms of,
owned by [temp.param], [temp.arg.nontype], [expr.const] and [expr]: a type
`V` of values usable as constant template arguments (values of structural
types), with the constant evaluation of each operator expression. `none`
means that the expression is not valid or is not a constant expression
whose value is a valid template argument, so that
`constant_wrapper<(...)>` is not a valid type. -/
structure ConstEval (V : Type) where
  /-- `decltype(X)` for a template argument `X`. -/
  decltype : V → QualType
  /-- `is_constructible_v<bool, decltype(X)>`. -/
  boolConstructible : V → Bool
  /-- `(op X)` (for the pseudo-mutators, `(++X)` etc.). -/
  unary : CwUnary → V → Option V
  /-- `(X op Y)`. -/
  binary : CwBinary → V → V → Option V

/-- An operand of an expression involving `constant_wrapper`s, described by
its value and by how the value is available. -/
inductive Operand (V : Type) where
  /-- An object whose type `T` models *constexpr-param* ([utility.syn]:
  `requires { typename constant_wrapper<T::value>; }`), with
  `T::value` being `v`. Every `constant_wrapper<v>` is such a type. -/
  | wrapper (v : V)
  /-- A constant expression of the value type itself, with value `v`. -/
  | constant (v : V)
  /-- An expression that is not a constant expression, e.g. naming a
  function parameter of the value type; `v` is its run-time value. -/
  | runtime (v : V)
  deriving Repr, DecidableEq

namespace Operand
variable {V : Type}

/-- [utility.syn] *constexpr-param*. -/
def constexprParam : Operand V → Bool
  | .wrapper _ => true
  | _ => false

/-- [const.wrap.class] synopsis: `static constexpr decltype(auto) value =
(X);` and `constexpr operator decltype(value)() const noexcept { return
value; }`: the value of the operand after (if it is a wrapper) the implicit
conversion. -/
def value : Operand V → V
  | .wrapper v | .constant v | .runtime v => v

/-- [const.wrap.class]/1: whether the operand's value is usable in a
constant expression. For a wrapper this holds regardless of context, since
the value is part of the type. -/
def isConstant : Operand V → Bool
  | .runtime _ => false
  | _ => true

/-- A non-wrapper result with the given constness. -/
def plain (c : Bool) (v : V) : Operand V := if c then .constant v else .runtime v

/-- [const.wrap.class]/1: constness of a non-wrapper result. -/
theorem isConstant_plain (c : Bool) (v : V) : (plain c v).isConstant = c := by
  cases c <;> rfl

/-- [const.wrap.class] synopsis: value of a non-wrapper result. -/
theorem value_plain (c : Bool) (v : V) : (plain c v).value = v := by
  cases c <;> rfl

end Operand

/-- [const.wrap.class] synopsis: `template<auto X, class T = decltype(X)>
struct constant_wrapper`, with members `value` (= `X`), `type`
(= `constant_wrapper`) and `value_type` (= `decltype(X)`). -/
structure ConstantWrapper (V : Type) where
  X : V
  T : QualType

namespace ConstantWrapper
variable {V : Type} (E : ConstEval V)

/-- [const.wrap.class] synopsis: `using value_type = decltype(X);`. -/
def valueType (w : ConstantWrapper V) : QualType := E.decltype w.X

/-- [const.wrap.class] synopsis: the specialization named by
`constant_wrapper<X>` (default second argument), e.g. via `std::cw<X>`. -/
def ofValue (x : V) : ConstantWrapper V := ⟨x, E.decltype x⟩

/-- [const.wrap.class]/2: if a specialization of `constant_wrapper` is
instantiated with a type `T` such that `is_same_v<T, value_type>` is
`false`, the program is ill-formed. -/
def WellFormed (w : ConstantWrapper V) : Prop := w.T = w.valueType E

/-- [const.wrap.class]/2 as a conformance verdict. -/
def instantiate (w : ConstantWrapper V) [Decidable (w.WellFormed E)] : Conformance :=
  if w.WellFormed E then .wellFormed else .illFormed

/-- [const.wrap.class]/2: the specialization named with the default
argument is always well-formed. -/
theorem ofValue_wellFormed (x : V) : (ofValue E x).WellFormed E := rfl

end ConstantWrapper

/-! ## Operator specifications -/

section
variable {V : Type} (E : ConstEval V)

/-- [const.wrap.class] synopsis, unary operators and `++`/`--`
pseudo-mutators: `template<constexpr-param T> constexpr auto operator@(T)
noexcept -> constant_wrapper<(@T::value)> { return {}; }`. The template is
a candidate only for a *constexpr-param* operand for which the return type
is valid; the result is the wrapper of the computed constant. -/
def cwUnary (op : CwUnary) (t : Operand V) : Option (ConstantWrapper V) :=
  if t.constexprParam then (E.unary op t.value).map (ConstantWrapper.ofValue E) else none

/-- [const.wrap.class] synopsis: whether the binary operator template is
viable for operands `L`, `R`: both model *constexpr-param* and, for `&&`
and `||`, the *requires-clause* holds. -/
def cwBinaryViable (op : CwBinary) (l r : Operand V) : Bool :=
  l.constexprParam && r.constexprParam &&
    (!op.decl.requiresNotBothBool ||
      (!E.boolConstructible l.value || !E.boolConstructible r.value))

/-- [const.wrap.class] synopsis, binary operators, comparisons, `->*`,
compound-assignment pseudo-mutators and `operator=`:
`constexpr auto operator@(L, R) noexcept ->
constant_wrapper<(L::value @ R::value)> { return {}; }`. `operator,` is
deleted and so yields no result. -/
def cwBinary (op : CwBinary) (l r : Operand V) : Option (ConstantWrapper V) :=
  if cwBinaryViable E op l r && !op.decl.deleted then
    (E.binary op l.value r.value).map (ConstantWrapper.ofValue E)
  else none

/-- [const.wrap.class] synopsis with [dcl.fct.def.delete]: conformance of
using operator `op` on two *constexpr-param* operands: `operator,` is
deleted, so the program is ill-formed. -/
def cwBinaryConformance (op : CwBinary) (l r : Operand V) : Option Conformance :=
  if !cwBinaryViable E op l r then none
  else if op.decl.deleted then some .illFormed
  else (E.binary op l.value r.value).map fun _ => .wellFormed

/-- [const.wrap.class]/2: every result of an operator is a well-formed
specialization. -/
theorem cwUnary_wellFormed {op : CwUnary} {t : Operand V} {w : ConstantWrapper V}
    (h : cwUnary E op t = some w) : w.WellFormed E := by
  unfold cwUnary at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, _, rfl⟩ := h
    rfl
  · cases h

/-- [const.wrap.class]/2: every result of an operator is a well-formed
specialization. -/
theorem cwBinary_wellFormed {op : CwBinary} {l r : Operand V} {w : ConstantWrapper V}
    (h : cwBinary E op l r = some w) : w.WellFormed E := by
  unfold cwBinary at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, _, rfl⟩ := h
    rfl
  · cases h

/-- [const.wrap.class] synopsis: `operator,` on two *constexpr-param*
operands always makes the program ill-formed. -/
theorem cw_comma_illFormed (l r : Operand V)
    (hl : l.constexprParam = true) (hr : r.constexprParam = true) :
    cwBinaryConformance E .comma l r = some .illFormed := by
  simp [cwBinaryConformance, cwBinaryViable, hl, hr, CwBinary.decl]

/-! ## Expressions comprised of `constant_wrapper`s ([const.wrap.class]/1) -/

/-- Expressions built from operands with the operators of
[const.wrap.class]. -/
inductive CwExpr (V : Type) where
  | operand (o : Operand V)
  | un (op : CwUnary) (e : CwExpr V)
  | bin (op : CwBinary) (l r : CwExpr V)

/-- Result of a unary operator expression: the *cw-operators* template if
it is a candidate, otherwise the built-in (or the value type's own) operator
applied to the converted operand ([over.match.oper]), which is a constant
expression iff the operand is. -/
def evalUnary (op : CwUnary) (t : Operand V) : Option (Operand V) :=
  match cwUnary E op t with
  | some w => some (.wrapper w.X)
  | none => (E.unary op t.value).map (Operand.plain t.isConstant)

/-- Result of a binary operator expression; as `evalUnary`. A use of the
deleted `operator,` has no result. -/
def evalBinary (op : CwBinary) (l r : Operand V) : Option (Operand V) :=
  if cwBinaryViable E op l r then
    if op.decl.deleted then none
    else (E.binary op l.value r.value).map .wrapper
  else (E.binary op l.value r.value).map (Operand.plain (l.isConstant && r.isConstant))

/-- Evaluation of an expression: its value and how it is available. -/
def CwExpr.eval : CwExpr V → Option (Operand V)
  | .operand o => some o
  | .un op e => e.eval.bind (evalUnary E op)
  | .bin op l r => l.eval.bind fun a => r.eval.bind fun b => evalBinary E op a b

/-- All operands of the expression are usable in constant expressions
(e.g. are `constant_wrapper`s). -/
def CwExpr.allConstant : CwExpr V → Bool
  | .operand o => o.isConstant
  | .un _ e => e.allConstant
  | .bin _ l r => l.allConstant && r.allConstant

/-- [const.wrap.class]/1: a unary operator applied to a constant operand yields a constant. -/
theorem evalUnary_isConstant {op : CwUnary} {t r : Operand V}
    (h : evalUnary E op t = some r) (ht : t.isConstant = true) : r.isConstant = true := by
  unfold evalUnary at h
  split at h
  · cases h; rfl
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, _, rfl⟩ := h
    rw [Operand.isConstant_plain, ht]

/-- [const.wrap.class]/1: a binary operator applied to constant operands yields a constant. -/
theorem evalBinary_isConstant {op : CwBinary} {a b r : Operand V}
    (h : evalBinary E op a b = some r) (ha : a.isConstant = true) (hb : b.isConstant = true) :
    r.isConstant = true := by
  unfold evalBinary at h
  split at h
  · split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨v, _, rfl⟩ := h
      rfl
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, _, rfl⟩ := h
    rw [Operand.isConstant_plain, ha, hb]; rfl

/-- [const.wrap.class]/1: the evaluation of an expression comprised
entirely of `constant_wrapper`s (more generally, of operands usable in
constant expressions) is a constant expression, regardless of the context
in which it appears. -/
theorem CwExpr.eval_isConstant (e : CwExpr V) (h : e.allConstant = true) :
    ∀ r, e.eval E = some r → r.isConstant = true := by
  induction e with
  | operand o => intro r hr; cases hr; exact h
  | un op e ih =>
    intro r hr
    simp only [CwExpr.eval, Option.bind_eq_some_iff] at hr
    obtain ⟨a, ha, hr⟩ := hr
    exact evalUnary_isConstant E hr (ih h a ha)
  | bin op l r ihl ihr =>
    intro x hx
    simp only [CwExpr.allConstant, Bool.and_eq_true] at h
    simp only [CwExpr.eval, Option.bind_eq_some_iff] at hx
    obtain ⟨a, ha, b, hb, hx⟩ := hx
    exact evalBinary_isConstant E hx (ihl h.1 a ha) (ihr h.2 b hb)

/-- [const.wrap.class]/1: an operator applied to wrappers through the
*cw-operators* template yields a wrapper again, i.e. the value stays in the
type. -/
theorem evalBinary_wrapper {op : CwBinary} {a b : V} {r : Operand V}
    (h : evalBinary E op (.wrapper a) (.wrapper b) = some r)
    (hv : cwBinaryViable E op (.wrapper a) (.wrapper b) = true) :
    r.constexprParam = true := by
  unfold evalBinary at h
  simp only [hv, ↓reduceIte] at h
  split at h
  · cases h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, _, rfl⟩ := h
    rfl

/-! ## `operator()` and `operator[]` ([const.wrap.class]/4–11) -/

/-- [const.wrap.class]/4–11: the facilities used by `operator()` and
`operator[]`, owned by [func.require] (*INVOKE*), [expr.sub] and
[expr.const]. `R` is the type of results of non-constant evaluation. -/
structure CwCallEnv (V R : Type) where
  /-- The value of *INVOKE*`(value, Args::value...)` resp.
  `value[Args::value...]` when it is a constant expression usable as a
  template argument (so that `constant_wrapper<...>` is a valid type). -/
  const : V → List V → Option V
  /-- *INVOKE*`(value, std::forward<Args>(args)...)` resp.
  `value[std::forward<Args>(args)...]`: `none` if not a valid expression,
  otherwise its result and whether the expression is non-throwing
  (`noexcept(expr)`). -/
  direct : V → List V → Option (R × Bool)

/-- [const.wrap.class]/4, /8: the two forms *call-expr* / *subscr-expr* can
take. -/
inductive CwCallExpr (V R : Type) where
  /-- `constant_wrapper<INVOKE(value, remove_cvref_t<Args>::value...)>{}`
  resp. `constant_wrapper<value[remove_cvref_t<Args>::value...]>{}`. -/
  | wrapped (w : ConstantWrapper V)
  /-- `INVOKE(value, std::forward<Args>(args)...)` resp.
  `value[std::forward<Args>(args)...]`, when valid. -/
  | direct (result : R) (nothrow : Bool)

variable {R : Type}

/-- All of `remove_cvref_t<Args>...` satisfy *constexpr-param*: their
`value`s. -/
def allConstexprParams (args : List (Operand V)) : Option (List V) :=
  if args.all (·.constexprParam) then some (args.map (·.value)) else none

/-- [const.wrap.class]/4 (*call-expr*), /8 (*subscr-expr*): the wrapped form
if all types in `remove_cvref_t<Args>...` satisfy *constexpr-param* and the
`constant_wrapper` specialization is a valid type, otherwise the direct
form. `none` when the chosen form is not a valid expression. -/
def cwCallExpr (C : CwCallEnv V R) (value : V) (args : List (Operand V)) :
    Option (CwCallExpr V R) :=
  match (allConstexprParams args).bind (C.const value) with
  | some v => some (.wrapped (ConstantWrapper.ofValue E v))
  | none => (C.direct value (args.map (·.value))).map fun (r, n) => .direct r n

/-- [const.wrap.class]/5–7 and /9–11: `template<class... Args> static
constexpr decltype(auto) operator()(Args&&... args) noexcept(see below);`
(and `operator[]`). *Constraints*: the expression is valid. *Remarks*: the
exception specification is `noexcept(expr)`; value-initializing a
`constant_wrapper` does not throw. -/
def cwCallSpec (C : CwCallEnv V R) (value : V) (args : List (Operand V)) : TemplateSpec where
  constraints := (cwCallExpr E C value args).isSome
  noexcept :=
    match cwCallExpr E C value args with
    | some (.wrapped _) => true
    | some (.direct _ n) => n
    | none => false

/-- [const.wrap.class]/6, /10 *Effects*: equivalent to `return expr;`. The
result is defined exactly when the *Constraints* are satisfied. -/
def cwCall (C : CwCallEnv V R) (value : V) (args : List (Operand V)) :
    Option (CwCallExpr V R) := cwCallExpr E C value args

/-- [const.wrap.class]/5–6, /9–10: the call has a result exactly when the *Constraints* hold. -/
theorem cwCall_isSome_iff (C : CwCallEnv V R) (value : V) (args : List (Operand V)) :
    (cwCall E C value args).isSome = (cwCallSpec E C value args).constraints := rfl

/-- [const.wrap.class]/4, /8: with at least one argument that is not a
*constexpr-param*, the direct form is used. -/
theorem cwCallExpr_direct (C : CwCallEnv V R) (value : V) (args : List (Operand V))
    (h : args.all (·.constexprParam) = false) :
    cwCallExpr E C value args =
      (C.direct value (args.map (·.value))).map fun (r, n) => .direct r n := by
  simp [cwCallExpr, allConstexprParams, h]

/-- [const.wrap.class]/4, /8: with all arguments *constexpr-param*s and a
valid constant result, the result is a `constant_wrapper` and the call is
non-throwing. -/
theorem cwCallSpec_wrapped (C : CwCallEnv V R) (value : V) (args : List (Operand V)) (v : V)
    (h : args.all (·.constexprParam) = true) (hc : C.const value (args.map (·.value)) = some v) :
    cwCallExpr E C value args = some (.wrapped (ConstantWrapper.ofValue E v)) ∧
    (cwCallSpec E C value args).noexcept = true ∧
    (cwCallSpec E C value args).constraints = true := by
  have h1 : cwCallExpr E C value args = some (.wrapped (ConstantWrapper.ofValue E v)) := by
    simp [cwCallExpr, allConstexprParams, h, hc]
  refine ⟨h1, ?_, ?_⟩ <;> simp [cwCallSpec, h1]

end

/-! ## A concrete instance and the example of [const.wrap.class]/3 -/

/-- Constants of type `int` and `bool`, for the checks below. -/
inductive IntConst where
  | int (n : Int)
  | bool (b : Bool)
  deriving Repr, DecidableEq

/-- Constant evaluation for `int` and `bool` values: arithmetic and
comparisons of `int`s, logical operators on `bool`s; division by zero is not
a constant expression ([expr.const]); mutating operators are invalid on the
`const` object `value`; `&x` and `*x` are not modelled. -/
def intConstEval : ConstEval IntConst where
  decltype
    | .int _ => .mk {} (.fundamental .int)
    | .bool _ => .mk {} (.fundamental .bool)
  boolConstructible := fun _ => true
  unary
    | .plus, .int n => some (.int n)
    | .minus, .int n => some (.int (-n))
    | .not, .bool b => some (.bool !b)
    | .not, .int n => some (.bool (n == 0))
    | _, _ => none
  binary
    | .add, .int a, .int b => some (.int (a + b))
    | .sub, .int a, .int b => some (.int (a - b))
    | .mul, .int a, .int b => some (.int (a * b))
    | .div, .int a, .int b => if b = 0 then none else some (.int (a.tdiv b))
    | .mod, .int a, .int b => if b = 0 then none else some (.int (a.tmod b))
    | .lt, .int a, .int b => some (.bool (a < b))
    | .le, .int a, .int b => some (.bool (a ≤ b))
    | .gt, .int a, .int b => some (.bool (a > b))
    | .ge, .int a, .int b => some (.bool (a ≥ b))
    | .eq, .int a, .int b => some (.bool (a == b))
    | .ne, .int a, .int b => some (.bool (a != b))
    | .eq, .bool a, .bool b => some (.bool (a == b))
    | .ne, .bool a, .bool b => some (.bool (a != b))
    | .logAnd, .bool a, .bool b => some (.bool (a && b))
    | .logOr, .bool a, .bool b => some (.bool (a || b))
    | _, _, _ => none

/-- `std::cw<n>`. -/
private def cw (n : Int) : CwExpr IntConst := .operand (.wrapper (.int n))

/-- A function parameter of type `int` holding `n`. -/
private def param (n : Int) : CwExpr IntConst := .operand (.runtime (.int n))

/-- [const.wrap.class]/3 (example): `initial_phase(q1, q2)` returns
`q1 + q2`; `middle_phase(tbd)` returns `tbd`. -/
private def initialPhase (q1 q2 : CwExpr IntConst) : CwExpr IntConst := .bin .add q1 q2

/-- [const.wrap.class]/3 (example): `final_phase(gathered, available)`
contains `if constexpr (gathered == available)`, which is well-formed only
if the condition is a constant expression ([stmt.if]). -/
private def finalPhase (gathered available : Operand IntConst) : Conformance :=
  match evalBinary intConstEval .eq gathered available with
  | some r => if r.isConstant then .wellFormed else .illFormed
  | none => .illFormed

/-- [const.wrap.class]/3: `initial_phase(std::cw<42>, std::cw<13>)` is a
`constant_wrapper` with value 55. -/
example : (initialPhase (cw 42) (cw 13)).eval intConstEval = some (.wrapper (.int 55)) := by
  decide

/-- [const.wrap.class]/3: `static_assert(gathered_quantity == 55);` holds:
the wrapper converts to its value and the comparison is a constant
expression. -/
example : evalBinary intConstEval .eq (.wrapper (.int 55)) (.constant (.int 55))
    = some (.constant (.bool true)) := by decide

/-- [const.wrap.class]/3: `final_phase(gathered_quantity, all_available)`
with `constant_wrapper` arguments is well-formed. -/
example : finalPhase (.wrapper (.int 55)) (.wrapper (.int 55)) = .wellFormed := by decide

/-- [const.wrap.class]/3: with plain `int`s, inside `final_phase` the
parameters are not constant expressions: "error: `gathered == available` is
not a constant expression". -/
example : (initialPhase (param 42) (param 13)).eval intConstEval = some (.runtime (.int 55)) := by
  decide
example : finalPhase (.runtime (.int 55)) (.runtime (.int 55)) = .illFormed := by decide

#guard (cwBinary intConstEval .div (.wrapper (.int 1)) (.wrapper (.int 0))).isNone
#guard (cwBinary intConstEval .addAssign (.wrapper (.int 1)) (.wrapper (.int 1))).isNone
#guard cwBinaryConformance intConstEval .comma (.wrapper (.int 1)) (.wrapper (.int 2))
  = some .illFormed
#guard !cwBinaryViable intConstEval .logAnd (.wrapper (.bool true)) (.wrapper (.bool false))
#guard evalBinary intConstEval .logAnd (.wrapper (.bool true)) (.wrapper (.bool false))
  = some (.constant (.bool false))
#guard (cwUnary intConstEval .minus (.wrapper (.int 3))).map (·.X) = some (.int (-3))
#guard (cwUnary intConstEval .preInc (.wrapper (.int 3))).isNone
#guard (cwUnary intConstEval .minus (.constant (.int 3))).isNone

/-- A call environment in which `value(args...)` adds its `int` arguments
to `value` (as for a wrapped constexpr callable), non-throwing when called
directly. -/
private def sumCallEnv : CwCallEnv IntConst Int where
  const v args := (args.foldlM (fun acc a =>
    match acc, a with
    | .int x, .int y => some (IntConst.int (x + y))
    | _, _ => none) v)
  direct v args :=
    match v with
    | .int x => some (args.foldl (fun acc a => match a with | .int y => acc + y | _ => acc) x,
        true)
    | _ => none

#guard (cwCallSpec intConstEval sumCallEnv (.int 1) [.wrapper (.int 2), .wrapper (.int 3)])
  = { constraints := true, noexcept := true }
#guard (match cwCall intConstEval sumCallEnv (.int 1) [.wrapper (.int 2), .wrapper (.int 3)] with
  | some (.wrapped w) => w.X == .int 6 | _ => false)
#guard (match cwCall intConstEval sumCallEnv (.int 1) [.wrapper (.int 2), .runtime (.int 3)] with
  | some (.direct r true) => r == 6 | _ => false)
#guard (cwCallSpec intConstEval sumCallEnv (.bool true) [.runtime (.int 3)]).select = none

end CppStd.Utilities.Part01
