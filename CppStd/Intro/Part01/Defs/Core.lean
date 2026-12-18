import CppStd.Core
import CppStd.Intro.Part01.Defs.Behavior

/-!
# Core-language terms of [intro.defs]

access, argument, block, parameter, constant evaluation, well-formedness and
the small expression model used to give those terms content.
-/

namespace CppStd.Intro.Part01

/-! ## Comma-separated lists bounded by brackets -/

/-- A preprocessing token ([lex.pptoken]), minimally: its spelling. -/
structure PToken where
  spelling : String
  deriving Repr, DecidableEq, Inhabited

/-- `sepBy sep ps`: concatenation of `ps` with `sep` between consecutive
parts. -/
def sepBy (sep : List α) : List (List α) → List α
  | [] => []
  | [p] => p
  | p :: q :: ps => p ++ sep ++ sepBy sep (q :: ps)

theorem sepBy_cons (sep : List α) (p : List α) (q : List α) (ps : List (List α)) :
    sepBy sep (p :: q :: ps) = p ++ sep ++ sepBy sep (q :: ps) := rfl

/-- Whether `s` is an opening bracket of one of the pairs `br`. -/
def isOpenBr (br : List (String × String)) (s : String) : Bool := br.any (·.1 == s)
/-- Whether `s` is a closing bracket of one of the pairs `br`. -/
def isCloseBr (br : List (String × String)) (s : String) : Bool := br.any (·.2 == s)

def splitGo (br : List (String × String)) : Nat → List PToken → List PToken → List (List PToken)
  | _, acc, [] => [acc.reverse]
  | depth, acc, t :: ts =>
    if depth = 0 ∧ t.spelling = "," then acc.reverse :: splitGo br 0 [] ts
    else if isOpenBr br t.spelling = true then splitGo br (depth + 1) (t :: acc) ts
    else if isCloseBr br t.spelling = true then splitGo br (depth - 1) (t :: acc) ts
    else splitGo br depth (t :: acc) ts

/-- The comma-separated list bounded by the brackets `br`, ignoring the
bracket tokens themselves. -/
def splitTopLevel (br : List (String × String)) (ts : List PToken) : List (List PToken) :=
  splitGo br 0 [] ts

theorem splitGo_ne_nil (br : List (String × String)) (depth : Nat) (acc : List PToken)
    (ts : List PToken) : splitGo br depth acc ts ≠ [] := by
  induction ts generalizing acc depth with
  | nil => simp [splitGo]
  | cons t ts ih => simp only [splitGo]; split <;> (try split) <;> (try split) <;> simp [ih]

theorem sepBy_cons_ne_nil (sep : List α) (p : List α) (l : List (List α)) (h : l ≠ []) :
    sepBy sep (p :: l) = p ++ sep ++ sepBy sep l := by
  cases l with
  | nil => exact absurd rfl h
  | cons q qs => rfl

/-- Round trip: joining the comma-separated parts of a token sequence with
commas reproduces the sequence, whatever the bracket depth and the tokens
already accumulated. -/
theorem sepBy_splitGo (br : List (String × String)) (depth : Nat) (acc : List PToken)
    (ts : List PToken) :
    sepBy [{ spelling := "," }] (splitGo br depth acc ts) = acc.reverse ++ ts := by
  induction ts generalizing acc depth with
  | nil => simp [splitGo, sepBy]
  | cons t ts ih =>
    rw [splitGo]
    by_cases h : depth = 0 ∧ t.spelling = ","
    · have ht : t.spelling = "," := h.2
      rw [if_pos h, sepBy_cons_ne_nil _ _ _ (splitGo_ne_nil br 0 [] ts), ih 0 []]
      cases t with
      | mk sp => subst ht; simp only [List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append]
    · rw [if_neg h]
      by_cases ho : isOpenBr br t.spelling = true
      · rw [if_pos ho, ih (depth + 1) (t :: acc), List.reverse_cons, List.append_assoc]
        simp only [List.singleton_append]
      · rw [if_neg ho]
        by_cases hc : isCloseBr br t.spelling = true
        · rw [if_pos hc, ih (depth - 1) (t :: acc), List.reverse_cons, List.append_assoc]
          simp only [List.singleton_append]
        · rw [if_neg hc, ih depth (t :: acc), List.reverse_cons, List.append_assoc]
          simp only [List.singleton_append]

/-- Round trip for the comma-separated list bounded by brackets: the parts of
the split, joined again with commas, reproduce the sequence. -/
theorem sepBy_splitTopLevel (br : List (String × String)) (ts : List PToken) :
    sepBy [{ spelling := "," }] (splitTopLevel br ts) = ts := by
  unfold splitTopLevel
  rw [sepBy_splitGo br 0 [] ts, List.reverse_nil, List.nil_append]
/-- Bracket pairs of a parenthesized list. -/
def parenBrackets : List (String × String) := [("(", ")"), ("[", "]"), ("{", "}")]

/-- Bracket pairs of a template argument list ([defns.argument.templ]). -/
def angleBrackets : List (String × String) := [("<", ">"), ("(", ")"), ("[", "]")]

#guard (splitTopLevel parenBrackets
  [{ spelling := "a" }, { spelling := "," }, { spelling := "f" }, { spelling := "(" },
    { spelling := "b" }, { spelling := "," }, { spelling := "c" }, { spelling := ")" }]).map
    (·.map (·.spelling)) == [["a"], ["f", "(", "b", ",", "c", ")"]]
#guard (splitTopLevel angleBrackets [{ spelling := "int" }, { spelling := "," },
  { spelling := "X" }, { spelling := "<" }, { spelling := "long" }, { spelling := "," },
  { spelling := "short" }, { spelling := ">" }]).map (·.map (·.spelling)) ==
  [["int"], ["X", "<", "long", ",", "short", ">"]]
#guard (splitTopLevel parenBrackets []).map (·.map (·.spelling)) == [[]]
#guard sepBy [{ spelling := "," }] (splitTopLevel parenBrackets
  [{ spelling := "a" }, { spelling := "(" }, { spelling := "," }, { spelling := ")" }]) =
  [{ spelling := "a" }, { spelling := "(" }, { spelling := "," }, { spelling := ")" }]

/-! ## A minimal model of expressions -/

/-- A minimal expression model for the terms of [intro.defs] that speak about
expressions: literals, variables, addition, calls, `throw` and lvalue-to-rvalue
use of a variable. Owned in full by [expr]. -/
inductive AExpr where
  /-- Integer literal. -/
  | lit (n : Int)
  /-- Use of a variable. -/
  | var (name : String)
  /-- `a + b`. -/
  | add (a b : AExpr)
  /-- Function call `f(a)`. -/
  | call (f : String) (a : AExpr)
  /-- `throw a`. -/
  | throwE (a : AExpr)
  deriving Repr, DecidableEq, Inhabited

/-- Kind of a function, as far as constant evaluation is concerned. -/
inductive FunctionKind where
  /-- A `constexpr` function whose body is a constant expression. -/
  | constexprFn
  /-- A library function that is not a core constant expression when called. -/
  | nonConstantLibrary
  /-- An ordinary run-time function. -/
  | runtime
  deriving Repr, DecidableEq, Inhabited

/-- The function declarations a program consists of, for the model. -/
structure FunctionDecls where
  kind : String → FunctionKind
  /-- Value returned by a `constexpr` function for a given argument. -/
  body : String → Int → Option Int
  /-- Functions whose body is a constant expression for every argument. -/
  totalBody : String → Bool
  /-- A function with a total constant body returns a value for every
  argument. -/
  body_total : ∀ f, totalBody f → ∀ x, body f x ≠ none

instance : Inhabited FunctionDecls :=
  ⟨{ kind := fun _ => .runtime, body := fun _ _ => some 0, totalBody := fun _ => true,
     body_total := fun f _ x h => by simp [FunctionDecls.body] at h }⟩

/-- Constant evaluation of an expression ([expr.const.core], modelled):
`some v` if the expression is a core constant expression with value `v`. A
subexpression that is not constant makes the whole expression non-constant. -/
def evalConst (F : FunctionDecls) : AExpr → Option Int
  | .lit n => some n
  | .var _ => none
  | .add a b => match evalConst F a with
    | none => none
    | some x => match evalConst F b with
      | none => none
      | some y => some (x + y)
  | .call f a => match evalConst F a with
    | none => none
    | some x => match F.kind f with
      | .constexprFn => F.body f x
      | _ => none
  | .throwE _ => none

/-- The subexpressions of an expression, including itself. -/
def AExpr.subexprs : AExpr → List AExpr
  | e@(.lit _) => [e]
  | e@(.var _) => [e]
  | e@(.add a b) => e :: a.subexprs ++ b.subexprs
  | e@(.call _ a) => e :: a.subexprs
  | e@(.throwE a) => e :: a.subexprs

theorem mem_subexprs_self (e : AExpr) : e ∈ e.subexprs := by
  cases e <;> simp [AExpr.subexprs]

theorem mem_subexprs_add (a b s : AExpr) :
    s ∈ (AExpr.add a b).subexprs ↔ s = AExpr.add a b ∨ s ∈ a.subexprs ∨ s ∈ b.subexprs := by
  simp [AExpr.subexprs]

theorem mem_subexprs_call (f : String) (a s : AExpr) :
    s ∈ (AExpr.call f a).subexprs ↔ s = AExpr.call f a ∨ s ∈ a.subexprs := by
  simp [AExpr.subexprs]

/-- If an expression is a core constant expression, so is each of its
subexpressions. -/
theorem evalConst_ne_none_of_mem_subexprs {F : FunctionDecls} {e : AExpr}
    (h : evalConst F e ≠ none) {s : AExpr} (hs : s ∈ e.subexprs) :
    evalConst F s ≠ none := by
  induction e with
  | lit _ => rcases List.mem_singleton.1 hs with rfl; exact h
  | var _ => rcases List.mem_singleton.1 hs with rfl; exact h
  | add a b ih_a ih_b =>
    rcases (mem_subexprs_add _ _ _).1 hs with rfl | hs | hs
    · exact h
    · rw [evalConst] at h
      cases h' : evalConst F a with
      | none => rw [h'] at h; simp at h
      | some x => rw [h'] at h; exact ih_a (by rw [h']; simp) hs
    · rw [evalConst] at h
      cases h' : evalConst F a with
      | none => rw [h'] at h; simp at h
      | some x =>
        rw [h'] at h
        cases h'' : evalConst F b with
        | none => rw [h''] at h; simp at h
        | some y => rw [h''] at h; exact ih_b (by rw [h'']; simp) hs
  | call f a ih =>
    rcases (mem_subexprs_call _ _ _).1 hs with rfl | hs
    · exact h
    rw [evalConst] at h
    cases h' : evalConst F a with
    | none => rw [h'] at h; simp at h
    | some x =>
      rw [h'] at h
      cases hk : F.kind f with
      | constexprFn =>
        rw [hk] at h
        exact ih (by rw [h']; simp) hs
      | nonConstantLibrary => rw [hk] at h; simp at h
      | runtime => rw [hk] at h; simp at h
  | throwE _ _ =>
    rcases List.mem_cons.1 hs with rfl | hs
    · exact absurd h (by simp [evalConst])
    · rw [evalConst] at h; simp at h

theorem evalConst_ne_none_iff_exists {F : FunctionDecls} {e : AExpr} :
    evalConst F e ≠ none ↔ ∃ w, evalConst F e = some w := by
  cases h : evalConst F e with
  | none => simp [h]
  | some w => simp [h]

/-- Whether the top-level operation of an expression is admissible in a core
constant expression: a variable or a `throw` is not; a call must be to a
`constexpr` function with a constant body. -/
def AExpr.admissible (F : FunctionDecls) : AExpr → Bool
  | .var _ => false
  | .throwE _ => false
  | .call f _ => F.kind f == .constexprFn && F.totalBody f
  | _ => true

/-- Conversely, if every proper subexpression is constant and the top-level
operation is admissible, the expression is a core constant expression. -/
theorem evalConst_ne_none_of_all {F : FunctionDecls} {e : AExpr}
    (h : ∀ s ∈ e.subexprs, s ≠ e → evalConst F s ≠ none)
    (hk : e.admissible F = true) : evalConst F e ≠ none := by
  have sub : ∀ s, s ∈ e.subexprs → s ≠ e → evalConst F s ≠ none :=
    fun s hs hne => h s hs hne
  cases e with
  | lit _ => simp [evalConst]
  | var _ => simp [AExpr.admissible] at hk
  | throwE _ => simp [AExpr.admissible] at hk
  | add a b =>
    obtain ⟨x, hx⟩ := evalConst_ne_none_iff_exists.1
      (sub a ((mem_subexprs_add _ _ _).2 (Or.inr (Or.inl (mem_subexprs_self a)))) (by intro he; cases he))
    obtain ⟨y, hy⟩ := evalConst_ne_none_iff_exists.1
      (sub b ((mem_subexprs_add _ _ _).2 (Or.inr (Or.inr (mem_subexprs_self b)))) (by intro he; cases he))
    intro hne
    rw [evalConst, hx, hy] at hne
    simp at hne
  | call f a =>
    obtain ⟨x, hx⟩ := evalConst_ne_none_iff_exists.1
      (sub a ((mem_subexprs_call _ _ _).2 (Or.inr (mem_subexprs_self a))) (by intro he; cases he))
    intro hne
    simp only [AExpr.admissible, Bool.and_eq_true, beq_iff_eq] at hk
    rw [evalConst, hx, hk.1] at hne
    exact F.body_total f hk.2 x hne

/-! ## [defns.access] access -/

/-- A glvalue of the model: its type and value category (lvalue or xvalue). -/
structure Glvalue where
  /-- Type of the expression. -/
  type : QualType
  /-- Value category; an lvalue or an xvalue. -/
  category : ValueCategory
  isGlvalue : category.isGlvalue = true

/-- [defns.access] *access* (execution-time action): read or modify the value
of an object. -/
inductive Access where
  /-- Read the value of the object designated by the glvalue. -/
  | read (g : Glvalue)
  /-- Modify the value of the object designated by the glvalue. -/
  | modify (g : Glvalue)

/-- The glvalue used to perform the access. -/
def Access.glvalue : Access → Glvalue
  | .read g => g
  | .modify g => g

/-- The glvalue designated by an access is a glvalue. -/
theorem Access.glvalue_isGlvalue (a : Access) : a.glvalue.category.isGlvalue = true :=
  a.glvalue.isGlvalue

/-- [defns.access] Note: only glvalues of scalar type can be used to access
objects. Reads of scalar objects are described in [conv.lval] and
modifications in [expr.assign], [expr.post.incr], [expr.pre.incr]. -/
def Access.isAccessVia (a : Access) : Prop := a.glvalue.type.ty.isScalar = true

/-- An access performed with a glvalue of non-scalar type does not access an
object through that glvalue. -/
theorem not_isAccessVia_of_not_scalar {a : Access} (h : a.glvalue.type.ty.isScalar = false) :
    ¬ a.isAccessVia := by
  simp only [Access.isAccessVia]
  rw [h]
  exact fun hv => absurd hv (by decide)

/-- A glvalue of class type cannot be used to access an object: attempts to
read or modify an object of class type invoke a constructor or assignment
operator, and such invocations do not themselves constitute accesses. -/
theorem not_isAccessVia_of_class_type (id : Nat) :
    ¬ (Access.read ⟨.unqual (.class_ ⟨id⟩), .lvalue, by decide⟩).isAccessVia ∧
      ¬ (Access.modify ⟨.unqual (.class_ ⟨id⟩), .lvalue, by decide⟩).isAccessVia := by
  constructor <;> simp only [Access.isAccessVia, Access.glvalue, CppType.isScalar,
    CppType.isArithmetic, CppType.isEnum, CppType.isPointer, CppType.isMemberPointer,
    CppType.isNullptrT, QualType.ty, QualType.unqual, Bool.or_false, Bool.or_true,
    Bool.false_eq_true, false_and, and_false, false_or] <;> decide

/-- An access through a glvalue of scalar type is an access of an object. -/
theorem isAccessVia_of_scalar_type :
    (Access.read ⟨.unqual (.fundamental .int), .lvalue, by decide⟩).isAccessVia := by
  simp only [Access.isAccessVia, Access.glvalue, CppType.isScalar, CppType.isArithmetic,
    QualType.ty, QualType.unqual, Fundamental.isArithmetic, Fundamental.isIntegral,
    Fundamental.isStandardSigned, Bool.or_true]
  rfl

/-! ## [defns.argument] argument -/

/-- An argument of a function call: an expression or a braced-init-list
([defns.argument]). -/
inductive Argument where
  /-- An expression. -/
  | expression (e : AExpr)
  /-- A braced-init-list, whose elements are arguments. -/
  | bracedInitList (args : List Argument)
  deriving Repr, Inhabited

/-- A function call expression of the model. -/
structure CallExpr where
  /-- Called function. -/
  fn : String
  /-- The tokens between the parentheses. -/
  betweenParens : List PToken

/-- [defns.argument] *argument* (function call expression): expression or
braced-init-list in the comma-separated list bounded by the parentheses. The
list is computed by splitting the tokens between the parentheses at top-level
commas; a part beginning with `{` is a braced-init-list. -/
def CallExpr.arguments (c : CallExpr) : List (List PToken) :=
  splitTopLevel parenBrackets c.betweenParens

/-- Whether a comma-separated part is a braced-init-list. -/
def isBracedInitList (part : List PToken) : Bool :=
  match part with
  | { spelling := "{" } :: _ => true
  | _ => false

#guard (CallExpr.arguments { fn := "f", betweenParens := [{ spelling := "1" }, { spelling := "," },
  { spelling := "{" }, { spelling := "2" }, { spelling := "," }, { spelling := "3" },
  { spelling := "}" }] }).map (·.map (·.spelling)) == [["1"], ["{", "2", ",", "3", "}"]]
#guard (CallExpr.arguments { fn := "f", betweenParens := [] }).map (·.map (·.spelling)) == [[]]
#guard isBracedInitList [{ spelling := "{" }] && !isBracedInitList [{ spelling := "x" }]

/-- The parts of the argument list re-joined are the tokens between the
parentheses: every argument is in the comma-separated list bounded by the
parentheses. -/
theorem CallExpr.arguments_join (c : CallExpr) :
    sepBy [{ spelling := "," }] (c.arguments) = c.betweenParens := sepBy_splitTopLevel _ _

/-- [defns.argument.macro] *argument* (function-like macro): sequence of
preprocessing tokens in the comma-separated list bounded by the parentheses. -/
structure MacroCall where
  /-- Identifier: the macro name, followed by the parentheses. -/
  name : String
  /-- Preprocessing tokens between the parentheses. -/
  betweenParens : List PToken

/-- The macro arguments: each is a sequence of preprocessing tokens. -/
def MacroCall.arguments (m : MacroCall) : List (List PToken) :=
  splitTopLevel parenBrackets m.betweenParens

#guard (MacroCall.arguments { name := "M", betweenParens := [{ spelling := "a" }, { spelling := "," },
  { spelling := "(" }, { spelling := "b" }, { spelling := "," }, { spelling := "c" },
  { spelling := ")" }] }).map (·.map (·.spelling)) == [["a"], ["(", "b", ",", "c", ")"]]

/-- [defns.argument.throw] *argument* (throw expression): the operand of
`throw`. -/
def throwOperand : AExpr → Option AExpr
  | .throwE a => some a
  | _ => none

/-- The argument of `throw a` is `a`. -/
theorem throwOperand_eq (a : AExpr) : throwOperand (.throwE a) = some a := rfl

/-- [defns.argument.templ] *argument* (template instantiation): a
constant-expression, type-id, or id-expression in the comma-separated list
bounded by the angle brackets. -/
inductive TemplateArgument where
  /-- A constant-expression. -/
  | constantExpression (e : AExpr)
  /-- A type-id. -/
  | typeId (t : QualType)
  /-- An id-expression. -/
  | idExpression (name : String)
  deriving Inhabited

/-- A template-id of the model: the name and the tokens between the angle
brackets. -/
structure TemplateId where
  name : String
  /-- Preprocessing tokens between `<` and `>`. -/
  betweenAngles : List PToken

/-- The comma-separated list bounded by the angle brackets. -/
def TemplateId.argumentTokens (t : TemplateId) : List (List PToken) :=
  splitTopLevel angleBrackets t.betweenAngles

/-! ## [defns.parameter] parameter -/

/-- The kind of a parameter, by the construct that declares it. -/
inductive ParameterKind where
  /-- Declared as part of a function declaration or definition. -/
  | function
  /-- Declared in the catch clause of an exception handler. -/
  | catchClause
  /-- An identifier in the comma-separated list bounded by the parentheses
  immediately following a macro name. -/
  | macro
  /-- A member of a template-parameter-list. -/
  | template
  deriving Repr, DecidableEq, Inhabited

/-- A parameter of the model. -/
structure Parameter where
  /-- Identifier of the parameter. -/
  name : String
  kind : ParameterKind
  /-- Whether the parameter is a reference; otherwise it is an object. -/
  isReference : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [defns.parameter] *parameter* (function or catch clause): object or
reference declared as part of a function declaration or definition or in the
catch clause of an exception handler that acquires a value on entry to the
function or handler. -/
structure FunctionOrHandler where
  parameters : List Parameter
  /-- The value each object parameter acquires on entry; references are bound
  instead. -/
  valueOnEntry : Parameter → Option Int
  deriving Inhabited

/-- `p` is a parameter of `f` that acquires a value on entry. -/
def FunctionOrHandler.isParameterOf (f : FunctionOrHandler) (p : Parameter) : Prop :=
  p ∈ f.parameters ∧ (p.kind = .function ∨ p.kind = .catchClause) ∧
    (p.isReference = true ∨ f.valueOnEntry p ≠ none)

/-- A parameter declared in a function or catch clause that acquires a value
on entry satisfies the definition. -/
theorem isParameterOf_of_mem {f : FunctionOrHandler} {p : Parameter}
    (h : p ∈ f.parameters) (hk : p.kind = .function ∨ p.kind = .catchClause)
    (hv : p.isReference = true ∨ f.valueOnEntry p ≠ none) : f.isParameterOf p :=
  ⟨h, hk, hv⟩

/-- [defns.parameter.macro] *parameter* (function-like macro): identifier from
the comma-separated list bounded by the parentheses immediately following the
macro name. -/
def MacroCall.parameters (m : MacroCall) : List String :=
  m.arguments.flatMap fun part => match part with
    | [{ spelling := s }] => [s]
    | _ => []

#guard (MacroCall.parameters { name := "M", betweenParens := [{ spelling := "a" }, { spelling := "," },
  { spelling := "b" }] }) == ["a", "b"]

/-- [defns.parameter.templ] *parameter* (template): member of a
template-parameter-list. -/
structure TemplateParameterList where
  members : List Parameter
  /-- Every member is a template parameter. -/
  allTemplate : ∀ p ∈ members, p.kind = .template

def TemplateParameterList.isParameterOf (l : TemplateParameterList) (p : Parameter) : Prop :=
  p ∈ l.members

/-! ## [defns.block] block -/

/-- A condition a thread of execution can wait for. -/
structure Condition where
  id : Nat
  deriving Repr, DecidableEq, Inhabited

/-- State of a thread of execution. -/
inductive ThreadState where
  /-- Executing, or ready to be executed by the implementation. -/
  | running
  /-- Waiting for a condition to be satisfied. -/
  | blocked (c : Condition)
  | finished
  deriving Repr, DecidableEq, Inhabited

/-- A thread of execution of the model: its state and the conditions it can
satisfy when running. -/
structure Thread where
  state : ThreadState
  /-- Conditions whose satisfaction the thread can bring about. -/
  canSatisfy : Condition → Bool
  deriving Inhabited

/-- [defns.block] *block* (execution): wait for some condition (other than for
the implementation to execute the execution steps of the thread of execution)
to be satisfied before continuing execution past the blocking operation. A
thread that is merely not being executed by the implementation is not
blocked. -/
def Thread.blockedOn (t : Thread) (c : Condition) : Prop := t.state = .blocked c

/-- A thread is blocked when it is blocked on some condition. -/
def Thread.isBlocked (t : Thread) : Prop := ∃ c, t.blockedOn c

theorem isBlocked_iff (t : Thread) : t.isBlocked ↔ ∃ c, t.state = .blocked c := Iff.rfl

/-- A running or finished thread is not blocked: waiting for the
implementation to schedule the thread is not blocking. -/
theorem not_isBlocked_of_running {t : Thread} (h : t.state = .running) : ¬ t.isBlocked := by
  rintro ⟨c, hc⟩; simp only [Thread.blockedOn] at hc; rw [h] at hc; exact ThreadState.noConfusion hc

/-- [defns.unblock] *unblock*: satisfy a condition that one or more blocked
threads of execution are waiting for. -/
def unblockOne (c : Condition) (t : Thread) : Thread :=
  if t.state == .blocked c then { t with state := .running } else t

/-- The blocked threads are resumed. -/
def unblock (c : Condition) (threads : List Thread) : List Thread :=
  threads.map (unblockOne c)

/-- After unblocking, no thread is blocked on the condition. -/
theorem unblockOne_not_blockedOn (c : Condition) (t : Thread) :
    ¬ (unblockOne c t).blockedOn c := by
  unfold unblockOne
  split
  · exact fun hb => ThreadState.noConfusion hb
  · next h =>
    intro hb
    simp only [Thread.blockedOn] at hb
    rw [hb] at h
    simp at h

theorem not_blockedOn_after_unblock (c : Condition) (threads : List Thread)
    (t' : Thread) (h : t' ∈ unblock c threads) : ¬ t'.blockedOn c := by
  rcases List.mem_map.1 h with ⟨t, _, ht⟩
  subst ht
  exact unblockOne_not_blockedOn c t

/-- [defns.deadlock] *deadlock*: situation wherein one or more threads are
unable to continue execution because each is blocked waiting for one or more of
the others to satisfy some condition. -/
def deadlock (threads : List Thread) : Prop :=
  threads ≠ [] ∧ ∀ t ∈ threads, ∃ c, t.blockedOn c ∧
    (∃ u ∈ threads, u ≠ t ∧ u.canSatisfy c = true) ∧
    (∀ u, u.canSatisfy c = true → u ∈ threads)

/-- A single thread cannot deadlock: it would have to wait for another thread
among the deadlocked ones. -/
theorem not_deadlock_singleton (t : Thread) : ¬ deadlock [t] := by
  rintro ⟨-, h⟩
  rcases h t (List.mem_singleton.2 rfl) with ⟨c, -, ⟨u, hu, hne, -⟩, -⟩
  rw [List.mem_singleton] at hu
  exact hne hu

/-- A deadlocked list consists of blocked threads only. -/
theorem isBlocked_of_mem_deadlock {threads : List Thread} (hd : deadlock threads)
    {t : Thread} (h : t ∈ threads) : t.isBlocked := by
  rcases hd.2 t h with ⟨c, hc, -⟩; exact ⟨c, hc⟩

/-- Resume a thread blocked on any condition: it becomes running. -/
def resumeAll (t : Thread) : Thread :=
  match t.state with
  | .blocked _ => { t with state := .running }
  | _ => t

theorem resumeAll_not_blockedOn (t : Thread) (c : Condition) :
    ¬ (resumeAll t).blockedOn c := by
  rcases t with ⟨st, cs⟩
  cases st <;> simp [resumeAll, Thread.blockedOn]

/-- After unblocking every condition any thread waits for, no thread is
blocked, hence the threads are not deadlocked. -/
theorem not_deadlock_after_unblock (threads : List Thread) :
    ¬ deadlock (threads.map resumeAll) := by
  rintro ⟨hne, h⟩
  cases threads with
  | nil => simp at hne
  | cons t ts =>
    rcases h (resumeAll t) (List.mem_map_of_mem List.mem_cons_self) with ⟨c, hc, -⟩
    exact resumeAll_not_blockedOn t c hc

/-! ## [defns.c.lib] C standard library -/

/-- An entity of a library. -/
structure LibraryEntity where
  name : String
  deriving Repr, DecidableEq, Inhabited

/-- An entity of the C standard library (ISO/IEC 9899, Clause 7) and its
place in the \Cpp standard library. -/
structure CLibraryEntity where
  entity : LibraryEntity
  /-- The corresponding \Cpp standard library entity, if any. -/
  cppEquivalent : Option LibraryEntity
  /-- Qualification in the \Cpp library: the label of the subclause that
  changes the C description, if any. -/
  qualification : Option String
  deriving Repr, DecidableEq, Inhabited

/-- [defns.c.lib] *C standard library*: the library described in ISO C,
Clause 7. -/
structure CStandardLibrary where
  entities : List CLibraryEntity
  deriving Inhabited

/-- The \Cpp standard library as a set of entities. -/
structure CppStandardLibrary where
  entities : List LibraryEntity
  deriving Inhabited

/-- [defns.c.lib] Note: with the qualifications noted in [support] through
[exec] and in [diff.library], the C standard library is a subset of the \Cpp
standard library. -/
def CStandardLibrary.isSubsetOf (c : CStandardLibrary) (cpp : CppStandardLibrary) : Prop :=
  ∀ e ∈ c.entities, e.cppEquivalent.isSome ∧ ∀ e' ∈ e.cppEquivalent, e' ∈ cpp.entities

/-- Every C library entity that has a \Cpp equivalent listed is in the \Cpp
library (the qualification does not affect membership). -/
theorem mem_cpp_of_isSubsetOf {c : CStandardLibrary} {cpp : CppStandardLibrary}
    (h : c.isSubsetOf cpp) {e : CLibraryEntity} (he : e ∈ c.entities) {e' : LibraryEntity}
    (he' : e.cppEquivalent = some e') : e' ∈ cpp.entities := by
  have := h e he
  rw [he'] at this
  simpa using this.2

/-! ## [defns.well.formed], [defns.ill.formed] -/

/-- A program of the model, with the results of checking it against the
syntactic and semantic rules of this document. -/
structure Program where
  /-- The program violates no syntactic rule of [lex] through [cpp]. -/
  syntacticallyValid : Bool
  /-- The program violates no semantic rule. -/
  semanticallyValid : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [defns.well.formed] *well-formed program*: \Cpp program constructed
according to the syntax and semantic rules. -/
def Program.isWellFormed (p : Program) : Prop :=
  p.syntacticallyValid = true ∧ p.semanticallyValid = true

/-- [defns.ill.formed] *ill-formed program*: program that is not well-formed. -/
def Program.isIllFormed (p : Program) : Prop := ¬ p.isWellFormed

theorem isIllFormed_iff_not_isWellFormed (p : Program) :
    p.isIllFormed ↔ ¬ p.isWellFormed := Iff.rfl

/-- A program is well-formed or ill-formed, exclusively. -/
theorem isWellFormed_or_isIllFormed (p : Program) :
    p.isWellFormed ∨ p.isIllFormed := by
  by_cases h : p.isWellFormed
  · exact Or.inl h
  · exact Or.inr h

/-- An ill-formed program violates a syntactic or a semantic rule. -/
theorem isIllFormed_iff (p : Program) : p.isIllFormed ↔
    p.syntacticallyValid = false ∨ p.semanticallyValid = false := by
  simp only [Program.isIllFormed, Program.isWellFormed, not_and]
  cases p.syntacticallyValid <;> cases p.semanticallyValid <;> simp

/-- Translation-time status of a program in the shared vocabulary: a
well-formed program translates without error, an ill-formed program is
ill-formed (whether a diagnostic is required depends on the rule). -/
def Program.conformance (p : Program) : Conformance :=
  if p.syntacticallyValid && p.semanticallyValid then .wellFormed else .illFormed

theorem conformance_eq (p : Program) (h : p.isWellFormed) : p.conformance = .wellFormed := by
  simp only [Program.conformance, Program.isWellFormed] at h ⊢
  rw [h.1, h.2]
  rfl

theorem conformance_illFormed (p : Program) (h : p.isIllFormed) :
    p.conformance = .illFormed := by
  simp only [Program.conformance, Program.isIllFormed, Program.isWellFormed] at h ⊢
  cases hsy : p.syntacticallyValid with
  | true =>
    cases hse : p.semanticallyValid with
    | true => rw [hsy, hse] at h; exact absurd (h ⟨rfl, rfl⟩) (by decide)
    | false => simp only [hsy, hse, Bool.true_and, Bool.false_eq_true, if_false, if_true]
  | false => simp only [hsy, Bool.false_and, Bool.false_eq_true, if_false, if_true]

/-! ## [defns.const.eval], [defns.const.subexpr] -/

/-- An evaluation of an expression, as part of evaluating an enclosing
expression, possibly as a core constant expression. -/
structure Evaluation where
  /-- The expression being evaluated. -/
  subject : AExpr
  /-- The enclosing expression. -/
  enclosing : AExpr
  /-- Whether the enclosing expression is being evaluated as a core constant
  expression ([expr.const.core]). -/
  constantContext : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [defns.const.eval] *constant evaluation*: evaluation that is performed as
part of evaluating an expression as a core constant expression. -/
def Evaluation.isConstantEvaluation (ev : Evaluation) : Prop :=
  ev.constantContext = true ∧ ev.subject ∈ ev.enclosing.subexprs

/-- The constant evaluations that are part of evaluating `e` as a core constant
expression: the evaluations of its subexpressions. -/
def constantSubevaluations (e : AExpr) : List Evaluation :=
  e.subexprs.map fun s => { subject := s, enclosing := e, constantContext := true }

theorem mem_constantSubevaluations {e s : AExpr} :
    { subject := s, enclosing := e, constantContext := true } ∈ constantSubevaluations e ↔
      s ∈ e.subexprs := by
  simp [constantSubevaluations]

/-- Every constant subevaluation is a constant evaluation. -/
theorem isConstantEvaluation_of_mem {e : AExpr} {ev : Evaluation}
    (h : ev ∈ constantSubevaluations e) : ev.isConstantEvaluation := by
  rcases List.mem_map.1 h with ⟨s, hs, rfl⟩
  exact ⟨rfl, hs⟩

/-- [defns.const.subexpr] *constant subexpression*: expression whose evaluation
as subexpression of conditional-expression `CE` would not prevent `CE` from
being a core constant expression: the expression evaluates as a core constant
expression itself. -/
def AExpr.isConstantSubexpressionOf (e : AExpr) (F : FunctionDecls) (ce : AExpr) : Prop :=
  e ∈ ce.subexprs ∧ evalConst F e ≠ none

/-- A core constant expression consists entirely of constant subexpressions. -/
theorem isConstantSubexpressionOf_of_evalConst {F : FunctionDecls} {ce : AExpr}
    (h : evalConst F ce ≠ none) {e : AExpr} (he : e ∈ ce.subexprs) :
    e.isConstantSubexpressionOf F ce :=
  ⟨he, evalConst_ne_none_of_mem_subexprs h he⟩

/-- Conversely, if every proper subexpression is a constant subexpression and
the top-level operation is admissible, the expression is a constant
subexpression of itself. -/
theorem isConstantSubexpressionOf_of_all {F : FunctionDecls} {ce : AExpr}
    (h : ∀ e ∈ ce.subexprs, e ≠ ce → e.isConstantSubexpressionOf F ce)
    (hk : ce.admissible F = true) : ce.isConstantSubexpressionOf F ce :=
  ⟨mem_subexprs_self ce, evalConst_ne_none_of_all (fun s hs hne => (h s hs hne).2) hk⟩

/-! ## [defns.nonconst.libcall] non-constant library call -/

/-- [defns.nonconst.libcall] *non-constant library call*: invocation of a
library function that, as part of evaluating any expression `E`, prevents `E`
from being a core constant expression. -/
def isNonConstantLibraryCall (F : FunctionDecls) (f : String) : Prop :=
  F.kind f = .nonConstantLibrary ∧
    ∀ (e a : AExpr), .call f a ∈ e.subexprs → evalConst F e = none

/-- A function declared as a non-constant library function gives rise to
non-constant library calls only. -/
theorem isNonConstantLibraryCall_of_kind {F : FunctionDecls} {f : String}
    (h : F.kind f = .nonConstantLibrary) : isNonConstantLibraryCall F f := by
  refine ⟨h, ?_⟩
  intro e a hsub
  rcases Classical.em (∃ v, evalConst F e = some v) with ⟨v, hv⟩ | hv
  · have := evalConst_ne_none_of_mem_subexprs (by rw [hv]; simp) hsub
    rw [evalConst, h] at this
    split at this <;> simp at this
  · cases he : evalConst F e with
    | none => rfl
    | some v => exact absurd ⟨v, he⟩ hv

end CppStd.Intro.Part01
