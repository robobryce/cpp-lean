/-
Formalization of [temp.concept] (Concept definitions).
-/
import CppStd.Templates.Part02.Alias

namespace CppStd.Templates.Part02

/-- [temp.concept]/1: a concept is a template that defines constraints on its template
arguments: `concept-name = constraint-expression ;` (grammar rule
`CppStd.Grammar.rule_templates_24`). -/
structure Concept where
  /-- The `concept-name` (an `identifier`, rule `rule_templates_25`). -/
  name : String
  /-- The `template-head`: the template parameters, the first being the prototype
  parameter. -/
  head : TemplateHead
  /-- The `constraint-expression`. -/
  expr : Constraint
  /-- The optional `attribute-specifier-seq` appertaining to the concept. -/
  attributes : List String
  deriving DecidableEq, Inhabited

/-- `template<typename T> concept C = requires(T x) { { x == x } -> convertible_to<bool>; };` -/
def conceptEq : Concept :=
  ⟨"C", ⟨[.type_ none false false], none⟩, .atom "convertible_to" "decltype(x == x)", []⟩

/-- [temp.concept]/2: a `concept-definition` declares a concept; its `identifier`
becomes a `concept-name` referring to that concept within its scope. -/
def Concept.declares (c : Concept) (_scope : Scope) (name : String) : Bool :=
  c.name = name

/-- Whether a parameter carries a `type-constraint`. -/
def TemplateParam.hasTypeConstraint (p : TemplateParam) : Bool := p.typeConstraint.isSome

/-- `template<typename T> requires C<T> T f1(T x);` constrains `f1` with a
`requires-clause` naming `C`. -/
def f1 : FunctionTemplate :=
  { name := "f1", head := ⟨[.type_ none false false], some (.call "C" [.param 0])⟩, paramTypes := [.param 0],
    retType := .param 0, hasDefault := fun _ => false, variadic := false }

/-- `template<C T> T f2(T x);` constrains `f2` with a `type-constraint`. -/
def f2 : FunctionTemplate :=
  { name := "f2", head := headC1, paramTypes := [.param 0], retType := .param 0,
    hasDefault := fun _ => false, variadic := false }

/-- Both are constrained by the concept `C`. -/
example : f1.head.requires.isSome && (f2.head.params.head?.map TemplateParam.hasTypeConstraint |>.getD false) := by
  decide

/-- [temp.concept]/3: a `concept-definition` shall inhabit a namespace scope. -/
def conceptScopeRequirement (_c : Concept) (scope : Scope) : Requirement :=
  ⟨scope.kind = .namespace, .illFormed⟩

/-- A concept at namespace scope is fine. -/
example : (conceptScopeRequirement conceptEq ⟨1, .namespace⟩).holds := by
  unfold conceptScopeRequirement
  decide

/-- A concept in a function scope is ill-formed. -/
example : (conceptScopeRequirement conceptEq ⟨1, .block⟩).holds = false := by
  unfold conceptScopeRequirement
  decide

/-- [temp.concept]/4: a concept shall not have associated constraints
([temp.constr.decl]): neither a `requires-clause` nor `type-constraint`s. -/
def noAssociatedConstraints (c : Concept) : Requirement :=
  ⟨c.head.requires.isNone && c.head.params.all (fun p => p.typeConstraint.isNone), .illFormed⟩

example : (noAssociatedConstraints conceptEq).holds := by
  unfold noAssociatedConstraints
  decide

/-- `template<C T> concept D = true;` is ill-formed. -/
example : (noAssociatedConstraints ⟨"D", headC1, .tt, []⟩).holds = false := by
  unfold noAssociatedConstraints
  decide

/-- The forms of explicit instantiation / specialization a template may be given. -/
inductive SpecializationForm where
  /-- `template<> … `: an explicit specialization. -/
  | explicitSpecialization
  /-- An explicit instantiation definition or declaration. -/
  | explicitInstantiation
  /-- A partial specialization. -/
  | partialSpecialization
  deriving Repr, DecidableEq, Inhabited

/-- [temp.concept]/5: a concept is not instantiated ([temp.spec]); a concept-id is
evaluated as an expression. A concept cannot be explicitly instantiated, explicitly
specialized, or partially specialized. -/
def conceptNotInstantiated (_c : Concept) (_form : SpecializationForm) : Requirement :=
  ⟨False, .illFormed⟩

/-- Any explicit form of a concept is ill-formed. -/
example : (conceptNotInstantiated conceptEq .explicitSpecialization).holds = false := by
  unfold conceptNotInstantiated
  decide

/-- A concept-id is evaluated as an expression: `C<T>` denotes the value of the
`constraint-expression` for the argument. -/
def Concept.eval (c : Concept) (sat : String → Bool) : Bool := c.expr.evalC sat

/-- Evaluation never instantiates: the value is a pure function of the concept-id. -/
theorem Concept.eval_pure (c : Concept) (sat sat' : String → Bool) (h : sat = sat') : c.eval sat = c.eval sat' := by
  rw [h]

/-- [temp.concept]/6: the `constraint-expression` of a `concept-definition` is an
unevaluated operand ([expr.context.unevaluated]): a concept-id is evaluated as an
expression (`Concept.eval`) and nothing is instantiated or evaluated in the
operand itself; evaluation depends only on which atoms hold. -/
theorem Concept.eval_congr (c : Concept) (sat sat' : String → Bool)
    (h : ∀ x, sat x = sat' x) : c.eval sat = c.eval sat' := by
  unfold Concept.eval
  induction c.expr with
  | atom c' a => exact h _
  | tt => rfl
  | ff => rfl
  | and_ a b iha ihb => simp only [Constraint.evalC, iha, ihb]
  | or_ a b iha ihb => simp only [Constraint.evalC, iha, ihb]

/-- [temp.concept]/7: the first declared template parameter of a concept definition is
its prototype parameter. -/
def Concept.prototypeParameter (c : Concept) : Option TemplateParam := c.head.params.head?

/-- A type concept is a concept whose prototype parameter is a type template parameter. -/
def Concept.isTypeConcept (c : Concept) : Bool :=
  match c.prototypeParameter with
  | some (.type_ _ _ _) => true
  | _ => false

/-- `C` is a type concept. -/
example : conceptEq.isTypeConcept := by decide

/-- `template<int N> concept Size = N > 0;` is not a type concept. -/
def conceptSize : Concept :=
  ⟨"Size", ⟨[.constant intT false false], none⟩, .atom "gt" "N 0", []⟩

example : !conceptSize.isTypeConcept := by decide

end CppStd.Templates.Part02
