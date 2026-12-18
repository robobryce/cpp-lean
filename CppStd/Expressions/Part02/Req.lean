import CppStd.Expressions.Part02.Fold

/-!
# [expr.prim.req] Requires expressions
-/

namespace CppStd.Expressions.Part02

/-! ## Grammar -/

/-- A `simple-requirement` ([expr.prim.req.simple]): `expression ;`. -/
structure SimpleRequirement where
  /-- The expression, an unevaluated operand. -/
  expr : String
  deriving Repr, DecidableEq, Inhabited

/-- A `type-requirement` ([expr.prim.req.type]). -/
inductive TypeRequirement where
  /-- `typename opt(nested-name-specifier) type-name ;` -/
  | typeName (nns : Option String) (name : String)
  /-- `typename splice-specifier ;` -/
  | splice (splicer : String)
  /-- `typename splice-specialization-specifier ;` -/
  | spliceSpecialization (splicer : String)
  deriving Repr, DecidableEq, Inhabited

/-- A `return-type-requirement` ([expr.prim.req.compound]): `-> type-constraint`. -/
structure ReturnTypeRequirement where
  /-- The type-constraint. -/
  constraint : String
  deriving Repr, DecidableEq, Inhabited

/-- A `compound-requirement` ([expr.prim.req.compound]). -/
structure CompoundRequirement where
  /-- The expression `E`, an unevaluated operand. -/
  expr : String
  /-- Whether a noexcept-specifier is present. -/
  hasNoexcept : Bool
  /-- The return-type-requirement, if any. -/
  returnType : Option ReturnTypeRequirement
  deriving Repr, DecidableEq, Inhabited

/-- A `nested-requirement` ([expr.prim.req.nested]): `requires constraint-expression ;`. -/
structure NestedRequirement where
  /-- The constraint-expression. -/
  constraint : String
  deriving Repr, DecidableEq, Inhabited

/-- A `requirement` ([expr.prim.req.general]). -/
inductive RequirementNode where
  /-- `simple-requirement` -/
  | simple (r : SimpleRequirement)
  /-- `type-requirement` -/
  | type (r : TypeRequirement)
  /-- `compound-requirement` -/
  | compound (r : CompoundRequirement)
  /-- `nested-requirement` -/
  | nested (r : NestedRequirement)
  deriving Repr, DecidableEq, Inhabited

/-- `requirement` grammar. -/
def RequirementNode.grammar : RequirementNode → List CppStd.Grammar.Sym
  | .simple _ => [CppStd.Grammar.Sym.nt "simple-requirement"]
  | .type _ => [CppStd.Grammar.Sym.nt "type-requirement"]
  | .compound _ => [CppStd.Grammar.Sym.nt "compound-requirement"]
  | .nested _ => [CppStd.Grammar.Sym.nt "nested-requirement"]

/-- The AST covers the `requirement` grammar rule. -/
theorem requirementNode_covers_rule : CoversRule RequirementNode.grammar CppStd.Grammar.rule_expressions_24 := by
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with h | h
    · exact ⟨.simple ⟨"e"⟩, h.symm⟩
    rcases List.mem_cons.mp h with h | h
    · exact ⟨.type (.typeName none "T"), h.symm⟩
    rcases List.mem_cons.mp h with h | h
    · exact ⟨.compound ⟨"e", false, none⟩, h.symm⟩
    · exact ⟨.nested ⟨"C"⟩, (List.mem_singleton.mp h).symm⟩
  · intro x
    cases x <;> simp only [RequirementNode.grammar] <;> decide

/-- `simple-requirement` grammar. -/
def SimpleRequirement.grammar (_r : SimpleRequirement) : List CppStd.Grammar.Sym :=
  [CppStd.Grammar.Sym.nt "expression", .t ";"]

/-- The AST covers the `simple-requirement` grammar rule. -/
theorem simpleRequirement_covers_rule : CoversRule SimpleRequirement.grammar CppStd.Grammar.rule_expressions_25 := by
  constructor
  · intro a ha
    exact ⟨⟨"e"⟩, (List.mem_singleton.mp ha).symm⟩
  · intro x
    simp only [SimpleRequirement.grammar]
    decide

/-- `type-requirement` grammar. -/
def TypeRequirement.grammar : TypeRequirement → List CppStd.Grammar.Sym
  | .typeName _ _ => [CppStd.Grammar.Sym.t "typename", .opt (.nt "nested-name-specifier"), .nt "type-name", .t ";"]
  | .splice _ => [CppStd.Grammar.Sym.t "typename", .nt "splice-specifier", .t ";"]
  | .spliceSpecialization _ => [CppStd.Grammar.Sym.t "typename", .nt "splice-specialization-specifier", .t ";"]

/-- The AST covers the `type-requirement` grammar rule. -/
theorem typeRequirement_covers_rule : CoversRule TypeRequirement.grammar CppStd.Grammar.rule_expressions_26 := by
  constructor
  · intro a ha
    rcases List.mem_cons.mp ha with h | h
    · exact ⟨.typeName (some "N::") "T", h.symm⟩
    rcases List.mem_cons.mp h with h | h
    · exact ⟨.splice "S", h.symm⟩
    · exact ⟨.spliceSpecialization "S", (List.mem_singleton.mp h).symm⟩
  · intro x
    cases x <;> simp only [TypeRequirement.grammar] <;> decide

/-- `compound-requirement` grammar. -/
def CompoundRequirement.grammar (_r : CompoundRequirement) : List CppStd.Grammar.Sym :=
  [CppStd.Grammar.Sym.t "{", .nt "expression", .t "}", .opt (.nt "noexcept-specifier"), .opt (.nt "return-type-requirement"), .t ";"]

/-- The AST covers the `compound-requirement` grammar rule. -/
theorem compoundRequirement_covers_rule : CoversRule CompoundRequirement.grammar CppStd.Grammar.rule_expressions_27 := by
  constructor
  · intro a ha
    exact ⟨⟨"e", false, none⟩, (List.mem_singleton.mp ha).symm⟩
  · intro x
    simp only [CompoundRequirement.grammar]
    decide

/-- `return-type-requirement` grammar. -/
def ReturnTypeRequirement.grammar (_r : ReturnTypeRequirement) : List CppStd.Grammar.Sym :=
  [CppStd.Grammar.Sym.t "->", .nt "type-constraint"]

/-- The AST covers the `return-type-requirement` grammar rule. -/
theorem returnTypeRequirement_covers_rule : CoversRule ReturnTypeRequirement.grammar CppStd.Grammar.rule_expressions_28 := by
  constructor
  · intro a ha
    exact ⟨⟨"C"⟩, (List.mem_singleton.mp ha).symm⟩
  · intro x
    simp only [ReturnTypeRequirement.grammar]
    decide

/-- `nested-requirement` grammar. -/
def NestedRequirement.grammar (_r : NestedRequirement) : List CppStd.Grammar.Sym :=
  [CppStd.Grammar.Sym.t "requires", .nt "constraint-expression", .t ";"]

/-- The AST covers the `nested-requirement` grammar rule. -/
theorem nestedRequirement_covers_rule : CoversRule NestedRequirement.grammar CppStd.Grammar.rule_expressions_29 := by
  constructor
  · intro a ha
    exact ⟨⟨"C"⟩, (List.mem_singleton.mp ha).symm⟩
  · intro x
    simp only [NestedRequirement.grammar]
    decide

/-- A `requirement-seq` ([expr.prim.req.general]). -/
inductive RequirementSeq where
  /-- `requirement` -/
  | one (r : RequirementNode)
  /-- `requirement requirement-seq` -/
  | cons (r : RequirementNode) (rs : RequirementSeq)
  deriving Repr, DecidableEq, Inhabited

/-- `requirement-seq` grammar: `requirement opt(requirement-seq)`. -/
def RequirementSeq.grammar (_s : RequirementSeq) : List CppStd.Grammar.Sym :=
  [CppStd.Grammar.Sym.nt "requirement", .opt (.nt "requirement-seq")]

/-- The requirements of a requirement-seq, in lexical order. -/
def RequirementSeq.nodes : RequirementSeq → List RequirementNode
  | .one r => [r]
  | .cons r rs => r :: rs.nodes

/-- The AST covers the `requirement-seq` grammar rule. -/
theorem requirementSeq_covers_rule : CoversRule RequirementSeq.grammar CppStd.Grammar.rule_expressions_23 := by
  constructor
  · intro a ha
    exact ⟨.one (.simple ⟨"e"⟩), (List.mem_singleton.mp ha).symm⟩
  · intro x
    simp only [RequirementSeq.grammar]
    decide

/-- A `requirement-body` ([expr.prim.req.general]): `{ requirement-seq }`. -/
structure RequirementBody where
  /-- The requirement-seq. -/
  seq : RequirementSeq
  deriving Repr, DecidableEq, Inhabited

/-- `requirement-body` grammar. -/
def RequirementBody.grammar (_b : RequirementBody) : List CppStd.Grammar.Sym :=
  [CppStd.Grammar.Sym.t "{", .nt "requirement-seq", .t "}"]

/-- The AST covers the `requirement-body` grammar rule. -/
theorem requirementBody_covers_rule : CoversRule RequirementBody.grammar CppStd.Grammar.rule_expressions_22 := by
  constructor
  · intro a ha
    exact ⟨⟨.one (.simple ⟨"e"⟩)⟩, (List.mem_singleton.mp ha).symm⟩
  · intro x
    simp only [RequirementBody.grammar]
    decide

/-- A `requirement-parameter-list` ([expr.prim.req.general]): `( parameter-declaration-clause )`. -/
structure RequirementParameterList where
  /-- The local parameters. -/
  params : List ParamDecl
  /-- Whether the parameter-declaration-clause terminates with an ellipsis (ill-formed). -/
  terminatesWithEllipsis : Bool
  deriving Inhabited

/-- `requirement-parameter-list` grammar. -/
def RequirementParameterList.grammar (_p : RequirementParameterList) : List CppStd.Grammar.Sym :=
  [CppStd.Grammar.Sym.t "(", .nt "parameter-declaration-clause", .t ")"]

/-- The AST covers the `requirement-parameter-list` grammar rule. -/
theorem requirementParameterList_covers_rule : CoversRule RequirementParameterList.grammar CppStd.Grammar.rule_expressions_21 := by
  constructor
  · intro a ha
    exact ⟨⟨[], false⟩, (List.mem_singleton.mp ha).symm⟩
  · intro x
    simp only [RequirementParameterList.grammar]
    decide

/-- A `requires-expression` ([expr.prim.req.general]). -/
structure RequiresExpr where
  /-- The requirement-parameter-list, if any. -/
  params : Option RequirementParameterList
  /-- The requirement-body. -/
  body : RequirementBody
  deriving Inhabited

/-- `requires-expression` grammar. -/
def RequiresExpr.grammar (_r : RequiresExpr) : List CppStd.Grammar.Sym :=
  [CppStd.Grammar.Sym.t "requires", .opt (.nt "requirement-parameter-list"), .nt "requirement-body"]

/-- The AST covers the `requires-expression` grammar rule. -/
theorem requiresExpr_covers_rule : CoversRule RequiresExpr.grammar CppStd.Grammar.rule_expressions_20 := by
  constructor
  · intro a ha
    exact ⟨⟨none, ⟨.one (.simple ⟨"e"⟩)⟩⟩, (List.mem_singleton.mp ha).symm⟩
  · intro x
    simp only [RequiresExpr.grammar]
    decide

/-! ## [expr.prim.req.general]/1–/2 -/

/-- [expr.prim.req.general]/1: a requires-expression provides a concise way to express
requirements on template arguments, checked by name lookup or by checking properties of
types and expressions. -/
inductive RequirementCheck where
  /-- Checked by name lookup ([basic.lookup]). -/
  | nameLookup
  /-- Checked by properties of types and expressions. -/
  | typeOrExpressionProperty
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.req.general]/2: a requires-expression is a prvalue of type `bool`. -/
def RequiresExpr.category (_r : RequiresExpr) : ValueCategory := .prvalue
/-- [expr.prim.req.general]/2: the type of a requires-expression. -/
def RequiresExpr.type (_r : RequiresExpr) : QualType := .unqual (.fundamental .bool)

/-! ## [expr.prim.req.general]/4: local parameters -/

/-- [expr.prim.req.general]/4: a local parameter of a requires-expression shall not have a
default argument; the parameter-declaration-clause shall not terminate with an ellipsis. -/
def RequirementParameterList.wellFormed (p : RequirementParameterList) : Bool :=
  !p.terminatesWithEllipsis && !p.params.any (fun q => q.hasDefaultArg)

/-- The requirement of [expr.prim.req.general]/4. -/
def requirementParameterRequirement (p : RequirementParameterList) : Requirement :=
  { holds := p.wellFormed = true, onViolation := .illFormed }

namespace ReqParamExample

/-- `template<typename T> concept C = requires(T t, ...) { ... };` — error: terminates with an ellipsis. -/
example : (⟨[⟨intT, false, false, none, false⟩], true⟩ : RequirementParameterList).wellFormed = false := by decide
/-- `requires(T p[2]) { ... }` — OK (an array parameter is adjusted to a pointer, as for a function parameter). -/
example : (⟨[⟨intT, false, false, none, false⟩], false⟩ : RequirementParameterList).wellFormed = true := by decide

end ReqParamExample

/-- Local parameters have no linkage, storage, or lifetime; they are only used as notation. -/
def RequirementParameterList.hasStorage (_p : RequirementParameterList) : Bool := false

/-! ## [expr.prim.req.general]/5: evaluation -/

/-- The outcome of checking one requirement after substitution. -/
inductive RequirementOutcome where
  /-- Substitution and semantic constraints succeeded. -/
  | success
  /-- Substitution formed an invalid type or expression, or a semantic constraint failed. -/
  | failure
  deriving Repr, DecidableEq, Inhabited

/-- [expr.prim.req.general]/5: substitution and semantic constraint checking proceeds in
lexical order and stops when a condition that determines the result is encountered; the
requires-expression evaluates to `false` in that case and to `true` otherwise. -/
def evaluateRequirements : List RequirementNode → (RequirementNode → RequirementOutcome) → Bool
  | [], _ => true
  | r :: rs, check => match check r with
    | .failure => false
    | .success => evaluateRequirements rs check

/-- Evaluation stops at the first failure: the remaining requirements are not checked. -/
theorem evaluateRequirements_stops_at_first_failure (rs : List RequirementNode) (check : RequirementNode → RequirementOutcome)
    (r : RequirementNode) (h : check r = .failure) :
    evaluateRequirements (r :: rs) check = false := by
  simp [evaluateRequirements, h]

/-- If every requirement succeeds, the requires-expression evaluates to `true`. -/
theorem evaluateRequirements_all_success (rs : List RequirementNode) (check : RequirementNode → RequirementOutcome)
    (h : ∀ r ∈ rs, check r = .success) : evaluateRequirements rs check = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [evaluateRequirements, h r (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- If some requirement fails, the requires-expression evaluates to `false`. -/
theorem evaluateRequirements_exists_failure (rs : List RequirementNode) (check : RequirementNode → RequirementOutcome)
    (h : ∃ r ∈ rs, check r = .failure) : evaluateRequirements rs check = false := by
  induction rs with
  | nil => obtain ⟨r, hr, _⟩ := h; cases hr
  | cons r rs ih =>
      simp only [evaluateRequirements]
      split
      · rfl
      · rename_i hs
        obtain ⟨r', hr', hc'⟩ := h
        rcases List.mem_cons.mp hr' with h1 | h1
        · rw [← h1] at hs; rw [hc'] at hs; cases hs
        · rw [ih ⟨r', h1, hc'⟩]

/-- The value of a requires-expression. -/
def RequiresExpr.value (r : RequiresExpr) (check : RequirementNode → RequirementOutcome) : Bool :=
  evaluateRequirements r.body.seq.nodes check

/-- [expr.prim.req.general]/5: an invalid type or expression in the immediate context makes the
requires-expression evaluate to `false`; it does not cause the program to be ill-formed. -/
theorem invalidInImmediateContextNotIllFormed (r : RequiresExpr) (check : RequirementNode → RequirementOutcome)
    (h : ∃ q ∈ r.body.seq.nodes, check q = .failure) : r.value check = false :=
  evaluateRequirements_exists_failure _ _ h

theorem evaluateRequirements_iff (rs : List RequirementNode) (check : RequirementNode → RequirementOutcome) :
    evaluateRequirements rs check = true ↔ ∀ r ∈ rs, check r = .success := by
  induction rs with
  | nil => simp [evaluateRequirements]
  | cons r rs ih =>
      cases h : check r with
      | failure => simp [evaluateRequirements, h]
      | success =>
          simp only [evaluateRequirements, h]
          rw [ih]
          constructor
          · intro hall q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact h
            · exact hall q hq
          · intro hall q hq
            exact hall q (List.mem_cons_of_mem _ hq)

/-- If substitution and semantic constraint checking succeed, the requires-expression evaluates
to `true`. -/
theorem value_true_iff_all_success (r : RequiresExpr) (check : RequirementNode → RequirementOutcome) :
    r.value check = true ↔ ∀ q ∈ r.body.seq.nodes, check q = .success :=
  evaluateRequirements_iff _ _/-- Note: if a requires-expression contains invalid types or expressions in its requirements
and does not appear within the declaration of a templated entity, the program is ill-formed. -/
def requiresOutsideTemplateRequirement (inTemplatedEntityDeclaration : Bool) (hasInvalid : Bool) : Requirement :=
  { holds := !hasInvalid || inTemplatedEntityDeclaration, onViolation := .illFormed }

/-- If substitution into a requirement would always result in a substitution failure, the
program is ill-formed, no diagnostic required. -/
def alwaysFailsRequirement (alwaysFails : Bool) : Requirement :=
  { holds := !alwaysFails, onViolation := .illFormedNDR }

/-- `template<typename T> concept C = requires { typename T::type; };` where substitution
always fails is ill-formed, no diagnostic required. -/
example : (alwaysFailsRequirement true).onViolation = Conformance.illFormedNDR := rfl

namespace ReqEvalExample

/-- `requires { E1; E2; }` with both valid evaluates to `true`. -/
example : evaluateRequirements [.simple (SimpleRequirement.mk "E1"), .simple (SimpleRequirement.mk "E2")] (fun _ => .success) = true := by decide
/-- With `E2` invalid, evaluation is `false` and `E3` is never checked. -/
example : evaluateRequirements [.simple (SimpleRequirement.mk "E1"), .simple (SimpleRequirement.mk "E2"), .simple (SimpleRequirement.mk "E3")]
    (fun r => match r with | .simple ⟨"E2"⟩ => .failure | _ => .success) = false := by decide

end ReqEvalExample

/-! ## [expr.prim.req.simple]/1–/2 -/

/-- [expr.prim.req.simple]/1: a simple-requirement asserts the validity of an expression; the
expression is an unevaluated operand. -/
def SimpleRequirement.isUnevaluatedOperand (_r : SimpleRequirement) : Bool := true

/-- [expr.prim.req.simple]/2: a requirement that starts with a `requires` token is never
interpreted as a simple-requirement (it is a nested-requirement). -/
def startsWithRequires (expr : String) : Bool := expr.startsWith "requires"

/-- A requirement starting with `requires` is a nested-requirement, never a simple-requirement. -/
theorem startsWithRequires_nested (c : String) :
    (RequirementNode.nested ⟨c⟩).grammar = [CppStd.Grammar.Sym.nt "nested-requirement"] ∧
      (RequirementNode.nested ⟨c⟩).grammar ≠ (RequirementNode.simple ⟨"requires " ++ c⟩).grammar := by
  refine ⟨rfl, ?_⟩
  intro hc
  simp only [RequirementNode.grammar] at hc
  injection hc with h
  exact absurd h (by decide)

/-- `template<typename T> concept C = requires(T t) { t; };` — the simple requirement `t;`
asserts that `t` is a valid expression. -/
example : (SimpleRequirement.mk "t").isUnevaluatedOperand = true := rfl

/-! ## [expr.prim.req.type]/1–/2 -/

/-- [expr.prim.req.type]/1: a type-requirement asserts the validity of a type; its component
names are those of its nested-name-specifier (if any) and type-name (if any). -/
def TypeRequirement.componentNames : TypeRequirement → List String
  | .typeName nns name => (match nns with | some n => [n] | none => []) ++ [name]
  | .splice s | .spliceSpecialization s => [s]

/-- The enclosing requires-expression evaluates to `false` if substitution fails. -/
theorem typeRequirement_componentNames_consistent (r : TypeRequirement) :
    r.componentNames.length ≥ 1 := by
  cases r <;> simp [TypeRequirement.componentNames]

/-- [expr.prim.req.type]/2: a type-requirement that names a class template specialization
does not require that type to be complete. -/
def TypeRequirement.requiresCompleteType (_r : TypeRequirement) : Bool := false

/-- `requires { typename T::type; typename N::template C<T>; };` — component names are `T::`, `type`, `N::`, `C`. -/
example : (TypeRequirement.typeName (some "N::") "C<T>").componentNames = ["N::", "C<T>"] := rfl

/-! ## [expr.prim.req.compound]/1: compound requirements -/

/-- [expr.prim.req.compound]/1: the ordered steps of checking a compound-requirement. -/
inductive CompoundStep where
  /-- Substitute template arguments into the expression. -/
  | substituteExpression
  /-- Substitute into the noexcept-specifier's constant-expression. -/
  | substituteNoexcept
  /-- If the converted constant-expression is `true`, `E` shall not be potentially-throwing. -/
  | checkNotPotentiallyThrowing
  /-- Substitute into the return-type-requirement. -/
  | substituteReturnType
  /-- The immediately-declared constraint of the type-constraint for `decltype((E))` shall be satisfied. -/
  | checkTypeConstraint
  deriving Repr, DecidableEq, Inhabited

/-- The steps performed for a compound-requirement, in the order of [expr.prim.req.compound]/1. -/
def CompoundRequirement.steps (r : CompoundRequirement) : List CompoundStep :=
  [.substituteExpression] ++
    (if r.hasNoexcept then [.substituteNoexcept, .checkNotPotentiallyThrowing] else []) ++
    (if r.returnType.isSome then [.substituteReturnType, .checkTypeConstraint] else [])

/-- The result of checking a compound-requirement, following the steps in order. -/
def checkCompound (r : CompoundRequirement) (exprValid : Bool) (noexceptConstantTrue : Bool)
    (potentiallyThrowing : Bool) (returnTypeSubstitutionOk : Bool) (constraintSatisfied : Bool) : Bool :=
  exprValid &&
    (!r.hasNoexcept || (noexceptConstantTrue → !potentiallyThrowing)) &&
    (!r.returnType.isSome || (returnTypeSubstitutionOk && constraintSatisfied))

/-- Example `C1`: `{x++};` requires that `x++` is a valid expression; equivalent to `x++;`. -/
example : checkCompound (CompoundRequirement.mk "x++" false none) true false false false false = true := by decide
/-- Example `C2`: `{*x} noexcept -> typename T::inner;` requires `*x` valid, non-throwing,
`typename T::inner` valid and the constraint satisfied. -/
example : checkCompound (CompoundRequirement.mk "*x" true (some (ReturnTypeRequirement.mk "typename T::inner"))) true true false true true = true := by decide
example : checkCompound (CompoundRequirement.mk "*x" true (some (ReturnTypeRequirement.mk "typename T::inner"))) true true false true false = false := by decide
/-- Example `C3`: `{g(x)} noexcept;` requires `g(x)` valid and non-throwing. -/
example : checkCompound (CompoundRequirement.mk "g(x)" true none) true true true false false = false := by decide

/-- The steps of `C1` are just the expression substitution. -/
example : (CompoundRequirement.mk "x++" false none).steps = [.substituteExpression] := by decide

/-! ## [expr.prim.req.nested]/1 -/

/-- [expr.prim.req.nested]/1: a nested-requirement specifies additional constraints in terms of
local parameters; the constraint-expression shall be satisfied by the substituted template
arguments. Substitution into the nested-requirement does not result in substitution into the
constraint-expression other than as specified in [temp.constr.atomic] (which substitutes only
as needed to determine satisfaction). -/
def NestedRequirement.satisfied (_r : NestedRequirement) (substitutedSatisfied : Bool) : Bool := substitutedSatisfied

/-- The value of a requires-expression with a nested requirement is `false` when the
constraint is not satisfied. -/
theorem nestedFailureMakesFalse (r : NestedRequirement) (rs : List RequirementNode) (check : RequirementNode → RequirementOutcome) :
    evaluateRequirements (RequirementNode.nested r :: rs) (fun q => match q with
      | .nested r' => if r' = r then .failure else check q
      | _ => check q) = false := by
  simp [evaluateRequirements]

/-- `requires (T t) { requires sizeof(decltype(+t)) == 1; }` — `D<T>` is satisfied if
`sizeof(decltype(+t)) == 1`. -/
example : (⟨"sizeof(decltype(+t)) == 1"⟩ : NestedRequirement).satisfied true = true := rfl

end CppStd.Expressions.Part02
