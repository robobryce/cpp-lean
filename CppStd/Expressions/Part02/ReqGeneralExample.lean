import CppStd.Expressions.Part02.Req

/-!
# [expr.prim.req.general]/3 (example): a concept and a requires-clause

The example defines a concept `R` with a requires-expression containing a
type-requirement and a compound-requirement, and a function template `add`
whose requires-clause is a requires-expression with a simple requirement. Both
are transcribed as data over the grammar of [expr.prim.req.general], and their
values are computed for the facts about the template argument `T` that the
requirements check.
-/

namespace CppStd.Expressions.Part02

/-! ## [expr.prim.req.general]/1: how requirements are checked -/

/-- [expr.prim.req.general]/1: a requires-expression expresses requirements on
template arguments that can be checked by name lookup ([basic.lookup]) or by
checking properties of types and expressions. A type-requirement is checked by
name lookup; a simple or compound requirement by checking the validity and
properties of an expression; a nested requirement by checking its
constraint-expression, which is a property of types and expressions. -/
def RequirementNode.checkKind : RequirementNode → RequirementCheck
  | .type _ => .nameLookup
  | .simple _ | .compound _ | .nested _ => .typeOrExpressionProperty

/-- Every requirement is checked by name lookup or by checking properties of
types and expressions. -/
theorem RequirementNode_checkKind (r : RequirementNode) :
    r.checkKind = .nameLookup ∨ r.checkKind = .typeOrExpressionProperty := by
  cases r <;> simp [RequirementNode.checkKind]

/-! ## The concept `R` -/

/-- The template parameter `T` of the example, standing in for any type. -/
def typeParamT : QualType := .unqual (.class_ ⟨50⟩)

/-- The local parameter `(T i)` of the requires-expression of the concept `R`. -/
def conceptRParams : RequirementParameterList :=
  ⟨[⟨typeParamT, false, false, some "i", false⟩], false⟩

/-- The requires-expression of the concept `R`:
`requires (T i) { typename T::type; {*i} -> std::convertible_to<const typename T::type&>; }`. -/
def conceptR : RequiresExpr :=
  ⟨some conceptRParams,
    ⟨.cons (.type (.typeName (some "T::") "type"))
      (.one (.compound ⟨"*i", false, some ⟨"std::convertible_to<const typename T::type&>"⟩⟩))⟩⟩

/-- `template<typename T> concept R = <requires-expression>;` -/
structure ConceptDef where
  /-- The template parameters of the concept. -/
  typeParams : List String
  /-- The concept's name. -/
  name : String
  /-- The concept's definition; here a requires-expression. -/
  definition : RequiresExpr

/-- The concept `R` of the example. -/
def conceptRDef : ConceptDef := ⟨["T"], "R", conceptR⟩

/-- The concept's definition is the requires-expression of the example, and it
is a prvalue of type `bool` ([expr.prim.req.general]/2). -/
theorem conceptRDef_definition : conceptRDef.definition = conceptR := rfl

/-- A requires-expression is a prvalue of type `bool`. -/
theorem conceptR_category : conceptR.category = .prvalue := rfl
theorem conceptR_type : conceptR.type = .unqual (.fundamental .bool) := rfl

/-- The local parameter `T i` has no default argument and the
parameter-declaration-clause does not terminate with an ellipsis
([expr.prim.req.general]/4). -/
theorem conceptR_paramsWellFormed : conceptRParams.wellFormed = true := by decide

/-- The requirements of `R` in lexical order: the type-requirement
`typename T::type;`, then the compound-requirement `{*i} -> ...;`. -/
theorem conceptR_requirements : conceptR.body.seq.nodes =
    [.type (.typeName (some "T::") "type"),
      .compound ⟨"*i", false, some ⟨"std::convertible_to<const typename T::type&>"⟩⟩] := rfl

/-- `typename T::type;` is checked by name lookup; `{*i} -> ...;` by checking a
property of the expression `*i`. -/
theorem conceptR_checkKinds : conceptR.body.seq.nodes.map RequirementNode.checkKind =
    [.nameLookup, .typeOrExpressionProperty] := rfl

/-- The facts about the type substituted for `T` that the requirements of `R`
check. -/
structure RFacts where
  /-- Name lookup of `T::type` finds a type. -/
  hasTypeMember : Bool
  /-- `*i` is a valid expression for `i` of type `T`. -/
  derefValid : Bool
  /-- `decltype((*i))` satisfies `std::convertible_to<const typename T::type&>`. -/
  convertible : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The outcome of each requirement of `R` for a type with facts `a`. -/
def Rcheck (a : RFacts) : RequirementNode → RequirementOutcome
  | .type _ => if a.hasTypeMember then .success else .failure
  | .compound r =>
      if checkCompound r a.derefValid false false true a.convertible then .success else .failure
  | _ => .success

/-- The compound-requirement `{*i} -> std::convertible_to<const typename T::type&>;`
succeeds iff `*i` is valid and the constraint is satisfied. -/
theorem Rcheck_compound (a : RFacts) :
    Rcheck a (.compound ⟨"*i", false, some ⟨"std::convertible_to<const typename T::type&>"⟩⟩) = .success ↔
      a.derefValid = true ∧ a.convertible = true := by
  rcases a with ⟨t, d, c⟩
  cases d <;> cases c <;> simp [Rcheck, checkCompound]

/-- `R<T>` is satisfied exactly when `T::type` is a type, `*i` is valid and
`decltype((*i))` is convertible to `const typename T::type&`. -/
theorem conceptR_value_iff (a : RFacts) :
    conceptR.value (Rcheck a) = true ↔ a.hasTypeMember = true ∧ a.derefValid = true ∧ a.convertible = true := by
  rw [value_true_iff_all_success, conceptR_requirements]
  constructor
  · intro h
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [Rcheck_compound a] at h2
    simp [Rcheck] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [Rcheck, h1]
    · rw [List.mem_singleton.mp hq, Rcheck_compound a]
      simp [h2, h3]

/-- For a type with `T::type`, dereferenceable objects and the conversion,
`R<T>` is `true`. -/
theorem conceptR_true (a : RFacts) (h : a.hasTypeMember = true ∧ a.derefValid = true ∧ a.convertible = true) :
    conceptR.value (Rcheck a) = true := (conceptR_value_iff a).2 h

/-- If `T` has no member type `type`, the type-requirement fails and `R<T>` is
`false`. -/
theorem conceptR_false_noTypeMember (derefValid convertible : Bool) :
    conceptR.value (Rcheck ⟨false, derefValid, convertible⟩) = false := by
  simp [RequiresExpr.value, conceptR_requirements, evaluateRequirements, Rcheck]

/-- If `*i` is valid but `decltype((*i))` is not convertible, the
compound-requirement fails and `R<T>` is `false`. -/
theorem conceptR_false_notConvertible :
    conceptR.value (Rcheck ⟨true, true, false⟩) = false := by
  decide

/-- Evaluation stops at the first failing requirement: when `T::type` is not a
type, the value does not depend on how the compound-requirement is checked. -/
theorem evaluateRequirements_failure_indep (r : RequirementNode) (rs : List RequirementNode)
    (check check' : RequirementNode → RequirementOutcome) (h : check r = .failure)
    (h' : check' r = .failure) : evaluateRequirements (r :: rs) check = evaluateRequirements (r :: rs) check' := by
  simp [evaluateRequirements, h, h']

/-- Consequence for `R`: with `T::type` missing, the compound-requirement is
never checked, so the value is `false` whatever its outcome would be. -/
theorem conceptR_shortCircuit (check : RequirementNode → RequirementOutcome)
    (h : check (.type (.typeName (some "T::") "type")) = .failure) :
    conceptR.value check = false := by
  rw [RequiresExpr.value, conceptR_requirements]
  exact evaluateRequirements_stops_at_first_failure _ check _ h

/-! ## The function template `add` with a requires-clause -/

/-- The local parameter `(T x)` of the requires-expression in the requires-clause. -/
def addConstraintParams : RequirementParameterList :=
  ⟨[⟨typeParamT, false, false, some "x", false⟩], false⟩

/-- The requires-expression of the requires-clause: `requires (T x) { x + x; }`. -/
def addConstraint : RequiresExpr := ⟨some addConstraintParams, ⟨.one (.simple ⟨"x + x"⟩)⟩⟩

/-- A function template with a requires-clause ([temp.pre]). -/
structure FunctionTemplate where
  /-- The template parameters. -/
  typeParams : List String
  /-- The requires-clause, if any: the first `requires` in the example. -/
  requiresClause : Option RequiresExpr
  /-- The function's name. -/
  name : String

/-- `template<typename T> requires requires (T x) { x + x; } T add(T a, T b) { return a + b; }`. -/
def addTemplate : FunctionTemplate := ⟨["T"], some addConstraint, "add"⟩

/-- The first `requires` introduces the requires-clause; its constraint is the
requires-expression introduced by the second `requires`. -/
theorem addTemplate_requiresClause : addTemplate.requiresClause = some addConstraint := rfl

/-- The requires-clause's requires-expression has one requirement, the simple
requirement `x + x;`. -/
theorem addConstraint_requirements : addConstraint.body.seq.nodes = [.simple ⟨"x + x"⟩] := rfl

/-- The local parameter `T x` is well-formed. -/
theorem addConstraint_paramsWellFormed : addConstraintParams.wellFormed = true := by decide

/-- The outcome of the requirements of the requires-clause for a type `T` for
which `x + x` is (or is not) a valid expression. -/
def addCheck (plusValid : Bool) : RequirementNode → RequirementOutcome
  | .simple ⟨"x + x"⟩ => if plusValid then .success else .failure
  | _ => .success

/-- The requires-clause is satisfied exactly when `x + x` is a valid expression
for `x` of type `T`. -/
theorem addConstraint_value_iff (plusValid : Bool) :
    addConstraint.value (addCheck plusValid) = plusValid := by
  cases plusValid <;> simp [RequiresExpr.value, addConstraint_requirements, evaluateRequirements, addCheck]

/-- For `T = int` (`x + x` valid) the requires-clause is satisfied. -/
theorem addConstraint_int : addConstraint.value (addCheck true) = true := by decide

/-- For a class type `T` without `operator+`, the requires-clause is not
satisfied, so `add` is not a candidate for `T`. -/
theorem addConstraint_noPlus : addConstraint.value (addCheck false) = false := by decide

end CppStd.Expressions.Part02
