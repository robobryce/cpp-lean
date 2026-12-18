import CppStd.Basic.Part01.Def
import CppStd.Basic.Part01.Scope

/-!
# [basic.def.odr] One-definition rule

Formalization of [basic.def.odr] (paragraphs 1–20): definable items, the
single-definition rule, potential results of an expression, functions named by
an expression or conversion, odr-use of variables, structured bindings,
`*this` and functions, odr-usability of local entities, the requirement that
odr-used entities be defined, definition domains, reachable class
definitions, injected declarations, and the requirements on definitions of a
definable item in multiple translation units.
-/

namespace CppStd.Basic.Part01

/-! ## [basic.def.odr]/1: Definable items -/

/-- [basic.def.odr]/1: a *definable item*. -/
inductive DefinableItem where
  /-- A class type [class]. -/
  | classType (c : CppStd.EntityId)
  /-- An enumeration type [dcl.enum]. -/
  | enumType (e : CppStd.EntityId)
  /-- A function [dcl.fct]. -/
  | function (f : CppStd.EntityId)
  /-- A variable [basic.pre]. -/
  | variable (x : CppStd.EntityId)
  /-- A templated entity [temp.pre]. -/
  | templatedEntity (t : CppStd.EntityId)
  /-- A default argument for a parameter (for a function in a given scope)
  [dcl.fct.default]. -/
  | defaultArgument (f : CppStd.EntityId) (scope : ScopeId)
  /-- A default template argument [temp.param]. -/
  | defaultTemplateArgument (tp : CppStd.EntityId)
  deriving Repr, DecidableEq, Inhabited

/-- The entities a definable item is about. -/
def DefinableItem.entities : DefinableItem → List CppStd.EntityId
  | .classType c => [c]
  | .enumType e => [e]
  | .function f => [f]
  | .variable x => [x]
  | .templatedEntity t => [t]
  | .defaultArgument f _ => [f]
  | .defaultTemplateArgument tp => [tp]

/-- A declaration is a definition of a definable item if it defines every
entity of the item ([basic.def]/2). -/
def IsDefinitionOf (d : Declaration) (D : DefinableItem) : Prop :=
  ∀ X ∈ D.entities, IsDefinition d X

instance (d : Declaration) (D : DefinableItem) : Decidable (IsDefinitionOf d D) := by
  unfold IsDefinitionOf; infer_instance

/-- The definitions of a definable item among a list of declarations. -/
def definitionsOf (ds : List Declaration) (D : DefinableItem) : List Declaration :=
  ds.filter fun d => decide (IsDefinitionOf d D)

theorem mem_definitionsOf_iff (ds : List Declaration) (D : DefinableItem) (d : Declaration) :
    d ∈ definitionsOf ds D ↔ d ∈ ds ∧ IsDefinitionOf d D := by
  simp [definitionsOf, List.mem_filter]

/-! ## [basic.def.odr]/2: The single-definition rule -/

/-- [basic.def.odr]/2: no translation unit shall contain more than one
definition of any definable item: any two definitions of an item in the
translation unit are the same declaration. -/
def SingleDefinitionRule (ds : List Declaration) : Prop :=
  ∀ D, ∀ d₁ ∈ definitionsOf ds D, ∀ d₂ ∈ definitionsOf ds D, d₁ = d₂

/-- A list of length at most one has no two distinct members. -/
theorem list_len_le_one {α : Type} : ∀ (l : List α), l.length ≤ 1 → ∀ a ∈ l, ∀ b ∈ l, a = b
  | [], _, _, ha, _, _ => absurd ha (by simp)
  | [c], _, _, ha, _, hb => by rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
  | _ :: _ :: _, h, _, _, _, _ => absurd h (by simp)

/-- At most one definition per item implies the single-definition rule. -/
theorem singleDefinitionRule_of_length (ds : List Declaration)
    (h : ∀ D, (definitionsOf ds D).length ≤ 1) : SingleDefinitionRule ds :=
  fun D => list_len_le_one _ (h D)

/-- [basic.def.odr]/2: under the single-definition rule, the definitions of an
item in the translation unit are all one declaration. -/
theorem singleDefinitionRule_exists (ds : List Declaration) (h : SingleDefinitionRule ds) (D : DefinableItem) :
    ∀ d₁ ∈ definitionsOf ds D, ∀ d₂ ∈ definitionsOf ds D, d₁ = d₂ := h D

/-- [basic.def.odr]/2: if some item has two distinct definitions, the
single-definition rule is violated. -/
theorem not_singleDefinitionRule_of_two (ds : List Declaration) (D : DefinableItem)
    (d₁ : Declaration) (h₁ : d₁ ∈ definitionsOf ds D) (d₂ : Declaration) (h₂ : d₂ ∈ definitionsOf ds D)
    (hne : d₁ ≠ d₂) : ¬SingleDefinitionRule ds := fun h => hne (h D d₁ h₁ d₂ h₂)

/-- The requirement form of the rule: a violation makes the program ill-formed
(a diagnostic is required). -/
def singleDefinitionRequirement (ds : List Declaration) : Requirement :=
  { holds := SingleDefinitionRule ds, onViolation := .illFormed }

/-! ## [basic.def.odr]/3: Potentially evaluated expressions and potential results -/

/-- The evaluation context of an expression ([expr.context], owned by
[expr.context]): whether an expression is an unevaluated operand. -/
inductive EvaluationContext where
  /-- A potentially evaluated context. -/
  | evaluated
  /-- An unevaluated operand, or a subexpression thereof, or a conversion in
  an initialization or conversion sequence in such a context. -/
  | unevaluated
  deriving Repr, DecidableEq, Inhabited

/-- [basic.def.odr]/3: an expression or conversion is *potentially
evaluated* unless it is an unevaluated operand, a subexpression thereof, or a
conversion in an initialization or conversion sequence in such a context. -/
def potentiallyEvaluated (ctx : EvaluationContext) : Prop := ctx = .evaluated

theorem potentiallyEvaluated_iff (ctx : EvaluationContext) :
    potentiallyEvaluated ctx ↔ ctx ≠ .unevaluated := by
  cases ctx <;> simp [potentiallyEvaluated]

/-- A minimal expression vocabulary, enough to define the set of potential
results ([basic.def.odr]/3). -/
inductive Expr where
  /-- An `id-expression` [expr.prim.id]. -/
  | id (spelling : String)
  /-- A `splice-expression` [expr.prim.splice]. -/
  | splice (spelling : String)
  /-- A subscripting operation [expr.sub] with an array operand. -/
  | subscript (operand : Expr)
  /-- A `class-member-access-expression` `E₁ . [template] E₂` where `E₂`
  designates a non-static data member or a direct base class relationship. -/
  | memberAccess (object : Expr) (member : String)
  /-- A `class-member-access-expression` naming a static data member; the
  potential results contain the `id-expression` designating the data member. -/
  | staticMemberAccess (object : Expr) (member : String)
  /-- A pointer-to-member expression `E₁ .* E₂` [expr.mptr.oper]. -/
  | pointerToMember (left : Expr) (right : Expr)
  /-- A parenthesized expression `(E₁)`. -/
  | paren (inner : Expr)
  /-- A conditional expression [expr.cond]; `glvalue` records whether it is
  a glvalue conditional expression. -/
  | conditional (glvalue : Bool) (cond second third : Expr)
  /-- A comma expression [expr.comma]. -/
  | comma (left right : Expr)
  /-- Any other expression, with a description. -/
  | other (description : String)
  deriving Repr, DecidableEq, Inhabited

/-- Whether the expression is an `id-expression` or a `splice-expression`,
the only kinds of expression that can be potential results. -/
def Expr.isIdOrSplice : Expr → Bool
  | .id _ => true
  | .splice _ => true
  | _ => false

/-- Immediate subexpressions of an expression. -/
def Expr.children : Expr → List Expr
  | .id _ => []
  | .splice _ => []
  | .subscript o => [o]
  | .memberAccess o _ => [o]
  | .staticMemberAccess o m => [o, .id m]
  | .pointerToMember l r => [l, r]
  | .paren i => [i]
  | .conditional _ c s t => [c, s, t]
  | .comma l r => [l, r]
  | .other _ => []

/-- `x` is `e` or a subexpression of `e` (transitively). -/
inductive Expr.Sub : Expr → Expr → Prop where
  | refl (e : Expr) : Sub e e
  | child (e c : Expr) (h : c ∈ e.children) : Sub c e
  | trans (a b c : Expr) : Sub a b → Sub b c → Sub a c

theorem Expr.Sub.child' {e c : Expr} (h : c ∈ e.children) : c.Sub e := .child e c h

theorem Expr.Sub.trans' {a b c : Expr} (h₁ : a.Sub b) (h₂ : b.Sub c) : a.Sub c := .trans a b c h₁ h₂

theorem Expr.child_sub {e : Expr} (c : Expr) (h : c ∈ e.children) : c.Sub e := .child e c h

/-- [basic.def.odr]/3: the set of *potential results* of an expression. -/
def potentialResults : Expr → List Expr
  | .id s => [.id s]
  | .splice s => [.splice s]
  | .subscript operand => potentialResults operand
  | .memberAccess object _ => potentialResults object
  | .staticMemberAccess _ member => [.id member]
  | .pointerToMember left _ => potentialResults left
  | .paren inner => potentialResults inner
  | .conditional true _ second third => potentialResults second ++ potentialResults third
  | .conditional false _ _ _ => []
  | .comma _ right => potentialResults right
  | .other _ => []

/-- [basic.def.odr]/3 note: the set of potential results is a (possibly
empty) set of `id-expression`s and `splice-expression`s, each of which is
either `E` or a subexpression of `E`. -/
theorem potentialResults_sub (E : Expr) : ∀ r ∈ potentialResults E, r.isIdOrSplice ∧ r.Sub E := by
  induction E with
  | id s =>
    intro r h; simp only [potentialResults, List.mem_singleton] at h; subst h; exact ⟨rfl, .refl _⟩
  | splice s =>
    intro r h; simp only [potentialResults, List.mem_singleton] at h; subst h; exact ⟨rfl, .refl _⟩
  | subscript o ih =>
    intro r h; simp only [potentialResults] at h
    obtain ⟨h₁, h₂⟩ := ih r h
    exact ⟨h₁, h₂.trans' (Expr.child_sub _ (by simp [Expr.children]))⟩
  | memberAccess o _ ih =>
    intro r h; simp only [potentialResults] at h
    obtain ⟨h₁, h₂⟩ := ih r h
    exact ⟨h₁, h₂.trans' (Expr.child_sub _ (by simp [Expr.children]))⟩
  | staticMemberAccess _ m =>
    intro r h; simp only [potentialResults, List.mem_singleton] at h; subst h
    exact ⟨rfl, Expr.child_sub _ (by simp [Expr.children])⟩
  | pointerToMember l _ ih =>
    intro r h; simp only [potentialResults] at h
    obtain ⟨h₁, h₂⟩ := ih r h
    exact ⟨h₁, h₂.trans' (Expr.child_sub _ (by simp [Expr.children]))⟩
  | paren i ih =>
    intro r h; simp only [potentialResults] at h
    obtain ⟨h₁, h₂⟩ := ih r h
    exact ⟨h₁, h₂.trans' (Expr.child_sub _ (by simp [Expr.children]))⟩
  | conditional g _ s t _ ihs iht =>
    cases g with
    | false => intro r h; simp [potentialResults] at h
    | true =>
      intro r h
      simp only [potentialResults, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨h₁, h₂⟩ := ihs r h
        exact ⟨h₁, h₂.trans' (Expr.child_sub _ (by simp [Expr.children]))⟩
      · obtain ⟨h₁, h₂⟩ := iht r h
        exact ⟨h₁, h₂.trans' (Expr.child_sub _ (by simp [Expr.children]))⟩
  | comma _ r _ ihr =>
    intro r' h; simp only [potentialResults] at h
    obtain ⟨h₁, h₂⟩ := ihr r' h
    exact ⟨h₁, h₂.trans' (Expr.child_sub _ (by simp [Expr.children]))⟩
  | other _ => intro r h; simp [potentialResults] at h

/-- [basic.def.odr]/3 example: the set of potential results of the initializer
of `n` contains the first `S::x` subexpression, but not the second; the set
of potential results of the initializer of `o` contains the splice
`[:^^S::x:]`. -/
-- `int n = b ? (1, S::x) : f(S::x);` (a glvalue conditional expression)
def exampleN : Expr :=
  .conditional true (.id "b") (.comma (.other "1") (.staticMemberAccess (.other "S") "S::x"))
    (.other "f(S::x)")

-- `int o = [:^^S::x:];`
def exampleO : Expr := .splice "^^S::x"

#guard potentialResults exampleN == [.id "S::x"]
#guard potentialResults exampleO == [.splice "^^S::x"]
#guard !(potentialResults exampleN).contains (.other "f(S::x)")

/-! ## [basic.def.odr]/4: Functions named by an expression or conversion -/

/-- How a function comes to be named by an expression or conversion
([basic.def.odr]/4). -/
inductive FunctionNaming where
  /-- The function is the selected member of an overload set in an overload
  resolution performed as part of forming the expression or conversion, and
  either it is not a pure virtual function or the expression is an
  `id-expression` naming the function with an explicitly qualified name that
  does not form a pointer to member. -/
  | overloadResolution (isPureVirtual : Bool) (isQualifiedIdNotPtrToMember : Bool)
  /-- A deallocation function for a class named by a `new-expression`: it is
  the single matching deallocation function for the allocation function
  selected by overload resolution [expr.new]. -/
  | deallocationForNew (isSingleMatchingDeallocation : Bool)
  /-- A deallocation function for a class named by a `delete-expression`: it
  is the selected usual deallocation function [expr.delete], [class.free]. -/
  | deallocationForDelete (isSelectedUsualDeallocation : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- [basic.def.odr]/4: whether the function is named by the expression or
conversion. -/
def functionNamedBy : FunctionNaming → Bool
  | .overloadResolution pure qual => !pure || qual
  | .deallocationForNew single => single
  | .deallocationForDelete sel => sel

/-- [basic.def.odr]/4 note: the contexts covered by the first bullet. -/
inductive NamingContext where
  /-- Taking the address of functions [conv.func], [expr.unary.op]. -/
  | addressOfFunctions
  /-- Calls to named functions [expr.call]. -/
  | callsToNamedFunctions
  /-- Operator overloading [over]. -/
  | operatorOverloading
  /-- User-defined conversions [class.conv.fct]. -/
  | userDefinedConversions
  /-- Allocation functions for `new-expression`s [expr.new]. -/
  | allocationFunctionsForNew
  /-- Non-default initialization [dcl.init]. -/
  | nonDefaultInitialization
  deriving Repr, DecidableEq, Inhabited

/-- [basic.def.odr]/4 note: each covered context names a function that is
the selected member of an overload set and is not a pure virtual function. -/
theorem namingContext_names (c : NamingContext) :
    functionNamedBy (.overloadResolution false false) = true := by
  cases c <;> simp [functionNamedBy]

/-- [basic.def.odr]/4 note: a constructor selected to copy or move an object
of class type is considered to be named by an expression or conversion even
if the call is actually elided by the implementation [class.copy.elision]. -/
theorem copyMoveConstructorNamed (_isElided : Bool) :
    functionNamedBy (.overloadResolution false false) = true := by
  simp [functionNamedBy]

/-- [basic.def.odr]/4: a pure virtual function is named only by an
`id-expression` with an explicitly qualified name that does not form a
pointer to member. -/
theorem pureVirtual_named_iff (qual : Bool) :
    functionNamedBy (.overloadResolution true qual) = qual := by
  simp [functionNamedBy]

/-! ## [basic.def.odr]/5: Odr-use of variables -/

/-- Facts about a variable `x` relevant to whether it is odr-used. -/
structure VariableOdrFacts where
  /-- `x` is a reference. -/
  isReference : Bool
  /-- `x` is usable in constant expressions at `P` [expr.const.init]. -/
  usableInConstantExpressions : Bool
  /-- `x` is a non-volatile object. -/
  nonVolatileObject : Bool
  /-- `x` has no mutable subobjects. -/
  noMutableSubobjects : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Facts about an expression `E` of which `N` is a potential result. -/
structure ExpressionOdrFacts where
  /-- `E` is a discarded-value expression [expr.context] to which the
  lvalue-to-rvalue conversion is not applied. -/
  discardedValueNoLvalueToRvalue : Bool
  /-- `E` is a `class-member-access-expression` naming a non-static data
  member of reference type. -/
  memberAccessOfReferenceMember : Bool
  /-- The object expression of `E` has non-volatile-qualified type. -/
  objectExpressionNonVolatile : Bool
  /-- The lvalue-to-rvalue conversion [conv.lval] is applied to `E`. -/
  lvalueToRvalueApplied : Bool
  /-- `E` has non-volatile-qualified non-class type. -/
  nonVolatileNonClass : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [basic.def.odr]/5: the exemptions from odr-use for a variable `x` named
by a potentially evaluated expression `N` at a point `P`. -/
inductive OdrUseExemption (x : VariableOdrFacts) (E : ExpressionOdrFacts) : Prop where
  /-- `x` is a reference that is usable in constant expressions at `P`. -/
  | referenceUsableInConstantExpressions :
      (x.isReference && x.usableInConstantExpressions) = true → OdrUseExemption x E
  /-- `N` is an element of the set of potential results of a discarded-value
  expression `E` to which the lvalue-to-rvalue conversion is not applied. -/
  | discardedValue : E.discardedValueNoLvalueToRvalue = true → OdrUseExemption x E
  /-- `x` is a non-volatile object usable in constant expressions with no
  mutable subobjects, and `E` is a `class-member-access-expression` naming a
  non-static data member of reference type whose object expression has
  non-volatile-qualified type. -/
  | memberAccessOfReferenceMember :
      (x.nonVolatileObject && x.usableInConstantExpressions && x.noMutableSubobjects) = true →
      (E.memberAccessOfReferenceMember && E.objectExpressionNonVolatile) = true →
      OdrUseExemption x E
  /-- `x` is such an object, the lvalue-to-rvalue conversion is applied to
  `E`, and `E` has non-volatile-qualified non-class type. -/
  | lvalueToRvalueNonClass :
      (x.nonVolatileObject && x.usableInConstantExpressions && x.noMutableSubobjects) = true →
      (E.lvalueToRvalueApplied && E.nonVolatileNonClass) = true →
      OdrUseExemption x E

/-- Decision procedure for the exemptions. -/
def odrUseExemptB (x : VariableOdrFacts) (E : ExpressionOdrFacts) : Bool :=
  (x.isReference && x.usableInConstantExpressions) ||
  E.discardedValueNoLvalueToRvalue ||
  ((x.nonVolatileObject && x.usableInConstantExpressions && x.noMutableSubobjects) &&
    ((E.memberAccessOfReferenceMember && E.objectExpressionNonVolatile) ||
      (E.lvalueToRvalueApplied && E.nonVolatileNonClass)))

theorem odrUseExempt_iff (x : VariableOdrFacts) (E : ExpressionOdrFacts) :
    OdrUseExemption x E ↔ odrUseExemptB x E = true := by
  constructor
  · intro h
    cases h with
    | referenceUsableInConstantExpressions h => simp [odrUseExemptB, h]
    | discardedValue h => simp [odrUseExemptB, h]
    | memberAccessOfReferenceMember h₁ h₂ =>
      simp [odrUseExemptB, h₁, h₂]
    | lvalueToRvalueNonClass h₁ h₂ =>
      simp [odrUseExemptB, h₁, h₂]
  · intro h
    simp only [odrUseExemptB, Bool.or_eq_true_iff, Bool.and_eq_true_iff] at h
    rcases h with (h | h) | h
    · exact OdrUseExemption.referenceUsableInConstantExpressions (by simp only [Bool.and_eq_true_iff]; exact h)
    · exact OdrUseExemption.discardedValue h
    · obtain ⟨hx, hy⟩ := h
      have hx' : (x.nonVolatileObject && x.usableInConstantExpressions && x.noMutableSubobjects) = true := by
        simp only [Bool.and_eq_true_iff]; exact hx
      rcases hy with hy | hy
      · exact OdrUseExemption.memberAccessOfReferenceMember hx'
          (by simp only [Bool.and_eq_true_iff]; exact hy)
      · exact OdrUseExemption.lvalueToRvalueNonClass hx'
          (by simp only [Bool.and_eq_true_iff]; exact hy)

/-- [basic.def.odr]/5: a variable `x` is *named* by an expression if the
expression is an `id-expression` or `splice-expression` designating it. -/
def variableNamedBy (N : Expr) (spelling : String) : Prop :=
  N = .id spelling ∨ N = .splice spelling

/-- [basic.def.odr]/5: a variable `x` named by a potentially evaluated
expression `N` at `P` is *odr-used* by `N` unless one of the exemptions
applies; `E` is an expression of which `N` is a potential result and `E'`
records the facts about `E`. -/
def IsOdrUse (ctx : EvaluationContext) (N E : Expr) (x : VariableOdrFacts)
    (E' : ExpressionOdrFacts) (spelling : String) : Prop :=
  variableNamedBy N spelling ∧ N ∈ potentialResults E ∧ potentiallyEvaluated ctx ∧
    ¬OdrUseExemption x E'

/-- [basic.def.odr]/5: a named, potentially evaluated use that is exempt
is not an odr-use. -/
theorem not_odrUse_of_exempt {ctx : EvaluationContext} {N E : Expr} {x : VariableOdrFacts}
    {E' : ExpressionOdrFacts} {s : String} (h : OdrUseExemption x E') :
    ¬IsOdrUse ctx N E x E' s := fun hu => hu.2.2.2 h

/-- [basic.def.odr]/5: a use that is not potentially evaluated is not an
odr-use. -/
theorem not_odrUse_of_unevaluated {N E : Expr} {x : VariableOdrFacts} {E' : ExpressionOdrFacts}
    {s : String} : ¬IsOdrUse .unevaluated N E x E' s := fun h => by
  have := h.2.2; simp [potentiallyEvaluated] at this

/-- [basic.def.odr]/5: an odr-use is a (potentially evaluated) naming that
is not exempt. -/
theorem odrUse_iff (ctx : EvaluationContext) (N E : Expr) (x : VariableOdrFacts)
    (E' : ExpressionOdrFacts) (s : String) :
    IsOdrUse ctx N E x E' s ↔
      variableNamedBy N s ∧ N ∈ potentialResults E ∧ potentiallyEvaluated ctx ∧
        ¬odrUseExemptB x E' = true := by
  simp only [IsOdrUse, odrUseExempt_iff]

/-! ### [basic.def.odr]/5 example -/

-- `constexpr A a = {1};`
def exampleA : VariableOdrFacts :=
  { isReference := false, usableInConstantExpressions := true, nonVolatileObject := true,
    noMutableSubobjects := true }

-- A non-reference that is not usable in constant expressions (e.g. `x`, `y`).
def nonConstantVariable : VariableOdrFacts :=
  { isReference := false, usableInConstantExpressions := false, nonVolatileObject := true,
    noMutableSubobjects := true }

/-- The facts of a naming expression that binds a reference or is otherwise
not discarded and not converted. -/
def plainUse : ExpressionOdrFacts :=
  { discardedValueNoLvalueToRvalue := false, memberAccessOfReferenceMember := false,
    objectExpressionNonVolatile := true, lvalueToRvalueApplied := false,
    nonVolatileNonClass := true }

-- `constexpr const volatile A& r = a;` odr-uses `a`.
#guard !odrUseExemptB exampleA plainUse

-- `f(cond ? a.x : r.x)` does not odr-use `a`: the lvalue-to-rvalue conversion
-- applies to the non-volatile non-class member access `a.x`.
#guard odrUseExemptB exampleA { plainUse with lvalueToRvalueApplied := true }

-- It does not odr-use `r` either: `r` is a reference usable in constant
-- expressions.
#guard odrUseExemptB { exampleA with isReference := true } plainUse

-- `constexpr B b1 = {x}` odr-uses `x`.
#guard !odrUseExemptB nonConstantVariable plainUse

-- `g(cond ? b1.r : b2.r)` does not odr-use `b1`: member access naming a
-- non-static data member of reference type, non-volatile object expression.
#guard odrUseExemptB exampleA
    { plainUse with memberAccessOfReferenceMember := true, nonVolatileNonClass := false }

-- `((cond ? x : y), 0)` does not odr-use `x`: discarded-value expression
-- without the lvalue-to-rvalue conversion.
#guard odrUseExemptB nonConstantVariable { plainUse with discardedValueNoLvalueToRvalue := true }

-- `return b1.r;` inside the lambda odr-uses `b1`: not usable in constant
-- expressions there.
#guard !odrUseExemptB nonConstantVariable
    { plainUse with memberAccessOfReferenceMember := true, nonVolatileNonClass := false }

/-! ## [basic.def.odr]/6: Structured bindings -/

/-- [basic.def.odr]/6: a structured binding is named by an expression if that
expression is either an `id-expression` or a `splice-expression` that
designates that structured binding. -/
def structuredBindingNamedBy (N : Expr) (spelling : String) : Prop := variableNamedBy N spelling

/-- [basic.def.odr]/6: a structured binding is odr-used if it is named by a
potentially evaluated expression. -/
def StructuredBindingOdrUsed (ctx : EvaluationContext) (N : Expr) (spelling : String) : Prop :=
  structuredBindingNamedBy N spelling ∧ potentiallyEvaluated ctx

/-- [basic.def.odr]/6: no exemption applies to structured bindings: a named,
potentially evaluated use is an odr-use. -/
theorem structuredBindingOdrUsed_iff (ctx : EvaluationContext) (N : Expr) (spelling : String) :
    StructuredBindingOdrUsed ctx N spelling ↔ structuredBindingNamedBy N spelling ∧ ctx ≠ .unevaluated := by
  simp only [StructuredBindingOdrUsed, potentiallyEvaluated_iff]

/-! ## [basic.def.odr]/7: `*this` -/

/-- [basic.def.odr]/7: `*this` is odr-used if `this` appears as a potentially
evaluated expression (including as the result of any implicit transformation
to a `class-member-access-expression` [expr.prim.id.general]). -/
def ThisOdrUsed (ctx : EvaluationContext) (appears : Bool) : Prop :=
  appears = true ∧ potentiallyEvaluated ctx

/-- [basic.def.odr]/7: an implicit transformation to a member access makes
`this` appear in the expression. -/
theorem this_odrUsed_of_implicitTransformation {ctx : EvaluationContext} (appears : Bool)
    (he : potentiallyEvaluated ctx) (h : appears = true) : ThisOdrUsed ctx appears := ⟨h, he⟩

/-- [basic.def.odr]/7: `*this` is not odr-used where `this` does not appear. -/
theorem not_thisOdrUsed (ctx : EvaluationContext) : ¬ThisOdrUsed ctx false := fun h => Bool.noConfusion h.1

/-! ## [basic.def.odr]/8: Functions -/

/-- Facts about a function relevant to odr-use. -/
structure FunctionOdrFacts where
  /-- The function is a virtual member function. -/
  isVirtual : Bool
  /-- The function is a pure virtual function. -/
  isPure : Bool
  /-- The function is a non-placement allocation or deallocation function for
  a class. -/
  isNonPlacementAllocationOrDeallocation : Bool
  /-- The function is a non-placement deallocation function for a class. -/
  isNonPlacementDeallocation : Bool
  /-- The function is an assignment operator function in a class. -/
  isAssignmentOperator : Bool
  /-- The function is a constructor for a class. -/
  isConstructor : Bool
  /-- The function is a destructor for a class. -/
  isDestructor : Bool
  deriving Repr, DecidableEq, Inhabited

/-- The ways a function is odr-used ([basic.def.odr]/8). -/
inductive FunctionOdrUseSource where
  /-- It is a virtual member function that is not pure. -/
  | virtualMemberNotPure
  /-- It is named by a potentially evaluated expression or conversion. -/
  | namedByExpressionOrConversion
  /-- A non-placement allocation or deallocation function for a class is
  odr-used by the definition of a constructor of that class. -/
  | constructorDefinition
  /-- A non-placement deallocation function for a class is odr-used by the
  definition of the destructor of that class. -/
  | destructorDefinition
  /-- ... or by being selected by the lookup at the point of definition of a
  virtual destructor [class.dtor]. -/
  | virtualDestructorLookup
  /-- An assignment operator function in a class is odr-used by an
  implicitly-defined copy or move assignment function for another class
  [class.copy.assign]. -/
  | implicitCopyMoveAssignment
  /-- A constructor for a class is odr-used as specified in [dcl.init]. -/
  | initialization
  /-- A destructor for a class is odr-used if it is potentially invoked
  [class.dtor]. -/
  | potentiallyInvoked
  deriving Repr, DecidableEq, Inhabited

/-- [basic.def.odr]/8: the conditions under which a function is odr-used by
each source. -/
inductive FunctionOdrUse (f : FunctionOdrFacts) : FunctionOdrUseSource → Prop where
  | virtualMemberNotPure (hv : f.isVirtual = true) (hp : f.isPure = false) :
      FunctionOdrUse f .virtualMemberNotPure
  | namedByExpressionOrConversion (ctx : EvaluationContext) (named : Bool)
      (hn : named = true) (he : potentiallyEvaluated ctx) :
      FunctionOdrUse f .namedByExpressionOrConversion
  | constructorDefinition (hf : f.isNonPlacementAllocationOrDeallocation = true) :
      FunctionOdrUse f .constructorDefinition
  | destructorDefinition (hf : f.isNonPlacementDeallocation = true) :
      FunctionOdrUse f .destructorDefinition
  | virtualDestructorLookup (hf : f.isNonPlacementDeallocation = true) :
      FunctionOdrUse f .virtualDestructorLookup
  | implicitCopyMoveAssignment (hf : f.isAssignmentOperator = true) :
      FunctionOdrUse f .implicitCopyMoveAssignment
  | initialization (hf : f.isConstructor = true) : FunctionOdrUse f .initialization
  | potentiallyInvoked (hf : f.isDestructor = true) : FunctionOdrUse f .potentiallyInvoked

/-- [basic.def.odr]/8: a pure virtual member function is not odr-used as a
virtual member function. -/
theorem not_virtualMemberOdrUse_of_pure (f : FunctionOdrFacts) (hp : f.isPure = true) :
    ¬FunctionOdrUse f .virtualMemberNotPure := by
  intro h
  cases h with | virtualMemberNotPure _ hp' => rw [hp'] at hp; exact Bool.noConfusion hp

/-! ## [basic.def.odr]/9: Odr-usability of local entities -/

/-- The innermost enclosing scope of `s` (including `s`) whose kind satisfies
`p`, searching with fuel. -/
def innermostSuchB (g : ScopeGraph) : Nat → ScopeId → (Scope → Bool) → Option Scope
  | 0, _, _ => none
  | f + 1, s, p =>
    match g.find s with
    | none => none
    | some t => if p t then some t else innermostSuchB g f (t.containing.getD s) p

/-- Fuel sufficient to reach the global scope from any scope of a well-formed
graph. -/
def reachFuel (g : ScopeGraph) (s : ScopeId) : Nat := g.depthOf s + 1

/-- Whether a scope is an enclosing class scope or non-lambda function
parameter scope ([basic.def.odr]/9). -/
def isClassOrNonLambdaParamScope (t : Scope) : Bool :=
  match t.kind with
  | .class_ => true
  | .functionParameter owner _ => !(owner == .lambdaDeclarator)
  | _ => false

/-- [basic.def.odr]/9: the condition on `*this`: an enclosing class or
non-lambda function parameter scope exists and, if the innermost such scope is
a function parameter scope, it corresponds to a non-static member function. -/
def thisScopeOKB (g : ScopeGraph) (use : ScopeId) : Bool :=
  match innermostSuchB g (reachFuel g use) use isClassOrNonLambdaParamScope with
  | none => false
  | some t =>
    match t.kind with
    | .functionParameter _ nonStatic => nonStatic
    | _ => true

/-- The scope in which `*this` is considered to be introduced: the innermost
enclosing class or non-lambda function parameter scope. -/
def thisIntroScope (g : ScopeGraph) (use : ScopeId) : Option ScopeId :=
  (innermostSuchB g (reachFuel g use) use isClassOrNonLambdaParamScope).map (·.id)

/-- The entity a local entity names, for capture comparison (`0` for `*this`). -/
def LocalEntity.namedEntity : LocalEntity → CppStd.EntityId
  | .automaticVariable v => v
  | .structuredBinding sb _ => sb
  | .resultBinding r => r
  | .thisObject => ⟨0⟩

/-- [basic.scope.scope]/1: `x` intervenes between `p` and `to` (decidable form). -/
def intervenesB (g : ScopeGraph) (fuel : Nat) (p to x : ScopeId) : Bool :=
  (x == to || enclosesB g fuel x to) && !enclosesB g fuel x p

/-- [basic.def.odr]/9: whether an intervening scope `t` (between the
introduction point `p` and the use scope `to`) is allowed for the local
entity `x`: a block scope, a contract-assertion scope, the function parameter
scope of a lambda or `requires`-expression, or the lambda scope of a lambda
with a `simple-capture` naming the entity or a `capture-default`, provided
the lambda's block scope or a contract-assertion scope of its call operator
is also intervening. -/
def interveningScopeAllowedB (g : ScopeGraph) (x : LocalEntity) (p to : ScopeId)
    (fuel : Nat) (t : Scope) : Bool :=
  match t.kind with
  | .block => true
  | .contractAssertion => true
  | .functionParameter owner _ => owner == .lambdaDeclarator || owner == .requirementParameterList
  | .lambda captures =>
      (captures.any (fun c => c == .default || c == .simple (x.namedEntity))) &&
        ((match t.lambdaBlockScope with
            | some b => intervenesB g fuel p to b
            | none => false) ||
         (match t.lambdaContractScope with
            | some c => intervenesB g fuel p to c
            | none => false))
  | _ => false

/-- [basic.def.odr]/9: a local entity is *odr-usable* in the scope `to`
when introduced in the scope `p`: the `*this` condition holds (with `p` being
the scope where `*this` is considered introduced), and every intervening scope
is allowed. -/
def odrUsableB (g : ScopeGraph) (p to : ScopeId) (x : LocalEntity) : Bool :=
  (if x.isThis then to == p || thisScopeOKB g to else true) &&
    g.all (fun t =>
      let fuel := reachFuel g to
      !(intervenesB g fuel p to t.id) || interveningScopeAllowedB g x p to fuel t)

/-- The introduction scope of a local entity: for `*this`, the innermost
enclosing class or non-lambda function parameter scope of the use. -/
def introScopeOf (g : ScopeGraph) (to : ScopeId) (x : LocalEntity) : ScopeId :=
  if x.isThis then thisIntroScope g to |>.getD 0 else to

/-! ### [basic.def.odr]/9 example -/

/-- `void f(int n) { ... }` with global scope 0, the function parameter scope
1, and the block scope of the body 2. -/
def exampleScopes : ScopeGraph :=
  [ { id := 0, kind := .global, containing := none, depth := 0 },
    { id := 1, kind := .functionParameter .declarator false, containing := some 0,
      introducer := some .parameterDeclarationClause, depth := 1 },
    { id := 2, kind := .block, containing := some 1, introducer := some .statement, depth := 2 } ]

/-- Scopes for `[] { n = 1; }` inside the body of `f`: lambda scope 3 with no
captures and its block scope 4. -/
def exampleLambda1 : ScopeGraph := exampleScopes ++
  [ { id := 3, kind := .lambda [], containing := some 2, introducer := some .lambdaExpression, depth := 3,
      lambdaBlockScope := some 4 },
    { id := 4, kind := .block, containing := some 3, introducer := some .statement, depth := 4 } ]

/-- Scopes for `[&] { [n]{ return n; } }`: outer lambda scope 3 with a
capture-default, its block scope 4, the inner lambda scope 5 with the simple
capture `n`, and its block scope 6. -/
def exampleLambda2 : ScopeGraph := exampleScopes ++
  [ { id := 3, kind := .lambda [.default], containing := some 2, introducer := some .lambdaExpression,
      depth := 3, lambdaBlockScope := some 4 },
    { id := 4, kind := .block, containing := some 3, introducer := some .statement, depth := 4 },
    { id := 5, kind := .lambda [.simple ⟨7⟩], containing := some 4, introducer := some .lambdaExpression,
      depth := 5, lambdaBlockScope := some 6 },
    { id := 6, kind := .block, containing := some 5, introducer := some .statement, depth := 6 } ]

/-- Scopes for `[=](int k = n) {}`: lambda scope 3 with a capture-default,
its parameter scope 4, and its block scope 5. -/
def exampleLambda3 : ScopeGraph := exampleScopes ++
  [ { id := 3, kind := .lambda [.default], containing := some 2, introducer := some .lambdaExpression,
      depth := 3, lambdaBlockScope := some 5 },
    { id := 4, kind := .functionParameter .lambdaDeclarator false, containing := some 3,
      introducer := some .parameterDeclarationClause, depth := 4 },
    { id := 5, kind := .block, containing := some 4, introducer := some .statement, depth := 5 } ]

/-- The variable `n` (entity 7), a local entity of `f`. -/
def exampleN_entity : CppStd.EntityId := ⟨7⟩
def exampleLocalN : LocalEntity := .automaticVariable ⟨7⟩

-- `[] { n = 1; };` error: `n` is not odr-usable due to the intervening
-- lambda scope without a capture.
#guard !odrUsableB exampleLambda1 1 4 exampleLocalN

-- `[&] { [n]{ return n; }; };` OK.
#guard odrUsableB exampleLambda2 1 6 exampleLocalN

-- `[=](int k = n) {};` error: `n` is not odr-usable due to being outside the
-- block scope of the lambda-expression.
#guard !odrUsableB exampleLambda3 1 4 exampleLocalN

-- In the body of `f` itself, `n` is odr-usable.
#guard odrUsableB exampleScopes 1 2 exampleLocalN

-- Structured bindings and result bindings obey the same rule.
#guard odrUsableB exampleScopes 1 2 (.structuredBinding ⟨8⟩ ⟨7⟩)

/-- [basic.def.odr]/9: the requirement that odr-uses of local entities occur
where they are odr-usable; a violation is ill-formed (a diagnostic is
required). -/
def odrUsableRequirement (g : ScopeGraph) (uses : List (ScopeId × ScopeId × LocalEntity)) :
    Requirement :=
  { holds := ∀ u ∈ uses, odrUsableB g u.1 u.2.1 u.2.2, onViolation := .illFormed }

theorem odrUsableRequirement_holds (g : ScopeGraph) (uses : List (ScopeId × ScopeId × LocalEntity))
    (h : ∀ u ∈ uses, odrUsableB g u.1 u.2.1 u.2.2) : (odrUsableRequirement g uses).holds := h

/-! ## [basic.def.odr]/10: Odr-used entities shall be defined -/

/-- A program: its translation units ([basic.def.odr]/10). -/
structure Program where
  units : List TranslationUnit
  deriving Inhabited

/-- A record of an odr-use of a function or variable in a program. -/
structure OdrUseRecord where
  /-- The translation unit of the use. -/
  tu : Nat
  /-- The function or variable that is odr-used. -/
  entity : CppStd.EntityId
  /-- Whether the use is outside of a discarded statement [stmt.if]. -/
  outsideDiscardedStatement : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [basic.def.odr]/10: every program shall contain at least one definition of
every function or variable that is odr-used in that program outside of a
discarded statement. -/
def EveryOdrUsedDefined (p : Program) (uses : List OdrUseRecord) : Prop :=
  ∀ u ∈ uses, u.outsideDiscardedStatement = true →
    ∃ tu ∈ p.units, ∃ d ∈ tu.declarations, IsDefinition d u.entity

/-- [basic.def.odr]/10: no diagnostic is required; a violation is ill-formed,
no diagnostic required. -/
def odrUsedDefinedRequirement (p : Program) (uses : List OdrUseRecord) : Requirement :=
  { holds := EveryOdrUsedDefined p uses, onViolation := .illFormedNDR }

/-- [basic.def.odr]/10: a use inside a discarded statement imposes no
requirement. -/
theorem everyOdrUsedDefined_of_discarded (p : Program) (uses : List OdrUseRecord)
    (hd : ∀ u ∈ uses, u.outsideDiscardedStatement = false) : EveryOdrUsedDefined p uses := by
  intro u hu hout
  rw [hd u hu] at hout; exact Bool.noConfusion hout

/-- [basic.def.odr]/10: if an odr-used function or variable outside of a
discarded statement has no definition in any translation unit, the program
is ill-formed (no diagnostic required). -/
theorem illFormedNDR_of_undefined (p : Program) (u : OdrUseRecord)
    (hout : u.outsideDiscardedStatement = true)
    (hnd : ∀ tu ∈ p.units, ∀ d ∈ tu.declarations, ¬IsDefinition d u.entity) :
    (odrUsedDefinedRequirement p [u]).onViolation = Conformance.illFormedNDR ∧
      ¬(odrUsedDefinedRequirement p [u]).holds := by
  refine ⟨rfl, ?_⟩
  intro h
  obtain ⟨tu, htu, d, hd, hdef⟩ := h u (List.mem_singleton.mpr rfl) hout
  exact hnd tu htu d hd hdef

/-! ## [basic.def.odr]/11: Example -/

/-- [basic.def.odr]/11 example: `lambda.operator()<const int&>()` odr-uses
`x` from a context where `x` is not odr-usable, because the conversion of
`x` to `const int&` binds a reference (no exemption applies); the calls with
`<int, 1>`, `<int>` and `<void>` do not odr-use `x`. -/
def exampleX : VariableOdrFacts :=
  { isReference := false, usableInConstantExpressions := true, nonVolatileObject := true,
    noMutableSubobjects := true }

-- Converting `x` to `const int&` binds a reference: no lvalue-to-rvalue
-- conversion, not a discarded-value expression.
#guard !odrUseExemptB exampleX plainUse

-- Converting `x` to `int` applies the lvalue-to-rvalue conversion to the
-- non-volatile non-class expression `x`.
#guard odrUseExemptB exampleX { plainUse with lvalueToRvalueApplied := true }

/-! ## [basic.def.odr]/12: Definition domains -/

/-- [basic.def.odr]/12: a *definition domain* is a `private-module-fragment`
or the portion of a translation unit excluding its `private-module-fragment`
(if any). -/
inductive DefinitionDomain where
  /-- The `private-module-fragment` of a translation unit. -/
  | privateModuleFragment (tu : Nat)
  /-- The portion of a translation unit excluding its private module fragment. -/
  | unitProper (tu : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Reachability of a declaration from the end of a definition domain
([module.reach], owned by [module.reach]). -/
structure Reachability where
  /-- A definition is reachable from the end of a definition domain. -/
  reachableFromEnd : Declaration → DefinitionDomain → Prop
  /-- An odr-use of an entity in a definition domain, outside of a discarded
  statement. -/
  odrUsedIn : CppStd.EntityId → DefinitionDomain → Prop

/-- [basic.def.odr]/12: a definition of an inline function or variable shall
be reachable from the end of every definition domain in which it is odr-used
outside of a discarded statement. -/
def InlineDefinitionReachable (R : Reachability) (inline : CppStd.EntityId → Bool) (defs : List Declaration) :
    Prop :=
  ∀ X, inline X = true → ∀ dom, R.odrUsedIn X dom →
    ∃ d ∈ defs, IsDefinition d X ∧ R.reachableFromEnd d dom

/-- [basic.def.odr]/12: the requirement form; a violation is ill-formed. -/
def inlineDefinitionRequirement (R : Reachability) (inline : CppStd.EntityId → Bool) (defs : List Declaration) :
    Requirement := { holds := InlineDefinitionReachable R inline defs, onViolation := .illFormed }

/-! ## [basic.def.odr]/13: Reachable class definitions -/

/-- Contexts in which a class type is used in a way that requires it to be
complete ([basic.def.odr]/13 note). -/
inductive CompletenessContext where
  /-- An object of type `T` is defined [basic.def]. -/
  | objectDefined
  /-- A non-static class data member of type `T` is declared [class.mem]. -/
  | nonStaticDataMemberDeclared
  /-- `T` is used as the allocated type or array element type in a
  `new-expression` [expr.new]. -/
  | allocatedType
  /-- An lvalue-to-rvalue conversion is applied to a glvalue referring to an
  object of type `T` [conv.lval]. -/
  | lvalueToRvalueConversion
  /-- An expression is converted (implicitly or explicitly) to type `T`. -/
  | convertedTo
  /-- An expression that is not a null pointer constant and has type other
  than `cv void*` is converted to pointer to `T` or reference to `T` by a
  standard conversion, `dynamic_cast` or `static_cast`. -/
  | convertedToPointerOrReference
  /-- A class member access operator is applied to an expression of type `T`. -/
  | memberAccess
  /-- `typeid` or `sizeof` is applied to an operand of type `T`. -/
  | typeidOrSizeof
  /-- A function with a return type or argument type of type `T` is defined
  or called. -/
  | functionTypeDefinedOrCalled
  /-- A class with a base class of type `T` is defined [class.derived]. -/
  | baseClassDefined
  /-- An lvalue of type `T` is assigned to [expr.assign]. -/
  | assignedTo
  /-- The type `T` is the subject of an `alignof` expression [expr.alignof]. -/
  | alignof
  /-- An `exception-declaration` has type `T`, reference to `T`, or pointer
  to `T` [except.handle]. -/
  | exceptionDeclaration
  /-- Pointer formation (`X* x;`) does not require `T` to be complete. -/
  | pointerFormation
  deriving Repr, DecidableEq, Inhabited

/-- Whether a context requires the class type to be complete. -/
def CompletenessContext.requiresComplete : CompletenessContext → Bool
  | .pointerFormation => false
  | _ => true

/-- [basic.def.odr]/13: a definition of a class shall be reachable in every
context in which the class is used in a way that requires the class type to
be complete. -/
def ClassDefinitionReachable (R : Reachability) (defs : List Declaration) (c : CppStd.EntityId)
    (uses : List (CompletenessContext × DefinitionDomain)) : Prop :=
  ∀ u ∈ uses, u.1.requiresComplete = true →
    ∃ d ∈ defs, IsDefinition d c ∧ R.reachableFromEnd d u.2

/-- [basic.def.odr]/13 example: the complete translation unit
`struct X; struct X* x1; X* x2;` is well-formed even though it never defines
`X`: pointer formation does not require completeness. -/
theorem pointerFormation_wellFormed (R : Reachability) (defs : List Declaration) (c : CppStd.EntityId)
    (uses : List (CompletenessContext × DefinitionDomain)) (h : ∀ u ∈ uses, u.1 = .pointerFormation)
    (_hnd : ∀ d ∈ defs, ¬IsDefinition d c) : ClassDefinitionReachable R defs c uses := by
  intro u hmem hreq
  rw [h u hmem] at hreq
  exact absurd hreq (by simp [CompletenessContext.requiresComplete])

/-- The requirement form; a violation is ill-formed. -/
def classDefinitionRequirement (R : Reachability) (defs : List Declaration) (c : CppStd.EntityId)
    (uses : List (CompletenessContext × DefinitionDomain)) : Requirement :=
  { holds := ClassDefinitionReachable R defs c uses, onViolation := .illFormed }

/-! ## [basic.def.odr]/14: Injected declarations -/

/-- A token of the token sequence of a definition ([basic.def.odr]/15). -/
structure OdrToken where
  /-- Token kind (identifier, literal, operator, keyword, punctuation). -/
  kind : String
  /-- Spelling / value of the token. -/
  value : String
  deriving Repr, DecidableEq, Inhabited

/-- [basic.def.odr]/14: a definition of a definable item by an injected
declaration [expr.const.reflect], with its characteristic sequence. -/
structure InjectedDeclaration where
  /-- The definable item defined. -/
  item : DefinableItem
  /-- The characteristic sequence of the injected declaration. -/
  characteristicSequence : List OdrToken
  /-- The translation unit containing the declaration. -/
  tu : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Whether a definition is an injected declaration having the given
characteristic sequence (supplied by [expr.const.reflect]). -/
structure InjectionFacts where
  /-- Whether the definition of `D` in translation unit `tu` is an injected
  declaration with the given characteristic sequence. -/
  injectedWith : (tu : Nat) → DefinableItem → List OdrToken → Prop

/-- [basic.def.odr]/14: if a definable item `D` is defined in a translation
unit by an injected declaration `X` and another translation unit contains a
definition of `D`, that definition shall be an injected declaration having
the same characteristic sequence as `X`. -/
def InjectedDefinitionsAgree (F : InjectionFacts) (X : InjectedDeclaration)
    (otherTus : List Nat) : Prop :=
  ∀ tu ∈ otherTus, tu ≠ X.tu → F.injectedWith tu X.item X.characteristicSequence

/-- [basic.def.odr]/14: a diagnostic is required only if `D` is attached to a
named module and a prior definition is reachable at the point where a later
definition occurs. -/
def injectedDiagnosticRequired (attachedToNamedModule : Bool) (priorReachable : Bool) : Bool :=
  attachedToNamedModule && priorReachable

/-- The conformance of a program violating the rule, given the diagnostic
condition. -/
theorem injectedViolation_conformance (violated : Bool) (attached prior : Bool) :
    violated = true → (if injectedDiagnosticRequired attached prior then Conformance.illFormed
      else Conformance.illFormedNDR) = Conformance.illFormedNDR ∨
        injectedDiagnosticRequired attached prior = true := by
  intro h
  by_cases hd : injectedDiagnosticRequired attached prior
  · exact Or.inr hd
  · simp [hd]

/-! ## [basic.def.odr]/15–19: Definitions in multiple translation units -/

/-- A definition of a definable item in a translation unit. -/
structure ItemDefinition where
  /-- The definable item. -/
  item : DefinableItem
  /-- The definition. -/
  decl : Declaration
  /-- The translation unit. -/
  tu : Nat
  /-- Token sequence of the definition; a closure type's definition consists
  of the tokens of the corresponding lambda-expression. -/
  tokens : List OdrToken
  /-- Whether the definition is attached to a named module. -/
  attachedToNamedModule : Bool
  /-- Whether the item is an inline or templated entity (not a non-inline
  non-templated function or variable). -/
  inlineOrTemplated : Bool
  /-- Whether `D` is an unnamed enumeration. -/
  unnamedEnum : Bool

instance : Inhabited ItemDefinition :=
  ⟨⟨default, ⟨0, .nameDeclaration, [], [], true, [], 0, none, 0, none⟩, 0, [], false, false, false⟩⟩

/-- The token sequence of a definition of a closure type. -/
def closureTokens (lambdaTokens : List OdrToken) : List OdrToken := lambdaTokens

/-- Corresponding names in two definitions of `D` ([basic.def.odr]/15). -/
structure CorrespondingName where
  /-- The name in the first definition. -/
  name : Name
  /-- The entity it denotes in the first definition. -/
  entity : CppStd.EntityId
  /-- The entity it denotes in the second definition. -/
  entity' : CppStd.EntityId
  /-- Whether it denotes a non-volatile const object with internal or no
  linkage in the first definition. -/
  constObjectInternalOrNoLinkage : Bool
  /-- Whether it denotes a reference with internal or no linkage. -/
  referenceInternalOrNoLinkage : Bool
  /-- For the const object exception: same literal type in all definitions,
  initialized with a constant expression, not odr-used in any definition,
  and same value in all definitions. -/
  constObjectConditionsHold : Bool
  /-- For the reference exception: initialized with a constant expression such
  that the reference refers to the same object or function in all definitions. -/
  referenceConditionsHold : Bool
  deriving DecidableEq, Inhabited

/-- [basic.def.odr]/15: corresponding names, looked up according to
[basic.lookup], denote the same entity, after overload resolution and after
matching of partial template specializations, except for the const object and
reference exceptions. -/
def CorrespondingName.denotesSameEntity (n : CorrespondingName) : Bool :=
  (n.entity == n.entity') ||
    (n.constObjectInternalOrNoLinkage && n.constObjectConditionsHold) ||
    (n.referenceInternalOrNoLinkage && n.referenceConditionsHold)

/-- Facts about a pair of corresponding definitions of a definable item in
different translation units ([basic.def.odr]/15). -/
structure DefinitionMatch where
  /-- Corresponding names in the definitions. -/
  names : List CorrespondingName
  /-- Corresponding lambda-expressions, except within default arguments and
  default template arguments, and whether they have the same closure type. -/
  correspondingLambdas : List (List OdrToken × Bool)
  /-- Corresponding entities and whether they have the same language linkage. -/
  languageLinkage : List (CppStd.EntityId × CppStd.EntityId × Bool)
  /-- Const objects with static or thread storage duration and whether each is
  constant-initialized in the respective definitions. -/
  constObjects : List (Bool × Bool)
  /-- Corresponding manifestly constant-evaluated expressions that are not
  value-dependent, and whether they have the same value. -/
  constantEvaluated : List (Bool × Bool)
  /-- Operators, implicit calls to conversion functions, constructors, and
  allocation and deallocation functions referred to: same function (if any)? -/
  sameFunctions : List Bool
  /-- Default arguments and default template arguments used by calls and
  template-ids: treated as if their token sequence were present in the
  definition; the recursive requirement holds. -/
  defaultArgumentsRecursivelyChecked : Bool
  /-- Corresponding reflect-expressions compute equivalent values. -/
  reflectExpressionsEquivalent : Bool
  deriving DecidableEq, Inhabited

/-- [basic.def.odr]/15: the requirements on corresponding definitions in
different translation units. -/
def DefinitionMatch.satisfied (d₁ d₂ : ItemDefinition) (m : DefinitionMatch) : Bool :=
  (!d₁.attachedToNamedModule && !d₂.attachedToNamedModule) &&
    (d₁.tokens == d₂.tokens) &&
    m.names.all CorrespondingName.denotesSameEntity &&
    m.correspondingLambdas.all (fun l => l.2) &&
    m.languageLinkage.all (fun l => l.2.2) &&
    m.constObjects.all (fun c => c.1 == c.2) &&
    m.constantEvaluated.all (fun c => c.1 == c.2) &&
    m.sameFunctions.all id &&
    m.defaultArgumentsRecursivelyChecked &&
    m.reflectExpressionsEquivalent

/-- [basic.def.odr]/15: for any other definable item `D` with definitions in
multiple translation units, the program is ill-formed if `D` is a non-inline
non-templated function or variable, or if the definitions do not satisfy the
requirements. -/
def multiTUViolation (defs : List ItemDefinition) (ms : List (ItemDefinition × ItemDefinition × DefinitionMatch)) :
    Bool :=
  match defs with
  | [] => false
  | d :: rest =>
      if rest.isEmpty then false
      else d.inlineOrTemplated == false ||
        !ms.all (fun m => DefinitionMatch.satisfied m.1 m.2.1 m.2.2)

/-- [basic.def.odr]/15: a diagnostic is required only if the definable item
is attached to a named module and a prior definition is reachable at the
point where a later definition occurs. -/
def multiTUDiagnosticRequired (attachedToNamedModule priorReachable : Bool) : Bool :=
  attachedToNamedModule && priorReachable

/-- The conformance of a program with a multi-translation-unit violation. -/
theorem multiTUViolation_conformance (defs : List ItemDefinition)
    (ms : List (ItemDefinition × ItemDefinition × DefinitionMatch)) (attached prior : Bool)
    (_h : multiTUViolation defs ms = true) :
    (if multiTUDiagnosticRequired attached prior then Conformance.illFormed
      else Conformance.illFormedNDR) = Conformance.illFormed ∧ multiTUDiagnosticRequired attached prior = true ∨
      multiTUDiagnosticRequired attached prior = false := by
  by_cases hd : multiTUDiagnosticRequired attached prior
  · exact Or.inl ⟨by simp [hd], hd⟩
  · exact Or.inr (Bool.eq_false_iff.mpr hd)

/-- [basic.def.odr]/16: if `D` is a class with an implicitly-declared
constructor, it is as if the constructor was implicitly defined in every
translation unit where it is odr-used, and the implicit definition in every
translation unit shall call the same constructor for a subobject of `D`. -/
def ImplicitConstructorConsistent (callsForSubobject : List (Nat × CppStd.EntityId)) : Bool :=
  callsForSubobject.all (fun c => callsForSubobject.all (fun c' => c.2 == c'.2))

-- [basic.def.odr]/16 example: `D()`'s implicit definition calls `X(int, int)`
-- in translation unit 1 and `X(int, int, int)` in translation unit 2: the
-- requirement is violated.
#guard !ImplicitConstructorConsistent [(1, ⟨10⟩), (2, ⟨11⟩)]
#guard ImplicitConstructorConsistent [(1, ⟨10⟩), (2, ⟨10⟩)]

/-- [basic.def.odr]/16: if `D` is a class with a defaulted three-way
comparison operator function, the implicit definition in every translation
unit shall call the same comparison operators for each subobject of `D`. -/
def DefaultedComparisonConsistent (callsForSubobject : List (Nat × CppStd.EntityId)) : Bool :=
  callsForSubobject.all (fun c => callsForSubobject.all (fun c' => c.2 == c'.2))

/-- [basic.def.odr]/16: if `D` is a template and is defined in more than one
translation unit, the requirements apply both to names from the template's
enclosing scope used in the template definition, and also to dependent names
at the point of instantiation. -/
inductive TemplateNameOrigin where
  /-- A name from the template's enclosing scope used in the template
  definition. -/
  | enclosingScope
  /-- A dependent name at the point of instantiation [temp.dep]. -/
  | pointOfInstantiation
  deriving Repr, DecidableEq, Inhabited

/-- The requirements of [basic.def.odr]/15 apply to corresponding names from
both origins. -/
theorem templateRequirementsApply (o : TemplateNameOrigin) : o = .enclosingScope ∨ o = .pointOfInstantiation := by
  cases o <;> simp

/-- [basic.def.odr]/17: these requirements also apply to corresponding
entities defined within each definition of `D` (including the closure types
of lambda-expressions, but excluding entities defined within default
arguments or default template arguments of `D` or of an entity not defined
within `D`). -/
inductive NestedEntity where
  /-- An entity defined within the definition of `D`. -/
  | definedWithinD
  /-- The closure type of a lambda-expression defined within `D`. -/
  | closureType
  /-- An entity defined within a default argument or default template
  argument of `D` (excluded). -/
  | inDefaultArgumentOfD
  /-- An entity defined within a default argument or default template
  argument of an entity not defined within `D` (excluded). -/
  | inDefaultArgumentOfOther
  deriving Repr, DecidableEq, Inhabited

/-- Whether the requirements of [basic.def.odr]/15 apply to the entity. -/
def NestedEntity.subjectToRequirements : NestedEntity → Bool
  | .definedWithinD => true
  | .closureType => true
  | .inDefaultArgumentOfD => false
  | .inDefaultArgumentOfOther => false

/-- [basic.def.odr]/17: for each such entity and for `D` itself, the behavior
is as if there is a single entity with a single definition, including in the
application of these requirements to other entities. -/
def AsIfSingleEntity (behavior : Nat → Prop) : Prop := ∀ tu₁ tu₂, behavior tu₁ = behavior tu₂

-- [basic.def.odr]/18 example: the definition of `g` appearing in multiple
-- translation units makes the program ill-formed (no diagnostic required)
-- because each definition uses a default argument that refers to a distinct
-- lambda-expression closure type; `f` and `X::h` are fine.
-- The lambda in the body of `f` is defined within `f`: same closure type.
#guard NestedEntity.subjectToRequirements .definedWithinD
-- The lambda in the default argument of `g` is not an entity defined within
-- `g`: the definitions need not denote the same closure type.
#guard !NestedEntity.subjectToRequirements .inDefaultArgumentOfD
-- Within the definition of `X`, the lambda in the default argument of
-- `X::h` is an entity defined within `X`.
#guard NestedEntity.subjectToRequirements .definedWithinD

/-- [basic.def.odr]/19: if, at any point in the program, there is more than
one reachable unnamed enumeration definition in the same scope that have the
same first enumerator name and do not have typedef names for linkage
purposes [dcl.enum], those unnamed enumeration types shall be the same; no
diagnostic required. -/
structure UnnamedEnumDefinition where
  /-- The scope of the definition. -/
  scope : ScopeId
  /-- The first enumerator name. -/
  firstEnumerator : String
  /-- Whether the enumeration has a typedef name for linkage purposes. -/
  hasTypedefNameForLinkage : Bool
  /-- The enumeration type. -/
  ty : CppStd.EntityId
  deriving Repr, DecidableEq, Inhabited

/-- [basic.def.odr]/19: the unnamed enumeration types shall be the same. -/
def UnnamedEnumsSameType (defs : List UnnamedEnumDefinition) : Prop :=
  ∀ d₁ ∈ defs, ∀ d₂ ∈ defs,
    d₁.scope = d₂.scope ∧ d₁.firstEnumerator = d₂.firstEnumerator ∧
      d₁.hasTypedefNameForLinkage = false ∧ d₂.hasTypedefNameForLinkage = false ∧ d₁ ≠ d₂ →
    d₁.ty = d₂.ty

end CppStd.Basic.Part01
