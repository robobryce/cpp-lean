import CppStd.Core
import CppStd.LibIntro.Part01.Library

/-!
# [description.general], [structure]: method of description

Draft: `source/lib-intro.tex`, subclauses [description.general] and
[structure.elements]–[structure.see.also].
-/

namespace CppStd.LibIntro.Part01

/-! ## [description.general]/1 -/

/-! ## [description.general]/1 -/

/-- What [structure] and [conventions] describe ([description.general]/1). -/
inductive DescriptionSubclause where
  /-- [structure]: the structure of each library clause. -/
  | structure : DescriptionSubclause
  /-- [conventions]: other editorial conventions. -/
  | conventions : DescriptionSubclause
  deriving Repr, DecidableEq, Inhabited

/-- The subclause labels of this unit belonging to [structure] (with
[structure] itself first) and to [conventions] (with [conventions] first). -/
def structureLabels : List String :=
  ["structure", "structure.elements", "structure.summary", "structure.requirements",
   "structure.specifications", "structure.see.also"]

def conventionsLabels : List String :=
  ["conventions", "conventions.general", "expos.only.entity", "type.descriptions",
   "type.descriptions.general", "enumerated.types", "bitmask.types", "character.seq",
   "character.seq.general", "byte.strings", "multibyte.strings", "customization.point.object",
   "alg.func.obj", "functions.within.classes", "objects.within.classes", "freestanding.item"]

/-- [description.general]/1: the two subclauses of [description] are
[structure] and [conventions]. -/
theorem description_subclauses_complete :
    libIntroLabels.filter ("description".toList.isPrefixOf ·.toList) =
      ["description", "description.general"] ∧
    ["structure", "conventions"].all (· ∈ libIntroLabels) = true := by decide

/-- The labels under [structure] in this unit are exactly the structural
subclauses, in draft order. -/
theorem structureLabels_complete :
    libIntroLabels.filter ("structure".toList.isPrefixOf ·.toList) = structureLabels := by decide

/-- The labels under [conventions] in this unit are exactly the convention
subclauses, in draft order. -/
theorem conventionsLabels_complete :
    libIntroLabels.filter ("conventions".toList.isPrefixOf ·.toList) =
      ["conventions", "conventions.general"] ∧
    libIntroLabels.filter (fun l => l ∈ conventionsLabels) = conventionsLabels := by
  decide

/-- [structure] has five subclauses; [conventions] has fifteen. -/
theorem structureLabels_length : structureLabels.length = 6 := rfl
theorem conventionsLabels_length : conventionsLabels.length = 16 := rfl

/-! ## [structure.elements]: Elements -/

/-- [structure.elements]/1: the elements each library clause contains, as
applicable (items that do not apply are omitted). -/
inductive ClauseElement where
  /-- Summary. -/
  | summary : ClauseElement
  /-- Requirements. -/
  | requirements : ClauseElement
  /-- Detailed specifications. -/
  | detailedSpecifications : ClauseElement
  /-- References to the C standard library. -/
  | cStandardLibraryReferences : ClauseElement
  deriving Repr, DecidableEq, Inhabited

/-- The elements in the order the draft lists them. -/
def clauseElements : List ClauseElement :=
  [.summary, .requirements, .detailedSpecifications, .cStandardLibraryReferences]

/-- [structure.elements]/1: the elements of a clause are a (possibly empty)
subset of the list above; items that do not apply are omitted. -/
def ClauseElements (es : List ClauseElement) : Prop :=
  (∀ e ∈ es, e ∈ clauseElements) ∧ es.Nodup

/-- The full list is a valid list of clause elements. -/
example : ClauseElements clauseElements := ⟨fun _ h => h, by decide⟩

/-- The empty list (nothing applies) is a valid list of clause elements. -/
example : ClauseElements [] := ⟨fun _ h => absurd h (by simp), by simp⟩

/-! ## [structure.summary]: Summary -/

/-- [structure.summary]/2: kinds of library entities included in the summary
and the detailed specifications. -/
inductive SummarizedEntity where
  /-- Macros. -/
  | macro : SummarizedEntity
  /-- Values. -/
  | value : SummarizedEntity
  /-- Types and alias templates. -/
  | typeOrAliasTemplate : SummarizedEntity
  /-- Classes and class templates. -/
  | classOrClassTemplate : SummarizedEntity
  /-- Functions and function templates. -/
  | functionOrFunctionTemplate : SummarizedEntity
  /-- Objects and variable templates. -/
  | objectOrVariableTemplate : SummarizedEntity
  /-- Concepts. -/
  | concept : SummarizedEntity
  deriving Repr, DecidableEq, Inhabited

/-- The seven kinds in draft order. -/
def summarizedEntities : List SummarizedEntity :=
  [.macro, .value, .typeOrAliasTemplate, .classOrClassTemplate,
   .functionOrFunctionTemplate, .objectOrVariableTemplate, .concept]

/-- [structure.summary]/2: the contents of a summary (and of the detailed
specifications) is a list of entities of the listed kinds. -/
structure Summary where
  /-- The synopsis of the category. -/
  synopsis : List String
  /-- The first-level subclauses introduced, each with the headers it
  specifies and the entities each header provides. -/
  subclauses : List (String × List (String × List SummarizedEntity))
  deriving Repr, DecidableEq, Inhabited

/-- [structure.summary]/1: every entity of a summary is of a listed kind. -/
def Summary.wellFormed (s : Summary) : Prop :=
  ∀ sc ∈ s.subclauses, ∀ hd ∈ sc.2, ∀ e ∈ hd.2, e ∈ summarizedEntities

/-- Every summary listing entities of the listed kinds is well-formed. -/
theorem Summary.wellFormed_of_sub (s : Summary)
    (h : ∀ sc ∈ s.subclauses, ∀ hd ∈ sc.2, hd.2 ⊆ summarizedEntities) :
    s.wellFormed := by
  intro sc hsc hd hhd e he
  exact h sc hsc hd hhd he

/-! ## [structure.requirements]: Requirements -/

/-- [structure.requirements]/1: the kinds of extensions a C++ program makes
to the standard library, on which requirements are imposed. -/
inductive Extension where
  /-- Template arguments. -/
  | templateArguments : Extension
  /-- Derived classes. -/
  | derivedClasses : Extension
  /-- Containers, iterators and algorithms that meet an interface convention
  or model a concept. -/
  | interfaceConvention : Extension
  deriving Repr, DecidableEq, Inhabited

/-- A requirement of the library: the extension kind it constrains and the
condition that shall be met by the program ([structure.requirements]/1). -/
structure LibraryRequirement where
  /-- The extension being constrained. -/
  extension : Extension
  /-- The condition that shall be met. -/
  holds : Prop
  /-- Violation renders the program ill-formed. -/
  onViolation : Conformance := .illFormed
  deriving Inhabited

/-- A requirement is met by a program if its condition holds. -/
def LibraryRequirement.met (r : LibraryRequirement) : Prop := r.holds

/-- [structure.requirements]/2: the string and iostream components express
operations required of template arguments through the class template
`char_traits` ([char.traits]). -/
def charTraitsComponents : List String := ["strings", "input.output"]

/-- [structure.requirements]/3: an interface convention requirement stated as
a well-defined expression. -/
structure ExpressionRequirement where
  /-- The expression, e.g. `++x` for an object `x` of the class. -/
  expression : String
  /-- What is required of it, e.g. `is defined`. -/
  requirement : String
  deriving Repr, DecidableEq, Inhabited

/-- [structure.requirements]/3: whether the operator is a member is
unspecified; the requirement is on the expression, not on a member function. -/
def ExpressionRequirement.membernessUnspecified (r : ExpressionRequirement) :
    BehaviorClass := .unspecified

/-- [structure.requirements]/4: every set of well-defined expression
requirements has either a named concept or a table. -/
inductive RequirementPresentation where
  /-- A named concept. -/
  | namedConcept (name : String) : RequirementPresentation
  /-- A table specifying an initial set of valid expressions and their
  semantics. -/
  | table (rows : List ExpressionRequirement) : RequirementPresentation
  deriving Repr, DecidableEq, Inhabited

/-- Well-defined expression requirements for a type used with a generic
algorithm ([structure.requirements]/4). -/
structure ValidExpressions where
  /-- How the requirements are presented. -/
  presentation : RequirementPresentation
  /-- Additional prose semantic requirements. -/
  semantics : List ExpressionRequirement := []
  deriving Repr, DecidableEq, Inhabited

/-- Every presentation is a named concept or a table. -/
def RequirementPresentation.isSome : RequirementPresentation → Bool
  | .namedConcept _ => true
  | .table _ => true

/-- [structure.requirements]/4: a generic algorithm is described in terms of
the valid expressions for its template type parameters. -/
structure GenericAlgorithm where
  /-- Name of the algorithm ([algorithms]). -/
  name : String
  /-- Its template type parameters. -/
  params : List String
  /-- The well-defined expression requirements used for each parameter. -/
  validExpressions : String → ValidExpressions
  /-- Each parameter is described in terms of its valid expressions. -/
  described : ∀ p ∈ params, (validExpressions p).presentation.isSome = true := by
    intro p _
    cases h : validExpressions p with
    | mk _ _ => rfl

theorem RequirementPresentation.namedConcept_or_table (p : RequirementPresentation) :
    (∃ n, p = .namedConcept n) ∨ (∃ rows, p = .table rows) := by
  cases p <;> simp

/-- [structure.requirements]/5: the typographical convention for naming
requirements. -/
inductive NamedRequirement where
  /-- Italic name with the `Cpp17` prefix: a set of well-defined expression
  requirements typically presented in tabular form, possibly with prose
  semantic requirements. -/
  | cpp17 (name : String) : NamedRequirement
  /-- Constant-width name: a library concept presented as a concept definition
  ([temp.concept]), possibly with additional prose semantic requirements. -/
  | concept (name : String) : NamedRequirement
  deriving Repr, DecidableEq, Inhabited

/-- The spelling of a named requirement as written in the draft. -/
def NamedRequirement.spelling : NamedRequirement → String
  | .cpp17 n => "Cpp17" ++ n
  | .concept n => n

/-- Example of [structure.requirements]/5: *Destructible*
(Table [cpp17.destructible]) and `destructible` ([concept.destructible]). -/
def destructibleCpp17 : NamedRequirement := .cpp17 "Destructible"
def destructibleConcept : NamedRequirement := .concept "destructible"

#guard destructibleCpp17.spelling = "Cpp17Destructible"
#guard destructibleConcept.spelling = "destructible"

/-- A requirement named in constant-width type is a library concept. -/
theorem NamedRequirement.isConcept_iff {r : NamedRequirement} :
    (∃ n, r = .concept n) ↔ ∀ n, r ≠ .cpp17 n := by
  cases r <;> simp

/-- [structure.requirements]/7: semantic requirements presented as code
specify equivalence to the code, not the implementation. -/
structure EquivalenceSpec where
  /-- The construct being specified. -/
  construct : String
  /-- The code sequence it is equivalent to. -/
  code : String
  /-- The specification constrains observable behavior, not the
  implementation: any implementation with the same observable behavior is
  equivalent. -/
  observableOnly : Bool := true
  deriving Repr, Inhabited

/-- [structure.requirements]/7: the construct is required to be equivalent
to the code; any implementation with the same observable behavior meets
the requirement. -/
def EquivalenceSpec.satisfiedBy (e : EquivalenceSpec) (observable : String → Prop) : Prop :=
  observable e.construct ↔ observable e.code

/-- [structure.requirements]/8: required operations of a concept need not be
total; some arguments may make the required semantics fail. The example:
`<` of `totally_ordered` on NaNs. A floating-point-like value. -/
inductive FPValue where
  /-- A finite number. -/
  | num (n : Int) : FPValue
  /-- Not a number. -/
  | nan : FPValue
  /-- Positive infinity. -/
  | inf : FPValue
  /-- Negative infinity. -/
  | negInf : FPValue
  deriving Repr, DecidableEq, Inhabited

/-- IEEE-like `operator<` : every comparison involving NaN is false. -/
def fpLt : FPValue → FPValue → Bool
  | .nan, _ => false
  | _, .nan => false
  | .num a, .num b => decide (a < b)
  | .num _, .inf => true
  | .inf, .num _ => false
  | .negInf, .num _ => true
  | .num _, .negInf => false
  | .negInf, .inf => true
  | .inf, .negInf => false
  | .inf, .inf => false
  | .negInf, .negInf => false

/-- IEEE-like `operator==`. -/
def fpEq : FPValue → FPValue → Bool
  | .nan, _ => false
  | _, .nan => false
  | .num a, .num b => a == b
  | .inf, .inf => true
  | .negInf, .negInf => true
  | _, _ => false

/-- Semantic requirement of `totally_ordered` ([concept.totallyordered]):
for any a, b, exactly one of `a < b`, `b < a`, `a == b` holds. -/
def TotalOrderSemantics (lt eq : FPValue → FPValue → Bool) : Prop :=
  ∀ a b, ((lt a b && !lt b a && !eq a b) : Bool) ||
    ((lt b a && !lt a b && !eq a b) : Bool) || ((eq a b && !lt a b && !lt b a) : Bool)

/-- The required `<` of `totally_ordered` does not meet the semantics on NaNs. -/
theorem not_totalOrderSemantics_fpLt : ¬ TotalOrderSemantics fpLt fpEq := by
  intro h
  have := h .nan .nan
  simp [fpLt, fpEq] at this

/-- `<` on `FPValue` still satisfies the semantics whenever neither operand is
NaN. -/
theorem totalOrderSemantics_fpLt_of_not_nan {a b : FPValue} (ha : a ≠ .nan) (hb : b ≠ .nan) :
    ((fpLt a b && !fpLt b a && !fpEq a b) : Bool) ||
    ((fpLt b a && !fpLt a b && !fpEq a b) : Bool) || ((fpEq a b && !fpLt a b && !fpLt b a) : Bool) := by
  cases a <;> cases b <;> simp_all [fpLt, fpEq, decide_eq_true_eq] <;> omega
/-- [structure.requirements]/8: a required operation of a concept is
*non-total* if some arguments make its required semantics fail. -/
def RequiredOperation.NonTotal {α : Type} (op : α → α → Bool)
    (semantics : (α → α → Bool) → Prop) : Prop :=
  ¬ semantics op

/-- `fpLt` is a non-total required operation for `totalOrderSemantics`. -/
example : RequiredOperation.NonTotal fpLt (TotalOrderSemantics · fpEq) :=
  not_totalOrderSemantics_fpLt

/-- [structure.requirements]/9: a declaration may impose requirements through
its associated constraints ([temp.constr.decl]). -/
structure ConstrainedDeclaration where
  /-- The declaration's associated constraints. -/
  associatedConstraints : List NamedRequirement
  deriving Repr, DecidableEq, Inhabited

/-- [structure.requirements]/9: when the associated constraints refer to a
concept, that concept's semantic constraints are imposed on uses of the
declaration. -/
def ConstrainedDeclaration.imposes (d : ConstrainedDeclaration) (c : NamedRequirement)
    (semantic : NamedRequirement → Prop) : Prop :=
  c ∈ d.associatedConstraints → semantic c

/-- Semantic constraints of every concept in the associated constraints are
imposed. -/
theorem ConstrainedDeclaration.imposes_all (d : ConstrainedDeclaration)
    (semantic : NamedRequirement → Prop) :
    (∀ c ∈ d.associatedConstraints, semantic c) →
    ∀ c, d.imposes c semantic := by
  intro h c hc; exact h c hc

/-! ## [structure.specifications]: Detailed specifications -/

/-- [structure.specifications]/1: the elements of a detailed specification. -/
inductive DetailedSpecElement where
  /-- Name and brief description. -/
  | nameAndDescription : DetailedSpecElement
  /-- Synopsis: class definition or function declaration. -/
  | synopsis : DetailedSpecElement
  /-- Restrictions on template arguments, if any. -/
  | templateArgumentRestrictions : DetailedSpecElement
  /-- Description of class invariants. -/
  | classInvariants : DetailedSpecElement
  /-- Description of function semantics. -/
  | functionSemantics : DetailedSpecElement
  deriving Repr, DecidableEq, Inhabited

/-- The elements in draft order. -/
def detailedSpecElements : List DetailedSpecElement :=
  [.nameAndDescription, .synopsis, .templateArgumentRestrictions, .classInvariants,
   .functionSemantics]

/-- [structure.specifications]/2: the order in which class member functions
are described (as appropriate; items that do not apply are omitted). -/
inductive MemberFunctionKind where
  /-- Constructors and destructor. -/
  | ctorDtor : MemberFunctionKind
  /-- Copying, moving and assignment functions. -/
  | copyMoveAssign : MemberFunctionKind
  /-- Comparison operator functions. -/
  | comparison : MemberFunctionKind
  /-- Modifier functions. -/
  | modifier : MemberFunctionKind
  /-- Observer functions. -/
  | observer : MemberFunctionKind
  /-- Operators and other non-member functions. -/
  | operatorsAndNonMember : MemberFunctionKind
  deriving Repr, DecidableEq, Inhabited

/-- Position of a kind in the order of [structure.specifications]/2. -/
def MemberFunctionKind.order : MemberFunctionKind → Nat
  | .ctorDtor => 0 | .copyMoveAssign => 1 | .comparison => 2
  | .modifier => 3 | .observer => 4 | .operatorsAndNonMember => 5

/-- Distinct kinds have distinct positions. -/
theorem MemberFunctionKind.order_inj {a b : MemberFunctionKind} :
    a.order = b.order → a = b := by
  cases a <;> cases b <;> simp_all [MemberFunctionKind.order]

/-- [structure.specifications]/2: a description of a class's member functions
lists them in this order. -/
def MemberFunctions.inOrder : List MemberFunctionKind → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => (a.order < b.order) && inOrder (b :: l)

/-- The complete list in draft order is in order. -/
example : MemberFunctions.inOrder
    [.ctorDtor, .copyMoveAssign, .comparison, .modifier, .observer, .operatorsAndNonMember] := by
  decide

/-- A class without comparison operators omits them and remains in order. -/
example : MemberFunctions.inOrder [.ctorDtor, .copyMoveAssign, .modifier, .observer] := by
  decide

/-- A list in order stays in order when its head is dropped. -/
theorem MemberFunctions.inOrder_tail {a : MemberFunctionKind} {l : List MemberFunctionKind}
    (h : inOrder (a :: l) = true) : inOrder l = true := by
  cases l with
  | nil => rfl
  | cons b l' => simp [inOrder] at h; exact h.2

/-- In an ordered list every later element has a larger position. -/
theorem MemberFunctions.lt_order_of_mem : ∀ {l : List MemberFunctionKind} {a x : MemberFunctionKind},
    inOrder (a :: l) = true → x ∈ l → a.order < x.order := by
  intro l
  induction l with
  | nil => intro a x h hx; cases hx
  | cons b l' ih =>
    intro a x h hx
    simp only [inOrder, Bool.and_eq_true] at h
    have hab : a.order < b.order := of_decide_eq_true h.1
    have hb : inOrder (b :: l') = true := h.2
    cases hx with
    | head => exact hab
    | tail _ hx' => have := ih hb hx'; omega

/-- In an ordered list the head is not a member of the tail. -/
theorem MemberFunctions.not_mem_of_inOrder {a : MemberFunctionKind} {l : List MemberFunctionKind}
    (h : inOrder (a :: l) = true) : a ∉ l := by
  intro hx
  have := lt_order_of_mem h hx
  omega

/-- The order is strict, so an ordered list has no duplicates. -/
theorem MemberFunctions.Nodup_of_inOrder : ∀ {fs : List MemberFunctionKind},
    inOrder fs = true → fs.Nodup := by
  intro fs
  induction fs with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    exact List.nodup_cons.mpr ⟨not_mem_of_inOrder h, ih (inOrder_tail h)⟩

/-- [structure.specifications]/3: the elements of a description of function
semantics (as appropriate; elements that do not apply are omitted). -/
inductive FunctionSemanticsElement where
  /-- `Constraints`: conditions for participation in overload resolution. -/
  | constraints : FunctionSemanticsElement
  /-- `Mandates`: conditions that, if not met, render the program ill-formed. -/
  | mandates : FunctionSemanticsElement
  /-- `Constant When`: conditions for a call to be a constant subexpression. -/
  | constantWhen : FunctionSemanticsElement
  /-- `Preconditions`: assumed to hold; violation is undefined behavior. -/
  | expects : FunctionSemanticsElement
  /-- `Hardened preconditions`: assumed to hold; see [structure.specifications]/3. -/
  | hardExpects : FunctionSemanticsElement
  /-- `Effects`: the actions performed. -/
  | effects : FunctionSemanticsElement
  /-- `Synchronization`: applicable synchronization operations. -/
  | sync : FunctionSemanticsElement
  /-- `Postconditions`: conditions established by the function. -/
  | ensures : FunctionSemanticsElement
  /-- `Result`: for a *typename-specifier* a named type, for an expression
  its type and value category. -/
  | result : FunctionSemanticsElement
  /-- `Returns`: the value(s) returned. -/
  | returns : FunctionSemanticsElement
  /-- `Throws`: exceptions thrown and the conditions causing them. -/
  | throws : FunctionSemanticsElement
  /-- `Complexity`: time and/or space complexity. -/
  | complexity : FunctionSemanticsElement
  /-- `Remarks`: additional semantic constraints. -/
  | remarks : FunctionSemanticsElement
  /-- `Error conditions`: conditions for error codes reported. -/
  | errors : FunctionSemanticsElement
  deriving Repr, DecidableEq, Inhabited

/-- The elements in draft order. -/
def functionSemanticsElements : List FunctionSemanticsElement :=
  [.constraints, .mandates, .constantWhen, .expects, .hardExpects, .effects, .sync,
   .ensures, .result, .returns, .throws, .complexity, .remarks, .errors]

/-- [structure.specifications]/3, `Constraints`: failure to meet a constraint
makes the function silently non-viable; it is not a violation. -/
theorem constraints_viable_or_not (F : FunctionSemanticsElement) (viable : Bool) :
    F = .constraints → viable = true ∨ viable = false := by
  intro _; cases viable <;> simp

/-- Consequence of failing a `Mandates` element: the program is ill-formed. -/
def mandatesViolation : Conformance := .illFormed

/-- Consequence of violating a `Preconditions` element ([defns.undefined]). -/
def expectsViolation : BehaviorClass := .undefined

/-- Kinds of implementation distinguished by [structure.specifications]/3
for hardened preconditions ([intro.compliance]). -/
inductive ImplementationKind where
  /-- A hardened implementation: contract assertions with terminating
  semantics are evaluated before any other observable side effects. -/
  | hardened : ImplementationKind
  /-- A non-hardened implementation. -/
  | nonHardened : ImplementationKind
  deriving Repr, DecidableEq, Inhabited

/-- Evaluation semantics of a contract assertion ([basic.contract.eval]). -/
inductive ContractSemantic where
  /-- Ignoring semantic. -/
  | ignore : ContractSemantic
  /-- Checking semantic. -/
  | checking : ContractSemantic
  /-- Terminating semantic. -/
  | terminating : ContractSemantic
  deriving Repr, DecidableEq, Inhabited

/-- [structure.specifications]/3, `Hardened preconditions`: in a hardened
implementation the predicates are evaluated, with a terminating semantic,
prior to any other observable side effects of the function. -/
def hardExpectsEvaluation (k : ImplementationKind) : Option ContractSemantic :=
  match k with
  | .hardened => some .terminating
  | .nonHardened => none

/-- The evaluation precedes every other observable side effect (position 0 in
the sequence of side effects of the call). -/
def hardExpectsPosition (k : ImplementationKind) : Option Nat :=
  (hardExpectsEvaluation k).map fun _ => 0

#guard hardExpectsEvaluation .hardened = some .terminating
#guard hardExpectsEvaluation .nonHardened = none

/-- [structure.specifications]/3: consequence of violating a hardened
precondition. In a non-hardened implementation, undefined behavior; in a
hardened implementation, a contract violation with a terminating semantic
(defined behavior: the program terminates). -/
def hardExpectsViolation (k : ImplementationKind) : BehaviorClass :=
  match k with
  | .hardened => .defined
  | .nonHardened => .undefined

/-- A `Result` element ([structure.specifications]/3): a named type, or the
type of an expression. -/
structure Result where
  /-- The type named or denoted. -/
  type : QualType
  /-- Description of the named type or of the expression's value. -/
  description : String
  deriving Inhabited

/-- The value category of the expression is an lvalue if the type is an
lvalue reference type, an xvalue if the type is an rvalue reference type,
and a prvalue otherwise. -/
def Result.valueCategory (r : Result) : ValueCategory :=
  match r.type.ty with
  | .reference .lvalue _ => .lvalue
  | .reference .rvalue _ => .xvalue
  | _ => .prvalue

theorem valueCategory_lvalue_iff {t : CppType} :
    (Result.valueCategory { type := .unqual (.reference .lvalue t), description := "" }) = .lvalue := rfl

theorem valueCategory_xvalue_iff {t : CppType} :
    (Result.valueCategory { type := .unqual (.reference .rvalue t), description := "" }) = .xvalue := rfl

theorem valueCategory_prvalue_of_not_reference {q : QualType} (h : q.ty.isReference = false) :
    (Result.valueCategory { type := q, description := "" }) = .prvalue := by
  cases q with | mk cv t =>
  cases t with
  | reference _ _ =>
      simp only [QualType.ty, CppType.isReference] at h; exact Bool.noConfusion h
  | _ => rfl

/-- An entity thrown by a `Throws` element. -/
structure ExceptionSpec where
  /-- The exception type. -/
  exception : QualType
  /-- The condition causing it. -/
  condition : Prop
  deriving Inhabited

/-- A complexity bound; negative formulations are read as zero
([structure.specifications]/7). -/
def normalizeComplexity (n : Int) : Int := if n < 0 then 0 else n

/-- A negative number of operations required is a requirement of zero. -/
theorem normalizeComplexity_of_neg {n : Int} (h : n < 0) : normalizeComplexity n = 0 := by
  simp [normalizeComplexity, h]

/-- A non-negative requirement is unchanged. -/
theorem normalizeComplexity_of_nonneg {n : Int} (h : 0 ≤ n) : normalizeComplexity n = n := by
  simp [normalizeComplexity]
  omega

/-- [structure.specifications]/8: complexity requirements are upper bounds. -/
def MeetsComplexity (actual bound : Int) : Prop := actual ≤ bound

/-- Better complexity meets the requirements. -/
theorem MeetsComplexity_of_better {actual better bound : Int} (h : actual ≤ better)
    (hb : MeetsComplexity better bound) : MeetsComplexity actual bound :=
  Int.le_trans h hb

/-- Zero operations meet any non-negative bound. -/
theorem meetsComplexity_zero {bound : Int} (h : 0 ≤ bound) : MeetsComplexity 0 bound := by
  simp [MeetsComplexity, h]

/-- An error condition of an `Error conditions` element
([structure.specifications]/9): a condition, an explanation, and the
`enum class errc` constant it is reported as ([syserr]). -/
structure ErrorCondition where
  /-- The condition under which the function may fail. -/
  condition : String
  /-- A suitable explanation. -/
  explanation : String
  /-- The `errc` constant reporting the failure. -/
  errc : String
  deriving Repr, DecidableEq, Inhabited

/-- [structure.specifications]/3: a complete description of function
semantics; omitted elements are `none`/`[]`. -/
structure FunctionSpec where
  /-- `Constraints`. -/
  constraints : Option Prop := none
  /-- `Mandates`. -/
  mandates : Option Prop := none
  /-- `Constant When`. -/
  constantWhen : Option Prop := none
  /-- `Preconditions`. -/
  expects : List Prop := []
  /-- `Hardened preconditions`. -/
  hardExpects : List Prop := []
  /-- `Effects`. -/
  effects : Option Prop := none
  /-- `Synchronization`. -/
  sync : Option Prop := none
  /-- `Postconditions`. -/
  ensures : Option Prop := none
  /-- `Result`. -/
  result : Option Result := none
  /-- `Returns`. -/
  returns : Option Prop := none
  /-- `Throws`. -/
  throws : List ExceptionSpec := []
  /-- `Complexity`, as a bound on operations. -/
  complexity : Option Int := none
  /-- `Remarks`. -/
  remarks : List Prop := []
  /-- `Error conditions`. -/
  errors : List ErrorCondition := []
  deriving Inhabited

/-- Conjunction of two optional conditions; `none` is neutral. -/
def optAnd (a b : Option Prop) : Option Prop :=
  match a, b with
  | none, b => b
  | a, none => a
  | some a, some b => some (a ∧ b)

#guard (optAnd none none).isNone
#guard (optAnd (some True) none).isSome

theorem optAnd_isSome_iff {a b : Option Prop} :
    (optAnd a b).isSome = true ↔ a.isSome = true ∨ b.isSome = true := by
  cases a <;> cases b <;> simp [optAnd]

@[simp] theorem optAnd_none_left (b : Option Prop) : optAnd none b = b := rfl
@[simp] theorem optAnd_none_right (a : Option Prop) : optAnd a none = a := by
  cases a <;> rfl
@[simp] theorem optAnd_some_some (a b : Prop) : optAnd (some a) (some b) = some (a ∧ b) := rfl

/-- First non-empty list; used where a `Throws`/`Error conditions` element
supersedes the one of the code sequence. -/
def orElseList (a b : List α) : List α := if a.isEmpty then b else a

theorem orElseList_left {a b : List α} (h : a ≠ []) : orElseList a b = a := by
  simp [orElseList, h]

theorem orElseList_right {a b : List α} (h : a = []) : orElseList a b = b := by
  simp [orElseList, h]

/-- First defined optional element; an element of `F` supersedes the code's. -/
def optOr (a b : Option α) : Option α := a <|> b

@[simp] theorem optOr_none (b : Option α) : optOr none b = b := rfl

@[simp] theorem optOr_some (a : α) (b : Option α) : optOr (some a) b = some a := rfl

/-- [structure.specifications]/6: "Equivalent to". If `F`'s semantics says
its effects are equivalent to a code sequence whose invocations have
semantics `code`, the effective elements of `F` are as computed here. -/
def FunctionSpec.equivalentTo (F code : FunctionSpec) : FunctionSpec :=
  { F with
    constraints := optAnd F.constraints code.constraints
    mandates := optAnd F.mandates code.mandates
    constantWhen := code.constantWhen
    expects := code.expects
    hardExpects := code.hardExpects
    effects := code.effects
    sync := code.sync
    ensures := optOr F.ensures code.ensures
    result := code.result
    returns := optOr F.returns code.returns
    throws := orElseList F.throws code.throws
    complexity := optOr F.complexity code.complexity
    remarks := code.remarks
    errors := orElseList F.errors code.errors }

/-- `F`'s `Constraints` are logically imposed prior to the equivalent-to
semantics: they are conjoined with those of the code sequence. -/
theorem equivalentTo_constraints_both {F code : FunctionSpec} (c d : Prop)
    (hc : F.constraints = some c) (hd : code.constraints = some d) :
    (F.equivalentTo code).constraints = some (c ∧ d) := by
  simp [FunctionSpec.equivalentTo, hc, hd]

/-- `F`'s `Mandates` are likewise imposed in addition to those of the code. -/
theorem equivalentTo_mandates_both {F code : FunctionSpec} (c d : Prop)
    (hc : F.mandates = some c) (hd : code.mandates = some d) :
    (F.equivalentTo code).mandates = some (c ∧ d) := by
  simp [FunctionSpec.equivalentTo, hc, hd]

/-- If the code sequence has no `Constraints`, the effective constraints are
`F`'s. -/
theorem equivalentTo_constraints_code_none {F code : FunctionSpec} (h : code.constraints = none) :
    (F.equivalentTo code).constraints = F.constraints := by
  simp [FunctionSpec.equivalentTo, h]

/-- `F`'s `Returns` element specifies the value returned. -/
theorem equivalentTo_returns_of_F {F code : FunctionSpec} (r : Prop) (h : F.returns = some r) :
    (F.equivalentTo code).returns = some r := by simp [FunctionSpec.equivalentTo, h]

/-- If `F` has no `Returns` element, a non-`void` return is specified by the
`return` statements of the code sequence. -/
theorem equivalentTo_returns_code_of_F_none {F code : FunctionSpec} (h : F.returns = none) :
    (F.equivalentTo code).returns = code.returns := by simp [FunctionSpec.equivalentTo, h]

/-- `F`'s `Throws`, `Postconditions` and `Complexity` elements supersede any
occurrences of those elements in the code sequence. -/
theorem equivalentTo_supersedes {F code : FunctionSpec} :
    (F.equivalentTo code).throws = orElseList F.throws code.throws ∧
    (F.equivalentTo code).ensures = optOr F.ensures code.ensures ∧
    (F.equivalentTo code).complexity = optOr F.complexity code.complexity := by
  simp [FunctionSpec.equivalentTo]

/-- If `F` specifies `Throws`, the code's exceptions are superseded. -/
theorem equivalentTo_throws_of_F {F code : FunctionSpec} (h : F.throws ≠ []) :
    (F.equivalentTo code).throws = F.throws := by
  simp only [FunctionSpec.equivalentTo]
  exact orElseList_left h

/-- If `F` specifies `Complexity`, the code's complexity is superseded. -/
theorem equivalentTo_complexity_of_F {F code : FunctionSpec} (n : Int) (h : F.complexity = some n) :
    (F.equivalentTo code).complexity = some n := by simp [FunctionSpec.equivalentTo, h]

/-- The effects, preconditions and remarks are those of the code sequence. -/
theorem equivalentTo_effects_of_code {F code : FunctionSpec} :
    (F.equivalentTo code).effects = code.effects ∧ (F.equivalentTo code).expects = code.expects ∧
    (F.equivalentTo code).hardExpects = code.hardExpects := by
  simp [FunctionSpec.equivalentTo]

/-- A function whose semantics are given only as "Equivalent to" code
(`F` without any element) has exactly the code's semantics. -/
theorem equivalentTo_noElements {code : FunctionSpec} :
    (FunctionSpec.mk none none none [] [] none none none none none [] none [] []).equivalentTo code =
      code := by
  simp [FunctionSpec.equivalentTo, orElseList]

/-- [structure.specifications]/7: replacement and handler functions have a
*default behavior* (a definition provided by the implementation) and a
*required behavior* (the semantics of any definition, by the implementation
or a C++ program). -/
inductive BehaviorKind where
  /-- Required behavior: the semantics of any conforming definition. -/
  | required : BehaviorKind
  /-- Default behavior: the implementation's definition. -/
  | default : BehaviorKind
  deriving Repr, DecidableEq, Inhabited

/-- Where no distinction is explicitly made, the behavior described is the
required behavior. -/
def behaviorDescribed (explicit : Option BehaviorKind) : BehaviorKind :=
  explicit.getD .required

#guard behaviorDescribed none = .required
#guard behaviorDescribed (some .default) = .default

theorem behaviorDescribed_eq_required_iff {b : Option BehaviorKind} :
    behaviorDescribed b = .required ↔ b = none ∨ b = some .required := by
  cases b <;> simp [behaviorDescribed]

/-! ## [structure.see.also]: C library -/

/-- A cross-reference to a portion of another standard ([intro.refs]). -/
structure CrossRef where
  /-- The standard referred to. -/
  standard : ExternalStandard
  /-- The portion referred to. -/
  portion : String
  deriving Repr, DecidableEq, Inhabited

/-- [structure.see.also]/1: a paragraph labeled *See also* contains
cross-references to the relevant portions of other standards. -/
def SeeAlso := List CrossRef

end CppStd.LibIntro.Part01
