import CppStd.Declarations.Part02.Syntax

/-!
# [dcl.decl.general]: General

The `init-declarator` ([dcl.decl.general]/1), the interpretation of declarators
(/2–3), and the restrictions on initializers, trailing requires-clauses and
function contract specifiers (/4–6). The grammar (/7) is the `Declarator` tree
of `CppStd.Declarations.Part02.Syntax` together with the draft's rules.
-/

namespace CppStd.Declarations.Part02

open CppStd.Grammar

/-! ## Scopes (used for host and target scopes) -/

/-- Kind of a scope ([basic.scope.scope]). -/
inductive ScopeKind where
  /-- Block scope. -/
  | block
  /-- Namespace scope (including the global scope). -/
  | namespace
  /-- Class scope. -/
  | class
  /-- Function parameter scope. -/
  | function
  deriving Repr, DecidableEq, Inhabited

/-- A scope, named by its outermost entity when it has a name. Host scope
and target scope ([basic.scope.scope]) are both values of this type. -/
structure Scope where
  kind : ScopeKind
  /-- Name of the scope's entity, empty for the global scope or an unnamed
  block. -/
  name : String
  deriving Repr, DecidableEq, Inhabited

/-- The innermost enclosing namespace scope of a scope ([dcl.meaning.general]/3):
the scope itself if it is a namespace scope, otherwise its name is taken to
denote the enclosing namespace. -/
def innermostNamespace (s : Scope) : Scope :=
  match s.kind with
  | .namespace => s
  | _ => ⟨.namespace, s.name⟩

/-! ## [dcl.decl.general]/1: init-declarators -/

/-- `init-declarator` ([dcl.decl.general]/1): a declarator, optionally with an
initializer, a trailing requires-clause, or a function-contract-specifier-seq. -/
structure InitDeclarator where
  /-- The declarator. -/
  declarator : Declarator
  /-- `initializer` ([dcl.init.general]). -/
  initializer : Option InitializerClause := none
  /-- Trailing `requires-clause` ([dcl.decl.general]/5). -/
  requires : Option ConstraintLogicalOr := none
  /-- `function-contract-specifier-seq` ([dcl.contract.func]), kept as the
  names of its specifiers. -/
  contracts : List String := []
  deriving Repr, Inhabited

/-- A declarator alone is an init-declarator without the optional parts. -/
def Declarator.toInit (d : Declarator) : InitDeclarator := { declarator := d }

/-- `init-declarator-list`: a comma-separated sequence of init-declarators. -/
abbrev InitDeclaratorList := List InitDeclarator

/-- The kind of entity a declarator declares ([dcl.decl.general]/1): a
variable, a function, or (with a typedef specifier) a type. -/
inductive EntityKind where
  | variable | function | type
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.decl.general]/1: a declarator declares a single variable, function, or
type. Which one depends on the type the declarator denotes and on whether the
decl-specifier-seq contains `typedef` ([dcl.typedef]). -/
def entityKind (isTypedef : Bool) (T : QualType) (d : Declarator) : EntityKind :=
  let ty := typeOf d T
  if isTypedef then .type
  else if ty.ty.isFunction then .function
  else .variable

/-- [dcl.decl.general]/1: each init-declarator of a list declares one entity. -/
theorem initDeclaratorList_entities (T : QualType) (l : InitDeclaratorList) :
    (l.map fun i => (i.declarator.ids).length) = List.replicate l.length 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Declarator.ids_length, List.length_cons] at ih ⊢
    rw [List.replicate_succ]
    exact congrArg (List.cons 1) ih

/-! ## [dcl.decl.general]/3: separate analysis of each init-declarator -/

/-- The type of each declared entity in a declaration `T D1, D2, ...`: every
init-declarator is analyzed as if it were a declaration by itself
([dcl.decl.general]/3). -/
def declaredTypes (T : QualType) (l : InitDeclaratorList) : List QualType :=
  l.map fun i => typeOf i.declarator T

/-- [dcl.decl.general]/3: `T D1, D2` declares the same entities with the same
types as `T D1; T D2;`. -/
theorem declaredTypes_cons (T : QualType) (a : InitDeclarator) (l : InitDeclaratorList) :
    declaredTypes T (a :: l) = typeOf a.declarator T :: declaredTypes T l := by
  simp [declaredTypes]

/-- [dcl.decl.general]/3 note: the equivalence with separate declarations fails
when a declarator hides a type name used by the decl-specifier-seq, or when the
decl-specifier-seq is `auto` with differing deduced types. These are the two
exceptions, as predicates. -/
structure MultiDeclaratorEquivalence where
  /-- No declarator introduces a name that hides a type name used by the
  decl-specifier-seq. -/
  noHiding : Bool
  /-- The decl-specifier-seq is not `auto` ([dcl.spec.auto]), or the deduced
  types for all declarators coincide. -/
  autoTypesAgree : Bool
  deriving Repr, DecidableEq

/-- A multi-declarator declaration is equivalent to the sequence of single
declarations exactly when neither exception applies. -/
def MultiDeclaratorEquivalence.equivalent (e : MultiDeclaratorEquivalence) : Bool :=
  e.noHiding && e.autoTypesAgree

/-! ## [dcl.decl.general]/4: initializers -/

/-- [dcl.decl.general]/4: the initializer of an init-declarator shall not be
present unless the declarator declares a variable and the host scope of the
declaration is the same as its target scope. -/
def initializerAllowed (isTypedef : Bool) (T : QualType) (d : Declarator)
    (hostScope targetScope : Scope) : Bool :=
  entityKind isTypedef T d == .variable && hostScope == targetScope

/-- [dcl.decl.general]/4. -/
def InitDeclarator.wf (i : InitDeclarator) (isTypedef : Bool) (T : QualType)
    (hostScope targetScope : Scope) : Bool :=
  i.initializer.isNone || initializerAllowed isTypedef T i.declarator hostScope targetScope

/-- An initializer on a function declarator is never allowed. -/
example (T : QualType) (d : Declarator) (h t : Scope) :
    ({ declarator := d, initializer := some InitializerClause.empty } : InitDeclarator).wf false T h t = true →
    (typeOf d T).ty.isFunction = false := by
  intro hw
  simp only [InitDeclarator.wf, Option.isNone_some, Bool.false_or, initializerAllowed, entityKind,
    Bool.and_eq_true, beq_iff_eq] at hw
  cases h : (typeOf d T).ty.isFunction <;> simp_all

/-! ## [dcl.decl.general]/5: trailing requires-clauses -/

/-- Where a `requires-clause` is attached syntactically ([dcl.decl.general]/5
and its example): an init-declarator or member-declarator, a parameter
declaration, or a declarator of a variable or a new-expression. -/
inductive RequiresPosition where
  /-- After the declarator of an init-declarator or member-declarator. -/
  | initDeclarator
  /-- Inside a parameter-declaration. -/
  | parameterDeclaration
  /-- After a declarator that is not a function declaration (a variable, or
  the type of a new-expression). -/
  | nonFunctionDeclarator
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.decl.general]/5: the optional requires-clause shall not be present
unless the declarator declares a templated function ([temp.pre]); a
requires-clause in any other position is ill-formed. -/
def requiresClauseAllowed (pos : RequiresPosition) (declaresTemplatedFunction : Bool) : Bool :=
  match pos with
  | .initDeclarator => declaresTemplatedFunction
  | .parameterDeclaration | .nonFunctionDeclarator => false

/-- [dcl.decl.general]/5: when present after a declarator, the requires-clause
is a *trailing requires-clause*; it introduces the constraint-expression
obtained from its constraint-logical-or-expression. -/
def trailingRequiresClause (cs : ConstraintLogicalOr) : ConstraintExpression :=
  RequiresClause.introduces cs

-- The example of [dcl.decl.general]/5.
namespace Ex
/-- `void f1(int a) requires true`: non-templated function, error. -/
example : requiresClauseAllowed .initDeclarator false = false := by decide
/-- `auto f2(T a) -> bool requires true`: templated function, OK. -/
example : requiresClauseAllowed .initDeclarator true = true := by decide
/-- `void (*pf)() requires true`: constraint on a variable, error. -/
example : requiresClauseAllowed .nonFunctionDeclarator true = false := by decide
/-- `void g(int (*)() requires true)`: constraint on a parameter-declaration,
error. -/
example : requiresClauseAllowed .parameterDeclaration true = false := by decide
/-- `requires true` introduces the atomic constraint `true`. -/
example : trailingRequiresClause ["true"] = ConstraintExpression.atom "true" := by rfl
/-- `requires A || B` introduces the disjunction. -/
example :
    trailingRequiresClause ["A", "B"] = ConstraintExpression.or (.atom "A") (.atom "B") := by rfl
end Ex

/-! ## [dcl.decl.general]/6: function contract specifiers -/

/-- [dcl.decl.general]/6: the optional function-contract-specifier-seq of an
init-declarator shall not be present unless the declarator declares a function. -/
def contractsAllowed (T : QualType) (d : Declarator) : Bool :=
  (typeOf d T).ty.isFunction

/-- [dcl.decl.general]/6. -/
def InitDeclarator.contracts_wf (i : InitDeclarator) (T : QualType) : Bool :=
  i.contracts.isEmpty || contractsAllowed T i.declarator

/-! ## [dcl.decl.general]/7: the grammar -/

/-- The grammar of declarators as it appears in [dcl.decl.general]/7, from the
generated rules of `CppStd.Grammar`. -/
def declaratorGrammar : Grammar :=
  [ rule_declarations_36, rule_declarations_37, rule_declarations_38, rule_declarations_39,
    rule_declarations_40, rule_declarations_41, rule_declarations_42, rule_declarations_43,
    rule_declarations_44, rule_declarations_45 ]

/-- The grammar of [dcl.decl.general]/1 (init-declarator-list, init-declarator). -/
def initDeclaratorGrammar : Grammar := [rule_declarations_34, rule_declarations_35]

/-- Every rule of the declarator grammar is owned by [dcl.decl.general]. -/
example : declaratorGrammar.all (·.label == "dcl.decl.general") := by decide

/-- The `ptr-operator` rule has the four alternatives of [dcl.decl.general]/7. -/
example : (declaratorGrammar.find? "ptr-operator").map (·.alts.length) = some 4 := by decide

/-- A declarator tree conforms to the grammar of [dcl.decl.general]/7 when
parentheses only enclose a declarator without a trailing-return-type at that
level, as `( ptr-declarator )` requires. -/
def Declarator.inGrammar : Declarator → Bool
  | .id _ _ _ => true
  | .paren d => d.inGrammar && !hasTrailingAtTop d
  | .array d _ _ => d.inGrammar
  | .function d .. => d.inGrammar
  | .op _ d => d.inGrammar
  where
    /-- Whether the declarator is a function node with a trailing-return-type. -/
    hasTrailingAtTop : Declarator → Bool
      | .function _ _ _ _ _ _ (some _) => true
      | _ => false

/-- Example declarators of [dcl.decl.general]/5 all conform to the grammar. -/
example : Ex.pi.inGrammar ∧ Ex.p3i.inGrammar ∧ Ex.pf.inGrammar := by decide

end CppStd.Declarations.Part02
