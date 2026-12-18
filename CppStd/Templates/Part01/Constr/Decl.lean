import CppStd.Templates.Part01.Constr.Order
import CppStd.Grammar

/-!
# Constraint satisfaction, atomic constraints, fold expanded constraints and
constrained declarations ([temp.constr.general], [temp.constr.constr.general],
[temp.constr.op], [temp.constr.atomic], [temp.constr.concept], [temp.constr.fold],
[temp.constr.decl])
-/

namespace CppStd.Templates.Part01

/-! ## [temp.constr.general], [temp.constr.constr.general] -/

/-- [temp.constr.constr.general]/2: a constrained template may be instantiated
only if its associated constraints are satisfied by the template arguments. -/
def Instantiable (env : SatEnv) (c : Constraint) : Prop := satisfied env c = true

/-- [temp.constr.constr.general]/2: the "shall" rule. -/
def instantiableRequirement (env : SatEnv) (c : Constraint) : CppStd.Requirement :=
  { holds := Instantiable env c, onViolation := .illFormed }

/-! ## [temp.constr.op] Logical operations -/

/-- [temp.constr.op]/4 example: with `sizeof(char) > 1` not satisfied, the second
operand (whose satisfaction would be invalid) is not checked. -/
def opExampleEnv : SatEnv where
  concepts := []
  args := fun _ => []
  packs := fun _ => false
  atomic := fun e _ => match e with
    | .lit b => some b
    | .atom 1 _ => some false -- sizeof(T) > 1 for T = char
    | _ => none              -- get_value<char>() would be invalid

#guard satisfiedF 4 opExampleEnv (.conj (.atomic (.atom 1 []) []) (.atomic (.atom 2 []) [])) = false

/-! ## [temp.constr.atomic] Atomic constraints -/

/-- [temp.constr.atomic]/3 example: `S<T>{}` is not of type `bool`, so the
constraint is not satisfied (the oracle yields `none`). -/
def atomicExampleEnv : SatEnv where
  concepts := []
  args := fun _ => []
  packs := fun _ => false
  atomic := fun e _ => match e with
    | .lit b => some b
    | .atom 7 _ => none -- S<T>{} is not a constant expression of type bool
    | _ => some false

#guard satisfiedF 2 atomicExampleEnv (.atomic (.atom 7 ["T"]) [("T", .base 1)]) = false

-- [temp.constr.atomic]/3: if, at different points in the program, the
-- satisfaction result differs for identical atomic constraints and template
-- arguments, the program is ill-formed, no diagnostic required. A satisfaction
-- record is (expression, resolved parameter mapping, result).
def SatisfactionConsistent : List (CExpr × ParamMapping × Bool) → Bool
  | [] => true
  | (e, m, r) :: t =>
      ((t.all fun (e', m', r') => !(e == e' && decide (MappingEquiv m m')) || r == r') &&
        SatisfactionConsistent t)

/-- The example of [temp.constr.atomic]/2: the atomic constraints of the two `f`s
come from the same expression `Atomic<N>` with mapping `N ↦ 2 * M + 1`. -/
def atomicExampleMapping : ParamMapping := [("N", .base 11)]

#guard atomsIdentical (.atomic (.atom 3 ["N"]) atomicExampleMapping)
    (.atomic (.atom 3 ["N"]) atomicExampleMapping) = true

/-! ## [temp.constr.concept] Concept-dependent constraints -/

/-- [temp.constr.concept]/1: a concept-dependent constraint is an atomic
constraint whose expression is a concept-id naming a dependent concept. -/
def Constraint.isConceptDependent : Constraint → Bool
  | .conceptDep _ _ => true
  | _ => false

/-! ## [temp.constr.fold] Fold expanded constraints -/

/-- Environment with two packs `P` (two elements) and `Q` (one element). -/
def foldEnv : SatEnv where
  concepts := []
  packs := fun p => p == "P" || p == "Q"
  args := fun p => match p with
    | "P" => [.base 1, .base 2]
    | "Q" => [.base 3]
    | _ => []
  atomic := fun e _ => match e with | .lit b => some b | _ => some true

-- [temp.constr.fold]/1: `N` is the common size of the packs mentioned in `C`.
#guard foldSize foldEnv (.atomic (.lit true) [("T", .param "P")]) = some 2
#guard foldSize foldEnv (.atomic (.lit true) [("T", .param "P"), ("U", .param "Q")]) = none
#guard foldSize foldEnv (.atomic (.lit true) []) = none

-- [temp.constr.fold]/4 note: a fold expanding packs of different sizes is
-- invalid and not satisfied.
#guard satisfiedF 4 foldEnv (.fold .and (.atomic (.lit true) [("T", .param "P"), ("U", .param "Q")])) = false
#guard satisfiedF 4 foldEnv (.fold .or (.atomic (.lit true) [("T", .param "P"), ("U", .param "Q")])) = false

-- A fold over a single empty pack (`N = 0`) is satisfied for `&&` and not for `||`.
def foldEmptyEnv : SatEnv := { foldEnv with args := fun _ => [] }

#guard satisfiedF 4 foldEmptyEnv (.fold .and (.atomic (.lit true) [("T", .param "P")])) = true
#guard satisfiedF 4 foldEmptyEnv (.fold .or (.atomic (.lit true) [("T", .param "P")])) = false

-- [temp.constr.fold]/2: for `&&`, every element must satisfy `C`; for `||`
-- ([temp.constr.fold]/3) some element must.
def foldTwoEnv : SatEnv := { foldEnv with args := fun p => if p = "P" then [.base 1, .base 2] else [] }

#guard satisfiedF 4 foldTwoEnv (.fold .and (.atomic (.lit true) [("T", .param "P")])) = true
#guard satisfiedF 4 foldTwoEnv (.fold .and (.atomic (.lit false) [("T", .param "P")])) = false
#guard satisfiedF 4 foldTwoEnv (.fold .or (.atomic (.lit false) [("T", .param "P")])) = false

/-! ## [temp.constr.decl] Constrained declarations -/

/--
The `constraint-expression`s introduced by a declaration, in the order fixed
by [temp.constr.decl]/3: type-constraints in the template-parameter-list (in
order of appearance), a requires-clause following the template-parameter-list,
type-constraints in the parameter-type-list, and a trailing requires-clause.
-/
structure IntroducedConstraints where
  typeConstraintsInParams : List CExpr := []
  requiresClauseAfterHead : Option CExpr := none
  typeConstraintsInParamList : List CExpr := []
  trailingRequiresClause : Option CExpr := none
  deriving Repr, DecidableEq, Inhabited

/-- The introduced constraint-expressions in instantiation order. -/
def IntroducedConstraints.inOrder (i : IntroducedConstraints) : List CExpr :=
  i.typeConstraintsInParams ++ i.requiresClauseAfterHead.toList ++
    i.typeConstraintsInParamList ++ i.trailingRequiresClause.toList

/--
[temp.constr.decl]/3: a declaration's *associated constraints*: none if no
constraint-expression is introduced; the normal form of the single introduced
expression; otherwise the normal form of the conjunction of all introduced
expressions, in order. `none` result: normalization failed (ill-formed, NDR).
-/
def associatedConstraints (env : ConceptEnv) (i : IntroducedConstraints) :
    Option (Option Constraint) :=
  match i.inOrder with
  | [] => some none
  | [e] => some (normalForm env e)
  | e :: es => some (normalForm env (es.foldl .conj e))

-- With several introduced expressions, the associated constraints are the
-- normal form of their conjunction in the order of [temp.constr.decl]/3.
theorem associatedConstraints_two (env : ConceptEnv) (e₁ e₂ : CExpr) :
    associatedConstraints env { typeConstraintsInParams := [e₁], trailingRequiresClause := e₂ } =
      some (normalForm env (.conj e₁ e₂)) := rfl

theorem associatedConstraints_order (env : ConceptEnv) (e₁ e₂ : CExpr) :
    associatedConstraints env { typeConstraintsInParams := [e₁], requiresClauseAfterHead := e₂ } =
      some (normalForm env (.conj e₁ e₂)) ∧
    associatedConstraints env { typeConstraintsInParams := [e₂], requiresClauseAfterHead := e₁ } =
      some (normalForm env (.conj e₂ e₁)) := ⟨rfl, rfl⟩

/-- [temp.constr.decl]/1: the grammar of a constraint-expression. -/
def constraintExpressionRule : CppStd.Grammar.Rule where
  name := "constraint-expression"
  label := "temp.constr.decl"
  alts := [[.nt "logical-or-expression"]]

/-- [temp.constr.decl]/3 example: `f1`, `f2`, `f3` all have associated
constraint `C<T>`. -/
def declEnv : ConceptEnv := [⟨3, ⟨[⟨"T", false⟩], .lit true⟩⟩]

def cT : CExpr := .conceptId ⟨.named 3, [.param "T"]⟩

def f1 : IntroducedConstraints := { typeConstraintsInParams := [cT] }
def f2 : IntroducedConstraints := { requiresClauseAfterHead := cT }
def f3 : IntroducedConstraints := { typeConstraintsInParamList := [cT] }

#guard associatedConstraints declEnv f1 = some (some (.atomic (.lit true) []))
#guard associatedConstraints declEnv f2 = some (some (.atomic (.lit true) []))
#guard associatedConstraints declEnv f3 = some (some (.atomic (.lit true) []))

/-- [temp.constr.decl]/3 example: `f4` and `f5` have the same associated
constraints `C1<T> ∧ C2<T>`; `f6` and `f7` differ in order. -/
def orderEnv : ConceptEnv :=
  [⟨1, ⟨[⟨"T", false⟩], .atom 1 ["T"]⟩⟩, ⟨2, ⟨[⟨"T", false⟩], .atom 2 ["T"]⟩⟩]

def c1T : CExpr := .conceptId ⟨.named 1, [.param "T"]⟩
def c2T : CExpr := .conceptId ⟨.named 2, [.param "T"]⟩

def f4 : IntroducedConstraints := { typeConstraintsInParams := [c1T], trailingRequiresClause := c2T }
def f5 : IntroducedConstraints := { requiresClauseAfterHead := CExpr.conj c1T c2T }
def f6 : IntroducedConstraints := { typeConstraintsInParams := [c1T], requiresClauseAfterHead := c2T }
def f7 : IntroducedConstraints := { typeConstraintsInParams := [c2T], requiresClauseAfterHead := c1T }

#guard associatedConstraints orderEnv f4 = associatedConstraints orderEnv f5
#guard associatedConstraints orderEnv f4 =
  some (some (.conj (.atomic (.atom 1 ["T"]) [("T", .param "T")]) (.atomic (.atom 2 ["T"]) [("T", .param "T")])))
#guard associatedConstraints orderEnv f6 ≠ associatedConstraints orderEnv f7

/--
[temp.constr.decl]/4: whether the introduced expression `C₁` of a declaration
in an instantiated specialization of a templated class is equivalent to the
corresponding expression `C₂` of a declaration outside the class body: `C₁`
is instantiated (substituted) and compared as a normal form; if instantiation
fails, the expressions are not equivalent. (Equivalence of expressions is
defined in [temp.over.link]; here normal forms are compared structurally.)
-/
def introducedEquivalent (env : ConceptEnv) (σ : ParamId → List TArg) (c₁ c₂ : CExpr) : Bool :=
  match substExpr σ c₁ with
  | none => false
  | some c₁' => match normalForm env c₁', normalForm env c₂ with
    | some n₁, some n₂ => n₁ == n₂
    | _, _ => false

/-- [temp.constr.decl]/4 example: `A<int>::f` with `requires C<int>` matches
declaration #2 (`C<T>`) and not #1 (`C<typename T::type>`). -/
def cTtype : CExpr := .conceptId ⟨.named 3, [.memberType (.param "T")]⟩
def cInt : CExpr := .conceptId ⟨.named 3, [.base 1]⟩

#guard introducedEquivalent declEnv (fun p => if p = "T" then [.base 1] else []) cT cInt = true
#guard introducedEquivalent declEnv (fun p => if p = "T" then [.base 1] else []) cTtype cInt = false

end CppStd.Templates.Part01
