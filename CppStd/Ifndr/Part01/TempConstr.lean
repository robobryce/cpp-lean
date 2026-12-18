import CppStd.Ifndr.Part01.Model
import CppStd.Ifndr.Part01.Temp

/-! # [ifndr.temp]: Constraints, equivalence and deduction. -/

namespace CppStd.Ifndr.Part01

/-! ## [temp.constr.atomic.equiv.but.not.equiv] -/

/-- An atomic constraint ([temp.param] "atomic constraint"): an expression
and its parameter mapping. -/
structure AtomicConstr where
  /-- The expression, as a syntax tree identifier. -/
  expr : Nat := 0
  /-- The parameter mapping: substitution of each parameter. -/
  mapping : List Nat := []
  /-- The simplified, extensionally meaningful form of the constraint: the
  result of constant folding and algebraic simplification. -/
  simplified : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- [temp.constr.atomic]/2: two atomic constraints are *equivalent* if they
are formed from the same expression and have equivalent parameter mappings. -/
def AtomicConstr.equivalent (a b : AtomicConstr) : Bool := a.expr == b.expr && a.mapping == b.mapping

/-- [temp.constr.atomic]/... : *functionally equivalent*: they accept the
same template arguments. -/
def AtomicConstr.funEquiv (a b : AtomicConstr) : Bool := a.simplified == b.simplified

/-- [ifndr.temp]/5 [temp.constr.atomic.equiv.but.not.equiv]: the validity of
the program depends on whether two atomic constraints are equivalent, and
they are functionally equivalent but not equivalent. -/
def constrEquivViolation (depends : Bool) (a b : AtomicConstr) : Bool :=
  depends && a.funEquiv b && !a.equivalent b

/-- [temp.constr.atomic.equiv.but.not.equiv]: ill-formed, no diagnostic
required. -/
def constrEquivRule (depends : Bool) (a b : AtomicConstr) : Requirement :=
  noDiagRule (constrEquivViolation depends a b)

/-- Example [ifndr.temp]/6: `Add1<2 * N>` and `Add1<N * 2>`. -/
def constrEquivExample : AtomicConstr × AtomicConstr :=
  ({ expr := 1, mapping := [10], simplified := [0, 1] }, { expr := 1, mapping := [20], simplified := [0, 1] })

#guard constrEquivViolation true constrEquivExample.1 constrEquivExample.2 = true
#guard constrEquivViolation false constrEquivExample.1 constrEquivExample.2 = false
#guard constrEquivViolation true constrEquivExample.1 constrEquivExample.1 = false
#guard constrEquivViolation true { expr := 1, mapping := [1], simplified := [1] } { expr := 2, mapping := [1], simplified := [2] } = false

/-! ## [temp.constr.atomic.sat.result.diff] -/

/-- A satisfaction check of an atomic constraint for template arguments at
some point ([temp.constr.atomic]). -/
structure SatCheck where
  constr : AtomicConstr := {}
  args : List Nat := []
  /-- The point of the check. -/
  point : Point := {}
  /-- The result of the check ([temp.constr.op]). -/
  satisfied : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [ifndr.temp]/7 [temp.constr.atomic.sat.result.diff]: the satisfaction
result differs for identical atomic constraints and arguments at different
points. -/
def satResultDiffViolation (checks : List SatCheck) : Bool :=
  checks.zipIdx.any fun (c, i) =>
    checks.zipIdx.any fun (d, j) =>
      !(i == j) && c.constr == d.constr && c.args == d.args && c.point != d.point &&
        c.satisfied != d.satisfied

/-- [temp.constr.atomic.sat.result.diff]: ill-formed, no diagnostic
required. -/
def satResultDiffRule (checks : List SatCheck) : Requirement := noDiagRule (satResultDiffViolation checks)

/-- Example [ifndr.temp]/8: `Complete<A>` is `false` at \#1 and `true` at
\#2. -/
def satResultExample : List SatCheck :=
  [{ constr := { expr := 7 }, args := [1], point := ⟨0, 3⟩, satisfied := false },
   { constr := { expr := 7 }, args := [1], point := ⟨0, 5⟩, satisfied := true }]

#guard satResultDiffViolation satResultExample = true
#guard satResultDiffViolation [satResultExample[0]!] = false
#guard satResultDiffViolation [{ satResultExample[0]! with args := [2] }, satResultExample[1]!] = false

/-! ## [temp.constr.normal.invalid] -/

/-- A substitution into a parameter mapping during constraint normalization. -/
structure Substitution where
  /-- The normalized form, as a syntax tree identifier. -/
  form : Nat := 0
  /-- The template arguments substituted. -/
  args : List Nat := []
  /-- Whether the substitution yields an invalid type or expression. -/
  invalid : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [ifndr.temp]/9 [temp.constr.normal.invalid]: during constraint
normalization, a substitution results in an invalid type or expression. -/
def normalInvalidViolation (subs : List Substitution) : Bool := subs.any fun s => s.invalid

/-- [temp.constr.normal.invalid]: ill-formed, no diagnostic is required. -/
def normalInvalidRule (subs : List Substitution) : Requirement := noDiagRule (normalInvalidViolation subs)

/-- Example [ifndr.temp]/10: `B<V&>` forms `V&*` in the parameter mapping. -/
def normalInvalidExample : List Substitution :=
  [{ form := 1, args := [] }, { form := 2, args := [3] }, { form := 2, args := [4], invalid := true }]

#guard normalInvalidViolation normalInvalidExample = true
#guard normalInvalidViolation [normalInvalidExample[0]!, normalInvalidExample[1]!] = false

/-! ## [temp.over.link.equiv.not.equiv] -/

/-- Two declarations of function templates ([temp.over.link]): their
signatures and whether they are equivalent. -/
structure TemplDeclPair where
  /-- First declaration's template signature, as a syntax tree identifier. -/
  sig1 : List Nat := []
  /-- Second declaration's template signature. -/
  sig2 : List Nat := []
  /-- Whether they are functionally equivalent ([temp.over.link]/2). -/
  funEquiv : Bool := false
  /-- Whether they are equivalent ([temp.over.link]/1). -/
  equiv : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [ifndr.temp]/13 [temp.over.link.equiv.not.equiv]: the validity or meaning
of the program depends on whether two constructs are equivalent, and they
are functionally equivalent but not equivalent. -/
def linkEquivViolation (depends : Bool) (p : TemplDeclPair) : Bool :=
  depends && p.funEquiv && !p.equiv

/-- [temp.over.link.equiv.not.equiv]: ill-formed, no diagnostic required. -/
def linkEquivRule (depends : Bool) (p : TemplDeclPair) : Requirement :=
  noDiagRule (linkEquivViolation depends p)

/-- Example [ifndr.temp]/14: `f(A<I>, A<I+10>)` and `f(A<I>, A<I+1+2+3+4>)`. -/
def linkEquivExample : TemplDeclPair := ({ sig1 := [1, 10], sig2 := [1, 14], funEquiv := true })

#guard linkEquivViolation true linkEquivExample = true
#guard linkEquivViolation false linkEquivExample = false
#guard linkEquivViolation true { linkEquivExample with equiv := true } = false

/-! ## [temp.deduct.general.diff.order] -/

/-- An instantiation triggered by substituting into a declaration
([temp.deduct]). -/
structure TriggeredInst where
  /-- The declaration substituted into. -/
  decl : Nat := 0
  /-- The order of the instantiation in the sequence of instantiations. -/
  order : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- The instantiations triggered by substitution into declaration `d`, by
order of occurrence. -/
def instsFor (insts : List TriggeredInst) (d : Nat) : List Nat :=
  (insts.filter fun t => t.decl == d).map (·.order)

/-- [ifndr.temp]/43 [temp.deduct.general.diff.order]: substitution into
different declarations of the same function template causes template
instantiations in a different order, or not at all. -/
def diffOrderViolation (insts : List TriggeredInst) (d1 d2 : Nat) : Bool :=
  d1 != d2 && instsFor insts d1 != instsFor insts d2

/-- [temp.deduct.general.diff.order]: ill-formed, no diagnostic required. -/
def diffOrderRule (insts : List TriggeredInst) (d1 d2 : Nat) : Requirement :=
  noDiagRule (diffOrderViolation insts d1 d2)

/-- Example [ifndr.temp]/44: substitution into \#1 does not instantiate `A`,
substitution into \#2 does. -/
def diffOrderExample : List TriggeredInst := [{ decl := 2, order := 0 }]

#guard diffOrderViolation diffOrderExample 1 2 = true
#guard diffOrderViolation diffOrderExample 2 1 = true
#guard diffOrderViolation diffOrderExample 1 1 = false
#guard diffOrderViolation [{ decl := 1, order := 0 }, { decl := 2, order := 0 }] 1 2 = false
#guard diffOrderViolation [{ decl := 1, order := 0 }, { decl := 2, order := 1 }] 1 2 = true

end CppStd.Ifndr.Part01
