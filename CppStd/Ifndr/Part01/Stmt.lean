import CppStd.Ifndr.Part01.Model

/-! # [ifndr.stmt]: Statements -/

namespace CppStd.Ifndr.Part01

/-- A name binding: which entity a name denotes ([basic.lookup]). -/
abbrev Binding := String × Nat

/-- The two bindings of a name computed while parsing a declaration with a
template-id: the binding during the trial parse and the binding in the
actual parse ([stmt.ambig]/... , [temp.names]). -/
structure TrialParse where
  /-- Binding during the trial parse. -/
  trial : List Binding := []
  /-- Binding in the actual parse. -/
  actual : List Binding := []
  deriving Repr, DecidableEq, Inhabited

/-- The entity a name is bound to in a binding list, if any. -/
def boundTo (env : List Binding) (n : String) : Option Nat := env.lookup n

/-- [ifndr.stmt]/1 [stmt.ambig.bound.diff.parse]: a name in a
template-argument of the template-id is bound differently in the trial
parse than in the actual parse. -/
def bindingDiffers (tp : TrialParse) (names : List String) : Bool :=
  names.any fun n => boundTo tp.trial n != boundTo tp.actual n

/-- [stmt.ambig.bound.diff.parse]: the program contains a template-id whose
template-argument names are bound differently by the trial parse. -/
def stmtAmbigViolation (tp : TrialParse) (templateIds : List (List String)) : Bool :=
  templateIds.any (bindingDiffers tp)

/-- [stmt.ambig.bound.diff.parse]: ill-formed. No diagnostic is required. -/
def stmtAmbigRule (tp : TrialParse) (templateIds : List (List String)) : Requirement :=
  noDiagRule (stmtAmbigViolation tp templateIds)

/-- Example [ifndr.stmt]/2: in `A<x>::a`, the trial parse binds `x` to the
global `x`, the actual parse to the local `x` declared on the same line. -/
def stmtAmbigExample : TrialParse :=
  { trial := [("T", 1), ("x", 2), ("A", 3)], actual := [("T", 1), ("x", 4), ("A", 3)] }

#guard bindingDiffers stmtAmbigExample ["x"] = true
#guard bindingDiffers stmtAmbigExample ["T", "A"] = false
#guard stmtAmbigViolation stmtAmbigExample [["100"], ["x"]] = true
#guard stmtAmbigViolation stmtAmbigExample [["100"], ["T", "A"]] = false
#guard stmtAmbigViolation { stmtAmbigExample with actual := stmtAmbigExample.trial } [["x"]] = false

end CppStd.Ifndr.Part01
