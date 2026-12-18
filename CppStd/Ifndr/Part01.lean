import CppStd.Ifndr.Part01.Model
import CppStd.Ifndr.Part01.Lex
import CppStd.Ifndr.Part01.Basic
import CppStd.Ifndr.Part01.Expr
import CppStd.Ifndr.Part01.Stmt
import CppStd.Ifndr.Part01.Dcl
import CppStd.Ifndr.Part01.Module
import CppStd.Ifndr.Part01.Class
import CppStd.Ifndr.Part01.Over
import CppStd.Ifndr.Part01.Overload
import CppStd.Ifndr.Part01.Temp
import CppStd.Ifndr.Part01.TempConstr
import CppStd.Ifndr.Part01.TempRes
import CppStd.Ifndr.Part01.Except
import CppStd.Ifndr.Part01.Cpp

/-! # Annex [ifndr] "Ill-formed, no diagnostic required"

This annex documents the rules for which no diagnostic is required, called
out in [intro] through the library clauses. Each subclause of the annex is
formalized in its own helper module: every entry gives a violation
predicate, a `Requirement` whose violation consequence is
`Conformance.illFormedNDR`, and the annex's code examples as checks.

This module formalizes [ifndr.general] and lists the entries of the annex. -/

namespace CppStd.Ifndr.Part01

/-! ## [ifndr.general] -/

/-- The phrases by which the core language calls out a rule for which no
diagnostic is required ([ifndr.general]/1). -/
inductive DiagnosticPhrase where
  /-- "no diagnostic is required" -/
  | noDiagnosticIsRequired
  /-- "no diagnostic required" -/
  | noDiagnosticRequired
  /-- "a diagnostic is required only if ..." (the condition is stated by
  the calling clause) -/
  | diagnosticRequiredOnlyIf (condition : String)
  deriving Repr, DecidableEq, Inhabited

/-- Every phrase in [ifndr.general]/1 makes the rule one for which no
diagnostic is required in the absence of the stated condition. -/
def DiagnosticPhrase.ndr (p : DiagnosticPhrase) : Bool :=
  match p with
  | .noDiagnosticIsRequired => true
  | .noDiagnosticRequired => true
  | .diagnosticRequiredOnlyIf _ => true

/-- A section of the core language ([intro] through [library]) that calls out
a rule of this annex. -/
structure CoreClause where
  /-- The subclause label, e.g. `basic.def.odr`. -/
  label : String := ""
  /-- The phrase used by the clause. -/
  phrase : DiagnosticPhrase := .noDiagnosticRequired
  deriving Repr, DecidableEq, Inhabited

/-- The requirement attached to a clause of the core language that uses one
of the phrases of [ifndr.general]/1: the program is ill-formed and, unless
the clause's condition holds, no diagnostic is required. -/
def clauseRequirement (c : CoreClause) (condition : Bool) : Requirement :=
  match c.phrase with
  | .diagnosticRequiredOnlyIf _ => ⟨condition, Conformance.illFormedNDR⟩
  | _ => ⟨False, Conformance.illFormedNDR⟩

/-- The title of an entry ([ifndr.general]/2): a subclause label. -/
abbrev EntryTitle := String

/-- A cross-reference to the clause of the core language whose rule the entry
documents ([ifndr.general]/2). -/
structure CrossReference where
  /-- The label of the referenced subclause. -/
  label : String := ""
  /-- The paragraph, if a specific paragraph is referenced. -/
  paragraph : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- The required components of an entry of this annex ([ifndr.general]/2):
a title, a cross-reference, a summary of the circumstances, and code
examples. The examples are not intended to exhaustively cover all possible
ways of invoking that case. -/
structure AnnexEntry where
  /-- The title. -/
  title : EntryTitle := ""
  /-- The cross-reference. -/
  reference : CrossReference := {}
  /-- The paragraphs summarizing the circumstances under which the program
  is ill-formed, no diagnostic required. -/
  summary : List String := []
  /-- The code examples, each as a source file name and its lines. -/
  examples : List (String × List String) := []
  /-- The requirement the entry documents. -/
  requirement : Requirement := noDiagRule false
  deriving Inhabited

/-- [ifndr.general]/2: an entry is complete if it has a title, a
cross-reference, a summary, and at least one example. -/
def AnnexEntry.complete (e : AnnexEntry) : Bool :=
  e.title != "" && e.reference.label != "" && !e.summary.isEmpty && !e.examples.isEmpty

/-- [ifndr.general]/1–2: every entry of the annex documents a rule for which
no diagnostic is required. -/
def AnnexEntry.isNdr (e : AnnexEntry) : Bool := e.requirement.onViolation == Conformance.illFormedNDR

/-- The structure of [ifndr.general]/2 illustrated on one entry: the first
entry of [ifndr.lex], whose requirement is `lexReservedRule`. -/
def generalExample : AnnexEntry :=
  { title := "lex.name.reserved", reference := { label := "lex.name", paragraph := some 3 },
    summary := ["A program that uses a reserved identifier is ill-formed, no diagnostic required."],
    examples := [("", ["#define _Bq(x) x"])], requirement := lexReservedRule lexReservedExample }

#guard AnnexEntry.complete generalExample = true
#guard AnnexEntry.isNdr generalExample = true
#guard DiagnosticPhrase.ndr .noDiagnosticIsRequired = true
#guard DiagnosticPhrase.ndr (.diagnosticRequiredOnlyIf "x") = true
#guard DiagnosticPhrase.ndr .noDiagnosticRequired = true
#guard (clauseRequirement { phrase := .noDiagnosticRequired } true).onViolation == Conformance.illFormedNDR

end CppStd.Ifndr.Part01
