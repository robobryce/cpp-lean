import CppStd.Core
import CppStd.Templates.Part03.Syntax
import CppStd.Templates.Part03.Lookup
import CppStd.Templates.Part03.Res
import CppStd.Templates.Part03.Local
import CppStd.Templates.Part03.Dependence
import CppStd.Templates.Part03.Dep
import CppStd.Templates.Part03.DepExpr
import CppStd.Templates.Part03.DepSplice
import CppStd.Templates.Part03.Point

/-!
# Templates — Names, dependent names, and point of instantiation ([temp.res])

This unit covers `[temp.res]` through `[temp.dep.candidate]` of the working
draft. The subclauses without paragraphs (`[temp.res]`, `[temp.dep]`,
`[temp.dep.res]`) are introductory text only; their content is carried by
their children.

* `[temp.res.general]` — `CppStd.Templates.Part03.Res`
* `[temp.local]` — `CppStd.Templates.Part03.Local`
* `[temp.dep.general]`, `[temp.dep.type]` — `CppStd.Templates.Part03.Dep` (with the
  dependence predicates of `CppStd.Templates.Part03.Dependence`)
* `[temp.dep.expr]`, `[temp.dep.constexpr]` — `CppStd.Templates.Part03.DepExpr`
* `[temp.dep.splice]`, `[temp.dep.namespace]`, `[temp.dep.temp]` —
  `CppStd.Templates.Part03.DepSplice`
* `[temp.point]`, `[temp.dep.candidate]` — `CppStd.Templates.Part03.Point`
-/

namespace CppStd.Templates.Part03

/-- A subclause of the unit and where its paragraphs are formalized. -/
structure Subclause where
  /-- The draft's subclause label. -/
  label : String
  /-- The number of paragraphs in the subclause. -/
  paragraphs : Nat
  /-- The helper module formalizing the subclause (`""` for subclauses
  without paragraphs). -/
  module : String
  deriving Repr, DecidableEq, Inhabited

/-- The subclauses of this unit, in draft order. -/
def subclauses : List Subclause :=
  [ ⟨"temp.res", 0, ""⟩
  , ⟨"temp.res.general", 7, "CppStd.Templates.Part03.Res"⟩
  , ⟨"temp.local", 7, "CppStd.Templates.Part03.Local"⟩
  , ⟨"temp.dep", 0, ""⟩
  , ⟨"temp.dep.general", 3, "CppStd.Templates.Part03.Dep"⟩
  , ⟨"temp.dep.type", 11, "CppStd.Templates.Part03.Dep"⟩
  , ⟨"temp.dep.expr", 9, "CppStd.Templates.Part03.DepExpr"⟩
  , ⟨"temp.dep.constexpr", 8, "CppStd.Templates.Part03.DepExpr"⟩
  , ⟨"temp.dep.splice", 3, "CppStd.Templates.Part03.DepSplice"⟩
  , ⟨"temp.dep.namespace", 2, "CppStd.Templates.Part03.DepSplice"⟩
  , ⟨"temp.dep.temp", 5, "CppStd.Templates.Part03.DepSplice"⟩
  , ⟨"temp.dep.res", 0, ""⟩
  , ⟨"temp.point", 8, "CppStd.Templates.Part03.Point"⟩
  , ⟨"temp.dep.candidate", 5, "CppStd.Templates.Part03.Point"⟩ ]

/-- The number of paragraphs in the unit: 68. -/
def paragraphsInUnit : Nat := (subclauses.map (·.paragraphs)).sum

#guard subclauses.length == 14
#guard paragraphsInUnit == 68
#guard (subclauses.filter (fun s => s.module == "")).map (·.label) == ["temp.res", "temp.dep", "temp.dep.res"]

/-- Every paragraph-bearing subclause is assigned a helper module. -/
theorem paragraph_bearing_subclauses_have_modules :
    ∀ s ∈ subclauses, 0 < s.paragraphs → s.module ≠ "" := by
  have h : (subclauses.all (fun s => s.paragraphs == 0 || s.module != "") = true) := by decide
  rw [List.all_eq_true] at h
  intro s hs hp
  have h' := (h s hs)
  simp only [Bool.or_eq_true, beq_iff_eq, ne_eq, Bool.not_eq_true] at h'
  rcases h' with h' | h'
  · exact absurd h' (by omega)
  · exact bne_iff_ne.mp h'

end CppStd.Templates.Part03
