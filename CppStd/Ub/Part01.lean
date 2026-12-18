import CppStd.Ub.Part01.TempExcept

/-!
# Annex [ub]: Core undefined behavior (unit ub-01)

This module assembles the formalization of Annex [ub] of the C++ working draft.
Each `\ubdescription` of the annex is represented by one `CppStd.Ub.Part01.UBEntry`
whose `circumstance` is a predicate over the model of `CppStd.Ub.Part01.Common` and
`CppStd.Ub.Part01.Model`; the predicate is shown to hold for the code example that
accompanies the entry in the draft. The shared vocabulary and the entries of
each subclause are in:

* `CppStd.Ub.Part01.Common`, `CppStd.Ub.Part01.Model`: the model;
* `CppStd.Ub.Part01.Basic`: [ub.basic];
* `CppStd.Ub.Part01.Expr`: [ub.expr];
* `CppStd.Ub.Part01.StmtDcl`: [ub.stmt] and [ub.dcl];
* `CppStd.Ub.Part01.Class`: [ub.class];
* `CppStd.Ub.Part01.TempExcept`: [ub.temp] and [ub.except].
-/

namespace CppStd.Ub.Part01

/-! ## [ub.general]/1: scope of the annex -/

/-- The annex documents undefined behavior explicitly called out in the core
chapters (`coreChapters`) by means of one of the phrases `ubPhrases`. -/
structure ExplicitlyCalledOut (chapter label : String) (usesPhrase : String → Bool) : Prop where
  /-- The subclause lies in a core chapter. -/
  chapter : chapter ∈ coreChapters
  /-- The subclause states the behavior with one of the listed phrases. -/
  phrase : ∃ p ∈ ubPhrases, usesPhrase p

/-- Each entry of the annex has a title (its cross-reference), a cross-reference
to the body, a summary of the circumstances and code examples; the examples do
not exhaustively cover all ways of invoking the case ([ub.general]/1). -/
structure HasExample (e : UBEntry) : Prop where
  /-- The example is a program satisfying the circumstances of the entry. -/
  example_program : e.circumstance

/-- Undefined behavior that is implicit (not called out with one of the
phrases) is not covered by any entry of the annex ([ub.general]/1). -/
theorem implicit_not_documented {e : UBEntry} (h : e.annexSection ∉ annexSections) :
    ¬ Documented e := fun hd => h hd

