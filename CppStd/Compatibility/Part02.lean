import CppStd.Compatibility.Part02.Diff
import CppStd.Compatibility.Part02.Cpp03Lex
import CppStd.Compatibility.Part02.Cpp03Expr
import CppStd.Compatibility.Part02.Cpp03Dcl
import CppStd.Compatibility.Part02.Cpp03Library
import CppStd.Compatibility.Part02.Iso
import CppStd.Compatibility.Part02.IsoDcl
import CppStd.Compatibility.Part02.IsoLibrary

/-!
# Compatibility (Annex D), unit `compatibility-02`: [diff.cpp03] from
[diff.cpp03.library] on and all of [diff.iso]

This module assembles the entries written in the helper modules and checks
that every subclause of the unit with normative content is covered.
-/

namespace CppStd.Compatibility.Part02
open DiffEntry

/-- The entries of [diff.cpp03.library] and its subclauses. -/
def cpp03LibraryEntriesAll : List DiffEntry :=
  cpp03LibraryEntries ++ cpp03ContainersEntries ++ cpp03StringsEntries ++
  [cpp03LangSupportNew, cpp03DiagnosticsErrno, cpp03UtilitiesBases, cpp03Algorithms, cpp03Locale,
   cpp03Numerics] ++ cpp03IOEntries

/-- Every entry of [diff.cpp03] in this unit. -/
def cpp03Entries : List DiffEntry :=
  cpp03LexEntries ++ cpp03ExprEntries ++ cpp03DclEntries ++ cpp03ClassEntries ++ cpp03TempEntries ++
    cpp03LibraryEntriesAll

/-- Every entry of [diff.iso] in this unit. -/
def isoEntries : List DiffEntry :=
  isoLexEntries ++ isoBasicEntries ++ isoExprEntries ++ isoStatEntries ++ isoDclEntries ++
    isoClassEntries ++ [isoCppPredefined] ++ isoLibraryEntries

/-- Every entry of the unit. -/
def allEntries : List DiffEntry := cpp03Entries ++ isoEntries

/-- The 39 subclause labels of the unit, in draft order. -/
def subclauseLabels : List String :=
  ["diff.cpp03", "diff.cpp03.general", "diff.cpp03.lex", "diff.cpp03.expr", "diff.cpp03.dcl.dcl",
   "diff.cpp03.class", "diff.cpp03.temp", "diff.cpp03.library", "diff.cpp03.language.support",
   "diff.cpp03.diagnostics", "diff.cpp03.utilities", "diff.cpp03.containers", "diff.cpp03.algorithms",
   "diff.cpp03.strings", "diff.cpp03.locale", "diff.cpp03.numerics", "diff.cpp03.input.output",
   "diff.iso", "diff.iso.general", "diff.lex", "diff.basic", "diff.expr", "diff.stat", "diff.dcl",
   "diff.class", "diff.cpp", "diff.library", "diff.library.general", "diff.mods.to.headers",
   "diff.mods.to.definitions", "diff.char16", "diff.wchar.t", "diff.header.iso646.h", "diff.null",
   "diff.mods.to.declarations", "diff.mods.to.behavior", "diff.mods.to.behavior.general",
   "diff.offsetof", "diff.malloc"]

/-- Decidable version of `DiffEntry.inSection`. -/
def decSection (p : String) (e : DiffEntry) : Bool := decide (p.toList <+: e.label.toList)

/-- `decSection` decides `DiffEntry.inSection`. -/
theorem decSection_iff (p : String) (e : DiffEntry) : decSection p e = true ↔ inSection p e := by
  simp [decSection, inSection]

/-- Every entry is labelled by a subclause of the unit. -/
theorem allEntries_mem_subclauseLabels : ∀ e ∈ allEntries, e.label ∈ subclauseLabels := by
  intro e he
  have h : (allEntries.all fun e => decide (e.label ∈ subclauseLabels)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

/-- The subclauses that hold no `\diffref` entry of their own: the containers
[diff.cpp03], [diff.iso], [diff.library] and the subclauses whose single
paragraph is a summary ([diff.cpp03.general]/1 and [diff.iso.general]/1 are
formalized by `cpp03_entries_by_chapter` and `iso_entries_by_chapter` below,
[diff.library.general]/1 by `LibraryChangeKind` and `isoLibraryEntries`),
and the containers [diff.mods.to.definitions] and [diff.mods.to.behavior]. -/
def containerLabels : List String :=
  ["diff.cpp03", "diff.cpp03.general", "diff.iso", "diff.iso.general", "diff.library",
   "diff.library.general", "diff.mods.to.definitions", "diff.mods.to.behavior"]

/-- Every subclause with a `\diffref` entry or content paragraph has at least
one entry under it. -/
theorem subclauses_with_content_covered :
    ∀ l ∈ subclauseLabels, l ∉ containerLabels → (under l allEntries).length > 0 := by
  intro l hl hnc
  have h : ((subclauseLabels.filter fun l => !(l ∈ containerLabels)).all
      fun l => (under l allEntries).length > 0) = true := by decide
  have := List.all_eq_true.mp h l (List.mem_filter.mpr ⟨hl, by simp [hnc]⟩)
  exact of_decide_eq_true this

/-- [diff.cpp03.general]/1: subclause [diff.cpp03] lists the differences from
ISO C++03 by the chapters of this document, so every entry of [diff.cpp03]
lies in one of its subclauses. -/
theorem cpp03_entries_by_chapter (e : DiffEntry) (he : e ∈ cpp03Entries) :
    ∃ n ∈ ["diff.cpp03.lex", "diff.cpp03.expr", "diff.cpp03.dcl.dcl", "diff.cpp03.class",
      "diff.cpp03.temp", "diff.cpp03.library", "diff.cpp03.language.support",
      "diff.cpp03.diagnostics", "diff.cpp03.utilities", "diff.cpp03.containers",
      "diff.cpp03.algorithms", "diff.cpp03.strings", "diff.cpp03.locale", "diff.cpp03.numerics",
      "diff.cpp03.input.output"], inSection n e := by
  have h : (cpp03Entries.all fun e =>
      ["diff.cpp03.lex", "diff.cpp03.expr", "diff.cpp03.dcl.dcl", "diff.cpp03.class",
        "diff.cpp03.temp", "diff.cpp03.library", "diff.cpp03.language.support",
        "diff.cpp03.diagnostics", "diff.cpp03.utilities", "diff.cpp03.containers",
        "diff.cpp03.algorithms", "diff.cpp03.strings", "diff.cpp03.locale", "diff.cpp03.numerics",
        "diff.cpp03.input.output"].any fun n => decSection n e) = true := by decide
  have hn := List.all_eq_true.mp h e he
  obtain ⟨n, hn, hs⟩ := List.any_eq_true.mp hn
  exact ⟨n, hn, (decSection_iff n e).mp hs⟩

/-- The labels of the subclauses of [diff.library]. -/
def libraryLabels : List String :=
  ["diff.mods.to.headers", "diff.mods.to.definitions", "diff.char16", "diff.wchar.t",
   "diff.header.iso646.h", "diff.null", "diff.mods.to.declarations", "diff.mods.to.behavior",
   "diff.mods.to.behavior.general", "diff.offsetof", "diff.malloc"]

/-- By [diff.iso.general]/1 the entries of [diff.iso] are listed by chapter:
every entry of [diff.iso] outside [diff.library] lies in one of its
subclauses. -/
theorem iso_entries_by_chapter (e : DiffEntry) (he : e ∈ isoEntries)
    (hlib : e.label ∉ libraryLabels) :
    ∃ n ∈ ["diff.lex", "diff.basic", "diff.expr", "diff.stat", "diff.dcl", "diff.class", "diff.cpp"],
      inSection n e := by
  have h : ((isoEntries.filter fun e => !(e.label ∈ libraryLabels)).all
      fun e => ["diff.lex", "diff.basic", "diff.expr", "diff.stat", "diff.dcl", "diff.class", "diff.cpp"].any
        fun n => decSection n e) = true := by
    decide
  have hm : e ∈ isoEntries.filter fun e => !(e.label ∈ libraryLabels) :=
    List.mem_filter.mpr ⟨he, by simp [hlib]⟩
  have hn := List.all_eq_true.mp h e hm
  obtain ⟨n, hn, hs⟩ := List.any_eq_true.mp hn
  exact ⟨n, hn, (decSection_iff n e).mp hs⟩

/-- Every `\diffref` entry of [diff.iso] states a difficulty of converting and
how wide the change is; the paragraphs of [diff.library] do not. -/
theorem iso_diffref_entries_are_iso : ∀ e ∈ isoEntries, e.difficulty.isSome = true ↔
    e.label ∉ libraryLabels := by
  intro e he
  by_cases hs : e.label ∈ libraryLabels
  · have h : ((isoEntries.filter fun e => e.label ∈ libraryLabels).all
        fun e => e.difficulty.isNone) = true := by decide
    have hm : e ∈ isoEntries.filter fun e => e.label ∈ libraryLabels :=
      List.mem_filter.mpr ⟨he, by simp [hs]⟩
    have h' : e.difficulty.isNone = true := List.all_eq_true.mp h e hm
    simp only [hs]
    cases hd : e.difficulty with
    | none => simp
    | some a => rw [hd] at h'; exact absurd h' (by simp)
  · have h : ((isoEntries.filter fun e => !(e.label ∈ libraryLabels)).all
        fun e => e.difficulty.isSome) = true := by decide
    have hm : e ∈ isoEntries.filter fun e => !(e.label ∈ libraryLabels) :=
      List.mem_filter.mpr ⟨he, by simp [hs]⟩
    have h' : e.difficulty.isSome = true := List.all_eq_true.mp h e hm
    simp only [hs]
    cases hd : e.difficulty with
    | none => rw [hd] at h'; exact absurd h' (by simp)
    | some a => simp

/-- The [diff.cpp03] entries never carry a difficulty or prevalence
([diff.cpp03.general]/1 gives no such paragraphs). -/
theorem cpp03_entries_not_iso : ∀ e ∈ cpp03Entries, e.difficulty = none ∧ e.prevalence = none := by
  intro e he
  have h : ((cpp03Entries.all fun e => e.difficulty.isNone && e.prevalence.isNone)) = true := by
    decide
  have h' := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true] at h'
  simp only [Option.isNone] at h'
  cases hd : e.difficulty with
  | none =>
    cases hp : e.prevalence with
    | none => exact ⟨rfl, rfl⟩
    | some a => rw [hp] at h'; exact absurd h'.2 (by simp)
  | some a => rw [hd] at h'; exact absurd h'.1 (by simp)

end CppStd.Compatibility.Part02
