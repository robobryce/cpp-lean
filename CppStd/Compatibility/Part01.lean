import CppStd.Compatibility.Part01.Core
import CppStd.Compatibility.Part01.Headers
import CppStd.Compatibility.Part01.PpNumber
import CppStd.Compatibility.Part01.Cpp26
import CppStd.Compatibility.Part01.Cpp23
import CppStd.Compatibility.Part01.Cpp20
import CppStd.Compatibility.Part01.Cpp17
import CppStd.Compatibility.Part01.Cpp14
import CppStd.Compatibility.Part01.Cpp11

set_option maxRecDepth 8000

/-!
# Annex D [diff]: Compatibility

Annex D lists, for each edition of C++ since C++ 2003, the changes in this
document that affect programs valid in that edition, by the chapters of this
document. This module assembles the entries of every `\diffref` and
`\nodiffref` paragraph of the unit and states what the *General* subclauses
say about them.
-/

namespace CppStd.Compatibility.Part01

/-- All entries of the unit in draft order: [diff.cpp26], [diff.cpp23],
[diff.cpp20], [diff.cpp17], [diff.cpp14], [diff.cpp11]. -/
def entries : List DiffEntry :=
  cpp26Entries ++ cpp23Entries ++ cpp20Entries ++ cpp17Entries ++ cpp14Entries ++ cpp11Entries

/-- The entries listed under [diff.cppNN], i.e. the differences between
this document and the edition `r`. -/
def entriesOf (r : Revision) : List DiffEntry := entries.filter fun e => e.since = r

@[simp] theorem entriesOf_cpp26 : entriesOf .cpp26 = cpp26Entries := by decide
@[simp] theorem entriesOf_cpp23 : entriesOf .cpp23 = cpp23Entries := by decide
@[simp] theorem entriesOf_cpp20 : entriesOf .cpp20 = cpp20Entries := by decide
@[simp] theorem entriesOf_cpp17 : entriesOf .cpp17 = cpp17Entries := by decide
@[simp] theorem entriesOf_cpp14 : entriesOf .cpp14 = cpp14Entries := by decide
@[simp] theorem entriesOf_cpp11 : entriesOf .cpp11 = cpp11Entries := by decide

/-- The annex section of each revision that lists entries, with the chapter
whose entries it holds and the section's label suffix ([diff.cpp26.basic],
[diff.cpp26.dcl], …). -/
def sections : List (Revision × Chapter × String) :=
  [ ⟨.cpp26, .basic, "basic"⟩, ⟨.cpp26, .dcl, "dcl"⟩, ⟨.cpp26, .class, "class"⟩,
    ⟨.cpp23, .lex, "lex"⟩, ⟨.cpp23, .expr, "expr"⟩, ⟨.cpp23, .dcl, "dcl.dcl"⟩,
    ⟨.cpp23, .temp, "temp"⟩, ⟨.cpp23, .cpp, "cpp"⟩, ⟨.cpp23, .library, "library"⟩,
    ⟨.cpp23, .mem, "mem"⟩, ⟨.cpp23, .strings, "strings"⟩, ⟨.cpp23, .io, "io"⟩,
    ⟨.cpp23, .depr, "depr"⟩,
    ⟨.cpp20, .lex, "lex"⟩, ⟨.cpp20, .expr, "expr"⟩, ⟨.cpp20, .stmt, "stmt"⟩,
    ⟨.cpp20, .dcl, "dcl"⟩, ⟨.cpp20, .over, "over"⟩, ⟨.cpp20, .temp, "temp"⟩,
    ⟨.cpp20, .library, "library"⟩, ⟨.cpp20, .concepts, "concepts"⟩,
    ⟨.cpp20, .mem, "memory"⟩, ⟨.cpp20, .utilities, "utilities"⟩,
    ⟨.cpp20, .containers, "containers"⟩, ⟨.cpp20, .strings, "strings"⟩,
    ⟨.cpp20, .thread, "thread"⟩,
    ⟨.cpp17, .lex, "lex"⟩, ⟨.cpp17, .basic, "basic"⟩, ⟨.cpp17, .expr, "expr"⟩,
    ⟨.cpp17, .dcl, "dcl.dcl"⟩, ⟨.cpp17, .class, "class"⟩, ⟨.cpp17, .over, "over"⟩,
    ⟨.cpp17, .temp, "temp"⟩, ⟨.cpp17, .except, "except"⟩, ⟨.cpp17, .library, "library"⟩,
    ⟨.cpp17, .containers, "containers"⟩, ⟨.cpp17, .iterators, "iterators"⟩,
    ⟨.cpp17, .algorithms, "alg.reqs"⟩, ⟨.cpp17, .io, "input.output"⟩,
    ⟨.cpp17, .depr, "depr"⟩,
    ⟨.cpp14, .lex, "lex"⟩, ⟨.cpp14, .expr, "expr"⟩, ⟨.cpp14, .dcl, "dcl.dcl"⟩,
    ⟨.cpp14, .class, "class"⟩, ⟨.cpp14, .temp, "temp"⟩, ⟨.cpp14, .except, "except"⟩,
    ⟨.cpp14, .library, "library"⟩, ⟨.cpp14, .utilities, "utilities"⟩,
    ⟨.cpp14, .containers, "containers"⟩, ⟨.cpp14, .strings, "string"⟩,
    ⟨.cpp14, .depr, "depr"⟩,
    ⟨.cpp11, .lex, "lex"⟩, ⟨.cpp11, .basic, "basic"⟩, ⟨.cpp11, .expr, "expr"⟩,
    ⟨.cpp11, .dcl, "dcl.dcl"⟩, ⟨.cpp11, .library, "library"⟩,
    ⟨.cpp11, .io, "input.output"⟩ ]

/-- The chapter of an entry: the chapter of its affected subclauses; a
`\nodiffref` entry belongs to the [depr] chapter. -/
def DiffEntry.chapter (e : DiffEntry) : Chapter :=
  match e.affected with
  | [] => .depr
  | l :: _ => chapterOf l

/-- Whether the annex has a section for the entry's revision and chapter. -/
def hasSection (e : DiffEntry) : Bool :=
  sections.any fun (r, c, _) => decide (r = e.since) && decide (c = e.chapter)

/-- Every entry appears in a section of the annex: the section for its
revision and chapter exists. -/
theorem entries_have_section : ∀ e ∈ entries, hasSection e = true := by
  simp only [entries]; decide

theorem exists_section_of_entry (e : DiffEntry) (he : e ∈ entries) :
    ∃ s, (e.since, e.chapter, s) ∈ sections := by
  have h := entries_have_section e he
  simp only [hasSection, List.any_eq_true] at h
  obtain ⟨⟨r, c, s⟩, hs, hr⟩ := h
  simp only [Bool.and_eq_true] at hr
  obtain ⟨hr1, hr2⟩ := hr
  exact ⟨s, by simpa [of_decide_eq_true hr1, of_decide_eq_true hr2] using hs⟩

/-- The annex lists exactly one entry per `\diffref`/`\nodiffref` paragraph of
the unit. -/
theorem entries_length : entries.length = 104 := by
  simp [entries, cpp26Entries, cpp23Entries, cpp20Entries, cpp17Entries, cpp14Entries, cpp11Entries]

/-- Every entry is listed under the revision whose code it affects. -/
theorem entries_since_mem (e : DiffEntry) (he : e ∈ entries) :
    e.since = .cpp26 ∨ e.since = .cpp23 ∨ e.since = .cpp20 ∨ e.since = .cpp17 ∨
      e.since = .cpp14 ∨ e.since = .cpp11 := by
  simp only [entries] at he
  revert he; revert e; decide

/-- The total differences between this document and edition `r`: every entry
listed under [diff.cppNN] for an edition `NN` after `r` ("in addition to
those listed above"). -/
def differencesWith (r : Revision) : List DiffEntry :=
  entries.filter fun e => r ≤ e.since

/-- Each edition's own entries are among the differences with that edition. -/
theorem entriesOf_subset_differencesWith (r : Revision) :
    ∀ e ∈ entriesOf r, e ∈ differencesWith r := by
  intro e he
  simp only [entriesOf, differencesWith, List.mem_filter] at he ⊢
  have hsince := of_decide_eq_true he.2
  subst hsince
  exact ⟨he.1, decide_eq_true (Revision.le_refl _)⟩

/-- The differences accumulate: every difference with a later edition is also
a difference with an earlier one. -/
theorem differencesWith_mono {r s : Revision} (h : s ≤ r) (e : DiffEntry)
    (he : e ∈ differencesWith r) : e ∈ differencesWith s := by
  simp only [differencesWith, List.mem_filter] at he ⊢
  have h2 := of_decide_eq_true he.2
  exact ⟨he.1, decide_eq_true (p := s ≤ e.since) (Revision.le_trans h h2)⟩

/-- Differences with C++ 2011 comprise every entry of the unit. -/
theorem differencesWith_cpp11 : differencesWith .cpp11 = entries := by
  simp only [differencesWith]
  refine List.filter_eq_self.mpr ?_
  intro e he
  have h := entries_since_mem e he
  rcases h with h | h | h | h | h | h <;> rw [h] <;> decide

/-- There are no differences between this document and itself. -/
theorem differencesWith_current : differencesWith .current = [] := by
  simp only [differencesWith]
  rw [List.filter_eq_nil_iff.mpr]
  intro e he
  have h := entries_since_mem e he
  rcases h with h | h | h | h | h | h <;> rw [h] <;> decide

/-- The six *General* paragraphs: subclause [diff.cppNN] lists, by the
chapters of this document, the differences between C++ and ISO C++NN, in
addition to those listed above. -/
theorem general_paragraphs : ∀ r ∈ [.cpp26, .cpp23, .cpp20, .cpp17, .cpp14, .cpp11],
    (∀ e ∈ entriesOf r, e.since = r) ∧ (∀ e ∈ entriesOf r, ∃ s, (r, e.chapter, s) ∈ sections) := by
  intro r _hr
  have h1 : ∀ e ∈ entriesOf r, e.since = r := by
    intro e he
    simp only [entriesOf, List.mem_filter] at he
    exact of_decide_eq_true he.2
  refine ⟨h1, fun e he => ?_⟩
  have hm := (entriesOf_subset_differencesWith r) e he
  simp only [differencesWith, List.mem_filter] at hm
  obtain ⟨s, hs⟩ := exists_section_of_entry e hm.1
  exact ⟨s, by rw [h1 e he] at hs; exact hs⟩

/-- Revision names as the draft's macros spell them, for the *General*
paragraphs ([diff.cpp26.general] … [diff.cpp11.general]). -/
theorem general_names : Revision.name .cpp26 = "C++ 2026" ∧ Revision.name .cpp23 = "C++ 2023" ∧
    Revision.name .cpp20 = "C++ 2020" ∧ Revision.name .cpp17 = "C++ 2017" ∧
    Revision.name .cpp14 = "C++ 2014" ∧ Revision.name .cpp11 = "C++ 2011" := by decide

end CppStd.Compatibility.Part01
