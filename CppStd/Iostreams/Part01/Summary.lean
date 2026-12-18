import CppStd.Core

/-!
# [input.output.general] General

Draft: `source/iostreams.tex`, lines 7–48: the summary of the input/output
library, Table [iostreams.summary].
-/

namespace CppStd.Iostreams.Part01

/-- Subclauses of [input.output] named in Table [iostreams.summary]. -/
inductive Subclause where
  /-- [iostreams.requirements] -/
  | requirements
  /-- [iostream.forward] -/
  | forward
  /-- [iostream.objects] -/
  | objects
  /-- [iostreams.base] -/
  | base
  /-- [stream.buffers] -/
  | buffers
  /-- [iostream.format] -/
  | format
  /-- [string.streams] -/
  | stringStreams
  /-- [span.streams] -/
  | spanStreams
  /-- [file.streams] -/
  | fileStreams
  /-- [syncstream] -/
  | syncstream
  /-- [filesystems] -/
  | filesystems
  /-- [c.files] -/
  | cFiles
  deriving Repr, DecidableEq, Inhabited

/-- Stable label of each subclause (the `\ref` column of the table). -/
def Subclause.label : Subclause → String
  | .requirements => "iostreams.requirements"
  | .forward => "iostream.forward"
  | .objects => "iostream.objects"
  | .base => "iostreams.base"
  | .buffers => "stream.buffers"
  | .format => "iostream.format"
  | .stringStreams => "string.streams"
  | .spanStreams => "span.streams"
  | .fileStreams => "file.streams"
  | .syncstream => "syncstream"
  | .filesystems => "filesystems"
  | .cFiles => "c.files"

/-- One row of Table [iostreams.summary]: subclause, contents, headers. -/
structure SummaryRow where
  /-- The `\ref` column. -/
  subclause : Subclause
  /-- The contents column. -/
  contents : String
  /-- The header column; several headers are listed for one subclause. -/
  headers : List String
  deriving Repr, DecidableEq

/-- Table [iostreams.summary]: Input/output library summary. -/
def summaryTable : List SummaryRow :=
  [⟨.requirements, "Requirements", []⟩,
   ⟨.forward, "Forward declarations", ["<iosfwd>"]⟩,
   ⟨.objects, "Standard iostream objects", ["<iostream>"]⟩,
   ⟨.base, "Iostreams base classes", ["<ios>"]⟩,
   ⟨.buffers, "Stream buffers", ["<streambuf>"]⟩,
   ⟨.format, "Formatting and manipulators", ["<istream>", "<ostream>", "<iomanip>", "<print>"]⟩,
   ⟨.stringStreams, "String streams", ["<sstream>"]⟩,
   ⟨.spanStreams, "Span-based streams", ["<spanstream>"]⟩,
   ⟨.fileStreams, "File streams", ["<fstream>"]⟩,
   ⟨.syncstream, "Synchronized output streams", ["<syncstream>"]⟩,
   ⟨.filesystems, "File systems", ["<filesystem>"]⟩,
   ⟨.cFiles, "C library files", ["<cstdio>", "<cinttypes>"]⟩]

/-- Table [iostreams.summary] has twelve rows. -/
theorem summaryTable_length : summaryTable.length = 12 := by decide

/-- The rows, by subclause label, in table order. -/
theorem summaryTable_labels : (summaryTable.map (·.subclause.label)) =
    ["iostreams.requirements", "iostream.forward", "iostream.objects", "iostreams.base",
     "stream.buffers", "iostream.format", "string.streams", "span.streams", "file.streams",
     "syncstream", "filesystems", "c.files"] := by decide

/-- Each subclause occurs in exactly one row. -/
theorem summaryTable_nodup : (summaryTable.map (·.subclause)).Nodup := by decide

/-- Elements with equal keys in a list whose key images are distinct are
equal. -/
theorem eq_of_mem_of_key_eq {α : Type} {K : Type} [DecidableEq K] (l : List α) (key : α → K)
    (hk : (l.map key).Nodup) : ∀ a ∈ l, ∀ b ∈ l, key a = key b → a = b := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons c l ih =>
    intro a ha b hb h
    have hnodup := List.nodup_cons.mp hk
    rcases List.mem_cons.mp ha with ha | ha
    · rcases List.mem_cons.mp hb with hb | hb
      · simp [ha, hb]
      · exfalso
        apply hnodup.1
        show key c ∈ List.map key l
        rw [← ha, h]
        exact List.mem_map_of_mem hb
    · rcases List.mem_cons.mp hb with hb | hb
      · exfalso
        apply hnodup.1
        show key c ∈ List.map key l
        rw [← hb, ← h]
        exact List.mem_map_of_mem ha
      · exact ih hnodup.2 a ha b hb h

/-- The unique row of a subclause. -/
def rowOf : Subclause → SummaryRow
  | .requirements => ⟨.requirements, "Requirements", []⟩
  | .forward => ⟨.forward, "Forward declarations", ["<iosfwd>"]⟩
  | .objects => ⟨.objects, "Standard iostream objects", ["<iostream>"]⟩
  | .base => ⟨.base, "Iostreams base classes", ["<ios>"]⟩
  | .buffers => ⟨.buffers, "Stream buffers", ["<streambuf>"]⟩
  | .format => ⟨.format, "Formatting and manipulators", ["<istream>", "<ostream>", "<iomanip>", "<print>"]⟩
  | .stringStreams => ⟨.stringStreams, "String streams", ["<sstream>"]⟩
  | .spanStreams => ⟨.spanStreams, "Span-based streams", ["<spanstream>"]⟩
  | .fileStreams => ⟨.fileStreams, "File streams", ["<fstream>"]⟩
  | .syncstream => ⟨.syncstream, "Synchronized output streams", ["<syncstream>"]⟩
  | .filesystems => ⟨.filesystems, "File systems", ["<filesystem>"]⟩
  | .cFiles => ⟨.cFiles, "C library files", ["<cstdio>", "<cinttypes>"]⟩

theorem rowOf_mem (s : Subclause) : rowOf s ∈ summaryTable := by cases s <;> decide

theorem rowOf_subclause (s : Subclause) : (rowOf s).subclause = s := by cases s <;> rfl

/-- Every subclause constructor has a row, and no two rows share a subclause. -/
theorem summaryTable_complete (s : Subclause) :
    (∃ r, r ∈ summaryTable ∧ r.subclause = s) ∧
    ∀ r₁ r₂, r₁ ∈ summaryTable → r₂ ∈ summaryTable → r₁.subclause = s → r₂.subclause = s →
      r₁ = r₂ := by
  refine ⟨⟨rowOf s, rowOf_mem s, rowOf_subclause s⟩, ?_⟩
  intro r₁ r₂ h₁ h₂ e₁ e₂
  exact eq_of_mem_of_key_eq summaryTable (·.subclause) summaryTable_nodup r₁ h₁ r₂ h₂ (e₁.trans e₂.symm)

/-- The component kinds enumerated in [input.output.general]/2. -/
inductive ComponentKind where
  /-- "requirements for stream parameters" -/
  | streamParameters
  /-- "forward declarations of iostreams" -/
  | forwardDeclarations
  /-- "predefined iostreams objects" -/
  | predefinedObjects
  /-- "base iostreams classes" -/
  | baseClasses
  /-- "stream buffering" -/
  | streamBuffering
  /-- "stream formatting and manipulators" -/
  | formatting
  /-- "string streams" -/
  | stringStreams
  /-- "file streams" -/
  | fileStreams
  deriving Repr, DecidableEq, Inhabited

/-- [input.output.general]/2: the subclause describing each kind of component. -/
def ComponentKind.subclause : ComponentKind → Subclause
  | .streamParameters => .requirements
  | .forwardDeclarations => .forward
  | .predefinedObjects => .objects
  | .baseClasses => .base
  | .streamBuffering => .buffers
  | .formatting => .format
  | .stringStreams => .stringStreams
  | .fileStreams => .fileStreams

/-- Distinct kinds of component have distinct subclauses. -/
theorem ComponentKind_subclause_injective (a b : ComponentKind) (h : a.subclause = b.subclause) :
    a = b := by
  cases a <;> cases b <;> simp_all [ComponentKind.subclause]

/-- Each kind of component listed in [input.output.general]/2 has exactly one
row of Table [iostreams.summary] (the rows [iostreams.requirements] through
[file.streams]). -/
theorem ComponentKind_has_row (k : ComponentKind) :
    (∃ r, r ∈ summaryTable ∧ r.subclause = k.subclause) ∧
    ∀ r₁ r₂, r₁ ∈ summaryTable → r₂ ∈ summaryTable → r₁.subclause = k.subclause →
      r₂.subclause = k.subclause → r₁ = r₂ := by
  cases k <;> exact summaryTable_complete _

/-- All headers named in Table [iostreams.summary], in table order. -/
def summaryHeaders : List String := summaryTable.flatMap (·.headers)

#guard summaryHeaders.length = 15

/-- The header column entries are all distinct. -/
theorem summaryHeaders_nodup : summaryHeaders.Nodup := by decide

/-- Each header of Table [iostreams.summary] occurs in exactly one row. -/
theorem summaryHeaders_unique_row (h : String) : summaryHeaders.count h ≤ 1 := by
  rw [List.Nodup.count summaryHeaders_nodup]
  split <;> omega

/-- Every header of the table is provided by a row. -/
theorem summaryHeaders_mem (h : String) : h ∈ summaryHeaders ↔
    ∃ r, r ∈ summaryTable ∧ h ∈ r.headers := by
  simp [summaryHeaders, List.mem_flatMap]

/-- The header that provides the components of each kind of
[input.output.general]/2 ([input.output.general]/1: components that C++
programs may use to perform input/output operations). -/
def ComponentKind.headers : ComponentKind → List String
  | .streamParameters => []
  | .forwardDeclarations => ["<iosfwd>"]
  | .predefinedObjects => ["<iostream>"]
  | .baseClasses => ["<ios>"]
  | .streamBuffering => ["<streambuf>"]
  | .formatting => ["<istream>", "<ostream>", "<iomanip>", "<print>"]
  | .stringStreams => ["<sstream>"]
  | .fileStreams => ["<fstream>"]

/-- The headers of each kind are those of the table row for that kind. -/
theorem ComponentKind_headers_eq (k : ComponentKind) :
    k.headers = ((summaryTable.filter (·.subclause = k.subclause)).flatMap (·.headers)) := by
  cases k <;> decide

end CppStd.Iostreams.Part01
