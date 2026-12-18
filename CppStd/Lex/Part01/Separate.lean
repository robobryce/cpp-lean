import CppStd.Core
import CppStd.Lex.Charset
import CppStd.Lex.Phases

/-!
# [lex.separate] Separate translation

The preprocessing translation unit of a source file: the source file
together with all headers and source files included via `#include`, less any
source lines skipped by conditional inclusion, as modified by the
implementation-defined behavior of conditionally-supported directives and
pragmas.
-/

namespace CppStd.Lex.Part01

open CppStd.Lex

/-- [lex.separate]/1: identity of a source file or header. -/
abbrev FileId := Nat

/-- [lex.separate]/1: the text of the program is kept in units called
*source files*. A source file is its identification and its lines, each a
sequence of translation character set elements (the result of translation
phases 1 and 2 for that file, without the terminating new-lines). -/
structure SourceFile where
  /-- Name or other identity of the file. -/
  id : FileId
  /-- The lines of the file, in order. -/
  lines : List (List TChar)
  deriving Repr

instance : Inhabited SourceFile where default := ⟨0, []⟩

/-- A line of a file, identified by the file and the index of the line. -/
structure SourceLine where
  file : FileId
  /-- Index of the line in the file. -/
  index : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [lex.separate]/1: the implementation-defined behavior of
conditionally-supported directives ([cpp.pre]) and pragmas ([cpp.pragma]): a
modification of the text of a line (the identity for every line in an
implementation supporting none). -/
structure DirectiveBehavior where
  /-- Modification applied to the text of a source line. -/
  modify : SourceLine → List TChar → List TChar
  deriving Inhabited

/-- [lex.separate]/1: the `#include` relation ([cpp.include]) as seen by
this clause: whether a source line is an `#include` directive naming the
header or source file. -/
abbrev IncludesLine := SourceLine → FileId → Bool

/-- Non-decreasing sequence of natural numbers. -/
def SortedLe : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: ys => x ≤ y ∧ SortedLe (y :: ys)

/-- The lines `0, 1, …` of a file, in order. -/
def lineList (file : FileId) : Nat → List (List TChar) → List SourceLine
  | _, [] => []
  | i, _ :: ls => { file := file, index := i } :: lineList file (i + 1) ls

theorem lineList_sorted (file : FileId) (ls : List (List TChar)) (i : Nat) :
    SortedLe ((lineList file i ls).map (·.index)) := by
  induction ls generalizing i with
  | nil => exact True.intro
  | cons l ls ih =>
    cases ls with
    | nil => exact True.intro
    | cons l' ls' =>
      show SortedLe (i :: _)
      exact ⟨Nat.le_succ i, ih (i + 1)⟩

theorem lineList_lt (file : FileId) (ls : List (List TChar)) (i : Nat) :
    ∀ l ∈ lineList file i ls, l.file = file ∧ i ≤ l.index ∧ l.index < i + ls.length := by
  induction ls generalizing i with
  | nil => simp [lineList]
  | cons l ls ih =>
    intro a ha
    simp only [lineList, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨rfl, Nat.le_refl _, by
        show ({ file := file, index := i } : SourceLine).index < i + (l :: ls).length
        simp only [List.length_cons]
        omega⟩

    · obtain ⟨h1, h2, h3⟩ := ih (i + 1) a ha
      exact ⟨h1, Nat.le_trans (Nat.le_succ i) h2, by
        simp only [List.length_cons]
        omega⟩

theorem lineList_filter_self (file : FileId) (ls : List (List TChar)) (i : Nat) :
    (lineList file i ls).filter (·.file = file) = lineList file i ls := by
  induction ls generalizing i with
  | nil => rfl
  | cons l ls ih => simp [lineList, ih]

theorem lineList_length (file : FileId) (ls : List (List TChar)) (i : Nat) :
    (lineList file i ls).length = ls.length := by
  induction ls generalizing i with
  | nil => rfl
  | cons l ls ih => simp [lineList, ih]

/-- [lex.separate]/1: the result of the `#include` process of [cpp.include]:
which lines of which files take part in the preprocessing translation unit,
in order. -/
structure IncludeProcess where
  /-- The root source file. -/
  root : SourceFile
  /-- Every header or source file included (transitively) via `#include`,
  together with the root. -/
  files : List SourceFile
  /-- The root participates. -/
  root_mem : root ∈ files
  /-- Files are identified by `id`. -/
  unique_ids : files.Pairwise (fun a b => a.id ≠ b.id)
  /-- The `#include` relation. -/
  includes : IncludesLine
  /-- The lines of the participating files that form the unit, in order. -/
  order : List SourceLine
  /-- Each ordered line exists in a participating file. -/
  order_exists : ∀ l ∈ order, ∃ f ∈ files, f.id = l.file ∧ l.index < f.lines.length
  /-- The lines of each file appear in increasing index order (the traversal
  never goes backwards within a file). -/
  order_mono : ∀ f ∈ files, SortedLe ((order.filter (·.file = f.id)).map (·.index))
  /-- Every file other than the root is included by a line of the unit
  (so the unit contains *all* included files). -/
  included : ∀ f ∈ files, f.id ≠ root.id → ∃ l ∈ order, includes l f.id = true

instance : Inhabited IncludeProcess where
  default :=
    { root := default
      files := [default]
      root_mem := List.mem_singleton_self _
      unique_ids := by simp
      includes := default
      order := []
      order_exists := by simp
      order_mono := by
        intro f hf
        cases hf
        all_goals exact True.intro
      included := by
        intro g hg hid
        simp only [List.mem_singleton] at hg
        subst hg
        exact absurd rfl hid }

/-! ## The preprocessing translation unit -/

/-- [lex.separate]/1: a *preprocessing translation unit*: a source file
together with all headers and source files included via `#include` (the
include process), less any source lines skipped by conditional inclusion
([cpp.cond]), as modified by the implementation-defined behavior of
conditionally-supported directives and pragmas. -/
structure PreprocessingTranslationUnit where
  /-- The source file and everything it includes. -/
  process : IncludeProcess
  /-- Source lines skipped by conditional inclusion preprocessing directives. -/
  skipped : List SourceLine
  /-- Implementation-defined behavior of conditionally-supported directives
  and pragmas. -/
  behavior : DirectiveBehavior

instance : Inhabited PreprocessingTranslationUnit where
  default := ⟨default, [], default⟩

namespace PreprocessingTranslationUnit

/-- The lines of the unit: the ordered lines that are not skipped. -/
def lines (u : PreprocessingTranslationUnit) : List SourceLine :=
  u.process.order.filter (· ∉ u.skipped)

/-- The (modified) text of one line of the unit. -/
def lineText (u : PreprocessingTranslationUnit) (l : SourceLine) : List TChar :=
  match u.process.files.find? (·.id = l.file) with
  | some f => u.behavior.modify l (f.lines.getD l.index [])
  | none => u.behavior.modify l []

/-- The complete text of the unit, lines separated by new-line characters. -/
def text (u : PreprocessingTranslationUnit) : List TChar :=
  (u.lines.map u.lineText).intersperse ['\n'] |>.flatten

/-- Nothing kept is skipped. -/
theorem lines_not_skipped (u : PreprocessingTranslationUnit) :
    ∀ l ∈ u.lines, l ∉ u.skipped := by
  intro l h
  simp only [lines, List.mem_filter] at h
  exact of_decide_eq_true h.2

/-- Every line of the unit is a line of a participating file. -/
theorem lines_exist (u : PreprocessingTranslationUnit) :
    ∀ l ∈ u.lines, ∃ f ∈ u.process.files, f.id = l.file ∧ l.index < f.lines.length := by
  intro l h
  simp only [lines, List.mem_filter] at h
  exact u.process.order_exists l h.1

/-- A source file without inclusions: the unit consists of exactly its lines,
unmodified. -/
def ofSourceFile (f : SourceFile) : PreprocessingTranslationUnit where
  process :=
    { root := f
      files := [f]
      root_mem := List.mem_singleton_self _
      unique_ids := by simp
      includes := fun _ _ => false
      order := lineList f.id 0 f.lines
      order_exists := by
        intro l h
        exact ⟨f, List.mem_singleton_self _, (lineList_lt f.id f.lines 0 l h).1.symm, by
          have := (lineList_lt f.id f.lines 0 l h).2.2
          omega⟩
      order_mono := by
        intro f' hf
        simp only [List.mem_singleton] at hf
        subst hf
        show SortedLe (List.map (fun x => x.index) ((lineList f'.id 0 f'.lines).filter (fun x => decide (x.file = f'.id))))
        rw [lineList_filter_self]
        exact lineList_sorted f'.id f'.lines 0
      included := by
        intro g hg hid
        simp only [List.mem_singleton] at hg
        subst hg
        exact absurd rfl hid }
  skipped := []
  behavior := { modify := fun _ => id }

end PreprocessingTranslationUnit

end CppStd.Lex.Part01
