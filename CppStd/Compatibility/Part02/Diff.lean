import CppStd.Core

/-!
# Common structure of the entries of [diff.cpp03] and [diff.iso]

Every entry of Annex D (compatibility) has the same shape: the affected
subclause(s) of the earlier standard, a *Change*, a *Rationale*, an *Effect
on original feature*, and (for the C differences) a *Difficulty of
converting* and a *How wide* classification. This file fixes that shape; the
entries themselves, and the rules they describe, live in the sibling files.

Each `\diffref` in the LaTeX source is a numbered paragraph (`\pnum`), so the
paragraph count of a subclause of this annex is its number of entries.
-/

namespace CppStd.Compatibility.Part02

/-- The earlier standard a difference is stated against: ISO C++03
([diff.cpp03]) or ISO C ([diff.iso]). -/
inductive Baseline where
  | cpp03
  | isoC
  deriving Repr, DecidableEq, Inhabited

/-- The rules to apply: those of the earlier standard (`cpp03`, `isoC`) or of
this revision (`cpp`). -/
inductive Lang where
  | cpp03
  | isoC
  | cpp
  deriving Repr, DecidableEq, Inhabited

/-- The current draft is "this revision" for every baseline. -/
def Baseline.lang : Baseline → Lang
  | .cpp03 => .cpp03
  | .isoC => .isoC

/-- Classification of the *Effect on original feature* paragraphs of Annex D.
Each value names one of the recurring phrasings of the draft. -/
inductive EffectKind where
  /-- "Valid ISO C++03 code may fail to compile or produce different results
  in this revision of C++". -/
  | mayFailToCompileOrDiffer
  /-- "Change to semantics of well-defined feature." -/
  | semanticsChanged
  /-- "Change to semantics of well-defined expression." -/
  | expressionSemanticsChanged
  /-- "Deletion of semantically well-defined feature." -/
  | wellDefinedDeleted
  /-- "Deletion of feature that is incompatible with C++." -/
  | incompatibleDeleted
  /-- Valid code of the earlier standard "is ill-formed" / "is invalid" in
  this revision. -/
  | becomesIllFormed
  deriving Repr, DecidableEq, Inhabited

/-- *Difficulty of converting* ([diff.iso], common paragraph). -/
inductive Difficulty where
  /-- "Syntactic transformation." -/
  | syntacticTransformation
  /-- "Semantic transformation." -/
  | semanticTransformation
  /-- "Trivial". -/
  | trivial
  /-- "Can be automated." -/
  | canBeAutomated
  deriving Repr, DecidableEq, Inhabited

/-- *How wide* ([diff.iso], common paragraph): how common the affected
constructs are. -/
inductive Prevalence where
  | common
  | uncommon
  | occasionally
  | seldom
  | rare
  deriving Repr, DecidableEq, Inhabited

/-- One entry of Annex D: an `\diffref` block with its `\change`, `\effect`,
`\difficulty` and `\howwide` parts. The `\rationale` is non-normative and
is given in the docstring of each entry. -/
structure DiffEntry where
  /-- Subclause of Annex D that owns the entry. -/
  label : String
  /-- `\diffref{...}`: the affected subclause(s) of this document. -/
  affected : List String
  /-- `\effect`: classification of the effect on code written for the
  earlier standard. -/
  effect : EffectKind
  /-- `\difficulty`, present only in [diff.iso]. -/
  difficulty : Option Difficulty := none
  /-- `\howwide`, present only in [diff.iso]. -/
  prevalence : Option Prevalence := none
  deriving Repr, DecidableEq

namespace DiffEntry

/-- An entry belongs to the section whose prefix `p` is a prefix of its
label ([diff.cpp03.general]/1, [diff.iso.general]/1: the subclause lists
the differences "by the chapters of this document"). -/
def inSection (p : String) (e : DiffEntry) : Prop := p.toList <+: e.label.toList

/-- The entries of one section of the annex. -/
def under (p : String) (entries : List DiffEntry) : List DiffEntry :=
  entries.filter fun e => decide (p.toList <+: e.label.toList)

/-- Membership in a section amounts to membership in the list and the label
prefix. -/
theorem mem_under_iff {p : String} {entries : List DiffEntry} {e : DiffEntry} :
    e ∈ under p entries ↔ e ∈ entries ∧ inSection p e := by
  simp [under, inSection]

/-- Every entry of a list is listed by its own section. -/
theorem under_self (e : DiffEntry) (entries : List DiffEntry) (h : e ∈ entries) :
    e ∈ under e.label entries := by
  simp only [mem_under_iff, h, true_and]
  exact List.prefix_refl _

/-- Membership in a section ([diff.cpp03.general]/1, [diff.iso.general]/1)
amounts to membership in one of its immediate subclauses, provided every
entry's label names one of them. -/
theorem mem_under_partition {p : String} {names : List String} {entries : List DiffEntry}
    {e : DiffEntry} (he : e ∈ entries)
    (h : ∀ e ∈ entries, ∃ n ∈ names, inSection (p ++ "." ++ n) e) :
    e ∈ under p entries ↔ ∃ n ∈ names, e ∈ under (p ++ "." ++ n) entries := by
  constructor
  · intro hmem
    obtain ⟨n, hn, hp⟩ := h e he
    exact ⟨n, hn, (mem_under_iff (p := p ++ "." ++ n)).mpr ⟨he, hp⟩⟩
  · rintro ⟨n, hn, hmem⟩
    obtain ⟨h₁, h₂⟩ := mem_under_iff.mp hmem
    refine mem_under_iff.mpr ⟨h₁, ?_⟩
    have htoL : (p ++ "." ++ n).toList = p.toList ++ ("." ++ n).toList := by
      simp [String.toList_append]
    unfold inSection at h₂ ⊢
    rw [htoL] at h₂
    exact (List.prefix_append p.toList _).trans h₂

end DiffEntry

end CppStd.Compatibility.Part02
