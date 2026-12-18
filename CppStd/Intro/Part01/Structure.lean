import CppStd.Core

/-!
# [intro.structure] Structure of this document
-/

namespace CppStd.Intro.Part01

/-- The kind of a top-level clause of this document. -/
inductive ClauseKind where
  /-- [intro]: general principles. -/
  | introduction
  /-- [lex] through [cpp]: the \Cpp programming language. -/
  | language
  /-- [library]: introduction to the library. -/
  | libraryIntroduction
  /-- [support] through [exec]: the \Cpp standard library. -/
  | library
  /-- [gram]: repeats all syntactic specifications. -/
  | grammarSummary
  /-- [implimits]: recommended lower bounds on capacity. -/
  | implementationLimits
  /-- [diff]: evolution since the first published description and differences
  from C. -/
  | compatibility
  /-- [depr]: features that exist solely for compatibility purposes. -/
  | deprecated
  /-- [uaxid]: how [UAX 31] has been applied. -/
  | unicodeIdentifiers
  deriving Repr, DecidableEq, Inhabited

/-- A top-level clause (chapter or annex) of this document. -/
structure Clause where
  /-- Stable label, as used in cross references. -/
  label : String
  title : String
  kind : ClauseKind
  deriving Repr, DecidableEq, Inhabited

/-- [intro.structure]/1–5: the top-level clauses in document order. -/
def document : List Clause :=
  [ { label := "intro", title := "General principles", kind := .introduction },
    { label := "lex", title := "Lexical conventions", kind := .language },
    { label := "basic", title := "Basics", kind := .language },
    { label := "expr", title := "Expressions", kind := .language },
    { label := "stmt", title := "Statements", kind := .language },
    { label := "dcl", title := "Declarations", kind := .language },
    { label := "module", title := "Modules", kind := .language },
    { label := "class", title := "Classes", kind := .language },
    { label := "over", title := "Overloading", kind := .language },
    { label := "temp", title := "Templates", kind := .language },
    { label := "except", title := "Exception handling", kind := .language },
    { label := "cpp", title := "Preprocessing directives", kind := .language },
    { label := "library", title := "Library introduction", kind := .libraryIntroduction },
    { label := "support", title := "Language support library", kind := .library },
    { label := "concepts", title := "Concepts library", kind := .library },
    { label := "diagnostics", title := "Diagnostics library", kind := .library },
    { label := "mem", title := "Memory management library", kind := .library },
    { label := "meta", title := "Metaprogramming library", kind := .library },
    { label := "utilities", title := "General utilities library", kind := .library },
    { label := "containers", title := "Containers library", kind := .library },
    { label := "iterators", title := "Iterators library", kind := .library },
    { label := "ranges", title := "Ranges library", kind := .library },
    { label := "algorithms", title := "Algorithms library", kind := .library },
    { label := "strings", title := "Strings library", kind := .library },
    { label := "text", title := "Text processing library", kind := .library },
    { label := "numerics", title := "Numerics library", kind := .library },
    { label := "time", title := "Time library", kind := .library },
    { label := "input.output", title := "Input/output library", kind := .library },
    { label := "thread", title := "Concurrency support library", kind := .library },
    { label := "exec", title := "Execution control library", kind := .library },
    { label := "gram", title := "Grammar summary", kind := .grammarSummary },
    { label := "implimits", title := "Implementation quantities", kind := .implementationLimits },
    { label := "diff", title := "Compatibility", kind := .compatibility },
    { label := "depr", title := "Compatibility features", kind := .deprecated },
    { label := "uaxid", title := "Use of Unicode in identifiers", kind := .unicodeIdentifiers } ]

/-- [intro.structure]/1: the clauses [lex] through [cpp] (the last core
chapter) describe the \Cpp programming language. -/
def languageClauses : List Clause := document.filter (·.kind == .language)

/-- [intro.structure]/2: the library clauses: [support] through [exec] (the
first through the last library chapter) and [depr]. -/
def libraryClauses : List Clause :=
  document.filter fun c => c.kind == .library || c.kind == .deprecated

/-- Clauses of the core language, [intro] through [cpp]: the range over which
constant evaluation never exhibits behavior specified as erroneous or
undefined. -/
def coreClauses : List Clause :=
  document.filter fun c => c.kind == .introduction || c.kind == .language

def isCoreClause (label : String) : Bool := coreClauses.any (·.label == label)

/-- Whether a subclause label `l` (possibly of the form `intro.abstract`) is
in one of the given clauses: its first dotted component is a clause label. -/
def inClauses (clauses : List Clause) (l : String) : Bool :=
  clauses.any fun c => l == c.label || (c.label ++ ".").isPrefixOf l

#guard document.length == 35
#guard languageClauses.map (·.label) == ["lex", "basic", "expr", "stmt", "dcl", "module", "class", "over", "temp", "except", "cpp"]
#guard libraryClauses.map (·.label) ==
  ["support", "concepts", "diagnostics", "mem", "meta", "utilities", "containers", "iterators",
    "ranges", "algorithms", "strings", "text", "numerics", "time", "input.output", "thread", "exec", "depr"]
#guard coreClauses.length == 12
#guard isCoreClause "cpp" && isCoreClause "intro"
#guard !isCoreClause "support" && !isCoreClause "library"
#guard inClauses coreClauses "intro.abstract" && inClauses coreClauses "expr.const.core"
#guard !inClauses libraryClauses "basic" && inClauses libraryClauses "depr.cpp26"

/-- [intro.structure]/1: the language clauses are a contiguous run of the
document, starting at [lex] and ending at [cpp], and every clause between them
describes the language. -/
theorem languageClauses_contiguous :
    languageClauses = (document.drop 1).takeWhile (·.kind == .language) := by decide

/-- [intro.structure]/2: [support] through [exec] is contiguous, and [depr]
is the only other library clause. -/
theorem libraryClauses_split :
    libraryClauses = (document.drop 13).takeWhile (·.kind == .library) ++
      document.filter (·.kind == .deprecated) := by decide

/-- Every clause of the document is in exactly one of the groups named in
[intro.structure]/1–5: the language, the library clauses, the grammar summary,
the implementation limits, the compatibility summary and the identifier annex. -/
theorem document_partition (c : Clause) (h : c ∈ document) :
    c ∈ languageClauses ∨ c ∈ libraryClauses ∨
      c.label ∈ (["intro", "library", "gram", "implimits", "diff", "uaxid"] : List String) := by
  have h' : ∀ c ∈ document, c ∈ languageClauses ∨ c ∈ libraryClauses ∨
      c.label ∈ (["intro", "library", "gram", "implimits", "diff", "uaxid"] : List String) := by
    decide
  exact h' c h

/-! ### The parts of the document -/

/-- Status of a requirement of [UAX 31] in the list of [uaxid]: whether it is
enforced, guaranteed, or applicable to the standard. -/
inductive UaxStatus where
  | enforced
  | guaranteed
  | notApplicable
  deriving Repr, DecidableEq, Inhabited

/-- One requirement of [UAX 31] and its status in this document. -/
structure UaxRequirement where
  /-- Identifier of the requirement within [UAX 31]. -/
  id : String
  status : UaxStatus
  deriving Repr, DecidableEq, Inhabited

/-- [intro.structure]/5: [uaxid] provides a list of all requirements of
[UAX 31] with their status; the list is complete when every requirement of the
standard appears in it (the standard's set of requirements is a parameter). -/
def UaxOutline.isComplete (uaxRequirements : List String) (outline : List UaxRequirement) : Prop :=
  ∀ r ∈ uaxRequirements, ∃ u ∈ outline, u.id = r

/-- The outline lists each requirement at most once. -/
def UaxOutline.isUnambiguous (outline : List UaxRequirement) : Prop :=
  ∀ u ∈ outline, ∀ v ∈ outline, u.id = v.id → u = v

/-! ### Implementation limits -/

/-- A quantity that a conforming implementation may limit ([implimits]). -/
structure Quantity where
  /-- Name of the quantity, e.g. "Nesting levels of compound statements". -/
  name : String
  /-- The potential minimum supported value recommended for it by [implimits]. -/
  minimum : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [intro.structure]/3: [implimits] recommends lower bounds on the capacity of
conforming implementations. An implementation's capacity meets the
recommendation for a quantity if its limit, where known, is at least the
minimum. -/
def MeetsRecommendedCapacity (limitOf : Quantity → Option Nat) : Prop :=
  ∀ (q : Quantity) (n : Nat), limitOf q = some n → q.minimum ≤ n

/-- An implementation that documents a limit below the recommended minimum for
some quantity does not meet the recommendation. -/
theorem not_meetsRecommendedCapacity_of_lt {limitOf : Quantity → Option Nat} {q : Quantity}
    {n : Nat} (h : limitOf q = some n) (hlt : n < q.minimum) :
    ¬ MeetsRecommendedCapacity limitOf := by
  intro H
  have := H q n h
  omega

end CppStd.Intro.Part01
