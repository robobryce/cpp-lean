import CppStd.Core
import CppStd.Lex.Token

/-!
# [diff] Compatibility — shared vocabulary of Annex D

Annex D lists, per earlier revision of C++, the changes in this document that
affect programs valid in that revision. Each entry (`\diffref` or
`\nodiffref` paragraph) names the affected subclauses, states a *Change*, a
*Rationale* and the *Effect on original feature*, and usually gives a code
example with the status of each construct before and after.

The vocabulary here: the revisions named by the annex, the status of a
construct under a revision, the classification of effects, the structure of an
entry, and two small executable models that many entries share — a maximal
munch tokenizer ([lex.pptoken]) and a miniature overload resolution
([over.match]).
-/

namespace CppStd.Compatibility.Part01

/-! ## Revisions named by [diff] -/

/-- The editions of C++ that Annex D names, in chronological order; `current`
is this document. -/
inductive Revision where
  | cpp03 | cpp11 | cpp14 | cpp17 | cpp20 | cpp23 | cpp26 | current
  deriving Repr, DecidableEq, Inhabited

/-- Position of an edition in the chronological order. -/
def Revision.ordinal : Revision → Nat
  | .cpp03 => 0 | .cpp11 => 1 | .cpp14 => 2 | .cpp17 => 3 | .cpp20 => 4
  | .cpp23 => 5 | .cpp26 => 6 | .current => 7

/-- Chronological order of the editions. -/
instance : Ord Revision := ⟨fun a b =>
  if a.ordinal < b.ordinal then .lt else if a.ordinal = b.ordinal then .eq else .gt⟩
instance : LE Revision := ⟨fun a b => compare a b ≠ .gt⟩
instance : LT Revision := ⟨fun a b => compare a b = .lt⟩
instance (a b : Revision) : Decidable (a ≤ b) := inferInstanceAs (Decidable (compare a b ≠ .gt))
instance (a b : Revision) : Decidable (a < b) := inferInstanceAs (Decidable (compare a b = .lt))

namespace Revision

/-- The edition immediately preceding a revision, if any. -/
def prev : Revision → Option Revision
  | .cpp03 => none | .cpp11 => some .cpp03 | .cpp14 => some .cpp11
  | .cpp17 => some .cpp14 | .cpp20 => some .cpp17 | .cpp23 => some .cpp20
  | .cpp26 => some .cpp23 | .current => some .cpp26

/-- Name of an edition as the draft's macros spell it. -/
def name : Revision → String
  | .cpp03 => "C++ 2003" | .cpp11 => "C++ 2011" | .cpp14 => "C++ 2014"
  | .cpp17 => "C++ 2017" | .cpp20 => "C++ 2020" | .cpp23 => "C++ 2023"
  | .cpp26 => "C++ 2026" | .current => "this revision"

theorem prev_lt (r : Revision) : ∀ p ∈ r.prev, p < r := by
  cases r <;> simp [prev, LT.lt] <;> rfl

/-- Every edition precedes this revision. -/
theorem le_current (r : Revision) : r ≤ .current := by cases r <;> decide

/-- The order is reflexive. -/
theorem le_refl (r : Revision) : r ≤ r := by cases r <;> decide

/-- The order is transitive. -/
theorem le_trans {a b c : Revision} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> revert h1 h2 <;> decide

theorem not_le_of_lt {r s : Revision} (h : r < s) : ¬ (s ≤ r) := by
  intro hle
  cases r <;> cases s <;> first | exact absurd hle (by decide) | exact absurd h (by decide)

/-- Every edition other than C++ 2003 has a predecessor; C++ 2003 is the
oldest edition the annex lists differences for. -/
theorem prev_eq_none_iff (r : Revision) : r.prev = none ↔ r = .cpp03 := by
  cases r <;> simp [prev]

end Revision

/-! ## Status of a construct under a revision -/

/-- Status of a program or construct under one revision: whether it is
well-formed, and if so how its behavior is classified ([defns.undefined],
[defns.unspecified], [defns.impl.defined], [defns.erroneous],
[defns.cond.supp]). `absent` is for library entities (headers, functions,
members) that the revision does not define at all. -/
inductive Status where
  /-- Well-formed, defined behavior. -/
  | defined
  /-- Well-formed, unspecified behavior. -/
  | unspecified
  /-- Well-formed, implementation-defined behavior. -/
  | implementationDefined
  /-- Well-formed, conditionally supported. -/
  | conditionallySupported
  /-- Well-formed, erroneous behavior. -/
  | erroneous
  /-- Well-formed, undefined behavior. -/
  | undefined
  /-- Ill-formed (a diagnostic is required). -/
  | illFormed
  /-- Ill-formed, no diagnostic required. -/
  | illFormedNDR
  /-- The library entity is not defined by this revision. -/
  | absent
  deriving Repr, DecidableEq, Inhabited

namespace Status

/-- The translation-time conformance ([intro.compliance]) of a construct
with this status. An entity the standard does not define makes a program
using it not valid C++; whether a diagnostic is issued is up to the
implementation ([zombie.names]), so it is ill-formed, no diagnostic
required. -/
def conformance : Status → Conformance
  | .defined | .unspecified | .implementationDefined | .conditionallySupported
  | .erroneous | .undefined => .wellFormed
  | .illFormed => .illFormed
  | .illFormedNDR | .absent => .illFormedNDR

/-- The behavior class of a well-formed construct; `none` when ill-formed. -/
def behavior : Status → Option BehaviorClass
  | .defined => some .defined
  | .unspecified => some .unspecified
  | .implementationDefined => some .implementationDefined
  | .conditionallySupported => some .conditionallySupported
  | .erroneous => some .erroneous
  | .undefined => some .undefined
  | .illFormed | .illFormedNDR | .absent => none

/-- The construct is well-formed (has a behavior class). -/
def isWellFormed (s : Status) : Bool := s.behavior.isSome

/-- The construct is valid C++ of its revision: well-formed and not relying
on an entity the revision does not define. -/
def isValid (s : Status) : Bool :=
  s.isWellFormed || s.conformance == .wellFormed

@[simp] theorem defined_isWellFormed : Status.defined.isWellFormed = true := rfl
@[simp] theorem illFormed_not_isWellFormed : Status.illFormed.isWellFormed = false := rfl

theorem behavior_none_iff_illFormed {s : Status} (h : s ≠ .absent) :
    s.behavior = none ↔ s.conformance ≠ .wellFormed := by
  cases s <;> simp [behavior, conformance] <;> simp_all

end Status

/-! ## Classification of an entry -/

/-- The kind of change an entry records (the *Change* paragraph). -/
inductive ChangeKind where
  /-- A new feature (keyword, operator, header, overload) is added. -/
  | newFeature
  /-- A feature or library entity is removed. -/
  | removal
  /-- A construct that was valid becomes invalid or restricted. -/
  | restriction
  /-- A construct that was invalid or unsupported becomes valid. -/
  | relaxation
  /-- The same construct has a different meaning in this revision. -/
  | redefinition
  deriving Repr, DecidableEq, Inhabited

/-- Effect of a change on code that was valid in the earlier edition (the
*Effect on original feature* paragraph). -/
inductive EffectKind where
  /-- Valid code becomes ill-formed. -/
  | illFormed
  /-- Valid code becomes ill-formed, no diagnostic required. -/
  | illFormedNDR
  /-- Valid code may fail to compile / may become ill-formed. -/
  | mayBeIllFormed
  /-- Valid code may change behavior or meaning. -/
  | mayChangeMeaning
  /-- Behavior that was defined becomes unspecified. -/
  | nowUnspecified
  /-- Behavior that was defined becomes implementation-defined. -/
  | nowImplementationDefined
  /-- Behavior that was defined becomes undefined. -/
  | nowUndefined
  /-- Behavior that was defined (or undefined by C) becomes erroneous. -/
  | nowErroneous
  /-- The entity is no longer defined; using it may fail to compile. -/
  | removed
  deriving Repr, DecidableEq, Inhabited

/-- Chapters of this document, as Annex D groups entries by them
([diff.cpp26.basic], [diff.cpp26.dcl], …). -/
inductive Chapter where
  | lex | basic | expr | stmt | dcl | class | over | temp | except | cpp
  | library | concepts | utilities | mem | containers | strings | iterators
  | algorithms | io | thread | depr
  deriving Repr, DecidableEq, Inhabited

/-- One `\diffref` or `\nodiffref` entry of Annex D. -/
structure DiffEntry where
  /-- The edition whose valid code is affected: the entry is listed under
  [diff.cppNN] for `since = cppNN`. -/
  since : Revision
  /-- Labels of the affected subclauses (`\diffref{...}`); `[]` for a
  `\nodiffref` entry. -/
  affected : List String
  /-- Kind of change. -/
  change : ChangeKind
  /-- Effect on code valid in `since`. -/
  effect : EffectKind
  /-- Whether the draft gives a code example. -/
  hasExample : Bool
  deriving Repr, DecidableEq

/-- Subclause label of the annex section in which an entry appears, e.g.
`diff.cpp26.basic` for an entry affecting [basic]. -/
def DiffEntry.section (e : DiffEntry) : String :=
  "diff." ++ (match e.since with
    | .cpp03 => "cpp03" | .cpp11 => "cpp11" | .cpp14 => "cpp14" | .cpp17 => "cpp17"
    | .cpp20 => "cpp20" | .cpp23 => "cpp23" | .cpp26 => "cpp26" | .current => "current")

/-- Whether `label` starts with the prefix `p`; defined through `List Char`
so that it reduces by `decide` (`String.startsWith` does not). -/
def hasPrefix (p label : String) : Bool := label.toList.take p.toList.length == p.toList

theorem hasPrefix_append (p s : String) : hasPrefix p (p ++ s) = true := by
  simp [hasPrefix, String.toList_append]

theorem hasPrefix_self (p : String) : hasPrefix p p = true := by
  simp [hasPrefix]

theorem hasPrefix_length {p label : String} (h : label.length < p.length) : hasPrefix p label = false := by
  simp only [hasPrefix]
  simp only [Bool.eq_false_iff]
  intro h'
  have h' : List.take p.toList.length label.toList = p.toList := by simpa using h'
  have hl := congrArg List.length h'
  simp only [List.length_take, String.length_toList] at hl
  have ht : min p.length label.length ≤ label.length := Nat.min_le_right _ _
  omega

/-- The chapter of this document owning a subclause label, for every label
that Annex D names (the sections [diff.cppNN.X] group entries by it). -/
def chapterOf (label : String) : Chapter :=
  if label ∈ ["c.malloc", "allocator.traits.general"] then .mem
  else if label ∈ ["string.conversions", "string.classes", "basic.string"] then .strings
  else if label ∈ ["istream.unformatted", "istream.extractors", "ostream.inserters.character",
      "fs.class.path", "c.files"] then .io
  else if label ∈ ["cmp.concept", "concept.equalitycomparable", "concept.totallyordered"] then .concepts
  else if label ∈ ["format", "format.string.std", "format.formatter.spec", "func.wrap",
      "util.smartptr.shared"] then .utilities
  else if label ∈ ["associative.reqmts", "unord.req", "forward.list", "list", "sequence.reqmts",
      "container.requirements"] then .containers
  else if label = "thread.barrier" then .thread
  else if label = "iterator.traits" then .iterators
  else if label = "algorithms.requirements" then .algorithms
  else if hasPrefix "lex." label || hasPrefix "module." label then .lex
  else if hasPrefix "expr." label then .expr
  else if hasPrefix "stmt." label then .stmt
  else if hasPrefix "dcl." label then .dcl
  else if hasPrefix "class." label then .class
  else if hasPrefix "over." label then .over
  else if hasPrefix "temp." label then .temp
  else if hasPrefix "except." label then .except
  else if hasPrefix "cpp." label then .cpp
  else if hasPrefix "depr." label then .depr
  else if hasPrefix "basic." label || hasPrefix "intro." label then .basic
  else .library

/-! ## Keywords ([lex.key]) by edition -/

/-- Keywords of Table [lex.key] that editions since C++ 2003 added; each
edition's list is the entry of [diff.cppNN.lex] naming it (C++ 11's keywords
predate this annex's lists). -/
def addedKeywords : List (Revision × List String) :=
  [ ⟨.cpp11, ["alignas", "alignof", "char16_t", "char32_t", "constexpr", "decltype", "noexcept",
      "nullptr", "static_assert", "thread_local"]⟩,
    ⟨.cpp20, ["char8_t", "concept", "consteval", "constinit", "co_await", "co_return", "co_yield",
      "requires"]⟩,
    ⟨.cpp26, ["contract_assert"]⟩ ]

/-- The revision that added keyword `k` to Table [lex.key], if any after
C++ 2003. -/
def keywordAddedIn (k : String) : Option Revision :=
  (addedKeywords.find? fun e => e.2.contains k).map (·.1)

/-- The keywords ([lex.key]) of an edition: the C++ 2003 keywords plus those
added up to that edition. -/
def keywordsOf (r : Revision) : List String :=
  CppStd.Lex.keywords.filter fun k =>
    match keywordAddedIn k with
    | none => true
    | some rev => decide (rev ≤ r)

/-- This revision's keywords are exactly Table [lex.key]. -/
theorem keywordsOf_current : keywordsOf .current = CppStd.Lex.keywords := by
  simp only [keywordsOf]
  refine List.filter_eq_self.mpr ?_
  intro k _
  cases h : keywordAddedIn k with
  | none => simp
  | some rev => simp; cases rev <;> decide

/-- `contract_assert`, added in this revision ([diff.cpp23.lex]), is not a
keyword of C++ 2023 and is one of this revision. -/
theorem contract_assert_cpp23 :
    "contract_assert" ∉ keywordsOf .cpp23 ∧ "contract_assert" ∈ keywordsOf .current := by
  decide

/-- `name` can be an identifier in revision `r`: it is not a keyword. -/
def identifierStatus (r : Revision) (name : String) : Status :=
  if (keywordsOf r).contains name then .illFormed else .defined

/-! ## Maximal munch tokenizer ([lex.pptoken]) -/

/-- Longest matching operator first: the first operator in `ops` (which is
sorted by decreasing length) that is nonempty and a prefix of `cs`. -/
def munch (ops : List String) (cs : List Char) : Option (String × List Char) :=
  (ops.find? fun o => 0 < o.length && cs.take o.length == o.toList).map
    fun o => (o, cs.drop o.length)

theorem munch_mem {ops cs o r} (h : munch ops cs = some (o, r)) : o ∈ ops ∧
    0 < o.length ∧ cs.take o.length = o.toList ∧ r = cs.drop o.length := by
  unfold munch at h
  obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some h1
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  cases h2
  exact ⟨List.mem_of_find?_eq_some h1, of_decide_eq_true hp.1, hp.2, rfl⟩

theorem length_dropWhile_le (p : Char → Bool) (l : List Char) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons c rest ih =>
    by_cases h : p c
    · simp only [List.dropWhile, h]; exact Nat.le_succ_of_le ih
    · simp only [List.dropWhile, h]; omega

/-- Operators sorted by decreasing length; selection among equal lengths is
by the given order ([lex.pptoken]: "the next token is the longest sequence of
characters that could constitute a token"). Characters that begin no
operator start a word (identifier, keyword, literal) extending over
`ident` characters. -/
def tokenise (ops : List String) (ident : Char → Bool) (cs : List Char) :
    List String :=
  match _hcs : cs with
  | [] => []
  | c :: rest =>
    if CppStd.Lex.isWhitespace c then tokenise ops ident rest
    else
      match _h : munch ops cs with
      | some (o, rest') => o :: tokenise ops ident rest'
      | none =>
        String.ofList (c :: rest.takeWhile ident) ::
          tokenise ops ident (rest.dropWhile ident)
termination_by cs.length
decreasing_by
  · simp
  · obtain ⟨_, hlen, htake, hdrop⟩ := munch_mem _h
    subst hdrop
    have _h1 : o.length ≤ cs.length := by
      have := List.length_take (i := o.length) (l := cs)
      rw [htake, String.length_toList] at this
      omega
    have _hb : 1 ≤ o.length := hlen
    rw [_hcs]
    simp only [List.length_drop, List.length_cons]; omega
  · have := length_dropWhile_le ident rest
    simp only [List.length_cons]; omega

/-! ## A miniature overload resolution ([over.match]) -/

/-- Rank of an implicit conversion sequence ([over.ics.rank]): an exact match
beats a promotion beats a conversion; `none` means no conversion. -/
inductive ConvRank where
  | exact | promotion | conversion | none
  deriving Repr, DecidableEq, Inhabited

/-- Partial order of conversion ranks. -/
def ConvRank.le : ConvRank → ConvRank → Bool
  | .exact, _ => true
  | .promotion, .promotion | .promotion, .conversion => true
  | .conversion, .conversion => true
  | .none, .none => true
  | _, _ => false

/-- Strictly better. -/
def ConvRank.lt (a b : ConvRank) : Bool := a.le b && a ≠ b

/-- A candidate function: its name and, for each argument, the rank of the
conversion of that argument to the corresponding parameter (`none` if the
argument cannot be converted). -/
structure Candidate where
  name : String
  /-- One entry per argument of the call. -/
  ranks : List ConvRank
  deriving Repr, DecidableEq

/-- A candidate is viable iff every argument converts. -/
def Candidate.viable (c : Candidate) : Bool := c.ranks.all (· ≠ .none)

/-- `c` is at least as good as `d`: no argument converts worse. -/
def Candidate.atLeastAsGood (c d : Candidate) : Bool :=
  c.ranks.zip d.ranks |>.all fun (a, b) => a.le b

/-- `c` is better than `d`: at least as good for every argument and better
for one ([over.match.best]). -/
def Candidate.better (c d : Candidate) : Bool :=
  c.atLeastAsGood d && (c.ranks.zip d.ranks).any fun (a, b) => a.lt b

/-- Outcome of overload resolution. -/
inductive Resolution where
  /-- The unique best candidate was selected. -/
  | selected (name : String)
  /-- No viable candidate. -/
  | noViable
  /-- More than one best candidate. -/
  | ambiguous
  deriving Repr, DecidableEq

/-- The outcome for the list of candidates beaten by no viable candidate. -/
def resolveBest : List Candidate → Resolution
  | [] => .noViable
  | [c] => .selected c.name
  | _ => .ambiguous

/-- Overload resolution among equally ranked (e.g. all non-template)
candidates: the unique viable candidate that is beaten by no other viable
candidate, if any. -/
def resolve (cands : List Candidate) : Resolution :=
  let viable := cands.filter (·.viable)
  resolveBest (viable.filter fun c => viable.all fun d => !d.better c)

theorem resolveBest_eq_noViable_iff {l : List Candidate} :
    resolveBest l = .noViable ↔ l = [] := by
  cases l with
  | nil => simp [resolveBest]
  | cons c rest =>
    cases rest with
    | nil => simp [resolveBest]
    | cons d rest => simp [resolveBest]

theorem resolveBest_eq_selected_iff {l : List Candidate} {n : String} :
    resolveBest l = .selected n ↔ ∃ c, l = [c] ∧ c.name = n := by
  cases l with
  | nil => simp [resolveBest]
  | cons c rest =>
    cases rest with
    | nil =>
      simp only [resolveBest, Resolution.selected.injEq]
      constructor
      · intro h; exact ⟨c, rfl, h⟩
      · rintro ⟨c', hc, hn⟩
        injection hc with hc; subst hc; exact hn
    | cons d rest => simp [resolveBest]

theorem resolve_empty : resolve [] = .noViable := by simp [resolve, resolveBest]

theorem resolve_selected_viable (cands : List Candidate) (n : String)
    (h : resolve cands = .selected n) : ∃ c ∈ cands, c.name = n ∧ c.viable := by
  simp only [resolve] at h
  obtain ⟨c, hc, hname⟩ := (resolveBest_eq_selected_iff).mp h
  have hmem : c ∈ (cands.filter (·.viable)).filter
      (fun c => (cands.filter (·.viable)).all fun d => !d.better c) := by
    rw [hc]; simp
  exact ⟨c, List.mem_filter.mp (List.mem_filter.mp hmem |>.1) |>.1, hname,
    List.mem_filter.mp (List.mem_filter.mp hmem |>.1) |>.2⟩

end CppStd.Compatibility.Part01
