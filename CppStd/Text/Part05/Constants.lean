import CppStd.Core
/-!
# [re.const], [re.badexp]: regular expression constants and `regex_error`

Bitmask types ([bitmask.types]) and enumerated types ([enumerated.types]) are
owned by the library introduction; the minimal model needed here is defined
locally.
-/

namespace CppStd.Text.Part05

/-! ## Local model of [bitmask.types] -/

/-- [bitmask.types]/2-4 (owned by the library introduction): an
implementation-defined bitmask type over the element names `E`. The
implementation chooses a distinct bit for each element; values of the type
are modelled by the natural number whose binary digits are the bits. -/
structure BitmaskImpl (E : Type) where
  /-- Bit position of each bitmask element (unspecified by the draft). -/
  bit : E → Nat
  /-- [bitmask.types]/3: the elements are distinct (so pairwise disjoint). -/
  inj : ∀ a b, bit a = bit b → a = b

namespace BitmaskImpl
variable {E : Type} (I : BitmaskImpl E)

/-- [bitmask.types]/3: the value of the bitmask element `e`. -/
def elem (e : E) : Nat := 2 ^ I.bit e

/-- [bitmask.types]/4: "to test whether the value `Y` is set in the object
`X` is to evaluate `X & Y` as nonzero". -/
def test (m : Nat) (e : E) : Bool := m.testBit (I.bit e)

/-- [bitmask.types]/4: "to set a value `Y` in an object `X` is to evaluate
`X |= Y`". -/
def set (m : Nat) (e : E) : Nat := m ||| I.elem e

/-- [bitmask.types]/4: "to clear a value `Y` in an object `X` is to evaluate
`X &= ~Y`". -/
def clear (m : Nat) (e : E) : Nat := m ^^^ (m &&& I.elem e)

/-- The bitmask with exactly the listed elements set. -/
def ofList (es : List E) : Nat := es.foldr (fun e m => I.set m e) 0

/-- [bitmask.types]/3: every element is a nonzero value. -/
theorem elem_ne_zero (e : E) : I.elem e ≠ 0 :=
  Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))

/-- [bitmask.types]/4: the empty bitmask has no element set. -/
theorem test_zero (e : E) : I.test 0 e = false := by simp [test]

/-- [bitmask.types]/4: after setting `e`, `e` is set. -/
theorem test_set_self (m : Nat) (e : E) : I.test (I.set m e) e = true := by
  simp [test, set, elem, Nat.testBit_or, Nat.testBit_two_pow_self]

/-- [bitmask.types]/3: distinct elements do not interfere: setting `a` does
not change whether `e ≠ a` is set. -/
theorem test_set_of_ne (m : Nat) {a e : E} (h : a ≠ e) :
    I.test (I.set m a) e = I.test m e := by
  have hb : I.bit a ≠ I.bit e := fun hh => h (I.inj _ _ hh)
  simp [test, set, elem, Nat.testBit_or, hb]

/-- [bitmask.types]/4: after clearing `e`, `e` is not set. -/
theorem test_clear_self (m : Nat) (e : E) : I.test (I.clear m e) e = false := by
  simp [test, clear, elem, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_self]

/-- [bitmask.types]/3: distinct elements are disjoint (`a & b == 0`). -/
theorem elem_disjoint {a b : E} (h : a ≠ b) : I.elem a &&& I.elem b = 0 := by
  have hb : I.bit a ≠ I.bit b := fun hh => h (I.inj _ _ hh)
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [elem, Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases h1 : I.bit a = i
  · have : I.bit b ≠ i := fun h2 => hb (h1.trans h2.symm)
    simp [this]
  · simp [h1]

/-- An element is set in `ofList es` exactly when it is listed. -/
theorem test_ofList [DecidableEq E] (es : List E) (e : E) :
    I.test (I.ofList es) e = decide (e ∈ es) := by
  induction es with
  | nil => simp [ofList, test]
  | cons a as ih =>
    have : I.ofList (a :: as) = I.set (I.ofList as) a := rfl
    rw [this]
    by_cases h : a = e
    · subst h; simp [test_set_self]
    · rw [test_set_of_ne I _ h, ih]
      have : ¬ e = a := fun hh => h hh.symm
      simp [this]

end BitmaskImpl

/-! ## [re.synopt] -/

/-- [re.synopt] synopsis: the bitmask elements of
`regex_constants::syntax_option_type`. -/
inductive SyntaxOption where
  | icase | nosubs | optimize | collate
  | ECMAScript | basic | extended | awk | grep | egrep
  | multiline
  deriving Repr, DecidableEq, Inhabited

/-- [re.synopt] synopsis: all eleven constants, in declaration order. -/
def SyntaxOption.all : List SyntaxOption :=
  [.icase, .nosubs, .optimize, .collate, .ECMAScript, .basic, .extended, .awk, .grep,
   .egrep, .multiline]

/-- [re.synopt]/1: the six regular expression grammars. -/
inductive RegexGrammar where
  | ECMAScript | basic | extended | awk | grep | egrep
  deriving Repr, DecidableEq, Inhabited

/-- [re.synopt]/1: "the grammar elements `ECMAScript`, `basic`, `extended`,
`awk`, `grep`, `egrep`". -/
def SyntaxOption.grammar? : SyntaxOption → Option RegexGrammar
  | .ECMAScript => some .ECMAScript
  | .basic => some .basic
  | .extended => some .extended
  | .awk => some .awk
  | .grep => some .grep
  | .egrep => some .egrep
  | _ => none

/-- [re.const.general]/1, [re.synopt]/1: `syntax_option_type` is an
implementation-defined bitmask type; this is the implementation's choice. -/
abbrev SyntaxOptionImpl := BitmaskImpl SyntaxOption

/-- [re.synopt] synopsis: values of `syntax_option_type` (`T1`). -/
abbrev SyntaxOptionType := Nat

/-- [re.synopt]/1: the grammar elements set in `f`. -/
def grammarsSet (I : SyntaxOptionImpl) (f : SyntaxOptionType) : List RegexGrammar :=
  SyntaxOption.all.filterMap fun o => if I.test f o then o.grammar? else none

/-- [re.synopt]/1: "A valid value of type `syntax_option_type` shall have at
most one of the grammar elements ... set." -/
def SyntaxOptionType.Valid (I : SyntaxOptionImpl) (f : SyntaxOptionType) : Prop :=
  (grammarsSet I f).length ≤ 1

/-- [re.synopt]/1: validity of a `syntax_option_type` value is decidable. -/
instance (I : SyntaxOptionImpl) (f : SyntaxOptionType) : Decidable (SyntaxOptionType.Valid I f) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- [re.synopt]/1: the grammar selected by `f`: "If no grammar element is
set, the default grammar is `ECMAScript`." -/
def effectiveGrammar (I : SyntaxOptionImpl) (f : SyntaxOptionType) : RegexGrammar :=
  (grammarsSet I f).head?.getD .ECMAScript

/-- Table [re.synopt]: the external specification that defines a grammar
(these standards are delegated to, not reproduced). -/
inductive GrammarSource where
  /-- ECMA-262 regular expressions (`clause`), as modified in the named
  subclause of this document. -/
  | ecma262 (clause : String) (modifiedIn : String)
  /-- POSIX, Base Definitions and Headers, the given section. -/
  | posixBaseDefinitions (clause : String)
  /-- The grammar used by a POSIX utility, optionally given an option. -/
  | posixUtility (utility : String) (option : Option String)
  deriving Repr, DecidableEq

/-- Table [re.synopt], rows `ECMAScript` … `egrep`: where each grammar is
specified. -/
def RegexGrammar.source : RegexGrammar → GrammarSource
  | .ECMAScript => .ecma262 "15.10" "re.grammar"
  | .basic => .posixBaseDefinitions "9.3"
  | .extended => .posixBaseDefinitions "9.4"
  | .awk => .posixUtility "awk" none
  | .grep => .posixUtility "grep" none
  | .egrep => .posixUtility "grep" (some "-E")

/-- Table [re.synopt]: the effect of setting one element. -/
inductive SyntaxEffect where
  /-- Matching "shall be performed without regard to case". -/
  | caseInsensitiveMatching
  /-- "no sub-expressions shall be considered to be marked", so no
  sub-expression matches are stored in the `match_results`. -/
  | noMarkedSubexpressions
  /-- The engine "should pay more attention to the speed with which regular
  expressions are matched"; "no detectable effect on the program output". -/
  | preferMatchingSpeed
  /-- "character ranges of the form `[a-b]` shall be locale sensitive". -/
  | localeSensitiveRanges
  /-- The grammar recognized by the engine. -/
  | selectsGrammar (g : RegexGrammar)
  /-- `^` matches the beginning of a line and `$` the end of a line, "if the
  ECMAScript engine is selected". -/
  | lineAnchors (onlyFor : RegexGrammar)
  deriving Repr, DecidableEq

/-- Table [re.synopt]: `syntax_option_type` effects, one row per element. -/
def synoptTable : List (SyntaxOption × SyntaxEffect) :=
  [(.icase, .caseInsensitiveMatching),
   (.nosubs, .noMarkedSubexpressions),
   (.optimize, .preferMatchingSpeed),
   (.collate, .localeSensitiveRanges),
   (.ECMAScript, .selectsGrammar .ECMAScript),
   (.basic, .selectsGrammar .basic),
   (.extended, .selectsGrammar .extended),
   (.awk, .selectsGrammar .awk),
   (.grep, .selectsGrammar .grep),
   (.egrep, .selectsGrammar .egrep),
   (.multiline, .lineAnchors .ECMAScript)]

/-- Table [re.synopt] has exactly one row per element, in synopsis order. -/
theorem synoptTable_keys : synoptTable.map (·.1) = SyntaxOption.all := by decide

/-- Table [re.synopt]: each grammar element's row selects that grammar. -/
theorem synoptTable_grammar (o : SyntaxOption) (g : RegexGrammar) :
    o.grammar? = some g → (o, SyntaxEffect.selectsGrammar g) ∈ synoptTable := by
  cases o <;> cases g <;> decide

/-- [re.synopt]/1 and Table [re.synopt]: the observable configuration that a
flags value denotes for the regular expression engine. -/
structure SyntaxConfig where
  /-- `icase`: match without regard to case. -/
  icase : Bool
  /-- `nosubs`: no sub-expression is considered marked. -/
  nosubs : Bool
  /-- `optimize`: a quality hint with no detectable effect on output. -/
  optimize : Bool
  /-- `collate`: `[a-b]` ranges are locale sensitive. -/
  collate : Bool
  /-- The selected grammar (default `ECMAScript`). -/
  grammar : RegexGrammar
  /-- `^`/`$` match at line boundaries: `multiline` set and the ECMAScript
  engine selected. -/
  lineAnchors : Bool
  deriving Repr, DecidableEq

/-- Table [re.synopt]: interpretation of a flags value. -/
def syntaxConfig (I : SyntaxOptionImpl) (f : SyntaxOptionType) : SyntaxConfig where
  icase := I.test f .icase
  nosubs := I.test f .nosubs
  optimize := I.test f .optimize
  collate := I.test f .collate
  grammar := effectiveGrammar I f
  lineAnchors := I.test f .multiline && effectiveGrammar I f == .ECMAScript

/-- Table [re.synopt], `optimize`: "it has no detectable effect on the
program output" — two configurations are observably equivalent when they
differ at most in `optimize`. -/
def SyntaxConfig.ObservablyEq (a b : SyntaxConfig) : Prop :=
  { a with optimize := false } = { b with optimize := false }

/-- A sample implementation: bit `i` for the `i`-th constant. -/
def SyntaxOption.index : SyntaxOption → Nat
  | .icase => 0 | .nosubs => 1 | .optimize => 2 | .collate => 3 | .ECMAScript => 4
  | .basic => 5 | .extended => 6 | .awk => 7 | .grep => 8 | .egrep => 9 | .multiline => 10

/-- A sample `syntax_option_type` implementation, used for the checks. -/
def sampleSyntaxImpl : SyntaxOptionImpl where
  bit := SyntaxOption.index
  inj := by intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- [re.synopt]/1: with no grammar element set the grammar is ECMAScript,
whatever the implementation's bit assignment. -/
theorem effectiveGrammar_zero (I : SyntaxOptionImpl) : effectiveGrammar I 0 = .ECMAScript := by
  simp [effectiveGrammar, grammarsSet, SyntaxOption.all, BitmaskImpl.test_zero]

/-- [re.synopt]/1: the empty value is valid. -/
theorem valid_zero (I : SyntaxOptionImpl) : SyntaxOptionType.Valid I 0 := by
  simp [SyntaxOptionType.Valid, grammarsSet, SyntaxOption.all, BitmaskImpl.test_zero]

section
open SyntaxOption
/-- Abbreviation used by the checks below; not a draft entity. -/
private abbrev S := sampleSyntaxImpl
#guard effectiveGrammar S (S.ofList [icase]) == .ECMAScript
#guard effectiveGrammar S (S.ofList [icase, awk]) == .awk
#guard decide (SyntaxOptionType.Valid S (S.ofList [icase, nosubs, grep]))
#guard !decide (SyntaxOptionType.Valid S (S.ofList [basic, extended]))
#guard (syntaxConfig S (S.ofList [multiline])).lineAnchors
#guard !(syntaxConfig S (S.ofList [multiline, extended])).lineAnchors
#guard (syntaxConfig S (S.ofList [collate, icase])).collate
end

/-! ## [re.matchflag] -/

/-- [re.matchflag]/1: the bitmask elements of `match_flag_type` (all its
constants except `match_default` and `format_default`). -/
inductive MatchFlag where
  | match_not_bol | match_not_eol | match_not_bow | match_not_eow
  | match_any | match_not_null | match_continuous | match_prev_avail
  | format_sed | format_no_copy | format_first_only
  deriving Repr, DecidableEq, Inhabited

/-- [re.matchflag] synopsis: all thirteen constants of `match_flag_type`. -/
inductive MatchConstant where
  | match_default
  | element (e : MatchFlag)
  | format_default
  deriving Repr, DecidableEq, Inhabited

/-- [re.const.general]/1, [re.matchflag]/1: `match_flag_type` is an
implementation-defined bitmask type. -/
abbrev MatchFlagImpl := BitmaskImpl MatchFlag

/-- [re.matchflag] synopsis: values of `match_flag_type` (`T2`). -/
abbrev MatchFlagType := Nat

/-- [re.matchflag] synopsis and /1: the value of each constant;
`match_default` and `format_default` are `{}`, "empty bitmasks". -/
def MatchConstant.value (I : MatchFlagImpl) : MatchConstant → MatchFlagType
  | .match_default => 0
  | .format_default => 0
  | .element e => I.elem e

/-- [re.matchflag]/1: `match_default` and `format_default` have no element
set. -/
theorem MatchConstant.default_empty (I : MatchFlagImpl) (e : MatchFlag) :
    I.test (MatchConstant.match_default.value I) e = false ∧
    I.test (MatchConstant.format_default.value I) e = false :=
  ⟨I.test_zero e, I.test_zero e⟩

/-- [re.matchflag]/1: every other constant is a (nonzero) bitmask element. -/
theorem MatchConstant.element_ne_zero (I : MatchFlagImpl) (e : MatchFlag) :
    (MatchConstant.element e).value I ≠ 0 := I.elem_ne_zero e

/-- Table [re.matchflag]: the replacement-string rules in force. -/
inductive FormatRules where
  /-- ECMA-262 15.5.4.11 `String.prototype.replace` (`format_default`). -/
  | ecmaScript
  /-- The `sed` utility in POSIX (`format_sed`). -/
  | sed
  deriving Repr, DecidableEq, Inhabited

/-- Table [re.matchflag]: the zero-width assertions affected by flags. -/
inductive Assertion where
  /-- `^` -/
  | caret
  /-- `$` -/
  | dollar
  /-- `\b` -/
  | wordBoundary
  deriving Repr, DecidableEq

/-- Table [re.matchflag]: the two ends of the sequence `[first, last)`. -/
inductive SeqEnd where
  /-- The empty sub-sequence `[first, first)`. -/
  | first
  /-- The empty sub-sequence `[last, last)`. -/
  | last
  deriving Repr, DecidableEq

/-- Table [re.matchflag]: the effect of one constant. -/
inductive MatchFlagEffect where
  /-- The assertion "shall not match" the empty sub-sequence at that end. -/
  | assertionFailsAt (a : Assertion) (e : SeqEnd)
  /-- "If more than one match is possible then any match is acceptable." -/
  | anyMatchAcceptable
  /-- "The expression shall not match an empty sequence." -/
  | rejectEmptyMatch
  /-- "shall only match a sub-sequence that begins at `first`". -/
  | mustBeginAtFirst
  /-- "`--first` is a valid iterator position"; the listed flags "shall be
  ignored". -/
  | previousPositionValid (ignored : List MatchFlag)
  /-- Replacement rules; whether all non-overlapping occurrences are
  replaced; whether unmatched input is copied. -/
  | formatting (rules : FormatRules) (replaceAll copyUnmatched : Bool)
  /-- Use the given replacement rules. -/
  | replacementRules (rules : FormatRules)
  /-- Unmatched sections "shall not be copied to the output". -/
  | dropUnmatched
  /-- "only the first occurrence ... shall be replaced". -/
  | replaceFirstOnly
  deriving Repr, DecidableEq

/-- Table [re.matchflag]: `match_flag_type` effects, one row per constant
other than `match_default`. -/
def matchflagTable : List (MatchConstant × MatchFlagEffect) :=
  [(.element .match_not_bol, .assertionFailsAt .caret .first),
   (.element .match_not_eol, .assertionFailsAt .dollar .last),
   (.element .match_not_bow, .assertionFailsAt .wordBoundary .first),
   (.element .match_not_eow, .assertionFailsAt .wordBoundary .last),
   (.element .match_any, .anyMatchAcceptable),
   (.element .match_not_null, .rejectEmptyMatch),
   (.element .match_continuous, .mustBeginAtFirst),
   (.element .match_prev_avail, .previousPositionValid [.match_not_bol, .match_not_bow]),
   (.format_default, .formatting .ecmaScript true true),
   (.element .format_sed, .replacementRules .sed),
   (.element .format_no_copy, .dropUnmatched),
   (.element .format_first_only, .replaceFirstOnly)]

/-- Table [re.matchflag] has twelve rows with distinct constants. -/
theorem matchflagTable_keys_nodup :
    matchflagTable.length = 12 ∧ (matchflagTable.map (·.1)).Nodup := by decide

/-- [re.matchflag]/1: the modifications to matching and formatting that a
flags value denotes ("modified according to the effects listed in Table
[re.matchflag] for any bitmask elements set"). -/
structure MatchConfig where
  notBol : Bool
  notEol : Bool
  notBow : Bool
  notEow : Bool
  any : Bool
  notNull : Bool
  continuous : Bool
  prevAvail : Bool
  formatSed : Bool
  noCopy : Bool
  firstOnly : Bool
  deriving Repr, DecidableEq

/-- [re.matchflag]/1: decode a flags value. -/
def matchConfig (I : MatchFlagImpl) (f : MatchFlagType) : MatchConfig where
  notBol := I.test f .match_not_bol
  notEol := I.test f .match_not_eol
  notBow := I.test f .match_not_bow
  notEow := I.test f .match_not_eow
  any := I.test f .match_any
  notNull := I.test f .match_not_null
  continuous := I.test f .match_continuous
  prevAvail := I.test f .match_prev_avail
  formatSed := I.test f .format_sed
  noCopy := I.test f .format_no_copy
  firstOnly := I.test f .format_first_only

namespace MatchConfig

/-- Table [re.matchflag], `match_prev_avail`: "When this flag is set the
flags `match_not_bol` and `match_not_bow` shall be ignored". -/
def effective (c : MatchConfig) : MatchConfig :=
  if c.prevAvail then { c with notBol := false, notBow := false } else c

/-- Table [re.matchflag], rows `match_not_bol`, `match_not_eol`,
`match_not_bow`, `match_not_eow`: whether flags forbid assertion `a` from
matching the empty sub-sequence at position `pos` of a sequence
`[first, last)` of length `n` (`pos = 0` is `[first, first)`, `pos = n` is
`[last, last)`). Where this is `false` the grammar decides. -/
def forbids (c : MatchConfig) (n : Nat) (a : Assertion) (pos : Nat) : Bool :=
  match a with
  | .caret => pos == 0 && c.effective.notBol
  | .dollar => pos == n && c.notEol
  | .wordBoundary => (pos == 0 && c.effective.notBow) || (pos == n && c.notEow)

/-- Table [re.matchflag], rows `match_not_null` and `match_continuous`:
whether a candidate match `[start, stop)` (offsets from `first`) is
permitted. -/
def permits (c : MatchConfig) (start stop : Nat) : Bool :=
  (!c.notNull || start != stop) && (!c.continuous || start == 0)

/-- Table [re.matchflag], row `match_any`: which result `r` may be reported
when `possible` is the set of possible matches and `preferred` is the one
the grammar's rules select. -/
def Selects {M : Type} (c : MatchConfig) (possible : M → Prop) (preferred : M) (r : M) : Prop :=
  if c.any then possible r else r = preferred

/-- Table [re.matchflag], rows `format_default` and `format_sed`. -/
def formatRules (c : MatchConfig) : FormatRules :=
  if c.formatSed then .sed else .ecmaScript

/-- Table [re.matchflag], rows `format_default`, `format_no_copy`,
`format_first_only`: the output of a search-and-replace over `input`, given
the located non-overlapping matches in order as `(start, stop, replacement)`
with the replacement already constructed by `formatRules`. Unmatched
sections are copied unless `format_no_copy`; all occurrences are replaced
unless `format_first_only`, in which case the rest of the input counts as
unmatched. -/
def searchReplace {α : Type} (c : MatchConfig) (input : List α) :
    Nat → List (Nat × Nat × List α) → List α
  | pos, [] => if c.noCopy then [] else input.drop pos
  | pos, (s, e, r) :: rest =>
    (if c.noCopy then [] else (input.drop pos).take (s - pos)) ++ r ++
      (if c.firstOnly then (if c.noCopy then [] else input.drop e)
       else searchReplace c input e rest)

/-- Table [re.matchflag], `match_prev_avail`: `match_not_bol` is ignored. -/
theorem forbids_caret_prevAvail (c : MatchConfig) (h : c.prevAvail = true) (n pos : Nat) :
    c.forbids n .caret pos = false := by
  simp [forbids, effective, h]

/-- Table [re.matchflag], `match_not_bol`: `^` shall not match
`[first, first)` (when `match_prev_avail` is not set). -/
theorem forbids_caret_first (c : MatchConfig) (h : c.notBol = true) (hp : c.prevAvail = false)
    (n : Nat) : c.forbids n .caret 0 = true := by
  simp [forbids, effective, h, hp]

/-- Table [re.matchflag], `match_not_null`: empty matches are rejected. -/
theorem permits_notNull (c : MatchConfig) (h : c.notNull = true) (p : Nat) :
    c.permits p p = false := by
  simp [permits, h]

/-- Table [re.matchflag], `match_continuous`: only matches beginning at
`first` are permitted. -/
theorem permits_continuous (c : MatchConfig) (h : c.continuous = true) (s e : Nat)
    (hp : c.permits s e = true) : s = 0 := by
  simp [permits, h] at hp
  exact hp.2

/-- [re.matchflag]/1: with no element set, flags forbid nothing. -/
theorem default_forbids (I : MatchFlagImpl) (n : Nat) (a : Assertion) (pos : Nat) :
    (matchConfig I 0).forbids n a pos = false := by
  cases a <;> simp [forbids, effective, matchConfig, BitmaskImpl.test_zero]

/-- [re.matchflag]/1: with no element set, every candidate is permitted. -/
theorem default_permits (I : MatchFlagImpl) (s e : Nat) :
    (matchConfig I 0).permits s e = true := by
  simp [permits, matchConfig, BitmaskImpl.test_zero]

end MatchConfig

/-- A sample `match_flag_type` implementation, used for the checks. -/
def sampleMatchImpl : MatchFlagImpl where
  bit
    | .match_not_bol => 0 | .match_not_eol => 1 | .match_not_bow => 2 | .match_not_eow => 3
    | .match_any => 4 | .match_not_null => 5 | .match_continuous => 6 | .match_prev_avail => 7
    | .format_sed => 8 | .format_no_copy => 9 | .format_first_only => 10
  inj := by intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

section
/-- Abbreviation used by the checks below; not a draft entity. -/
private abbrev M := sampleMatchImpl
/-- Abbreviation used by the checks below; not a draft entity. -/
private def cfg (es : List MatchFlag) := matchConfig M (M.ofList es)
/-- Abbreviation used by the checks below; not a draft entity. -/
private def rep (es : List MatchFlag) : String :=
  String.ofList ((cfg es).searchReplace "one two one".toList 0
    [(0, 3, "1".toList), (8, 11, "1".toList)])
#guard rep [] == "1 two 1"
#guard rep [.format_first_only] == "1 two one"
#guard rep [.format_no_copy] == "11"
#guard rep [.format_no_copy, .format_first_only] == "1"
#guard (cfg [.format_sed]).formatRules == .sed
#guard (cfg []).formatRules == .ecmaScript
#guard (cfg [.match_not_bol]).forbids 5 .caret 0
#guard !(cfg [.match_not_bol]).forbids 5 .caret 1
#guard !(cfg [.match_not_bol, .match_prev_avail]).forbids 5 .caret 0
#guard (cfg [.match_not_eol]).forbids 5 .dollar 5
#guard (cfg [.match_not_eow]).forbids 5 .wordBoundary 5
#guard !(cfg [.match_not_bow, .match_prev_avail]).forbids 5 .wordBoundary 0
#guard !(cfg [.match_continuous]).permits 1 2
end

/-! ## [re.err] -/

/-- [re.err] synopsis: the constants of `regex_constants::error_type`. -/
inductive ErrorType where
  | error_collate | error_ctype | error_escape | error_backref | error_brack
  | error_paren | error_brace | error_badbrace | error_range | error_space
  | error_badrepeat | error_complexity | error_stack
  deriving Repr, DecidableEq, Inhabited

/-- [re.err] synopsis: all thirteen constants, in declaration order. -/
def ErrorType.all : List ErrorType :=
  [.error_collate, .error_ctype, .error_escape, .error_backref, .error_brack, .error_paren,
   .error_brace, .error_badbrace, .error_range, .error_space, .error_badrepeat,
   .error_complexity, .error_stack]

/-- [re.const.general]/1, [re.err]/1: `error_type` is an
implementation-defined enumerated type ([enumerated.types]): the
implementation chooses the underlying values, which are distinct. -/
structure ErrorTypeImpl where
  /-- The (unspecified) value of each constant. -/
  value : ErrorType → Int
  /-- [enumerated.types]: the enumerated constants have distinct values. -/
  inj : ∀ a b, value a = value b → a = b

/-- Table [re.err]: paired delimiters whose mismatch is reported. -/
inductive Delimiter where
  /-- `[` and `]` -/
  | bracket
  /-- `(` and `)` -/
  | paren
  /-- `{` and `}` -/
  | brace
  deriving Repr, DecidableEq

/-- Table [re.err]: the operation during which insufficient resources are
detected. -/
inductive RegexOperation where
  /-- Converting the expression into a finite state machine. -/
  | construction
  /-- Determining whether the expression matches a character sequence. -/
  | matching
  deriving Repr, DecidableEq

/-- Table [re.err]: the error conditions that `error_type` values
represent. -/
inductive ErrorCondition where
  /-- "an invalid collating element name" -/
  | invalidCollatingElementName
  /-- "an invalid character class name" -/
  | invalidCharacterClassName
  /-- "an invalid escaped character, or a trailing escape" -/
  | invalidOrTrailingEscape
  /-- "an invalid back reference" -/
  | invalidBackReference
  /-- "mismatched" delimiters of the given kind -/
  | mismatched (d : Delimiter)
  /-- "an invalid range in a `{}` expression" -/
  | invalidBraceRange
  /-- "an invalid character range, such as `[b-a]` in most encodings" -/
  | invalidCharacterRange
  /-- "insufficient memory" for the given operation -/
  | insufficientMemory (op : RegexOperation)
  /-- "One of `*?+{` is not preceded by a valid regular expression." -/
  | repeatWithoutOperand (operators : List Char)
  /-- "The complexity of an attempted match ... exceeds a pre-set level." -/
  | complexityExceeded
  deriving Repr, DecidableEq

/-- Table [re.err]: `error_type` values in the C locale. -/
def ErrorType.condition : ErrorType → ErrorCondition
  | .error_collate => .invalidCollatingElementName
  | .error_ctype => .invalidCharacterClassName
  | .error_escape => .invalidOrTrailingEscape
  | .error_backref => .invalidBackReference
  | .error_brack => .mismatched .bracket
  | .error_paren => .mismatched .paren
  | .error_brace => .mismatched .brace
  | .error_badbrace => .invalidBraceRange
  | .error_range => .invalidCharacterRange
  | .error_space => .insufficientMemory .construction
  | .error_badrepeat => .repeatWithoutOperand ['*', '?', '+', '{']
  | .error_complexity => .complexityExceeded
  | .error_stack => .insufficientMemory .matching

/-- Table [re.err] as rows. -/
def errTable : List (ErrorType × ErrorCondition) := ErrorType.all.map fun e => (e, e.condition)

/-- Table [re.err]: thirteen rows, and distinct values represent distinct
conditions. -/
theorem errTable_injective :
    errTable.length = 13 ∧ (errTable.map (·.2)).Nodup := by decide

/-- Table [re.err]: whether the condition is a defect of the expression
itself (as opposed to a resource limit met while constructing or
matching). -/
def ErrorType.isExpressionError (e : ErrorType) : Bool :=
  match e.condition with
  | .insufficientMemory _ | .complexityExceeded => false
  | _ => true

#guard ErrorType.all.filter (!·.isExpressionError) == [.error_space, .error_complexity, .error_stack]

/-! ## [re.badexp] -/

/-- [re.badexp]/1: `regex_error`, "the type of objects thrown as exceptions
to report errors from the regular expression library". The `runtime_error`
base contributes the `what()` message, whose content is unspecified. -/
structure RegexError where
  /-- The stored error code. -/
  ecode : ErrorType
  /-- `runtime_error::what()` ([runtime.error]); unspecified here. -/
  what : String := ""
  deriving Repr, DecidableEq

/-- [re.badexp]/2: `explicit regex_error(error_type ecode)`; the message is
the implementation's choice. -/
def RegexError.ctor (ecode : ErrorType) (what : String := "") : RegexError := ⟨ecode, what⟩

/-- [re.badexp]/3: `code()` returns "the error code that was passed to the
constructor". -/
def RegexError.code (e : RegexError) : ErrorType := e.ecode

/-- [re.badexp]/2: *Postconditions*: `ecode == code()`. -/
theorem RegexError.code_ctor (ecode : ErrorType) (what : String) :
    (RegexError.ctor ecode what).code = ecode := rfl

/-- [re.badexp]/1, [re.regex.general]/3: the result of a library operation
that reports errors by throwing `regex_error`. -/
abbrev Throwing (α : Type) := Except RegexError α

/-- [structure.specifications] (library introduction): violating a
*Preconditions* element is undefined behavior. -/
def preconditionViolation : BehaviorClass := .undefined

/-- [structure.specifications]: the behavior class of a call whose
*Preconditions* are `pre`. -/
def callBehavior (pre : Bool) : BehaviorClass := if pre then .defined else preconditionViolation

/-- *Complexity* elements used in this unit. -/
inductive ComplexityBound where
  /-- "Constant time." -/
  | constantTime
  deriving Repr, DecidableEq

end CppStd.Text.Part05
