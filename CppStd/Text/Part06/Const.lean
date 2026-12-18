import CppStd.Core

/-!
# Regular expression constants

Minimal local definitions of the bitmask types of [re.const] (owned by
[re.synopt], [re.matchflag], [re.err]) that the algorithms of [re.alg] are
specified in terms of. They are parameters of this unit; here they are
modeled as records of bits with the usual bitwise operations, so that the
draft's `flags & x` and `flags | x` have a precise meaning.
-/

namespace CppStd.Text.Part06

/-! ## [re.synopt] `syntax_option_type` -/

/-- The regular expression grammars a `basic_regex` can be constructed with
([re.synopt] Table [re.synopt]). -/
inductive RegexGrammar where
  /-- ECMAScript regular expression grammar as modified by [re.grammar]. -/
  | ecmascript
  /-- POSIX basic regular expressions. -/
  | basic
  /-- POSIX extended regular expressions. -/
  | extended
  /-- POSIX awk regular expressions. -/
  | awk
  /-- POSIX grep regular expressions. -/
  | grep
  /-- POSIX egrep regular expressions. -/
  | egrep
  deriving Repr, DecidableEq, Inhabited

/-- `regex_constants::syntax_option_type` ([re.synopt]) as a record of bits. -/
structure SyntaxOptionType where
  /-- `icase`: characters are matched case-insensitively. -/
  icase : Bool := false
  /-- `nosubs`: no sub-expressions are captured. -/
  nosubs : Bool := false
  /-- `optimize`: matching speed is preferred over construction time. -/
  optimize : Bool := false
  /-- `collate`: locale-sensitive character ranges. -/
  collate : Bool := false
  /-- The grammar selected when the object was constructed; at most one of
  /// `basic`, `extended`, `awk`, `grep`, `egrep`, `ECMAScript` is set
  /// ([re.synopt] Table [re.synopt], [re.regex]/…). -/
  grammar : RegexGrammar := .ecmascript
  deriving Repr, DecidableEq, Inhabited

namespace SyntaxOptionType

/-- `flags & regex_constants::icase` etc.: whether the flag bits set in `mask`
are set in `flags`. The grammar selector is not part of the mask. -/
def has (flags mask : SyntaxOptionType) : Bool :=
  (!mask.icase || flags.icase) && (!mask.nosubs || flags.nosubs) &&
    (!mask.optimize || flags.optimize) && (!mask.collate || flags.collate)

/-- `flags | mask`; the grammar is `b`'s if `b` selects a non-default one,
otherwise `a`'s ([re.synopt]: at most one grammar flag may be set). -/
def or (a b : SyntaxOptionType) : SyntaxOptionType :=
  ⟨a.icase || b.icase, a.nosubs || b.nosubs, a.optimize || b.optimize,
    a.collate || b.collate, if b.grammar != .ecmascript then b.grammar else a.grammar⟩

def icaseMask : SyntaxOptionType := { icase := true }
def collateMask : SyntaxOptionType := { collate := true }

theorem has_icase (f : SyntaxOptionType) : f.has icaseMask = f.icase := by
  simp [has, icaseMask]
theorem has_collate (f : SyntaxOptionType) : f.has collateMask = f.collate := by
  simp [has, collateMask]

/-- `icase` and `collate` are independent bits ([re.grammar]/20 compares
characters with different rules depending on each). -/
theorem has_or (f m₁ m₂ : SyntaxOptionType) :
    f.has (m₁.or m₂) = (f.has m₁ && f.has m₂) := by
  simp only [has, or]
  cases f.icase <;> cases f.nosubs <;> cases f.optimize <;> cases f.collate <;>
    cases m₁.icase <;> cases m₁.nosubs <;> cases m₁.optimize <;> cases m₁.collate <;>
    cases m₂.icase <;> cases m₂.nosubs <;> cases m₂.optimize <;> cases m₂.collate <;> rfl

end SyntaxOptionType

/-! ## [re.matchflag] `match_flag_type` -/

/-- `regex_constants::match_flag_type` ([re.matchflag] Table [re.matchflag])
as a record of bits. -/
structure MatchFlagType where
  /-- `match_not_bol`: `[`^`...]`/does not match at `[first, last)`. -/
  match_not_bol : Bool := false
  /-- `match_not_eol`: `"$"` does not match at `last`. -/
  match_not_eol : Bool := false
  /-- `match_prev_avail`: `--first` is a valid iterator; `^` and `\b` do not
  match at `first`. -/
  match_prev_avail : Bool := false
  /-- `match_not_null`: the expression does not match an empty sequence. -/
  match_not_null : Bool := false
  /-- `match_continuous`: the expression must match only a sub-sequence
  beginning at `first`. -/
  match_continuous : Bool := false
  /-- `format_sed`: `m.format` uses the POSIX sed rules. -/
  format_sed : Bool := false
  /-- `format_no_copy`: `regex_replace` does not copy unmatched text. -/
  format_no_copy : Bool := false
  /-- `format_first_only`: `regex_replace` replaces the first match only. -/
  format_first_only : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `regex_constants::match_default`. -/
def matchDefault : MatchFlagType := {}

namespace MatchFlagType

/-- `regex_constants::match_not_bol` etc. as single-bit masks. -/
def notBol : MatchFlagType := { match_not_bol := true }
def notEol : MatchFlagType := { match_not_eol := true }
def prevAvail : MatchFlagType := { match_prev_avail := true }
def notNull : MatchFlagType := { match_not_null := true }
def continuous : MatchFlagType := { match_continuous := true }
def sed : MatchFlagType := { format_sed := true }
def noCopy : MatchFlagType := { format_no_copy := true }
def firstOnly : MatchFlagType := { format_first_only := true }

/-- `flags & mask` for a single-bit mask: whether that bit is set. -/
def has (flags mask : MatchFlagType) : Bool :=
  (!mask.match_not_bol || flags.match_not_bol) && (!mask.match_not_eol || flags.match_not_eol) &&
    (!mask.match_prev_avail || flags.match_prev_avail) &&
    (!mask.match_not_null || flags.match_not_null) &&
    (!mask.match_continuous || flags.match_continuous) &&
    (!mask.format_sed || flags.format_sed) && (!mask.format_no_copy || flags.format_no_copy) &&
    (!mask.format_first_only || flags.format_first_only)

/-- `flags | mask`. -/
def or (a b : MatchFlagType) : MatchFlagType :=
  ⟨a.match_not_bol || b.match_not_bol, a.match_not_eol || b.match_not_eol,
    a.match_prev_avail || b.match_prev_avail, a.match_not_null || b.match_not_null,
    a.match_continuous || b.match_continuous, a.format_sed || b.format_sed,
    a.format_no_copy || b.format_no_copy, a.format_first_only || b.format_first_only⟩

theorem has_notNull (f : MatchFlagType) : f.has notNull = f.match_not_null := by
  simp [has, notNull]
theorem has_continuous (f : MatchFlagType) : f.has continuous = f.match_continuous := by
  simp [has, continuous]
theorem has_noCopy (f : MatchFlagType) : f.has noCopy = f.format_no_copy := by
  simp [has, noCopy]
theorem has_firstOnly (f : MatchFlagType) : f.has firstOnly = f.format_first_only := by
  simp [has, firstOnly]
theorem has_prevAvail (f : MatchFlagType) : f.has prevAvail = f.match_prev_avail := by
  simp [has, prevAvail]

theorem or_notNull_continuous (f : MatchFlagType) :
    (f.or notNull).or continuous = ⟨f.match_not_bol, f.match_not_eol, f.match_prev_avail, true,
      true, f.format_sed, f.format_no_copy, f.format_first_only⟩ := by
  simp [or, notNull, continuous]

/-- `flags | mask` sets the bits of `mask` and leaves the others. -/
theorem has_or (f m : MatchFlagType) : (f.or m).has m = true := by
  simp only [has, or]
  cases m.match_not_bol <;> cases m.match_not_eol <;> cases m.match_prev_avail <;>
    cases m.match_not_null <;> cases m.match_continuous <;> cases m.format_sed <;>
    cases m.format_no_copy <;> cases m.format_first_only <;> simp

theorem or_assoc (f m₁ m₂ : MatchFlagType) : (f.or m₁).or m₂ = f.or (m₁.or m₂) := by
  simp [or, Bool.or_assoc]
end MatchFlagType

/-! ## [re.err], [re.except] Exceptions -/

/-- `regex_constants::error_type` ([re.err]). -/
inductive ErrorType where
  /-- `error_collate`: an invalid collating element. -/
  | error_collate
  /-- `error_ctype`: an invalid character class name. -/
  | error_ctype
  /-- `error_escape`: an invalid escaped trailing `\`. -/
  | error_escape
  /-- `error_backref`: an invalid back reference. -/
  | error_backref
  /-- `error_brack`: mismatched `[` and `]`. -/
  | error_brack
  /-- `error_paren`: mismatched `(` and `)`. -/
  | error_paren
  /-- `error_brace`: mismatched `{` and `}`. -/
  | error_brace
  /-- `error_badbrace`: invalid range in `{}`. -/
  | error_badbrace
  /-- `error_range`: invalid character range (e.g. `[z-a]`). -/
  | error_range
  /-- `error_space`: insufficient memory. -/
  | error_space
  /-- `error_badrepeat`: a repetition operator (`*`, `?`, `+`, `{}`) was not
  preceded by a valid regular expression. -/
  | error_badrepeat
  /-- `error_complexity`: the expression is too complex. -/
  | error_complexity
  /-- `error_stack`: insufficient memory for the match stack. -/
  | error_stack
  deriving Repr, DecidableEq, Inhabited

/-- The class of `std::regex_error` ([re.err]): an exception object carrying an
`error_type`. -/
structure RegexError where
  /-- `e.code()`. -/
  code : ErrorType
  deriving Repr, DecidableEq, Inhabited

/-- The result of a regular expression algorithm: either a value or a thrown
`regex_error`. -/
abbrev Outcome (α : Type) := Except RegexError α

/-- `Outcome` is an `Except`; mapping a function applies it to a value and
keeps an error. -/
@[simp] theorem Except_map_ok {ε α β : Type} (f : α → β) (a : α) :
    ((Except.ok a : Except ε α).map f) = Except.ok (f a) := rfl

@[simp] theorem Except_map_error {ε α β : Type} (f : α → β) (e : ε) :
    ((Except.error e : Except ε α).map f) = Except.error e := rfl

/-- [re.except]/1: the algorithms of [re.alg] may throw `regex_error`, and
if an exception `e` is thrown then `e.code()` is `error_complexity` or
`error_stack`. -/
def AllowedAlgorithmError (e : RegexError) : Prop :=
  e.code = .error_complexity ∨ e.code = .error_stack

instance (e : RegexError) : Decidable (AllowedAlgorithmError e) := by
  unfold AllowedAlgorithmError; cases e with | mk c => cases c <;> infer_instance

/-- The outcome of an algorithm satisfies [re.except]/1: any error it carries
is one the algorithms are allowed to throw. -/
def OutcomeWellThrown {α : Type} (o : Outcome α) : Prop :=
  ∀ e, o = .error e → AllowedAlgorithmError e

namespace Outcome

theorem wellThrown_ok {α : Type} (a : α) : OutcomeWellThrown (.ok a) := by
  intro e h; cases h

theorem wellThrown_error {α : Type} (e : RegexError) (h : AllowedAlgorithmError e) :
    OutcomeWellThrown (.error e : Outcome α) := by
  intro e' he; injection he with he; subst he; exact h

theorem wellThrown_map {α β : Type} (f : α → β) {o : Outcome α} (h : OutcomeWellThrown o) :
    OutcomeWellThrown (o.map f) := by
  intro e he; cases o with
  | ok a => simp [Except.map] at he
  | error e' => simp [Except.map] at he; subst he; exact h e' rfl

/-- Mapping a function over an outcome that ends in an error: the error is
propagated unchanged. -/
theorem error_of_map {α β : Type} (f : α → β) {o : Outcome α}
    (he : (o.map f) = .error e) : o = .error e := by
  cases o with
  | ok a => simp [Except.map] at he
  | error e' => simp [Except.map] at he; cases he; rfl

end Outcome

end CppStd.Text.Part06
