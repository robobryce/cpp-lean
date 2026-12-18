import CppStd.Text.Part06.Const

/-!
# `match_results`, the effects tables of [re.alg] and the matching oracle

The algorithms of [re.alg] are specified in terms of `basic_regex`,
`match_results` and `sub_match`, which are owned by [re.regex], [re.results]
and [re.submatch]. This file gives minimal local models of them: a
`BidirectionalIterator` range `[first, last)` over characters is modeled as a
`List charT` together with `Nat` positions, and the behavior of the regular
expression's finite state machine is a parameter (`Matcher`), as the draft
defers it to ECMA-262 ([re.grammar]/14).
-/

namespace CppStd.Text.Part06

/-! ## [re.submatch] `sub_match` (local model) -/

/-- Position of a `BidirectionalIterator` into the modeled sequence: an
index into a `List charT`, written `Nat` throughout. -/
abbrev Pos : Type := Nat

/-- Abstract state of `sub_match<BidirectionalIterator>` ([re.submatch]): a
pair of iterators and whether the sub-expression participated in the match. -/
structure SubMatch where
  /-- `first`. -/
  first : Nat
  /-- `second`. -/
  second : Nat
  /-- `matched`. -/
  matched : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Placeholder sub-match used for `m[n]` when `n` is out of range. -/
def SubMatch.dummy : SubMatch := ⟨0, 0, false⟩

namespace SubMatch

/-- `length()`: the number of characters in the sequence. -/
def length (m : SubMatch) : Nat := m.second - m.first

/-- The sequence `[first, second)` of a host sequence `s`. -/
def str {charT : Type} (s : List charT) (m : SubMatch) : List charT :=
  (s.drop m.first).take m.length

/-- A zero-length match: `first == second`. -/
def zeroLength (m : SubMatch) : Bool := m.first == m.second

/-- For an ordered range (`first ≤ second`, as every `sub_match` produced by
the algorithms is), `length()` is zero exactly for a zero-length match. -/
theorem length_eq_zero_iff (m : SubMatch) (h : m.first ≤ m.second) :
    m.length = 0 ↔ m.zeroLength = true := by
  simp only [length, zeroLength, beq_iff_eq, Nat.sub_eq_zero_iff_le]
  constructor
  · intro h'; exact Nat.le_antisymm h h'
  · intro h'; rw [h']; exact Nat.le_refl _

theorem str_length {charT : Type} (s : List charT) (m : SubMatch) :
    (str s m).length = min m.length (s.length - m.first) := by
  simp [str, length, List.length_take, List.length_drop]

/-- For an ordered range inside `s`, `m.str()` has `length()` characters. -/
theorem str_length' {charT : Type} (s : List charT) (m : SubMatch) (h : m.second ≤ s.length)
    (_hord : m.first ≤ m.second) : (str s m).length = m.length :=
  str_length s m |>.trans (Nat.min_eq_left (Nat.sub_le_sub_right h m.first))

/-- `m.str()` is empty exactly when the range is empty (for in-range
iterators). -/
theorem str_eq_nil {charT : Type} (s : List charT) (m : SubMatch) (h : m.second ≤ s.length)
    (hord : m.first ≤ m.second) : str s m = [] ↔ m.first = m.second := by
  have hlen : (str s m).length = m.length := str_length' s m h hord
  constructor
  · intro hnil
    have h0 : m.length = 0 := by rw [← hlen, hnil]; rfl
    have h1 := (length_eq_zero_iff m hord).1 h0
    simpa [zeroLength] using h1
  · intro h
    have h0 : m.length = 0 := by simp [length, h]
    simp [str, h0]

end SubMatch

/-! ## [re.results] `match_results` (local model) -/

/-- Abstract state of `match_results<BidirectionalIterator, Allocator>`
([re.results]): `m.ready()`, the sequence `m[0]`, `m[1]`, … and the prefix and
suffix sub-matches. `subs = []` is the state after a failed match. -/
structure MatchResults where
  /-- `m.ready()`. -/
  ready : Bool := false
  /-- `m[0]`, `m[1]`, …: `m.size()` entries; empty when no match was found. -/
  subs : List SubMatch := []
  /-- `m.prefix()`. -/
  pre : SubMatch := ⟨0, 0, false⟩
  /-- `m.suffix()`. -/
  suf : SubMatch := ⟨0, 0, false⟩
  deriving Repr, DecidableEq, Inhabited

namespace MatchResults

/-- `m.size()`. -/
def size (m : MatchResults) : Nat := m.subs.length

/-- `m.empty()`. -/
def empty (m : MatchResults) : Bool := m.subs.isEmpty

/-- `m[n]`: the `n`-th sub-match, if `n < m.size()`. -/
def get? (m : MatchResults) (n : Nat) : Option SubMatch := m.subs[n]?

/-- `m[n]` for `n < m.size()` (the placeholder `SubMatch.dummy` otherwise). -/
def get (m : MatchResults) (n : Nat) : SubMatch := (m.get? n).getD SubMatch.dummy

/-- `m.position(n)`: `distance(position-first, m[n].first)` for a result whose
sequence begins at position `begin`. -/
def position (m : MatchResults) (begin : Nat) (n : Nat) : Nat :=
  (m.get n).first - begin

/-- `m.length(n)`. -/
def length (m : MatchResults) (n : Nat) : Nat := (m.get n).length

/-- `m.str(n)` for the host sequence `s`. -/
def str {charT : Type} (s : List charT) (m : MatchResults) (n : Nat) : List charT :=
  SubMatch.str s (m.get n)

/-- The whole match `m[0]`. -/
def whole (m : MatchResults) : SubMatch := m.get 0

theorem size_eq_length (m : MatchResults) : m.size = m.subs.length := rfl

theorem empty_iff (m : MatchResults) : m.empty = true ↔ m.size = 0 := by
  simp [empty, size, List.isEmpty_iff]

/-- The effect of a failed match ([re.alg.match]/3, [re.alg.search]/3): the
rest of `m` is unspecified, but `m.size()` is 0 and `m.empty()` is true, and
`m.ready()` is true in all cases. -/
def noMatch : MatchResults := { ready := true }

theorem noMatch_ready : noMatch.ready = true := rfl

theorem noMatch_size : noMatch.size = 0 := by simp [size, noMatch]

theorem noMatch_empty : noMatch.empty = true := by simp [empty, noMatch]

theorem get?_eq_none_iff (m : MatchResults) (n : Nat) : m.get? n = none ↔ m.size ≤ n := by
  simp [get?, size, List.getElem?_eq_none_iff]

theorem get?_eq_some (m : MatchResults) (n : Nat) (h : n < m.size) :
    m.get? n = some (m.get n) := by
  simp only [get?, get]
  rw [List.getElem?_eq_getElem h]; rfl

end MatchResults

/-! ## Table [re.alg.match] and Table [re.alg.search] -/

/-- The constraints the draft's tables put on `m[n]` for `0 < n < m.size()`: if
sub-expression `n` participated in the match, `m[n]` is the sequence that
matched it (given by the matcher as `caps[n]`); otherwise both iterators are
`last` and `matched` is false. -/
def SubExprEffects (last : Nat) (caps : List SubMatch) (n : Nat) (m : SubMatch) : Prop :=
  (caps[n]? = some m ∧ m.matched = true) ∨ (m = ⟨last, last, false⟩ ∧ m.matched = false)

/-- Table [re.alg.match]: the effects of `regex_match` on `m` when it returns
`true`. `first`, `last` are the arguments of the call and `caps` are the
captures of the match the matcher found (`caps[0]` is the whole sequence). -/
def MatchEffects (mark : Nat) (first last : Nat) (caps : List SubMatch) (m : MatchResults) : Prop :=
  m.size = 1 + mark ∧
  m.empty = false ∧
  m.pre.first = first ∧
  m.pre.second = first ∧
  m.pre.matched = false ∧
  m.suf.first = last ∧
  m.suf.second = last ∧
  m.suf.matched = false ∧
  m.get? 0 = some ⟨first, last, true⟩ ∧
  (∀ n, 0 < n → n < m.size → SubExprEffects last caps n (m.get n))

/-- `caps[0]`, the whole match of a capture list. -/
def wholeOf (caps : List SubMatch) : SubMatch := caps[0]?.getD SubMatch.dummy

/-- Table [re.alg.search]: the effects of `regex_search` on `m` when it
returns `true`; `caps[0]` is the whole match. -/
def SearchEffects (mark : Nat) (first last : Nat) (caps : List SubMatch) (m : MatchResults) : Prop :=
  m.size = 1 + mark ∧
  m.empty = false ∧
  m.whole = wholeOf caps ∧
  m.whole.matched = true ∧
  m.pre.first = first ∧
  m.pre.second = m.whole.first ∧
  m.pre.matched = (m.pre.first != m.pre.second) ∧
  m.suf.first = m.whole.second ∧
  m.suf.second = last ∧
  m.suf.matched = (m.suf.first != m.suf.second) ∧
  (∀ n, 0 < n → n < m.size → SubExprEffects last caps n (m.get n))

/-- The match found by a search attempt is one the algorithms accept: not a
zero-length match when `match_not_null` is set ([re.matchflag]). -/
def acceptable (flags : MatchFlagType) (caps : List SubMatch) : Prop :=
  (flags.match_not_null && ((wholeOf caps).first == (wholeOf caps).second)) = false

/-- A zero-length match is acceptable only without `match_not_null`. -/
theorem acceptable_of_not_null {flags caps} (h : flags.match_not_null = true)
    (hz : (wholeOf caps).first ≠ (wholeOf caps).second) : acceptable flags caps := by
  simp only [acceptable, h, Bool.true_and]
  simp [hz]

theorem acceptable_of_no_not_null {flags caps} (h : flags.match_not_null = false) :
    acceptable flags caps := by simp only [acceptable, h, Bool.false_and]

/-! ## The matching oracle -/

/-- The shape of a well-formed capture list returned by a match attempt at
`p`: `1 + mark` entries; entry 0 is the whole match `[p, q)` with
`p ≤ q ≤ length s`; a participating sub-expression lies inside the whole
match; a non-participating one is the empty range at `p` (the algorithms move
it to `last`). -/
structure WellFormedCaps (s : List charT) (p : Nat) (mark : Nat) (caps : List SubMatch) : Prop where
  length : caps.length = 1 + mark
  p_le : p ≤ s.length
  whole : ∃ q, p ≤ q ∧ q ≤ s.length ∧ caps[0]? = some ⟨p, q, true⟩
  sub : ∀ n, 0 < n → n < caps.length →
    (caps[n]!.matched = true → p ≤ caps[n]!.first ∧ caps[n]!.first ≤ caps[n]!.second ∧
      caps[n]!.second ≤ (wholeOf caps).second) ∧
    (caps[n]!.matched = false → caps[n]! = ⟨p, p, false⟩)

/-- A regular expression object whose finite state machine is matched against
a character sequence ([re.grammar]/14): a parameter of the algorithms of
[re.alg]. The draft delegates the behavior of the machine to ECMA-262; here it
is given by two functions: the match attempt at a single position (used by
`regex_search`) and the attempt that must consume a whole sequence (used by
`regex_match`, [re.alg.match]/2: only matches of the entire sequence are
considered). -/
structure Matcher (charT : Type) where
  /-- The `basic_regex<charT, traits>` specializations. -/
  Regex : Type
  /-- `e.mark_count()`: the number of capturing sub-expressions. -/
  markCount : Regex → Nat
  /-- Attempts to match `e` against `s` starting at position `p` only (the
  machine does not skip characters). The result lists `m[0]`, `m[1]`, … with
  `m[0]` the whole match. -/
  matchAt : Regex → MatchFlagType → List charT → Nat → Outcome (Option (List SubMatch))
  /-- Attempts to match all of `s` ([re.alg.match]/2). -/
  matchWhole : Regex → MatchFlagType → List charT → Outcome (Option (List SubMatch))
  /-- Every successful attempt at `p` yields a well-formed capture list. -/
  matchAt_wf : ∀ e flags s p caps, matchAt e flags s p = .ok (some caps) →
    WellFormedCaps s p (markCount e) caps
  /-- Every successful whole-sequence attempt yields a well-formed capture
  list whose whole match is `[0, s.length)`. -/
  matchWhole_wf : ∀ e flags s caps, matchWhole e flags s = .ok (some caps) →
    WellFormedCaps s 0 (markCount e) caps ∧ caps[0]? = some ⟨0, s.length, true⟩
  /-- [re.except]/1 as a constraint on the machine: it throws only
  `error_complexity` or `error_stack`. -/
  matchAt_throws : ∀ e flags s p err, matchAt e flags s p = .error err → AllowedAlgorithmError err
  matchWhole_throws : ∀ e flags s err, matchWhole e flags s = .error err →
    AllowedAlgorithmError err

namespace Matcher

variable {charT : Type} (M : Matcher charT)

theorem whole_first_of_wf {s : List charT} {p : Nat} {mark : Nat} {caps : List SubMatch}
    (h : WellFormedCaps s p mark caps) : (wholeOf caps).first = p ∧
    ((wholeOf caps).second ≤ s.length ∧ p ≤ (wholeOf caps).second) := by
  obtain ⟨q, h₁, h₂, h₃⟩ := h.whole
  simp only [wholeOf, h₃, Option.getD_some]
  exact ⟨trivial, h₂, h₁⟩

theorem whole_matched_of_wf {s : List charT} {p : Nat} {mark : Nat} {caps : List SubMatch}
    (h : WellFormedCaps s p mark caps) : (wholeOf caps).matched = true := by
  obtain ⟨q, h₁, h₂, h₃⟩ := h.whole
  simp [wholeOf, h₃]

/-! ## `regex_search` ([re.alg.search]) -/

/-- One step of the search at `start`, given the oracle's result `r` at `start`
and `rec`, the outcome of continuing the search at `start + 1`. Honors
`match_continuous` (only `start` is tried) and `match_not_null` (a zero-length
match is not accepted). -/
def searchStep (r : Outcome (Option (List SubMatch))) (flags : MatchFlagType)
    (rec : Outcome (Option (List SubMatch))) : Outcome (Option (List SubMatch)) :=
  match r with
  | .error err => .error err
  | .ok .none => if flags.match_continuous then .ok .none else rec
  | .ok (.some caps) =>
    if flags.match_not_null && (wholeOf caps).first == (wholeOf caps).second then
      if flags.match_continuous then .ok .none else rec
    else .ok (.some caps)

/-- The search from position `start` with `fuel` further attempts: tries the
positions `start`, `start + 1`, … until an attempt succeeds. -/
def searchFrom (M : Matcher charT) (e : M.Regex) (flags : MatchFlagType) (s : List charT) :
    Nat → Nat → Outcome (Option (List SubMatch))
  | _, 0 => .ok .none
  | start, fuel + 1 =>
    searchStep (M.matchAt e flags s start) flags (searchFrom M e flags s (start + 1) fuel)

/-- `searchFrom` with enough fuel to reach the end of the sequence: positions
`start`, …, `s.length` are tried. -/
def searchFuel (s : List charT) (start : Nat) : Nat := s.length + 1 - start

/-- The capture list with every non-participating sub-expression moved to the
empty range at `last` (Table [re.alg.match], [re.alg.search]: "if
sub-expression `n` did not participate in the match, then `last`"). -/
def normalize (last : Nat) (caps : List SubMatch) : List SubMatch :=
  caps.map fun c => if c.matched then c else ⟨last, last, false⟩

theorem normalize_length (last : Nat) (caps : List SubMatch) :
    (normalize last caps).length = caps.length := by simp [normalize]

/-- `m` after a successful `regex_search(first, last, m, e, flags)` whose
match had captures `caps` (`m[0] = caps[0]`). -/
def searchResult (first last : Nat) (caps : List SubMatch) : MatchResults :=
  let w := wholeOf caps
  { ready := true
    subs := normalize last caps
    pre := ⟨first, w.first, first != w.first⟩
    suf := ⟨w.second, last, w.second != last⟩ }

/-- The `m` of a successful `regex_match(first, last, m, e, flags)` whose
match had captures `caps`. -/
def matchResult (last : Nat) (caps : List SubMatch) : MatchResults :=
  { ready := true
    subs := normalize last caps
    pre := ⟨0, 0, false⟩
    suf := ⟨last, last, false⟩ }

/-- The abstract-state model of `regex_search(first, last, m, e, flags)`
([re.alg.search]/1–3) for the sequence `s = [first, last)`: returns the state
of `m` after the call. -/
def regexSearch (M : Matcher charT) (e : M.Regex) (flags : MatchFlagType) (s : List charT)
    (start : Nat) : Outcome (Option MatchResults) :=
  (searchFrom M e flags s start (searchFuel s start)).map
    (Option.map (searchResult start s.length))

/-- The abstract-state model of `regex_match(first, last, m, e, flags)`
([re.alg.match]/1–3): returns the state of `m` after the call. -/
def regexMatch (M : Matcher charT) (e : M.Regex) (flags : MatchFlagType) (s : List charT) :
    Outcome (Option MatchResults) :=
  (M.matchWhole e flags s).map (Option.map (matchResult s.length))

theorem regexMatch_ok_of (s : List charT) {m : MatchResults} (h : M.regexMatch e flags s = .ok (some m)) :
    ∃ caps, M.matchWhole e flags s = .ok (some caps) ∧ m = matchResult s.length caps := by
  simp only [regexMatch] at h
  cases hc : M.matchWhole e flags s with
  | error err => rw [hc] at h; simp at h
  | ok o =>
    cases o with
    | none => rw [hc] at h; simp at h
    | some caps => rw [hc] at h; simp at h; exact ⟨caps, rfl, h.symm⟩

/-- No match: `m` is unspecified except `m.size() == 0` and `m.empty()`; the
model returns `none`. -/
theorem regexMatch_none_iff (s : List charT) (h : M.regexMatch e flags s = .ok .none) :
    M.matchWhole e flags s = .ok .none := by
  simp only [regexMatch] at h
  cases hc : M.matchWhole e flags s with
  | error err => rw [hc] at h; simp at h
  | ok o =>
    cases o with
    | none => rfl
    | some caps => rw [hc] at h; simp at h

/-- The `n`-th entry of the normalized capture list satisfies the
`m[n]` rows of Table [re.alg.match] and Table [re.alg.search]. -/
theorem subExprEffects_normalize (last : Nat) (caps : List SubMatch) {n : Nat}
    (hn : n < (normalize last caps).length) :
    SubExprEffects last caps n ((normalize last caps)[n]?.getD SubMatch.dummy) := by
  have h2 : (normalize last caps)[n]? =
      ((caps[n]?).map fun c : SubMatch => if c.matched then c else ⟨last, last, false⟩) :=
    List.getElem?_map (l := caps) (i := n)
      (f := fun c : SubMatch => if c.matched then c else ⟨last, last, false⟩)
  cases hc : caps[n]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at hc; rw [normalize_length] at hn
    omega
  | some c =>
    have h3 : (normalize last caps)[n]? = some (if c.matched then c else ⟨last, last, false⟩) := by
      rw [h2, hc]; rfl
    rw [h3]
    simp only [Option.getD_some]
    by_cases hmm : c.matched = true
    · left; simp [hmm, hc]
    · right; simp [hmm]

/-- The whole match of a search result is `caps[0]`. -/
theorem searchResult_whole (first last : Nat) (caps : List SubMatch) (w : SubMatch)
    (h : caps[0]? = some w) (hw : w.matched = true) : (searchResult first last caps).whole = w := by
  have h1 : (normalize last caps)[0]? =
      ((caps[0]?).map fun c : SubMatch => if c.matched then c else ⟨last, last, false⟩) :=
    List.getElem?_map (l := caps) (i := 0)
      (f := fun c : SubMatch => if c.matched then c else ⟨last, last, false⟩)
  simp [MatchResults.whole, MatchResults.get?, MatchResults.get, searchResult, h1, h, hw]

theorem get_matchResult (last : Nat) (caps : List SubMatch) (n : Nat) :
    (matchResult last caps).get n = (normalize last caps)[n]?.getD SubMatch.dummy := rfl

theorem searchResult_not_empty (first last : Nat) (caps : List SubMatch) (h : 0 < caps.length) :
    (searchResult first last caps).empty = false := by
  simp only [MatchResults.empty, searchResult]
  cases hn : normalize last caps with
  | nil =>
    have h0 : (normalize last caps).length = 0 := by rw [hn]; rfl
    rw [normalize_length] at h0; omega
  | cons _ _ => rfl

theorem get_searchResult (first last : Nat) (caps : List SubMatch) (n : Nat) :
    (searchResult first last caps).get n = (normalize last caps)[n]?.getD SubMatch.dummy := rfl

theorem size_matchResult (last : Nat) (caps : List SubMatch) :
    (matchResult last caps).size = caps.length := by simp [MatchResults.size, matchResult, normalize_length]

theorem size_searchResult (first last : Nat) (caps : List SubMatch) :
    (searchResult first last caps).size = caps.length := by
  simp [MatchResults.size, searchResult, normalize_length]

/-- Table [re.alg.match] holds for the state produced by a successful
`regex_match`. -/
theorem regexMatch_effects (s : List charT) (caps : List SubMatch)
    (wf : WellFormedCaps s 0 (M.markCount e) caps) (h0 : caps[0]? = some ⟨0, s.length, true⟩) :
    MatchEffects (M.markCount e) 0 s.length caps (matchResult s.length caps) := by
  refine ⟨by rw [size_matchResult, wf.length],
    by
      simp only [MatchResults.empty, matchResult]
      cases hn : normalize s.length caps with
      | nil =>
        have h0' : (normalize s.length caps).length = 0 := by rw [hn]; rfl
        rw [normalize_length, wf.length] at h0'; simp at h0'
      | cons _ _ => rfl,
    rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [MatchResults.get?, MatchResults.size, normalize, h0, matchResult], ?_⟩
  intro n hn₀ hn
  rw [size_matchResult, ← normalize_length] at hn
  rw [get_matchResult]
  exact subExprEffects_normalize _ caps hn

/-- The state produced by a successful `regex_match` satisfies Table
[re.alg.match]. -/
theorem regexMatch_effects' (s : List charT) (h : M.regexMatch e flags s = .ok (some m)) :
    ∃ caps, M.matchWhole e flags s = .ok (some caps) ∧ MatchEffects (M.markCount e) 0 s.length caps m := by
  obtain ⟨caps, hc, hm⟩ := M.regexMatch_ok_of s h
  obtain ⟨wf, h0⟩ := M.matchWhole_wf e flags s caps hc
  subst hm
  exact ⟨caps, hc, M.regexMatch_effects s caps wf h0⟩

theorem regexMatch_error (s : List charT) {err : RegexError} (h : M.regexMatch e flags s = .error err) :
    M.matchWhole e flags s = .error err := by
  simp only [regexMatch] at h
  cases hc : M.matchWhole e flags s with
  | error e' =>
    rw [hc] at h; injection h with h; subst h; rfl
  | ok o =>
    cases o with
    | none => rw [hc] at h; simp at h
    | some caps => rw [hc] at h; simp at h

/-- [re.except]/1 for `regex_match`: the error that escapes is the machine's. -/
theorem regexMatch_wellThrown (s : List charT) : OutcomeWellThrown (M.regexMatch e flags s) := by
  intro err h
  exact M.matchWhole_throws e flags s err (M.regexMatch_error s h)

/-! ### Properties of `searchFrom` -/

theorem searchFrom_error {start fuel err}
    (h : M.searchFrom e flags s start fuel = .error err) :
    ∃ p, start ≤ p ∧ p < start + fuel ∧ M.matchAt e flags s p = .error err := by
  induction fuel generalizing start with
  | zero => simp [searchFrom] at h
  | succ fuel ih =>
    rw [searchFrom] at h
    cases hc : M.matchAt e flags s start with
    | error e' =>
      rw [hc] at h; simp only [searchStep] at h
      injection h with h; subst h
      refine ⟨start, Nat.le_refl _, ?_, hc⟩
      omega
    | ok o =>
      cases o with
      | none =>
        rw [hc] at h; simp only [searchStep] at h
        by_cases hmc : flags.match_continuous = true
        · rw [ite_eq_left hmc] at h; exact absurd h (by simp)
        · rw [ite_eq_right hmc] at h
          obtain ⟨p, h₁, h₂, h₃⟩ := ih h
          refine ⟨p, ?_, ?_, h₃⟩ <;> omega
      | some caps =>
        rw [hc] at h; simp only [searchStep] at h
        by_cases hzl : (flags.match_not_null && ((wholeOf caps).first == (wholeOf caps).second)) = true
        · rw [ite_eq_left hzl] at h
          by_cases hmc : flags.match_continuous = true
          · rw [ite_eq_left hmc] at h; exact absurd h (by simp)
          · rw [ite_eq_right hmc] at h
            obtain ⟨p, h₁, h₂, h₃⟩ := ih h
            refine ⟨p, ?_, ?_, h₃⟩ <;> omega
        · rw [ite_eq_right hzl] at h; exact absurd h (by simp)

/-- A zero-length attempt skipped because of `match_not_null` is not
acceptable. -/
theorem not_acceptable_of_zero {start : Nat} {caps caps' : List SubMatch} (flags : MatchFlagType)
    (hzl : (flags.match_not_null && ((wholeOf caps).first == (wholeOf caps).second)) = true)
    (hc : M.matchAt e flags s start = .ok (.some caps))
    (hq : M.matchAt e flags s start = .ok (.some caps')) : ¬ acceptable flags caps' := by
  have he : caps = caps' := by rw [hc] at hq; exact Option.some.inj (Except.ok.inj hq)
  subst he
  intro hacc
  simp only [acceptable, hzl] at hacc
  exact Bool.noConfusion hacc

/-- From `q = start ∨ match_continuous = false` and `q ≠ start`. -/
theorem continuous_false_of_ne {q start : Nat} {flags : MatchFlagType}
    (hq₃ : q = start ∨ flags.match_continuous = false) (hqs : ¬ q = start) :
    flags.match_continuous = false := by
  rcases hq₃ with hh | hh
  · exact absurd hh hqs
  · exact hh

/-- `q = start ∨ match_continuous = false` with `match_continuous` set forces
`q = start`. -/
theorem eq_start_of_continuous {q start : Nat} {flags : MatchFlagType}
    (hq₃ : q = start ∨ flags.match_continuous = false) (hmc : flags.match_continuous = true) :
    q = start := by
  rcases hq₃ with hh | hh
  · exact hh
  · rw [hmc] at hh; exact Bool.noConfusion hh

theorem acceptable_of_skipped {flags : MatchFlagType} {caps : List SubMatch}
    (hzl : ¬((flags.match_not_null && ((wholeOf caps).first == (wholeOf caps).second)) = true)) :
    acceptable flags caps := by
  simp only [acceptable]
  exact Bool.eq_false_of_ne_true hzl

/-- `searchFrom` returns some captures only by a successful, acceptable
attempt at some position `p ∈ [start, start + fuel)`, and every earlier
position has no acceptable match (the leftmost rule). -/
theorem searchFrom_some {start fuel caps}
    (h : M.searchFrom e flags s start fuel = .ok (.some caps)) :
    ∃ p, start ≤ p ∧ p < start + fuel ∧ M.matchAt e flags s p = .ok (.some caps) ∧
      acceptable flags caps ∧
      ∀ q, start ≤ q → q < p → ∀ caps', M.matchAt e flags s q = .ok (.some caps') →
        ¬ acceptable flags caps' := by
  induction fuel generalizing start caps with
  | zero => simp [searchFrom] at h
  | succ fuel ih =>
    rw [searchFrom] at h
    cases hc : M.matchAt e flags s start with
    | error e' =>
      rw [hc] at h; simp only [searchStep] at h; exact absurd h (by simp)
    | ok o =>
      cases o with
      | none =>
        rw [hc] at h; simp only [searchStep] at h
        by_cases hmc : flags.match_continuous = true
        · rw [ite_eq_left hmc] at h; exact absurd h (by simp)
        · rw [ite_eq_right hmc] at h
          obtain ⟨p, h₁, h₂, h₃, h₄, h₅⟩ := ih h
          refine ⟨p, ?_, ?_, h₃, h₄, ?_⟩
          · omega
          · omega
          · intro q hq₁ hq₂ c' hq
            by_cases hq₃ : q = start
            · subst hq₃; rw [hc] at hq; simp at hq
            · have hq₂' : q < p := by omega
              exact h₅ q (by omega) hq₂' c' hq
      | some caps' =>
        rw [hc] at h; simp only [searchStep] at h
        by_cases hzl : (flags.match_not_null && ((wholeOf caps').first == (wholeOf caps').second)) = true
        · rw [ite_eq_left hzl] at h
          by_cases hmc : flags.match_continuous = true
          · rw [ite_eq_left hmc] at h; exact absurd h (by simp)
          · rw [ite_eq_right hmc] at h
            obtain ⟨p, h₁, h₂, h₃, h₄, h₅⟩ := ih h
            refine ⟨p, ?_, ?_, h₃, h₄, ?_⟩
            · omega
            · omega
            · intro q hq₁ hq₂ c' hq
              by_cases hq₃ : q = start
              · subst hq₃; exact M.not_acceptable_of_zero flags hzl hc hq
              · have hq₂' : q < p := by omega
                exact h₅ q (by omega) hq₂' c' hq
        · rw [ite_eq_right hzl] at h
          cases h
          refine ⟨start, Nat.le_refl _, ?_, hc, acceptable_of_skipped hzl, ?_⟩
          · omega
          · intro q hq₁ hq₂ c' hq; omega

/-- `searchFrom` returns `none` only if no position in `[start, start+fuel)`
(except those excluded by `match_continuous`) has an acceptable match. -/
theorem searchFrom_none {start fuel} (h : M.searchFrom e flags s start fuel = .ok .none) :
    ∀ q, start ≤ q → q < start + fuel → (q = start ∨ flags.match_continuous = false) →
      ∀ caps', M.matchAt e flags s q = .ok (.some caps') → ¬ acceptable flags caps' := by
  induction fuel generalizing start with
  | zero => intro q hq₁ hq₂; omega
  | succ fuel ih =>
    rw [searchFrom] at h
    cases hc : M.matchAt e flags s start with
    | error e' =>
      rw [hc] at h; simp only [searchStep] at h; exact absurd h (by simp)
    | ok o =>
      cases o with
      | none =>
        rw [hc] at h; simp only [searchStep] at h
        by_cases hmc : flags.match_continuous = true
        · rw [ite_eq_left hmc] at h
          intro q hq₁ hq₂ hq₃ c' hq
          have hqs : q = start := eq_start_of_continuous hq₃ hmc
          subst hqs; rw [hc] at hq; simp at hq
        · rw [ite_eq_right hmc] at h
          intro q hq₁ hq₂ hq₃ c' hq
          by_cases hqs : q = start
          · subst hqs; rw [hc] at hq; simp at hq
          · exact ih h q (by omega) (by omega) (Or.inr (continuous_false_of_ne hq₃ hqs)) c' hq
      | some caps =>
        rw [hc] at h; simp only [searchStep] at h
        by_cases hzl : (flags.match_not_null && ((wholeOf caps).first == (wholeOf caps).second)) = true
        · rw [ite_eq_left hzl] at h
          by_cases hmc : flags.match_continuous = true
          · rw [ite_eq_left hmc] at h
            intro q hq₁ hq₂ hq₃ c' hq
            have hqs : q = start := eq_start_of_continuous hq₃ hmc
            subst hqs
            exact M.not_acceptable_of_zero flags hzl hc hq
          · rw [ite_eq_right hmc] at h
            intro q hq₁ hq₂ hq₃ c' hq
            by_cases hqs : q = start
            · subst hqs; exact M.not_acceptable_of_zero flags hzl hc hq
            · exact ih h q (by omega) (by omega) (Or.inr (continuous_false_of_ne hq₃ hqs)) c' hq
        · rw [ite_eq_right hzl] at h; cases h

theorem searchFrom_wellThrown (start fuel) : OutcomeWellThrown (M.searchFrom e flags s start fuel) := by
  intro err h
  obtain ⟨p, _, _, hp⟩ := M.searchFrom_error h
  exact M.matchAt_throws e flags s p err hp

/-- With `match_continuous`, `searchFrom` never moves past `start`: its
result is the attempt at `start`. -/
theorem searchFrom_continuous {start fuel caps}
    (h : M.searchFrom e flags s start fuel = .ok (.some caps)) (hmc : flags.match_continuous = true) :
    M.matchAt e flags s start = .ok (.some caps) ∧ acceptable flags caps := by
  induction fuel generalizing start caps with
  | zero => simp [searchFrom] at h
  | succ fuel ih =>
    rw [searchFrom] at h
    cases hc : M.matchAt e flags s start with
    | error e' =>
      rw [hc] at h; simp only [searchStep] at h; exact absurd h (by simp)
    | ok o =>
      cases o with
      | none =>
        rw [hc] at h; simp only [searchStep] at h; rw [ite_eq_left hmc] at h
        cases h
      | some caps' =>
        rw [hc] at h; simp only [searchStep] at h
        by_cases hzl : (flags.match_not_null && ((wholeOf caps').first == (wholeOf caps').second)) = true
        · rw [ite_eq_left hzl, ite_eq_left hmc] at h; cases h
        · rw [ite_eq_right hzl] at h
          cases h
          exact ⟨rfl, acceptable_of_skipped hzl⟩

/-! ### Properties of `regexSearch` -/

theorem regexSearch_ok_of {start : Nat} {m : MatchResults}
    (h : M.regexSearch e flags s start = .ok (some m)) :
    ∃ caps, M.searchFrom e flags s start (searchFuel s start) = .ok (.some caps) ∧
      m = searchResult start s.length caps := by
  simp only [regexSearch] at h
  cases hc : M.searchFrom e flags s start (searchFuel s start) with
  | error err => rw [hc] at h; simp at h
  | ok o =>
    cases o with
    | none => rw [hc] at h; simp at h
    | some caps => rw [hc] at h; simp at h; exact ⟨caps, rfl, h.symm⟩

theorem regexSearch_none_iff (h : M.regexSearch e flags s start = .ok .none) :
    M.searchFrom e flags s start (searchFuel s start) = .ok .none := by
  simp only [regexSearch] at h
  cases hc : M.searchFrom e flags s start (searchFuel s start) with
  | error err => rw [hc] at h; simp at h
  | ok o =>
    cases o with
    | none => rfl
    | some caps => rw [hc] at h; simp at h

theorem regexSearch_error {start : Nat} {err : RegexError}
    (h : M.regexSearch e flags s start = .error err) :
    M.searchFrom e flags s start (searchFuel s start) = .error err := by
  simp only [regexSearch] at h
  cases hc : M.searchFrom e flags s start (searchFuel s start) with
  | error e' => rw [hc] at h; injection h with h; subst h; rfl
  | ok o =>
    cases o with
    | none => rw [hc] at h; simp at h
    | some caps => rw [hc] at h; simp at h

/-- [re.except]/1 for `regex_search`. -/
theorem regexSearch_wellThrown (e : M.Regex) (flags : MatchFlagType) (s : List charT) (start : Nat) :
    OutcomeWellThrown (M.regexSearch e flags s start) := by
  intro err h
  exact M.searchFrom_wellThrown (e := e) (flags := flags) (s := s) start _ err (M.regexSearch_error h)

/-- Table [re.alg.search] holds for the state produced by a successful
`regex_search`. -/
theorem regexSearch_effects (s : List charT) (start p : Nat) (caps : List SubMatch)
    (wf : WellFormedCaps s p (M.markCount e) caps) :
    SearchEffects (M.markCount e) start s.length caps (searchResult start s.length caps) := by
  obtain ⟨hq₁, hq₂, hq₃⟩ := wf.whole
  have hm := whole_matched_of_wf wf
  simp only [SearchEffects]
  rw [searchResult_whole start s.length caps _ hq₃.2 (by simp)]
  have hsize : (searchResult start s.length caps).size = 1 + M.markCount e := by
    rw [size_searchResult, wf.length]
  have hpos : 0 < caps.length := by rw [wf.length]; omega
  refine ⟨hsize, searchResult_not_empty _ _ _ hpos, by simp [wholeOf, hq₃.2], rfl, rfl, ?_, rfl, ?_, rfl, rfl, ?_⟩
  · simp [searchResult, wholeOf, hq₃.2]
  · simp [searchResult, wholeOf, hq₃.2]
  · intro n hn₀ hn
    rw [size_searchResult, ← normalize_length] at hn
    rw [get_searchResult]
    exact subExprEffects_normalize _ caps hn

theorem regexSearch_effects' (s : List charT) (start : Nat) (h : M.regexSearch e flags s start = .ok (some m)) :
    ∃ caps, M.searchFrom e flags s start (searchFuel s start) = .ok (.some caps) ∧
      SearchEffects (M.markCount e) start s.length caps m := by
  obtain ⟨caps, hc, hm⟩ := M.regexSearch_ok_of h
  obtain ⟨p, hp₁, hp₂, hp₃, _, _⟩ := M.searchFrom_some hc
  subst hm
  exact ⟨caps, hc, M.regexSearch_effects s start p caps (M.matchAt_wf e flags s p caps hp₃)⟩

/-- The whole match of a successful `regex_search` lies within `[start, last]`
and nothing acceptable matches before it (leftmost). -/
theorem regexSearch_leftmost (s : List charT) (start : Nat) (caps : List SubMatch)
    (h : M.searchFrom e flags s start (searchFuel s start) = .ok (.some caps)) :
    start ≤ (wholeOf caps).first ∧ (wholeOf caps).first ≤ (wholeOf caps).second ∧
      (wholeOf caps).second ≤ s.length ∧
      ∀ q, start ≤ q → q < (wholeOf caps).first → ∀ caps',
        M.matchAt e flags s q = .ok (.some caps') → ¬ acceptable flags caps' := by
  obtain ⟨p, hp₁, hp₂, hp₃, hp₄, hp₅⟩ := M.searchFrom_some h
  obtain ⟨hw₁, hw₂⟩ := whole_first_of_wf (M.matchAt_wf e flags s p caps hp₃)
  rw [hw₁]
  exact ⟨hp₁, hw₂.2, hw₂.1, hp₅⟩

/-- With `match_not_null`, the whole match of a successful search is not
zero-length. -/
theorem regexSearch_not_null (s : List charT) (start : Nat) (caps : List SubMatch)
    (h : M.searchFrom e flags s start (searchFuel s start) = .ok (.some caps))
    (hnn : flags.match_not_null = true) :
    (wholeOf caps).first < (wholeOf caps).second := by
  obtain ⟨p, _, _, hp₃, hp₄, _⟩ := M.searchFrom_some h
  have hw := whole_first_of_wf (M.matchAt_wf e flags s p caps hp₃)
  simp only [acceptable, hnn, Bool.true_and, beq_eq_false_iff_ne] at hp₄
  rw [hw.1]
  omega

/-- With `match_continuous`, the whole match of a successful search starts
at `start` ([re.matchflag]: "the expression shall match only a sub-sequence
beginning at `first`"). -/
theorem regexSearch_continuous (s : List charT) (start : Nat) (caps : List SubMatch)
    (h : M.searchFrom e flags s start (searchFuel s start) = .ok (.some caps))
    (hmc : flags.match_continuous = true) : (wholeOf caps).first = start := by
  obtain ⟨hp, _⟩ := M.searchFrom_continuous h hmc
  exact (whole_first_of_wf (M.matchAt_wf e flags s start caps hp)).1

/-- No match found: every position of `[start, last]` (except as restricted by
`match_continuous`) has no acceptable match; the state of `m` is unspecified
except that `m.size() == 0` and `m.empty()` (the model's `none`; `noMatch` is a
state with exactly these properties). -/
theorem regexSearch_none (s : List charT) (start : Nat) (h : M.regexSearch e flags s start = .ok .none)
    (hstart : start ≤ s.length) :
    ∀ q, start ≤ q → q ≤ s.length → (q = start ∨ flags.match_continuous = false) →
      ∀ caps', M.matchAt e flags s q = .ok (.some caps') → ¬ acceptable flags caps' := by
  intro q hq₁ hq₂ hq₃ caps' hq
  exact M.searchFrom_none (M.regexSearch_none_iff h) q hq₁ (by simp [searchFuel]; omega) hq₃ caps' hq

end Matcher

end CppStd.Text.Part06
