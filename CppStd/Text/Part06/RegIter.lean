import CppStd.Text.Part06.Results

/-!
# [re.iter], [re.regiter]: class template `regex_iterator`

The abstract state of a `regex_iterator<BidirectionalIterator, charT, traits>`
is modeled inductively: the end-of-sequence value, or the exposed members
`begin`, `end`, `pregex`, `flags`, `match` ([re.regiter.general]/1) over a
modeled sequence. The matching oracle is the `Matcher` of `Results.lean`.
-/

namespace CppStd.Text.Part06

/-- `pregex`: `addressof(re)` ([re.regiter.general]/1): the identity of the
`basic_regex` object, used for `pregex == right.pregex`. -/
structure RegexPtr (charT : Type) (M : Matcher charT) where
  /-- Address identity. -/
  id : Nat
  /-- The object pointed to. -/
  regex : M.Regex


/-- The exposed members of a non-end-of-sequence `regex_iterator`. -/
structure RegexIterActive (charT : Type) (M : Matcher charT) where
  /-- The target sequence; `begin` and `end` are positions in it. -/
  seq : List charT
  /-- `begin`. -/
  begin : Nat
  /-- `end`. -/
  stop : Nat
  /-- `pregex`. -/
  pregex : RegexPtr charT M
  /-- `flags`. -/
  flags : MatchFlagType
  /-- `match`: the `match_results` found by the last `regex_search`. -/
  m : MatchResults

/-- Abstract state of `regex_iterator<BidirectionalIterator>`: either the
end-of-sequence iterator or an iterator holding a match. -/
inductive RegexIter (charT : Type) (M : Matcher charT) where
  /-- The end-of-sequence iterator value. -/
  | endOfSeq : RegexIter charT M
  /-- An iterator that holds a `match_results`. -/
  | active (st : RegexIterActive charT M) : RegexIter charT M

namespace RegexIter

/-! ## [re.regiter.general] General -/

/-- `value_type` ([re.regiter.general]/1): `match_results<BidirectionalIterator>`. -/
abbrev valueType (_charT : Type) : Type := MatchResults

/-- `iterator_category` ([re.regiter.general]/1). -/
def iteratorCategory : String := "forward_iterator_tag"

/-- `iterator_concept` ([re.regiter.general]/1). -/
def iteratorConcept : String := "input_iterator_tag"

/-- Whether the iterator is the end-of-sequence iterator. -/
def isEnd : RegexIter charT M → Bool
  | .endOfSeq => true
  | .active _ => false

/-- `match[0]` of an active iterator. -/
def whole : RegexIter charT M → SubMatch
  | .endOfSeq => SubMatch.dummy
  | .active st => st.m.whole

/-- [re.regiter.general]/2: an iterator *holds a zero-length match* if
`match[0].matched == true` and `match[0].first == match[0].second`. -/
def holdsZeroLengthMatch : RegexIter charT M → Bool
  | .endOfSeq => false
  | .active st => st.m.whole.matched && st.m.whole.first == st.m.whole.second

/-- [re.regiter.deref]/1: `operator*` returns `match`. On an end-of-sequence
iterator the result is not defined; the model yields `noMatch`. -/
def deref (i : RegexIter charT M) : MatchResults :=
  match i with
  | .endOfSeq => MatchResults.noMatch
  | .active st => st.m

theorem deref_active (st : RegexIterActive charT M) : deref (active st) = st.m := rfl

/-- [re.regiter.deref]/2: `operator->` returns `addressof(match)`; modeled as
`none` for the end-of-sequence iterator, whose result is not defined. -/
def arrow (i : RegexIter charT M) : Option MatchResults :=
  match i with
  | .endOfSeq => none
  | .active st => some st.m

theorem arrow_active (st : RegexIterActive charT M) : arrow (active st) = some st.m := rfl

/-- The invariant satisfied by a `match_results` produced by a successful
search over `[start, stop)`: the whole match lies inside `[start, stop)`,
`prefix()` is `[start, m[0].first)` and `suffix()` is `[m[0].second, stop)`. -/
def MatchInRange (stop start : Nat) (m : MatchResults) : Prop :=
  start ≤ m.whole.first ∧ m.whole.first ≤ m.whole.second ∧ m.whole.second ≤ stop ∧
    m.pre.first = start ∧ m.pre.second = m.whole.first ∧ m.suf.first = m.whole.second ∧
    m.suf.second = stop ∧ m.whole.matched = true

/-- The facts a successful `regex_search(start, last, …, m)` gives about `m`. -/
theorem matchInRange_of_search (M : Matcher charT) (e : M.Regex) (flags : MatchFlagType)
    (t : List charT) (start : Nat) (m : MatchResults)
    (h : M.regexSearch e flags t start = .ok (some m)) (hstart : start ≤ t.length) :
    MatchInRange t.length start m := by
  obtain ⟨caps, hc, he⟩ := M.regexSearch_effects' t start h
  obtain ⟨_, _, hwhole, hwm, hpref, hpres, _, hsuf1, hsuf2, _, _⟩ := he
  obtain ⟨p, hp₁, hp₂, hp₃, _, _⟩ := M.searchFrom_some hc
  have hw := Matcher.whole_first_of_wf (M.matchAt_wf e flags t p caps hp₃)
  refine ⟨?_, ?_, ?_, hpref, hpres, ?_, hsuf2, hwm⟩
  · rw [hwhole, hw.1]; exact hp₁
  · rw [hwhole, hw.1]; exact hw.2.2
  · rw [hwhole]; exact hw.2.1
  · exact hsuf1

/-- [re.regiter.incr]/5: the adjustment of `match.prefix()` so that
`prefix().first` is the previous `match[0].second` ("it is unspecified how the
implementation makes these adjustments"). -/
def adjustMatch (prevSecond : Nat) (m : MatchResults) : MatchResults :=
  { m with pre := ⟨prevSecond, m.pre.second, prevSecond != m.pre.second⟩ }

theorem adjustMatch_whole (p : Nat) (m : MatchResults) : (adjustMatch p m).whole = m.whole := by
  simp [adjustMatch, MatchResults.whole, MatchResults.get, MatchResults.get?]

theorem adjustMatch_suf (p : Nat) (m : MatchResults) : (adjustMatch p m).suf = m.suf := rfl

theorem adjustMatch_pre_first (p : Nat) (m : MatchResults) : (adjustMatch p m).pre.first = p := rfl

theorem adjustMatch_pre_second (p : Nat) (m : MatchResults) :
    (adjustMatch p m).pre.second = m.pre.second := rfl

theorem adjustMatch_get (p : Nat) (m : MatchResults) (n : Nat) :
    (adjustMatch p m).get n = m.get n := by
  simp [adjustMatch, MatchResults.get, MatchResults.get?]

/-- Widening the prefix to start at `p` keeps a search result in range as long
as `p` is no later than the whole match. -/
theorem matchInRange_adjust (stop start p : Nat) (m : MatchResults) (h : MatchInRange stop start m)
    (hp2 : p ≤ m.whole.first) : MatchInRange stop p (adjustMatch p m) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  have e1 : (adjustMatch p m).pre.second = (adjustMatch p m).whole.first := by
    rw [adjustMatch_pre_second, adjustMatch_whole]; exact h₅
  have e2 : (adjustMatch p m).suf.first = (adjustMatch p m).whole.second := by
    rw [adjustMatch_suf, adjustMatch_whole]; exact h₆
  have e3 : (adjustMatch p m).suf.second = stop := by rw [adjustMatch_suf]; exact h₇
  have e4 : (adjustMatch p m).whole.matched = true := by rw [adjustMatch_whole]; exact h₈
  have e0 : p ≤ (adjustMatch p m).whole.first := by rw [adjustMatch_whole]; exact hp2
  have e5 : (adjustMatch p m).whole.first ≤ (adjustMatch p m).whole.second := by
    rw [adjustMatch_whole]; exact h₂
  have e6 : (adjustMatch p m).whole.second ≤ stop := by rw [adjustMatch_whole]; exact h₃
  exact ⟨e0, e5, e6, rfl, e1, e2, e3, e4⟩

variable {charT : Type} {M : Matcher charT}

/-! ## [re.regiter.cnstr] Constructors -/

/-- `regex_iterator()` ([re.regiter.cnstr]/1): constructs the end-of-sequence
iterator. -/
def default : RegexIter charT M := .endOfSeq

/-- `regex_iterator(a, b, re, m)` ([re.regiter.cnstr]/2): initializes `begin`,
`end`, `pregex`, `flags` and calls `regex_search(begin, end, match, *pregex,
flags)`; if that returns `false`, the iterator is the end-of-sequence
iterator. -/
def construct (s : List charT) (a b : Nat) (ptr : RegexPtr charT M)
    (flags : MatchFlagType) : RegexIter charT M :=
  match M.regexSearch ptr.regex flags (s.take b) a with
  | .ok (some m) => .active ⟨s, a, b, ptr, flags, m⟩
  | _ => .endOfSeq

theorem construct_active {s : List charT} {a b : Nat} {ptr : RegexPtr charT M} {flags : MatchFlagType}
    {st : RegexIterActive charT M} (h : construct s a b ptr flags = .active st) :
    M.regexSearch ptr.regex flags (s.take b) a = .ok (some st.m) ∧
      st = ⟨s, a, b, ptr, flags, st.m⟩ := by
  simp only [construct] at h
  cases hc : M.regexSearch ptr.regex flags (s.take b) a with
  | error err => rw [hc] at h; simp at h
  | ok o =>
    cases o with
    | none => rw [hc] at h; simp at h
    | some m =>
      rw [hc] at h; simp only [] at h; cases h
      exact ⟨rfl, rfl⟩

/-- A constructed non-end iterator holds the search result, which lies in
`[a, b)`. -/
theorem construct_active_inv {s : List charT} {a b : Nat} {ptr : RegexPtr charT M} {flags : MatchFlagType}
    {st : RegexIterActive charT M} (h : construct s a b ptr flags = .active st)
    (hab : a ≤ b) (hb : b ≤ s.length) : MatchInRange b a st.m := by
  obtain ⟨hs, _⟩ := construct_active h
  have ha : a ≤ (s.take b).length := by rw [List.length_take, Nat.min_eq_left hb]; exact hab
  have hmm := matchInRange_of_search M _ _ _ _ _ hs ha
  rw [List.length_take, Nat.min_eq_left hb] at hmm
  exact hmm

theorem construct_endOfSeq_iff {s : List charT} {a b : Nat} {ptr : RegexPtr charT M} {flags : MatchFlagType} :
    construct (M := M) s a b ptr flags = .endOfSeq ↔
      (M.regexSearch ptr.regex flags (s.take b) a = .ok .none ∨
        ∃ err, M.regexSearch ptr.regex flags (s.take b) a = .error err) := by
  simp only [construct]
  cases hc : M.regexSearch ptr.regex flags (s.take b) a with
  | error err => simp [hc]
  | ok o => cases o with | none => simp | some m => simp

/-! ## [re.regiter.comp] Comparisons -/

/-- [re.submatch]: `sub_match` `operator==` compares the matched sequences. -/
def subMatchEq [DecidableEq charT] (seq : List charT) (a : SubMatch) (seq' : List charT)
    (b : SubMatch) : Bool :=
  SubMatch.str seq a == SubMatch.str seq' b

/-- `operator==` ([re.regiter.comp]/1): `true` if both are end-of-sequence
iterators, or if `begin`, `end`, `pregex`, `flags` are equal and
`match[0] == right.m[0]`. -/
def eq [DecidableEq charT] (l r : RegexIter charT M) : Bool :=
  match l, r with
  | .endOfSeq, .endOfSeq => true
  | .endOfSeq, .active _ => false
  | .active _, .endOfSeq => false
  | .active a, .active b =>
    a.begin == b.begin && a.stop == b.stop && a.pregex.id == b.pregex.id &&
      a.flags == b.flags && subMatchEq a.seq a.m.whole b.seq b.m.whole

instance [DecidableEq charT] : BEq (RegexIter charT M) := ⟨fun l r => eq l r⟩

/-- `operator==(default_sentinel_t)`: `*this == regex_iterator()`. -/
def eqSentinel [DecidableEq charT] (i : RegexIter charT M) : Bool := eq i .endOfSeq

theorem eq_end_end [DecidableEq charT] : eq (M := M) .endOfSeq .endOfSeq = true := rfl

/-- An end-of-sequence iterator is not equal to a non-end-of-sequence one. -/
theorem eq_end_active [DecidableEq charT] (st : RegexIterActive charT M) :
    eq .endOfSeq (.active st) = false ∧ eq (.active st) .endOfSeq = false := ⟨rfl, rfl⟩

theorem eqSentinel_iff [DecidableEq charT] (i : RegexIter charT M) :
    eqSentinel i = true ↔ isEnd i = true := by
  cases i <;> simp [eqSentinel, isEnd, eq]

/-- Two non-end-of-sequence iterators constructed from the same arguments are
equal ([re.regiter.general]/1). -/
theorem eq_construct_same_args [DecidableEq charT] (s : List charT) (a b : Nat) (ptr : RegexPtr charT M)
    (flags : MatchFlagType) :
    eq (construct s a b ptr flags) (construct s a b ptr flags) = true := by
  simp only [construct]
  cases hc : M.regexSearch ptr.regex flags (s.take b) a with
  | error err => simp only [hc]; rfl
  | ok o =>
    cases o with
    | none => simp only [hc]; rfl
    | some m =>
      simp only [hc, eq, subMatchEq]
      simp

/-! ## [re.regiter.incr] Increment -/

/-- The search for a new match starting at `start` with `match_prev_avail`
set ([re.regiter.incr]/4), adjusting `prefix().first` to the previous
`match[0].second`. -/
def continueFrom (st : RegexIterActive charT M) (start : Nat) : RegexIter charT M :=
  match M.regexSearch st.pregex.regex (st.flags.or MatchFlagType.prevAvail) (st.seq.take st.stop) start with
  | .ok (some m) => .active ⟨st.seq, st.begin, st.stop, st.pregex, st.flags,
      adjustMatch st.m.whole.second m⟩
  | _ => .endOfSeq

theorem continueFrom_active {st st' : RegexIterActive charT M} {start : Nat}
    (h : continueFrom st start = .active st') :
    ∃ m, M.regexSearch st.pregex.regex (st.flags.or MatchFlagType.prevAvail) (st.seq.take st.stop) start
        = .ok (some m) ∧ st' = ⟨st.seq, st.begin, st.stop, st.pregex, st.flags,
          adjustMatch st.m.whole.second m⟩ := by
  simp only [continueFrom] at h
  cases hc : M.regexSearch st.pregex.regex (st.flags.or MatchFlagType.prevAvail) (st.seq.take st.stop) start with
  | error err => rw [hc] at h; simp at h
  | ok o =>
    cases o with
    | none => rw [hc] at h; simp at h
    | some m =>
      rw [hc] at h; simp only [] at h
      exact ⟨m, rfl, (RegexIter.active.inj h).symm⟩

/-- The outcome of a successful `operator++` ([re.regiter.incr]/1–5): the
members other than `match` are unchanged, the new `match` lies in
`[match[0].second, end)` with `prefix().first == ` the previous `match[0].second`,
and either the end of the match moved forward or the previous match was not
a zero-length match. -/
def IncrOutcome (st st' : RegexIterActive charT M) : Prop :=
  st'.seq = st.seq ∧ st'.begin = st.begin ∧ st'.stop = st.stop ∧ st'.pregex = st.pregex ∧
    st'.flags = st.flags ∧
    MatchInRange st.stop st.m.whole.second st'.m ∧
    (st'.m.whole.second > st.m.whole.second ∨
      ¬(st.m.whole.matched && st.m.whole.first == st.m.whole.second) = true)

/-- `operator++` ([re.regiter.incr]/1–4). -/
def incrActive (st : RegexIterActive charT M) : RegexIter charT M :=
  if holdsZeroLengthMatch (.active st) then
    if st.m.whole.second == st.stop then .endOfSeq
    else
      match M.regexSearch st.pregex.regex (st.flags.or MatchFlagType.notNull |>.or MatchFlagType.continuous)
        (st.seq.take st.stop) st.m.whole.second with
      | .ok (some m) => .active ⟨st.seq, st.begin, st.stop, st.pregex, st.flags,
          adjustMatch st.m.whole.second m⟩
      | _ => continueFrom st (st.m.whole.second + 1)
  else continueFrom st st.m.whole.second

/-- `operator++`. -/
def incr (i : RegexIter charT M) : RegexIter charT M :=
  match i with
  | .endOfSeq => .endOfSeq
  | .active st => incrActive st

/-- Every `regex_iterator` is either active or the end-of-sequence iterator. -/
theorem incr_cases (i : RegexIter charT M) : (∃ st, i = .active st) ∨ i = .endOfSeq := by
  cases i with
  | endOfSeq => exact Or.inr rfl
  | active st => exact Or.inl ⟨st, rfl⟩

/-- `operator++(int)` is defaulted: returns a copy of `*this` and increments. -/
def postIncr (i : RegexIter charT M) : RegexIter charT M × RegexIter charT M :=
  (i, incr i)

/-- [re.regiter.incr]/2: a zero-length match at `end` makes `operator++` yield
the end-of-sequence iterator. -/
theorem incrActive_zero_at_stop {st : RegexIterActive charT M}
    (hz : (st.m.whole.matched && st.m.whole.first == st.m.whole.second) = true)
    (h : st.m.whole.second = st.stop) : incrActive st = .endOfSeq := by
  simp only [incrActive, holdsZeroLengthMatch, hz, if_true]
  rw [h]
  simp

/-- Common part of every successful increment: the search was made from
`start ∈ [match[0].second, stop]` and the result `m` was adjusted. -/
theorem continue_step (st : RegexIterActive charT M) (start : Nat) (flags : MatchFlagType) (m : MatchResults)
    (hm : M.regexSearch st.pregex.regex flags (st.seq.take st.stop) start = .ok (some m))
    (hstop : st.stop ≤ st.seq.length) (hge : st.m.whole.second ≤ start) (hle : start ≤ st.stop) :
    MatchInRange st.stop st.m.whole.second (adjustMatch st.m.whole.second m) ∧
      start ≤ m.whole.first ∧ (adjustMatch st.m.whole.second m).whole = m.whole := by
  have hstart : start ≤ (st.seq.take st.stop).length := by
    rw [List.length_take, Nat.min_eq_left hstop]; exact hle
  have hmr := matchInRange_of_search M _ _ _ _ _ hm hstart
  rw [List.length_take, Nat.min_eq_left hstop] at hmr
  exact ⟨matchInRange_adjust _ _ _ _ hmr (Nat.le_trans hge hmr.1), hmr.1, adjustMatch_whole _ _⟩

/-- The whole match of a successful search starts at `start` when
`match_continuous` is set and is not zero-length when `match_not_null` is set. -/
theorem search_whole_not_null_continuous (M : Matcher charT) (e : M.Regex) (flags : MatchFlagType)
    (t : List charT) (start : Nat) (m : MatchResults)
    (hm : M.regexSearch e flags t start = .ok (some m))
    (hnn : flags.match_not_null = true) (hmc : flags.match_continuous = true) :
    m.whole.first = start ∧ start < m.whole.second := by
  obtain ⟨caps, hc, he⟩ := M.regexSearch_effects' t start hm
  obtain ⟨_, _, hwhole, _, _, _, _, _, _, _, _⟩ := he
  have hcont := M.regexSearch_continuous t start caps hc hmc
  have hn := M.regexSearch_not_null t start caps hc hnn
  rw [hcont] at hn
  rw [hwhole]
  exact ⟨hcont, hn⟩

/-- `match_not_null` after `flags | match_not_null | match_continuous`. -/
theorem or_notNull_continuous_nn (f : MatchFlagType) :
    (f.or MatchFlagType.notNull |>.or MatchFlagType.continuous).match_not_null = true := by
  simp [MatchFlagType.or, MatchFlagType.notNull]

/-- `match_continuous` after `flags | match_not_null | match_continuous`. -/
theorem or_notNull_continuous_mc (f : MatchFlagType) :
    (f.or MatchFlagType.notNull |>.or MatchFlagType.continuous).match_continuous = true := by
  simp [MatchFlagType.or, MatchFlagType.continuous]

/-- [re.regiter.incr]/3–5: a successful `operator++` on an active iterator
keeps `begin`, `end`, `pregex` and `flags`, places the new match inside
`[match[0].second, end)` with `prefix().first == ` the previous `match[0].second`,
and either advances `match[0].second` or the previous match was not a
zero-length match. -/
theorem incrActive_active {st st' : RegexIterActive charT M}
    (h : incrActive st = .active st') (hstop : st.stop ≤ st.seq.length)
    (hsecond : st.m.whole.second ≤ st.stop) : IncrOutcome st st' := by
  simp only [incrActive] at h
  by_cases hz : holdsZeroLengthMatch (.active st) = true
  · rw [if_pos hz] at h
    by_cases hs : st.m.whole.second == st.stop
    · rw [if_pos hs] at h; simp at h
    · rw [if_neg hs] at h
      have hlt : st.m.whole.second < st.stop := by
        rcases Nat.lt_or_ge st.m.whole.second st.stop with hlt | hge
        · exact hlt
        · have he : st.m.whole.second = st.stop := Nat.le_antisymm hsecond hge
          rw [he] at hs
          simp at hs
      cases hc : M.regexSearch st.pregex.regex (st.flags.or MatchFlagType.notNull |>.or MatchFlagType.continuous)
          (st.seq.take st.stop) st.m.whole.second with
      | error err =>
        rw [hc] at h; simp only [continueFrom] at h
        obtain ⟨m, hm, hst'⟩ := continueFrom_active h
        subst hst'
        have step := continue_step st (st.m.whole.second + 1) _ m hm hstop (by omega) (by omega)
        refine ⟨rfl, rfl, rfl, rfl, rfl, step.1, ?_⟩
        left
        dsimp only
        obtain ⟨a1, a2, a3, _, _, _, _, _⟩ := step.1
        rw [step.2.2] at a1 a2 a3
        rw [step.2.2]
        have h4 := step.2.1
        omega
      | ok o =>
        cases o with
        | none =>
          rw [hc] at h; simp only [continueFrom] at h
          obtain ⟨m, hm, hst'⟩ := continueFrom_active h
          subst hst'
          have step := continue_step st (st.m.whole.second + 1) _ m hm hstop (by omega) (by omega)
          refine ⟨rfl, rfl, rfl, rfl, rfl, step.1, ?_⟩
          left
          dsimp only
          obtain ⟨a1, a2, a3, _, _, _, _, _⟩ := step.1
          rw [step.2.2] at a1 a2 a3
          rw [step.2.2]
          have h4 := step.2.1
          omega
        | some m =>
          rw [hc] at h; simp only [] at h
          have step := continue_step st st.m.whole.second _ m hc hstop (Nat.le_refl _) hsecond
          obtain ⟨hf, hs⟩ := search_whole_not_null_continuous M _ _ _ _ _ hc (or_notNull_continuous_nn _)
            (or_notNull_continuous_mc _)
          have hst' : st' = ⟨st.seq, st.begin, st.stop, st.pregex, st.flags,
              adjustMatch st.m.whole.second m⟩ := (RegexIter.active.inj h).symm
          subst hst'
          refine ⟨rfl, rfl, rfl, rfl, rfl, step.1, ?_⟩
          left
          dsimp only
          rw [step.2.2]
          omega
  · rw [if_neg hz] at h
    obtain ⟨m, hm, hst'⟩ := continueFrom_active h
    subst hst'
    have step := continue_step st st.m.whole.second _ m hm hstop (Nat.le_refl _) hsecond
    refine ⟨rfl, rfl, rfl, rfl, rfl, step.1, ?_⟩
    right
    simp only [holdsZeroLengthMatch, Bool.not_eq_true'] at hz
    exact hz

/-- `operator++` on an active iterator: the outcome of a successful step. -/
theorem incr_active {st st' : RegexIterActive charT M} (h : incr (.active st) = .active st')
    (hstop : st.stop ≤ st.seq.length) (hsecond : st.m.whole.second ≤ st.stop) :
    IncrOutcome st st' := incrActive_active h hstop hsecond

/-! ### Termination: the measure of an iterator -/

/-- The measure of an active iterator: twice the distance from `match[0].second`
to `end`, plus one for a zero-length match and two otherwise. -/
def measure : RegexIter charT M → Nat
  | .endOfSeq => 0
  | .active st => 2 * (st.stop - st.m.whole.second) + (if holdsZeroLengthMatch (.active st) then 1 else 2)

theorem measure_pos_end : measure (RegexIter.endOfSeq (charT := charT) (M := M)) = 0 := rfl

theorem measure_active_pos (st : RegexIterActive charT M) : 0 < measure (.active st) := by
  simp only [measure]
  split <;> omega

/-- Arithmetic of the measure: a match ending at `a` with `b < a ≤ t` beats a
zero-length match ending at `b`. -/
theorem measure_lt_aux (a b t : Nat) (hb : b < a) (ha : a ≤ t) :
    2 * (t - a) + 2 < 2 * (t - b) + 1 := by omega

theorem measure_lt_aux₁ (a b t : Nat) (hb : b < a) (ha : a ≤ t) :
    2 * (t - a) + 1 < 2 * (t - b) + 1 := by omega

/-- Arithmetic of the measure: a match ending at `a` with `b < a ≤ t` beats one
ending at `b` when both are non-empty. -/
theorem measure_lt_aux' (a b t : Nat) (hb : b ≤ a) (ha : a ≤ t) :
    2 * (t - a) + 1 < 2 * (t - b) + 2 := by omega

/-- Arithmetic of the measure: two non-empty matches, the later one ends
strictly later. -/
theorem measure_lt_aux'' (a b t : Nat) (hb : b < a) (ha : a ≤ t) :
    2 * (t - a) + 2 < 2 * (t - b) + 2 := by omega

/-- [re.regiter.incr]/3–4: every successful `operator++` strictly decreases the
measure, so iteration terminates. -/
theorem incr_measure_lt {st st' : RegexIterActive charT M} (h : incrActive st = .active st')
    (hstop : st.stop ≤ st.seq.length) (hsecond : st.m.whole.second ≤ st.stop) :
    measure (.active st') < measure (.active st) := by
  obtain ⟨_, _, hs3, _, _, hr, hdisj⟩ := incrActive_active h hstop hsecond
  simp only [measure]
  rw [hs3]
  by_cases hz : holdsZeroLengthMatch (.active st) = true
  · rw [if_pos hz]
    -- After a zero-length match the next match ends strictly later.
    have hgt : st'.m.whole.second > st.m.whole.second := by
      rcases hdisj with hgt | hnz
      · exact hgt
      · exact absurd hz (by simpa only [holdsZeroLengthMatch] using hnz)
    split
    · exact measure_lt_aux₁ _ _ _ hgt hr.2.2.1
    · exact measure_lt_aux _ _ _ hgt hr.2.2.1
  · rw [if_neg hz]
    by_cases hz' : holdsZeroLengthMatch (.active st') = true
    · rw [if_pos hz']
      -- A zero-length match after a non-empty one: the end does not move back.
      exact measure_lt_aux' _ _ _ (Nat.le_trans hr.1 hr.2.1) hr.2.2.1
    · rw [if_neg hz']
      -- Two non-empty matches: the next one ends strictly later.
      have hne : st'.m.whole.first ≠ st'.m.whole.second := by
        intro he
        apply hz'
        simp only [holdsZeroLengthMatch, he, hr.2.2.2.2]
        simp
      have hgt : st'.m.whole.second > st.m.whole.second := by
        refine Nat.lt_of_le_of_ne (Nat.le_trans hr.1 hr.2.1) ?_
        intro h
        have h1 := hr.1
        have h2 := hr.2.1
        rw [← h] at h2
        exact hne (h ▸ Nat.le_antisymm h2 h1)
      exact measure_lt_aux'' _ _ _ hgt hr.2.2.1

/-- The invariant carried by every reachable non-end iterator: `end` is within
the sequence and `match` lies in `[begin, end)`. -/
def Inv : RegexIter charT M → Prop
  | .endOfSeq => True
  | .active st => st.stop ≤ st.seq.length ∧ st.m.whole.second ≤ st.stop

theorem Inv_incr {st : RegexIterActive charT M} (h : Inv (.active st)) : Inv (incr (.active st)) := by
  obtain ⟨hstop, hinv⟩ := h
  simp only [incr]
  cases hi : incrActive st with
  | endOfSeq => trivial
  | active st' =>
    obtain ⟨hs1, _, hs3, _, _, hr, _⟩ := incrActive_active hi hstop hinv
    rw [← hs3, ← hs1] at hstop
    refine ⟨hstop, ?_⟩
    rw [hs3]
    exact hr.2.2.1

/-- Every constructed non-end iterator satisfies `Inv`. -/
theorem Inv_construct {s : List charT} {a b : Nat} {ptr : RegexPtr charT M} {flags : MatchFlagType}
    {st : RegexIterActive charT M} (h : construct s a b ptr flags = .active st) (hab : a ≤ b)
    (hb : b ≤ s.length) : Inv (.active st) := by
  obtain ⟨hs, hst⟩ := construct_active h
  have ha : a ≤ (s.take b).length := by
    rw [List.length_take, Nat.min_eq_left hb]; exact hab
  have hm := matchInRange_of_search M _ _ _ _ _ hs ha
  rw [List.length_take, Nat.min_eq_left hb] at hm
  simp only [Inv]
  rw [hst]
  exact ⟨hb, hm.2.2.1⟩

theorem measure_incr_lt {st : RegexIterActive charT M} (h : Inv (.active st)) :
    measure (incr (.active st)) < measure (.active st) := by
  obtain ⟨hstop, hinv⟩ := h
  simp only [incr]
  cases hi : incrActive st with
  | endOfSeq => exact measure_active_pos st
  | active st' => exact incr_measure_lt hi hstop hinv

/-- The sequence of matches produced by repeated `operator++`, with fuel.
Well-founded on `measure`. -/
def iterMatches : (i : RegexIter charT M) → Inv i → Nat → List MatchResults
  | .endOfSeq, _, _ => []
  | .active _, _, 0 => []
  | .active st, h, f + 1 => st.m :: iterMatches (incr (.active st)) (Inv_incr h) f
  termination_by i _ _ => measure i
  decreasing_by
    · exact measure_incr_lt h

end RegexIter
