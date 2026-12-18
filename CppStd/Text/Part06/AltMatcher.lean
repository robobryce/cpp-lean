import CppStd.Text.Part06.Replace
import CppStd.Text.Part06.IterConcept

/-!
# A concrete match engine and executable checks

The finite state machine of a `basic_regex` is an oracle (`Matcher`) in this
unit because the draft delegates its behavior to ECMA-262 ([re.grammar]/14).
This file instantiates the oracle with a concrete engine — an alternation of
literal strings, tried in order — so that the examples of [re.alg.match]/3 and
the notes of [re.tokiter.general] can be evaluated: the example of
[re.alg.match]/3 and the field splitting of [re.tokiter.general]/2 are checked
with `#guard`.
-/

namespace CppStd.Text.Part06

/-! ## An engine for alternations of literals -/

/-- The regular expressions understood by `altMatcher`: a list of literal
alternatives, tried in order (ECMA-262's ordered-choice semantics); the
empty list matches nothing. -/
abbrev AltRegex (charT : Type) := List (List charT)

/-- The literal `a` matches `s` at position `p` (and only there): `s` has
`a` as a prefix starting at `p`, and `p` is a position of `s` (so an empty
literal matches at each position of `[0, s.length]` only). -/
def matchesAt {charT : Type} (s a : List charT) (p : Nat) : Prop :=
  p ≤ s.length ∧ (s.drop p).take a.length = a

instance {charT : Type} [DecidableEq charT] (s a : List charT) (p : Nat) : Decidable (matchesAt s a p) := by
  unfold matchesAt
  infer_instance

/-- The first alternative of `e` that matches `s` at `p`, in order. -/
def firstAlt [DecidableEq charT] : AltRegex charT → List charT → Nat → Option (List charT)
  | [], _, _ => none
  | a :: as, s, p => if matchesAt s a p then some a else firstAlt as s p

theorem firstAlt_mem {charT : Type} [DecidableEq charT] {e : AltRegex charT} {s : List charT} {p : Nat}
    {a : List charT} (h : firstAlt e s p = some a) : a ∈ e ∧ matchesAt s a p := by
  induction e with
  | nil => simp [firstAlt] at h
  | cons b bs ih =>
    simp only [firstAlt] at h
    by_cases hb : matchesAt s b p
    · rw [ite_eq_left hb] at h
      have hba : b = a := Option.some.inj h
      subst hba
      exact ⟨List.mem_cons_self, hb⟩
    · rw [ite_eq_right hb] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- A literal that matches at `p` has length at most the number of characters
from `p` to the end of `s`. -/
theorem matchesAt_length {charT : Type} {s a : List charT} {p : Nat} (h : matchesAt s a p) :
    p ≤ s.length ∧ p + a.length ≤ s.length := by
  obtain ⟨h0, h1⟩ := h
  have h2 : ((s.drop p).take a.length).length = a.length := by rw [h1]
  rw [List.length_take, List.length_drop] at h2
  omega

/-- A concrete `Matcher`: each `basic_regex` is an alternation of literals;
a match attempt at `p` is the first alternative that matches at `p` and has no
capturing sub-expressions; a whole-sequence attempt is the first alternative
equal to the sequence. -/
def altMatcher [DecidableEq charT] : Matcher charT where
  Regex := AltRegex charT
  markCount _ := 0
  matchAt e _ s p := .ok ((firstAlt e s p).map fun a => [⟨p, p + a.length, true⟩])
  matchWhole e _ s :=
    .ok ((List.find? (fun a : List charT => a == s) e).map fun _ => [⟨0, s.length, true⟩])
  matchAt_wf e flags s p caps := by
    intro h
    cases hf : firstAlt e s p with
    | none => rw [hf] at h; simp at h
    | some a =>
      obtain ⟨_, hm⟩ := firstAlt_mem hf
      obtain ⟨h1, h2⟩ := matchesAt_length hm
      rw [hf] at h
      simp only [Option.map_some] at h
      have hc : caps = [⟨p, p + a.length, true⟩] := (Option.some.inj (Except.ok.inj h)).symm
      subst hc
      refine ⟨rfl, h1, ⟨p + a.length, Nat.le_add_right _ _, h2, rfl⟩, ?_⟩
      intro n hn₀ hn
      rw [List.length_singleton] at hn
      omega
  matchWhole_wf e flags s caps := by
    intro h
    cases hf : List.find? (fun a : List charT => a == s) e with
    | none => rw [hf] at h; simp at h
    | some a =>
      rw [hf] at h
      simp only [Option.map_some] at h
      have hc : caps = [⟨0, s.length, true⟩] := (Option.some.inj (Except.ok.inj h)).symm
      subst hc
      refine ⟨⟨rfl, Nat.zero_le _, ⟨s.length, Nat.zero_le _, Nat.le_refl _, rfl⟩, ?_⟩, rfl⟩
      intro n hn₀ hn
      rw [List.length_singleton] at hn
      omega
  matchAt_throws e flags s p err := by
    intro h
    cases hf : firstAlt e s p with
    | none => rw [hf] at h; simp at h
    | some a => rw [hf] at h; simp at h
  matchWhole_throws e flags s err := by
    intro h
    cases hf : List.find? (fun a : List charT => a == s) e with
    | none => rw [hf] at h; simp at h
    | some a => rw [hf] at h; simp at h

/-- The attempts of `altMatcher` at a position. -/
theorem altMatcher_matchAt [DecidableEq charT] (e : AltRegex charT) (flags : MatchFlagType) (s : List charT)
    (p : Nat) : altMatcher.matchAt e flags s p =
      .ok ((firstAlt e s p).map fun a => [⟨p, p + a.length, true⟩]) := rfl

/-- The whole-sequence attempts of `altMatcher`. -/
theorem altMatcher_matchWhole [DecidableEq charT] (e : AltRegex charT) (flags : MatchFlagType) (s : List charT) :
    altMatcher.matchWhole e flags s =
      .ok ((List.find? (fun a : List charT => a == s) e).map fun _ => [⟨0, s.length, true⟩]) := rfl

/-- `altMatcher` has no capturing sub-expressions. -/
theorem altMatcher_markCount [DecidableEq charT] (e : AltRegex charT) : altMatcher.markCount e = 0 := rfl

namespace AltExample

/-! ## The example of [re.alg.match]/3 -/

/-- The regular expression `"Get|GetValue"` of the example. -/
def re : AltRegex Char := ["Get".toList, "GetValue".toList]

/- `regex_search("GetValue", m, re)` returns `true` and `m[0]` is `"Get"`:
the first alternative wins at position 0. -/
#guard altMatcher.regexSearch re {} "GetValue".toList 0 == .ok (some (Matcher.searchResult 0 8 [⟨0, 3, true⟩]))

/- `regex_match("GetValue", m, re)` returns `true` and `m[0]` is `"GetValue"`:
only matches of the entire sequence are considered, so the first alternative
is skipped. -/
#guard altMatcher.regexMatch re {} "GetValue".toList == .ok (some (Matcher.matchResult 8 [⟨0, 8, true⟩]))

/- `regex_search("GetValues", m, re)` returns `true` and `m[0]` is `"Get"`. -/
#guard altMatcher.regexSearch re {} "GetValues".toList 0 == .ok (some (Matcher.searchResult 0 9 [⟨0, 3, true⟩]))

/- `regex_match("GetValues", m, re)` returns `false`. -/
#guard altMatcher.regexMatch re {} "GetValues".toList == .ok none

/-- The state of `m` after the `regex_search` of the example: `m[0]` is
`"Get"`, `m.prefix()` is empty and `m.suffix()` is `"Value"`. -/
example : (MatchResults.str "GetValue".toList (Matcher.searchResult 0 8 [⟨0, 3, true⟩]) 0) = "Get".toList := rfl
example : MatchResults.suf (Matcher.searchResult 0 8 [⟨0, 3, true⟩]) = ⟨3, 8, true⟩ := rfl

/-! ## Token iteration: field splitting ([re.tokiter.general]/2, /4, /8) -/

/-- The regular expression `"X"` and the sequence `"aXbXc"`. -/
def ptrX : RegexPtr Char altMatcher := ⟨0, ["X".toList]⟩

/- With `submatch = 0` the token iterator enumerates `match[0]` of each match. -/
#guard TokIter.tokens (TokIter.construct "aXbXc".toList 0 5 ptrX {} [0]) ==
    [⟨1, 2, true⟩, ⟨3, 4, true⟩]

/- With `submatch = -1` the iterator performs field splitting ([re.tokiter.general]/2):
it enumerates the sections that do not match, the last being the suffix
iterator of /4, whose `suffix.first` is the end of the last match and whose
`suffix.second` is the end of the sequence (note /8). -/
#guard TokIter.tokens (TokIter.construct "aXbXc".toList 0 5 ptrX {} [-1]) ==
    [⟨0, 1, true⟩, ⟨2, 3, true⟩, ⟨4, 5, true⟩]

/- After one step the iterator holds the prefix of the second match `"b"`,
and after two steps it is the suffix iterator whose value is the final
sequence `"c"` ([re.tokiter.general]/4, /7, /8). -/
#guard TokIter.deref (TokIter.incr (TokIter.construct "aXbXc".toList 0 5 ptrX {} [-1])) == ⟨2, 3, true⟩
#guard TokIter.incr (TokIter.incr (TokIter.construct "aXbXc".toList 0 5 ptrX {} [-1])) ==
    TokIter.suffix "aXbXc".toList ⟨4, 5, true⟩ (M := altMatcher)

example : TokIter.tokens (M := altMatcher) (TokIter.suffix "aXbXc".toList ⟨4, 5, true⟩) = [⟨4, 5, true⟩] :=
  TokIter.tokens_suffix _ _

/- If the final sequence would be empty, no suffix iterator is produced
([re.tokiter.general]/4: "provided that this would not be an empty
sub-expression"). -/
#guard TokIter.tokens (TokIter.construct "aX".toList 0 2 ptrX {} [-1]) == [⟨0, 1, true⟩]

/- With `submatches = {-1, 0}` the iterator interleaves `prefix()` and
`match[0]` for each match; the concatenation of all values is the sequence
(`tokens_construct_interleave`). -/
#guard List.flatMap (SubMatch.str "aXbXc".toList) (TokIter.tokens (TokIter.construct "aXbXc".toList 0 5 ptrX {} [-1, 0])) ==
    "aXbXc".toList

/- Two token iterators constructed from the same arguments are equal
([re.tokiter.general]/6). -/
#guard TokIter.eq (TokIter.construct "aXbXc".toList 0 5 ptrX {} [-1])
    (TokIter.construct "aXbXc".toList 0 5 ptrX {} [-1]) == true

/- An end-of-sequence iterator is not equal to a non-end-of-sequence iterator,
and the default constructor is the end-of-sequence iterator ([re.tokiter.general]/5, /6). -/
#guard TokIter.eq (TokIter.construct "aXbXc".toList 0 5 ptrX {} [-1]) TokIter.default == false
#guard TokIter.eqSentinel (TokIter.construct "bX".toList 0 2 ptrX {} [-1]) == false

end AltExample

/-! ## Notes of [re.tokiter.general] as theorems -/

/-- [re.tokiter.general]/4 and /8 (note): when `operator++` reaches the end of
the sequence while enumerating the sub-expression with index `-1`, the suffix
iterator's `suffix` has `matched == true`, its `first` is the end of the last
match (`match[0].second`) and its `second` the end of the target sequence; its
value is the final sequence, which is non-empty. -/
theorem suffixIterator_of_incr {M : Matcher charT} {p : RegexIterActive charT M} {r : SubMatch} {n : Nat}
    {subs : List Int} (hnext : ¬ n + 1 < subs.length)
    (hp : RegexIter.incr (.active p) = .endOfSeq) (hc : subs.contains (-1) = true)
    (hm : RegexIter.MatchInRange p.stop p.begin p.m) (hl : ¬ SubMatch.zeroLength p.m.suf = true) :
    TokIter.incr (.active p r n subs) = .suffix p.seq ⟨p.m.whole.second, p.stop, true⟩ ∧
      SubMatch.str p.seq (TokIter.deref (TokIter.incr (.active p r n subs))) =
        (p.seq.drop p.m.whole.second).take (p.stop - p.m.whole.second) ∧
      SubMatch.length (TokIter.deref (TokIter.incr (.active p r n subs))) = p.stop - p.m.whole.second ∧
      SubMatch.zeroLength (TokIter.deref (TokIter.incr (.active p r n subs))) = false := by
  obtain ⟨_, _, _, _, hpre, hsuf1, hsuf2, _⟩ := hm
  have h1 : TokIter.incr (.active p r n subs) = .suffix p.seq ⟨p.m.suf.first, p.m.suf.second, true⟩ :=
    TokIter.incr_suffix_after hnext hp hc hl
  rw [h1, hsuf1, hsuf2]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [TokIter.deref, SubMatch.length]
  · simp only [TokIter.deref, SubMatch.zeroLength, beq_eq_false_iff_ne]
    rw [← hsuf1, ← hsuf2]
    intro heq
    apply hl
    simp only [SubMatch.zeroLength, heq]
    exact beq_self_eq_true _

/-- [re.tokiter.general]/5: `operator*` on an end-of-sequence iterator is not
defined (the model yields the dummy); for any other iterator value
`operator*` returns `*result` and `operator->` the address of that value. -/
theorem deref_arrow_of_not_end (i : TokIter charT M) (h : ¬ i.isEnd = true) :
    TokIter.arrow i = some (TokIter.deref i) := by
  cases i with
  | endOfSeq => simp [TokIter.isEnd] at h
  | active p r n subs => rfl
  | suffix s suf => rfl

/-- [re.tokiter.general]/6: two non-end-of-sequence token iterators constructed
from the same arguments are equal, and the end-of-sequence iterator equals
only itself. -/
theorem eq_construct_same_args [DecidableEq charT] (M : Matcher charT) (s : List charT) (a b : Nat)
    (ptr : RegexPtr charT M) (flags : MatchFlagType) (subs : List Int) :
    TokIter.eq (M := M) (TokIter.construct s a b ptr flags subs) (TokIter.construct s a b ptr flags subs) = true := by
  rcases TokIter.construct_cases s a b ptr flags subs with ⟨st, h⟩ | h | h
  · rw [h, TokIter.eq_active_active]
    simp [RegexIter.eq, RegexIter.subMatchEq]
  · rw [h, TokIter.eq_suffix_suffix]
    simp
  · rw [h, TokIter.eq_end_end]

end CppStd.Text.Part06
