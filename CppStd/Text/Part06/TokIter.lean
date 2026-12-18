import CppStd.Text.Part06.RegIter

/-!
# [re.tokiter]: class template `regex_token_iterator`

The state of a `regex_token_iterator<BidirectionalIterator, charT, traits>` is
modeled inductively ([re.tokiter.general]/1): the end-of-sequence iterator, a
*suffix iterator* holding the final sequence of characters, or an active
iterator holding `position` (a `regex_iterator`), `result`, `N` and `subs`.
-/

namespace CppStd.Text.Part06

variable {charT : Type} {M : Matcher charT}

/-- [re.tokiter.cnstr]/2: every value in `subs` is `>= -1`. -/
def SubsValid (subs : List Int) : Prop := ∀ i, i ∈ subs → -1 ≤ i

theorem subsValid_singleton (i : Int) (h : -1 ≤ i) : SubsValid [i] := by
  intro j hj
  simp only [List.mem_singleton] at hj
  rw [hj]; exact h

theorem subsValid_interleave : SubsValid [-1, 0] := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi
  · rw [hi]; decide
  · rw [hi]; decide

/-- The suffix iterator's `suffix` member for the range `[a, b)`. -/
def suffixOf (a b : Nat) : SubMatch := ⟨a, b, true⟩

/-- State of a `regex_token_iterator`. -/
inductive TokIter (charT : Type) (M : Matcher charT) where
  /-- The end-of-sequence iterator. -/
  | endOfSeq : TokIter charT M
  /-- An iterator holding a `position_iterator`, the current `result`, `N`
  and `subs`. -/
  | active (position : RegexIterActive charT M) (result : SubMatch) (n : Nat) (subs : List Int) :
    TokIter charT M
  /-- A suffix iterator ([re.tokiter.general]/2): `result` points at `suffix`,
  whose `matched` is `true`, `first` is the end of the last match and `second`
  the end of the target sequence `seq`. -/
  | suffix (seq : List charT) (suf : SubMatch) : TokIter charT M

namespace TokIter

/-! ## [re.tokiter.general] General -/

/-- `value_type` ([re.tokiter.general]/1). -/
abbrev valueType (_charT : Type) : Type := SubMatch

/-- `iterator_category` ([re.tokiter.general]/1). -/
def iteratorCategory : String := "forward_iterator_tag"

/-- `iterator_concept` ([re.tokiter.general]/1). -/
def iteratorConcept : String := "input_iterator_tag"

/-- [re.tokiter.general]/3: the *current match* is `(*position).prefix()` if
`subs[N] == -1`, and `(*position)[subs[N]]` otherwise. -/
def currentMatch (p : RegexIterActive charT M) (subs : List Int) (n : Nat) : SubMatch :=
  match subs[n]? with
  | some i => if i == -1 then p.m.pre else p.m.get i.toNat
  | none => SubMatch.dummy

theorem currentMatch_neg_one (p : RegexIterActive charT M) (subs : List Int) (n : Nat)
    (h : subs[n]? = some (-1)) : currentMatch p subs n = p.m.pre := by
  simp [currentMatch, h]

theorem currentMatch_interleave_zero (p : RegexIterActive charT M) :
    currentMatch p [-1, 0] 0 = p.m.pre := currentMatch_neg_one p _ _ rfl

theorem currentMatch_interleave_one (p : RegexIterActive charT M) :
    currentMatch p [-1, 0] 1 = p.m.whole := by
  simp only [currentMatch, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Int.ofNat_zero, beq_self_eq_true, if_pos rfl]
  rfl

/-- `operator*` ([re.tokiter.deref]/1): `*result`. -/
def deref : TokIter charT M → SubMatch
  | .endOfSeq => SubMatch.dummy
  | .active _ r _ _ => r
  | .suffix _ suf => suf

theorem deref_active (p : RegexIterActive charT M) (r : SubMatch) (n : Nat) (subs : List Int) :
    deref (.active p r n subs) = r := rfl

theorem deref_suffix (s : List charT) (suf : SubMatch) : deref (M := M) (.suffix s suf) = suf := rfl

/-- `operator->` ([re.tokiter.deref]/2): `result`. -/
def arrow : TokIter charT M → Option SubMatch
  | .endOfSeq => none
  | .active _ r _ _ => some r
  | .suffix _ suf => some suf

theorem arrow_active (p : RegexIterActive charT M) (r : SubMatch) (n : Nat) (subs : List Int) :
    arrow (.active p r n subs) = some r := rfl

theorem arrow_suffix (s : List charT) (suf : SubMatch) : arrow (M := M) (.suffix s suf) = some suf := rfl

/-- Whether the iterator is the end-of-sequence iterator. -/
def isEnd : TokIter charT M → Bool
  | .endOfSeq => true
  | _ => false

theorem deref_eq_arrow (i : TokIter charT M) (h : ¬ i.isEnd) : (arrow i).getD SubMatch.dummy = deref i := by
  cases i with
  | endOfSeq => simp [isEnd] at h
  | active p r n subs => rfl
  | suffix s suf => rfl

/-! ## [re.tokiter.cnstr] Constructors -/

/-- `regex_token_iterator()` ([re.tokiter.cnstr]/1): the end-of-sequence
iterator. -/
def default : TokIter charT M := .endOfSeq

/-- `regex_token_iterator(a, b, re, submatches, m)` ([re.tokiter.cnstr]/2–3):
sets `N` to 0 and `position` to `position_iterator(a, b, re, m)`. If
`position` is not an end-of-sequence iterator, `result` is the address of the
current match; otherwise, if any value in `subs` is `-1`, `*this` is a suffix
iterator for `[a, b)`; otherwise `*this` is the end-of-sequence iterator. -/
def construct (s : List charT) (a b : Nat) (ptr : RegexPtr charT M) (flags : MatchFlagType)
    (subs : List Int) : TokIter charT M :=
  match RegexIter.construct s a b ptr flags with
  | .active st => .active st (currentMatch st subs 0) 0 subs
  | .endOfSeq =>
    if subs.contains (-1) then .suffix s (suffixOf a b) else .endOfSeq

theorem construct_active {s : List charT} {a b : Nat} {ptr : RegexPtr charT M} {flags : MatchFlagType}
    {subs : List Int} {st : RegexIterActive charT M} (hp : RegexIter.construct s a b ptr flags = .active st) :
    construct s a b ptr flags subs = .active st (currentMatch st subs 0) 0 subs := by
  simp only [construct, hp]

theorem construct_suffix {s : List charT} {a b : Nat} {ptr : RegexPtr charT M} {flags : MatchFlagType}
    {subs : List Int} (hp : RegexIter.construct s a b ptr flags = .endOfSeq)
    (hc : subs.contains (-1) = true) : construct s a b ptr flags subs = .suffix s (suffixOf a b) := by
  simp only [construct, hp, hc, if_true]

theorem construct_endOfSeq {s : List charT} {a b : Nat} {ptr : RegexPtr charT M} {flags : MatchFlagType}
    {subs : List Int} (hp : RegexIter.construct s a b ptr flags = .endOfSeq)
    (hc : ¬ subs.contains (-1) = true) : construct s a b ptr flags subs = .endOfSeq := by
  simp only [construct, hp]
  rw [if_neg hc]

/-- The only possible outcomes of the constructor. -/
theorem construct_cases (s : List charT) (a b : Nat) (ptr : RegexPtr charT M) (flags : MatchFlagType)
    (subs : List Int) :
    (∃ st, construct s a b ptr flags subs = .active st (currentMatch st subs 0) 0 subs) ∨
      construct s a b ptr flags subs = .suffix s (suffixOf a b) ∨
      construct s a b ptr flags subs = .endOfSeq := by
  simp only [construct]
  cases hp : RegexIter.construct s a b ptr flags with
  | active st => exact Or.inl ⟨st, rfl⟩
  | endOfSeq =>
    by_cases hc : subs.contains (-1) = true
    · rw [if_pos hc]; exact Or.inr (Or.inl rfl)
    · rw [if_neg hc]; exact Or.inr (Or.inr rfl)

/-! ## [re.tokiter.comp] Comparisons -/

/-- `operator==` ([re.tokiter.comp]/1). -/
def eq [DecidableEq charT] : TokIter charT M → TokIter charT M → Bool
  | .endOfSeq, .endOfSeq => true
  | .suffix _ a, .suffix _ b => a == b
  | .active pl _ nl subsl, .active pr _ nr subsr =>
    RegexIter.eq (M := M) (.active pl) (.active pr) && (nl == nr) && (subsl == subsr)
  | _, _ => false

instance [DecidableEq charT] : BEq (TokIter charT M) := ⟨fun l r => eq (M := M) l r⟩

theorem eq_end_end [DecidableEq charT] : eq (M := M) .endOfSeq .endOfSeq = true := rfl

theorem eq_suffix_suffix [DecidableEq charT] (s : List charT) (a b : SubMatch) :
    eq (M := M) (.suffix s a) (.suffix s b) = (a == b) := rfl

/-- An end-of-sequence iterator equals no other iterator. -/
theorem eq_end_ne [DecidableEq charT] (i : TokIter charT M) (h : ¬ i.isEnd) :
    eq (M := M) .endOfSeq i = false ∧ eq (M := M) i .endOfSeq = false := by
  cases i with
  | endOfSeq => simp [isEnd] at h
  | active p r n subs => exact ⟨rfl, rfl⟩
  | suffix s suf => exact ⟨rfl, rfl⟩

/-- A suffix iterator is equal only to a suffix iterator with the same `suffix`. -/
theorem eq_suffix_ne [DecidableEq charT] (s : List charT) (a : SubMatch) (i : TokIter charT M)
    (h : ¬ i.isEnd) (hs : ∀ s' b, i ≠ .suffix s' b) :
    eq (M := M) (.suffix s a) i = false ∧ eq (M := M) i (.suffix s a) = false := by
  cases i with
  | endOfSeq => simp [isEnd] at h
  | active p r n subs => exact ⟨rfl, rfl⟩
  | suffix s' b => exact absurd rfl (hs s' b)

/-- Two active iterators are equal iff `position`, `N` and `subs` are equal. -/
theorem eq_active_active [DecidableEq charT] (pl pr : RegexIterActive charT M) (rl rr : SubMatch)
    (nl nr : Nat) (subsl subsr : List Int) :
    eq (M := M) (.active pl rl nl subsl) (.active pr rr nr subsr) =
      (RegexIter.eq (M := M) (.active pl) (.active pr) && (nl == nr) && (subsl == subsr)) := rfl

/-- `operator==(default_sentinel_t)`: `*this == regex_token_iterator()`. -/
def eqSentinel [DecidableEq charT] (i : TokIter charT M) : Bool := eq (M := M) i .endOfSeq

theorem eqSentinel_iff [DecidableEq charT] (i : TokIter charT M) : eqSentinel (M := M) i = true ↔ isEnd i = true := by
  cases i <;> simp [eqSentinel, isEnd, eq]

/-! ## [re.tokiter.incr] Increment -/

/-- `operator++` ([re.tokiter.incr]/1–6). -/
def incr : TokIter charT M → TokIter charT M
  | .endOfSeq => .endOfSeq
  | .suffix _ _ => .endOfSeq
  | .active p r n subs =>
    if n + 1 < subs.length then
      .active p (currentMatch p subs (n + 1)) (n + 1) subs
    else
      match RegexIter.incr (.active p) with
      | .active p' => .active p' (currentMatch p' subs 0) 0 subs
      | .endOfSeq =>
        if subs.contains (-1) && !SubMatch.zeroLength p.m.suf then
          .suffix p.seq ⟨p.m.suf.first, p.m.suf.second, true⟩
        else .endOfSeq

/-- `operator++(int)` is defaulted: returns a copy of `*this` and increments. -/
def postIncr (i : TokIter charT M) : TokIter charT M × TokIter charT M := (i, incr i)

/-- [re.tokiter.incr]/2: a suffix iterator increments to the end-of-sequence
iterator. -/
theorem incr_suffix (s : List charT) (suf : SubMatch) : incr (M := M) (.suffix s suf) = .endOfSeq := rfl

theorem incr_endOfSeq : incr (M := M) .endOfSeq = .endOfSeq := rfl

/-- [re.tokiter.incr]/3: if `N + 1 < subs.size()`, `N` is incremented and
`result` is the address of the current match. -/
theorem incr_next_sub {p : RegexIterActive charT M} {r : SubMatch} {n : Nat} {subs : List Int}
    (h : n + 1 < subs.length) :
    incr (.active p r n subs) = .active p (currentMatch p subs (n + 1)) (n + 1) subs := by
  simp only [incr, if_pos h]

/-- [re.tokiter.incr]/4: otherwise `N` is set to 0 and `position` incremented;
if the new position is not the end-of-sequence iterator, `result` is the
address of the current match. -/
theorem incr_advance {p : RegexIterActive charT M} {r : SubMatch} {n : Nat} {subs : List Int}
    (h : ¬ n + 1 < subs.length) {p' : RegexIterActive charT M}
    (hp : RegexIter.incr (.active p) = .active p') :
    incr (.active p r n subs) = .active p' (currentMatch p' subs 0) 0 subs := by
  simp only [incr, if_neg h, hp]

/-- [re.tokiter.incr]/5: if the new position is the end-of-sequence iterator,
`subs` contains `-1` and the previous `suffix()` is non-empty, `*this` becomes
a suffix iterator for `prev->suffix()`. -/
theorem incr_suffix_after {p : RegexIterActive charT M} {r : SubMatch} {n : Nat} {subs : List Int}
    (h : ¬ n + 1 < subs.length) (hp : RegexIter.incr (.active p) = .endOfSeq)
    (hc : subs.contains (-1) = true) (hl : ¬ SubMatch.zeroLength p.m.suf = true) :
    incr (.active p r n subs) = .suffix p.seq ⟨p.m.suf.first, p.m.suf.second, true⟩ := by
  simp only [incr, if_neg h, hp, hl, Bool.not_true, Bool.and_true, hc]
  simp

/-- [re.tokiter.incr]/6: otherwise `*this` becomes the end-of-sequence iterator. -/
theorem incr_end_after {p : RegexIterActive charT M} {r : SubMatch} {n : Nat} {subs : List Int}
    (h : ¬ n + 1 < subs.length) (hp : RegexIter.incr (.active p) = .endOfSeq)
    (hc : ¬ (subs.contains (-1) && !SubMatch.zeroLength p.m.suf) = true) :
    incr (.active p r n subs) = .endOfSeq := by
  simp only [incr, if_neg h, hp, hc]
  rfl

/-- The invariant of a reachable active iterator: `position` satisfies the
`regex_iterator` invariant and `N ≤ subs.size()`. -/
abbrev TokInv : TokIter charT M → Prop
  | .endOfSeq => True
  | .suffix _ _ => True
  | .active p r n subs => RegexIter.Inv (.active p) ∧ n ≤ subs.length

theorem tokInv_active (p : RegexIterActive charT M) (r : SubMatch) (n : Nat) (subs : List Int) :
    TokInv (.active p r n subs) ↔ RegexIter.Inv (.active p) ∧ n ≤ subs.length := Iff.rfl

theorem not_zeroLength_of_suffix {subs : List Int} {p : RegexIterActive charT M}
    (hc : (subs.contains (-1) && !SubMatch.zeroLength p.m.suf) = true) :
    ¬ SubMatch.zeroLength p.m.suf = true := by
  intro hz
  rw [hz] at hc
  simp at hc

theorem and_true_left {a b : Bool} (h : (a && b) = true) : a = true := by
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem and_true_right {a b : Bool} (h : (a && b) = true) : b = true := by
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem not_true_of_not {a : Bool} (h : ¬ (a && b) = true) (ha : a = true) : ¬ b = true := by
  intro hb
  exact h (by rw [ha, hb]; rfl)

/-- [re.tokiter.incr]/1–6: the invariant is preserved by `operator++`. -/
theorem tokInv_incr (i : TokIter charT M) (h : TokInv i) : TokInv (incr i) := by
  cases i with
  | endOfSeq => trivial
  | suffix s suf => trivial
  | active p r n subs =>
    obtain ⟨hinv, hn⟩ := h
    by_cases hnext : n + 1 < subs.length
    · rw [incr_next_sub hnext]
      exact ⟨hinv, by omega⟩
    · cases hp : RegexIter.incr (.active p) with
      | active p' =>
        rw [incr_advance hnext hp]
        have hinv' := RegexIter.Inv_incr hinv
        rw [hp] at hinv'
        exact ⟨hinv', Nat.zero_le _⟩
      | endOfSeq =>
        by_cases hc : subs.contains (-1) && !SubMatch.zeroLength p.m.suf = true
        · rw [incr_suffix_after hnext hp (and_true_left hc) (not_zeroLength_of_suffix hc)]
          trivial
        · rw [incr_end_after hnext hp hc]
          trivial

/-- The measure driving termination of `regex_token_iterator` iteration:
`position`'s measure scaled by `subs.size() + 1`, plus `subs.size() - N`. -/
def tokMeasure : TokIter charT M → Nat
  | .endOfSeq => 0
  | .suffix _ _ => 0
  | .active p _ n subs => RegexIter.measure (.active p) * (subs.length + 1) + (subs.length - n)

/-- The measure of an active iterator is positive. -/
theorem tokMeasure_active_pos (p : RegexIterActive charT M) (r : SubMatch) (n : Nat) (subs : List Int) :
    0 < tokMeasure (.active p r n subs) :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (RegexIter.measure_active_pos p) (Nat.succ_pos _))
    (Nat.le_add_right _ _)

/-- [re.tokiter.incr]/1–6: every increment of an active iterator strictly
decreases the measure, so iteration terminates. -/
theorem tokMeasure_incr_lt (p : RegexIterActive charT M) (r : SubMatch) (n : Nat) (subs : List Int)
    (h : TokInv (.active p r n subs)) :
    tokMeasure (incr (.active p r n subs)) < tokMeasure (.active p r n subs) := by
  obtain ⟨hinv, hn⟩ := h
  simp only [tokMeasure]
  by_cases hnext : n + 1 < subs.length
  · rw [incr_next_sub hnext]
    simp only [tokMeasure]
    omega
  · cases hp : RegexIter.incr (.active p) with
    | active p' =>
      rw [incr_advance hnext hp]
      simp only [tokMeasure]
      have hm := RegexIter.measure_incr_lt (st := p) hinv
      rw [hp] at hm
      have hpos : 0 < subs.length + 1 := Nat.succ_pos _
      have hmul := Nat.mul_lt_mul_of_pos_right hm hpos
      have hlt : RegexIter.measure (RegexIter.active p') * (subs.length + 1) + subs.length <
          RegexIter.measure (RegexIter.active p) * (subs.length + 1) + subs.length :=
        Nat.add_lt_add_right hmul subs.length
      have h1 : RegexIter.measure (RegexIter.active p') * (subs.length + 1) + (subs.length + 1) ≤
          RegexIter.measure (RegexIter.active p) * (subs.length + 1) := by
        have h2 := Nat.mul_le_mul_right (subs.length + 1) (Nat.succ_le_of_lt hm)
        rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at h2
        exact h2
      rw [Nat.sub_zero]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_le h1) (Nat.le_add_right _ _)
    | endOfSeq =>
      by_cases hc : subs.contains (-1) && !SubMatch.zeroLength p.m.suf = true
      · rw [incr_suffix_after hnext hp (and_true_left hc) (not_zeroLength_of_suffix hc)]
        simp only [tokMeasure]
        exact tokMeasure_active_pos p r n subs
      · rw [incr_end_after hnext hp hc]
        simp only [tokMeasure]
        exact tokMeasure_active_pos p r n subs

/-- The sequence of values produced by up to `f` increments, by structural
recursion on the fuel. -/
def tokensF : TokIter charT M → Nat → List SubMatch
  | .endOfSeq, _ => []
  | .suffix _ suf, _ => [suf]
  | .active p r n subs, 0 => []
  | .active p r n subs, f + 1 => r :: tokensF (incr (.active p r n subs)) f

theorem tokensF_endOfSeq (f : Nat) : tokensF (M := M) .endOfSeq f = [] := by cases f <;> rfl

theorem tokensF_suffix (s : List charT) (suf : SubMatch) (f : Nat) :
    tokensF (M := M) (.suffix s suf) f = [suf] := by cases f <;> rfl

theorem tokensF_active_zero (p : RegexIterActive charT M) (r : SubMatch) (n : Nat) (subs : List Int) :
    tokensF (.active p r n subs) 0 = [] := rfl

theorem tokensF_active_succ (p : RegexIterActive charT M) (r : SubMatch) (n : Nat) (subs : List Int)
    (f : Nat) : tokensF (.active p r n subs) (f + 1) = r :: tokensF (incr (.active p r n subs)) f := rfl

/-- `tokensF` is stable once the fuel exceeds `tokMeasure i + 1`: by then the
iteration has reached the end-of-sequence iterator. -/
theorem tokensF_stable (i : TokIter charT M) (h : TokInv i) : ∀ f g, tokMeasure i + 1 ≤ f →
    tokMeasure i + 1 ≤ g → tokensF i f = tokensF i g := by
  induction mg : tokMeasure i using Nat.strongRecOn generalizing i with
  | _ mg ih =>
    intro f g hf hg
    cases i with
    | endOfSeq => rw [tokensF_endOfSeq, tokensF_endOfSeq]
    | suffix s suf => rw [tokensF_suffix, tokensF_suffix]
    | active p r n subs =>
      match hf : f, hg : g with
      | 0, _ => omega
      | _ + 1, 0 => omega
      | f' + 1, g' + 1 =>
        rw [tokensF_active_succ, tokensF_active_succ]
        have hlt := tokMeasure_incr_lt p r n subs h
        have hinv := tokInv_incr _ h
        simp only [List.cons.injEq, true_and]
        refine ih _ (by rw [← mg]; exact hlt) (incr (.active p r n subs)) hinv rfl f' g' ?_ ?_
        · omega
        · omega

/-- The sequence of values produced by repeated `operator++` until the
end-of-sequence iterator is reached (the invariant is only needed to show the
fuel suffices). -/
def tokens (i : TokIter charT M) : List SubMatch := tokensF i (tokMeasure i + 1)

theorem tokens_endOfSeq : tokens (M := M) .endOfSeq = [] := tokensF_endOfSeq _

theorem tokens_suffix (s : List charT) (suf : SubMatch) : tokens (M := M) (.suffix s suf) = [suf] :=
  tokensF_suffix s suf _

/-- [re.tokiter.incr]/7 (`operator++` returns `*this`): the values of an active
iterator are its current value followed by the values of the incremented
iterator. -/
theorem tokens_active (p : RegexIterActive charT M) (r : SubMatch) (n : Nat) (subs : List Int)
    (h : TokInv (.active p r n subs)) :
    tokens (.active p r n subs) = r :: tokens (incr (.active p r n subs)) := by
  unfold tokens
  rw [tokensF_active_succ]
  simp only [List.cons.injEq, true_and]
  rw [← tokensF_stable (incr (.active p r n subs)) (tokInv_incr _ h) _ _ (Nat.le_refl _) ?_]
  · have hlt := tokMeasure_incr_lt p r n subs h
    omega

/-- `k`-fold application of `operator++`. -/
def iterIncr : Nat → TokIter charT M → TokIter charT M
  | 0, i => i
  | k + 1, i => iterIncr k (incr i)

theorem iterIncr_succ (k : Nat) (i : TokIter charT M) : iterIncr (k + 1) i = iterIncr k (incr i) := rfl

/-- Iteration terminates: repeated increment reaches the end-of-sequence
iterator in at most `tokMeasure i + 1` steps. -/
theorem incr_reaches_end (i : TokIter charT M) (h : TokInv i) :
    ∃ k, k ≤ tokMeasure i + 1 ∧ iterIncr k i = .endOfSeq := by
  induction mg : tokMeasure i using Nat.strongRecOn generalizing i with
  | _ mg ih =>
    cases i with
    | endOfSeq => exact ⟨0, by simp [tokMeasure], rfl⟩
    | suffix s suf => exact ⟨1, by simp [tokMeasure], incr_suffix s suf⟩
    | active p r n subs =>
      have hlt := tokMeasure_incr_lt p r n subs h
      obtain ⟨k, hk, hk'⟩ := ih (tokMeasure (incr (.active p r n subs)))
        (by rw [← mg]; exact hlt)
        (incr (.active p r n subs)) (tokInv_incr _ h) rfl
      refine ⟨k + 1, by omega, ?_⟩
      rw [iterIncr_succ]
      exact hk'

/-! ### Reconstruction with `subs = {-1, 0}` -/

/-- Consecutive slices of a list concatenate to the covering slice. -/
theorem slice_append {α : Type} (s : List α) (x y z : Nat) (hxy : x ≤ y) (hyz : y ≤ z) :
    (s.drop x).take (y - x) ++ (s.drop y).take (z - y) = (s.drop x).take (z - x) := by
  have h1 : z - x = (y - x) + (z - y) := by omega
  have h2 : s.drop y = (s.drop x).drop (y - x) := by rw [List.drop_drop]; congr 1; omega
  rw [h1, List.take_add, h2]

theorem str_slice {charT : Type} (s : List charT) (x y : Nat) :
    SubMatch.str s ⟨x, y, true⟩ = (s.drop x).take (y - x) := rfl

/-- The token iterator positioned at the `prefix()` of `p` with `subs = {-1, 0}`. -/
def atPrefix (p : RegexIterActive charT M) : TokIter charT M := .active p p.m.pre 0 [-1, 0]

/-- The token iterator positioned at the `match[0]` of `p` with `subs = {-1, 0}`. -/
def atWhole (p : RegexIterActive charT M) : TokIter charT M := .active p p.m.whole 1 [-1, 0]

theorem tokInv_atPrefix (p : RegexIterActive charT M) (hinv : RegexIter.Inv (.active p)) :
    TokInv (atPrefix p) := ⟨hinv, Nat.zero_le _⟩

theorem tokInv_atWhole (p : RegexIterActive charT M) (hinv : RegexIter.Inv (.active p)) :
    TokInv (atWhole p) := ⟨hinv, by decide⟩

/-- [re.tokiter.incr]/3: from the `prefix()` the iterator moves on to `match[0]`. -/
theorem incr_atPrefix (p : RegexIterActive charT M) :
    incr (.active p p.m.pre 0 [-1, 0]) = atWhole p := by
  rw [atWhole, incr_next_sub (by decide), currentMatch_interleave_one]

/-- With `subs = {-1, 0}` the two values of the pair `prefix()`, `match[0]`
of `p` are produced, then the iterator continues after the match. -/
theorem tokens_atPrefix (p : RegexIterActive charT M) (hinv : RegexIter.Inv (.active p)) :
    tokens (atPrefix p) = p.m.pre :: p.m.whole :: tokens (incr (atWhole p)) := by
  rw [atPrefix, tokens_active _ _ _ _ (tokInv_atPrefix p hinv), incr_atPrefix, atWhole,
    tokens_active _ _ _ _ (tokInv_atWhole p hinv)]

/-- [re.tokiter.incr]/4–6: after `match[0]` the iterator advances `position`. -/
theorem incr_atWhole_active {p p' : RegexIterActive charT M}
    (hp : RegexIter.incr (.active p) = .active p') : incr (atWhole p) = atPrefix p' := by
  rw [atWhole, incr_advance (by decide) hp, atPrefix, currentMatch_interleave_zero]

theorem incr_atWhole_suffix {p : RegexIterActive charT M}
    (hp : RegexIter.incr (.active p) = .endOfSeq) (hl : ¬ SubMatch.zeroLength p.m.suf = true) :
    incr (atWhole p) = .suffix p.seq ⟨p.m.suf.first, p.m.suf.second, true⟩ :=
  incr_suffix_after (by decide) hp (by decide) hl

theorem incr_atWhole_end {p : RegexIterActive charT M}
    (hp : RegexIter.incr (.active p) = .endOfSeq) (hz : SubMatch.zeroLength p.m.suf = true) :
    incr (atWhole p) = .endOfSeq := by
  exact incr_end_after (by decide) hp (by simp [hz])

/-- The chain invariant: the tokens produced after the `match[0]` of `p` are
the `prefix()`/`match[0]` pairs of the following matches followed by the final
sequence, which together cover `[match[0].second, end)`. -/
theorem tokens_atWhole_slice (p : RegexIterActive charT M) (hinv : RegexIter.Inv (.active p))
    (x : Nat) (hx : RegexIter.MatchInRange p.stop x p.m) :
    List.flatMap (SubMatch.str p.seq) (tokens (incr (atWhole p))) =
      (p.seq.drop p.m.whole.second).take (p.stop - p.m.whole.second) := by
  have hsuf1 : p.m.suf.first = p.m.whole.second := hx.2.2.2.2.2.1
  have hsuf2 : p.m.suf.second = p.stop := hx.2.2.2.2.2.2.1
  induction mg : RegexIter.measure (RegexIter.active p) using Nat.strongRecOn
    generalizing p x with
  | _ mg ih =>
    rcases RegexIter.incr_cases (RegexIter.incr (.active p)) with ⟨p', hp⟩ | hp
    · obtain ⟨hs1, _, hs3, _, _, hr, _⟩ := RegexIter.incr_active hp hinv.1 hinv.2
      have hinv' := RegexIter.Inv_incr (st := p) hinv
      rw [hp] at hinv'
      have hlt := RegexIter.measure_incr_lt (st := p) hinv
      rw [hp] at hlt
      rw [incr_atWhole_active hp, tokens_atPrefix p' hinv', List.flatMap_cons, List.flatMap_cons]
      have hr' : RegexIter.MatchInRange p'.stop p.m.whole.second p'.m := by rw [hs3]; exact hr
      have hchain := ih _ (by rw [← mg]; exact hlt) p' hinv' p.m.whole.second hr'
        hr'.2.2.2.2.2.1 hr'.2.2.2.2.2.2.1 rfl
      rw [hs1, hs3] at hchain
      rw [hchain]
      have e2 : SubMatch.str p.seq p'.m.pre ++
          (SubMatch.str p.seq p'.m.whole ++ (p.seq.drop p'.m.whole.second).take (p.stop - p'.m.whole.second)) =
          (p.seq.drop p.m.whole.second).take (p.stop - p.m.whole.second) := by
        have hpre1 : p'.m.pre.first = p.m.whole.second := hr.2.2.2.1
        have hpre2 : p'.m.pre.second = p'.m.whole.first := hr.2.2.2.2.1
        have hfirst : p.m.whole.second ≤ p'.m.whole.first := hr.1
        have hsecond : p'.m.whole.first ≤ p'.m.whole.second := hr.2.1
        have hstop : p'.m.whole.second ≤ p.stop := hr.2.2.1
        show SubMatch.str p.seq p'.m.pre ++
          (SubMatch.str p.seq p'.m.whole ++ (p.seq.drop p'.m.whole.second).take (p.stop - p'.m.whole.second)) = _
        have eA : SubMatch.str p.seq p'.m.pre =
            (p.seq.drop p.m.whole.second).take (p'.m.whole.first - p.m.whole.second) := by
          unfold SubMatch.str SubMatch.length
          rw [hpre1, hpre2]
        have eB : SubMatch.str p.seq p'.m.whole =
            (p.seq.drop p'.m.whole.first).take (p'.m.whole.second - p'.m.whole.first) := rfl
        rw [eA, eB]
        rw [← slice_append p.seq p.m.whole.second p'.m.whole.second p.stop (Nat.le_trans hr.1 hr.2.1) hstop,
          ← slice_append p.seq p.m.whole.second p'.m.whole.first p'.m.whole.second hfirst hsecond]
        exact (List.append_assoc _ _ _).symm
      rw [e2]
    · by_cases hz : SubMatch.zeroLength p.m.suf = true
      · rw [incr_atWhole_end hp hz, tokens_endOfSeq, List.flatMap_nil]
        have h1 : p.m.suf.first = p.m.whole.second := hsuf1
        have h2 : p.m.suf.second = p.stop := hsuf2
        unfold SubMatch.zeroLength at hz
        simp only [beq_iff_eq] at hz
        rw [h1, h2] at hz
        rw [← hz]
        simp
      · rw [incr_atWhole_suffix hp hz, tokens_suffix, List.flatMap_cons, List.flatMap_nil]
        have h1 : p.m.suf.first = p.m.whole.second := hsuf1
        have h2 : p.m.suf.second = p.stop := hsuf2
        rw [str_slice, h1, h2, List.append_nil]

/-- With `subs = {-1, 0}` the token iterators enumerate `prefix()`, `match[0]`,
`prefix()`, `match[0]`, …, and the final sequence, so the concatenation of
all values reproduces the target sequence `[a, b)` exactly. -/
theorem tokens_construct_interleave (s : List charT) (a b : Nat) (ptr : RegexPtr charT M)
    (flags : MatchFlagType) (st : RegexIterActive charT M) (hab : a ≤ b) (hb : b ≤ s.length)
    (h : RegexIter.construct s a b ptr flags = .active st) :
    List.flatMap (SubMatch.str s) (tokens (construct s a b ptr flags [-1, 0])) =
      (s.drop a).take (b - a) := by
  have hinv := RegexIter.Inv_construct (M := M) h hab hb
  have hm := RegexIter.construct_active_inv (M := M) h hab hb
  have hstop : st.stop = b := by obtain ⟨_, hst⟩ := RegexIter.construct_active (M := M) h; rw [hst]
  have hseq : st.seq = s := by obtain ⟨_, hst⟩ := RegexIter.construct_active (M := M) h; rw [hst]
  rw [← hstop] at hm
  have hslice := tokens_atWhole_slice st hinv a hm
  rw [hseq, hstop] at hslice
  rw [construct_active h, show currentMatch st [-1, 0] 0 = st.m.pre from currentMatch_interleave_zero st,
    ← atPrefix, tokens_atPrefix st hinv, List.flatMap_cons, List.flatMap_cons, hslice,
    ← List.append_assoc]
  have eA : SubMatch.str s st.m.pre = (s.drop a).take (st.m.whole.first - a) := by
    unfold SubMatch.str SubMatch.length
    rw [hm.2.2.2.1, hm.2.2.2.2.1]
  have eB : SubMatch.str s st.m.whole =
      (s.drop st.m.whole.first).take (st.m.whole.second - st.m.whole.first) := rfl
  have e1 : SubMatch.str s st.m.pre ++ SubMatch.str s st.m.whole =
      (s.drop a).take (st.m.whole.second - a) := by
    rw [eA, eB, slice_append s a st.m.whole.first st.m.whole.second hm.1 hm.2.1]
  rw [e1]
  exact slice_append s a st.m.whole.second b (Nat.le_trans hm.1 hm.2.1) (by rw [← hstop]; exact hm.2.2.1)

end TokIter
