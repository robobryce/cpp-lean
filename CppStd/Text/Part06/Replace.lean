import CppStd.Text.Part06.TokIter

/-!
# [re.alg.replace]: `regex_replace`

The output of `regex_replace` is modeled as the list of characters written
through `out`. `m.format(out, fmt, flags)` is left abstract as a `Formatter`
(the format specification itself is [re.format], outside this unit). The
matches index into the underlying sequence `s`, while the text copied for an
unmatched input is the sub-sequence `t = [first, last)`.
-/

namespace CppStd.Text.Part06

variable {charT : Type} {M : Matcher charT}

/-- The `match_results::format` operation used by `regex_replace`. -/
structure Formatter (charT : Type) where
  /-- `m.format(out, fmt, flags)` produces the replacement text. -/
  format : MatchResults → List charT → MatchFlagType → List charT

/-- The identity formatter: `format` yields the matched text. -/
def Formatter.id (charT : Type) (s : List charT) : Formatter charT where
  format m _ _ := SubMatch.str s m.whole

theorem formatter_id_apply (s : List charT) (m : MatchResults) (fmt : List charT)
    (flags : MatchFlagType) : (Formatter.id charT s).format m fmt flags = SubMatch.str s m.whole := rfl

/-- [re.alg.replace]/1: the text written through `out`, by structural recursion
on the fuel, carrying the last match found so far (`prev`). With no match
found, the whole input `t` is copied unless `format_no_copy`. -/
def replaceF (F : Formatter charT) (s t : List charT) (fmt : List charT) (flags : MatchFlagType) :
    RegexIter charT M → Option MatchResults → Nat → List charT
  | .endOfSeq, none, _ => if flags.format_no_copy then [] else t
  | .endOfSeq, some lm, _ => if flags.format_no_copy then [] else SubMatch.str s lm.suf
  | .active _, _, 0 => []
  | .active st, prev, f + 1 =>
    if flags.format_first_only && prev.isSome then
      if flags.format_no_copy then [] else SubMatch.str s (prev.getD MatchResults.noMatch).suf
    else
      (if flags.format_no_copy then [] else SubMatch.str s st.m.pre) ++
        F.format st.m fmt flags ++
        replaceF F s t fmt flags (RegexIter.incr (.active st)) (some st.m) f

theorem replaceF_end_none (F : Formatter charT) (s t : List charT) (fmt : List charT)
    (flags : MatchFlagType) (f : Nat) :
    replaceF F s t fmt flags (M := M) .endOfSeq none f = if flags.format_no_copy then [] else t := by
  cases f <;> rfl

theorem replaceF_end_some (F : Formatter charT) (s t : List charT) (fmt : List charT)
    (flags : MatchFlagType) (lm : MatchResults) (f : Nat) :
    replaceF F s t fmt flags (M := M) .endOfSeq (some lm) f =
      if flags.format_no_copy then [] else SubMatch.str s lm.suf := by
  cases f <;> rfl

/-- [re.alg.replace]/1: for each match `m`, `copy(m.prefix().first, m.prefix().second, out)`
(unless `format_no_copy`), then `out = m.format(out, fmt, flags)`, then continue
after the match. -/
theorem replaceF_active_succ (F : Formatter charT) (s t : List charT) (fmt : List charT)
    (flags : MatchFlagType) (st : RegexIterActive charT M) (prev : Option MatchResults) (f : Nat)
    (h : ¬ (flags.format_first_only && prev.isSome) = true) :
    replaceF F s t fmt flags (.active st) prev (f + 1) =
      (if flags.format_no_copy then [] else SubMatch.str s st.m.pre) ++ F.format st.m fmt flags ++
        replaceF F s t fmt flags (RegexIter.incr (.active st)) (some st.m) f := by
  simp only [replaceF, if_neg h]

/-- [re.alg.replace]/1: with `format_first_only`, once a match has been replaced
the remainder is the suffix of that match (copied unless `format_no_copy`). -/
theorem replaceF_active_first_only (F : Formatter charT) (s t : List charT) (fmt : List charT)
    (flags : MatchFlagType) (st : RegexIterActive charT M) (lm : MatchResults) (f : Nat)
    (hfo : flags.format_first_only = true) :
    replaceF F s t fmt flags (.active st) (some lm) (f + 1) =
      if flags.format_no_copy then [] else SubMatch.str s lm.suf := by
  simp only [replaceF, Option.isSome_some, hfo, Bool.true_and, if_true, Option.getD_some]

/-- `replaceF` is stable once the fuel exceeds `measure i + 1`. -/
theorem replaceF_stable (F : Formatter charT) (s t : List charT) (fmt : List charT)
    (flags : MatchFlagType) (i : RegexIter charT M) (prev : Option MatchResults) (hinv : RegexIter.Inv i) :
    ∀ f g, RegexIter.measure i + 1 ≤ f → RegexIter.measure i + 1 ≤ g →
      replaceF F s t fmt flags i prev f = replaceF F s t fmt flags i prev g := by
  induction mg : RegexIter.measure i using Nat.strongRecOn generalizing i prev with
  | _ mg ih =>
    intro f g hf hg
    cases i with
    | endOfSeq =>
      cases prev with
      | none => rw [replaceF_end_none, replaceF_end_none]
      | some lm => rw [replaceF_end_some, replaceF_end_some]
    | active st =>
      have hlt := RegexIter.measure_incr_lt (st := st) hinv
      have hinv' := RegexIter.Inv_incr hinv
      match hf : f, hg : g with
      | 0, _ => omega
      | _ + 1, 0 => omega
      | f' + 1, g' + 1 =>
        cases prev with
        | none =>
          rw [replaceF_active_succ F s t fmt flags st none f' (by simp),
            replaceF_active_succ F s t fmt flags st none g' (by simp)]
          rw [ih _ (mg ▸ hlt) _ (some st.m) hinv' rfl f' g' (by omega) (by omega)]
        | some lm =>
          by_cases hfo : (flags.format_first_only && (some lm).isSome) = true
          · have hfo' : flags.format_first_only = true := TokIter.and_true_left hfo
            rw [replaceF_active_first_only _ _ _ _ _ _ _ _ hfo', replaceF_active_first_only _ _ _ _ _ _ _ _ hfo']
          · rw [replaceF_active_succ F s t fmt flags st (some lm) f' hfo,
              replaceF_active_succ F s t fmt flags st (some lm) g' hfo]
            rw [ih _ (mg ▸ hlt) _ (some st.m) hinv' rfl f' g' (by omega) (by omega)]

/-- Every constructed iterator satisfies the invariant. -/
theorem construct_inv (s : List charT) (a b : Nat) (ptr : RegexPtr charT M) (flags : MatchFlagType)
    (hab : a ≤ b) (hb : b ≤ s.length) : RegexIter.Inv (RegexIter.construct s a b ptr flags) := by
  cases h : RegexIter.construct s a b ptr flags with
  | endOfSeq => trivial
  | active st => exact RegexIter.Inv_construct (M := M) h hab hb

/-- [re.alg.replace]/1–2: `regex_replace(out, first, last, e, fmt, flags)` writes
through `out` the text produced by enumerating the matches with a
`regex_iterator(first, last, e, flags)`; the function returns `out`, modeled as
returning the written text. -/
def regexReplaceOut (F : Formatter charT) (s : List charT) (a b : Nat) (ptr : RegexPtr charT M)
    (fmt : List charT) (flags : MatchFlagType) (hab : a ≤ b) (hb : b ≤ s.length) : List charT :=
  replaceF F s ((s.take b).drop a) fmt flags (RegexIter.construct s a b ptr flags) none
    (RegexIter.measure (RegexIter.construct s a b ptr flags) + 1)

/-- [re.alg.replace]/3–6: the `basic_string` forms construct an empty `result`
and call the output-iterator form with `back_inserter(result)`; the result is
the written text. -/
def regexReplace (F : Formatter charT) (s : List charT) (a b : Nat) (ptr : RegexPtr charT M)
    (fmt : List charT) (flags : MatchFlagType) (hab : a ≤ b) (hb : b ≤ s.length) : List charT :=
  regexReplaceOut F s a b ptr fmt flags hab hb

theorem regexReplace_eq_out (F : Formatter charT) (s : List charT) (a b : Nat) (ptr : RegexPtr charT M)
    (fmt : List charT) (flags : MatchFlagType) (hab : a ≤ b) (hb : b ≤ s.length) :
    regexReplace F s a b ptr fmt flags hab hb = regexReplaceOut F s a b ptr fmt flags hab hb := rfl

/-- [re.alg.replace]/1: if no match is found, the whole sequence is copied
unless `format_no_copy` is set. -/
theorem regexReplaceOut_no_match (F : Formatter charT) (s : List charT) (a b : Nat)
    (ptr : RegexPtr charT M) (fmt : List charT) (flags : MatchFlagType) (hab : a ≤ b) (hb : b ≤ s.length)
    (h : RegexIter.construct s a b ptr flags = .endOfSeq) :
    regexReplaceOut F s a b ptr fmt flags hab hb =
      if flags.format_no_copy then [] else (s.take b).drop a := by
  simp only [regexReplaceOut, h, replaceF_end_none]

/-- The continuation after a match: the text written from the incremented
iterator, remembering the match. -/
def replaceAfter (F : Formatter charT) (s t : List charT) (fmt : List charT) (flags : MatchFlagType)
    (st : RegexIterActive charT M) : List charT :=
  replaceF F s t fmt flags (RegexIter.incr (.active st)) (some st.m)
    (RegexIter.measure (RegexIter.incr (.active st)) + 1)

/-- [re.alg.replace]/1: for each match found, `prefix()` is copied (unless
`format_no_copy`), the formatted match is written, and the enumeration
continues after the match. -/
theorem regexReplaceOut_active (F : Formatter charT) (s : List charT) (a b : Nat) (ptr : RegexPtr charT M)
    (fmt : List charT) (flags : MatchFlagType) (hab : a ≤ b) (hb : b ≤ s.length)
    {st : RegexIterActive charT M} (h : RegexIter.construct s a b ptr flags = .active st) :
    regexReplaceOut F s a b ptr fmt flags hab hb =
      (if flags.format_no_copy then [] else SubMatch.str s st.m.pre) ++ F.format st.m fmt flags ++
        replaceAfter F s ((s.take b).drop a) fmt flags st := by
  have hinv := construct_inv s a b ptr flags hab hb
  rw [h] at hinv
  simp only [regexReplaceOut, h, replaceAfter]
  rw [replaceF_active_succ F _ _ _ _ _ _ _ (by simp)]
  have hlt : RegexIter.measure (RegexIter.incr (.active st)) < RegexIter.measure (.active st) :=
    RegexIter.measure_incr_lt (st := st) hinv
  rw [replaceF_stable F _ _ _ _ _ _ (RegexIter.Inv_incr hinv) _ _ (Nat.succ_le_of_lt hlt)
    (Nat.le_refl _)]

/-- [re.alg.replace]/1: after the last match, `copy(last_m.suffix().first,
last_m.suffix().second, out)` is called unless `format_no_copy`. -/
theorem replaceAfter_end (F : Formatter charT) (s t : List charT) (fmt : List charT)
    (flags : MatchFlagType) (st : RegexIterActive charT M)
    (h : RegexIter.incr (.active st) = .endOfSeq) :
    replaceAfter F s t fmt flags st = if flags.format_no_copy then [] else SubMatch.str s st.m.suf := by
  simp only [replaceAfter, h]
  exact replaceF_end_some F _ _ _ _ _ _

/-- [re.alg.replace]/1: if `format_first_only` is set, only the first match
found is replaced and the rest of the sequence is the suffix of that match. -/
theorem regexReplaceOut_first_only (F : Formatter charT) (s : List charT) (a b : Nat)
    (ptr : RegexPtr charT M) (fmt : List charT) (flags : MatchFlagType) (hab : a ≤ b)
    (hb : b ≤ s.length) (hfo : flags.format_first_only = true)
    {st : RegexIterActive charT M} (h : RegexIter.construct s a b ptr flags = .active st) :
    regexReplaceOut F s a b ptr fmt flags hab hb =
      (if flags.format_no_copy then [] else SubMatch.str s st.m.pre) ++
        F.format st.m fmt flags ++
        (if flags.format_no_copy then [] else SubMatch.str s st.m.suf) := by
  rw [regexReplaceOut_active F s a b ptr fmt flags hab hb h]
  cases hi : RegexIter.incr (.active st) with
  | endOfSeq => rw [replaceAfter_end F _ _ _ _ _ hi]
  | active st' =>
    simp only [replaceAfter, hi]
    rw [replaceF_active_first_only _ _ _ _ _ _ _ _ hfo]

/-- [re.alg.replace]/1 with the identity formatter, copying enabled and
`format_first_only` unset: the text written after the match `p` of
`[x, end)` is the remainder `[match[0].second, end)`. -/
theorem replaceAfter_id_slice (t : List charT) (st : RegexIterActive charT M) (fmt : List charT)
    (flags : MatchFlagType) (hcopy : flags.format_no_copy = false)
    (hfo : flags.format_first_only = false) (hinv : RegexIter.Inv (.active st)) (x : Nat)
    (hx : RegexIter.MatchInRange st.stop x st.m) :
    replaceAfter (Formatter.id charT st.seq) st.seq t fmt flags st =
      (st.seq.drop st.m.whole.second).take (st.stop - st.m.whole.second) := by
  have hsuf1 : st.m.suf.first = st.m.whole.second := hx.2.2.2.2.2.1
  have hsuf2 : st.m.suf.second = st.stop := hx.2.2.2.2.2.2.1
  induction mg : RegexIter.measure (RegexIter.active st) using Nat.strongRecOn
    generalizing st x with
  | _ mg ih =>
    rcases RegexIter.incr_cases (RegexIter.incr (.active st)) with ⟨st', hp⟩ | hp
    · obtain ⟨hs1, _, hs3, _, _, hr, _⟩ := RegexIter.incr_active hp hinv.1 hinv.2
      have hinv' := RegexIter.Inv_incr (st := st) hinv
      rw [hp] at hinv'
      have hlt := RegexIter.measure_incr_lt (st := st) hinv
      rw [hp] at hlt
      -- unfold one step
      show replaceF (Formatter.id charT st.seq) st.seq t fmt flags (RegexIter.incr (.active st)) (some st.m)
          (RegexIter.measure (RegexIter.incr (.active st)) + 1) = _
      rw [hp]
      rw [replaceF_active_succ _ _ _ _ _ _ _ _ (by rw [hfo]; simp)]
      simp only [hcopy, if_false, Bool.false_eq_true, formatter_id_apply]
      have hlt'' : RegexIter.measure (RegexIter.incr (.active st')) + 1 ≤
          RegexIter.measure (RegexIter.active st') := Nat.succ_le_of_lt (RegexIter.measure_incr_lt (st := st') hinv')
      rw [replaceF_stable (Formatter.id charT st.seq) _ _ _ _ _ _ (RegexIter.Inv_incr hinv') _ _ hlt''
        (Nat.le_refl _)]
      show SubMatch.str st.seq st'.m.pre ++ SubMatch.str st.seq st'.m.whole ++
          replaceAfter (Formatter.id charT st.seq) st.seq t fmt flags st' = _
      rw [mg] at hlt
      have h6 : st'.m.suf.first = st'.m.whole.second := hr.2.2.2.2.2.1
      have h7 : st'.m.suf.second = st'.stop := by rw [hs3]; exact hr.2.2.2.2.2.2.1
      have hchain := ih _ hlt st' hinv' st.m.whole.second (by rw [hs3]; exact hr) h6 h7 rfl
      rw [hs1, hs3] at hchain
      rw [hchain]
      have e2 : SubMatch.str st.seq st'.m.pre ++
          (SubMatch.str st.seq st'.m.whole ++
            (st.seq.drop st'.m.whole.second).take (st.stop - st'.m.whole.second)) =
          (st.seq.drop st.m.whole.second).take (st.stop - st.m.whole.second) := by
        have hpre1 : st'.m.pre.first = st.m.whole.second := hr.2.2.2.1
        have hpre2 : st'.m.pre.second = st'.m.whole.first := hr.2.2.2.2.1
        have eA : SubMatch.str st.seq st'.m.pre =
            (st.seq.drop st.m.whole.second).take (st'.m.whole.first - st.m.whole.second) := by
          unfold SubMatch.str SubMatch.length
          rw [hpre1, hpre2]
        have eB : SubMatch.str st.seq st'.m.whole =
            (st.seq.drop st'.m.whole.first).take (st'.m.whole.second - st'.m.whole.first) := rfl
        rw [eA, eB]
        rw [← TokIter.slice_append st.seq st.m.whole.second st'.m.whole.second st.stop
            (Nat.le_trans hr.1 hr.2.1) hr.2.2.1,
          ← TokIter.slice_append st.seq st.m.whole.second st'.m.whole.first st'.m.whole.second hr.1 hr.2.1]
        exact (List.append_assoc _ _ _).symm
      rw [List.append_assoc]
      exact e2
    · rw [replaceAfter_end _ _ _ _ _ _ hp]
      simp only [hcopy, Bool.false_eq_true, if_false]
      have h1 : st.m.suf.first = st.m.whole.second := hsuf1
      have h2 : st.m.suf.second = st.stop := hsuf2
      unfold SubMatch.str SubMatch.length
      rw [h1, h2]

/-- [re.alg.replace]/1–2: with the identity formatter, copying enabled and
`format_first_only` unset, `regex_replace` reproduces its input sequence. -/
theorem regexReplaceOut_id (s : List charT) (a b : Nat) (ptr : RegexPtr charT M) (fmt : List charT)
    (flags : MatchFlagType) (hab : a ≤ b) (hb : b ≤ s.length) (hcopy : flags.format_no_copy = false)
    (hfo : flags.format_first_only = false) :
    regexReplaceOut (Formatter.id charT s) s a b ptr fmt flags hab hb =
      (s.take b).drop a := by
  cases h : RegexIter.construct s a b ptr flags with
  | endOfSeq =>
    rw [regexReplaceOut_no_match _ s a b ptr fmt flags hab hb h]
    simp only [hcopy, Bool.false_eq_true, if_false]
  | active st =>
    rw [regexReplaceOut_active _ s a b ptr fmt flags hab hb h]
    have hinv := construct_inv s a b ptr flags hab hb
    rw [h] at hinv
    have hm : RegexIter.MatchInRange b a st.m := RegexIter.construct_active_inv (M := M) h hab hb
    obtain ⟨_, hst⟩ := RegexIter.construct_active (M := M) h
    have hseq : st.seq = s := by rw [hst]
    have hstop : st.stop = b := by rw [hst]
    have hm' : RegexIter.MatchInRange st.stop a st.m := by rw [hstop]; exact hm
    simp only [hcopy, Bool.false_eq_true, if_false, formatter_id_apply, hseq]
    have hchain := replaceAfter_id_slice ((s.take b).drop a) st fmt flags hcopy hfo hinv a hm'
    rw [hseq, hstop] at hchain
    rw [hchain]
    have eA : SubMatch.str s st.m.pre = (s.drop a).take (st.m.whole.first - a) := by
      unfold SubMatch.str SubMatch.length
      rw [hm.2.2.2.1, hm.2.2.2.2.1]
    have eB : SubMatch.str s st.m.whole =
        ((s.drop st.m.whole.first).take (st.m.whole.second - st.m.whole.first)) := rfl
    rw [eA, eB]
    rw [TokIter.slice_append s a st.m.whole.first st.m.whole.second hm.1 hm.2.1,
      TokIter.slice_append s a st.m.whole.second b (Nat.le_trans hm.1 hm.2.1) hm.2.2.1]
    rw [show (s.take b).drop a = (s.drop a).take (b - a) from by
      rw [List.drop_take]]

end CppStd.Text.Part06
