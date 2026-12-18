import CppStd.Iostreams.Part04.Unformatted

/-!
# The `getline` example ([istream.unformatted]/23)

The example program of /23 reads `cin` line by line with
`cin.getline(buffer, 100, '\\n')`:

```cpp
while (cin.getline(buffer, line_buffer_size, '\n') || cin.gcount()) {
  int count = cin.gcount();
  if (cin.eof())
    cout << "Partial final line";     // cin.fail() is false
  else if (cin.fail()) {
    cout << "Partial long line";
    cin.clear(cin.rdstate() & ~ios_base::failbit);
  } else {
    count--;                          // Don't include newline in count
    cout << "Line " << ++line_number;
  }
}
```

This file states the facts the example relies on, over the model of
`getline` in `CppStd.Iostreams.Part04.Unformatted`, and proves that the loop
terminates: every iteration that continues extracts at least one character,
and `rdbuf()->sbumpc()` can only advance a buffer finitely often.
-/

namespace CppStd.Iostreams.Part04

open Iostate

variable {C : Type} {T : Traits C} {E : Type} {B : Streambuf C T E}

/-! ### Moving forward by at least one step -/

/-- `ReachPlus a b`: the buffer state `b` is reachable from `a` by at least
one `sbumpc()` step ([istream.general]/3). -/
def Streambuf.ReachPlus (B : Streambuf C T E) (a b : Option B.S) : Prop :=
  ∃ c, B.stepOpt c a ∧ B.Reach c b

/-- Reachability by at least one step, followed by any number of steps. -/
theorem Streambuf.ReachPlus.trans {B : Streambuf C T E} {a b c : Option B.S}
    (h : B.ReachPlus a b) (h2 : B.Reach b c) : B.ReachPlus a c := by
  obtain ⟨c0, hs, hr⟩ := h
  exact ⟨c0, hs, hr.trans h2⟩

/-- A single step is reachability by at least one step. -/
theorem Streambuf.stepOpt_reachPlus {B : Streambuf C T E} {a b : Option B.S} (h : B.stepOpt b a) :
    B.ReachPlus a b :=
  ⟨b, h, .refl _⟩

/-- A `Reach` is either trivial or consists of at least one step. -/
theorem Streambuf.Reach.reachPlus_or_eq {B : Streambuf C T E} {a b : Option B.S} (h : B.Reach a b) :
    a = b ∨ B.ReachPlus a b := by
  induction h with
  | refl => exact Or.inl rfl
  | step hs _ ih =>
    rcases ih with h' | ⟨c', hcs, hr⟩
    · subst h'
      exact Or.inr ⟨_, hs, .refl _⟩
    · exact Or.inr ⟨c', hcs, .step hs hr⟩

/-- Reachability by at least one step implies reachability. -/
theorem Streambuf.ReachPlus.reach {B : Streambuf C T E} {a b : Option B.S} (h : B.ReachPlus a b) :
    B.Reach a b := by
  obtain ⟨c, hs, hr⟩ := h
  exact (Streambuf.stepOpt_reach hs).trans hr

/-- There is no infinite chain of buffer states each of which is reachable
from the previous one by at least one step: since `sbumpc()` steps are
well-founded ([istream.general]/3), such a chain would contain an infinite
descending chain of single steps. -/
theorem Streambuf.no_reachPlus_chain {B : Streambuf C T E} {a : Option B.S} (h : Acc B.stepOpt a)
    (f : Nat → Option B.S) (h0 : f 0 = a) (hc : ∀ m, B.ReachPlus (f m) (f (m + 1))) : False := by
  refine Acc.recOn h (motive := fun x _ => ∀ f : Nat → Option B.S, f 0 = x →
      (∀ m, B.ReachPlus (f m) (f (m + 1))) → False) ?_ f h0 hc
  intro x _ ih f h0 hc
  obtain ⟨c, hs, hr⟩ := hc 0
  rw [h0] at hs
  rcases hr.reachPlus_or_eq with hEq | ⟨c', hs', hr'⟩
  · apply ih c hs (fun m => f (m + 1)) (hEq ▸ rfl) (fun m => hc (m + 1))
  · apply ih c hs (fun m => match m with | 0 => c | m + 1 => f (m + 1)) rfl ?_
    intro m
    cases m with
    | zero => exact ⟨c', hs', hr'⟩
    | succ m => exact hc (m + 1)

/-- Iteration of a stream transformer: `iterNext f n is` is `is` after `n`
applications of `f`. -/
def iterNext (f : Istream C T E B → Istream C T E B) : Nat → Istream C T E B → Istream C T E B
  | 0, is => is
  | n + 1, is => iterNext f n (f is)

/-- [istream.unformatted]/23: `iterNext f (n + 1) is` is `iterNext f n (f is)`. -/
theorem iterNext_succ (f : Istream C T E B → Istream C T E B) (n : Nat) (is : Istream C T E B) :
    iterNext f (n + 1) is = iterNext f n (f is) := rfl

/-! ### The extraction loop moved the buffer -/

/-- [istream.unformatted]/18: an extraction loop that stored nothing leaves
the stream exactly as it was. -/
theorem extractWhile_eq_of_length_zero (max : Nat) (keep : C → Bool) (is : Istream C T E B)
    (h : (extractWhile max keep is).2.1.length = 0) : (extractWhile max keep is).1 = is := by
  induction max generalizing is with
  | zero => rfl
  | succ max ih =>
    simp only [extractWhile] at h ⊢
    cases hg : Istream.sgetc is with
    | error e => simp only [hg] at h ⊢
    | ok c =>
      simp only [hg] at h ⊢
      cases he : isEof T c with
      | true => simp only [he] at h ⊢
      | false =>
        simp only [he] at h ⊢
        cases hk : keep (T.to_char c) with
        | false => simp only [hk] at h ⊢
        | true =>
          simp only [hk] at h ⊢
          cases hb : Istream.sbumpc is with
          | error e => simp only [hb] at h ⊢
          | ok p =>
            obtain ⟨_, is'⟩ := p
            simp only [hb, List.length_cons] at h
            exact absurd h (by omega)

/-- [istream.unformatted]/18: an extraction loop that stored at least one character moved
the buffer forward by at least one step. -/
theorem extractWhile_reachPlus_of_length_pos (max : Nat) (keep : C → Bool) (is : Istream C T E B)
    (h : 0 < (extractWhile max keep is).2.1.length) :
    B.ReachPlus is.rdbuf (extractWhile max keep is).1.rdbuf := by
  induction max generalizing is with
  | zero => exact absurd h (Nat.not_lt_zero 0)
  | succ max ih =>
    simp only [extractWhile] at h ⊢
    cases hg : Istream.sgetc is with
    | error e => simp only [hg] at h ⊢; exact absurd h (Nat.not_lt_zero 0)
    | ok c =>
      simp only [hg] at h ⊢
      cases he : isEof T c with
      | true => simp only [he] at h ⊢; exact absurd h (Nat.not_lt_zero 0)
      | false =>
        simp only [he] at h ⊢
        cases hk : keep (T.to_char c) with
        | false => simp only [hk] at h ⊢; exact absurd h (Nat.not_lt_zero 0)
        | true =>
          simp only [hk] at h ⊢
          cases hb : Istream.sbumpc is with
          | error e => simp only [hb] at h ⊢; exact absurd h (Nat.not_lt_zero 0)
          | ok p =>
            obtain ⟨c', is'⟩ := p
            simp only [hb] at h ⊢
            have hstep : B.stepOpt is'.rdbuf is.rdbuf :=
              Istream.sbumpc_step_of_sgetc hg (by simp [he]) hb
            exact ⟨is'.rdbuf, hstep, extractWhile_reach max keep is'⟩

/-! ### The ways the body of `getline` can end -/

/-- The four ways the body of `getline(s, n, delim)` can end on a stream `S`
when `n` is not zero ([istream.unformatted]/18-20): an exception, end-of-file,
the delimiter being extracted, or `n - 1` characters stored with the next
character neither end-of-file nor the delimiter (`failbit`). -/
inductive GetlineOutcome (delim : C) (n : Nat) (S : Istream C T E B) : Prop where
  /-- The stream buffer threw `e` while extracting or while extracting the delimiter. -/
  | threw (e : E) (h₀ : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.2 = some e ∨
      ((extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.1 = StopCause.decided ∧
        (Istream.sgetc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = .error e ∨
          Istream.sbumpc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = .error e)))
      (h₁ : (getlineBody delim n S).threw = some e)
      (h₂ : (getlineBody delim n S).count = (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length)
      (h₃ : (getlineBody delim n S).rdbuf = (extractWhile (n - 1) (fun c => !T.eq c delim) S).1.rdbuf)
      (h₄ : (getlineBody delim n S).err = getlineNone Iostate.goodbit (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1)
      (h₅ : (getlineBody delim n S).eof = false)
      (h₆ : (getlineBody delim n S).ret = (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1) : GetlineOutcome delim n S
  /-- End-of-file was reached (`eofbit` set, nothing thrown, nothing extracted
beyond the stored characters). -/
  | eof (h₀ : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.1 = StopCause.eof ∨
      ((extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.1 = StopCause.decided ∧
        ∃ c, Istream.sgetc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = .ok c ∧ isEof T c = true))
      (h₁ : (getlineBody delim n S).eof = true)
      (h₂ : (getlineBody delim n S).threw = none)
      (h₃ : (getlineBody delim n S).count = (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length)
      (h₄ : (getlineBody delim n S).rdbuf = (extractWhile (n - 1) (fun c => !T.eq c delim) S).1.rdbuf)
      (h₅ : (getlineBody delim n S).err = getlineNone Iostate.goodbit (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1)
      (h₆ : (getlineBody delim n S).ret = (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1) : GetlineOutcome delim n S
  /-- The next available character `c` is the delimiter; it is extracted
  (counted, not stored) and nothing is set in the local error state. -/
  | delim (c c' : T.int_type) (is'' : Istream C T E B)
      (h₀ : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.1 = StopCause.decided)
      (h₁ : Istream.sgetc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = .ok c)
      (h₂ : isEof T c = false)
      (h₃ : T.eq (T.to_char c) delim = true)
      (h₄ : Istream.sbumpc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = .ok (c', is''))
      (h₅ : getlineBody delim n S =
        ⟨is''.rdbuf, is''.width, Iostate.goodbit, false,
          (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length + 1, none,
          (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1⟩) : GetlineOutcome delim n S
  /-- Fewer than `n - 1` characters are stored and the loop stopped without
end-of-file or an exception: the character that stopped it is the delimiter
and it is extracted (counted, not stored). -/
  | bump (c' : T.int_type) (is'' : Istream C T E B)
      (h₁ : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.1 = StopCause.decided)
      (h₂ : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length < n - 1)
      (h₃ : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.2 = none)
      (h₄ : Istream.sbumpc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = .ok (c', is''))
      (h₅ : getlineBody delim n S =
        ⟨is''.rdbuf, is''.width, Iostate.goodbit, false,
          (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length + 1, none,
          (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1⟩) : GetlineOutcome delim n S
  /-- `n - 1` characters are stored and the next available character is
  neither end-of-file nor the delimiter: `failbit` is set, nothing more is extracted. -/
  | full (c : T.int_type)
      (h₁ : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.1 = StopCause.decided)
      (h₂ : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length = n - 1)
      (h₃ : Istream.sgetc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = .ok c)
      (h₄ : isEof T c = false)
      (h₅ : T.eq (T.to_char c) delim = false)
      (h₆ : getlineBody delim n S =
        ⟨(extractWhile (n - 1) (fun c => !T.eq c delim) S).1.rdbuf, (extractWhile (n - 1) (fun c => !T.eq c delim) S).1.width,
          getlineNone Iostate.failbit (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1, false,
          (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length, none,
          (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1⟩) : GetlineOutcome delim n S

/-- The components of the body of `getline` when it equals an explicit tuple. -/
theorem getlineBody_fields_of_eq {delim : C} {n : Nat} {S w : Istream C T E B} {err : Iostate} {eof : Bool}
    {count : Nat} {threw : Option E} {l : List C}
    (hgb : getlineBody delim n S = ⟨w.rdbuf, w.width, err, eof, count, threw, l⟩) :
    (getlineBody delim n S).threw = threw ∧ (getlineBody delim n S).count = count ∧
      (getlineBody delim n S).rdbuf = w.rdbuf ∧ (getlineBody delim n S).err = err ∧
      (getlineBody delim n S).eof = eof := by
  rw [hgb]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- [istream.unformatted]/18-20: the body of `getline` ends in one of the ways
listed by `GetlineOutcome`. -/
theorem getlineBody_outcome (delim : C) {n : Nat} (hn : n ≠ 0) (S : Istream C T E B) :
    GetlineOutcome delim n S := by
  have key (e : E) (hdisj : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.2 = some e ∨
      ((extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.1 = StopCause.decided ∧
        (Istream.sgetc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = .error e ∨
          Istream.sbumpc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = .error e)))
      (hgb : getlineBody delim n S =
        ⟨(extractWhile (n - 1) (fun c => !T.eq c delim) S).1.rdbuf, (extractWhile (n - 1) (fun c => !T.eq c delim) S).1.width,
          getlineNone Iostate.goodbit (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1, false,
          (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length, some e,
          (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1⟩) : GetlineOutcome delim n S := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := getlineBody_fields_of_eq hgb
    exact .threw e hdisj h1 h2 h3 h4 h5 (by rw [hgb])
  cases ht : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.2 with
  | some e =>
    exact key e (Or.inl ht) (by simp only [getlineBody, if_neg hn, getlineAfter, ht])
  | none =>
    cases hd : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.1 with
    | eof =>
      have hgb : getlineBody delim n S =
          ⟨(extractWhile (n - 1) (fun c => !T.eq c delim) S).1.rdbuf, (extractWhile (n - 1) (fun c => !T.eq c delim) S).1.width,
            getlineNone Iostate.goodbit (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1, true,
            (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length, none,
            (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1⟩ :=
        by simp only [getlineBody, if_neg hn, getlineAfter, ht, hd]
      obtain ⟨h1, h2, h3, h4, h5⟩ := getlineBody_fields_of_eq hgb
      exact .eof (Or.inl hd) h5 h1 h2 h3 h4 (by rw [hgb])
    | decided =>
      by_cases hl : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length < n - 1
      · cases hb : Istream.sbumpc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 with
        | error e =>
          exact key e (Or.inr ⟨hd, Or.inr hb⟩) (by
            simp only [getlineBody, if_neg hn, getlineAfter, ht, hd, if_pos hl, hb])
        | ok p =>
          obtain ⟨c', is''⟩ := p
          exact .bump c' is'' hd hl ht hb (by
            simp only [getlineBody, if_neg hn, getlineAfter, ht, hd, if_pos hl, hb])
      · have hge0 : ¬ (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length < n - 1 := hl
        cases hg : Istream.sgetc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 with
        | error e =>
          exact key e (Or.inr ⟨hd, Or.inl hg⟩) (by
            simp only [getlineBody, if_neg hn, getlineAfter, ht, hd, if_neg hge0, hg])
        | ok c =>
          cases he : isEof T c with
          | true =>
            have hgb : getlineBody delim n S =
                ⟨(extractWhile (n - 1) (fun c => !T.eq c delim) S).1.rdbuf,
                  (extractWhile (n - 1) (fun c => !T.eq c delim) S).1.width,
                  getlineNone Iostate.goodbit (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1, true,
                  (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length, none,
                  (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1⟩ :=
              by simp only [getlineBody, if_neg hn, getlineAfter, ht, hd, if_neg hge0, hg, he, if_pos trivial]
            obtain ⟨h1, h2, h3, h4, h5⟩ := getlineBody_fields_of_eq hgb
            exact .eof (Or.inr ⟨hd, c, hg, he⟩) h5 h1 h2 h3 h4 (by rw [hgb])
          | false =>
            cases hq : T.eq (T.to_char c) delim with
            | true =>
              obtain ⟨is'', hb⟩ := Istream.sbumpc_eq_sgetc hg he
              refine .delim _ _ _ hd hg he hq hb ?_
              simp only [getlineBody, if_neg hn, getlineAfter, ht, hd]
              rw [if_neg hge0]
              simp only [hg, if_neg (Bool.not_eq_true _ |>.mpr he), if_pos hq, hb]
            | false =>
              have hlen : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length = n - 1 := by
                simp only [Nat.not_lt] at hge0
                exact Nat.le_antisymm (extractWhile_length (n - 1) (fun c => !T.eq c delim) S) hge0
              refine .full c hd hlen hg he hq ?_
              simp only [getlineBody, if_neg hn, getlineAfter, ht, hd]
              rw [if_neg hge0]
              simp only [hg, if_neg (Bool.not_eq_true _ |>.mpr he), if_neg (Bool.not_eq_true _ |>.mpr hq)]

/-- A successful `sbumpc()` on a stream whose `sgetc()` shows a non-`eof()`
character is a step forward. -/
theorem stepOpt_of_sgetc_sbumpc {X is'' : Istream C T E B} {c c' : T.int_type}
    (hg : Istream.sgetc X = .ok c) (he : isEof T c = false) (hb' : Istream.sbumpc X = .ok (c', is'')) :
    B.stepOpt is''.rdbuf X.rdbuf := by
  obtain ⟨is', hb1⟩ := Istream.sbumpc_eq_sgetc hg he
  rw [hb'] at hb1
  simp only [Except.ok.injEq, Prod.mk.injEq] at hb1
  obtain rfl := hb1.2
  obtain rfl := hb1.1
  exact Istream.sbumpc_step hb' he

/-- [istream.unformatted]/18: whenever the body extracted at least one character, the
buffer moved forward by at least one step (so a loop of such calls cannot run forever). -/
theorem getlineBody_reachPlus_of_count (delim : C) {n : Nat} (hn : n ≠ 0) (S : Istream C T E B)
    (h : 0 < (getlineBody delim n S).count) : B.ReachPlus S.rdbuf (getlineBody delim n S).rdbuf := by
  have hb : 0 < (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length →
      B.ReachPlus S.rdbuf (extractWhile (n - 1) (fun c => !T.eq c delim) S).1.rdbuf :=
    extractWhile_reachPlus_of_length_pos (n - 1) (fun c => !T.eq c delim) S
  have hz : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length = 0 →
      (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = S :=
    extractWhile_eq_of_length_zero (n - 1) (fun c => !T.eq c delim) S
  have pos {is'' : Istream C T E B} (hstep : B.stepOpt is''.rdbuf
      (extractWhile (n - 1) (fun c => !T.eq c delim) S).1.rdbuf)
      (hpos : 0 < (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length) :
      B.ReachPlus S.rdbuf is''.rdbuf :=
    (hb hpos).trans (Streambuf.stepOpt_reach hstep)
  cases getlineBody_outcome delim hn S with
  | threw e _ _ hc hrd _ _ _ =>
    rw [hc] at h
    rw [hrd]
    exact hb h
  | eof _ _ _ hc hrd _ _ =>
    rw [hc] at h
    rw [hrd]
    exact hb h
  | delim c c' is'' _ hs he _ hb' hf =>
    rw [hf] at h ⊢
    simp only [Prod.fst] at h ⊢
    by_cases h0 : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length = 0
    · rw [hz h0] at hs hb'
      exact Streambuf.stepOpt_reachPlus (stepOpt_of_sgetc_sbumpc hs he hb')
    · exact pos (stepOpt_of_sgetc_sbumpc hs he hb') (Nat.pos_of_ne_zero h0)
  | bump c' is'' hd hl ht hb' hf =>
    rw [hf] at h ⊢
    simp only [Prod.fst] at h ⊢
    obtain ⟨c, hg, he, _⟩ := extractWhile_decided_lt (n - 1) (fun c => !T.eq c delim) S hd ht hl
    by_cases h0 : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length = 0
    · rw [hz h0] at hg hb'
      exact Streambuf.stepOpt_reachPlus (stepOpt_of_sgetc_sbumpc hg he hb')
    · exact pos (stepOpt_of_sgetc_sbumpc hg he hb') (Nat.pos_of_ne_zero h0)
  | full c _ hl _ _ _ hf =>
    rw [hf] at h ⊢
    simp only [Prod.fst] at h ⊢
    exact hb h

/-! ### The example's loop -/

/-- The three kinds of line the example's `if` statement distinguishes after a
`getline` call ([istream.unformatted]/23). -/
inductive LineKind where
  /-- `cin.eof()`: "Partial final line" (then `cin.fail()` is false). -/
  | partialFinal
  /-- `!cin.eof() && cin.fail()`: "Partial long line". -/
  | partialLong
  /-- otherwise: a complete line. -/
  | complete
  deriving Repr, DecidableEq, Inhabited

/-- The branch of the example's `if` taken when `cin` is in state `is`. -/
def classify (is : Istream C T E B) : LineKind :=
  if is.eof then .partialFinal else if is.fail then .partialLong else .complete

/-- The loop condition `cin.getline(buffer, 100, '\\n') || cin.gcount()`:
the `getline` call (returning `*this`, converted to `true` iff `fail()` is
false) succeeded, or at least one character was extracted. -/
def loopGuard (is : Istream C T E B) : Bool := !is.fail || decide (0 < is.gcount)

/-- What one iteration of the loop body does to `cin`: in the "Partial long
line" branch, `cin.clear(cin.rdstate() & ~ios_base::failbit)`; in the other
branches nothing. -/
def loopBody (is : Istream C T E B) : Istream C T E B × LineKind :=
  match classify is with
  | .partialLong => ((Istream.clear (is.rdstate.clear Iostate.failbit) is).1, .partialLong)
  | k => (is, k)

/-- `++line_number` is only evaluated in the complete-line branch. -/
def lineInc (k : LineKind) : Nat := if k = .complete then 1 else 0

/-- The example's loop, with at most `k` iterations, on the stream `is`: each
iteration calls `getline(s, n, delim)`, leaves the loop if the condition is
false, otherwise runs the body and continues. Returns `cin` and the number of
complete lines counted from this point. -/
def exampleLoop (impl : Impl) (delim : C) (n : Nat) : Nat → Istream C T E B → Istream C T E B × Nat
  | 0, is => (is, 0)
  | k + 1, is =>
    let r := getline impl delim n is
    if loopGuard r.1 then
      let b := loopBody r.1
      let rest := exampleLoop impl delim n k b.1
      (rest.1, rest.2 + lineInc b.2)
    else (r.1, 0)

/-- The stream `cin` as the body of one iteration leaves it. -/
def nextStream (impl : Impl) (delim : C) (n : Nat) (is : Istream C T E B) : Istream C T E B :=
  (loopBody (getline impl delim n is).1).1

/-- [istream.unformatted]/23: `loopBody` leaves the buffer as it was (the
`clear()` in the "Partial long line" branch only touches the error state). -/
theorem loopBody_rdbuf (is : Istream C T E B) : (loopBody is).1.rdbuf = is.rdbuf := by
  simp only [loopBody, classify]
  split
  · rfl
  · split
    · exact Istream.clear_rdbuf _ _
    · rfl

/-- [istream.unformatted]/23: `loopBody` leaves a stream with `badbit` set as it is
(the "Partial long line" branch clears `failbit` only). -/
theorem loopBody_bad (is : Istream C T E B) (hb : is.rdstate.bad = true) : (loopBody is).1.rdstate.bad = true := by
  simp only [loopBody, classify]
  split
  · simp only [Istream.eof, hb, Istream.clear_rdstate, Iostate.clear, Iostate.failbit, Bool.not_false, Bool.true_and]
  · split
    · simp only [Istream.fail, hb, Istream.clear_rdstate, Iostate.clear, Bool.not_false, Bool.true_and]
    · exact hb

/-- [istream.unformatted]/1: the stream returned by an input function whose
`sentry` object did not convert to `true` (or threw): no input obtained,
`gcount()` set to 0. -/
def abortState (is : Istream C T E B) : Istream C T E B := setGcount unformattedOpts 0 is

/-- [istream.unformatted]/1: `abortState` sets `gcount()` to 0. -/
theorem abortState_gcount (is : Istream C T E B) : (abortState is).gcount = 0 := by
  simp [abortState, setGcount, unformattedOpts]

/-- [istream.unformatted]/1: `abortState` keeps the error state. -/
theorem abortState_rdstate (is : Istream C T E B) : (abortState is).rdstate = is.rdstate :=
  (setGcount_preserves unformattedOpts 0 is).2.1

/-- [istream.unformatted]/1: the stream returned by an input function that
obtained no input keeps the error state of the stream the `sentry` left. -/
theorem setGcount_unformatted_rdstate (is : Istream C T E B) :
    (setGcount unformattedOpts 0 is).rdstate = is.rdstate := (setGcount_preserves unformattedOpts 0 is).2.1

/-- [istream.unformatted]/1: the stream returned by an input function that
obtained no input has `gcount()` 0. -/
theorem setGcount_unformatted_gcount (is : Istream C T E B) :
    (setGcount unformattedOpts 0 is).gcount = 0 := abortState_gcount is

/-- [istream.sentry]/3-5, [istream.unformatted]/1: the `sentry` object of an
unformatted input function never exits by throwing when the stream is good
(`noskipws` is `true`, so no whitespace is extracted and nothing can throw). -/
theorem unformattedSentry_exn_none_of_good (impl : Impl) (is : Istream C T E B) (h : is.good = true) :
    (unformattedSentry impl is).exn = none := by
  rw [unformattedSentry, start_uncleared unformattedOpts is rfl, sentry, h]
  rfl

/-- [istream.sentry]/2: when the stream is not good the sentry's stream has `failbit` set. -/
theorem unformattedSentry_rdstate_of_not_good (impl : Impl) (is : Istream C T E B) (h : is.good = false) :
    (unformattedSentry impl is).stream.rdstate = is.rdstate.or Iostate.failbit := by
  rw [unformattedSentry, start_uncleared unformattedOpts is rfl, sentry, h]
  exact sentryBad_rdstate _

/-- [istream.sentry]/3-5, [istream.unformatted]/1: if the `sentry` object of an
unformatted input function did not throw and did not convert to `true`, the
stream was not good to begin with (the preparation performed when it is good
leaves the error state alone). -/
theorem unformattedSentry_not_good_of_not_ok (impl : Impl) (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = false) :
    is.good = false := by
  have h := (sentry_ok_iff_good impl _ unformattedOpts.noskipws he).symm.trans hk
  cases hgg : is.good with
  | false => rfl
  | true =>
    exfalso
    have hst : (InputFnOpts.start unformattedOpts is).rdstate = Iostate.goodbit := by
      rw [start_uncleared unformattedOpts is rfl]
      exact Istream.good_iff _ |>.mp hgg
    have hs : unformattedSentry impl is = sentryGood impl (InputFnOpts.start unformattedOpts is) true := by
      rw [unformattedSentry, sentry_good_eq impl _ _ (by rw [start_uncleared unformattedOpts is rfl]; exact hgg)]
      rfl
    have h' : (unformattedSentry impl is).stream.good = false := h
    rw [hs] at h'
    simp only [sentryGood, sentryPrepare, Bool.not_true, Bool.false_and, Option.isNone_none, Bool.true_and,
      Istream.good, (flushTie_preserves impl _).1, hst] at h'
    exact Bool.noConfusion h'

/-- [istream.unformatted]/23: the loop condition can only hold after a `getline`
call whose `sentry` object converted to `true` (otherwise `failbit` is set and
`gcount()` is 0, so `cin.getline(...)` is false and `cin.gcount()` is 0). -/
theorem sentry_ok_of_loopGuard (impl : Impl) (delim : C) (n : Nat) {is : Istream C T E B}
    (h : loopGuard (getline impl delim n is).1 = true) :
    (unformattedSentry impl is).exn = none ∧ (unformattedSentry impl is).ok = true := by
  simp only [loopGuard, Istream.fail] at h
  have contra (X : Istream C T E B) (hrd : X.rdstate = is.rdstate.or Iostate.failbit) (hgc : X.gcount = 0)
      (hh : (!(X.rdstate.fail || X.rdstate.bad) || decide (0 < X.gcount)) = true) : False := by
    rw [hrd, hgc, Iostate.or_fail, Iostate.or_bad, Iostate.failbit] at hh
    simp at hh
  cases hexn : (unformattedSentry impl is).exn with
  | some e =>
    exfalso
    have hg : is.good = false := by
      by_cases hg : is.good = true
      · rw [unformattedSentry_exn_none_of_good impl is hg] at hexn
        simp at hexn
      · exact (Bool.not_eq_true _).mp hg
    have hrd' := unformattedSentry_rdstate_of_not_good impl is hg
    rw [getline, inputFunction_exn impl unformattedOpts _ [] is hexn] at h
    exact contra _ (setGcount_unformatted_rdstate _ |>.trans hrd') (setGcount_unformatted_gcount _) h
  | none =>
    cases hk : (unformattedSentry impl is).ok with
    | true => exact ⟨rfl, rfl⟩
    | false =>
      exfalso
      have hg := unformattedSentry_not_good_of_not_ok impl is hexn hk
      have hrd' := unformattedSentry_rdstate_of_not_good impl is hg
      rw [getline, inputFunction_not_ok impl unformattedOpts _ [] is hexn hk] at h
      exact contra _ (setGcount_unformatted_rdstate _ |>.trans hrd') (setGcount_unformatted_gcount _) h

/-- [istream.unformatted]/23: if `cin` has `badbit` set, the next `getline` call
does not obtain input: the `sentry` object converts to `false`, `failbit` is
set and `gcount()` is 0, so the loop condition fails. -/
theorem loopGuard_getline_false_of_bad (impl : Impl) (delim : C) (n : Nat) {is : Istream C T E B}
    (hb : is.rdstate.bad = true) : loopGuard (getline impl delim n is).1 = false := by
  have hg : is.good = false := by
    simp only [Istream.good, Iostate.goodbit]
    cases h : is.rdstate with
    | mk e f b =>
      rw [h] at hb
      cases e <;> cases f <;> cases b <;> first | exact Bool.noConfusion hb | rfl
  have hne : loopGuard (getline impl delim n is).1 ≠ true := by
    intro h
    obtain ⟨hexn, hk⟩ := sentry_ok_of_loopGuard impl delim n h
    have hs : unformattedSentry impl is = sentryBad (InputFnOpts.start unformattedOpts is) := by
      rw [unformattedSentry, sentry_bad_eq impl _ _ (by rw [start_uncleared unformattedOpts is rfl]; exact hg)]
    rw [hs] at hk
    exact absurd hk (by simp [sentryBad_ok])
  exact Bool.not_eq_true _ |>.mp hne

/-- [istream.unformatted]/18: an extraction loop that stops at end-of-file throws nothing. -/
theorem extractWhile_eof_threw_none (max : Nat) (keep : C → Bool) (is : Istream C T E B)
    (h : (extractWhile max keep is).2.2.1 = StopCause.eof) : (extractWhile max keep is).2.2.2 = none := by
  induction max generalizing is with
  | zero => simp [extractWhile] at h
  | succ max ih =>
    simp only [extractWhile] at h ⊢
    cases hs : Istream.sgetc is with
    | error e => simp only [hs] at h; simp at h
    | ok c =>
      simp only [hs] at h ⊢
      cases he : isEof T c with
      | true => rfl
      | false =>
        simp only [he] at h ⊢
        cases hk : keep (T.to_char c) with
        | false => simp only [hk] at h; simp at h
        | true =>
          simp only [hk] at h ⊢
          cases hb : Istream.sbumpc is with
          | error e => simp only [hb] at h; simp at h
          | ok p =>
            obtain ⟨_, is'⟩ := p
            simp only [hb] at h ⊢
            exact ih is' h

/-- [istream.unformatted]/23: `classify` selects the complete-line branch exactly when
neither `eof()` nor `fail()` holds. -/
theorem classify_complete_iff (is : Istream C T E B) :
    classify is = LineKind.complete ↔ is.eof = false ∧ is.fail = false := by
  simp only [classify]
  cases he : is.eof with
  | true => simp
  | false =>
    cases hf : is.fail with
    | true => simp
    | false => simp

/-- [istream.unformatted]/23: `classify` selects the "Partial long line" branch exactly
when `eof()` does not hold but `fail()` does. -/
theorem classify_partialLong_iff (is : Istream C T E B) :
    classify is = LineKind.partialLong ↔ is.eof = false ∧ is.fail = true := by
  simp only [classify]
  cases he : is.eof with
  | true => simp
  | false =>
    cases hf : is.fail with
    | true => simp
    | false => simp

/-- [istream.unformatted]/23: the "Partial final line" branch. When the `getline`
call stops at end-of-file after storing `l`, `cin.eof()` holds, `cin.fail()`
holds exactly when `l` is empty, and `gcount()` is `l.length`. So the loop
condition `getline(...) || gcount()` lets the body run only for a non-empty
final line, and then `cin.fail()` is false, as the comment says. -/
theorem example_partialFinal (impl : Impl) (delim : C) {n : Nat} (hn : n ≠ 0) (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hc : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.2.1 = StopCause.eof) :
    (getline impl delim n is).1.rdstate =
        (if (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length = 0
          then Iostate.eofFail else Iostate.eofbit) ∧
      (getline impl delim n is).1.gcount = (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length ∧
      (getline impl delim n is).2.2 = (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1 ∧
      (loopGuard (getline impl delim n is).1 = true ↔
        0 < (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length) ∧
      (loopGuard (getline impl delim n is).1 = true →
        classify (getline impl delim n is).1 = LineKind.partialFinal ∧ (getline impl delim n is).1.fail = false) := by
  cases getlineBody_outcome delim hn (unformattedSentry impl is).stream with
  | threw e hdisj _ _ _ _ _ _ =>
    rcases hdisj with ht' | ⟨hd', hs'⟩
    · rw [extractWhile_eof_threw_none (n - 1) (fun c => !T.eq c delim) _ hc] at ht'
      simp at ht'
    · rw [hd'] at hc; simp at hc
  | eof _ heof hthrew hcount hrdbuf herr hret =>
  obtain ⟨h1, h2, h3, h4⟩ := getline_of_ok impl delim n is he hk hthrew
  simp only [localError, heof, herr, if_pos trivial, getlineNone] at h1
  simp only [hcount] at h2
  have h1' : (getline impl delim n is).1.rdstate =
      (if (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length = 0
        then Iostate.eofFail else Iostate.eofbit) := by
    by_cases h0 : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length = 0
    · rw [if_pos h0] at h1 ⊢
      rw [h1]
      rfl
    · rw [if_neg h0] at h1 ⊢
      rw [h1]
      rfl
  have hf0 : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length = 0 →
      loopGuard (getline impl delim n is).1 = false := by
    intro h0
    rw [if_pos h0] at h1'
    have hf : (getline impl delim n is).1.fail = true := by
      simp only [Istream.fail, h1', Iostate.eofFail, Bool.true_or]
    simp only [loopGuard, hf, Bool.true_or, Bool.not_true, Bool.false_or, h2, h0, Nat.not_lt_zero]
    rfl
  refine ⟨h1', h2, h4.trans hret, ?_, ?_⟩
  · by_cases h0 : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length = 0
    · rw [hf0 h0]
      constructor
      · intro hh
        exact Bool.noConfusion hh
      · intro hpos
        rw [h0] at hpos
        exact absurd hpos (Nat.not_lt_zero 0)
    · rw [if_neg h0] at h1'
      have hf : (getline impl delim n is).1.fail = false := by
        simp only [Istream.fail, h1', Iostate.eofbit, Bool.false_or, Bool.not_true]
      have htrue : loopGuard (getline impl delim n is).1 = true := by
        simp only [loopGuard, hf, Bool.not_false, Bool.true_or]
      rw [htrue]
      exact ⟨fun _ => Nat.pos_of_ne_zero h0, fun _ => rfl⟩
  · intro h
    by_cases h0 : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length = 0
    · rw [hf0 h0] at h
      exact Bool.noConfusion h
    · rw [if_neg h0] at h1'
      refine ⟨?_, ?_⟩
      · show (if (getline impl delim n is).1.rdstate.eof = true then LineKind.partialFinal
          else if (getline impl delim n is).1.rdstate.fail || (getline impl delim n is).1.rdstate.bad = true then
            LineKind.partialLong else LineKind.complete) = LineKind.partialFinal
        rw [h1']
        rfl
      · simp only [Istream.fail, h1', Iostate.eofbit, Bool.false_or, Bool.not_true]
  | delim c c' is'' hd' _ _ _ _ _ =>
    rw [hd'] at hc
    simp at hc
  | bump c' is'' hd' _ _ _ _ =>
    rw [hd'] at hc
    simp at hc
  | full c' hd' _ _ _ _ _ =>
    rw [hd'] at hc
    simp at hc


/-- [istream.unformatted]/23: the "Partial long line" branch. When `n - 1`
characters were stored and the next character is neither end-of-file nor the
delimiter, `failbit` is set, `eof()` is false and `gcount()` is `n - 1`; the
body then executes `cin.clear(cin.rdstate() & ~ios_base::failbit)`, which
restores `goodbit` and leaves the buffer alone. -/
theorem example_partialLong (impl : Impl) (delim : C) {n : Nat} (hn : n ≠ 0) (is : Istream C T E B)
    {c : T.int_type}
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hd : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.2.1 = StopCause.decided)
    (ht : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.2.2 = none)
    (hl : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length = n - 1)
    (hg : Istream.sgetc (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).1 = .ok c)
    (he2 : isEof T c = false)
    (hq : T.eq (T.to_char c) delim = false) :
    (getline impl delim n is).1.rdstate = Iostate.failbit ∧
      (getline impl delim n is).1.gcount = n - 1 ∧
      (getline impl delim n is).2.2 = (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1 ∧
      classify (getline impl delim n is).1 = LineKind.partialLong ∧
      (loopBody (getline impl delim n is).1).1.rdstate = Iostate.goodbit ∧
      (loopBody (getline impl delim n is).1).2 = LineKind.partialLong ∧
      (loopGuard (getline impl delim n is).1 = true ↔ 0 < n - 1) := by
  cases getlineBody_outcome delim hn (unformattedSentry impl is).stream with
  | threw e hdisj _ _ _ _ _ _ =>
    rcases hdisj with ht' | ⟨_, hs' | hs'⟩
    · rw [ht] at ht'
      simp at ht'
    · rw [hg] at hs'
      simp at hs'
    · obtain ⟨is', hb⟩ := Istream.sbumpc_eq_sgetc hg he2
      rw [hb] at hs'
      simp at hs'
  | eof hdisj _ _ _ _ _ _ =>
    rcases hdisj with hd' | ⟨_, c', hg', he'⟩
    · rw [hd'] at hd
      simp at hd
    · rw [hg] at hg'
      simp only [Except.ok.injEq] at hg'
      rw [← hg', he2] at he'
      exact Bool.noConfusion he'
  | delim c' c'' is'' _ hs he' hq' _ _ =>
    rw [hg] at hs
    simp only [Except.ok.injEq] at hs
    rw [← hs] at hq'
    exact absurd hq' (by rw [hq]; simp)
  | bump c' is'' _ h₂ _ _ _ =>
    rw [hl] at h₂
    simp at h₂
  | full c' hd' hl' hg' he2' hq' hf =>
    obtain ⟨h1, h2, h3, h4⟩ := getline_of_ok impl delim n is he hk (by rw [hf])
    simp only [localError, hf, eof_if_false, Iostate.or_goodbit, getlineNone_failbit] at h1
    simp only [hf] at h2 h4
    have hcls : classify (getline impl delim n is).1 = LineKind.partialLong := by
      rw [classify_partialLong_iff]
      constructor
      · show (getline impl delim n is).1.rdstate.eof = false
        rw [h1]
        rfl
      · show ((getline impl delim n is).1.rdstate.fail || (getline impl delim n is).1.rdstate.bad) = true
        rw [h1]
        rfl
    refine And.intro h1 (And.intro (h2.trans hl) (And.intro h4 (And.intro hcls ?_)))
    refine And.intro ?_ (And.intro ?_ ?_)
    · rw [loopBody, hcls]
      show ((Istream.clear ((getline impl delim n is).1.rdstate.clear Iostate.failbit) (getline impl delim n is).1).1.rdstate) = Iostate.goodbit
      rw [Istream.clear_rdstate, h1]
      rfl
    · rw [loopBody, hcls]
    · have hf : (getline impl delim n is).1.fail = true := by
        simp only [Istream.fail, h1, Iostate.failbit, Bool.true_or]
      have hloop : loopGuard (getline impl delim n is).1 = decide (0 < n - 1) := by
        show (!((getline impl delim n is).1.rdstate.fail || (getline impl delim n is).1.rdstate.bad) || decide (0 < (getline impl delim n is).1.gcount)) = decide (0 < n - 1)
        rw [h1, Iostate.failbit]
        rw [h2, hl]
        rfl
      rw [hloop]
      exact Iff.intro (fun h => of_decide_eq_true h) (fun h => decide_eq_true h)

/-- [istream.unformatted]/23: the complete-line branch. When neither `eof()`
nor `fail()` holds after the `getline` call, the delimiter was extracted and
nothing was thrown: `cin.rdstate()` is `goodbit`, `gcount()` is the number of
stored characters plus one, so `count--` (the comment "Don't include newline
in count") gives the number of stored characters, and `line_number` is incremented. -/
theorem example_complete (impl : Impl) (delim : C) {n : Nat} (hn : n ≠ 0) (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hc : classify (getline impl delim n is).1 = LineKind.complete) :
    (getlineBody delim n (unformattedSentry impl is).stream).threw = none ∧
      (getline impl delim n is).1.rdstate = Iostate.goodbit ∧
      (getline impl delim n is).1.gcount = (getline impl delim n is).2.2.length + 1 ∧
      (getline impl delim n is).2.2.length ≤ n - 1 ∧
      lineInc (classify (getline impl delim n is).1) = 1 ∧
      loopGuard (getline impl delim n is).1 = true := by
  obtain ⟨heof, hfail⟩ := classify_complete_iff _ |>.mp hc
  simp only [Istream.eof, Istream.fail] at heof hfail
  cases getlineBody_outcome delim hn (unformattedSentry impl is).stream with
  | threw e _ ht' _ _ _ _ _ =>
    have hbad := inputFunction_badbit_of_threw impl unformattedOpts (getlineBody delim n) [] is
      (he := he) (hk := hk) (by simpa only [unformattedSentry] using ht')
    have hbad' : (getline impl delim n is).1.rdstate.bad = true := hbad
    rw [hbad'] at hfail
    exact Bool.noConfusion (Bool.or_true _ ▸ hfail)
  | eof _ heof' hthrew' _ _ herr' _ =>
    obtain ⟨h1, _, _, _⟩ := getline_of_ok impl delim n is he hk hthrew'
    have he1 : (getline impl delim n is).1.rdstate.eof = true := by
      rw [h1, localError, heof', herr']
      show ((getlineNone Iostate.goodbit (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1).or Iostate.eofbit).eof = true
      exact Bool.or_true _
    rw [he1] at heof
    exact Bool.noConfusion heof
  | delim c c' is'' _ hs he' hq' hb hf =>
    obtain ⟨h1, h2, h3, h4⟩ := getline_of_ok impl delim n is he hk (by rw [hf])
    simp only [localError, hf, eof_if_false, Iostate.or_goodbit] at h1
    simp only [hf] at h2 h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf]
    · exact h1
    · rw [h2, h4]
    · exact getline_length impl delim n is
    · rw [hc, lineInc]
      rfl
    · simp only [loopGuard, Istream.fail, h1, Iostate.goodbit, Bool.false_or, Bool.not_true, h2,
        decide_eq_true_eq, Nat.succ_pos]
      rfl
  | bump c' is'' _ _ _ _ hf =>
    obtain ⟨h1, h2, h3, h4⟩ := getline_of_ok impl delim n is he hk (by rw [hf])
    simp only [localError, hf, eof_if_false, Iostate.or_goodbit] at h1
    simp only [hf] at h2 h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf]
    · exact h1
    · rw [h2, h4]
    · exact getline_length impl delim n is
    · rw [hc, lineInc]
      rfl
    · simp only [loopGuard, Istream.fail, h1, Iostate.goodbit, Bool.false_or, Bool.not_true, h2,
        decide_eq_true_eq, Nat.succ_pos]
      rfl
  | full c' hd' hl' hg' he2' hq' hf =>
    obtain ⟨h1, _, _, _⟩ := getline_of_ok impl delim n is he hk (by rw [hf])
    rw [hf] at h1
    simp only [localError, eof_if_false, Iostate.or_goodbit, getlineNone_failbit] at h1
    simp only [Istream.fail, h1, Iostate.failbit, Bool.true_or] at hfail
    cases hfail


end CppStd.Iostreams.Part04
