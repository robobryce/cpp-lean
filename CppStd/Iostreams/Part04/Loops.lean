import CppStd.Iostreams.Part04.Loop

/-!
# Extraction loops

The loops shared by the extractors ([istream.extractors]) and the unformatted
input functions ([istream.unformatted]): extract while a predicate holds and
at most `max` characters (`extractWhile`), of which `extractExactly` (`read`,
`readsome`) is a special case. The recursion is structural in the number of
characters still to be extracted.
-/

namespace CppStd.Iostreams.Part04

variable {C : Type} {T : Traits C} {E : Type} {B : Streambuf C T E}

/-- [istream.extractors]/8, [istream.unformatted]/9, [istream.manip]/2: extract
characters as long as the next character satisfies `keep` and at most `max`
characters have been stored. The next character is inspected with
`rdbuf()->sgetc()`; `traits::eof()` ends the loop with cause `eof`; a kept
character is extracted with `rdbuf()->sbumpc()`. Returns the stream, the
extracted characters (in order), the cause and the exception thrown by the
stream buffer, if any. -/
def extractWhile : Nat → (C → Bool) → Istream C T E B → Istream C T E B × List C × StopCause × Option E
  | 0, _, is => (is, [], .decided, none)
  | max + 1, keep, is =>
    match Istream.sgetc is with
    | .error e => (is, [], .decided, some e)
    | .ok c =>
      match isEof T c with
      | true => (is, [], .eof, none)
      | false =>
        match keep (T.to_char c) with
        | false => (is, [], .decided, none)
        | true =>
          match Istream.sbumpc is with
          | .error e => (is, [], .decided, some e)
          | .ok (_, is') =>
            let r := extractWhile max keep is'
            (r.1, T.to_char c :: r.2.1, r.2.2.1, r.2.2.2)

/-- At most `max` characters are stored. ([istream.unformatted]/8). -/
theorem extractWhile_length (max : Nat) (keep : C → Bool) (is : Istream C T E B) :
    (extractWhile max keep is).2.1.length ≤ max := by
  induction max generalizing is with
  | zero => simp [extractWhile]
  | succ max ih =>
    simp only [extractWhile]
    split
    · simp
    · split
      · simp
      · split
        · simp
        · split
          · simp
          · rename_i c' is' hb
            simp only [List.length_cons]
            have := ih is'
            omega

/-- `extractWhile` changes no stream member other than the buffer. ([istream.unformatted]/8). -/
theorem extractWhile_preserves (max : Nat) (keep : C → Bool) (is : Istream C T E B) :
    (extractWhile max keep is).1.rdstate = is.rdstate ∧ (extractWhile max keep is).1.exceptions = is.exceptions ∧
      (extractWhile max keep is).1.skipws = is.skipws ∧ (extractWhile max keep is).1.width = is.width ∧
      (extractWhile max keep is).1.tie = is.tie ∧ (extractWhile max keep is).1.loc = is.loc ∧
      (extractWhile max keep is).1.gcount = is.gcount := by
  induction max generalizing is with
  | zero => simp [extractWhile]
  | succ max ih =>
    simp only [extractWhile]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · rename_i c' is' hb
            obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := Istream.sbumpc_preserves hb
            obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ih is'
            exact ⟨h₁.trans p₁, h₂.trans p₂, h₃.trans p₃, h₄.trans p₄, h₅.trans p₅, h₆.trans p₆, h₇.trans p₇⟩

/-- `extractWhile` only moves the stream buffer forward. ([istream.unformatted]/8). -/
theorem extractWhile_reach (max : Nat) (keep : C → Bool) (is : Istream C T E B) :
    B.Reach is.rdbuf (extractWhile max keep is).1.rdbuf := by
  induction max generalizing is with
  | zero => exact @Streambuf.Reach.refl C T E B _
  | succ max ih =>
    simp only [extractWhile]
    split
    · exact @Streambuf.Reach.refl C T E B _
    · split
      · exact @Streambuf.Reach.refl C T E B _
      · split
        · exact @Streambuf.Reach.refl C T E B _
        · split
          · exact @Streambuf.Reach.refl C T E B _
          · rename_i _ c hs _ he _ _ _ _ is' hb
            exact Streambuf.Reach.trans
              (Streambuf.stepOpt_reach (Istream.sbumpc_step_of_sgetc hs he hb)) (ih is')

/-- [istream.unformatted]/34: `read(s, n)` extracts up to `n` characters,
stopping early at end-of-file. -/
def extractExactly (n : Nat) (is : Istream C T E B) : Istream C T E B × List C × StopCause × Option E :=
  extractWhile n (fun _ => true) is

/-- [istream.unformatted]/31: `read` stores exactly the number of characters it extracted. -/
theorem extractExactly_length (n : Nat) (is : Istream C T E B) :
    (extractExactly n is).2.1.length ≤ n := extractWhile_length _ _ _

/-- If `extractExactly` stopped without an exception and not at end-of-file, it
extracted exactly `n` characters. ([istream.unformatted]/31). -/
theorem extractExactly_decided (n : Nat) (is : Istream C T E B)
    (hc : (extractExactly n is).2.2.1 = StopCause.decided) (he : (extractExactly n is).2.2.2 = none) :
    (extractExactly n is).2.1.length = n := by
  revert hc he
  induction n generalizing is with
  | zero => simp [extractExactly, extractWhile]
  | succ n ih =>
    simp only [extractExactly, extractWhile]
    split
    · intro hc he
      exact absurd he (by simp)
    · split
      · intro hc he
        exact absurd hc (by simp)
      · split
        · intro hc he
          exact absurd he (by simp)
        · rename_i _ c' is' _
          intro hc he
          simp only [List.length_cons]
          exact congrArg (· + 1) (ih is' hc he)

/-- If `extractExactly` stored all `n` characters, it stopped because `n`
characters were extracted (not because of end-of-file). ([istream.unformatted]/31). -/
theorem extractExactly_length_eq_decided (n : Nat) (is : Istream C T E B)
    (hl : (extractExactly n is).2.1.length = n) :
    (extractExactly n is).2.2.1 = StopCause.decided := by
  revert hl
  induction n generalizing is with
  | zero => simp [extractExactly, extractWhile]
  | succ n ih =>
    simp only [extractExactly, extractWhile]
    split
    · intro _
      rfl
    · split
      · intro h
        exact absurd h (by simp)
      · split
        · intro _
          rfl
        · rename_i _ _ _ _ _ _ _ c' is'
          intro hl
          simp only [List.length_cons] at hl
          have hl' : (extractExactly n c').2.1.length = n := by
            unfold extractExactly
            omega
          exact ih c' hl'

/-- [istream.general]/3: `extractExactly` only moves the stream buffer forward. -/
theorem extractExactly_reach (n : Nat) (is : Istream C T E B) :
    B.Reach is.rdbuf (extractExactly n is).1.rdbuf := extractWhile_reach _ _ _

/-- If `extractWhile` stops with cause `decided`, no exception, and fewer
than `max` characters stored, it stopped because the next character fails
`keep`: that character is available (`sgetc()` returns it) and is not `eof()`. ([istream.unformatted]/18). -/
theorem extractWhile_decided_lt (max : Nat) (keep : C → Bool) (is : Istream C T E B)
    (hd : (extractWhile max keep is).2.2.1 = StopCause.decided)
    (ht : (extractWhile max keep is).2.2.2 = none)
    (hl : (extractWhile max keep is).2.1.length < max) :
    ∃ c, Istream.sgetc (extractWhile max keep is).1 = .ok c ∧ isEof T c = false ∧
      keep (T.to_char c) = false := by
  revert is
  induction max with
  | zero => intro is _ _ hl; simp at hl
  | succ max ih =>
    intro is hd ht hl
    simp only [extractWhile] at hd ht hl ⊢
    cases hs : Istream.sgetc is with
    | error e =>
      simp only [hs] at hd ht hl
      simp at ht
    | ok c =>
      simp only [hs] at hd ht hl ⊢
      cases he : isEof T c with
      | true =>
        simp only [he] at hd hl ⊢
        simp at hd
      | false =>
        simp only [he] at hd ht hl ⊢
        cases hk : keep (T.to_char c) with
        | false =>
          simp only [hk] at hd ht hl ⊢
          exact ⟨c, hs, he, hk⟩
        | true =>
          simp only [hk] at hd ht hl ⊢
          cases hb : Istream.sbumpc is with
          | error e =>
            simp only [hb] at hd ht hl
            simp at ht
          | ok p =>
            obtain ⟨_, is'⟩ := p
            simp only [hb] at hd ht hl ⊢
            simp only [List.length_cons] at hl
            obtain ⟨c', hs', he', hk'⟩ := ih is' hd ht (by omega)
            exact ⟨c', hs', he', hk'⟩

end CppStd.Iostreams.Part04
