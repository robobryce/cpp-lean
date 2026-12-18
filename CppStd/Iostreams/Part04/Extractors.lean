import CppStd.Iostreams.Part04.Arithmetic
import CppStd.Iostreams.Part04.Loops

/-!
# `basic_istream::operator>>` for non-arithmetic operands: [istream.extractors]
-/

namespace CppStd.Iostreams.Part04

open Iostate

variable {C : Type} {T : Traits C} {E : Type} {B : Streambuf C T E}

/-! ### Manipulators -/

/-- [istream.extractors]/1-2: `operator>>(basic_istream& (*pf)(basic_istream&))`.
Effects: none (other than the call); returns `pf(*this)`. -/
def extractManipIstream (pf : Istream C T E B → Istream C T E B) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × Istream C T E B :=
  (pf is, none, pf is)

/-- [istream.extractors]/2-3: `is >> pf` returns `pf(is)`. -/
theorem extractManipIstream_returns (pf : Istream C T E B → Istream C T E B) (is : Istream C T E B) :
    (extractManipIstream pf is).2.2 = pf is ∧ (extractManipIstream pf is).1 = pf is := ⟨rfl, rfl⟩

/-- [istream.extractors]/1: this extractor does not behave as a formatted
input function: with the identity manipulator it leaves a `good()` stream with
an empty buffer unchanged, whereas a formatted input function constructs a
`sentry`, which (with `skipws` set) meets end-of-file and sets
`eofbit | failbit` on such a stream. -/
theorem extractManipIstream_not_formatted (impl : Impl) (is : Istream C T E B)
    (hb : is.rdbuf = none) (hg : is.good = true) (hw : is.skipws = true) (ht : is.tie = none) :
    ¬ FormattedInputFunction impl (extractManipIstream (id : Istream C T E B → Istream C T E B)) := by
  intro ⟨body, ret, hf⟩
  have h1 := congrFun hf is
  simp only [extractManipIstream, id_eq] at h1
  have h1' : (is, none, is) = inputFunction impl formattedOpts body ret is := by
    simpa only [id_eq] using h1
  have hA : is = (inputFunction impl formattedOpts body ret is).1 := congrArg Prod.fst h1'
  have hs := sentry_none impl is hg hb hw ht
  have hk : (sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws).ok = false := by
    simp only [InputFnOpts.start, formattedOpts, ite_false]
    exact hs.2
  have h4 := inputFunction_abort_rdstate impl formattedOpts body ret is hk
  rw [← hA] at h4
  rw [start_uncleared formattedOpts is (by simp [formattedOpts])] at h4
  simp only [formattedOpts] at h4
  rw [hs.1, (Istream.good_iff is).1 hg] at h4
  exact Iostate.or_eofFail_ne_goodbit Iostate.goodbit h4.symm

/-- [istream.extractors]/3-4: `operator>>(basic_ios<charT, traits>& (*pf)(basic_ios<charT, traits>&))`.
Effects: calls `pf(*this)`; returns `*this`. -/
def extractManipBasicIos (pf : Istream C T E B → Istream C T E B) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × Istream C T E B :=
  (pf is, none, pf is)

/-- [istream.extractors]/4-6: `is >> pf` for an `ios_base&`-taking manipulator is `pf(is)`. -/
theorem extractManipBasicIos_returns (pf : Istream C T E B → Istream C T E B) (is : Istream C T E B) :
    (extractManipBasicIos pf is).2.2 = pf is ∧ (extractManipBasicIos pf is).1 = pf is := ⟨rfl, rfl⟩

/-- [istream.extractors]/5-6: `operator>>(ios_base& (*pf)(ios_base&))`.
Effects: calls `pf(*this)`; returns `*this`. -/
def extractManipIosBase (pf : Istream C T E B → Istream C T E B) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × Istream C T E B :=
  (pf is, none, pf is)

/-- [istream.extractors]/4-6: `is >> pf` for an `ios_base&`-taking manipulator is `pf(is)`. -/
theorem extractManipIosBase_returns (pf : Istream C T E B → Istream C T E B) (is : Istream C T E B) :
    (extractManipIosBase pf is).2.2 = pf is ∧ (extractManipIosBase pf is).1 = pf is := ⟨rfl, rfl⟩

/-! ### `charT (&s)[N]` -/

/-- [istream.extractors]/7: `n`, the maximum number of characters stored, is
`min(size_t(width()), N)` if `width()` is greater than zero, otherwise `N`. -/
def arrayLimit (width : Nat) (n : Nat) : Nat := if 0 < width then min width n else n

/-- [istream.extractors]/7: at most `N` characters are stored. -/
theorem arrayLimit_le (width n : Nat) : arrayLimit width n ≤ n := by
  simp only [arrayLimit]
  split
  · omega
  · omega

/-- [istream.extractors]/7: with a positive `width()`, `min(width(), N)` characters are stored. -/
theorem arrayLimit_pos (width n : Nat) (hn : n ≠ 0) : 0 < arrayLimit width n := by
  simp only [arrayLimit]
  split
  · omega
  · omega

/-- The body of `operator>>(charT (&s)[N])` on a stream whose `sentry` has
already been constructed: nothing is stored when `n` is 0; otherwise up to
`n - 1` non-whitespace characters are extracted and stored, stopping at
end-of-file or at a whitespace character (which is not extracted). The
result carries the stored characters (without the terminating null
character). ([istream.extractors]/7-9). -/
def arrayBody (n : Nat) (is : Istream C T E B) : Body C T E B (List C) :=
  if arrayLimit is.width n = 0 then ⟨is.rdbuf, 0, Iostate.failbit, false, 0, none, []⟩
  else
    let r := extractWhile (arrayLimit is.width n - 1) (fun c => !is.loc.isSpace c) is
    ⟨r.1.rdbuf, 0, if r.2.1.length = 0 then Iostate.failbit else Iostate.goodbit,
      r.2.2.1 = StopCause.eof, 0, r.2.2.2, r.2.1⟩

/-- [istream.extractors]/7-11: `operator>>(charT (&s)[N])`: a formatted input
function of `in`; after the `sentry` object is constructed, characters are
extracted and stored into `s` until `n - 1` characters are stored, end of
file occurs, or the next character is a whitespace character; then a null
byte is stored in the next position, `width(0)` is called, and `failbit` is
set in the local error state if no characters were extracted. Returns the
stream, the exception and the stored characters. -/
def extractCharArray (impl : Impl) (n : Nat) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × List C :=
  inputFunction impl formattedOpts (arrayBody n) [] is

/-- [istream.extractors]/7: the array extractor is a formatted input function. -/
theorem extractCharArray_formatted (impl : Impl) (n : Nat) :
    FormattedInputFunction (C := C) (T := T) (E := E) (B := B) (α := List C) impl (extractCharArray impl n) := ⟨arrayBody n, [], rfl⟩

/-- [istream.general]/3: the array extractor obtains its input through the stream buffer. -/
theorem extractCharArray_obtains (impl : Impl) (n : Nat) :
    @ObtainsInputViaBuffer C T E B (List C) (extractCharArray impl n) := by
  refine inputFunction_obtains_via_buffer impl _ (arrayBody n) [] ?_
  intro is
  simp only [arrayBody]
  split
  · exact @Streambuf.Reach.refl C T E B _
  · rename_i h
    exact extractWhile_reach _ _ _

/-- [istream.extractors]/7-8: at most `n - 1` characters are stored, so fewer
than `n = arrayLimit(width(), N) ≤ N` characters are extracted. -/
theorem extractCharArray_length (impl : Impl) {n : Nat} (hn : n ≠ 0) (is : Istream C T E B) :
    (extractCharArray impl n is).2.2.length < n := by
  simp only [extractCharArray, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  split
  · rename_i e h
    simp
    omega
  · split
    · simp only [arrayBody]
      split
      · simp
        omega
      · rename_i h
        have hpos : 0 < arrayLimit (formattedSentry impl is).stream.width n := Nat.pos_of_ne_zero h
        have h1 := extractWhile_length (arrayLimit (formattedSentry impl is).stream.width n - 1)
          (fun c => !(formattedSentry impl is).stream.loc.isSpace c) (formattedSentry impl is).stream
        have h2 := arrayLimit_le (formattedSentry impl is).stream.width n
        have h3 := (sentry_preserves impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws).2.2.1
        rw [start_uncleared formattedOpts is (by simp [formattedOpts])] at h3
        simp only [formattedOpts] at h3
        dsimp only
        omega
    · simp
      omega

/-- [istream.extractors]/10: `width(0)` is called: the width is reset unless the
sentry object converted to `false` or its constructor threw. -/
theorem extractCharArray_width (impl : Impl) (n : Nat) (is : Istream C T E B) :
    (extractCharArray impl n is).1.width = 0 ∨
      (sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws).ok = false := by
  simp only [extractCharArray, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  split
  · rename_i e h
    exact Or.inr (sentry_exn_ok_false impl _ _ h)
  · split
    · simp only [arrayBody]
      split
      · dsimp only
        rw [finishInput_width (B := B)]
        exact Or.inl rfl
      · dsimp only
        rw [finishInput_width (B := B)]
        exact Or.inl rfl
    · rename_i hk
      exact Or.inr (Bool.eq_false_iff.mpr hk)

/-- [istream.extractors]/10: if the function extracted no characters, `failbit` is
set in the local error state. -/
theorem extractCharArray_none_failbit (impl : Impl) {n : Nat} (is : Istream C T E B)
    (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = true)
    (hl : (extractCharArray impl n is).2.2 = []) :
    (extractCharArray impl n is).1.rdstate.fail = true := by
  simp only [extractCharArray, inputFunction] at hl ⊢
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl] at hl ⊢
  split at hl
  · rename_i h
    exact absurd (he.symm.trans h) (by simp)
  · simp only [hk, ite_true, arrayBody] at hl ⊢
    have fin : ∀ b : Body C T E B (List C), b.err.fail = true →
        (finishInput formattedOpts b { (formattedSentry impl is).stream with rdbuf := b.rdbuf, width := b.width }).1.rdstate.fail = true := by
      intro b hf
      simp only [finishInput]
      split
      · split
        · simp [Iostate.or_fail, localError, hf]
        · rw [Istream.setstate_rdstate]
          simp [Iostate.or_fail, localError, hf]
      · rw [Istream.setstate_rdstate]
        simp [Iostate.or_fail, localError, hf]
    revert hl
    split
    · intro _
      exact fin _ (by rfl)
    · intro hl
      have h1 : (extractWhile (arrayLimit (formattedSentry impl is).stream.width n - 1)
          (fun c => !(formattedSentry impl is).stream.loc.isSpace c) (formattedSentry impl is).stream).2.1 = [] := hl
      have h0 : (extractWhile (arrayLimit (formattedSentry impl is).stream.width n - 1)
          (fun c => !(formattedSentry impl is).stream.loc.isSpace c) (formattedSentry impl is).stream).2.1.length = 0 := by
        rw [show (extractWhile (arrayLimit (formattedSentry impl is).stream.width n - 1)
          (fun c => !(formattedSentry impl is).stream.loc.isSpace c) (formattedSentry impl is).stream).2.1 =
          ([] : List C) from h1]
        simp
      exact fin _ (by simp [Iostate.failbit, h0])

/-! ### `charT&` -/

/-- The body of `operator>>(charT& c)`: extract a character with
`rdbuf()->sbumpc()`, if one is available, and store it in `c`; otherwise set
`failbit` in the local error state. ([istream.extractors]/12). -/
def charBody (is : Istream C T E B) : Body C T E B (Option C) :=
  match Istream.sbumpc is with
  | .error e => ⟨is.rdbuf, is.width, Iostate.goodbit, false, 0, some e, none⟩
  | .ok (c, is') =>
    if isEof T c then ⟨is.rdbuf, is.width, Iostate.failbit, true, 0, none, none⟩
    else ⟨is'.rdbuf, is.width, Iostate.goodbit, false, 0, none, some (T.to_char c)⟩

/-- [istream.extractors]/12-13: `operator>>(charT& c)`: a formatted input
function of `in`. A character is extracted from `in`, if one is available,
and stored in `c`; otherwise `failbit` is set in the input function's local
error state. Returns the stream, the exception and the stored character. -/
def extractChar (impl : Impl) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × Option C :=
  inputFunction impl formattedOpts charBody none is

/-- [istream.extractors]/9: after `operator>>(charT (&s)[N])`, the array `s`
holds the extracted characters followed by the null character `charT()` in
the next position (the first one when nothing was extracted); the stored
characters, null included, never exceed the array bound `n`. -/
theorem extractCharArray_stored_length (impl : Impl) {n : Nat} (hn : n ≠ 0)
    (is : Istream C T E B) :
    (nullTerminate T (extractCharArray impl n is).2.2).length ≤ n := by
  have h := extractCharArray_length impl hn is
  rw [nullTerminate_length]
  omega

/-- [istream.extractors]/9: the character stored right after the extracted ones
is `charT()`. -/
theorem extractCharArray_stored_last (impl : Impl) (n : Nat) (is : Istream C T E B) :
    (nullTerminate T (extractCharArray impl n is).2.2).getLast? = some T.null_char :=
  nullTerminate_getLast? _ _

/-- [istream.extractors]/9: when no character was extracted, the null character
is stored in the first position of the array. -/
theorem extractCharArray_stored_nil (T : Traits C) :
    nullTerminate T ([] : List C) = [T.null_char] := nullTerminate_nil T

/-- [istream.extractors]/12: the character extractor is a formatted input function. -/
theorem extractChar_formatted (impl : Impl) :
    FormattedInputFunction (C := C) (T := T) (E := E) (B := B) (α := Option C) impl (extractChar impl) :=
  ⟨charBody, none, rfl⟩

/-- [istream.general]/3: the character extractor obtains its input through the stream buffer. -/
theorem extractChar_obtains (impl : Impl) :
    @ObtainsInputViaBuffer C T E B (Option C) (extractChar impl) := by
  refine inputFunction_obtains_via_buffer impl _ charBody none ?_
  intro is
  simp only [charBody]
  split
  · exact @Streambuf.Reach.refl C T E B _
  · split
    · exact @Streambuf.Reach.refl C T E B _
    · rename_i h
      rename_i hs
      exact Streambuf.stepOpt_reach (Istream.sbumpc_step hs (Bool.not_eq_true _ |>.mp h))

/-- [istream.extractors]/12: when the sentry object converts to `true` and
`rdbuf()->sbumpc()` returns a non-eof character, that character is stored in `c`. -/
theorem extractChar_value_of_sbumpc {impl : Impl} {is : Istream C T E B} {c is'}
    (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = true)
    (hb : Istream.sbumpc (formattedSentry impl is).stream = .ok (c, is')) (hc : isEof T c = false) :
    (extractChar impl is).2.2 = some (T.to_char c) := by
  simp only [extractChar, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  split
  · rename_i e h
    exact absurd (he.symm.trans h) (by simp)
  · simp only [hk, ite_true, charBody, hb]
    split
    · rename_i h
      exact absurd (h.symm.trans hc) (by simp)
    · rfl

/-- [istream.extractors]/12: when the sentry object converts to `true` and
`rdbuf()->sbumpc()` returns a non-eof character, the stream's buffer is the one
`sbumpc()` returned. -/
theorem extractChar_rdbuf_of_sbumpc {impl : Impl} {is : Istream C T E B} {c is'}
    (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = true)
    (hb : Istream.sbumpc (formattedSentry impl is).stream = .ok (c, is')) (hc : isEof T c = false) :
    (extractChar impl is).1.rdbuf = is'.rdbuf := by
  simp only [extractChar, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  split
  · rename_i e h
    exact absurd (he.symm.trans h) (by simp)
  · simp only [hk, ite_true, charBody, hb]
    split
    · rename_i h
      exact absurd (h.symm.trans hc) (by simp)
    · simp only [finishInput]
      rw [Istream.setstate_rdbuf]
      rfl

/-- [istream.extractors]/12: when the sentry object converts to `true` and
`rdbuf()->sbumpc()` returns `traits::eof()`, no character is stored in `c`. -/
theorem extractChar_value_eof {impl : Impl} {is : Istream C T E B} {c is'}
    (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = true)
    (hb : Istream.sbumpc (formattedSentry impl is).stream = .ok (c, is')) (hc : isEof T c = true) :
    (extractChar impl is).2.2 = none := by
  simp only [extractChar, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  split
  · rename_i e h
    exact absurd (he.symm.trans h) (by simp)
  · simp only [hk, ite_true, charBody, hb]
    split
    · rfl
    · rename_i h
      exact absurd hc h

/-- [istream.extractors]/12: when the sentry object converts to `true` and
`rdbuf()->sbumpc()` returns `traits::eof()`, `failbit | eofbit` is set. -/
theorem extractChar_state_eof {impl : Impl} {is : Istream C T E B} {c is'}
    (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = true)
    (hb : Istream.sbumpc (formattedSentry impl is).stream = .ok (c, is')) (hc : isEof T c = true) :
    (extractChar impl is).1.rdstate =
      (formattedSentry impl is).stream.rdstate.or (Iostate.failbit.or Iostate.eofbit) := by
  simp only [extractChar, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  split
  · rename_i e h
    exact absurd (he.symm.trans h) (by simp)
  · simp only [hk, ite_true, charBody, hb]
    split
    · simp only [finishInput, Istream.setstate_rdstate]
      rw [(setGcount_preserves formattedOpts _ _).2.1]
      rfl
    · rename_i h
      exact absurd hc h

/-- [istream.extractors]/12: if the sentry object converts to `false`, no
character is stored in `c`. -/
theorem extractChar_value_abort {impl : Impl} {is : Istream C T E B}
    (he : (formattedSentry impl is).exn = none) (hk : (formattedSentry impl is).ok = false) :
    (extractChar impl is).2.2 = none := by
  simp only [extractChar, inputFunction]
  rw [show sentry impl (InputFnOpts.start formattedOpts is) formattedOpts.noskipws = formattedSentry impl is from rfl]
  split
  · rename_i e h
    exact absurd (he.symm.trans h) (by simp)
  · simp only [hk, Bool.false_eq_true, ite_false]

/-! ### `basic_streambuf<charT, traits>*` -/

/-- The body loop shared by `operator>>(basic_streambuf<charT, traits>* sb)` and
`get(sb, delim)`: with an output buffer `ob` whose state is `s`, up to `max`
characters satisfying `keep` are moved from the input stream to the output
sequence controlled by `ob`. Each character is first inspected with
`rdbuf()->sgetc()`; `traits::eof()` ends the loop, and so does a character
with `keep c = false` (which is not extracted). A kept character is inserted
with `ob.sputc(c)`; if the insertion fails, the character is not extracted.
Otherwise the character is extracted with `rdbuf()->sbumpc()` and the loop
continues. Returns the stream, the output buffer state, the number of inserted
characters and the exception thrown by a stream buffer, if any. ([istream.extractors]/14). -/
def insertWhile (ob : Streambuf C T E) (keep : C → Bool) : Nat → Istream C T E B → ob.S → Istream C T E B × ob.S × Nat × Option E
  | 0, is, s => (is, s, 0, none)
  | max + 1, is, s =>
    match Istream.sgetc is with
    | .error e => (is, s, 0, some e)
    | .ok c =>
      if isEof T c then (is, s, 0, none)
      else if keep (T.to_char c) then
        match ob.sputc (T.to_char c) s with
        | .error _ => (is, s, 0, none)
        | .ok (_, s') =>
          match Istream.sbumpc is with
          | .error e => (is, s, 0, some e)
          | .ok (_, is') =>
            let r := insertWhile ob keep max is' s'
            (r.1, r.2.1, r.2.2.1 + 1, r.2.2.2)
      else (is, s, 0, none)

/-- [istream.extractors]/14: the number of characters inserted into `sb` is counted in `gcount()`. -/
theorem insertWhile_count (ob : Streambuf C T E) (keep : C → Bool) (max : Nat) (is : Istream C T E B) (s : ob.S) :
    (insertWhile ob keep max is s).2.2.1 ≤ max := by
  induction max generalizing is s with
  | zero => simp [insertWhile]
  | succ max ih =>
    simp only [insertWhile]
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · split
        · split
          · exact Nat.zero_le _
          · split
            · exact Nat.zero_le _
            · rename_i hb
              exact Nat.succ_le_succ (ih _ _)
        · exact Nat.zero_le _

/-- `insertWhile` changes no stream member other than the buffer. ([istream.extractors]/14). -/
theorem insertWhile_preserves (ob : Streambuf C T E) (keep : C → Bool) (max : Nat) (is : Istream C T E B) (s : ob.S) :
    (insertWhile ob keep max is s).1.rdstate = is.rdstate ∧ (insertWhile ob keep max is s).1.exceptions = is.exceptions ∧
      (insertWhile ob keep max is s).1.skipws = is.skipws ∧ (insertWhile ob keep max is s).1.width = is.width ∧
      (insertWhile ob keep max is s).1.tie = is.tie ∧ (insertWhile ob keep max is s).1.loc = is.loc ∧
      (insertWhile ob keep max is s).1.gcount = is.gcount := by
  induction max generalizing is s with
  | zero => simp [insertWhile]
  | succ max ih =>
    simp only [insertWhile]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split
        · split
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · split
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · rename_i hb
              obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := Istream.sbumpc_preserves hb
              obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ih _ _
              exact ⟨h₁.trans p₁, h₂.trans p₂, h₃.trans p₃, h₄.trans p₄, h₅.trans p₅, h₆.trans p₆, h₇.trans p₇⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `insertWhile` only moves the stream buffer forward. ([istream.extractors]/14). -/
theorem insertWhile_reach (ob : Streambuf C T E) (keep : C → Bool) (max : Nat) (is : Istream C T E B) (s : ob.S) :
    B.Reach is.rdbuf (insertWhile ob keep max is s).1.rdbuf := by
  induction max generalizing is s with
  | zero => exact @Streambuf.Reach.refl C T E B _
  | succ max ih =>
    simp only [insertWhile]
    split
    · exact @Streambuf.Reach.refl C T E B _
    · split
      · exact @Streambuf.Reach.refl C T E B _
      · split
        · split
          · exact @Streambuf.Reach.refl C T E B _
          · split
            · exact @Streambuf.Reach.refl C T E B _
            · rename_i hb
              rename_i _ _ hs h _ _ _ _ _ _ _ _
              exact Streambuf.Reach.trans
                (Streambuf.stepOpt_reach (Istream.sbumpc_step_of_sgetc hs (Bool.not_eq_true _ |>.mp h) hb)) (ih _ _)
        · exact @Streambuf.Reach.refl C T E B _

/-- The body of `operator>>(basic_streambuf<charT, traits>* sb)` on a stream
whose `sentry` has been constructed: move characters into `sb` (initial state
`s`) with `insertWhile`; `failbit` is set in the local error state if no
character was inserted and no exception was thrown. The result is the final
state of `sb`. ([istream.extractors]/14). -/
def streambufBody (impl : Impl) (ob : Streambuf C T E) (s : ob.S) : Istream C T E B → Body C T E B (Option ob.S) :=
  fun is =>
    let r := insertWhile ob (fun _ => true) impl.streamsizeMax.toNat is s
    ⟨r.1.rdbuf, r.1.width, if r.2.2.1 = 0 ∧ r.2.2.2.isNone then Iostate.failbit else Iostate.goodbit,
      false, r.2.2.1, r.2.2.2, some r.2.1⟩

/-- [istream.extractors]/14-16: `operator>>(basic_streambuf<charT, traits>* sb)`
behaves as an unformatted input function. If `sb` is null, it calls
`setstate(failbit)`, which may throw `ios_base::failure`. Otherwise, after a
`sentry` object is constructed, characters are extracted from `*this` and
inserted in the output sequence controlled by `sb` (an abstract stream buffer
`ob` with initial state `s`) until end-of-file on the input sequence, a
failed insertion (in which case the character to be inserted is not
extracted), or an exception (which is caught); `failbit` is set in the local
error state if no characters were inserted. Returns the stream, the exception
and the final state of `sb`. -/
def extractToStreambuf (impl : Impl) (ob : Streambuf C T E) (sb : Option ob.S) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × Option ob.S :=
  match sb with
  | none =>
    let r := Istream.setstate Iostate.failbit is
    (r.1, r.2, none)
  | some s => inputFunction impl unformattedOpts (streambufBody impl ob s) none is

/-- [istream.extractors]/14: with a null `sb`, `setstate(failbit)` is called,
which may throw `ios_base::failure`. -/
theorem extractToStreambuf_null (impl : Impl) (ob : Streambuf C T E) (is : Istream C T E B) :
    (extractToStreambuf impl ob none is).1.rdstate = is.rdstate.or Iostate.failbit ∧
      (extractToStreambuf impl ob none is).2.1 = (Istream.setstate Iostate.failbit is).2 ∧
      (extractToStreambuf impl ob none is).2.2 = none := by
  simp only [extractToStreambuf]
  exact ⟨Istream.setstate_rdstate _ _, trivial, trivial⟩

/-- [istream.extractors]/14: with a non-null `sb`, the extractor is an unformatted input function. -/
theorem extractToStreambuf_unformatted (impl : Impl) (ob : Streambuf C T E) (s : ob.S) :
    UnformattedInputFunction (B := B) impl (fun is : Istream C T E B => extractToStreambuf impl ob (some s) is) :=
  ⟨streambufBody impl ob s, none, funext fun is => by
    simp only [extractToStreambuf]⟩

/-- [istream.general]/3: the stream-buffer extractor obtains its input through the stream buffer. -/
theorem extractToStreambuf_obtains (impl : Impl) (ob : Streambuf C T E) (s : ob.S) :
    @ObtainsInputViaBuffer C T E B (Option ob.S) (fun is => extractToStreambuf impl ob (some s) is) := by
  have hf : (fun is : Istream C T E B => extractToStreambuf impl ob (some s) is) =
      fun is => inputFunction impl unformattedOpts (streambufBody impl ob s) none is := by
    funext is
    simp only [extractToStreambuf]
  rw [hf]
  refine inputFunction_obtains_via_buffer impl _ _ none ?_
  intro is
  simp only [streambufBody]
  exact insertWhile_reach ob _ _ _ _

/-- [istream.unformatted]/1: when the sentry object converts to `true` and no
exception is thrown, `gcount()` is the number of characters inserted into `sb`. -/
theorem extractToStreambuf_gcount (impl : Impl) (ob : Streambuf C T E) (s : ob.S) (is : Istream C T E B)
    (he : (sentry impl (InputFnOpts.start unformattedOpts is) unformattedOpts.noskipws).exn = none)
    (hk : (sentry impl (InputFnOpts.start unformattedOpts is) unformattedOpts.noskipws).ok = true)
    (ht : (insertWhile ob (fun _ => true) impl.streamsizeMax.toNat
      (sentry impl (InputFnOpts.start unformattedOpts is) unformattedOpts.noskipws).stream s).2.2.2 = none) :
    (extractToStreambuf impl ob (some s) is).1.gcount =
      (insertWhile ob (fun _ => true) impl.streamsizeMax.toNat
        (sentry impl (InputFnOpts.start unformattedOpts is) unformattedOpts.noskipws).stream s).2.2.1 ∧
      (extractToStreambuf impl ob (some s) is).1.gcount ≤ impl.streamsizeMax.toNat := by
  simp only [extractToStreambuf]
  rw [inputFunction_gcount_of_ok impl unformattedOpts _ none is he hk ht (by simp [unformattedOpts])]
  simp only [streambufBody]
  exact ⟨trivial, insertWhile_count ob _ _ _ _⟩

end CppStd.Iostreams.Part04
