import CppStd.Iostreams.Part04.Extractors

/-!
# Unformatted input functions: [istream.unformatted]
-/

namespace CppStd.Iostreams.Part04

open Iostate

variable {C : Type} {T : Traits C} {E : Type} {B : Streambuf C T E}

/-- The `sentry` object of an unformatted input function on `is`: constructed
with `noskipws` true; `eofbit` is not cleared first. ([istream.unformatted]/1). -/
def unformattedSentry (impl : Impl) (is : Istream C T E B) : SentryResult C T E B :=
  sentry impl (InputFnOpts.start unformattedOpts is) unformattedOpts.noskipws

/-- Options of the unformatted input functions that first clear `eofbit`
(`putback`, `unget`, `seekg`): `noskipws` true, `eofbit` cleared. ([istream.unformatted]/35). -/
def clearsEofbitOpts : InputFnOpts := ⟨true, true, true⟩

/-- Options of the unformatted input functions that do not count characters
(`sync`, `tellg`): `noskipws` true, `eofbit` not cleared. ([istream.unformatted]/39-41). -/
def noCountOpts : InputFnOpts := ⟨true, false, false⟩

/-- Options of `seekg`: `noskipws` true, `eofbit` cleared, no character count. ([istream.unformatted]/42). -/
def seekOpts : InputFnOpts := ⟨true, true, false⟩

/-- The `sentry` object of `putback()` and `unget()`. ([istream.unformatted]/35). -/
def clearsEofbitSentry (impl : Impl) (is : Istream C T E B) : SentryResult C T E B :=
  sentry impl (InputFnOpts.start clearsEofbitOpts is) clearsEofbitOpts.noskipws

/-- The `sentry` object of `seekg()`. ([istream.unformatted]/42). -/
def seekSentry (impl : Impl) (is : Istream C T E B) : SentryResult C T E B :=
  sentry impl (InputFnOpts.start seekOpts is) seekOpts.noskipws

/-- The `sentry` object of `sync()` and `tellg()`. ([istream.unformatted]/39). -/
def noCountSentry (impl : Impl) (is : Istream C T E B) : SentryResult C T E B :=
  sentry impl (InputFnOpts.start noCountOpts is) noCountOpts.noskipws

/-- [istream.unformatted]/9: the `eofbit` contribution of a body that did not hit end-of-file is `goodbit`. -/
theorem eof_if_false : (if (false : Bool) = true then Iostate.eofbit else Iostate.goodbit) = Iostate.goodbit := by decide

/-- [istream.unformatted]/35: `setstate(badbit)` makes `bad()` true. -/
theorem bad_of_or_badbit (a : Iostate) : (a.or Iostate.badbit).bad = true := by
  simp only [Iostate.or_bad, Iostate.badbit]
  simp

/-- [istream.unformatted]/9: `setstate(failbit)` makes `fail()` true. -/
theorem fail_of_or_failbit (a : Iostate) : (a.or Iostate.failbit).fail = true := by
  simp only [Iostate.or_fail, Iostate.failbit]
  simp

/-- Helper: a Boolean that is not `true` is `false`. ([istream.unformatted]/30). -/
theorem eq_false_of_not_true {b : Bool} (h : ¬(b = true)) : b = false := by
  cases hb : b with
  | false => rfl
  | true => rw [hb] at h; exact absurd h (by simp)

/-! ### `gcount()` -/

/-- [istream.unformatted]/2-3: `gcount()` returns the number of characters
extracted by the last unformatted input function. -/
def gcount (is : Istream C T E B) : Nat := is.gcount

/-! ### `get()` and `get(char_type& c)` -/

/-- Maps a body's result. ([istream.unformatted]/6-7). -/
def Body.mapRet (f : α → β) (b : Body C T E B α) : Body C T E B β :=
  ⟨b.rdbuf, b.width, b.err, b.eof, b.count, b.threw, f b.ret⟩

/-- The body of `get()` and of `get(char_type& c)`: after the `sentry` object
is constructed, a character `c` is extracted with `rdbuf()->sbumpc()`, if one
is available; otherwise `failbit` is set in the input function's local error
state (and `eofbit`, since `sbumpc()` returned `traits::eof()`). The value
returned is `c` (`traits::eof()` if unavailable). ([istream.unformatted]/4-5). -/
def getBody (is : Istream C T E B) : Body C T E B T.int_type :=
  match Istream.sbumpc is with
  | .error e => ⟨is.rdbuf, is.width, Iostate.goodbit, false, 0, some e, T.eof⟩
  | .ok (c, is') =>
    if isEof T c then ⟨is.rdbuf, is.width, Iostate.failbit, true, 0, none, T.eof⟩
    else ⟨is'.rdbuf, is.width, Iostate.goodbit, false, 1, none, c⟩

/-- [istream.unformatted]/4-5: `int_type get()`: an unformatted input function
returning the extracted character, or `traits::eof()` if none is available. -/
def get (impl : Impl) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × T.int_type :=
  inputFunction impl unformattedOpts getBody T.eof is

/-- [istream.unformatted]/6-7: `basic_istream& get(char_type& c)`: an
unformatted input function storing the extracted character in `c`, if any. -/
def getChar (impl : Impl) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × Option C :=
  inputFunction impl unformattedOpts (fun is => (getBody is).mapRet (some ∘ T.to_char)) none is

/-- [istream.unformatted]/4-5: `get()` is an unformatted input function. -/
theorem get_unformatted (impl : Impl) :
    UnformattedInputFunction (C := C) (T := T) (E := E) (B := B) (α := T.int_type) impl (get impl) :=
  ⟨getBody, T.eof, rfl⟩

/-- [istream.unformatted]/6-7: `get(c)` is an unformatted input function. -/
theorem getChar_unformatted (impl : Impl) :
    UnformattedInputFunction (C := C) (T := T) (E := E) (B := B) (α := Option C) impl (getChar impl) :=
  ⟨fun is => (getBody is).mapRet (some ∘ T.to_char), none, rfl⟩

/-- [istream.general]/3: `get()` obtains its input through the stream buffer. -/
theorem getBody_reach (is : Istream C T E B) : B.Reach is.rdbuf (getBody is).rdbuf := by
  simp only [getBody]
  split
  · exact Streambuf.Reach.refl _
  · next _ _ _ hs =>
    split
    · exact Streambuf.Reach.refl _
    · next he => exact Streambuf.stepOpt_reach (Istream.sbumpc_step hs (eq_false_of_not_true he))
/-- [istream.general]/3: `get()` obtains its input through the stream buffer. -/
theorem get_obtains (impl : Impl) : @ObtainsInputViaBuffer C T E B T.int_type (get impl) := by
  refine inputFunction_obtains_via_buffer impl _ getBody T.eof ?_
  intro is
  exact getBody_reach _

/-- [istream.general]/3: `get(c)` obtains its input through the stream buffer. -/
theorem getChar_obtains (impl : Impl) : @ObtainsInputViaBuffer C T E B (Option C) (getChar impl) := by
  refine inputFunction_obtains_via_buffer impl _ (fun is => (getBody is).mapRet (some ∘ T.to_char)) none ?_
  intro is
  simp only [Body.mapRet]
  exact getBody_reach _

/-- [istream.unformatted]/4-5: when the sentry object converts to `true` and
`rdbuf()->sbumpc()` returns a non-eof character `c`, `get()` returns `c` and
`get(c)` stores it. -/
theorem get_value_of_sbumpc {impl : Impl} {is : Istream C T E B} {c is'}
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hb : Istream.sbumpc (unformattedSentry impl is).stream = .ok (c, is')) (hc : isEof T c = false) :
    (get impl is).2.2 = c ∧ (getChar impl is).2.2 = some (T.to_char c) := by
  have hb' : getBody (unformattedSentry impl is).stream =
      ⟨is'.rdbuf, (unformattedSentry impl is).stream.width, Iostate.goodbit, false, 1, none, c⟩ := by
    simp only [getBody, hb]
    split
    · rename_i h
      exact absurd (h.symm.trans hc) (fun h => Bool.noConfusion h)
    · rfl

  simp only [unformattedSentry] at hb'
  constructor
  · simp only [get]
    rw [inputFunction_ret_of_ok impl unformattedOpts getBody T.eof is he hk] <;> simp only [hb'] <;> rfl
  · simp only [getChar]
    rw [inputFunction_ret_of_ok impl unformattedOpts _ none is he hk]
    simp only [hb', Body.mapRet] <;> rfl
/-- [istream.unformatted]/1, /4-5: when a character is extracted, `gcount()`
is 1 and the stream's buffer is the one `sbumpc()` returned. -/
theorem get_gcount_rdbuf_of_sbumpc {impl : Impl} {is : Istream C T E B} {c is'}
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hb : Istream.sbumpc (unformattedSentry impl is).stream = .ok (c, is')) (hc : isEof T c = false) :
    (get impl is).1.gcount = 1 ∧ (get impl is).1.rdbuf = is'.rdbuf := by
  have hb' : getBody (unformattedSentry impl is).stream =
      ⟨is'.rdbuf, (unformattedSentry impl is).stream.width, Iostate.goodbit, false, 1, none, c⟩ := by
    simp only [getBody, hb]
    split
    · rename_i h
      exact absurd (h.symm.trans hc) (fun h => Bool.noConfusion h)
    · rfl

  simp only [unformattedSentry] at hb'
  constructor
  · simp only [get]
    rw [inputFunction_gcount_of_ok impl unformattedOpts getBody T.eof is he hk (by simp only [hb'])
                    (by simp [unformattedOpts])]
    simp only [hb'] <;> rfl
  · simp only [get]
    rw [inputFunction_rdbuf_of_ok impl unformattedOpts getBody T.eof is he hk] <;> simp only [hb'] <;> rfl
/-- [istream.unformatted]/4-5: when `rdbuf()->sbumpc()` returns `traits::eof()`,
`get()` returns `traits::eof()` and `failbit | eofbit` is set. -/
theorem get_value_eof {impl : Impl} {is : Istream C T E B} {c is'}
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hb : Istream.sbumpc (unformattedSentry impl is).stream = .ok (c, is')) (hc : isEof T c = true) :
    (get impl is).2.2 = T.eof ∧
      (get impl is).1.rdstate = (unformattedSentry impl is).stream.rdstate.or Iostate.eofFail := by
  have hb' : getBody (unformattedSentry impl is).stream =
      ⟨(unformattedSentry impl is).stream.rdbuf, (unformattedSentry impl is).stream.width, Iostate.failbit, true, 0, none, T.eof⟩ := by
    simp only [getBody, hb]
    split
    · rfl
    · rename_i h
      exact absurd hc h
  simp only [unformattedSentry] at hb'
  simp only [get]
  constructor
  · rw [inputFunction_ret_of_ok impl unformattedOpts getBody T.eof is he hk]
    simp only [hb'] <;> rfl
  · rw [inputFunction_rdstate_of_ok impl unformattedOpts getBody T.eof is he hk (by simp only [hb'])]
    simp only [hb']
    simp only [localError, unformattedSentry] <;> rfl
/-- [istream.unformatted]/4-5: if the sentry object converts to `false`, `get()`
returns `traits::eof()` and `gcount()` is 0. -/
theorem get_value_abort {impl : Impl} {is : Istream C T E B}
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = false) :
    (get impl is).2.2 = T.eof ∧ (get impl is).1.gcount = 0 := by
  simp only [get]
  rw [inputFunction_not_ok impl unformattedOpts getBody T.eof is he hk]
  exact ⟨rfl, by simp [setGcount, unformattedOpts]⟩
/-- The body of `get(s, n, delim)`: characters are extracted and stored until
`n - 1` characters are stored, end-of-file occurs, or the next available
character `c` equals `delim` (in which case `c` is not extracted). No
characters are stored when `n` is less than one. `failbit` is set in the
local error state if no characters were extracted. ([istream.unformatted]/8-9). -/
def getArrayBody (delim : C) (n : Nat) (is : Istream C T E B) : Body C T E B (List C) :=
  if n = 0 then ⟨is.rdbuf, is.width, Iostate.failbit, false, 0, none, []⟩
  else
    let r := extractWhile (n - 1) (fun c => !T.eq c delim) is
    ⟨r.1.rdbuf, r.1.width, if r.2.1.length = 0 then Iostate.failbit else Iostate.goodbit,
      r.2.2.1 = StopCause.eof, r.2.1.length, r.2.2.2, r.2.1⟩

/-- [istream.unformatted]/8-10: `basic_istream& get(char_type* s, streamsize n, char_type delim)`:
an unformatted input function storing up to `n - 1` characters in `s`. -/
def getArray (impl : Impl) (delim : C) (n : Nat) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × List C :=
  inputFunction impl unformattedOpts (getArrayBody delim n) [] is

/-- [istream.unformatted]/11-12: `get(s, n)` is `get(s, n, widen('\n'))`. -/
def getArrayN (impl : Impl) (n : Nat) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × List C :=
  getArray impl (is.newline) n is

/-- [istream.unformatted]/8-10: `get(s, n, delim)` is an unformatted input function. -/
theorem getArray_unformatted (impl : Impl) (delim : C) (n : Nat) :
    UnformattedInputFunction (C := C) (T := T) (E := E) (B := B) (α := List C) impl (getArray impl delim n) :=
  ⟨getArrayBody delim n, [], rfl⟩

/-- [istream.general]/3: `get(s, n, delim)` obtains its input through the stream buffer. -/
theorem getArray_obtains (impl : Impl) (delim : C) (n : Nat) :
    @ObtainsInputViaBuffer C T E B (List C) (getArray impl delim n) := by
  refine inputFunction_obtains_via_buffer impl _ (getArrayBody delim n) [] ?_
  intro is
  simp only [getArrayBody]
  split
  · exact @Streambuf.Reach.refl C T E B _
  · exact extractWhile_reach _ _ _

/-- [istream.unformatted]/8: at most `n - 1` characters are stored. -/
theorem getArray_length (impl : Impl) (delim : C) (n : Nat) (is : Istream C T E B) :
    (getArray impl delim n is).2.2.length ≤ n - 1 := by
  simp only [getArray]
  cases he : (unformattedSentry impl is).exn with
  | some e =>
    rw [inputFunction_exn impl unformattedOpts _ _ is he]
    simp
  | none =>
    cases hk : (unformattedSentry impl is).ok with
    | false =>
      rw [inputFunction_not_ok impl unformattedOpts _ _ is he hk]
      simp
    | true =>
      rw [inputFunction_ret_of_ok impl unformattedOpts _ [] is he hk]
      simp only [getArrayBody]
      split
      · simp
      · exact extractWhile_length _ _ _

/-- [istream.unformatted]/9: if no characters are extracted, `failbit` is set
in the local error state. -/
theorem getArray_none_failbit (impl : Impl) (delim : C) {n : Nat} (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hn : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.2.2 = none)
    (hl : (getArray impl delim n is).2.2 = []) :
    (getArray impl delim n is).1.rdstate.fail = true := by
  simp only [getArray] at hl ⊢
  simp only [unformattedSentry] at hn
  rcases Nat.eq_zero_or_pos n with hn2 | hn2
  · subst hn2
    rw [inputFunction_rdstate_of_ok impl unformattedOpts _ [] is he hk (by simp [getArrayBody])]
    simp only [getArrayBody, ite_true, localError, Iostate.or_fail, Iostate.failbit, Iostate.goodbit]
    simp
  · rw [inputFunction_ret_of_ok impl unformattedOpts _ [] is he hk] at hl
    simp only [getArrayBody, if_neg (Nat.ne_of_gt hn2)] at hl
    have h0 : (extractWhile (n - 1) (fun c => !T.eq c delim)
        (sentry impl (InputFnOpts.start unformattedOpts is) unformattedOpts.noskipws).stream).2.1.length = 0 := by
      have hl' : (extractWhile (n - 1) (fun c => !T.eq c delim)
          (sentry impl (InputFnOpts.start unformattedOpts is) unformattedOpts.noskipws).stream).2.1 = ([] : List C) := by
        simpa using hl
      rw [hl']
      rfl
    rw [inputFunction_rdstate_of_ok impl unformattedOpts _ [] is he hk (by simp only [getArrayBody, if_neg (Nat.ne_of_gt hn2), hn])]
    simp only [getArrayBody, if_neg (Nat.ne_of_gt hn2), h0, localError, Iostate.or_fail, Iostate.failbit]
    simp
/-- [istream.unformatted]/13-14: `basic_istream& get(basic_streambuf<char_type, traits>& sb, char_type delim)`:
an unformatted input function extracting characters and inserting them into
the output sequence controlled by `sb` (an abstract stream buffer `ob` with
initial state `s`) until end-of-file, a failed insertion (the character is not
extracted), or the next character equals `delim` (not extracted); `failbit`
is set if no characters were inserted. Returns the final state of `sb`. -/
def getStreambufBody (impl : Impl) (ob : Streambuf C T E) (delim : C) (s : ob.S)
    (is : Istream C T E B) : Body C T E B (Option ob.S) :=
  let r := insertWhile ob (fun c => !T.eq c delim) impl.streamsizeMax.toNat is s
  ⟨r.1.rdbuf, r.1.width, if r.2.2.1 = 0 ∧ r.2.2.2.isNone then Iostate.failbit else Iostate.goodbit,
    false, r.2.2.1, r.2.2.2, some r.2.1⟩

/-- [istream.unformatted]/13-15: `basic_istream& get(basic_streambuf<char_type, traits>& sb, char_type delim)`: an unformatted input function; the result is the final state of `sb` (or `none` if it failed). -/
def getStreambuf (impl : Impl) (ob : Streambuf C T E) (delim : C) (s : ob.S) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × Option ob.S :=
  inputFunction impl unformattedOpts (getStreambufBody impl ob delim s) none is

/-- [istream.unformatted]/13-15: `get(sb, delim)` is an unformatted input function. -/
theorem getStreambuf_unformatted (impl : Impl) (ob : Streambuf C T E) (delim : C) (s : ob.S) :
    UnformattedInputFunction (C := C) (T := T) (E := E) (B := B) (α := Option ob.S)
      impl (fun is => getStreambuf impl ob delim s is) :=
  ⟨getStreambufBody impl ob delim s, none, rfl⟩

/-- [istream.unformatted]/16-17: `get(sb)` is `get(sb, widen('\n'))`. -/
def getStreambufN (impl : Impl) (ob : Streambuf C T E) (s : ob.S) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × Option ob.S :=
  getStreambuf impl ob (is.newline) s is

/-- [istream.general]/3: `get(sb, delim)` obtains its input through the stream buffer. -/
theorem getStreambuf_obtains (impl : Impl) (ob : Streambuf C T E) (delim : C) (s : ob.S) :
    @ObtainsInputViaBuffer C T E B (Option ob.S) (fun is => getStreambuf impl ob delim s is) := by
  refine inputFunction_obtains_via_buffer impl _ (getStreambufBody impl ob delim s) none ?_
  intro is
  simp only [getStreambufBody]
  exact insertWhile_reach ob _ _ _ _

/-! ### `getline(char_type* s, streamsize n, char_type delim)` -/

/-- The bits the body of `getline` reports when it stops without having
extracted anything: `failbit` ([istream.unformatted]/20). -/
def getlineNone (err : Iostate) (l : List C) : Iostate :=
  if l.length = 0 then err.or Iostate.failbit else err

/-- What `getline(s, n, delim)` does once its extraction loop stopped with
`r = (stream, stored characters, cause, exception)`: an exception from the
loop is reported; otherwise end-of-file sets `eofbit`; otherwise the stored
characters being fewer than `n - 1` means the loop stopped at the delimiter,
which is extracted; otherwise (`n - 1` characters stored) the next character
is tested in the draft's order: end-of-file sets `eofbit`, the delimiter is
extracted (no `failbit`, /19), anything else sets `failbit`. `failbit` is
added whenever no character was extracted. Returns the stream, the bits
set in the local error state, the `eof` flag, the number of extracted
characters and the exception thrown, if any. ([istream.unformatted]/18-20). -/
def getlineAfter (delim : C) (n : Nat) (r : Istream C T E B × List C × StopCause × Option E) :
    Istream C T E B × Iostate × Bool × Nat × Option E :=
  match r.2.2.2 with
  | some e => (r.1, getlineNone Iostate.goodbit r.2.1, false, r.2.1.length, some e)
  | none =>
    match r.2.2.1 with
    | .eof => (r.1, getlineNone Iostate.goodbit r.2.1, true, r.2.1.length, none)
    | .decided =>
      if r.2.1.length < n - 1 then
        match Istream.sbumpc r.1 with
        | .error e => (r.1, getlineNone Iostate.goodbit r.2.1, false, r.2.1.length, some e)
        | .ok (_, is'') => (is'', Iostate.goodbit, false, r.2.1.length + 1, none)
      else
        match Istream.sgetc r.1 with
        | .error e => (r.1, getlineNone Iostate.goodbit r.2.1, false, r.2.1.length, some e)
        | .ok c =>
          if isEof T c then (r.1, getlineNone Iostate.goodbit r.2.1, true, r.2.1.length, none)
          else if T.eq (T.to_char c) delim then
            match Istream.sbumpc r.1 with
            | .error e => (r.1, getlineNone Iostate.goodbit r.2.1, false, r.2.1.length, some e)
            | .ok (_, is'') => (is'', Iostate.goodbit, false, r.2.1.length + 1, none)
          else (r.1, getlineNone Iostate.failbit r.2.1, false, r.2.1.length, none)

/-- The body of `getline(s, n, delim)`: characters are extracted and stored
(as by `get(s, n, delim)`) until end-of-file, the delimiter (which is
extracted but not stored) or `n - 1` characters are stored, with the
conditions tested in that order ([istream.unformatted]/18-19), then the bits
are set as `getlineAfter` describes. `n` less than one stores nothing and
sets `failbit`. ([istream.unformatted]/18-21). -/
def getlineBody (delim : C) (n : Nat) (is : Istream C T E B) : Body C T E B (List C) :=
  if n = 0 then ⟨is.rdbuf, is.width, Iostate.failbit, false, 0, none, []⟩
  else
    let r := extractWhile (n - 1) (fun c => !T.eq c delim) is
    let a := getlineAfter delim n r
    ⟨a.1.rdbuf, a.1.width, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2, r.2.1⟩

/-- [istream.unformatted]/18-22: `basic_istream& getline(char_type* s, streamsize n, char_type delim)`. -/
def getline (impl : Impl) (delim : C) (n : Nat) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × List C :=
  inputFunction impl unformattedOpts (getlineBody delim n) [] is

/-- [istream.unformatted]/24: `getline(s, n)` is `getline(s, n, widen('\n'))`. -/
def getlineN (impl : Impl) (n : Nat) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × List C :=
  getline impl (is.newline) n is

/-- [istream.unformatted]/18-22: `getline(s, n, delim)` is an unformatted input function. -/
theorem getline_unformatted (impl : Impl) (delim : C) (n : Nat) :
    UnformattedInputFunction (C := C) (T := T) (E := E) (B := B) (α := List C) impl (getline impl delim n) :=
  ⟨getlineBody delim n, [], rfl⟩

/-- [istream.unformatted]/18: at most `n - 1` characters are stored. -/
theorem getline_length (impl : Impl) (delim : C) (n : Nat) (is : Istream C T E B) :
    (getline impl delim n is).2.2.length ≤ n - 1 := by
  simp only [getline]
  cases he : (unformattedSentry impl is).exn with
  | some e =>
    rw [inputFunction_exn impl unformattedOpts _ _ is he]
    simp
  | none =>
    cases hk : (unformattedSentry impl is).ok with
    | false =>
      rw [inputFunction_not_ok impl unformattedOpts _ _ is he hk]
      simp
    | true =>
      rw [inputFunction_ret_of_ok impl unformattedOpts _ [] is he hk]
      simp only [getlineBody]
      split
      · simp
      · exact extractWhile_length _ _ _

/-- Where the body of `getline` leaves the buffer: either at the state the
extraction loop reached, or one `sbumpc()` (the delimiter) further, in which
case `sgetc()` showed a non-eof character before that `sbumpc()`. -/
theorem getlineBody_rdbuf (delim : C) {n : Nat} (hn : n ≠ 0) (S : Istream C T E B) :
    (getlineBody delim n S).rdbuf = (extractWhile (n - 1) (fun c => !T.eq c delim) S).1.rdbuf ∨
      ∃ (c c' : T.int_type) (is'' : Istream C T E B), Istream.sgetc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = .ok c ∧
        isEof T c = false ∧ Istream.sbumpc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = .ok (c', is'') ∧
        (getlineBody delim n S).rdbuf = is''.rdbuf := by
  simp only [getlineBody, if_neg hn, getlineAfter]
  generalize hW : extractWhile (n - 1) (fun c => !T.eq c delim) S = w at ⊢
  cases ht : w.2.2.2 with
  | some e => exact Or.inl rfl
  | none =>
    simp only [ht, Option.isNone_none] at ⊢
    cases hd : w.2.2.1 with
    | eof => exact Or.inl rfl
    | decided =>
      simp only [hd] at ⊢
      by_cases hl : w.2.1.length < n - 1
      · rw [if_pos hl] at ⊢
        cases hb : Istream.sbumpc w.1 with
        | error e => exact Or.inl rfl
        | ok p =>
          obtain ⟨c', is''⟩ := p
          simp only [hb] at ⊢
          rw [← hW] at hd ht hl
          obtain ⟨c, hs, he, _⟩ := extractWhile_decided_lt (n - 1) (fun c => !T.eq c delim) S hd ht hl
          rw [hW] at hs
          exact Or.inr ⟨c, c', is'', hs, he, rfl, rfl⟩
      · rw [if_neg hl] at ⊢
        cases hg : Istream.sgetc w.1 with
        | error e => exact Or.inl rfl
        | ok c =>
          simp only [hg] at ⊢
          by_cases he : isEof T c
          · rw [if_pos he] at ⊢
            exact Or.inl rfl
          · rw [if_neg he] at ⊢
            by_cases hq : T.eq (T.to_char c) delim = true
            · rw [if_pos hq] at ⊢
              cases hb : Istream.sbumpc w.1 with
              | error e => exact Or.inl rfl
              | ok p =>
                obtain ⟨c', is''⟩ := p
                simp only [hb] at ⊢
                exact Or.inr ⟨c, c', is'', rfl, Bool.not_eq_true _ |>.mp he, rfl, rfl⟩
            · rw [if_neg hq] at ⊢
              exact Or.inl rfl

/-- [istream.general]/3: the body of `getline` only moves the stream buffer forward. -/
theorem getlineBody_reach (delim : C) {n : Nat} (hn : n ≠ 0) (S : Istream C T E B) :
    B.Reach S.rdbuf (getlineBody delim n S).rdbuf := by
  have hb := extractWhile_reach (n - 1) (fun c => !T.eq c delim) S
  rcases getlineBody_rdbuf delim hn S with h | ⟨c, c', is'', hs, he, hp, h⟩
  · rw [h]
    exact hb
  · rw [h]
    refine Streambuf.Reach.trans hb (Streambuf.stepOpt_reach ?_)
    exact Istream.sbumpc_step_of_sgetc hs he hp

/-- [istream.general]/3: `getline` obtains its input through the stream buffer. -/
theorem getline_obtains (impl : Impl) (delim : C) (n : Nat) :
    @ObtainsInputViaBuffer C T E B (List C) (getline impl delim n) := by
  refine inputFunction_obtains_via_buffer impl _ (getlineBody delim n) [] ?_
  intro S
  by_cases hn : n = 0
  · simp only [getlineBody, hn, if_pos rfl]
    exact Streambuf.Reach.refl _
  · exact getlineBody_reach _ hn _

/-! ### `ignore(streamsize n, int_type delim)` -/

/-- The loop of `ignore(n, delim)` with `k` characters still to extract:
characters are extracted and discarded until `k` characters have been
extracted, end-of-file occurs, or the next available character equals `delim`
(in which case it is extracted). ([istream.unformatted]/25). -/
def ignoreLoop (delim : C) : Nat → Istream C T E B → Istream C T E B × StopCause × Option E
  | 0, is => (is, .decided, none)
  | k + 1, is =>
    match Istream.sgetc is with
    | .error e => (is, .decided, some e)
    | .ok c =>
      if isEof T c then (is, .eof, none)
      else
        match Istream.sbumpc is with
        | .error e => (is, .decided, some e)
        | .ok (_, is') =>
          if T.eq (T.to_char c) delim then (is', .decided, none)
          else ignoreLoop delim k is'

/-- [istream.general]/3: the loop of `ignore` only moves the stream buffer forward. -/
theorem ignoreLoop_reach (delim : C) (k : Nat) (is : Istream C T E B) :
    B.Reach is.rdbuf (ignoreLoop delim k is).1.rdbuf := by
  induction k generalizing is with
  | zero => exact Streambuf.Reach.refl _
  | succ k ih =>
    simp only [ignoreLoop]
    split
    · exact Streambuf.Reach.refl _
    · split
      · exact Streambuf.Reach.refl _
      · split
        · exact Streambuf.Reach.refl _
        · rename_i _ _ hs he _ _ _ hb
          split
          · exact Streambuf.stepOpt_reach (Istream.sbumpc_step_of_sgetc hs (eq_false_of_not_true he) hb)
          · exact Streambuf.Reach.trans
              (Streambuf.stepOpt_reach (Istream.sbumpc_step_of_sgetc hs (eq_false_of_not_true he) hb)) (ih _)
/-- The body of `ignore(n, delim)`: the loop runs with `n` characters to
extract; end-of-file sets `eofbit` in the local error state. ([istream.unformatted]/25). -/
def ignoreBody (delim : C) (n : Nat) (is : Istream C T E B) : Body C T E B Unit :=
  let r := ignoreLoop delim n is
  ⟨r.1.rdbuf, r.1.width, Iostate.goodbit, r.2.1 = StopCause.eof, 0, r.2.2, ()⟩

/-- [istream.unformatted]/25-26: `basic_istream& ignore(streamsize n = 1, int_type delim = traits::eof())`:
an unformatted input function extracting and discarding characters. The
delimiter is given as a character; `traits::eof()` as delimiter (which never
compares equal to a character) is modelled by `none`. -/
def ignoreBody' (n : Nat) (delim : Option C) (is : Istream C T E B) : Body C T E B Unit :=
  match delim with
  | none => ⟨(extractExactly n is).1.rdbuf, is.width, Iostate.goodbit,
      (extractExactly n is).2.2.1 = StopCause.eof, 0, (extractExactly n is).2.2.2, ()⟩
  | some d => ignoreBody d n is

/-- [istream.unformatted]/25-26: `basic_istream& ignore(streamsize n, int_type delim)`: an unformatted input function; the result is `*this` (a unit). -/
def ignore (impl : Impl) (n : Nat) (delim : Option C) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × Unit :=
  inputFunction impl unformattedOpts (ignoreBody' n delim) () is

/-- [istream.unformatted]/25-26: `ignore(n, delim)` is an unformatted input function. -/
theorem ignore_unformatted (impl : Impl) (n : Nat) (delim : Option C) :
    UnformattedInputFunction (C := C) (T := T) (E := E) (B := B) (α := Unit) impl (ignore impl n delim) :=
  ⟨ignoreBody' n delim, (), rfl⟩

/-- [istream.general]/3: `ignore` obtains its input through the stream buffer. -/
theorem ignore_obtains (impl : Impl) (n : Nat) (delim : Option C) :
    @ObtainsInputViaBuffer C T E B Unit (ignore impl n delim) := by
  refine inputFunction_obtains_via_buffer impl _ (ignoreBody' n delim) () ?_
  intro is
  simp only [ignoreBody']
  split
  · exact extractExactly_reach n _
  · exact ignoreLoop_reach _ _ _
/-- With `traits::eof()` as delimiter (or no delimiter), `ignore(n)` extracts
exactly `n` characters unless end-of-file occurs first. ([istream.unformatted]/25). -/
theorem ignore_extractExactly (impl : Impl) (n : Nat) (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hn : (extractExactly n (unformattedSentry impl is).stream).2.2.2 = none) :
    (ignore impl n none is).1.rdbuf = (extractExactly n (unformattedSentry impl is).stream).1.rdbuf ∧
      (ignore impl n none is).1.gcount = 0 ∧
      (ignore impl n none is).1.rdstate = (unformattedSentry impl is).stream.rdstate.or
        (if (extractExactly n (unformattedSentry impl is).stream).2.2.1 = StopCause.eof then Iostate.eofbit else Iostate.goodbit) := by
  simp only [ignore]
  simp only [unformattedSentry] at hn
  constructor
  · rw [inputFunction_rdbuf_of_ok impl unformattedOpts _ () is he hk]
    rfl
  · constructor
    · rw [inputFunction_gcount_of_ok impl unformattedOpts _ () is he hk (by simp only [ignoreBody', hn])
                      (by simp [unformattedOpts])]
      rfl
    · rw [inputFunction_rdstate_of_ok impl unformattedOpts _ () is he hk (by simp only [ignoreBody', hn])]
      simp only [localError, ignoreBody', decide_eq_true_eq, unformattedSentry]
      rfl
/-- The body of `peek()`: the current input character is read with
`rdbuf()->sgetc()` but not extracted; `traits::eof()` is returned and
`failbit | eofbit` set if none is available. ([istream.unformatted]/29-30). -/
def peekBody (is : Istream C T E B) : Body C T E B T.int_type :=
  match Istream.sgetc is with
  | .error e => ⟨is.rdbuf, is.width, Iostate.goodbit, false, 0, some e, T.eof⟩
  | .ok c =>
    if isEof T c then ⟨is.rdbuf, is.width, Iostate.failbit, true, 0, none, T.eof⟩
    else ⟨is.rdbuf, is.width, Iostate.goodbit, false, 0, none, c⟩

/-- [istream.unformatted]/29-30: `int_type peek()`: an unformatted input
function returning the current input character without extracting it. -/
def peek (impl : Impl) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × T.int_type :=
  inputFunction impl unformattedOpts peekBody T.eof is

/-- [istream.unformatted]/29-30: `peek()` is an unformatted input function. -/
theorem peek_unformatted (impl : Impl) :
    UnformattedInputFunction (C := C) (T := T) (E := E) (B := B) (α := T.int_type) impl (peek impl) :=
  ⟨peekBody, T.eof, rfl⟩

/-- [istream.unformatted]/29-30: when the sentry object converts to `true` and
`rdbuf()->sgetc()` returns a non-eof character, `peek()` returns it and
extracts nothing: `gcount()` is 0 and the buffer is unchanged. -/
theorem peek_value_of_sgetc {impl : Impl} {is : Istream C T E B} {c}
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hb : Istream.sgetc (unformattedSentry impl is).stream = .ok c) (hc : isEof T c = false) :
    (peek impl is).2.2 = c ∧ (peek impl is).1.gcount = 0 ∧
      (peek impl is).1.rdbuf = (unformattedSentry impl is).stream.rdbuf := by
  have hb' : peekBody (unformattedSentry impl is).stream =
      ⟨(unformattedSentry impl is).stream.rdbuf, (unformattedSentry impl is).stream.width, Iostate.goodbit, false, 0, none, c⟩ := by
    simp only [peekBody, hb]
    split
    · rename_i h
      exact absurd (h.symm.trans hc) (fun h => Bool.noConfusion h)
    · rfl
  simp only [unformattedSentry] at hb'
  simp only [peek]
  refine ⟨?_, ?_, ?_⟩
  · rw [inputFunction_ret_of_ok impl unformattedOpts peekBody T.eof is he hk]
    simp only [hb'] <;> rfl
  · rw [inputFunction_gcount_of_ok impl unformattedOpts peekBody T.eof is he hk (by simp only [hb'])
                    (by simp [unformattedOpts])]
    simp only [hb'] <;> rfl
  · rw [inputFunction_rdbuf_of_ok impl unformattedOpts peekBody T.eof is he hk]
    simp only [hb'] <;> rfl
/-- [istream.unformatted]/30: when `rdbuf()->sgetc()` returns `traits::eof()`,
`peek()` returns `traits::eof()` and `failbit | eofbit` is set. -/
theorem peek_value_eof {impl : Impl} {is : Istream C T E B} {c}
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hb : Istream.sgetc (unformattedSentry impl is).stream = .ok c) (hc : isEof T c = true) :
    (peek impl is).2.2 = T.eof ∧
      (peek impl is).1.rdstate = (unformattedSentry impl is).stream.rdstate.or Iostate.eofFail := by
  have hb' : peekBody (unformattedSentry impl is).stream =
      ⟨(unformattedSentry impl is).stream.rdbuf, (unformattedSentry impl is).stream.width, Iostate.failbit, true, 0, none, T.eof⟩ := by
    simp only [peekBody, hb]
    split
    · rfl
    · rename_i h
      exact absurd hc h
  simp only [unformattedSentry] at hb'
  simp only [peek]
  constructor
  · rw [inputFunction_ret_of_ok impl unformattedOpts peekBody T.eof is he hk]
    simp only [hb'] <;> rfl
  · rw [inputFunction_rdstate_of_ok impl unformattedOpts peekBody T.eof is he hk (by simp only [hb'])]
    simp only [hb']
    simp only [localError, unformattedSentry] <;> rfl
/-- The body of `read(s, n)`: `n` characters are extracted and stored,
stopping early only at end-of-file; `failbit` is set if fewer than `n` were
stored. ([istream.unformatted]/31). -/
def readBody (n : Nat) (is : Istream C T E B) : Body C T E B (List C) :=
  let r := extractExactly n is
  ⟨r.1.rdbuf, r.1.width, if r.2.1.length < n then Iostate.failbit else Iostate.goodbit,
    r.2.2.1 = StopCause.eof, r.2.1.length, r.2.2.2, r.2.1⟩

/-- [istream.unformatted]/31-32: `basic_istream& read(char_type* s, streamsize n)`. -/
def read (impl : Impl) (n : Nat) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × List C :=
  inputFunction impl unformattedOpts (readBody n) [] is

/-- [istream.unformatted]/31-32: `read(s, n)` is an unformatted input function. -/
theorem read_unformatted (impl : Impl) (n : Nat) :
    UnformattedInputFunction (C := C) (T := T) (E := E) (B := B) (α := List C) impl (read impl n) :=
  ⟨readBody n, [], rfl⟩

/-- [istream.general]/3: `read` obtains its input through the stream buffer. -/
theorem read_obtains (impl : Impl) (n : Nat) : @ObtainsInputViaBuffer C T E B (List C) (read impl n) := by
  refine inputFunction_obtains_via_buffer impl _ (readBody n) [] ?_
  intro is
  simp only [readBody]
  exact extractExactly_reach n _

/-- [istream.unformatted]/31: when the sentry object converts to `true`, `read(s, n)`
stores the `extractExactly` result, `gcount()` is the number of stored
characters (if no exception was thrown), `failbit` is set iff fewer than `n`
were stored and `eofbit` iff end-of-file was reached. -/
theorem read_of_ok (impl : Impl) (n : Nat) (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (ht : (extractExactly n (unformattedSentry impl is).stream).2.2.2 = none) :
    (read impl n is).2.2 = (extractExactly n (unformattedSentry impl is).stream).2.1 ∧
      (read impl n is).1.rdstate = (unformattedSentry impl is).stream.rdstate.or
        ((if (extractExactly n (unformattedSentry impl is).stream).2.1.length < n then Iostate.failbit else Iostate.goodbit).or
          (if (extractExactly n (unformattedSentry impl is).stream).2.2.1 = StopCause.eof then Iostate.eofbit else Iostate.goodbit)) := by
  simp only [read]
  simp only [unformattedSentry] at ht
  constructor
  · rw [inputFunction_ret_of_ok impl unformattedOpts (readBody n) [] is he hk]
    rfl
  · rw [inputFunction_rdstate_of_ok impl unformattedOpts (readBody n) [] is he hk (by simp only [readBody, ht])]
    simp only [readBody, localError, decide_eq_true_eq, unformattedSentry]
    rfl
/-- [istream.unformatted]/1, /31: when `read(s, n)` throws no exception, `gcount()`
is the number of stored characters. -/
theorem read_gcount_of_ok (impl : Impl) (n : Nat) (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (ht : (extractExactly n (unformattedSentry impl is).stream).2.2.2 = none) :
    (read impl n is).1.gcount = (extractExactly n (unformattedSentry impl is).stream).2.1.length := by
  simp only [read]
  simp only [unformattedSentry] at ht
  exact inputFunction_gcount_of_ok impl unformattedOpts _ [] is he hk
    (by simp only [readBody, ht]) (by simp [unformattedOpts])
/-- [istream.unformatted]/31: if `read(s, n)` stops because end-of-file
occurs before `n` characters are stored, `failbit | eofbit` is set. -/
theorem read_eof_failbit (impl : Impl) (n : Nat) (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (ht : (extractExactly n (unformattedSentry impl is).stream).2.2.2 = none)
    (hc : (extractExactly n (unformattedSentry impl is).stream).2.2.1 = StopCause.eof) :
    (read impl n is).1.rdstate = (unformattedSentry impl is).stream.rdstate.or Iostate.eofFail := by
  rw [(read_of_ok impl n is he hk ht).2]
  have hl : (extractExactly n (unformattedSentry impl is).stream).2.1.length < n := by
    cases Nat.lt_or_ge (extractExactly n (unformattedSentry impl is).stream).2.1.length n with
    | inl h => exact h
    | inr h =>
      exfalso
      have heq : (extractExactly n (unformattedSentry impl is).stream).2.1.length = n :=
        Nat.le_antisymm (extractExactly_length n _) h
      rw [extractExactly_length_eq_decided n _ heq] at hc
      exact absurd hc (fun h => by cases h)
  simp only [hc, hl, decide_eq_true_eq, ite_true, Iostate.or_goodbit, Iostate.eofFail]
  rfl
/-- [istream.unformatted]/33-34: `streamsize readsome(char_type* s, streamsize n)`:
an unformatted input function. If `rdbuf()->in_avail()` is `-1`, `eofbit` is
set and nothing is stored; otherwise up to `min(in_avail(), n)` characters are
extracted and stored. The result is the number of stored characters. -/
def readsomeBody (n : Nat) (is : Istream C T E B) : Body C T E B Nat :=
  let r := extractExactly (min (Istream.in_avail is).toNat n) is
  ⟨r.1.rdbuf, r.1.width, Iostate.goodbit, Istream.in_avail is = -1, r.2.1.length, r.2.2.2, r.2.1.length⟩

/-- [istream.unformatted]/33-34: `streamsize readsome(char_type* s, streamsize n)`: an unformatted input function returning the number of characters extracted. -/
def readsome (impl : Impl) (n : Nat) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × Nat :=
  inputFunction impl unformattedOpts (readsomeBody n) 0 is

/-- [istream.unformatted]/33-34: `readsome(s, n)` is an unformatted input function. -/
theorem readsome_unformatted (impl : Impl) (n : Nat) :
    UnformattedInputFunction (C := C) (T := T) (E := E) (B := B) (α := Nat) impl (readsome impl n) :=
  ⟨readsomeBody n, 0, rfl⟩

/-- [istream.unformatted]/33: at most `min(in_avail(), n)` characters are read. -/
theorem readsome_le (impl : Impl) (n : Nat) (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true) :
    (readsome impl n is).2.2 ≤ min (Istream.in_avail (unformattedSentry impl is).stream).toNat n ∧
      (readsome impl n is).2.2 ≤ n := by
  simp only [readsome]
  rw [inputFunction_ret_of_ok impl unformattedOpts _ 0 is he hk]
  simp only [readsomeBody]
  exact ⟨extractExactly_length _ _, Nat.le_trans (extractExactly_length _ _) (Nat.min_le_right _ _)⟩
/-- The body of `putback(c)`: if `rdbuf()` is not null, `rdbuf()->sputbackc(c)`
is called; if it returns `traits::eof()` (or `rdbuf()` is null), `badbit` is
set in the local error state. Nothing is extracted, so `gcount()` becomes 0. ([istream.unformatted]/35). -/
def putbackBody (c : C) (is : Istream C T E B) : Body C T E B Unit :=
  match Istream.sputbackc c is with
  | .error e => ⟨is.rdbuf, is.width, Iostate.goodbit, false, 0, some e, ()⟩
  | .ok (r, is') =>
    if isEof T r then ⟨is.rdbuf, is.width, Iostate.badbit, false, 0, none, ()⟩
    else ⟨is'.rdbuf, is.width, Iostate.goodbit, false, 0, none, ()⟩

/-- The body of `unget()`: as `putback`, with `rdbuf()->sungetc()`. ([istream.unformatted]/37). -/
def ungetBody (is : Istream C T E B) : Body C T E B Unit :=
  match Istream.sungetc is with
  | .error e => ⟨is.rdbuf, is.width, Iostate.goodbit, false, 0, some e, ()⟩
  | .ok (r, is') =>
    if isEof T r then ⟨is.rdbuf, is.width, Iostate.badbit, false, 0, none, ()⟩
    else ⟨is'.rdbuf, is.width, Iostate.goodbit, false, 0, none, ()⟩

/-- [istream.unformatted]/35-36: `basic_istream& putback(char_type c)`: behaves
as an unformatted input function, except that `eofbit` is cleared first. -/
def putback (impl : Impl) (c : C) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × Unit :=
  inputFunction impl clearsEofbitOpts (putbackBody c) () is

/-- [istream.unformatted]/37-38: `basic_istream& unget()`: behaves as an
unformatted input function, except that `eofbit` is cleared first. -/
def unget (impl : Impl) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × Unit :=
  inputFunction impl clearsEofbitOpts ungetBody () is

/-- [istream.unformatted]/35: when the sentry object converts to `true` and
`rdbuf()->sputbackc(c)` succeeds, the stream's buffer is the one returned and
`gcount()` is 0. -/
theorem putback_of_sputbackc {impl : Impl} {c : C} {is : Istream C T E B} {r is'}
    (he : (clearsEofbitSentry impl is).exn = none)
    (hk : (clearsEofbitSentry impl is).ok = true)
    (hb : Istream.sputbackc c (clearsEofbitSentry impl is).stream = .ok (r, is'))
    (hr : isEof T r = false) :
    (putback impl c is).1.rdbuf = is'.rdbuf ∧ (putback impl c is).1.gcount = 0 := by
  have hb' : putbackBody c (clearsEofbitSentry impl is).stream =
      ⟨is'.rdbuf, (clearsEofbitSentry impl is).stream.width, Iostate.goodbit, false, 0, none, ()⟩ := by
    simp only [putbackBody, hb]
    split
    · rename_i h
      exact absurd (h.symm.trans hr) (fun h => Bool.noConfusion h)
    · rfl
  simp only [putback]
  simp only [clearsEofbitSentry] at hb'
  constructor
  · rw [inputFunction_rdbuf_of_ok impl clearsEofbitOpts _ () is he hk]
    simp only [hb'] <;> rfl
  · rw [inputFunction_gcount_of_ok impl clearsEofbitOpts _ () is he hk (by simp only [hb']) (by simp [clearsEofbitOpts])]
    simp only [hb'] <;> rfl
/-- [istream.unformatted]/35: if `rdbuf()` is null or `rdbuf()->sputbackc(c)`
returns `traits::eof()`, `badbit` is set. -/
theorem putback_badbit {impl : Impl} {c : C} {is : Istream C T E B} {r is'}
    (he : (clearsEofbitSentry impl is).exn = none)
    (hk : (clearsEofbitSentry impl is).ok = true)
    (hb : Istream.sputbackc c (clearsEofbitSentry impl is).stream = .ok (r, is'))
    (hr : isEof T r = true) :
    (putback impl c is).1.rdstate.bad = true := by
  have hb' : putbackBody c (clearsEofbitSentry impl is).stream =
      ⟨(clearsEofbitSentry impl is).stream.rdbuf, (clearsEofbitSentry impl is).stream.width, Iostate.badbit, false, 0, none, ()⟩ := by
    simp only [putbackBody, hb]
    split
    · rfl
    · rename_i h
      exact absurd hr h
  simp only [putback]
  simp only [clearsEofbitSentry] at hb'
  rw [inputFunction_rdstate_of_ok impl clearsEofbitOpts _ () is he hk (by simp only [hb'])] <;>
    (simp only [hb', localError]; first | exact bad_of_or_badbit _ | (rw [eof_if_false, Iostate.or_goodbit]; exact bad_of_or_badbit _))
/-- [istream.unformatted]/37: when the sentry object converts to `true` and
`rdbuf()->sungetc()` succeeds, the stream's buffer is the one returned and
`gcount()` is 0. -/
theorem unget_of_sungetc {impl : Impl} {is : Istream C T E B} {r is'}
    (he : (clearsEofbitSentry impl is).exn = none)
    (hk : (clearsEofbitSentry impl is).ok = true)
    (hb : Istream.sungetc (clearsEofbitSentry impl is).stream = .ok (r, is'))
    (hr : isEof T r = false) :
    (unget impl is).1.rdbuf = is'.rdbuf ∧ (unget impl is).1.gcount = 0 := by
  have hb' : ungetBody (clearsEofbitSentry impl is).stream =
      ⟨is'.rdbuf, (clearsEofbitSentry impl is).stream.width, Iostate.goodbit, false, 0, none, ()⟩ := by
    simp only [ungetBody, hb]
    split
    · rename_i h
      exact absurd (h.symm.trans hr) (fun h => Bool.noConfusion h)
    · rfl
  simp only [unget]
  simp only [clearsEofbitSentry] at hb'
  constructor
  · rw [inputFunction_rdbuf_of_ok impl clearsEofbitOpts _ () is he hk]
    simp only [hb'] <;> rfl
  · rw [inputFunction_gcount_of_ok impl clearsEofbitOpts _ () is he hk (by simp only [hb']) (by simp [clearsEofbitOpts])]
    simp only [hb'] <;> rfl
/-- The body of `sync()`: `rdbuf()->pubsync()` is called; if it returns `-1`
(or `rdbuf()` is null), `badbit` is set. Nothing is extracted. ([istream.unformatted]/39). -/
def syncBody (is : Istream C T E B) : Body C T E B Int :=
  match Istream.pubsync is with
  | .error e => ⟨is.rdbuf, is.width, Iostate.goodbit, false, 0, some e, -1⟩
  | .ok (r, is') =>
    if r = -1 then ⟨is.rdbuf, is.width, Iostate.badbit, false, 0, none, -1⟩
    else ⟨is'.rdbuf, is.width, Iostate.goodbit, false, 0, none, r⟩

/-- [istream.unformatted]/39: `int sync()`: behaves as an unformatted input
function, except that it does not count characters. -/
def sync (impl : Impl) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × Int :=
  inputFunction impl noCountOpts syncBody (-1) is

/-- The body of `tellg()`: `rdbuf()->pubseekoff(0, cur, in)` is called; if it
returns `pos_type(-1)`, `failbit` is set. ([istream.unformatted]/41). -/
def tellgBody (is : Istream C T E B) : Body C T E B T.pos_type :=
  match Istream.pubseekoff T.zero_off .cur Openmode.iosIn is with
  | .error e => ⟨is.rdbuf, is.width, Iostate.goodbit, false, 0, some e, T.pos_fail⟩
  | .ok (p, is') =>
    if T.pos_eq p T.pos_fail then ⟨is.rdbuf, is.width, Iostate.failbit, false, 0, none, T.pos_fail⟩
    else ⟨is'.rdbuf, is.width, Iostate.goodbit, false, 0, none, p⟩

/-- [istream.unformatted]/40-41: `pos_type tellg()`: behaves as an unformatted
input function, except that it does not count characters; returns
`pos_type(-1)` if `failbit` is set. -/
def tellg (impl : Impl) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × T.pos_type :=
  inputFunction impl noCountOpts tellgBody T.pos_fail is

/-- [istream.unformatted]/42-43: `basic_istream& seekg(pos_type pos)`: behaves
as an unformatted input function, except that `eofbit` is cleared first and
it does not count characters; calls `rdbuf()->pubseekpos(pos, in)` and sets
`failbit` if it returns `pos_type(-1)`. -/
def seekgBody (pos : T.pos_type) (is : Istream C T E B) : Body C T E B Unit :=
  match Istream.pubseekpos pos Openmode.iosIn is with
  | .error e => ⟨is.rdbuf, is.width, Iostate.goodbit, false, 0, some e, ()⟩
  | .ok (p, is') =>
    if T.pos_eq p T.pos_fail then ⟨is.rdbuf, is.width, Iostate.failbit, false, 0, none, ()⟩
    else ⟨is'.rdbuf, is.width, Iostate.goodbit, false, 0, none, ()⟩

/-- [istream.unformatted]/42-43: `basic_istream& seekg(pos_type pos)`: behaves
as an unformatted input function, except that `eofbit` is cleared first and
it does not count characters; calls `rdbuf()->pubseekpos(pos, in)` and sets
`failbit` if it returns `pos_type(-1)`. -/
def seekg (impl : Impl) (pos : T.pos_type) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × Unit :=
  inputFunction impl seekOpts (seekgBody pos) () is

/-- [istream.unformatted]/44-45: `basic_istream& seekg(off_type off, ios_base::seekdir dir)`:
as `seekg(pos)`, with `rdbuf()->pubseekoff(off, dir, in)`. -/
def seekgOffBody (off : T.off_type) (dir : Seekdir) (is : Istream C T E B) : Body C T E B Unit :=
  match Istream.pubseekoff off dir Openmode.iosIn is with
  | .error e => ⟨is.rdbuf, is.width, Iostate.goodbit, false, 0, some e, ()⟩
  | .ok (p, is') =>
    if T.pos_eq p T.pos_fail then ⟨is.rdbuf, is.width, Iostate.failbit, false, 0, none, ()⟩
    else ⟨is'.rdbuf, is.width, Iostate.goodbit, false, 0, none, ()⟩

/-- [istream.unformatted]/44-45: `basic_istream& seekg(off_type off, ios_base::seekdir dir)`: an unformatted input function with the options of /44. -/
def seekgOff (impl : Impl) (off : T.off_type) (dir : Seekdir) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × Unit :=
  inputFunction impl seekOpts (seekgOffBody off dir) () is

/-- [istream.unformatted]/1, /39: `sync()` is an input function in the sense of
[istream.unformatted]/1, with the options of /39 (no character count). -/
theorem sync_inputFunction (impl : Impl) (is : Istream C T E B) :
    sync impl is = inputFunction impl noCountOpts syncBody (-1) is := rfl
/-- [istream.unformatted]/1, /40: `tellg()` is an input function in the sense of
[istream.unformatted]/1, with the options of /40 (no character count). -/
theorem tellg_inputFunction (impl : Impl) (is : Istream C T E B) :
    tellg impl is = inputFunction impl noCountOpts tellgBody T.pos_fail is := rfl
/-- [istream.unformatted]/1, /35: `putback(c)` is an input function in the
sense of [istream.unformatted]/1, with the options of /35 (`eofbit` cleared
first, `noskipws` set). -/
theorem putback_inputFunction (impl : Impl) (c : C) (is : Istream C T E B) :
    putback impl c is = inputFunction impl clearsEofbitOpts (putbackBody c) () is := rfl
/-- [istream.unformatted]/1, /37: `unget()` is an input function in the sense of
[istream.unformatted]/1, with the options of /37 (`eofbit` cleared first). -/
theorem unget_inputFunction (impl : Impl) (is : Istream C T E B) :
    unget impl is = inputFunction impl clearsEofbitOpts ungetBody () is := rfl
/-- [istream.unformatted]/1, /42: `seekg(pos)` is an input function in the sense
of [istream.unformatted]/1, with the options of /42 (`eofbit` cleared first,
no character count). -/
theorem seekg_inputFunction (impl : Impl) (pos : T.pos_type) (is : Istream C T E B) :
    seekg impl pos is = inputFunction impl seekOpts (seekgBody pos) () is := rfl
/-- [istream.unformatted]/1, /44: `seekg(off, dir)` is an input function in the
sense of [istream.unformatted]/1, with the options of /44. -/
theorem seekgOff_inputFunction (impl : Impl) (off : T.off_type) (dir : Seekdir) (is : Istream C T E B) :
    seekgOff impl off dir is = inputFunction impl seekOpts (seekgOffBody off dir) () is := rfl
/-- [istream.unformatted]/39: when the sentry object converts to `true` and
`rdbuf()->pubsync()` returns `r`, `sync()` returns `r`. -/
theorem sync_of_pubsync {impl : Impl} {is : Istream C T E B} {r is'}
    (he : (noCountSentry impl is).exn = none) (hk : (noCountSentry impl is).ok = true)
    (hb : Istream.pubsync (noCountSentry impl is).stream = .ok (r, is')) (hr : r ≠ -1) :
    (sync impl is).2.2 = r ∧ (sync impl is).1.rdbuf = is'.rdbuf := by
  have hb' : syncBody (noCountSentry impl is).stream =
      ⟨is'.rdbuf, (noCountSentry impl is).stream.width, Iostate.goodbit, false, 0, none, r⟩ := by
    simp only [syncBody, hb]
    split
    · rename_i h
      exact absurd h hr
    · rfl
  simp only [noCountSentry] at hb'
  simp only [sync]
  constructor
  · rw [inputFunction_ret_of_ok impl noCountOpts syncBody (-1) is he hk] <;> (simp only [hb'] <;> rfl)
  · rw [inputFunction_rdbuf_of_ok impl noCountOpts syncBody (-1) is he hk] <;> (simp only [hb'] <;> rfl)
/-- [istream.unformatted]/41: when the sentry object converts to `true` and
`rdbuf()->pubseekoff(0, cur, in)` returns a position `p` other than
`pos_type(-1)`, `tellg()` returns `p`; otherwise `failbit` is set and
`tellg()` returns `pos_type(-1)`. -/
theorem tellg_of_seekoff {impl : Impl} {is : Istream C T E B} {p is'}
    (he : (noCountSentry impl is).exn = none) (hk : (noCountSentry impl is).ok = true)
    (hb : Istream.pubseekoff T.zero_off .cur Openmode.iosIn (noCountSentry impl is).stream = .ok (p, is'))
    (hp : T.pos_eq p T.pos_fail = false) :
    (tellg impl is).2.2 = p ∧ (tellg impl is).1.rdbuf = is'.rdbuf := by
  have hb' : tellgBody (noCountSentry impl is).stream =
      ⟨is'.rdbuf, (noCountSentry impl is).stream.width, Iostate.goodbit, false, 0, none, p⟩ := by
    simp only [tellgBody, hb]
    split
    · rename_i h
      rw [hp] at h
      exact absurd h (fun h => Bool.noConfusion h)
    · rfl
  simp only [noCountSentry] at hb'
  simp only [tellg]
  constructor
  · rw [inputFunction_ret_of_ok impl noCountOpts tellgBody T.pos_fail is he hk]
    simp only [hb']
  · rw [inputFunction_rdbuf_of_ok impl noCountOpts tellgBody T.pos_fail is he hk]
    simp only [hb']
/-- [istream.unformatted]/41: if `rdbuf()->pubseekoff` returns
`pos_type(-1)`, `failbit` is set. -/
theorem tellg_failbit {impl : Impl} {is : Istream C T E B} {p is'}
    (he : (noCountSentry impl is).exn = none) (hk : (noCountSentry impl is).ok = true)
    (hb : Istream.pubseekoff T.zero_off .cur Openmode.iosIn (noCountSentry impl is).stream = .ok (p, is'))
    (hp : T.pos_eq p T.pos_fail = true) :
    (tellg impl is).2.2 = T.pos_fail ∧ (tellg impl is).1.rdstate.fail = true := by
  have hb' : tellgBody (noCountSentry impl is).stream =
      ⟨(noCountSentry impl is).stream.rdbuf, (noCountSentry impl is).stream.width, Iostate.failbit, false, 0, none, T.pos_fail⟩ := by
    simp only [tellgBody, hb]
    split
    · rfl
    · rename_i h
      exact absurd hp h
  simp only [noCountSentry] at hb'
  simp only [tellg]
  constructor
  · rw [inputFunction_ret_of_ok impl noCountOpts tellgBody T.pos_fail is he hk]
    simp only [hb']
  · rw [inputFunction_rdstate_of_ok impl noCountOpts tellgBody T.pos_fail is he hk (by simp only [hb'])]
    simp only [hb', localError, Iostate.or_fail, Iostate.failbit, Iostate.goodbit]
    simp
/-- [istream.unformatted]/42: when the sentry object converts to `true` and
`rdbuf()->pubseekpos(pos, in)` returns a position other than `pos_type(-1)`,
the stream's buffer is the one returned and no error state is set. -/
theorem seekg_of_seekpos {impl : Impl} {pos : T.pos_type} {is : Istream C T E B} {p is'}
    (he : (seekSentry impl is).exn = none)
    (hk : (seekSentry impl is).ok = true)
    (hb : Istream.pubseekpos pos Openmode.iosIn (seekSentry impl is).stream = .ok (p, is'))
    (hp : T.pos_eq p T.pos_fail = false) :
    (seekg impl pos is).1.rdbuf = is'.rdbuf ∧
      (seekg impl pos is).1.rdstate = (seekSentry impl is).stream.rdstate := by
  simp only [seekg]
  simp only [seekSentry] at hb
  constructor
  · rw [inputFunction_rdbuf_of_ok impl seekOpts _ () is he hk]
    simp only [seekgBody, hb]
    split
    · rename_i h
      rw [hp] at h
      exact absurd h (fun h => Bool.noConfusion h)
    · rfl
  · rw [inputFunction_rdstate_of_ok impl seekOpts _ () is he hk (by simp only [seekgBody, hb]; split <;> rfl)]
    simp only [seekgBody, hb]
    split
    · rename_i h
      rw [hp] at h
      exact absurd h (fun h => Bool.noConfusion h)
    · first
        | rfl
        | (simp only [localError]; rw [eof_if_false, Iostate.or_goodbit, Iostate.or_goodbit]; rfl)
        | (rw [eof_if_false, Iostate.or_goodbit, Iostate.or_goodbit]; rfl)
/-- [istream.unformatted]/44: when the sentry object converts to `true` and
`rdbuf()->pubseekoff(off, dir, in)` returns a position other than `pos_type(-1)`,
the stream's buffer is the one returned and no error state is set. -/
theorem seekgOff_of_seekoff {impl : Impl} {off : T.off_type} {dir : Seekdir} {is : Istream C T E B} {p is'}
    (he : (seekSentry impl is).exn = none)
    (hk : (seekSentry impl is).ok = true)
    (hb : Istream.pubseekoff off dir Openmode.iosIn (seekSentry impl is).stream = .ok (p, is'))
    (hp : T.pos_eq p T.pos_fail = false) :
    (seekgOff impl off dir is).1.rdbuf = is'.rdbuf ∧
      (seekgOff impl off dir is).1.rdstate = (seekSentry impl is).stream.rdstate := by
  simp only [seekgOff]
  simp only [seekSentry] at hb
  constructor
  · rw [inputFunction_rdbuf_of_ok impl seekOpts _ () is he hk]
    simp only [seekgOffBody, hb]
    split
    · rename_i h
      rw [hp] at h
      exact absurd h (fun h => Bool.noConfusion h)
    · rfl
  · rw [inputFunction_rdstate_of_ok impl seekOpts _ () is he hk (by simp only [seekgOffBody, hb]; split <;> rfl)]
    simp only [seekgOffBody, hb]
    split
    · rename_i h
      rw [hp] at h
      exact absurd h (fun h => Bool.noConfusion h)
    · first
        | rfl
        | (simp only [localError]; rw [eof_if_false, Iostate.or_goodbit, Iostate.or_goodbit]; rfl)
        | (rw [eof_if_false, Iostate.or_goodbit, Iostate.or_goodbit]; rfl)
/-! ### `gcount()` saturation, null terminators, `failbit` of the array and
stream-buffer functions, `ignore(n, char_type delim)` -/

/-- [istream.unformatted]/3: the value returned by `gcount()`: the number of
characters extracted by the last unformatted input function called for the
object, or `numeric_limits<streamsize>::max()` when that number cannot be
represented as a `streamsize`. -/
def gcountValue (impl : Impl) (is : Istream C T E B) : Int :=
  if (is.gcount : Int) ≤ impl.streamsizeMax then (is.gcount : Int) else impl.streamsizeMax

/-- [istream.unformatted]/3: when the number of extracted characters is
representable, `gcount()` returns it. -/
theorem gcountValue_eq_of_le (impl : Impl) (is : Istream C T E B)
    (h : (is.gcount : Int) ≤ impl.streamsizeMax) : gcountValue impl is = is.gcount := by
  simp only [gcountValue, if_pos h]

/-- [istream.unformatted]/3: when the number of extracted characters is not
representable as a `streamsize`, `gcount()` returns
`numeric_limits<streamsize>::max()`. -/
theorem gcountValue_eq_max_of_le (impl : Impl) (is : Istream C T E B)
    (h : impl.streamsizeMax ≤ (is.gcount : Int)) : gcountValue impl is = impl.streamsizeMax := by
  simp only [gcountValue]
  split
  · omega
  · rfl

/-- [istream.unformatted]/3: `gcount()` never exceeds `numeric_limits<streamsize>::max()`. -/
theorem gcountValue_le_max (impl : Impl) (is : Istream C T E B) :
    gcountValue impl is ≤ impl.streamsizeMax := by
  simp only [gcountValue]
  split
  · omega
  · omega

/-- [istream.unformatted]/3: `gcount()` is the extracted count whenever that count
is below `streamsize`'s maximum. -/
theorem gcountValue_eq_of_lt (impl : Impl) (is : Istream C T E B)
    (h : (is.gcount : Int) < impl.streamsizeMax) : gcountValue impl is = is.gcount :=
  gcountValue_eq_of_le impl is (Int.le_of_lt h)

/-- [istream.unformatted]/9: when `n` is greater than zero, `get(s, n, delim)` stores
the extracted characters followed by `charT()`; the stored array (including the
null character) fits in `n` positions. -/
theorem getArray_stored_length (impl : Impl) (delim : C) (n : Nat) (hn : n ≠ 0)
    (is : Istream C T E B) : (nullTerminate T (getArray impl delim n is).2.2).length ≤ n := by
  have h := getArray_length impl delim n is
  rw [nullTerminate_length]
  omega

/-- [istream.unformatted]/9: the character stored right after the extracted ones
is `charT()`. -/
theorem getArray_stored_last (impl : Impl) (delim : C) (n : Nat) (is : Istream C T E B) :
    (nullTerminate T (getArray impl delim n is).2.2).getLast? = some T.null_char :=
  nullTerminate_getLast? _ _

/-- [istream.unformatted]/21: when `n` is greater than zero, `getline(s, n, delim)`
stores the extracted characters followed by `charT()`; the stored array
(including the null character) fits in `n` positions. -/
theorem getline_stored_length (impl : Impl) (delim : C) (n : Nat) (hn : n ≠ 0)
    (is : Istream C T E B) : (nullTerminate T (getline impl delim n is).2.2).length ≤ n := by
  have h := getline_length impl delim n is
  rw [nullTerminate_length]
  omega

/-- [istream.unformatted]/21: the character stored right after the extracted ones
is `charT()`. -/
theorem getline_stored_last (impl : Impl) (delim : C) (n : Nat) (is : Istream C T E B) :
    (nullTerminate T (getline impl delim n is).2.2).getLast? = some T.null_char :=
  nullTerminate_getLast? _ _

/-- Helper: a body that reports `failbit` makes the function set `failbit`,
whatever its `eof` flag is. ([istream.unformatted]/14, /20). -/
theorem fail_of_localError (S : Istream C T E B) (b : Body C T E B α)
    (h : b.err = Iostate.failbit) : (S.rdstate.or (localError b)).fail = true := by
  simp only [localError, h]
  split
  · simp only [Iostate.or_fail, Iostate.failbit, Iostate.eofbit]
    simp
  · exact fail_of_or_failbit _

/-- [istream.unformatted]/14: when the sentry object converts to `true`, the
stream buffer is inserted no characters and nothing is thrown, `get(sb, delim)`
sets `failbit`. -/
theorem getStreambuf_none_failbit (impl : Impl) (ob : Streambuf C T E) (delim : C) (s : ob.S)
    (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (h0 : (insertWhile ob (fun c => !T.eq c delim) impl.streamsizeMax.toNat
      (unformattedSentry impl is).stream s).2.2.1 = 0)
    (hn : (insertWhile ob (fun c => !T.eq c delim) impl.streamsizeMax.toNat
      (unformattedSentry impl is).stream s).2.2.2 = none) :
    (getStreambuf impl ob delim s is).1.rdstate.fail = true := by
  have hb' : getStreambufBody impl ob delim s (unformattedSentry impl is).stream =
      ⟨(insertWhile ob (fun c => !T.eq c delim) impl.streamsizeMax.toNat
          (unformattedSentry impl is).stream s).1.rdbuf,
        (insertWhile ob (fun c => !T.eq c delim) impl.streamsizeMax.toNat
          (unformattedSentry impl is).stream s).1.width,
        Iostate.failbit, false, 0, none,
        some (insertWhile ob (fun c => !T.eq c delim) impl.streamsizeMax.toNat
          (unformattedSentry impl is).stream s).2.1⟩ := by
    simp only [getStreambufBody, h0, hn]
    rfl
  simp only [unformattedSentry] at hb'
  simp only [getStreambuf]
  rw [inputFunction_rdstate_of_ok impl unformattedOpts _ none is he hk (by simp only [hb'])]
  simp only [hb']
  exact fail_of_or_failbit _

/-- [istream.unformatted]/20: with no character stored, the bits of a body
that otherwise sets none are `failbit`. -/
theorem getlineNone_goodbit_nil (l : List C) (h : l.length = 0) : getlineNone Iostate.goodbit l = Iostate.failbit := by
  simp only [getlineNone, h, if_pos rfl]
  rfl

/-- [istream.unformatted]/20: a body that sets `failbit` reports `failbit` whatever was stored. -/
theorem getlineNone_failbit (l : List C) : getlineNone Iostate.failbit l = Iostate.failbit := by
  simp only [getlineNone]
  split
  · rfl
  · rfl

/-- [input.streams]: `goodbit` is also a left unit of `|`. -/
theorem Iostate.goodbit_or (a : Iostate) : Iostate.goodbit.or a = a := by
  cases a with
  | mk e f b => rfl

/-- [istream.unformatted]/20: the body of `getline` reports `failbit` exactly
when it extracted no character at all (an empty line is not that case, since
its delimiter is extracted). -/
theorem getlineBody_none_failbit (delim : C) (n : Nat) (S : Istream C T E B)
    (hc : (getlineBody delim n S).count = 0) :
    (getlineBody delim n S).err = Iostate.failbit := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp only [getlineBody, hn, if_pos rfl]
    rfl
  · simp only [getlineBody, if_neg (Nat.pos_iff_ne_zero.mp hn)] at hc ⊢
    generalize hW : extractWhile (n - 1) (fun c => !T.eq c delim) S = w at hc ⊢
    have hz : w.2.1.length = 0 := by
      simp only [getlineAfter] at hc
      cases ht : w.2.2.2 with
      | some e => simp only [ht] at hc; omega
      | none =>
        simp only [ht, Option.isNone_none] at hc
        cases hd : w.2.2.1 with
        | eof => simp only [hd] at hc; omega
        | decided =>
          simp only [hd] at hc
          by_cases hl : w.2.1.length < n - 1
          · cases hb : Istream.sbumpc w.1 with
            | error e => rw [if_pos hl] at hc; simp only [hb] at hc; omega
            | ok p => rw [if_pos hl] at hc; simp only [hb] at hc; omega
          · rw [if_neg hl] at hc
            cases hg : Istream.sgetc w.1 with
            | error e => simp only [hg] at hc; omega
            | ok c =>
              simp only [hg] at hc
              by_cases he : isEof T c
              · rw [if_pos he] at hc; omega
              · rw [if_neg he] at hc
                by_cases hq : T.eq (T.to_char c) delim = true
                · cases hb : Istream.sbumpc w.1 with
                  | error e => rw [if_pos hq] at hc; simp only [hb] at hc; omega
                  | ok p => rw [if_pos hq] at hc; simp only [hb] at hc; omega
                · rw [if_neg hq] at hc
                  exact hc
    simp only [getlineAfter] at ⊢
    cases ht : w.2.2.2 with
    | some e => simp only [ht, hz]; exact getlineNone_goodbit_nil _ hz
    | none =>
      simp only [ht, Option.isNone_none]
      cases hd : w.2.2.1 with
      | eof => simp only [hd, hz]; exact getlineNone_goodbit_nil _ hz
      | decided =>
        simp only [hd]
        by_cases hl : w.2.1.length < n - 1
        · cases hb : Istream.sbumpc w.1 with
          | error e => rw [if_pos hl]; simp only [hb, hz]; exact getlineNone_goodbit_nil _ hz
          | ok p =>
            rw [if_pos hl]
            simp only [getlineAfter, ht, Option.isNone_none, hd, if_pos hl, hb] at hc
            omega
        · rw [if_neg hl]
          cases hg : Istream.sgetc w.1 with
          | error e => simp only [hg, hz]; exact getlineNone_goodbit_nil _ hz
          | ok c =>
            simp only [hg]
            by_cases he : isEof T c
            · rw [if_pos he]; simp only [hz]; exact getlineNone_goodbit_nil _ hz
            · rw [if_neg he]
              by_cases hq : T.eq (T.to_char c) delim = true
              · cases hb : Istream.sbumpc w.1 with
                | error e => rw [if_pos hq]; simp only [hb, hz]; exact getlineNone_goodbit_nil _ hz
                | ok p =>
                  rw [if_pos hq]
                  simp only [getlineAfter, ht, Option.isNone_none, hd, if_neg hl, hg, if_neg he, if_pos hq, hb] at hc
                  omega
              · rw [if_neg hq]
                exact getlineNone_failbit _

/-- [istream.unformatted]/1: when the sentry object of an unformatted input
function converts to `true`, the stream it left has error state `goodbit`. -/
theorem unformattedSentry_stream_good (impl : Impl) (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true) :
    (unformattedSentry impl is).stream.rdstate = Iostate.goodbit :=
  Istream.good_iff _ |>.mp ((sentry_ok_iff_good impl _ unformattedOpts.noskipws he).symm.trans hk)

/-- [istream.unformatted]/1, /18: when the sentry object converts to `true`
and the body of `getline` throws no exception, the stream after the call
carries exactly the body's buffer, local error state, character count and
stored characters (the sentry's stream has error state `goodbit`). -/
theorem getline_of_ok (impl : Impl) (delim : C) (n : Nat) (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (ht : (getlineBody delim n (unformattedSentry impl is).stream).threw = none) :
    (getline impl delim n is).1.rdstate = localError (getlineBody delim n (unformattedSentry impl is).stream) ∧
      (getline impl delim n is).1.gcount = (getlineBody delim n (unformattedSentry impl is).stream).count ∧
      (getline impl delim n is).1.rdbuf = (getlineBody delim n (unformattedSentry impl is).stream).rdbuf ∧
      (getline impl delim n is).2.2 = (getlineBody delim n (unformattedSentry impl is).stream).ret := by
  simp only [unformattedSentry] at ht ⊢
  simp only [getline]
  have hg := unformattedSentry_stream_good impl is he hk
  simp only [unformattedSentry] at hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inputFunction_rdstate_of_ok impl unformattedOpts _ [] is he hk ht, hg]
    exact Iostate.goodbit_or _
  · exact inputFunction_gcount_of_ok impl unformattedOpts _ [] is he hk ht (by simp [unformattedOpts])
  · exact inputFunction_rdbuf_of_ok impl unformattedOpts _ [] is he hk
  · exact inputFunction_ret_of_ok impl unformattedOpts _ [] is he hk

/-- [istream.unformatted]/1: when the sentry object converts to `true`, the
`failbit` of the stream after the call is the `failbit` of the body's local
error state, whether or not the body threw. -/
theorem inputFunction_fail_of_threw (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B) {e : E}
    (he : (sentry impl (InputFnOpts.start o is) o.noskipws).exn = none)
    (hk : (sentry impl (InputFnOpts.start o is) o.noskipws).ok = true)
    (ht : (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream).threw = some e) :
    (inputFunction impl o body abortRet is).1.rdstate.fail =
      (localError (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream)).fail := by
  rw [inputFunction_ok impl o body abortRet is he hk]
  simp only [finishInput, ht]
  by_cases hb : ((sentry impl (o.start is) o.noskipws).stream.exceptions.and Iostate.badbit).nonzero = true
  · rw [if_pos hb]
    simp only [Iostate.or_fail, Iostate.badbit, Bool.or_false]
  · rw [if_neg hb]
    simp only [Istream.setstate, Istream.clear, Iostate.or_fail, Iostate.badbit]
    cases (localError (body (sentry impl (o.start is) o.noskipws).stream)).fail with
    | false => simp
    | true => simp

/-- [istream.unformatted]/1: if the body of an input function throws, `badbit`
is set, so `fail()` holds afterwards. -/
theorem inputFunction_badbit_of_threw (impl : Impl) (o : InputFnOpts)
    (body : Istream C T E B → Body C T E B α) (abortRet : α) (is : Istream C T E B) {e : E}
    (he : (sentry impl (InputFnOpts.start o is) o.noskipws).exn = none)
    (hk : (sentry impl (InputFnOpts.start o is) o.noskipws).ok = true)
    (ht : (body (sentry impl (InputFnOpts.start o is) o.noskipws).stream).threw = some e) :
    (inputFunction impl o body abortRet is).1.rdstate.bad = true := by
  rw [inputFunction_ok impl o body abortRet is he hk]
  simp only [finishInput, ht]
  split
  · simp only [Iostate.or_bad, Iostate.badbit, Bool.or_true]
  · simp only [Istream.setstate, Istream.clear, Iostate.or_bad, Iostate.badbit, Bool.or_true, Bool.true_or]

/-- [istream.unformatted]/20: when the sentry object converts to `true`,
`getline(s, n, delim)` sets `failbit` iff it extracted no character at all
(the delimiter of an empty line *is* extracted, so an empty line does not set
`failbit`). -/
theorem getline_none_failbit (impl : Impl) (delim : C) (n : Nat) (is : Istream C T E B)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hc : (getlineBody delim n (unformattedSentry impl is).stream).count = 0) :
    (getline impl delim n is).1.rdstate.fail = true := by
  have herr := getlineBody_none_failbit delim n _ hc
  simp only [unformattedSentry] at herr
  simp only [getline]
  cases ht : (getlineBody delim n (unformattedSentry impl is).stream).threw with
  | none =>
    rw [inputFunction_rdstate_of_ok impl unformattedOpts _ [] is he hk (by simp only [unformattedSentry] at ht; exact ht)]
    exact fail_of_localError _ _ herr
  | some e =>
    simp only [unformattedSentry] at ht
    rw [inputFunction_fail_of_threw impl unformattedOpts _ [] is he hk ht]
    simp only [localError, herr, Iostate.or_fail, Iostate.failbit]
    split
    · rfl
    · rfl

/-- [istream.unformatted]/19 (footnote): an input line that exactly fills the
array (`n - 1` characters) followed by the delimiter does not set `failbit`:
the delimiter is extracted (counted, not stored) and the error state stays
`goodbit`. -/
theorem getline_fullLine (impl : Impl) (delim : C) {n : Nat} (is : Istream C T E B)
    {c c' : T.int_type} {is'' : Istream C T E B} (hn : n ≠ 0)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hd : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.2.1 = StopCause.decided)
    (ht : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.2.2 = none)
    (hl : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length = n - 1)
    (hg : Istream.sgetc (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).1 = .ok c)
    (he2 : isEof T c = false)
    (hq : T.eq (T.to_char c) delim = true)
    (hb : Istream.sbumpc (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).1 = .ok (c', is'')) :
    (getline impl delim n is).1.rdstate = Iostate.goodbit ∧ (getline impl delim n is).1.gcount = n ∧
      (getline impl delim n is).1.rdbuf = is''.rdbuf ∧
      (getline impl delim n is).2.2 = (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1 := by
  have hnl : ¬(extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length < n - 1 := by
    rw [hl]
    exact Nat.lt_irrefl _
  have hb' : getlineBody delim n (unformattedSentry impl is).stream =
      ⟨is''.rdbuf, is''.width,
        Iostate.goodbit, false, (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length + 1,
        none, (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1⟩ := by
    simp only [getlineBody, if_neg hn, getlineAfter, hd, ht, if_neg hnl, hg,
      if_neg ((Bool.not_eq_true _).mpr he2), if_pos hq, hb]
  obtain ⟨h1, h2, h3, h4⟩ := getline_of_ok impl delim n is he hk (by simp only [hb'])
  simp only [hb', localError, eof_if_false, Iostate.or_goodbit] at h1 h2 h3 h4
  exact ⟨h1, by rw [h2, hl]; omega, h3, h4⟩

/-- [istream.unformatted]/19: when `n - 1` characters are stored and the next
available character is neither end-of-file nor the delimiter, the function
sets `failbit` and extracts nothing more. -/
theorem getline_fullLine_failbit (impl : Impl) (delim : C) {n : Nat} (is : Istream C T E B)
    {c : T.int_type} (hn : n ≠ 0)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (hd : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.2.1 = StopCause.decided)
    (ht : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.2.2 = none)
    (hl : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length = n - 1)
    (hg : Istream.sgetc (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).1 = .ok c)
    (he2 : isEof T c = false)
    (hq : T.eq (T.to_char c) delim = false) :
    (getline impl delim n is).1.rdstate = Iostate.failbit ∧
      (getline impl delim n is).1.gcount = n - 1 ∧
      (getline impl delim n is).1.rdbuf = (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).1.rdbuf ∧
      (getline impl delim n is).2.2 = (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1 := by
  have hnl : ¬(extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length < n - 1 := by
    rw [hl]
    exact Nat.lt_irrefl _
  have hb' : getlineBody delim n (unformattedSentry impl is).stream =
      ⟨(extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).1.rdbuf,
        (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).1.width,
        Iostate.failbit, false, (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length,
        none, (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1⟩ := by
    simp only [getlineBody, if_neg hn, getlineAfter, hd, ht, Option.isNone_none, if_neg hnl, hg,
      if_neg ((Bool.not_eq_true _).mpr he2), if_neg ((Bool.not_eq_true _).mpr hq), getlineNone_failbit]
  obtain ⟨h1, h2, h3, h4⟩ := getline_of_ok impl delim n is he hk (by simp only [hb'])
  simp only [hb', localError, eof_if_false, Iostate.or_goodbit] at h1 h2 h3 h4
  exact ⟨h1, by rw [h2, hl], h3, h4⟩

/-- [istream.unformatted]/20 (footnote): an empty input line does not cause
`failbit` to be set: when nothing was stored, the loop stopped (without an
exception) before the delimiter and the delimiter is extracted, the body
reports `goodbit`, a count of 1 and the buffer `sbumpc()` returned. -/
theorem getlineBody_emptyLine (delim : C) {n : Nat} (S : Istream C T E B) {c' : T.int_type} {is'' : Istream C T E B}
    (hn : n ≠ 0)
    (h0 : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1.length = 0)
    (hd : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.1 = StopCause.decided)
    (ht : (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.2.2 = none)
    (hl : 0 < n - 1)
    (hb : Istream.sbumpc (extractWhile (n - 1) (fun c => !T.eq c delim) S).1 = .ok (c', is'')) :
    getlineBody delim n S =
      ⟨is''.rdbuf, is''.width,
        Iostate.goodbit, false, 1, none, (extractWhile (n - 1) (fun c => !T.eq c delim) S).2.1⟩ := by
  simp only [getlineBody, if_neg hn, getlineAfter, hd, ht, h0, hl, hb, ite_true]

/-- [istream.unformatted]/20 (footnote): an empty input line does not cause
`failbit` to be set: when nothing was stored, the loop stopped (without an
exception) before the delimiter and the delimiter is extracted, `gcount()`
is 1, `rdstate()` is `goodbit` and the buffer is the one `sbumpc()` returned. -/
theorem getline_emptyLine (impl : Impl) (delim : C) {n : Nat} (is : Istream C T E B) {c c' : T.int_type} {is'' : Istream C T E B}
    (hn : n ≠ 0)
    (he : (unformattedSentry impl is).exn = none) (hk : (unformattedSentry impl is).ok = true)
    (h0 : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1.length = 0)
    (hd : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.2.1 = StopCause.decided)
    (ht : (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.2.2 = none)
    (hl : 0 < n - 1)
    (hb : Istream.sbumpc (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).1 = .ok (c', is'')) :
    (getline impl delim n is).1.rdstate = Iostate.goodbit ∧ (getline impl delim n is).1.gcount = 1 ∧
      (getline impl delim n is).1.rdbuf = is''.rdbuf := by
  have hb' : getlineBody delim n (unformattedSentry impl is).stream =
      ⟨is''.rdbuf, is''.width,
        Iostate.goodbit, false, 1, none, (extractWhile (n - 1) (fun c => !T.eq c delim) (unformattedSentry impl is).stream).2.1⟩ :=
    getlineBody_emptyLine delim _ hn h0 hd ht hl hb
  obtain ⟨h1, h2, h3, _⟩ := getline_of_ok impl delim n is he hk (by simp only [hb'])
  simp only [hb', localError, eof_if_false, Iostate.or_goodbit] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- [istream.unformatted]/27-28: `basic_istream& ignore(streamsize n, char_type delim)`,
available only when `char_type` is `char`; equivalent to
`return ignore(n, traits::to_int_type(delim))`. -/
def ignoreChar (impl : Impl) (n : Nat) (delim : C) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × Unit :=
  ignore impl n (some delim) is

/-- [istream.unformatted]/25: `ignore(n, delim)` with an `int_type` delimiter:
`traits::eof()` means "no delimiter". -/
def ignoreInt (impl : Impl) (n : Nat) (delim : T.int_type) (is : Istream C T E B) :
    Istream C T E B × Option (Exn E) × Unit :=
  if T.eq_int delim T.eof then ignore impl n none is
  else ignore impl n (some (T.to_char delim)) is

/-- [istream.unformatted]/28: `ignore(n, delim)` on a `char_type` delimiter is
`ignore(n, traits::to_int_type(delim))`. -/
theorem ignoreChar_eq_ignoreInt (impl : Impl) (n : Nat) (delim : C) (is : Istream C T E B) :
    ignoreChar impl n delim is = ignoreInt impl n (T.to_int delim) is := by
  simp only [ignoreChar, ignoreInt, T.to_int_neq_eof]
  rw [if_neg (by decide), T.to_char_to_int]

/-- [istream.unformatted]/25 (note): the delimiter condition never occurs when
the delimiter is `traits::eof()`: `ignore(n, eof)` extracts without a delimiter. -/
theorem ignoreInt_eof (impl : Impl) (n : Nat) (is : Istream C T E B) :
    ignoreInt impl n T.eof is = ignore impl n none is := by
  simp only [ignoreInt, T.eq_int_refl, ite_true]

/-- [istream.unformatted]/27-28: `ignore(n, delim)` is an unformatted input function. -/
theorem ignoreChar_unformatted (impl : Impl) (n : Nat) (delim : C) :
    UnformattedInputFunction (C := C) (T := T) (E := E) (B := B) (α := Unit) impl (ignoreChar impl n delim) :=
  ⟨ignoreBody' n (some delim), (), rfl⟩

end CppStd.Iostreams.Part04
