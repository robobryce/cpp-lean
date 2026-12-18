import CppStd.Iostreams.Part04.Unformatted

/-!
# [istream.manip] Standard input manipulators

`std::ws(basic_istream&)`: an unformatted input function that does not count
characters, extracts and discards whitespace, and sets `eofbit` (but not
`failbit`) when it stops because no more characters are available.
-/

namespace CppStd.Iostreams.Part04

variable {C : Type} {T : Traits C} {E : Type} {B : Streambuf C T E}

/-- The body of `ws`: the whitespace-skipping loop of the `sentry` constructor
([istream.sentry]/3-4) is run on the stream; it reports `eofbit` when it stopped
because no more characters were available. ([istream.manip]/2). -/
def wsBody (is : Istream C T E B) : Body C T E B Unit :=
  let r := skipWhitespace is
  ⟨r.1.rdbuf, is.width, if r.2.1 = StopCause.eof then Iostate.eofbit else Iostate.goodbit,
    r.2.1 = StopCause.eof, 0, r.2.2, ()⟩

/-- [istream.manip]/1-2: `basic_istream<charT, traits>& ws(basic_istream<charT, traits>& is)`:
a designated addressable function template of the header `<istream>`
([input.streams.general]/1); it behaves as an unformatted input function except
that it does not count characters, so it is an input function with the options
of `sync()`/`tellg()` and its own body. -/
def ws (impl : Impl) (is : Istream C T E B) : Istream C T E B × Option (Exn E) × Unit :=
  inputFunction impl noCountOpts wsBody () is

/-- [istream.manip]/2: `ws` is an input function in the sense of
[istream.unformatted]/1 that does not count characters. -/
theorem ws_inputFunction (impl : Impl) (is : Istream C T E B) :
    ws impl is = inputFunction impl noCountOpts wsBody () is := rfl

/-- [istream.manip]/2: `ws` does not affect the value returned by subsequent
calls to `is.gcount()`. -/
theorem ws_gcount (impl : Impl) (is : Istream C T E B) : (ws impl is).1.gcount = is.gcount :=
  inputFunction_gcount impl noCountOpts wsBody () is (by simp [noCountOpts])

/-- [istream.manip]/2: the decision function of the whitespace-skipping loop:
extract while the next character is whitespace (the criterion of the `sentry`
constructor, [istream.sentry]/3-4). -/
def wsDecide : Istream C T E B × Unit → T.int_type → Istream C T E B → Unit × Peek :=
  fun x c _ => ((), if x.1.loc.isSpace (T.to_char c) then Peek.extract else Peek.stop)

theorem wsDecide_indep (y y' : Unit) (c : T.int_type) (is : Istream C T E B) :
    (wsDecide (is, y) c is).2 = (wsDecide (is, y') c is).2 := rfl

theorem wsDecide_ne_extractStop (y : Unit) (c : T.int_type) (is : Istream C T E B) :
    (wsDecide (is, y) c is).2 ≠ Peek.extractStop := by
  unfold wsDecide
  split
  · simp
  · simp

/-- [istream.manip]/2: when the sentry object converts to `true` and the
whitespace skip stops because there are no more characters, `ws` sets `eofbit`
(and `failbit` is not set: the stream was good before). -/
theorem ws_eof (impl : Impl) (is : Istream C T E B)
    (he : (noCountSentry impl is).exn = none) (hk : (noCountSentry impl is).ok = true)
    (hc : (skipWhitespace (noCountSentry impl is).stream).2.1 = StopCause.eof)
    (hn : (skipWhitespace (noCountSentry impl is).stream).2.2 = none) :
    (ws impl is).1.rdstate = (noCountSentry impl is).stream.rdstate.or Iostate.eofbit ∧
      (ws impl is).1.rdstate.fail = false := by
  have hb' : wsBody (noCountSentry impl is).stream =
      ⟨(skipWhitespace (noCountSentry impl is).stream).1.rdbuf, (noCountSentry impl is).stream.width,
        Iostate.eofbit, true, 0, none, ()⟩ := by
    simp [wsBody, hc, hn]
  try simp only [noCountSentry] at hb'
  have hg : (sentry impl (InputFnOpts.start noCountOpts is) noCountOpts.noskipws).stream.rdstate.fail = false := by
    have h := sentry_ok_iff_good impl (InputFnOpts.start noCountOpts is) noCountOpts.noskipws he
    have hk' : (sentry impl (InputFnOpts.start noCountOpts is) noCountOpts.noskipws).ok = true := hk
    rw [hk'] at h
    have hg' : (sentry impl (InputFnOpts.start noCountOpts is) noCountOpts.noskipws).stream.rdstate =
        Iostate.goodbit := (Istream.good_iff _).mp h.symm
    rw [hg']
    rfl
  simp only [ws]
  constructor
  · rw [inputFunction_rdstate_of_ok impl noCountOpts wsBody () is he hk (by simp only [hb'])]
    simp only [hb', localError]
    rfl
  · rw [inputFunction_rdstate_of_ok impl noCountOpts wsBody () is he hk (by simp only [hb'])]
    simp only [hb', localError, Iostate.or_fail, Iostate.eofbit]
    rw [hg]
    simp

/-- [istream.manip]/2: when the sentry object converts to `true` and the
whitespace skip stops because the next character is not whitespace, `ws` sets
no error state. -/
theorem ws_not_eof (impl : Impl) (is : Istream C T E B)
    (he : (noCountSentry impl is).exn = none) (hk : (noCountSentry impl is).ok = true)
    (hc : (skipWhitespace (noCountSentry impl is).stream).2.1 = StopCause.decided)
    (hn : (skipWhitespace (noCountSentry impl is).stream).2.2 = none) :
    (ws impl is).1.rdstate = (noCountSentry impl is).stream.rdstate := by
  have hb' : wsBody (noCountSentry impl is).stream =
      ⟨(skipWhitespace (noCountSentry impl is).stream).1.rdbuf, (noCountSentry impl is).stream.width,
        Iostate.goodbit, false, 0, none, ()⟩ := by
    simp [wsBody, hc, hn]
  try simp only [noCountSentry] at hb'
  simp only [ws]
  rw [inputFunction_rdstate_of_ok impl noCountOpts wsBody () is he hk (by simp only [hb'])]
  simp only [hb', localError, eof_if_false, Iostate.or_goodbit]
  rfl

/-- [istream.manip]/2: `ws` extracts characters as long as the next available
character is whitespace: when it stops without an exception for a reason other
than end-of-file, the next available character (if any) is not whitespace. -/
theorem ws_stops_at_nonspace (impl : Impl) (is : Istream C T E B)
    (hc : (skipWhitespace (noCountSentry impl is).stream).2.1 = StopCause.decided)
    (hn : (skipWhitespace (noCountSentry impl is).stream).2.2 = none) :
    ∃ c, (skipWhitespace (noCountSentry impl is).stream).1.sgetc = .ok c ∧
      (noCountSentry impl is).stream.loc.isSpace (T.to_char c) = false := by
  have hr : peekLoop wsDecide (fun _ => false) ((noCountSentry impl is).stream, ()) =
      (((skipWhitespace (noCountSentry impl is).stream).1, ()),
        ((skipWhitespace (noCountSentry impl is).stream).2.1,
          (skipWhitespace (noCountSentry impl is).stream).2.2)) :=
    Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl
  rw [hc, hn] at hr
  obtain ⟨c, y, h1, h2⟩ := peekLoop_decided_stop wsDecide_indep wsDecide_ne_extractStop hr
  refine ⟨c, h1, ?_⟩
  have h3 : ((wsDecide ((skipWhitespace (noCountSentry impl is).stream).1, ()) c
      (skipWhitespace (noCountSentry impl is).stream).1).2) = Peek.stop := by
    rw [h2]
  unfold wsDecide at h3
  split at h3
  · exact absurd h3 (fun h => Peek.noConfusion h)
  · rename_i h
    have hl := (peekLoop_preserves wsDecide (fun _ => false)
      ((noCountSentry impl is).stream, ())).2.2.2.2.2.1
    rw [← hl]
    exact eq_false_of_not_true h

/-- [istream.manip]/2: `ws` extracts and discards the characters: the stream
buffer afterwards is reachable from the one before by single buffer steps. -/
theorem ws_obtains (impl : Impl) : @ObtainsInputViaBuffer C T E B Unit (ws impl) := by
  refine inputFunction_obtains_via_buffer impl _ wsBody () ?_
  intro is
  simp only [wsBody, skipWhitespace]
  exact (peekLoop_reach
    (fun x c _ => ((), if x.1.loc.isSpace (T.to_char c) then Peek.extract else Peek.stop))
    (fun _ => false) (is, ()))

end CppStd.Iostreams.Part04
