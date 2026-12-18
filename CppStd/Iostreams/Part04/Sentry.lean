import CppStd.Iostreams.Part04.Loop

/-!
# [istream.sentry] Class `basic_istream::sentry`
-/

namespace CppStd.Iostreams.Part04

variable {C : Type} {T : Traits C} {E : Type} {B : Streambuf C T E}

/-- [istream.sentry]/1, synopsis: the state of a `basic_istream::sentry` object
is its exposition-only member `ok_`. -/
structure Sentry where
  /-- `ok_` -/
  ok : Bool
  deriving Repr, DecidableEq, Inhabited

/-- [istream.sentry]/6 `~sentry()`: Effects: None. -/
def Sentry.destroy (_s : Sentry) : Unit := ()

/-- [istream.sentry]/7 `explicit operator bool() const`: Returns: `ok_`. -/
def Sentry.toBool (s : Sentry) : Bool := s.ok

/-- [istream.sentry]/3: `is.tie()->flush()` is called unless `is.tie()` is a
null pointer; the implementation may suppress the call when the put area of
`is.tie()` is empty. (The draft also lets the implementation defer the call
until `is.rdbuf()->underflow()` is called and eliminate it if that never
happens before the sentry is destroyed; that liberty is not modeled.) -/
def flushTie (impl : Impl) (is : Istream C T E B) : Istream C T E B :=
  match is.tie with
  | none => is
  | some t =>
    if t.putArea = [] ∧ impl.suppressEmptyTieFlush then is
    else { is with tie := some t.flush }

/-- [istream.sentry]/2: when `is.tie()` is non-null and its put area is non-empty, `is.tie()->flush()` is called. -/
theorem flushTie_nonempty (impl : Impl) (is : Istream C T E B) (t : Tie C)
    (h : is.tie = some t) (hne : t.putArea ≠ []) : (flushTie impl is).tie = some t.flush := by
  simp only [flushTie, h]
  split
  · rename_i hc
    exact absurd hc.1 hne
  · rfl

/-- [istream.sentry]/2: when `is.tie()` is null nothing is flushed. -/
theorem flushTie_null (impl : Impl) (is : Istream C T E B) (h : is.tie = none) : flushTie impl is = is := by
  simp only [flushTie, h]

/-- [istream.sentry]/2: flushing the tie leaves the input buffer unchanged. -/
theorem flushTie_rdbuf (impl : Impl) (is : Istream C T E B) : (flushTie impl is).rdbuf = is.rdbuf := by
  simp only [flushTie]
  split
  · rfl
  · split <;> rfl

/-- [istream.sentry]/3–4: "the function extracts and discards each character as
long as the next available input character `c` is a whitespace character".
Whitespace is decided as in [istream.sentry]/5, by
`use_facet<ctype<charT>>(is.getloc()).is(ctype.space, c)`. Stops at
`traits::eof()` (cause `eof`) or at the first non-whitespace character. -/
def skipWhitespace (is : Istream C T E B) : Istream C T E B × StopCause × Option E :=
  let r := peekLoop (Y := Unit)
    (fun x c _ => ((), if x.1.loc.isSpace (T.to_char c) then Peek.extract else Peek.stop))
    (fun _ => false) (is, ())
  (r.1.1, r.2.1, r.2.2)

/-- The outcome of constructing a `sentry` object: the stream afterwards,
`ok_`, and the exception the constructor exits with. ([istream.sentry]/5). -/
structure SentryResult (C : Type) (T : Traits C) (E : Type) (B : Streambuf C T E) where
  /-- The stream after the preparation. -/
  stream : Istream C T E B
  /-- `ok_`. -/
  ok : Bool
  /-- The exception the constructor exits with, if any. -/
  exn : Option (Exn E)

/-- [istream.sentry]/2: after `setstate(failbit)` the state is not `goodbit`. -/
theorem Iostate.or_failbit_ne_goodbit (a : Iostate) : a.or Iostate.failbit ≠ Iostate.goodbit := by
  cases a with
  | mk e f b => simp [Iostate.or, Iostate.failbit, Iostate.goodbit]

/-- [istream.sentry]/2: after `setstate(failbit | eofbit)` the state is not `goodbit`. -/
theorem Iostate.or_eofFail_ne_goodbit (a : Iostate) : a.or Iostate.eofFail ≠ Iostate.goodbit := by
  cases a with
  | mk e f b => simp [Iostate.or, Iostate.eofFail, Iostate.goodbit]

/-- [istream.sentry]/3: what the constructor does when `is.good()` is false:
calls `is.setstate(failbit)` (which may throw) and nothing else; `ok_` is
then false. -/
def sentryBad (is : Istream C T E B) : SentryResult C T E B :=
  let r := Istream.setstate Iostate.failbit is
  ⟨r.1, r.1.good, r.2⟩

/-- [istream.sentry]/2: when `is.good()` is false the constructor calls `is.setstate(failbit)`. -/
theorem sentryBad_rdstate (is : Istream C T E B) : (sentryBad is).stream.rdstate = is.rdstate.or Iostate.failbit := by
  simp only [sentryBad, Istream.setstate_rdstate]

/-- [istream.sentry]/5: when `is.good()` is false, `ok_` is `false`. -/
theorem sentryBad_ok (is : Istream C T E B) : (sentryBad is).ok = false := by
  simp only [sentryBad, Istream.good, Istream.setstate_rdstate]
  cases is.rdstate with
  | mk e f b => cases e <;> cases f <;> cases b <;> simp [Iostate.or, Iostate.failbit, Iostate.goodbit]

/-- [istream.sentry]/2: `setstate(failbit)` throws `ios_base::failure` iff `exceptions() & failbit` is nonzero. -/
theorem sentryBad_throws_iff (is : Istream C T E B) :
    (sentryBad is).exn = some (Exn.failure : Exn E) ↔
      (is.exceptions.and (is.rdstate.or Iostate.failbit)).nonzero = true := by
  simp only [sentryBad]
  exact Istream.setstate_throws_iff _ _

/-- `flushTie` leaves every member but `tie()` unchanged. ([istream.sentry]/2). -/
theorem flushTie_preserves (impl : Impl) (is : Istream C T E B) :
    (flushTie impl is).rdstate = is.rdstate ∧ (flushTie impl is).exceptions = is.exceptions ∧
      (flushTie impl is).skipws = is.skipws ∧ (flushTie impl is).width = is.width ∧
      (flushTie impl is).loc = is.loc ∧ (flushTie impl is).gcount = is.gcount := by
  simp only [flushTie]
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `skipWhitespace` on a stream whose buffer is null stops at once: nothing is
extracted and the cause is `eof`. ([istream.sentry]/2). -/
theorem skipWhitespace_none (is : Istream C T E B) (hb : is.rdbuf = none) :
    skipWhitespace is = (is, .eof, none) := by
  simp only [skipWhitespace, peekLoop_none (decide := fun x c _ => ((), if x.1.loc.isSpace (T.to_char c) then Peek.extract else Peek.stop))
    (done := fun _ => false) (x := (is, ())) hb (by rfl)]

/-- `skipWhitespace` leaves every member of the stream but `rdbuf()` unchanged. ([istream.sentry]/2). -/
theorem skipWhitespace_preserves (is : Istream C T E B) :
    (skipWhitespace is).1.rdstate = is.rdstate ∧ (skipWhitespace is).1.exceptions = is.exceptions ∧
      (skipWhitespace is).1.skipws = is.skipws ∧ (skipWhitespace is).1.width = is.width ∧
      (skipWhitespace is).1.tie = is.tie ∧ (skipWhitespace is).1.loc = is.loc ∧
      (skipWhitespace is).1.gcount = is.gcount :=
  peekLoop_preserves _ _ (is, ())

/-- [istream.sentry]/3: the result of the whitespace skip: on `eof()` call
`setstate(failbit | eofbit)`, which may throw `ios_base::failure`; propagate an
exception thrown by the stream buffer; otherwise leave the error state alone. -/
def skipSettle (r : Istream C T E B × StopCause × Option E) : Istream C T E B × Option (Exn E) :=
  match r.2.2 with
  | some e => (r.1, some (.input e))
  | none =>
    match r.2.1 with
    | .eof => Istream.setstate Iostate.eofFail r.1
    | .decided => (r.1, none)

/-- [istream.sentry]/3–5: the preparation performed when `is.good()` is true:
synchronize the tied stream, then (unless `noskipws` is true or the `skipws`
flag is clear) extract and discard whitespace. -/
def sentryPrepare (impl : Impl) (is : Istream C T E B) (noskipws : Bool) :
    Istream C T E B × Option (Exn E) :=
  match !noskipws && is.skipws with
  | true => skipSettle (skipWhitespace (flushTie impl is))
  | false => (flushTie impl is, none)

/-- [istream.sentry]/3–5: what the constructor does when `is.good()` is true:
performs the preparation; `ok_` is true iff the stream is good afterwards,
unless the constructor exits by throwing an exception (then `ok_` is false). -/
def sentryGood (impl : Impl) (is : Istream C T E B) (noskipws : Bool) : SentryResult C T E B :=
  let r := sentryPrepare impl is noskipws
  ⟨r.1, r.2.isNone && r.1.good, r.2⟩

/-- [istream.sentry]/3–5: construction of a `basic_istream::sentry` object on
`is` with second argument `noskipws`. -/
def sentry (impl : Impl) (is : Istream C T E B) (noskipws : Bool) : SentryResult C T E B :=
  match is.good with
  | true => sentryGood impl is noskipws
  | false => sentryBad is

/-- [istream.sentry]/2: when `is.good()` is true the constructor prepares for input. -/
theorem sentry_good_eq (impl : Impl) (is : Istream C T E B) (noskipws : Bool) (h : is.good = true) :
    sentry impl is noskipws = sentryGood impl is noskipws := by simp only [sentry, h]

/-- [istream.sentry]/2: when `is.good()` is false the constructor only calls `setstate(failbit)`. -/
theorem sentry_bad_eq (impl : Impl) (is : Istream C T E B) (noskipws : Bool) (h : is.good = false) :
    sentry impl is noskipws = sentryBad is := by simp only [sentry, h]

/-- [istream.sentry]/2: the whitespace skip leaves `exceptions()` unchanged. -/
theorem skipSettle_exceptions (r : Istream C T E B × StopCause × Option E) :
    (skipSettle r).1.exceptions = r.1.exceptions := by
  simp only [skipSettle]
  split
  · rfl
  · split
    · simp only [Istream.setstate, Istream.clear]
    · rfl

/-- [istream.sentry]/2-3: the preparation leaves `exceptions()` unchanged. -/
theorem sentryPrepare_exceptions (impl : Impl) (is : Istream C T E B) (noskipws : Bool) :
    (sentryPrepare impl is noskipws).1.exceptions = is.exceptions := by
  simp only [sentryPrepare]
  split
  · exact (skipSettle_exceptions _).trans ((skipWhitespace_preserves (flushTie impl is)).2.1.trans
      (flushTie_preserves impl is).2.1)
  · exact (flushTie_preserves impl is).2.1

/-- [istream.sentry]/5: after any preparation is completed, `ok_` is true iff
`is.good()` is true (when the constructor did not exit by throwing). -/
theorem sentry_ok_iff_good (impl : Impl) (is : Istream C T E B) (noskipws : Bool)
    (h : (sentry impl is noskipws).exn = none) :
    (sentry impl is noskipws).ok = (sentry impl is noskipws).stream.good := by
  simp only [sentry] at h ⊢
  split at h
  · simp only [sentryGood] at h ⊢
    rw [h, Option.isNone_none, Bool.true_and]
  · rfl

/-- The sentry only moves the stream buffer forward (whitespace skipping). ([istream.sentry]/2). -/
theorem sentry_reach (impl : Impl) (is : Istream C T E B) (noskipws : Bool) :
    B.Reach is.rdbuf (sentry impl is noskipws).stream.rdbuf := by
  have hr : B.Reach is.rdbuf (flushTie impl is).rdbuf := by
    rw [flushTie_rdbuf]; exact @Streambuf.Reach.refl C T E B _
  simp only [sentry]
  split
  · simp only [sentryGood, sentryPrepare]
    split
    · have h1 := peekLoop_reach (Y := Unit)
        (fun x c _ => ((), if x.1.loc.isSpace (T.to_char c) then Peek.extract else Peek.stop))
        (fun _ => false) ((flushTie impl is), ())
      simp only [skipSettle]
      split
      · exact hr.trans h1
      · split
        · exact hr.trans h1
        · exact hr.trans h1
    · exact hr
  · simp only [sentryBad]
    exact @Streambuf.Reach.refl C T E B _

/-- The sentry leaves `gcount()` unchanged. ([istream.sentry]/2). -/
theorem sentry_gcount (impl : Impl) (is : Istream C T E B) (noskipws : Bool) :
    (sentry impl is noskipws).stream.gcount = is.gcount := by
  simp only [sentry]
  split
  · simp only [sentryGood, sentryPrepare]
    split
    · have h1 := (skipWhitespace_preserves (flushTie impl is)).2.2.2.2.2.2
      have h2 := (flushTie_preserves impl is).2.2.2.2.2
      simp only [skipSettle]
      split
      · exact h1.trans h2
      · split
        · simp only [Istream.setstate, Istream.clear]
          exact h1.trans h2
        · exact h1.trans h2
    · exact (flushTie_preserves impl is).2.2.2.2.2
  · simp only [sentryBad, Istream.setstate, Istream.clear]

/-- The `sentry` constructor changes no member of the stream except `rdstate()`,
`rdbuf()` and `tie()` (whose put area is flushed): `exceptions()`, `skipws`,
`width()`, the locale and `gcount()` are preserved. ([istream.sentry]/2). -/
theorem sentry_preserves (impl : Impl) (is : Istream C T E B) (noskipws : Bool) :
    (sentry impl is noskipws).stream.exceptions = is.exceptions ∧
      (sentry impl is noskipws).stream.skipws = is.skipws ∧
      (sentry impl is noskipws).stream.width = is.width ∧
      (sentry impl is noskipws).stream.loc = is.loc := by
  have ft : (flushTie impl is).exceptions = is.exceptions ∧ (flushTie impl is).skipws = is.skipws ∧
      (flushTie impl is).width = is.width ∧ (flushTie impl is).loc = is.loc :=
    ⟨(flushTie_preserves impl is).2.1, (flushTie_preserves impl is).2.2.1,
      (flushTie_preserves impl is).2.2.2.1, (flushTie_preserves impl is).2.2.2.2.1⟩
  have sk : (skipWhitespace (flushTie impl is)).1.exceptions = (flushTie impl is).exceptions ∧
      (skipWhitespace (flushTie impl is)).1.skipws = (flushTie impl is).skipws ∧
      (skipWhitespace (flushTie impl is)).1.width = (flushTie impl is).width ∧
      (skipWhitespace (flushTie impl is)).1.loc = (flushTie impl is).loc :=
    ⟨(skipWhitespace_preserves (flushTie impl is)).2.1, (skipWhitespace_preserves (flushTie impl is)).2.2.1,
      (skipWhitespace_preserves (flushTie impl is)).2.2.2.1, (skipWhitespace_preserves (flushTie impl is)).2.2.2.2.2.1⟩
  have ss : ∀ r : Istream C T E B × StopCause × Option E, (skipSettle r).1.exceptions = r.1.exceptions ∧
      (skipSettle r).1.skipws = r.1.skipws ∧ (skipSettle r).1.width = r.1.width ∧
      (skipSettle r).1.loc = r.1.loc := by
    intro r
    simp only [skipSettle]
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · split
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Istream.setstate, Istream.clear]
      · exact ⟨rfl, rfl, rfl, rfl⟩
  simp only [sentry]
  split
  · simp only [sentryGood, sentryPrepare]
    split
    · exact ⟨((ss _).1.trans sk.1).trans ft.1, ((ss _).2.1.trans sk.2.1).trans ft.2.1,
        ((ss _).2.2.1.trans sk.2.2.1).trans ft.2.2.1, ((ss _).2.2.2.trans sk.2.2.2).trans ft.2.2.2⟩
    · exact ft
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sentryBad, Istream.setstate, Istream.clear]

/-- [istream.sentry]/3-5: when `is.good()` is true, `skipws` is set, no stream
is tied to `is` and the stream buffer is null, the whitespace skip meets
end-of-file at once, so `setstate(failbit | eofbit)` is called and the `sentry`
object converts to `false`. -/
theorem sentry_none (impl : Impl) (is : Istream C T E B) (hg : is.good = true) (hb : is.rdbuf = none)
    (hw : is.skipws = true) (ht : is.tie = none) :
    (sentry impl is false).stream.rdstate = is.rdstate.or Iostate.eofFail ∧ (sentry impl is false).ok = false := by
  simp only [sentry, hg, sentryGood, sentryPrepare, hw, Bool.not_false, Bool.true_and,
    flushTie_null impl is ht, skipWhitespace_none is hb, skipSettle]
  constructor
  · exact Istream.setstate_rdstate _ _
  · simp [Istream.good, Istream.setstate_rdstate, Iostate.or_eofFail_ne_goodbit]

/-- If the `sentry` constructor exits by throwing an exception, `ok_` is false. ([istream.sentry]/5). -/
theorem sentry_exn_ok_false (impl : Impl) (is : Istream C T E B) (noskipws : Bool) {e : Exn E}
    (h : (sentry impl is noskipws).exn = some e) : (sentry impl is noskipws).ok = false := by
  cases hg : is.good with
  | true =>
    rw [sentry_good_eq impl is noskipws hg] at h
    simp only [sentryGood] at h
    simp only [sentry_good_eq impl is noskipws hg, sentryGood, h, Option.isNone_some, Bool.false_and]
  | false =>
    rw [sentry_bad_eq impl is noskipws hg]
    simp [sentryBad, Istream.good, Istream.setstate_rdstate, Iostate.or_failbit_ne_goodbit]

/-- [istream.sentry]/3: when `is.good()` is false the constructor calls
`is.setstate(failbit)` and performs no other preparation. -/
theorem sentry_not_good (impl : Impl) (is : Istream C T E B) (noskipws : Bool) (h : is.good = false) :
    (sentry impl is noskipws).stream.rdstate = is.rdstate.or Iostate.failbit ∧
      ((sentry impl is noskipws).exn = some Exn.failure ↔
        (is.exceptions.and (is.rdstate.or Iostate.failbit)).nonzero = true) := by
  rw [sentry_bad_eq impl is noskipws h]
  exact ⟨sentryBad_rdstate is, sentryBad_throws_iff is⟩

/-- The sentry leaves `exceptions()` unchanged. ([istream.sentry]/2). -/
theorem sentry_exceptions (impl : Impl) (is : Istream C T E B) (noskipws : Bool) :
    (sentry impl is noskipws).stream.exceptions = is.exceptions := by
  simp only [sentry]
  split
  · simp only [sentryGood]
    exact sentryPrepare_exceptions impl is noskipws
  · simp only [sentryBad, Istream.setstate, Istream.clear]

/-- With an empty exception mask the sentry constructor never exits by
throwing `ios_base::failure` (an exception thrown by the stream buffer still
propagates). ([istream.sentry]/5). -/
theorem option_none_ne_some (x : Exn E) : (none : Option (Exn E)) ≠ some x := fun h => nomatch h

/-- [istream.sentry]/2: an input exception is not `ios_base::failure`. -/
theorem exn_input_ne_failure (e : E) : (some (Exn.input e) : Option (Exn E)) ≠ some Exn.failure :=
  fun h => nomatch h

/-- [istream.sentry]/2: with an empty exception mask the sentry constructor never throws `ios_base::failure`. -/
theorem sentry_noFailure (impl : Impl) (is : Istream C T E B) (noskipws : Bool)
    (h : is.exceptions = Iostate.goodbit) :
    (sentry impl is noskipws).exn ≠ some (Exn.failure : Exn E) := by
  simp only [sentry]
  split
  · simp only [sentryGood, sentryPrepare]
    split
    · have hm : (skipWhitespace (flushTie impl is)).1.exceptions = Iostate.goodbit :=
        (skipWhitespace_preserves (flushTie impl is)).2.1.trans ((flushTie_preserves impl is).2.1.trans h)
      simp only [skipSettle]
      split
      · rename_i e he
        intro hx
        exact nomatch hx
      · split
        · rename_i c hc
          intro hx
          rw [Istream.setstate_noThrow (is := (skipWhitespace (flushTie impl is)).1) hm Iostate.eofFail] at hx
          exact nomatch hx
        · intro hx
          exact nomatch hx
    · intro hx
      exact nomatch hx
  · simp only [sentryBad]
    intro hx
    rw [Istream.setstate_noThrow (is := is) h Iostate.failbit] at hx
    exact nomatch hx

/-- [istream.sentry]/3: if `is.good()` holds, `is.tie()` is not null and its put
area is not empty, the constructor calls `is.tie()->flush()` (the whitespace
skip preserves `tie()`). -/
theorem sentry_flushes_tie (impl : Impl) (is : Istream C T E B) (noskipws : Bool) (t : Tie C)
    (hg : is.good = true) (ht : is.tie = some t) (hne : t.putArea ≠ []) :
    ((sentry impl is noskipws).stream).tie = some t.flush ∨ (!noskipws && is.skipws) = false := by
  rw [sentry_good_eq impl is noskipws hg]
  simp only [sentryGood, sentryPrepare]
  split
  · have h1 := flushTie_nonempty impl is t ht hne
    have h2 : ((skipWhitespace (flushTie impl is)).1).tie = (flushTie impl is).tie :=
      (skipWhitespace_preserves (flushTie impl is)).2.2.2.2.1
    simp only [skipSettle]
    split
    · exact Or.inl (h2.trans h1)
    · split
      · simp only [Istream.setstate, Istream.clear]
        exact Or.inl (h2.trans h1)
      · exact Or.inl (h2.trans h1)
  · rename_i hb
    exact Or.inr hb

/-- When `is.good()` is false the sentry does not touch the stream buffer. ([istream.sentry]/2). -/
theorem sentry_rdbuf (impl : Impl) (is : Istream C T E B) (noskipws : Bool)
    (h : is.good = false) : (sentry impl is noskipws).stream.rdbuf = is.rdbuf := by
  rw [sentry_bad_eq impl is noskipws h]
  simp only [sentryBad, Istream.setstate, Istream.clear]

end CppStd.Iostreams.Part04
