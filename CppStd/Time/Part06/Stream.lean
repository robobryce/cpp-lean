import CppStd.Core

/-!
# Stream vocabulary for [time.parse]

Minimal abstract model of the parts of `<istream>` that [time.parse] relies
on: the `ios_base::iostate` flags, `gcount()`, the `basic_istream::sentry`
constructed by unformatted input functions, and the transition law of an
unformatted input function. The owning subclauses are cited in each
docstring; this file only restates what [time.parse]/15 needs.
-/

namespace CppStd.Time.Part06

/-! ## [ios.state]: iostate -/

/-- The bits of `ios_base::iostate` other than `goodbit` ([ios.iostate]). -/
inductive StateBit where
  | eofbit
  | failbit
  | badbit
  deriving Repr, DecidableEq, Inhabited

/-- `ios_base::iostate` as a set of bits. -/
structure IosState where
  eofbit : Bool := false
  failbit : Bool := false
  badbit : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace IosState

/-- `ios_base::goodbit`. -/
def goodbit : IosState := {}

/-- `is.good()`: `rdstate() == goodbit` ([ios.state]/4). -/
def good (s : IosState) : Bool := !(s.eofbit || s.failbit || s.badbit)

/-- `clear(rdstate() | b)`: the effect of `setstate(b)` ([ios.state]/5). -/
def set (s : IosState) (b : StateBit) : IosState :=
  match b with
  | .eofbit => { s with eofbit := true }
  | .failbit => { s with failbit := true }
  | .badbit => { s with badbit := true }

/-- Bitwise union of two states. -/
def union (a b : IosState) : IosState :=
  ⟨a.eofbit || b.eofbit, a.failbit || b.failbit, a.badbit || b.badbit⟩

/-- `rdstate() & failbit` -/
def failed (s : IosState) : Bool := s.failbit

@[simp] theorem good_goodbit : IosState.goodbit.good = true := by decide

theorem set_goodbit_failbit : IosState.goodbit.set .failbit = { eofbit := false, failbit := true, badbit := false } := by
  decide

theorem good_iff (s : IosState) : s.good = true ↔ s = goodbit := by
  cases s with
  | mk e f b => simp only [good, goodbit]; cases e <;> cases f <;> cases b <;> decide

end IosState

/-! ## The stream object -/

/-- Abstract state of a `basic_istream<charT, traits>` object: the characters
not yet extracted, the iostate, and the value `gcount()` returns. -/
structure Stream where
  /-- Characters not yet extracted from the stream buffer. -/
  input : List Char
  /-- `rdstate()`. -/
  state : IosState := IosState.goodbit
  /-- Value returned by `gcount()`. -/
  gcount : Nat := 0
  deriving Repr, DecidableEq, Inhabited

namespace Stream

/-- `is.good()`. -/
def good (s : Stream) : Bool := s.state.good

/-- `is.setstate(b)`. -/
def setstate (s : Stream) (b : StateBit) : Stream := { s with state := s.state.set b }

/-- The next character, if any (`sgetc()` returning `traits::eof()` is `none`). -/
def peek (s : Stream) : Option Char := s.input.head?

/-- Extract one character. If none is available, `eofbit` is set in the
local error state and extraction stops ([istream.unformatted]/2). -/
def bump (s : Stream) : Option Char × Stream :=
  match s.input with
  | [] => (none, s.setstate .eofbit)
  | c :: cs => (some c, { s with input := cs })

/-- Extract the first `n` characters (fewer if the input runs out, in which
case `eofbit` is set). -/
def bumpN : Nat → Stream → (List Char × Stream)
  | 0, s => ([], s)
  | n + 1, s =>
    match s.bump with
    | (none, s') => ([], s')
    | (some c, s') =>
      let (cs, s'') := bumpN n s'
      (c :: cs, s'')

theorem setstate_good_iff (s : Stream) : (s.setstate .failbit).good = false := by
  simp [setstate, good, IosState.good, IosState.set]

@[ext]
theorem ext {a b : Stream} (h₁ : a.input = b.input) (h₂ : a.state = b.state)
    (h₃ : a.gcount = b.gcount) : a = b := by
  cases a; cases b; simp_all

/-- A stream whose state is reset to `goodbit`: the *local error state* of
[istream.unformatted]/1 on which the input-obtaining phase operates. -/
def withLocalState (s : Stream) : Stream := { s with state := IosState.goodbit }

theorem withLocalState_state (s : Stream) : (withLocalState s).state = IosState.goodbit := rfl

end Stream

/-! ## [istream.sentry], [istream.unformatted] -/

/-- The `basic_istream::sentry` constructed with `noskipws = true` by every
unformatted input function ([istream.unformatted]/1). Its constructor
([istream.sentry]/3) calls `is.setstate(failbit)` if `is.good()` is `false`;
otherwise it prepares for input (which does not change the abstract state
modelled here) and `operator bool` yields whether the stream is good. -/
def sentry (s : Stream) : Bool × Stream :=
  if s.good then (true, s) else (false, s.setstate .failbit)

theorem sentry_true (s : Stream) (h : s.good = true) : sentry s = (true, s) := by
  simp [sentry, h]

theorem sentry_false (s : Stream) (h : s.good = false) :
    sentry s = (false, s.setstate .failbit) := by
  simp [sentry, h]

/-- The transition law of an unformatted input function
([istream.unformatted]/1-2) whose input-obtaining phase is `obtain`:
* the local error state starts at `goodbit`;
* if the sentry converts to `false`, no input is obtained and the number of
  extracted characters is set to 0;
* otherwise `obtain` runs on the stream carrying the local error state, the
  final iostate is the union of the original state and the local error
  state, and `gcount()` is the number of characters extracted. -/
def UnformattedInput (obtain : Stream → Stream) (s s' : Stream) : Prop :=
  (s.good = false ∧ s' = { s.setstate .failbit with gcount := 0 })
  ∨ (s.good = true ∧ s' = { s with
        input := (obtain s.withLocalState).input,
        state := s.state.union (obtain s.withLocalState).state,
        gcount := (obtain s.withLocalState).gcount })

theorem UnformattedInput.sentryFalse {obtain} {s : Stream} (h : s.good = false) :
    UnformattedInput obtain s { s.setstate .failbit with gcount := 0 } := Or.inl ⟨h, rfl⟩

theorem UnformattedInput.obtained {obtain} {s : Stream} (h : s.good = true) :
    UnformattedInput obtain s { s with
        input := (obtain s.withLocalState).input,
        state := s.state.union (obtain s.withLocalState).state,
        gcount := (obtain s.withLocalState).gcount } := Or.inr ⟨h, rfl⟩

/-- Every transition of an unformatted input function with a good stream
obtains its input by `obtain`; its iostate contains the original iostate. -/
theorem UnformattedInput.exists_obtain {obtain} {s s' : Stream}
    (h : UnformattedInput obtain s s') (hg : s.good = true) :
    s' = { s with
        input := (obtain s.withLocalState).input,
        state := s.state.union (obtain s.withLocalState).state,
        gcount := s'.gcount } ∧ s.state.union s'.state = s'.state := by
  rcases h with ⟨hgood, _⟩ | ⟨_, heq⟩
  · rw [hgood] at hg; exact absurd hg (by simp)
  · subst heq; exact ⟨rfl, by simp [IosState.union]⟩

/-- [time.parse]/15: "they have an unspecified effect on the value returned
by subsequent calls to `gcount()`": the transition is only determined up to
`gcount()`. -/
def ModuloGcount (R : Stream → Stream → Prop) : Stream → Stream → Prop :=
  fun s s' => ∃ g, R s { s' with gcount := g }

/-- [time.parse]/15: "All `from_stream` overloads behave as unformatted input
functions, except that they have an unspecified effect on the value returned
by subsequent calls to `basic_istream<>::gcount()`". -/
def BehavesAsUnformattedInput (R : Stream → Stream → Prop) : Prop :=
  ∃ obtain, ∀ s s', R s s' ↔ ModuloGcount (UnformattedInput obtain) s s'

theorem BehavesAsUnformattedInput.sentryFalse {R} (h : BehavesAsUnformattedInput R)
    (s : Stream) (hg : s.good = false) (s' : Stream) (r : R s s') :
    s'.input = s.input ∧ s'.state = (s.setstate .failbit).state := by
  obtain ⟨obtain, hq⟩ := h
  rw [hq s s'] at r
  obtain ⟨g, hu⟩ := r
  rcases hu with ⟨hgood, heq⟩ | ⟨hgood, _⟩
  · simp only [Stream.mk.injEq] at heq
    simp [Stream.setstate] at heq
    exact ⟨heq.1, heq.2.1⟩
  · rw [hgood] at hg; exact absurd hg (by simp)

/-- When the sentry succeeds the result's iostate contains the original
iostate: the local error state is only unioned in, never clears a bit. -/
theorem BehavesAsUnformattedInput.state_mono {R} (h : BehavesAsUnformattedInput R)
    (s s' : Stream) (hg : s.good = true) (r : R s s') :
    s.state.union s'.state = s'.state := by
  obtain ⟨obtain, hq⟩ := h
  rw [hq s s'] at r
  obtain ⟨g, hu⟩ := r
  rcases hu with ⟨hgood, _⟩ | ⟨_, heq⟩
  · rw [hgood] at hg; exact absurd hg (by simp)
  · have := heq.symm
    simp only [Stream.mk.injEq] at this
    rw [← this.2.1]
    simp [IosState.union]
