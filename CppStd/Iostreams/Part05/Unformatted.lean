import CppStd.Iostreams.Part05.Formatted

/-!
# [ostream.unformatted]: unformatted output functions

The common protocol of the unformatted output functions ([ostream.unformatted]/1)
and its consequence lemmas. The members `put`, `write` and `flush` are defined
in `UnformattedMembers.lean` on top of this protocol.

Draft: `source/iostreams.tex`, lines 6877–6897.
-/

namespace CppStd.Iostreams.Part05

variable {charT Loc SB : Type}

/-- What happened when an unformatted output function "endeavors to generate
the requested output" ([ostream.unformatted]/1) after its `sentry` returned
`true`. -/
inductive OutputAttempt (charT Loc SB : Type) where
  /-- The output was generated; the new stream state. -/
  | ok : OstreamState charT Loc SB → OutputAttempt charT Loc SB
  /-- An exception was thrown during output: `badbit` is set and the
  exception is rethrown iff `(exceptions() & badbit) != 0`. -/
  | threw : Exn → OutputAttempt charT Loc SB
  /-- An exception thrown by the function itself (e.g. `ios_base::failure`
  from `setstate`): it propagates out of the function unchanged. -/
  | propagates : Exn → OutputAttempt charT Loc SB

/-- What an unformatted output function does once its `sentry` returned
`true`. -/
abbrev UnformattedGen (charT Loc SB : Type) :=
  OstreamState charT Loc SB → OutputAttempt charT Loc SB

/-- The common protocol of the unformatted output functions
([ostream.unformatted]/1): construct a `sentry`; if it converts to `true`,
generate the output; if an exception is thrown during output, `badbit` is set
(in `*this`'s error state, without causing an `ios_base::failure` to be
thrown) and the exception is rethrown iff `(exceptions() & badbit) != 0`;
finally the `sentry` is destroyed and the result returned. -/
def unformattedOutput (impl : SentryImpl charT Loc SB) (ops : StreambufOps charT SB)
    (uncaughtExceptions : Bool) (s : OstreamState charT Loc SB) (gen : UnformattedGen charT Loc SB) :
    Outcome (OstreamState charT Loc SB) :=
  match sentryCtor impl ops s with
  | .error e => .error e
  | .ok (sen, s₁) =>
    match sen.ok with
    | false => .ok (sentryDtor ops uncaughtExceptions sen s₁)
    | true =>
      match gen s₁ with
      | .ok s₂ => .ok (sentryDtor ops uncaughtExceptions sen s₂)
      | .threw e => match handleCalledException s₁ e with
        | .error e' => .error e'
        | .ok s₂ => .ok (sentryDtor ops uncaughtExceptions sen s₂)
      | .propagates e => .error e

/-- If the `sentry` is `false`, nothing is generated and no state bit is set. -/
theorem unformattedOutput_of_not_good (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (s : OstreamState charT Loc SB)
    (gen : UnformattedGen charT Loc SB) {sen : Sentry} {s₁ : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = false) :
    unformattedOutput impl ops u s gen = .ok (sentryDtor ops u sen s₁) := by
  simp only [unformattedOutput, hc, hg]

/-- If generation succeeds, the result is the generated state after the
`sentry` destructor. -/
theorem unformattedOutput_of_success (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (s : OstreamState charT Loc SB)
    (gen : UnformattedGen charT Loc SB) {sen : Sentry} {s₁ s₂ : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hgen : gen s₁ = .ok s₂) :
    unformattedOutput impl ops u s gen = .ok (sentryDtor ops u sen s₂) := by
  simp only [unformattedOutput, hc, hg, hgen]

/-- If generation throws and `badbit` is not set in `exceptions()`, the
exception is swallowed, `badbit` is set, and the function returns normally. -/
theorem unformattedOutput_of_throw_swallow (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (s : OstreamState charT Loc SB)
    (gen : UnformattedGen charT Loc SB) {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hgen : gen s₁ = .threw e)
    (hbad : ¬ IosState.has s₁.exceptions IosState.badbit) :
    unformattedOutput impl ops u s gen =
      .ok (sentryDtor ops u sen (s₁.setStateDirect IosState.badbit)) := by
  simp only [unformattedOutput, hc, hg, hgen]
  rw [handleCalledException_ok_of s₁ e hbad]

/-- If generation throws and `badbit` is set in `exceptions()`, the
exception is rethrown ([ostream.unformatted]/1: "then the exception is
rethrown"). -/
theorem unformattedOutput_of_throw_rethrow (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (s : OstreamState charT Loc SB)
    (gen : UnformattedGen charT Loc SB) {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hgen : gen s₁ = .threw e)
    (hbad : IosState.has s₁.exceptions IosState.badbit = true) :
    unformattedOutput impl ops u s gen = .error e := by
  simp only [unformattedOutput, hc, hg, hgen]
  rw [(handleCalledException_error_iff s₁ e).mpr hbad]

/-- If generation throws, the exception goes through the rule of
[ostream.unformatted]/1. -/
theorem unformattedOutput_of_throw (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (s : OstreamState charT Loc SB)
    (gen : UnformattedGen charT Loc SB) {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hgen : gen s₁ = .threw e) :
    unformattedOutput impl ops u s gen =
      (match handleCalledException s₁ e with
      | .error e' => .error e'
      | .ok s₂ => .ok (sentryDtor ops u sen s₂)) := by
  simp only [unformattedOutput, hc, hg, hgen]

/-- If the function itself throws, the exception propagates unchanged. -/
theorem unformattedOutput_of_propagates (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (s : OstreamState charT Loc SB)
    (gen : UnformattedGen charT Loc SB) {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hgen : gen s₁ = .propagates e) :
    unformattedOutput impl ops u s gen = .error e := by
  simp only [unformattedOutput, hc, hg, hgen]

/-- Whether the result of an unformatted output function is an exception. -/
theorem unformattedOutput_isError_iff (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (s : OstreamState charT Loc SB)
    (gen : UnformattedGen charT Loc SB) {sen : Sentry} {s₁ : OstreamState charT Loc SB}
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) :
    Outcome.isError (unformattedOutput impl ops u s gen) = true ↔
      (sen.ok = true ∧ ((∃ e, gen s₁ = .threw e ∧
        IosState.has s₁.exceptions IosState.badbit = true) ∨
        ∃ e, gen s₁ = .propagates e)) := by
  simp only [unformattedOutput, hc]
  cases hg : sen.ok with
  | false => simp [hg, Outcome.isError]
  | true =>
    simp only [hg]
    cases hgen : gen s₁ with
    | ok s₂ => simp only [hgen]; simp [Outcome.isError]
    | threw e =>
      simp only [hgen]
      cases hb : IosState.has s₁.exceptions IosState.badbit with
      | true =>
        rw [(handleCalledException_error_iff s₁ e).mpr hb]
        simp [Outcome.isError]
      | false =>
        rw [handleCalledException_ok_of s₁ e (by simp [hb])]
        simp [Outcome.isError]
    | propagates e => simp only [hgen]; simp [Outcome.isError]

/-- If generation threw and the exception was not rethrown, the resulting
state has `badbit` set. -/
theorem unformattedOutput_of_throw_sets_badbit (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (s : OstreamState charT Loc SB)
    (gen : UnformattedGen charT Loc SB) {sen : Sentry} {s₁ s' : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hgen : gen s₁ = .threw e)
    (hr : unformattedOutput impl ops u s gen = .ok s') :
    IosState.has s'.rdstate IosState.badbit = true := by
  have hnb : ¬ IosState.has s₁.exceptions IosState.badbit := by
    cases hb : IosState.has s₁.exceptions IosState.badbit with
    | true =>
      rw [unformattedOutput_of_throw_rethrow impl ops u s gen (e := e) hc hg hgen hb] at hr
      exact absurd hr (by simp)
    | false => exact by simp [hb]
  rw [unformattedOutput_of_throw_swallow impl ops u s gen (e := e) hc hg hgen hnb] at hr
  cases hr
  rcases sentryDtor_rdstate ops u sen (s₁.setStateDirect IosState.badbit) with h | h
  · rw [h, OstreamState.setStateDirect_rdstate]; exact has_badbit_of_or _
  · rw [h]; exact has_badbit_of_or _

/-- The `sentry` is destroyed exactly once, also on the error path: the
returned state's buffer is that of the stream after the `sentry` destructor. -/
theorem unformattedOutput_of_throw_swallow_rdbuf (impl : SentryImpl charT Loc SB)
    (ops : StreambufOps charT SB) (u : Bool) (s : OstreamState charT Loc SB)
    (gen : UnformattedGen charT Loc SB) {sen : Sentry} {s₁ : OstreamState charT Loc SB} (e : Exn)
    (hc : sentryCtor impl ops s = .ok (sen, s₁)) (hg : sen.ok = true)
    (hgen : gen s₁ = .threw e)
    (hbad : ¬ IosState.has s₁.exceptions IosState.badbit) :
    (unformattedOutput impl ops u s gen) =
      .ok (sentryDtor ops u sen (s₁.setStateDirect IosState.badbit)) :=
  unformattedOutput_of_throw_swallow impl ops u s gen (e := e) hc hg hgen hbad

end CppStd.Iostreams.Part05
