import CppStd.Exec.Part03.Traits

/-!
# [exec.stop.when] Exposition-only `execution::stop-when`

`stop-when` fuses an additional stop token into a sender so that the
resulting operation state receives stop requests from both the token and the
receiver's stop token ([exec.stop.when]/1).
-/

namespace CppStd.Exec.Part03

/-- The outcome of `stop-when(sndr, token)` ([exec.stop.when]/2). -/
inductive StopWhenResult where
  /-- Ill-formed: `sndr` is not a sender or `token` is not a
  `stoppable_token`. -/
  | illFormed
  /-- `token` is an `unstoppable_token`: the expression is
  expression-equivalent to `(void)token, sndr`. -/
  | forwarded
  /-- The expression returns a sender whose connection is adapted. -/
  | adapted
  deriving Repr, DecidableEq, Inhabited

/-- [exec.stop.when]/2: ill-formed unless `sender<decltype((sndr))>` and
`stoppable_token<remove_cvref_t<decltype((token))>>`; if the token is an
`unstoppable_token`, the sender is forwarded unchanged. -/
def stopWhen (T : Traits) (S Token : Ty) : StopWhenResult :=
  if !(T.sender S && T.stoppableToken Token) then .illFormed
  else if T.unstoppableToken Token then .forwarded
  else .adapted

/-- [exec.stop.when]/2: the effects of connecting the adapted sender `osndr`
to a receiver `r` with stop token `rtoken`: if `rtoken` is an
`unstoppable_token`, equivalent to `connect(write_env(sndr, prop(get_stop_token, token)), r)`;
otherwise the environment carries the fused token `stoken`. -/
inductive StopWhenConnect where
  /-- `rtoken` is unstoppable: the receiver's token can never request stop. -/
  | writeEnvToken
  /-- `rtoken` may request stop: the environment carries `stoken`. -/
  | writeEnvStoken
  deriving Repr, DecidableEq, Inhabited

/-- The connection choice for a receiver whose stop token is `rtoken`. -/
def stopWhenConnect (rtokenUnstoppable : Bool) : StopWhenConnect :=
  if rtokenUnstoppable then .writeEnvToken else .writeEnvStoken

/-- The exposition-only type `stoken-t`: a token whose stop state is the
disjunction of `token`'s and `rtoken`'s. -/
structure SToken where
  /-- `token`. -/
  token : StopToken
  /-- `rtoken`. -/
  rtoken : StopToken
  deriving Repr, DecidableEq

/-- `stoken.stop_requested()` returns `token.stop_requested() || rtoken.stop_requested()`. -/
def SToken.stopRequested (s : SToken) : Bool := s.token.stopRequested || s.rtoken.stopRequested

/-- `stoken.stop_possible()` returns `token.stop_possible() || rtoken.stop_possible()`. -/
def SToken.stopPossible (s : SToken) : Bool := s.token.stopPossible || s.rtoken.stopPossible

/-- `stoken-t` models `stoppable_token`: a stop can be requested only if it is possible. -/
theorem SToken.valid (s : SToken) (ht : s.token.valid) (hr : s.rtoken.valid) :
    s.stopRequested → s.stopPossible := by
  intro h
  simp only [SToken.stopRequested, SToken.stopPossible, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (ht h)
  · exact Or.inr (hr h)

/-- The stop state of `stoken` as a `StopToken`. -/
def SToken.toStopToken (s : SToken) : StopToken := ⟨s.stopRequested, s.stopPossible⟩

/-- [exec.stop.when]/2: `stoken-t` is never an `unstoppable_token` when either
input token makes a stop possible. -/
theorem SToken.unstoppable_iff (s : SToken) :
    s.toStopToken.unstoppable = (!s.token.stopPossible && !s.rtoken.stopPossible) := by
  simp [SToken.toStopToken, StopToken.unstoppable, SToken.stopPossible]

/-- The state of a callback registered with `stoken`: it is invoked at most
once, when a callback registered with `token` or `rtoken` would be invoked. -/
structure STokenCallback where
  /-- Whether the callback has already been invoked. -/
  invoked : Bool
  deriving Repr, DecidableEq

/-- A freshly registered callback has not been invoked. -/
def STokenCallback.new : STokenCallback := ⟨false⟩

/-- An event that would invoke a callback registered with `token` or `rtoken`
invokes the `stoken` callback if it has not been invoked yet. -/
def STokenCallback.tryInvoke (c : STokenCallback) (wouldInvoke : Bool) : STokenCallback × Bool :=
  if wouldInvoke && !c.invoked then (⟨true⟩, true) else (c, false)

/-- The callback is invoked at most once. -/
theorem STokenCallback.invoked_at_most_once (c : STokenCallback) (w₁ w₂ : Bool) :
    ((c.tryInvoke w₁).1.tryInvoke w₂).2 = true → (c.tryInvoke w₁).2 = false := by
  simp [STokenCallback.tryInvoke]
  cases c.invoked <;> cases w₁ <;> cases w₂ <;> simp_all

/-- If a callback registered with `token` or `rtoken` would be invoked and
the `stoken` callback has not been invoked, it is invoked. -/
theorem STokenCallback.tryInvoke_new (w : Bool) : (STokenCallback.new.tryInvoke w).2 = w := by
  simp [STokenCallback.new, STokenCallback.tryInvoke]
  cases w <;> rfl

end CppStd.Exec.Part03
