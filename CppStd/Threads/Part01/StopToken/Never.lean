import CppStd.Threads.Part01.StopToken.Classes

/-!
# [stoptoken.never] Class `never_stop_token`

`never_stop_token` models `unstoppable_token`: it provides the stop token
interface together with static information that a stop is never possible
nor requested.
-/

namespace CppStd.Threads.Part01

/-- `never_stop_token` has no state; `operator==` is defaulted, so all its
objects compare equal. -/
abbrev NeverStopToken := PUnit

/-- [stoptoken.never]/1: the exposition-only `callback-type` of
`never_stop_token`, whose constructor `callback-type(never_stop_token, auto&&)`
is `noexcept` and does nothing. -/
inductive NeverStopCallback where
  | mk
  deriving Repr, DecidableEq, Inhabited

/-- The constructor of `never_stop_token::callback-type`: it has no effects. -/
def NeverStopCallback.ctor (_ : NeverStopToken) (_ : α) : NeverStopCallback := .mk

/-- [stoptoken.never]/1: `stop_requested()` and `stop_possible()` are static
`constexpr` member functions returning `false`; `callback_type<CB>` is
`exposid{callback-type}`. -/
instance : StoppableToken NeverStopToken CB where
  associated := fun _ => none
  stopRequested := fun _ _ => false
  stopPossible := fun _ _ => false
  copy := id
  beq := fun _ _ => true
  callbackType := fun _ => NeverStopCallback

/-- [stoptoken.never]/1: `never_stop_token` models `stoppable_token`. -/
theorem neverStopToken_models : ModelsStoppableToken NeverStopToken CB where
  afterNotPossible := by intro _ _ _ _ _; exact ⟨rfl, rfl⟩
  afterRequested := by intro _ _ _ h; exact absurd h (by simp [StoppableToken.req])
  disengaged_false := by intro _ _ _; exact ⟨rfl, rfl⟩
  eq_iff := by intro _ _ _; exact ⟨fun _ => rfl, fun _ => rfl⟩
  copy_associated := fun _ => rfl

/-- [stoptoken.never]/1: `never_stop_token` models `unstoppable_token`:
`tok.stop_possible()` is a compile-time `false`. -/
theorem neverStopToken_unstoppable : ModelsUnstoppableToken NeverStopToken CB := by
  intro _ _; rfl

/-- [stoptoken.concepts]/4: the syntax of `unstoppable_token` is satisfied by
`never_stop_token`: `bool_constant<!tok.stop_possible()>::value` holds. -/
def neverStopToken_syntax (tt : TypeTraits)
    (hc : tt.copyable (CppType.class_ ⟨0⟩) = true) (he : tt.equalityComparable (CppType.class_ ⟨0⟩) = true) :
    UnstoppableTokenSyntax NeverStopToken tt where
  callbackTypeExists := true
  pollsNoexcept := True
  copyNoexcept := (True : Prop)
  copyable := hc
  equalityComparable := he
  neverStopPossible := (True : Prop)

/-- [stoptoken.concepts]/3: a stoppable callback registration on a
`never_stop_token`: since `stop_possible()` is `false`, no callback
invocation is registered. -/
def neverStopToken_registration : CallbackRegistration NeverStopToken CB where
  register := fun σ _ _ => (.notPossible, σ)
  notPossible := by intro σ _ _ _; rfl
  added := by intro _ _ _ _ hp; exact absurd hp (by simp [StoppableToken.assoc])
  immediate := by intro _ _ _ h; exact absurd h (by simp [StoppableToken.poss])

end CppStd.Threads.Part01
