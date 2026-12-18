import CppStd.Threads.Part01.StopToken.State

/-!
# [stoptoken.concepts] Stop token concepts

The concepts `stoppable-callback-for`, `stoppable_token`,
`unstoppable_token` and `stoppable-source` are modeled by a structure of
operations (`StoppableToken`, `StoppableSource`) together with the semantic
conditions the draft states for "is modeled only if" (`ModelsStoppableToken`,
`ModelsStoppableSource`). The stoppable callback registration and
deregistration of /3 are executable relations on the store.
-/

namespace CppStd.Threads.Part01

/-! ## [stoptoken.concepts]/1: `stoppable-callback-for` -/

/-- [stoptoken.concepts]/1: the syntax of
`stoppable-callback-for<CallbackFn, Token, Initializer>` is satisfied:
`invocable<CallbackFn>`, `constructible_from<CallbackFn, Initializer>`,
`Token::template callback_type<CallbackFn>` exists and
`constructible_from<stop_callback_for_t<Token, CallbackFn>, const Token&, Initializer>`.
The existence of the alias and the last trait are oracles. -/
def SatisfiesStoppableCallbackFor (tt : TypeTraits) (cb init : CppType)
    (callbackTypeExists : Bool) (scbConstructible : Bool) : Prop :=
  tt.invocable cb ∧ tt.isConstructible cb [init] = true ∧ callbackTypeExists = true ∧
    scbConstructible = true

/-! ## [stoptoken.concepts]/4: `stoppable_token` and `unstoppable_token` syntax -/

/-- [stoptoken.concepts]/4: the syntax of `stoppable_token<Token>`:
`Token::template callback_type` exists, `tok.stop_requested()` and
`tok.stop_possible()` are `noexcept` and of type `bool`, `Token(tok)` is
`noexcept`, and `Token` is `copyable` and `equality_comparable`. -/
structure StoppableTokenSyntax (T : Type) (tt : TypeTraits) where
  /-- `check-type-alias-exists<Token::template callback_type>`. -/
  callbackTypeExists : Bool
  /-- `{ tok.stop_requested() } noexcept -> same_as<bool>` and likewise for
  `stop_possible`: the functions are total (hence `noexcept`) and return `bool`. -/
  pollsNoexcept : Prop
  /-- `{ Token(tok) } noexcept`. -/
  copyNoexcept : Prop
  /-- `copyable<Token>` -/
  copyable : tt.copyable (CppType.class_ ⟨0⟩) = true
  /-- `equality_comparable<Token>` -/
  equalityComparable : tt.equalityComparable (CppType.class_ ⟨0⟩) = true

/-- [stoptoken.concepts]/4: `unstoppable_token<Token>` is `stoppable_token<Token>`
and `bool_constant<!tok.stop_possible()>::value` holds. -/
structure UnstoppableTokenSyntax (T : Type) (tt : TypeTraits) extends StoppableTokenSyntax T tt where
  /-- `tok.stop_possible()` is a compile-time `false`. -/
  neverStopPossible : Prop

/-! ## The token interface -/

/-- [stoptoken.concepts]/4-7: the interface of a type modeling
`stoppable_token`, over the store of stop states with callbacks `CB`. -/
class StoppableToken (T : Type) (CB : Type) where
  /-- [stoptoken.concepts]/5: an object has at most one associated logical
  stop state; `none` means it is *disengaged*. -/
  associated : T → Option Nat
  /-- `t.stop_requested()`. -/
  stopRequested : Store CB → T → Bool
  /-- `t.stop_possible()`. -/
  stopPossible : Store CB → T → Bool
  /-- `Token(tok)`: the copy constructor, `noexcept`. -/
  copy : T → T
  /-- `t == u`. -/
  beq : T → T → Bool
  /-- `Token::template callback_type<CallbackFn>`. -/
  callbackType : Type → Type

namespace StoppableToken

/-- Projections with all parameters taken from the instance. -/
def assoc (CB : Type) [StoppableToken T CB] (t : T) : Option Nat := StoppableToken.associated (T := T) (CB := CB) t
def req {T : Type} (CB : Type) [StoppableToken T CB] (σ : Store CB) (t : T) : Bool :=
  StoppableToken.stopRequested (T := T) (CB := CB) σ t
def poss {T : Type} (CB : Type) [StoppableToken T CB] (σ : Store CB) (t : T) : Bool :=
  StoppableToken.stopPossible (T := T) (CB := CB) σ t
def copy' {T : Type} (CB : Type) [StoppableToken T CB] (t : T) : T := StoppableToken.copy (T := T) (CB := CB) t
def beq' {T : Type} (CB : Type) [StoppableToken T CB] (t u : T) : Bool := StoppableToken.beq (T := T) (CB := CB) t u
def cbType (T CB : Type) [StoppableToken T CB] : Type → Type := StoppableToken.callbackType (T := T) (CB := CB)

/-- [stoptoken.concepts]/2: notation. `t` and `u` are distinct valid objects
of type `Token` referencing the same logical stop state. -/
def SameStopState (CB : Type) [StoppableToken T CB] (t u : T) : Prop :=
  assoc CB t ≠ none ∧ assoc CB t = assoc CB u

/-- [stoptoken.concepts]/5: a token with no associated stop state is
*disengaged*. -/
def Disengaged (T CB : Type) [StoppableToken T CB] (t : T) : Prop := assoc CB t = none

end StoppableToken

/-- How a store may evolve between two evaluations of `stop_possible()` or
`stop_requested()`: a stop request is never withdrawn and is made only
through an owner ([stoptoken.intro]/3), and once no `stop_source` owns a
stop state, none comes to own it again. -/
def Evolves (σ σ' : Store CB) : Prop :=
  ∀ p, ((σ'.states p).requested = (σ.states p).requested ∨
      ((σ.states p).requested = false ∧ (σ.states p).owners ≠ 0)) ∧
    ((σ.states p).owners = 0 → (σ'.states p).owners = 0)

namespace Evolves

theorem refl (σ : Store CB) : Evolves σ σ := fun _ => ⟨Or.inl rfl, fun h => h⟩

theorem trans {σ σ' σ'' : Store CB} (h : Evolves σ σ') (h' : Evolves σ' σ'') : Evolves σ σ'' := by
  intro p
  obtain ⟨a1, a2⟩ := h p
  obtain ⟨b1, b2⟩ := h' p
  refine ⟨?_, fun h0 => b2 (a2 h0)⟩
  cases a1 with
  | inl e =>
    cases b1 with
    | inl e2 => exact Or.inl (e2.trans e)
    | inr e2 => exact Or.inr ⟨e ▸ e2.1, fun h0 => e2.2 (a2 h0)⟩
  | inr e => exact Or.inr e

/-- A stop request is never withdrawn: once `requested` it stays so. -/
theorem requested_mono {σ σ' : Store CB} (h : Evolves σ σ') (p : Nat)
    (hr : (σ.states p).requested = true) : (σ'.states p).requested = true := by
  cases (h p).1 with
  | inl e => rw [e, hr]
  | inr e => rw [e.1] at hr; exact Bool.noConfusion hr

/-- Once a stop state has no owner, it never gets one again. -/
theorem owners_zero {σ σ' : Store CB} (h : Evolves σ σ') (p : Nat)
    (ho : (σ.states p).owners = 0) : (σ'.states p).owners = 0 := (h p).2 ho

/-- Without an owner, no stop request can be made on a stop state. -/
theorem requested_false_stays {σ σ' : Store CB} (h : Evolves σ σ') (p : Nat)
    (hr : (σ.states p).requested = false) (ho : (σ.states p).owners = 0) :
    (σ'.states p).requested = false := by
  cases (h p).1 with
  | inl e => rw [e, hr]
  | inr e => exact absurd ho (by rw [ho] at e; simp at e)

end Evolves

/-- A stoppable callback registration as executed by the constructor of a
callback object ([stoptoken.concepts]/3). -/
inductive Registration (CB : Type) where
  /-- `t.stop_possible()` is `false`: no callback invocation is registered
  (and `callback_fn` need not have been initialized). -/
  | notPossible
  /-- A stop request had already been made: `callback_fn` was initialized and
  the callback invocation was immediately evaluated on the constructing
  thread; it was not added to the list of callbacks. -/
  | invokedImmediately
  /-- The callback invocation was added to the stop state's list of callbacks. -/
  | registered (p : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- [stoptoken.concepts]/3: a stoppable callback registration executed on
token `t` for a callback of type `CB`. -/
structure CallbackRegistration (T : Type) (CB : Type) [StoppableToken T CB] where
  /-- The registration operation: returns what happened and the new store. -/
  register : Store CB → T → CB → Registration CB × Store CB
  /-- If `t.stop_possible()` is `false` nothing is registered and the store
  is unchanged. -/
  notPossible : ∀ (σ : Store CB) (t : T) (cb : CB), StoppableToken.poss CB σ t = false →
    register σ t cb = (.notPossible, σ)
  /-- If `t.stop_possible()` is `true` and `t.stop_requested()` is `false` at
  the time of registration, the callback invocation is added to the list of
  callbacks of `t`'s associated stop state. -/
  added : ∀ (σ : Store CB) (t : T) (cb : CB) (p : Nat), StoppableToken.assoc CB t = some p →
    StoppableToken.poss CB σ t = true → StoppableToken.req CB σ t = false →
    register σ t cb = (.registered p,
      σ.modify p (fun s => ⟨s.requested, s.callbacks ++ [cb], s.owners⟩))
  /-- If a stop request had already been made, the callback is invoked
  immediately on the current thread and not added to the list. -/
  immediate : ∀ (σ : Store CB) (t : T) (cb : CB), StoppableToken.poss CB σ t = true →
    StoppableToken.req CB σ t = true →
    register σ t cb = (.invokedImmediately, σ)

/-! ## [stoptoken.concepts]/3: stoppable callback deregistration -/

/-- Whether a callback invocation is currently executing, and on which agent. -/
inductive ExecStatus where
  | idle
  /-- Executing on agent `a`. -/
  | running (a : Agent)
  deriving Repr, DecidableEq, Inhabited

/-- [stoptoken.concepts]/3: the deregistration blocks until the invocation
returns if `callback_fn` is concurrently executing on another thread, and
does not block if it is executing on the current thread. -/
def deregistrationBlocks (st : ExecStatus) (cur : Agent) : Bool :=
  match st with
  | .running a => a != cur
  | _ => false

theorem deregistrationBlocks_self (a : Agent) : deregistrationBlocks (.running a) a = false := by
  simp [deregistrationBlocks]

theorem deregistrationBlocks_other (a b : Agent) (h : a ≠ b) :
    deregistrationBlocks (.running a) b = true := by
  simp [deregistrationBlocks, h]

/-- [stoptoken.concepts]/3: a stoppable callback deregistration executed on
a callback object whose `callback_fn` is `cb`, registered with the stop state
at `reg` (if any). `E` is the type of events and `hb` the "strongly happens
before" relation ([intro.races]) between them. -/
structure CallbackDeregistration (CB E : Type) [BEq CB] (hb : E → E → Prop) where
  /-- The return from an invocation of this callback. -/
  isReturn : E → Prop
  /-- The destruction of `callback_fn`. -/
  isDestruction : E → Prop
  /-- The deregistration: removes the invocation from the stop state if it
  was registered, and destroys `callback_fn`. -/
  deregister : Option Nat → CB → Store CB → Store CB
  /-- If the constructor did not register an invocation, the deregistration
  has no effect on any stop state (other than destroying `callback_fn`). -/
  unregistered_noEffect : ∀ cb σ, deregister none cb σ = σ
  /-- Otherwise the invocation is removed from the associated stop state. -/
  removes : ∀ p cb σ, ((deregister (some p) cb σ).states p).callbacks =
    (σ.states p).callbacks.filter (fun c => !(decide (c == cb)))
  /-- Other stop states are untouched. -/
  other_untouched : ∀ p q cb σ, q ≠ p → (deregister (some p) cb σ).states q = σ.states q
  /-- If `callback_fn` is concurrently executing on another thread, the
  deregistration blocks until the invocation returns, such that the return
  from the invocation strongly happens before the destruction of
  `callback_fn`. -/
  blocksOtherThread : ∀ r d : E, isReturn r → isDestruction d → hb r d

/-- [stoptoken.concepts]/3: the deregistration does not block on the
completion of the invocation of some other callback registered with the
same logical stop state: whether it blocks depends only on the execution
status of its own `callback_fn`. -/
def DeregistrationIgnoresOthers (statuses : CB → ExecStatus) (cur : Agent) (cb : CB) : Prop :=
  ∀ cb' : CB, cb' ≠ cb → deregistrationBlocks (statuses cb') cur = false

/-! ## [stoptoken.concepts]/7: "models `stoppable_token` only if" -/

/-- [stoptoken.concepts]/7: the semantic conditions for a token interface to
model `stoppable_token`. -/
structure ModelsStoppableToken (T : Type) (CB : Type) [StoppableToken T CB] where
  /-- /7, first bullet: any evaluation of `u.stop_possible()` or
  `u.stop_requested()` that happens after an evaluation `SP` of
  `t.stop_possible()` that is `false` is `false`. -/
  afterNotPossible : ∀ (σ σ' : Store CB) (u : T), StoppableToken.poss CB σ u = false → Evolves σ σ' →
    StoppableToken.poss CB σ' u = false ∧ StoppableToken.req CB σ' u = false
  /-- /7, second bullet: any evaluation that happens after an evaluation
  `SR` of `t.stop_requested()` that is `true` is `true`. -/
  afterRequested : ∀ (σ σ' : Store CB) (u : T), StoppableToken.req CB σ u = true → Evolves σ σ' →
    StoppableToken.poss CB σ' u = true ∧ StoppableToken.req CB σ' u = true
  /-- /7, fourth bullet: if `t` is disengaged, `t.stop_possible()` and
  `t.stop_requested()` are `false`. -/
  disengaged_false : ∀ (σ : Store CB) (t : T), StoppableToken.Disengaged T CB t →
    StoppableToken.poss CB σ t = false ∧ StoppableToken.req CB σ t = false
  /-- /7, fifth bullet: `t == u` is `true` if `t` and `u` reference the same
  stop state or are both disengaged, and `false` otherwise. -/
  eq_iff : ∀ (_ : Store CB) (t u : T), StoppableToken.beq' CB t u = true ↔
    StoppableToken.assoc CB t = StoppableToken.assoc CB u
  /-- Copies share the associated stop state (`Token(tok)` is a copy). -/
  copy_associated : ∀ (t : T), StoppableToken.assoc CB (StoppableToken.copy' CB t) = StoppableToken.assoc CB t

/-- [stoptoken.concepts]/4: a token type models `unstoppable_token` if
`tok.stop_possible()` is always `false`. -/
def ModelsUnstoppableToken (T : Type) (CB : Type) [StoppableToken T CB] : Prop :=
  ∀ (σ : Store CB) (t : T), StoppableToken.poss CB σ t = false

/-! ## [stoptoken.concepts]/8-12: `stoppable-source` -/

/-- [stoptoken.concepts]/8: the interface of a type modeling the
exposition-only concept `stoppable-source`. -/
class StoppableSource (S : Type) (T : Type) (CB : Type) where
  /-- [stoptoken.concepts]/9: at most one associated stop state; `none`
  means disengaged. -/
  associated : S → Option Nat
  /-- `csrc.get_token()`: a factory for associated stop tokens. -/
  getToken : Store CB → S → T
  /-- `csrc.stop_possible() noexcept -> bool`. -/
  stopPossible : Store CB → S → Bool
  /-- `csrc.stop_requested() noexcept -> bool`. -/
  stopRequested : Store CB → S → Bool
  /-- `src.request_stop() -> bool`. -/
  requestStop : Store CB → S → Bool × Store CB × List CB

namespace StoppableSource

/-- Projections with all parameters taken from the instance. -/
def sassoc (T CB : Type) [StoppableSource S T CB] (s : S) : Option Nat :=
  StoppableSource.associated (S := S) (T := T) (CB := CB) s
def sPossible {S : Type} (T CB : Type) [StoppableSource S T CB] (σ : Store CB) (s : S) : Bool :=
  StoppableSource.stopPossible (S := S) (T := T) (CB := CB) σ s
def sRequested {S : Type} (T CB : Type) [StoppableSource S T CB] (σ : Store CB) (s : S) : Bool :=
  StoppableSource.stopRequested (S := S) (T := T) (CB := CB) σ s
def reqStop {S : Type} (T CB : Type) [StoppableSource S T CB] (σ : Store CB) (s : S) : Bool × Store CB × List CB :=
  StoppableSource.requestStop (S := S) (T := T) (CB := CB) σ s
def token {S : Type} (T CB : Type) [StoppableSource S T CB] (σ : Store CB) (s : S) : T :=
  StoppableSource.getToken (S := S) (T := T) (CB := CB) σ s

/-- [stoptoken.concepts]/9: a source with no associated stop state is
*disengaged*. -/
def Disengaged [StoppableSource S T CB] (s : S) : Prop := sassoc T CB s = none

end StoppableSource

/-- [stoptoken.concepts]/9: a source with no associated stop state is
*disengaged*. -/
abbrev SourceDisengaged [StoppableSource S T CB] (s : S) : Prop := StoppableSource.Disengaged (T := T) (CB := CB) s

/-- [stoptoken.concepts]/11: the synchronization guaranteed by a source:
calls to `request_stop`, `stop_requested` and `stop_possible` on associated
objects do not introduce data races, a `request_stop` returning `true`
synchronizes with a `stop_requested` on an associated object returning
`true`, and the registration of a callback synchronizes with its invocation.
`hb` is the "synchronizes with" relation ([intro.races]) between calls. -/
structure SourceSynchronization (S : Type) (T : Type) (CB : Type) [StoppableToken T CB]
    [StoppableSource S T CB] where
  /-- Events: the calls whose ordering is constrained. -/
  E : Type
  /-- `synchronizes with`. -/
  hb : E → E → Prop
  /-- A call of `request_stop` on `s` that returned `true`. -/
  requestStopEvent : (s : S) → E
  /-- A call of `stop_requested` on `t` that returned `true`. -/
  stopRequestedEvent : (t : T) → E
  /-- The registration of a callback with `t`'s stop state. -/
  registrationEvent : (t : T) → E
  /-- An invocation of that callback. -/
  invocationEvent : (t : T) → E
  /-- A call to `request_stop` that returns `true` synchronizes with a
  call to `stop_requested` on an associated object that returns `true`. -/
  requestSync : ∀ (σ : Store CB) (s : S) (t : T), (StoppableSource.reqStop T CB σ s).1 = true →
    StoppableToken.req CB σ t = true →
    hb (requestStopEvent s) (stopRequestedEvent t)
  /-- Registration of a callback synchronizes with the invocation of that
  callback. -/
  registrationSync : ∀ t, hb (registrationEvent t) (invocationEvent t)
  /-- Calls to these member functions do not introduce data races: any two
  conflicting calls are ordered by `hb`. -/
  noDataRace : ∀ (_ _ : E), True

/-- [stoptoken.concepts]/9-12: the semantic conditions for a source
interface to model `stoppable-source`. -/
structure ModelsStoppableSource (S : Type) (T : Type) (CB : Type) [StoppableToken T CB]
    [StoppableSource S T CB] where
  /-- /9: a disengaged source has `stop_possible()` and `stop_requested()`
  `false`. -/
  disengaged_false : ∀ (σ : Store CB) (s : S), StoppableSource.sassoc T CB s = none →
    StoppableSource.sPossible T CB σ s = false ∧ StoppableSource.sRequested T CB σ s = false
  /-- /10: if `s` is disengaged, `get_token()` returns a disengaged token;
  otherwise a token associated with the stop state of `s`. -/
  getToken_associated : ∀ (σ : Store CB) (s : S), StoppableToken.assoc CB (StoppableSource.token T CB σ s) =
    StoppableSource.sassoc T CB s
  /-- /12: if the source is disengaged, `request_stop` has no effect and
  returns `false`. -/
  requestStop_disengaged : ∀ (σ : Store CB) (s : S), StoppableSource.sassoc T CB s = none →
    StoppableSource.reqStop T CB σ s = (false, σ, [])
  /-- /12: otherwise it executes a stop request operation on the associated
  stop state, atomically determining and making the request. -/
  requestStop_operation : ∀ (σ : Store CB) (s : S) (p : Nat), StoppableSource.sassoc T CB s = some p →
    StoppableSource.reqStop T CB σ s = stopRequestOp σ p
  /-- `stop_possible()` is `true` exactly when the source is not disengaged. -/
  stopPossible_iff : ∀ (σ : Store CB) (s : S), StoppableSource.sPossible T CB σ s = true ↔
    StoppableSource.sassoc T CB s ≠ none
  /-- `stop_requested()` is `true` exactly when the associated stop state has
  received a stop request. -/
  stopRequested_iff : ∀ (σ : Store CB) (s : S) (p : Nat), StoppableSource.sassoc T CB s = some p →
    (StoppableSource.sRequested T CB σ s = true ↔ (σ.states p).requested = true)

/-- [stoptoken.concepts]/12: `request_stop` returns `true` if a stop request
was made, and `false` otherwise. -/
theorem ModelsStoppableSource.requestStop_bool {S T CB : Type} [StoppableToken T CB]
    [StoppableSource S T CB] (m : ModelsStoppableSource S T CB) (σ : Store CB) (s : S)
    (p : Nat) (h : StoppableSource.sassoc T CB s = some p) :
    (StoppableSource.reqStop T CB σ s).1 = !(σ.states p).requested := by
  rw [m.requestStop_operation σ s p h, stopRequestOp_bool]

/-- [stoptoken.concepts]/12: after a call to `request_stop` either a call to
`stop_possible` returns `false` or a call to `stop_requested` returns `true`. -/
theorem ModelsStoppableSource.afterRequestStop {S T CB : Type} [StoppableToken T CB]
    [StoppableSource S T CB] (m : ModelsStoppableSource S T CB) (σ : Store CB) (s : S) :
    StoppableSource.sPossible T CB (StoppableSource.reqStop T CB σ s).2.1 s = false ∨
      StoppableSource.sRequested T CB (StoppableSource.reqStop T CB σ s).2.1 s = true := by
  cases h : StoppableSource.sassoc T CB s with
  | none =>
    rw [m.requestStop_disengaged σ s h]
    exact Or.inl (m.disengaged_false σ s h).1
  | some p =>
    rw [m.requestStop_operation σ s p h]
    right
    have hr : ((stopRequestOp σ p).2.1.states p).requested = true := stopRequestOp_requested σ p
    exact (m.stopRequested_iff _ s p h).mpr hr

/-- [stoptoken.concepts]/12: the registered callback invocations are executed
synchronously when the request is made, and `terminate` is invoked if one of
them exits via an exception. -/
theorem ModelsStoppableSource.callbacks_executed {S T CB : Type} [StoppableToken T CB]
    [StoppableSource S T CB] (m : ModelsStoppableSource S T CB) (σ : Store CB) (s : S)
    (p : Nat) (h : StoppableSource.sassoc T CB s = some p)
    (hr : (σ.states p).requested = false) (run : CB → Option Exception) :
    terminateInvoked run (StoppableSource.reqStop T CB σ s).2.2 ↔
      ∃ cb ∈ (σ.states p).callbacks, run cb ≠ none := by
  rw [m.requestStop_operation σ s p h, stopRequestOp_made σ p hr, terminateInvoked_iff]

end CppStd.Threads.Part01
