import CppStd.Threads.Part01.StopToken.Inplace

/-!
# [thread.stoptoken] Stop tokens: introduction and header synopsis
-/

namespace CppStd.Threads.Part01

/-! ## [thread.stoptoken.intro] Introduction -/

/-- [thread.stoptoken.intro]/1: a *stop request* is an asynchronous request
that an operation stop execution in a timely manner, made on a stop state. -/
structure StopRequest (CB : Type) where
  /-- The stop state on which the request is made. -/
  target : Nat
  deriving Repr, DecidableEq, Inhabited

/-- [thread.stoptoken.intro]/1, /3: making a stop request is the stop request
operation of [stoptoken.concepts]/12 on the target stop state. -/
def StopRequest.make (r : StopRequest CB) (σ : Store CB) : Bool × Store CB × List CB :=
  stopRequestOp σ r.target

/-- [thread.stoptoken.intro]/2: two objects modeling `stoppable-source`,
`stoppable_token` or `stoppable-callback-for` are *associated* if they refer
to the same stop state. -/
def Associated (T CB : Type) [StoppableToken T CB] (t u : T) : Prop := StoppableToken.SameStopState CB t u

/-- [thread.stoptoken.intro]/3: an object of a type modeling `stoppable_token`
can be passed to an operation that actively polls the token or registers a
callback. -/
inductive TokenUsage where
  /-- Actively poll the token to check whether there has been a stop request. -/
  | poll
  /-- Register a callback that will be called in the event that a stop request
  is made. -/
  | registerCallback
  deriving Repr, DecidableEq, Inhabited

/-- [thread.stoptoken.intro]/3: a stop request made via an object whose type
models `stoppable-source` is visible to all associated `stoppable_token`
objects. -/
theorem StopRequest.visible (σ : Store CB) (s : StopSource CB) (t : StopToken CB) (p : Nat)
    (hs : s.stopState = some p) (ht : t.stopState = some p) :
    StopToken.stopRequested (StopSource.requestStop σ s).2.1 t = true := by
  rw [StopSource.requestStop, hs, StopToken.stopRequested, ht]
  exact stopRequestOp_requested σ p

/-- [thread.stoptoken.intro]/3: a subsequent stop request has no effect. -/
theorem StopRequest.cannotBeWithdrawn (r : StopRequest CB) (σ : Store CB) (h : (σ.states r.target).requested = false) :
    (StopRequest.make r (StopRequest.make r σ).2.1).1 = false := by
  simp only [StopRequest.make]
  rw [stopRequestOp_made σ r.target h]
  exact stopRequestOp_bool _ _ |>.trans (by rw [Store.modify_self]; rfl)

/-- [thread.stoptoken.intro]/4: callbacks registered via an object whose type
models `stoppable-callback-for` are called when a stop request is first made:
the registered invocations are executed synchronously, and `terminate` is
invoked iff one of them exits via an exception. -/
theorem StopRequest.callbacksCalled [StoppableToken T CB] [StoppableSource S T CB]
    (m : ModelsStoppableSource S T CB) (σ : Store CB) (s : S) (p : Nat)
    (hs : StoppableSource.sassoc T CB s = some p) (hr : (σ.states p).requested = false)
    (run : CB → Option Exception) :
    terminateInvoked run (StoppableSource.reqStop T CB σ s).2.2 ↔
      ∃ cb ∈ (σ.states p).callbacks, run cb ≠ none :=
  m.callbacks_executed σ s p hs hr run

/-- [thread.stoptoken.intro]/5: `stop_source` and `stop_token` implement shared
ownership of a stop state: the last remaining owner automatically releases
the resources associated with the stop state. -/
theorem StopRequest.lastOwnerReleases (σ : Store CB) (s : StopSource CB) (p : Nat) (h : s.stopState = some p)
    (ho : (σ.states p).owners = 1) :
    StopSource.destroy σ s = σ.modify p (fun st => ⟨st.requested, [], 0⟩) :=
  StopSource.destroy_lastOwner σ s p h ho

/-- [thread.stoptoken.intro]/6: an `inplace_stop_source` is the sole owner of
its stop state; registering a callback through an `inplace_stop_token` does not
create ownership: the owners count of the stop state is unchanged. -/
theorem StopRequest.inplaceSoleOwner [DecidableEq CB] (s : InplaceStopSource CB) (st : InplaceStopToken CB)
    (cb : CB) (m : SourceMem CB) (p : Nat) (hp : st.stopSource = some p) (hr : (m p).requested = false) :
    (InplaceStopCallback.ctor s st cb m).2.owners = s.owners := by
  rw [InplaceStopCallback.ctor_registered s st cb m p hp hr]

/-! ## [thread.stoptoken.syn] Header `<stop_token>` synopsis -/

/-- Kind of entity declared in the header synopsis. -/
inductive SynopsisKind where
  /-- A concept; `true` if exposition-only. -/
  | concept (expositionOnly : Bool)
  | class_
  | struct_
  /-- An `inline constexpr` variable. -/
  | variable
  | classTemplate
  /-- An alias template. -/
  | alias
  deriving Repr, DecidableEq, Inhabited

/-- One declaration of a header synopsis. -/
structure SynopsisEntry where
  kind : SynopsisKind
  name : String
  /-- Subclause that specifies it. -/
  label : String
  deriving Repr, DecidableEq, Inhabited

/-- [thread.stoptoken.syn]: the declarations of header `<stop_token>`. -/
def stopTokenSynopsis : List SynopsisEntry :=
  [⟨.concept true, "stoppable-callback-for", "stoptoken.concepts"⟩,
   ⟨.concept false, "stoppable_token", "stoptoken.concepts"⟩,
   ⟨.concept false, "unstoppable_token", "stoptoken.concepts"⟩,
   ⟨.concept true, "stoppable-source", "stoptoken.concepts"⟩,
   ⟨.class_, "stop_token", "stoptoken"⟩,
   ⟨.class_, "stop_source", "stopsource"⟩,
   ⟨.struct_, "nostopstate_t", "thread.stoptoken.syn"⟩,
   ⟨.variable, "nostopstate", "thread.stoptoken.syn"⟩,
   ⟨.classTemplate, "stop_callback", "stopcallback"⟩,
   ⟨.class_, "never_stop_token", "stoptoken.never"⟩,
   ⟨.class_, "inplace_stop_token", "stoptoken.inplace"⟩,
   ⟨.class_, "inplace_stop_source", "stopsource.inplace"⟩,
   ⟨.classTemplate, "inplace_stop_callback", "stopcallback.inplace"⟩,
   ⟨.alias, "stop_callback_for_t", "thread.stoptoken.syn"⟩]

#guard stopTokenSynopsis.length == 14
#guard stopTokenSynopsis.map SynopsisEntry.name == ["stoppable-callback-for", "stoppable_token",
  "unstoppable_token", "stoppable-source", "stop_token", "stop_source", "nostopstate_t", "nostopstate",
  "stop_callback", "never_stop_token", "inplace_stop_token", "inplace_stop_source",
  "inplace_stop_callback", "stop_callback_for_t"]

/-- [thread.stoptoken.syn]: `struct nostopstate_t { explicit nostopstate_t() = default; }`
has no state; `nostopstate` is its `inline constexpr` instance. -/
abbrev NostopstateT := PUnit

/-- [thread.stoptoken.syn]: `inline constexpr nostopstate_t nostopstate{};` -/
def nostopstate : NostopstateT := PUnit.unit

/-- [thread.stoptoken.syn]: `stop_callback_for_t<T, CallbackFn>` is
`T::template callback_type<CallbackFn>`. -/
def stop_callback_for_t (T CB : Type) [StoppableToken T CB] (CB' : Type) : Type :=
  StoppableToken.cbType T CB CB'

example : stop_callback_for_t (StopToken Nat) Nat Nat = StopCallback Nat := rfl
example : stop_callback_for_t NeverStopToken Nat Nat = NeverStopCallback := rfl

/-- [stopsource.general]/1: `explicit stop_source(nostopstate_t) noexcept {}`
constructs a disengaged `stop_source`: `stop_possible()` and `stop_requested()`
are `false` and `get_token()` returns a disengaged token. -/
def StopSource.nostopstate (CB : Type) : StopSource CB := ⟨none⟩

theorem StopSource.nostopstate_disengaged (σ : Store CB) :
    StoppableSource.sPossible (StopToken CB) CB σ (StopSource.nostopstate CB) = false ∧
      StoppableSource.sRequested (StopToken CB) CB σ (StopSource.nostopstate CB) = false := by
  rw [StoppableSource.sPossible_stopSource, StoppableSource.sRequested_stopSource]
  exact ⟨rfl, rfl⟩

theorem StopSource.nostopstate_getToken (σ : Store CB) :
    (StopSource.getToken σ (StopSource.nostopstate CB)).stopState = none := by
  rw [StopSource.getToken_spec]
  rfl

end CppStd.Threads.Part01
