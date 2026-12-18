import CppStd.Threads.Part01.StopToken.Never

/-!
# [stoptoken.inplace], [stopsource.inplace], [stopcallback.inplace]:
# `inplace_stop_token`, `inplace_stop_source`, `inplace_stop_callback`

An `inplace_stop_source` object *is* its stop state ([stoptoken.inplace]/1,
[stopsource.inplace.cons]/1); an `inplace_stop_token` refers to it by the
address of the source object. The memory holding inplace sources is
`SourceMem CB`, a function from addresses to sources.
-/

namespace CppStd.Threads.Part01

/-- [stopsource.inplace.general]/1: `inplace_stop_source` models
`exposconcept{stoppable-source}`; its stop state lives inside the object, which
is its sole owner ([thread.stoptoken.intro]/6). -/
abbrev InplaceStopSource (CB : Type) := StopState CB

/-- Memory holding `inplace_stop_source` objects, addressed by `Nat`. -/
abbrev SourceMem (CB : Type) := Nat → InplaceStopSource CB

/-- [stoptoken.inplace.general]/1: `inplace_stop_token` models
`stoppable_token`; its `exposid{stop-source}` member is a pointer to its
associated `inplace_stop_source` object, if any. -/
structure InplaceStopToken (CB : Type) where
  /-- `exposid{stop-source}`: `nullptr` (default) or the address of the
  associated source. -/
  stopSource : Option Nat
  deriving Repr, Inhabited

/-- [stopsource.inplace.cons]/1-2: `constexpr inplace_stop_source() noexcept`
initializes a new stop state inside `*this`; `stop_requested()` is `false`. -/
def InplaceStopSource.mk (CB : Type) : InplaceStopSource CB := ⟨false, [], 1⟩

theorem InplaceStopSource.mk_requested (CB : Type) : (InplaceStopSource.mk CB).requested = false := rfl

/-- [stoptoken.inplace.mem]/2: `stop_requested()` is equivalent to
`return exposid{stop-source} != nullptr && exposid{stop-source}->stop_requested();`. -/
def InplaceStopToken.stopRequested (m : SourceMem CB) (t : InplaceStopToken CB) : Bool :=
  t.stopSource.any (fun p => (m p).requested)

/-- [stoptoken.inplace.mem]/3: `stop_possible()` returns
`exposid{stop-source} != nullptr`. -/
def InplaceStopToken.stopPossible (t : InplaceStopToken CB) : Bool := t.stopSource.isSome

/-- [stoptoken.inplace.mem]/1: `void swap(inplace_stop_token& rhs) noexcept`
exchanges the values of `exposid{stop-source}` and `rhs.exposid{stop-source}`. -/
def InplaceStopToken.swap (t u : InplaceStopToken CB) : InplaceStopToken CB × InplaceStopToken CB := (u, t)

theorem InplaceStopToken.swap_swap (t u : InplaceStopToken CB) :
    InplaceStopToken.swap (InplaceStopToken.swap t u).1 (InplaceStopToken.swap t u).2 = (t, u) := rfl

/-- [stopcallback.inplace.general]/1: the abstract state of an
`inplace_stop_callback<CallbackFn>` object: `exposid{callback-fn}`, the token it
was constructed from, and whether an invocation is registered. -/
structure InplaceStopCallback (CB : Type) where
  /-- `exposid{callback-fn}`. -/
  callbackFn : Option CB
  /-- The token `st` passed to the constructor. -/
  st : InplaceStopToken CB
  /-- Whether an invocation is registered with the token's stop state. -/
  registered : Bool
  deriving Inhabited

/-- [stoptoken.inplace.general]/1, [stoptoken.inplace.mem]/1-3: the synopsis of
`inplace_stop_token` as a `stoppable_token` interface over the memory
`m` holding inplace sources. `operator==` is defaulted. -/
@[instance_reducible]
def InplaceStopToken.stoppable (m : SourceMem CB) : StoppableToken (InplaceStopToken CB) CB where
  associated := fun t => t.stopSource
  stopRequested := fun _ => InplaceStopToken.stopRequested m
  stopPossible := fun _ => InplaceStopToken.stopPossible
  copy := id
  beq := fun t u => t.stopSource == u.stopSource
  callbackType := fun CB' => InplaceStopCallback CB'

/-- [stopsource.inplace.mem]/1: `constexpr inplace_stop_token get_token() const noexcept`
returns a new associated `inplace_stop_token` object whose `exposid{stop-source}`
member is equal to `this`. -/
def InplaceStopSource.getToken (CB : Type) (this : Nat) : InplaceStopToken CB := ⟨some this⟩

theorem InplaceStopSource.getToken_spec (CB : Type) (this : Nat) :
    (InplaceStopSource.getToken CB this).stopSource = some this := rfl

/-- [stopsource.inplace.mem]/2: `stop_requested()` returns `true` if the stop
state inside `*this` has received a stop request; otherwise `false`. -/
def InplaceStopSource.stopRequested (s : InplaceStopSource CB) : Bool := s.requested

/-- [stopsource.inplace.general]/1: `static constexpr bool stop_possible() noexcept`
returns `true`. -/
def InplaceStopSource.stopPossible (_CB : Type) : Bool := true

/-- [stopsource.inplace.mem]/3: `bool request_stop() noexcept` executes a stop
request operation ([stoptoken.concepts]/12) on the stop state inside
`*this`: it atomically determines whether a stop request was made and, if
not, makes one, returning the callbacks to execute. -/
def InplaceStopSource.requestStop (s : InplaceStopSource CB) : Bool × InplaceStopSource CB × List CB :=
  if s.requested then (false, s, [])
  else (true, ⟨true, s.callbacks, s.owners⟩, s.callbacks)

/-- [stopsource.inplace.mem]/3: `request_stop()` returns `true` iff a stop
request had not been made before. -/
theorem InplaceStopSource.requestStop_bool (s : InplaceStopSource CB) :
    (InplaceStopSource.requestStop s).1 = !s.requested := by
  simp only [InplaceStopSource.requestStop]
  cases h : s.requested <;> simp

/-- [stopsource.inplace.mem]/3 Ensures: `stop_requested()` is `true` after
`request_stop()`. -/
theorem InplaceStopSource.requestStop_ensures (s : InplaceStopSource CB) :
    ((InplaceStopSource.requestStop s).2.1).requested = true := by
  simp only [InplaceStopSource.requestStop]
  cases h : s.requested
  · rfl
  · exact h

/-- [stoptoken.intro]/3: a subsequent stop request has no effect. -/
theorem InplaceStopSource.requestStop_second (s : InplaceStopSource CB) :
    (InplaceStopSource.requestStop (InplaceStopSource.requestStop s).2.1).1 = false := by
  rw [InplaceStopSource.requestStop_bool, InplaceStopSource.requestStop_ensures]
  rfl

/-- [stoptoken.intro]/3: a subsequent stop request leaves the stop state
unchanged. -/
theorem InplaceStopSource.requestStop_second_state (s : InplaceStopSource CB) :
    (InplaceStopSource.requestStop (InplaceStopSource.requestStop s).2.1).2.1 =
      (InplaceStopSource.requestStop s).2.1 := by
  rw [InplaceStopSource.requestStop, InplaceStopSource.requestStop_ensures]
  rfl

/-- [stoptoken.inplace.mem]/2 note: the behavior of `stop_requested` is
undefined unless the call strongly happens before the start of the destructor
of the associated `inplace_stop_source` object ([basic.life]). -/
def InplaceStopToken.stopRequested_behavior (stronglyHappensBeforeDestructor : Bool) : BehaviorClass :=
  if stronglyHappensBeforeDestructor then .defined else .undefined

/-- [stoptoken.inplace.mem]/3 note: the behavior of `stop_possible` is
implementation-defined unless the call strongly happens before the end of the
storage duration of the associated `inplace_stop_source` object
([basic.stc.general]). -/
def InplaceStopToken.stopPossible_behavior (stronglyHappensBeforeEndOfStorage : Bool) : BehaviorClass :=
  if stronglyHappensBeforeEndOfStorage then .defined else .implementationDefined

/-- [stopcallback.inplace.general]/2: Mandates: `CallbackFn` satisfies both
`invocable` and `destructible`. -/
def InplaceStopCallback.mandates (tt : TypeTraits) (cb : CppType) : Requirement :=
  ⟨tt.invocable cb = true ∧ tt.destructible cb = true, Conformance.illFormed⟩

/-- [stopcallback.inplace.cons]/1: Constraints: `constructible_from<CallbackFn, Initializer>`
is satisfied. -/
def InplaceStopCallback.constraints (tt : TypeTraits) (cb init : CppType) : Requirement :=
  ⟨tt.isConstructible cb [init] = true, Conformance.illFormed⟩

/-- [stopcallback.inplace.cons]/2: Effects: initializes `exposid{callback-fn}`
with `std::forward<Initializer>(init)` and executes a stoppable callback
registration ([stoptoken.concepts]/3) on the token's stop state `s` (inside
the source object). -/
def InplaceStopCallback.ctor (s : InplaceStopSource CB) (st : InplaceStopToken CB) (cb : CB)
    (m : SourceMem CB) : InplaceStopCallback CB × InplaceStopSource CB :=
  if st.stopSource.isSome = false then (⟨some cb, st, false⟩, s)
  else match st.stopSource with
    | none => (⟨some cb, st, false⟩, s)
    | some p =>
      if (m p).requested then (⟨some cb, st, false⟩, s)
      else (⟨some cb, st, true⟩, ⟨s.requested, s.callbacks ++ [cb], s.owners⟩)

/-- [stopcallback.inplace.cons]/3: the destructor executes a stoppable callback
deregistration ([stoptoken.concepts]/3). -/
def InplaceStopCallback.dtor [DecidableEq CB] (s : InplaceStopSource CB) (scb : InplaceStopCallback CB) :
    InplaceStopSource CB :=
  match scb.registered, scb.callbackFn with
  | true, some cb => ⟨s.requested, s.callbacks.filter (fun c => decide (c ≠ cb)), s.owners⟩
  | _, _ => s

/-- [stoptoken.concepts]/3: if the constructor did not register, the destructor
has no effect on the stop state. -/
theorem InplaceStopCallback.dtor_unregistered [DecidableEq CB] (s : InplaceStopSource CB)
    (scb : InplaceStopCallback CB) (h : scb.registered = false) : InplaceStopCallback.dtor s scb = s := by
  simp [InplaceStopCallback.dtor, h]

/-- [stoptoken.concepts]/3: if `t.stop_possible()` is `false` nothing is registered. -/
theorem InplaceStopCallback.ctor_notPossible (s : InplaceStopSource CB) (st : InplaceStopToken CB) (cb : CB)
    (m : SourceMem CB) (h : st.stopSource = none) :
    InplaceStopCallback.ctor s st cb m = (⟨some cb, st, false⟩, s) := by
  simp only [InplaceStopCallback.ctor, h]
  rfl

/-- [stoptoken.concepts]/3: if `t.stop_requested()` is `false` at the time of
registration, the invocation is added to the stop state's list of callbacks. -/
theorem InplaceStopCallback.ctor_registered (s : InplaceStopSource CB) (st : InplaceStopToken CB) (cb : CB)
    (m : SourceMem CB) (p : Nat) (hp : st.stopSource = some p) (hr : (m p).requested = false) :
    InplaceStopCallback.ctor s st cb m =
      (⟨some cb, st, true⟩, ⟨s.requested, s.callbacks ++ [cb], s.owners⟩) := by
  simp [InplaceStopCallback.ctor, hp, hr]

/-- [stoptoken.concepts]/3: if a stop request had already been made, the callback
is invoked immediately and not registered. -/
theorem InplaceStopCallback.ctor_immediate (s : InplaceStopSource CB) (st : InplaceStopToken CB) (cb : CB)
    (m : SourceMem CB) (p : Nat) (hp : st.stopSource = some p) (hr : (m p).requested = true) :
    InplaceStopCallback.ctor s st cb m = (⟨some cb, st, false⟩, s) := by
  simp [InplaceStopCallback.ctor, hp, hr]

end CppStd.Threads.Part01
