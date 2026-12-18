import CppStd.Threads.Part01.StopToken.Concepts

/-!
# [stoptoken], [stopsource], [stopcallback]: the classes `stop_token`,
`stop_source` and `stop_callback`

Their abstract state is a reference (an address in the store of stop
states) and the specifications of each member are executable functions with
their Effects, Returns, Ensures, Throws and Error conditions as theorems.
-/

namespace CppStd.Threads.Part01

/-! ## [stoptoken.general]: class `stop_token` -/

/-- [stoptoken.general]/1-2: `stop_token` holds `exposid{stop-state}`, a
`shared_ptr<unspec>`; it is disengaged when that pointer is empty. -/
structure StopToken (CB : Type) where
  /-- `exposid{stop-state}`: the associated stop state, if any. -/
  stopState : Option Nat
  deriving Inhabited

/-- [stopcallback.general]/1: the abstract state of a `stop_callback<CallbackFn>`
object: the exposition-only `exposid{callback-fn}` member, the stop token
through which the callback was registered and whether an invocation is
currently registered with its stop state. -/
structure StopCallback (CB : Type) where
  /-- `exposid{callback-fn}`: the associated callback function, if
  constructed. -/
  callbackFn : Option CB
  /-- The token `st` the callback object was constructed from; when the
  callback is registered, `*this` holds shared ownership of that stop state. -/
  st : StopToken CB
  /-- Whether an invocation is registered with the stop state of `st`. -/
  registered : Bool
  deriving Inhabited

/-- [stoptoken.mem]/2: `stop_requested()` returns `true` if
`exposid{stop-state}` refers to a stop state that has received a stop
request; otherwise `false`. -/
def StopToken.stopRequested (σ : Store CB) (t : StopToken CB) : Bool :=
  t.stopState.any (fun p => (σ.states p).requested)

/-- [stoptoken.mem]/3: `stop_possible()` returns `false` if `*this` is
disengaged, or a stop request was not made and there are no associated
`stop_source` objects; otherwise `true`. -/
def StopToken.stopPossible (σ : Store CB) (t : StopToken CB) : Bool :=
  match t.stopState with
  | none => false
  | some p => (σ.states p).requested || decide (0 < (σ.states p).owners)

/-- [stoptoken.general]/1-2, [stoptoken.mem]/1-3: the synopsis of `stop_token`
as a `stoppable_token` interface; `callback_type<CallbackFn>` is
`stop_callback<CallbackFn>`, the copy constructor copies the pointer, and
`operator==` is defaulted (compares `exposid{stop-state}`). -/
instance : StoppableToken (StopToken CB) CB where
  associated := fun t => t.stopState
  stopRequested := StopToken.stopRequested
  stopPossible := StopToken.stopPossible
  copy := id
  beq := fun t u => t.stopState == u.stopState
  callbackType := fun CB' => StopCallback CB'

/-- [stoptoken.general]/2: a `stop_token` object is disengaged when
`exposid{stop-state}` is empty. -/
theorem StopToken.disengaged_iff (t : StopToken CB) :
    StoppableToken.Disengaged (StopToken CB) CB t ↔ t.stopState = none := Iff.rfl

theorem StoppableToken.req_stopToken (σ : Store CB) (t : StopToken CB) :
    StoppableToken.req CB σ t = StopToken.stopRequested σ t := rfl

theorem StoppableToken.poss_stopToken (σ : Store CB) (t : StopToken CB) :
    StoppableToken.poss CB σ t = StopToken.stopPossible σ t := rfl

/-- [stoptoken.mem]/2. -/
theorem StopToken.stopRequested_spec (σ : Store CB) (t : StopToken CB) :
    StopToken.stopRequested σ t = true ↔ ∃ p, t.stopState = some p ∧ (σ.states p).requested = true := by
  simp only [StopToken.stopRequested]
  cases h : t.stopState with
  | none => simp
  | some p => simp

/-- [stoptoken.mem]/3. -/
theorem StopToken.stopPossible_spec (σ : Store CB) (t : StopToken CB) :
    StopToken.stopPossible σ t = false ↔ t.stopState = none ∨
      ∃ p, t.stopState = some p ∧ (σ.states p).requested = false ∧ (σ.states p).owners = 0 := by
  simp only [StopToken.stopPossible]
  cases h : t.stopState with
  | none => simp
  | some p =>
    dsimp only
    constructor
    · intro hf
      rw [Bool.or_eq_false_iff] at hf
      exact Or.inr ⟨p, rfl, hf.1, by simpa using hf.2⟩
    · intro hf
      rcases hf with hf | ⟨q, hq, hr, ho⟩
      · exact absurd hf (by simp)
      · have hpq : p = q := Option.some.inj hq
        rw [hpq, hr, ho]
        simp

/-- [stoptoken.mem]/1: `void swap(stop_token& rhs) noexcept` is equivalent to
`exposid{stop-state}.swap(rhs.exposid{stop-state})`. -/
def StopToken.swap (t u : StopToken CB) : StopToken CB × StopToken CB := (u, t)

theorem StopToken.swap_swap (t u : StopToken CB) :
    StopToken.swap (StopToken.swap t u).1 (StopToken.swap t u).2 = (t, u) := rfl

theorem StopToken.swap_comm (t u : StopToken CB) :
    StopToken.swap t u = ((StopToken.swap u t).2, (StopToken.swap u t).1) := rfl

/-- [stoptoken.general]/1: `stop_token` models the concept `stoppable_token`. -/
theorem stopTokenModels : ModelsStoppableToken (StopToken CB) CB where
  afterNotPossible := by
    intro σ σ' u hf hev
    rw [StoppableToken.poss_stopToken] at hf
    rw [StoppableToken.poss_stopToken, StoppableToken.req_stopToken]
    have h' := (StopToken.stopPossible_spec σ' u).mpr
    refine ⟨h' ?_, ?_⟩
    · rcases (StopToken.stopPossible_spec σ u).mp hf with h | ⟨p, hp, hr, ho⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, hp, hev.requested_false_stays p hr ho, hev.owners_zero p ho⟩
    · cases hu : u.stopState with
      | none => rw [StopToken.stopRequested, hu]; rfl
      | some p =>
        have hfalse : (σ'.states p).requested = false := by
          rcases (StopToken.stopPossible_spec σ u).mp hf with h | ⟨q, hq, hr, ho⟩
          · rw [h] at hu; exact absurd hu (by simp)
          · have hpq : p = q := Option.some.inj (hu.symm.trans hq)
            rw [hpq]
            exact hev.requested_false_stays q hr ho
        rw [StopToken.stopRequested, hu]
        exact hfalse
  afterRequested := by
    intro σ σ' u hr hev
    rw [StoppableToken.req_stopToken] at hr
    rw [StoppableToken.poss_stopToken, StoppableToken.req_stopToken]
    obtain ⟨p, hp, hreq⟩ := (StopToken.stopRequested_spec σ u).mp hr
    have hreq' := hev.requested_mono p hreq
    refine ⟨?_, ?_⟩
    · show (match u.stopState with
        | none => false
        | some p => (σ'.states p).requested || decide (0 < (σ'.states p).owners)) = true
      rw [hp]
      dsimp only
      rw [hreq']
      rfl
    · exact (StopToken.stopRequested_spec σ' u).mpr ⟨p, hp, hreq'⟩
  disengaged_false := by
    intro σ t hd
    have h := (StopToken.disengaged_iff t).mp hd
    rw [StoppableToken.poss_stopToken, StoppableToken.req_stopToken]
    exact ⟨by simp [StopToken.stopPossible, h], by simp [StopToken.stopRequested, h]⟩
  eq_iff := by
    intro _ t u
    show (t.stopState == u.stopState) = true ↔ t.stopState = u.stopState
    exact beq_iff_eq
  copy_associated := fun t => rfl

/-! ## [stopsource.general]: class `stop_source` -/

/-- [stopsource.general]/1: `stop_source` holds `exposid{stop-state}`, a
`shared_ptr<unspec>`; it is disengaged when that pointer is empty. -/
structure StopSource (CB : Type) where
  /-- `exposid{stop-state}`: the associated stop state, if any. -/
  stopState : Option Nat
  deriving Inhabited

/-- [stopsource.mem]/2: `get_token()` returns `stop_token()` if
`stop_possible()` is `false`; otherwise a new associated `stop_token` object,
i.e., its `exposid{stop-state}` member equals that of `*this`. -/
def StopSource.getToken (_σ : Store CB) (s : StopSource CB) : StopToken CB :=
  if s.stopState.isSome then ⟨s.stopState⟩ else default

/-- [stopsource.mem]/5: `request_stop()` executes a stop request operation
([stoptoken.concepts]/12) on the associated stop state, if any. -/
def StopSource.requestStop (σ : Store CB) (s : StopSource CB) : Bool × Store CB × List CB :=
  match s.stopState with
  | none => (false, σ, [])
  | some p => stopRequestOp σ p

/-- [stopsource.general]/2: `stop_source` models `stoppable-source`,
`copyable`, `equality_comparable` and `swappable`; this is its
`stoppable-source` interface. -/
instance : StoppableSource (StopSource CB) (StopToken CB) CB where
  associated := fun s => s.stopState
  getToken := StopSource.getToken
  stopPossible := fun _ s => s.stopState.isSome
  stopRequested := fun σ s => s.stopState.any (fun p => (σ.states p).requested)
  requestStop := StopSource.requestStop

theorem StoppableSource.sassoc_stopSource (s : StopSource CB) :
    StoppableSource.sassoc (StopToken CB) CB s = s.stopState := rfl

theorem StoppableSource.sPossible_stopSource (σ : Store CB) (s : StopSource CB) :
    StoppableSource.sPossible (StopToken CB) CB σ s = s.stopState.isSome := rfl

theorem StoppableSource.sRequested_stopSource (σ : Store CB) (s : StopSource CB) :
    StoppableSource.sRequested (StopToken CB) CB σ s = s.stopState.any (fun p => (σ.states p).requested) := rfl

theorem StoppableSource.reqStop_stopSource (σ : Store CB) (s : StopSource CB) :
    StoppableSource.reqStop (StopToken CB) CB σ s = StopSource.requestStop σ s := rfl

theorem StoppableSource.token_stopSource (σ : Store CB) (s : StopSource CB) :
    StoppableSource.token (StopToken CB) CB σ s = StopSource.getToken σ s := rfl

/-- [stopsource.mem]/3: `stop_possible()` returns
`exposid{stop-state} != nullptr`. -/
theorem StopSource.stopPossible_spec (σ : Store CB) (s : StopSource CB) :
    StoppableSource.sPossible (StopToken CB) CB σ s = true ↔ s.stopState ≠ none := by
  simp only [StoppableSource.sPossible_stopSource]
  cases h : s.stopState with
  | none => simp
  | some p => simp

/-- [stopsource.mem]/4: `stop_requested()` returns `true` if
`exposid{stop-state}` refers to a stop state that has received a stop
request; otherwise `false`. -/
theorem StopSource.stopRequested_spec (σ : Store CB) (s : StopSource CB) (p : Nat)
    (h : s.stopState = some p) :
    StoppableSource.sRequested (StopToken CB) CB σ s = (σ.states p).requested := by
  simp only [StoppableSource.sRequested_stopSource, h]
  rfl

/-- [stopsource.mem]/2: the token returned by `get_token()` is associated with
the stop state of `*this`, or disengaged when `*this` is. -/
theorem StopSource.getToken_spec (σ : Store CB) (s : StopSource CB) :
    (StopSource.getToken σ s).stopState = s.stopState := by
  simp only [StopSource.getToken]
  cases h : s.stopState with
  | none => rfl
  | some p => simp

/-- [stopsource.general]/2: `stop_source` models `stoppable-source`. -/
theorem stopSourceModels : ModelsStoppableSource (StopSource CB) (StopToken CB) CB where
  disengaged_false := by
    intro σ s h
    rw [StoppableSource.sassoc_stopSource] at h
    rw [StoppableSource.sPossible_stopSource, StoppableSource.sRequested_stopSource, h]
    exact ⟨rfl, rfl⟩
  getToken_associated := by
    intro σ s
    rw [StoppableSource.token_stopSource]
    exact StopSource.getToken_spec σ s
  requestStop_disengaged := by
    intro σ s h
    rw [StoppableSource.sassoc_stopSource] at h
    rw [StoppableSource.reqStop_stopSource]
    simp only [StopSource.requestStop, h]
  requestStop_operation := by
    intro σ s p h
    rw [StoppableSource.sassoc_stopSource] at h
    rw [StoppableSource.reqStop_stopSource]
    simp only [StopSource.requestStop, h]
  stopPossible_iff := by
    intro σ s
    exact StopSource.stopPossible_spec σ s
  stopRequested_iff := by
    intro σ s p h
    rw [StoppableSource.sassoc_stopSource] at h
    rw [StopSource.stopRequested_spec σ s p h]

/-- [stopsource.cons]/1: `stop_source()` initializes `exposid{stop-state}`
with a pointer to a new stop state owned by `*this`; it throws `bad_alloc`
if memory cannot be allocated for the stop state (/3). -/
def StopSource.ctor (σ : Store CB) (allocationFails : Bool) :
    OutcomeS (Store CB) (StopSource CB) :=
  if allocationFails then .throws σ .badAlloc
  else let r := σ.alloc ⟨false, [], 1⟩; .ok r.2 ⟨some r.1⟩

/-- [stopsource.cons]/2: `stop_possible()` is `true` and `stop_requested()`
is `false` after a successful construction. -/
theorem StopSource.ctor_ensures (σ : Store CB) :
    ∃ σ' s, StopSource.ctor σ false = .ok σ' s ∧
      StoppableSource.sPossible (StopToken CB) CB σ' s = true ∧
      StoppableSource.sRequested (StopToken CB) CB σ' s = false := by
  refine ⟨(σ.alloc ⟨false, [], 1⟩).2, ⟨some (σ.alloc ⟨false, [], 1⟩).1⟩, rfl, ?_, ?_⟩
  · rw [StoppableSource.sPossible_stopSource]; rfl
  · rw [StoppableSource.sRequested_stopSource]
    simp [Store.alloc_addr, Store.alloc_new]

/-- [stopsource.cons]/3: on allocation failure the constructor throws
`bad_alloc` and no stop state is created. -/
theorem StopSource.ctor_throws (σ : Store CB) : StopSource.ctor σ true = .throws σ .badAlloc := by
  simp [StopSource.ctor]

/-- [stopsource.mem]/1: `void swap(stop_source& rhs) noexcept` is equivalent
to `exposid{stop-state}.swap(rhs.exposid{stop-state})`. -/
def StopSource.swap (s t : StopSource CB) : StopSource CB × StopSource CB := (t, s)

theorem StopSource.swap_swap (s t : StopSource CB) :
    StopSource.swap (StopSource.swap s t).1 (StopSource.swap s t).2 = (s, t) := rfl

/-- [stopsource.mem]/5: `request_stop()` returns `true` iff the associated
stop state had not received a stop request, and makes one. -/
theorem StopSource.requestStop_bool (σ : Store CB) (s : StopSource CB) (p : Nat) (h : s.stopState = some p) :
    (StopSource.requestStop σ s).1 = !(σ.states p).requested := by
  simp only [StopSource.requestStop, h]
  exact stopRequestOp_bool σ p

/-- [stoptoken.intro]/3: once a stop request has been made it cannot be
withdrawn; a subsequent `request_stop()` has no effect and returns `false`. -/
theorem StopSource.requestStop_second (σ : Store CB) (s : StopSource CB) (p : Nat) (h : s.stopState = some p)
    (hr : (σ.states p).requested = false) :
    StopSource.requestStop (StopSource.requestStop σ s).2.1 s =
      (false, σ.modify p (fun st => ⟨true, st.callbacks, st.owners⟩), []) := by
  simp only [StopSource.requestStop, h, stopRequestOp_made σ p hr]
  exact stopRequestOp_second _ p

/-- [stoptoken.concepts]/12: after `request_stop()`, `stop_requested()` is
`true` on the source. -/
theorem StopSource.requestStop_requested (σ : Store CB) (s : StopSource CB) (p : Nat) (h : s.stopState = some p) :
    StoppableSource.sRequested (StopToken CB) CB (StopSource.requestStop σ s).2.1 s = true := by
  rw [StoppableSource.sRequested_stopSource, StopSource.requestStop, h]
  show ((stopRequestOp σ p).2.1.states p).requested = true
  exact stopRequestOp_requested σ p

/-- [stoptoken.concepts]/12: a stop request made via a `stop_source` is
visible to all associated `stop_token` objects ([stoptoken.intro]/3). -/
theorem StopSource.requestStop_visibleToToken (σ : Store CB) (s : StopSource CB) (p : Nat)
    (h : s.stopState = some p) :
    StopToken.stopRequested (StopSource.requestStop σ s).2.1 (⟨some p⟩ : StopToken CB) = true := by
  rw [StopToken.stopRequested, StopSource.requestStop, h]
  show ((stopRequestOp σ p).2.1.states p).requested = true
  exact stopRequestOp_requested σ p

/-- [stopsource.general]/2: copying a `stop_source` (it is `copyable`)
creates another owner of the stop state; destroying an owner releases its
ownership and, when it is the last, the stop state's resources are released
([stoptoken.intro]/5). -/
def StopSource.copy (σ : Store CB) (s : StopSource CB) : StopSource CB × Store CB :=
  (s, match s.stopState with
    | none => σ
    | some p => σ.modify p (fun st => ⟨st.requested, st.callbacks, st.owners + 1⟩))

/-- Destruction of a `stop_source`: releases its ownership; the last owner
releases the stop state (its callback list is freed). -/
def StopSource.destroy (σ : Store CB) (s : StopSource CB) : Store CB :=
  match s.stopState with
  | none => σ
  | some p =>
    let owners := (σ.states p).owners
    if owners ≤ 1 then σ.modify p (fun st => ⟨st.requested, [], 0⟩)
    else σ.modify p (fun st => ⟨st.requested, st.callbacks, owners - 1⟩)

theorem StopSource.copy_owners (σ : Store CB) (s : StopSource CB) (p : Nat) (h : s.stopState = some p) :
    ((StopSource.copy σ s).2.states p).owners = (σ.states p).owners + 1 := by
  simp only [StopSource.copy, h]
  rw [Store.modify_self]

theorem StopSource.destroy_lastOwner (σ : Store CB) (s : StopSource CB) (p : Nat) (h : s.stopState = some p)
    (ho : (σ.states p).owners = 1) :
    StopSource.destroy σ s = σ.modify p (fun st => ⟨st.requested, [], 0⟩) := by
    simp only [StopSource.destroy, h, ho]
    rfl

/-- [stoptoken.mem]/3: once no `stop_source` owns the stop state and no
request was made, `stop_possible()` on an associated token is `false`. -/
theorem StopToken.stopPossible_noOwners (σ : Store CB) (p : Nat) :
    StopToken.stopPossible (σ.modify p (fun st => ⟨false, st.callbacks, 0⟩)) ⟨some p⟩ = false := by
  simp only [StopToken.stopPossible]
  rw [Store.modify_self]
  simp

/-! ## [stopcallback.general]: class template `stop_callback` -/

/-- [stopcallback.cons]/1: Constraints: `CallbackFn` and `Initializer`
satisfy `constructible_from<CallbackFn, Initializer>`. -/
def StopCallback.constraints (tt : TypeTraits) (cb init : CppType) : Requirement :=
  ⟨tt.isConstructible cb [init] = true, Conformance.illFormed⟩

/-- [stopcallback.general]/2: Mandates: `stop_callback` is instantiated with a
`CallbackFn` that satisfies both `invocable` and `destructible`. -/
def StopCallback.mandates (tt : TypeTraits) (cb : CppType) : Requirement :=
  ⟨tt.invocable cb = true ∧ tt.destructible cb = true, Conformance.illFormed⟩

/-- [stopcallback.cons]/2: Effects: initializes `exposid{callback-fn}` with
`std::forward<Initializer>(init)` and executes a stoppable callback
registration ([stoptoken.concepts]/3). If a callback is registered with
`st`'s shared stop state, `*this` acquires shared ownership of that stop
state. `initThrows` tells whether the initialization of `callback_fn` from
`init` threw; that is the only exception the construction can throw. -/
def StopCallback.ctor (σ : Store CB) (st : StopToken CB) (cb : CB) (initThrows : Option Exception) :
    OutcomeS (Store CB) (StopCallback CB) :=
  match initThrows with
  | some e => .throws σ e
  | none =>
    if StopToken.stopPossible σ st = false then .ok σ ⟨some cb, st, false⟩
    else match st.stopState with
      | none => .ok σ ⟨some cb, st, false⟩
      | some p =>
        if (σ.states p).requested then .ok σ ⟨some cb, st, false⟩
        else OutcomeS.ok (σ.modify p (fun s => ⟨s.requested, s.callbacks ++ [cb], s.owners + 1⟩))
          ⟨some cb, st, true⟩

/-- [stopcallback.cons]/1, [stoptoken.concepts]/3: the construction throws
only exceptions thrown by the initialization of `callback_fn` from `init`;
the exception thrown by that initialization is propagated. -/
theorem StopCallback.ctor_throws_only_init (σ : Store CB) (st : StopToken CB) (cb : CB) (e : Exception) :
    StopCallback.ctor σ st cb (some e) = .throws σ e := rfl

/-- [stoptoken.concepts]/3: if `t.stop_possible()` is `false`, there is no
requirement that `scb`'s initialization causes the initialization of
`callback_fn`; here the model still constructs it but registers nothing. -/
theorem StopCallback.ctor_notPossible (σ : Store CB) (st : StopToken CB) (cb : CB)
    (h : StopToken.stopPossible σ st = false) :
    StopCallback.ctor σ st cb none = .ok σ ⟨some cb, st, false⟩ := by
  simp only [StopCallback.ctor, h]
  rfl

/-- [stoptoken.concepts]/3: if `t.stop_requested()` is `false` at the time of
registration, the callback invocation is added to the stop state's list of
callbacks and `scb` is associated with the stop state. -/
theorem StopCallback.ctor_registered (σ : Store CB) (st : StopToken CB) (cb : CB) (p : Nat)
    (hp : st.stopState = some p) (hr : (σ.states p).requested = false) (ho : 0 < (σ.states p).owners) :
    StopCallback.ctor σ st cb none = .ok (σ.modify p (fun s => ⟨s.requested, s.callbacks ++ [cb], s.owners + 1⟩))
      ⟨some cb, st, true⟩ := by
  have hposs : StopToken.stopPossible σ st = true := by
    simp only [StopToken.stopPossible, hp, hr]
    simpa using ho
  simp [StopCallback.ctor, hposs, hp, hr]

/-- [stoptoken.concepts]/3: if a stop request had already been made, the
callback invocation is immediately evaluated on the constructing thread and
is not added to the list of callback invocations. -/
theorem StopCallback.ctor_immediate (σ : Store CB) (st : StopToken CB) (cb : CB) (p : Nat)
    (hp : st.stopState = some p) (hr : (σ.states p).requested = true) :
    StopCallback.ctor σ st cb none = .ok σ ⟨some cb, st, false⟩ := by
  have hposs : StopToken.stopPossible σ st = true := by
    simp only [StopToken.stopPossible, hp, hr]
    simp
  simp [StopCallback.ctor, hposs, hp, hr]

/-- [stopcallback.cons]/3: the destructor executes a stoppable callback
deregistration ([stoptoken.concepts]/3) and releases ownership of the stop
state, if any. -/
def StopCallback.dtor [DecidableEq CB] (σ : Store CB) (scb : StopCallback CB) : Store CB :=
  match scb.registered, scb.st.stopState, scb.callbackFn with
  | true, some p, some cb =>
    σ.modify p (fun s => ⟨s.requested, s.callbacks.filter (fun c => decide (c ≠ cb)), s.owners - 1⟩)
  | _, _, _ => σ

/-- [stoptoken.concepts]/3: if the constructor did not register an invocation,
the deregistration has no effect on any stop state. -/
theorem StopCallback.dtor_unregistered [DecidableEq CB] (σ : Store CB) (scb : StopCallback CB) (h : scb.registered = false) :
    StopCallback.dtor σ scb = σ := by
  simp [StopCallback.dtor, h]

/-- [stoptoken.concepts]/3: otherwise the invocation of `callback_fn` is
removed from the associated stop state. -/
theorem StopCallback.dtor_removes [DecidableEq CB] (σ : Store CB) (scb : StopCallback CB) (p : Nat) (cb : CB)
    (h : scb.registered = true) (hp : scb.st.stopState = some p) (hc : scb.callbackFn = some cb) :
    ((StopCallback.dtor σ scb).states p).callbacks =
      ((σ.states p).callbacks).filter (fun c => decide (c ≠ cb)) := by
  simp only [StopCallback.dtor, h, hp, hc]
  rw [Store.modify_self]

end CppStd.Threads.Part01
