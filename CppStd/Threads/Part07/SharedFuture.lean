import CppStd.Threads.Part07.FutureOps

/-!
# [futures.shared.future]: class template `shared_future`
-/

namespace CppStd.Threads.Part07

/-! ## [futures.shared.future]/1–6: the class -/

/-- [futures.shared.future]/3: the members that may be called on a
`shared_future` for which `valid() == false`: the destructor, the move
assignment operator, the copy assignment operator and `valid`. -/
def sharedFutureMembersDefinedOnInvalid : List FutureMember :=
  [FutureMember.dtor, FutureMember.moveAssign, FutureMember.copyAssign, FutureMember.valid]

/-- [futures.shared.future]/3: the effect of calling any other member on a
`shared_future` for which `valid() == false` is undefined. -/
def sharedFutureInvalidUseBehavior (m : FutureMember) : BehaviorClass :=
  if m ∈ sharedFutureMembersDefinedOnInvalid then BehaviorClass.defined else BehaviorClass.undefined

/-- [futures.shared.future]/3 (note): it is valid to copy or move from a
`shared_future` object for which `valid()` is false: the copy and move
constructors are defined on such an object, while `get`, `wait`,
`wait_for`, `wait_until` are not. -/
theorem sharedFutureInvalidUse_get_wait_undefined :
    sharedFutureInvalidUseBehavior FutureMember.get = BehaviorClass.undefined ∧
    sharedFutureInvalidUseBehavior FutureMember.wait = BehaviorClass.undefined ∧
    sharedFutureInvalidUseBehavior FutureMember.waitFor = BehaviorClass.undefined ∧
    sharedFutureInvalidUseBehavior FutureMember.waitUntil = BehaviorClass.undefined := by
  decide

/-- [futures.shared.future]/4: the members of `shared_future` in the order
of the synopsis. -/
def sharedFutureSynopsisMembers : List FutureMember :=
  [FutureMember.defaultCtor, FutureMember.copyCtor, FutureMember.moveCtor, FutureMember.dtor,
    FutureMember.copyAssign, FutureMember.moveAssign, FutureMember.get, FutureMember.valid,
    FutureMember.wait, FutureMember.waitFor, FutureMember.waitUntil]

/-- [futures.shared.future]/2 (note): member functions of `shared_future` do
not synchronize with themselves, but with the shared state
([futures.state]/9): no pair of two member calls of `shared_future` is in
the `SynchronizesWith` relation. -/
theorem sharedFuture_noSelfSynchronization (tr : Trace) (a b : Event)
    (h1 : ¬ ∃ s, a = Event.setResult s ∧ b = Event.detectReady s)
    (h2 : ¬ ∃ s, a = Event.storeResult s ∧ b = Event.waitReturn s)
    (h3 : ¬ ∃ s, a = Event.asyncCall s ∧ b = Event.invokeF s)
    (h4 : ¬ ∃ s, a = Event.threadComplete s ∧ (b = Event.detectReady s ∨ b = Event.release s)) :
    ¬ SynchronizesWith tr a b := future_noSelfSynchronization tr a b h1 h2 h3 h4

/-- [futures.shared.future]/5: for the primary template, `R` shall be an
object type that meets the Destructible requirements. -/
def sharedFutureRRequirement (tt : TypeTraits) (R : CppType) : Prop := RRequirement tt R

/-- [futures.shared.future]/6: the implementation provides `shared_future`
and the specializations `shared_future<R&>` and `shared_future<void>`;
they differ only in the return type and return value of `get`. -/
theorem sharedFutureSpecializations_differOnlyInGet :
    futureSpecializationDependentMembers = [FutureMember.get] := rfl

/-! ## [futures.shared.future]/7–17: construction, destruction, assignment -/

/-- `shared_future() noexcept;` ([futures.shared.future]/7–8): the object
does not refer to a shared state; postcondition `valid() == false`. -/
def sharedFutureDefaultCtor : MemberSpec (FutureSys R) Unit (SharedFuture R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun sys _ => (sys, ⟨none⟩))
    (effects := fun sys _ sys' sf => sys' = sys ∧ sf.state = none)
    (h := fun _ _ => ⟨rfl, rfl⟩)
    (hexp := fun _ _ => trivial)

/-- `shared_future(const shared_future& rhs) noexcept;`
([futures.shared.future]/9–10): the object refers to the same shared state
as `rhs` (if any); postcondition: `valid()` returns the same value as
`rhs.valid()`. The reference count of the shared state grows by one. -/
def sharedFutureCopyCtor : MemberSpec (FutureSys R × SharedFuture R) Unit (SharedFuture R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, rhs) _ =>
      match rhs.state with
      | some s => ((sys.acquire s, rhs), ⟨some s⟩)
      | none => ((sys, rhs), ⟨none⟩))
    (effects := fun (sys, rhs) _ (sys', rhs') sf =>
      sf.state = rhs.state ∧ rhs' = rhs ∧ sys' = (match rhs.state with
        | some s => sys.acquire s
        | none => sys))
    (h := fun (sys, rhs) => by
      cases rhs with | mk st => cases st <;> simp [FutureSys.acquire])
    (hexp := fun _ _ => trivial)

/-- [futures.shared.future]/10: after copy construction both objects refer
to the same shared state, whose reference count has grown by one. -/
theorem sharedFutureCopyCtor_post (sys : FutureSys R) (rhs : SharedFuture R) (s : StateId)
    (h : rhs.state = some s) :
    MemberSpec.run sharedFutureCopyCtor (sys, rhs) () = Except.ok ((sys.acquire s, rhs), ⟨some s⟩) ∧
      (sys.acquire s).refCount s = sys.refCount s + 1 := by
  simp only [sharedFutureCopyCtor, MemberSpec.total, h, FutureSys.acquire_refCount]
  exact ⟨trivial, trivial⟩

/-- [futures.shared.future]/1: unlike `future`, a `shared_future` may share
its shared state with other asynchronous return objects: the copy constructor
gives another object the same state, raising its reference count. -/
theorem sharedFuture_sharesByCopy (sys : FutureSys R) (rhs : SharedFuture R) (s : StateId)
    (h : rhs.state = some s) :
    MemberSpec.run sharedFutureCopyCtor (sys, rhs) () = Except.ok ((sys.acquire s, rhs), ⟨some s⟩) ∧
      (sys.acquire s).refCount s = sys.refCount s + 1 := by
  simp only [sharedFutureCopyCtor, MemberSpec.total, h, FutureSys.acquire_refCount]
  exact ⟨trivial, trivial⟩

/-- `shared_future(future<R>&& rhs) noexcept;`
([futures.shared.future]/11–12): move constructs a `shared_future` that
refers to the shared state originally referred to by `rhs` (if any);
postconditions: `valid()` returns the value `rhs.valid()` returned prior to
the call, and `rhs.valid() == false`. -/
def sharedFutureFromFuture : MemberSpec (FutureSys R × Future R) Unit (SharedFuture R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, rhs) _ => ((sys, (⟨none⟩ : Future R)), (⟨rhs.state⟩ : SharedFuture R)))
    (effects := fun (sys, rhs) _ (sys', rhs') sf =>
      sf.state = rhs.state ∧ rhs'.state = none ∧ sys' = sys)
    (h := fun _ _ => ⟨rfl, rfl, rfl⟩)
    (hexp := fun _ _ => trivial)

/-- [futures.shared.future]/1: the conversion from `future` shares the shared
state of the original asynchronous provider; the `future` is left without one. -/
theorem sharedFuture_sharesWithFuture (sys : FutureSys R) (rhs : Future R) :
    MemberSpec.run sharedFutureFromFuture (sys, rhs) () =
      Except.ok ((sys, (⟨none⟩ : Future R)), (⟨rhs.state⟩ : SharedFuture R)) := by
  unfold sharedFutureFromFuture MemberSpec.total
  rfl

/-- `shared_future(shared_future&& rhs) noexcept;`
([futures.shared.future]/11–12): move constructs a `shared_future` that
refers to the shared state originally referred to by `rhs` (if any);
postconditions: `valid()` returns the value `rhs.valid()` returned prior to
the call, and `rhs.valid() == false`. -/
def sharedFutureMoveCtor : MemberSpec (FutureSys R × SharedFuture R) Unit (SharedFuture R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, rhs) _ => ((sys, (⟨none⟩ : SharedFuture R)), ⟨rhs.state⟩))
    (effects := fun (sys, rhs) _ (sys', rhs') sf =>
      sf.state = rhs.state ∧ rhs'.state = none ∧ sys' = sys)
    (h := fun _ _ => ⟨rfl, rfl, rfl⟩)
    (hexp := fun _ _ => trivial)

/-- [futures.shared.future]/3 (note): it is valid to copy or move from a
`shared_future` object for which `valid()` is false: the constructors have no
precondition. -/
theorem sharedFuture_invalid_copyMove_valid (sys : FutureSys R) (sf : SharedFuture R) (f : Future R) :
    MemberSpec.expects sharedFutureCopyCtor (sys, sf) () ∧ MemberSpec.expects sharedFutureMoveCtor (sys, sf) () ∧
      MemberSpec.expects sharedFutureFromFuture (sys, f) () := by
  unfold sharedFutureCopyCtor sharedFutureMoveCtor sharedFutureFromFuture MemberSpec.total
  exact ⟨trivial, trivial, trivial⟩

/-- [futures.shared.future]/12: the two move constructors leave the source
without a shared state and do not change reference counts. -/
theorem sharedFutureMoveCtor_post (sys : FutureSys R) (rhs : SharedFuture R) :
    MemberSpec.run sharedFutureMoveCtor (sys, rhs) () = Except.ok ((sys, ⟨none⟩), ⟨rhs.state⟩) := by
  unfold sharedFutureMoveCtor MemberSpec.total
  rfl

/-- `~shared_future();` ([futures.shared.future]/13): releases any shared
state and destroys `*this`. -/
def sharedFutureDtor : MemberSpec (FutureSys R × SharedFuture R) Unit Unit :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, sf) _ => ((sys.releaseIf sf.state, sf), ()))
    (effects := fun (sys, sf) _ (sys', _) _ => sys' = sys.releaseIf sf.state)
    (h := fun _ _ => rfl)
    (hexp := fun _ _ => trivial)

/-- `shared_future& operator=(shared_future&& rhs) noexcept;`
([futures.shared.future]/14–15): if `addressof(rhs) == this`, no effects;
otherwise releases any shared state and move assigns the contents of `rhs`
to `*this`. Postconditions: `valid()` returns the value `rhs.valid()`
returned prior to the assignment, and unless `rhs` is `*this`,
`rhs.valid() == false`. -/
def sharedFutureMoveAssign : MemberSpec ((FutureSys R × SharedFuture R) × SharedFuture R) Unit (SharedFuture R × SharedFuture R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun ((sys, sf), rhs) _ =>
      if rhs.state == sf.state ∧ sf.state.isSome then
        (((sys, sf), rhs), (sf, rhs))
      else
        (((sys.releaseIf sf.state, ⟨rhs.state⟩), ⟨none⟩), (⟨rhs.state⟩, ⟨none⟩)))
    (effects := fun ((sys, sf), rhs) _ ((sys', sf'), rhs') r =>
      rhs.state == sf.state ∧ sf.state.isSome = true ∧ sys' = sys ∧ sf' = sf ∧ rhs' = rhs ∧ r = (sf, rhs) ∨
      sys' = sys.releaseIf sf.state ∧ sf' = ⟨rhs.state⟩ ∧ rhs' = ⟨none⟩ ∧ r = (⟨rhs.state⟩, ⟨none⟩))
    (h := by
      intro ((sys, sf), rhs) _
      by_cases h : rhs.state == sf.state ∧ sf.state.isSome = true
      · dsimp only
        rw [if_pos h]
        exact Or.inl ⟨h.1, h.2, rfl, rfl, rfl, rfl⟩
      · dsimp only
        simp only [if_neg h]
        exact Or.inr (by simp))
    (hexp := fun _ _ => trivial)

/-- Acquires a reference to the state `st` (if any). -/
def FutureSys.acquireIf (sys : FutureSys R) (st : Option StateId) : FutureSys R :=
  match st with
  | some s => sys.acquire s
  | none => sys

/-- `shared_future& operator=(const shared_future& rhs) noexcept;`
([futures.shared.future]/16–17): if `addressof(rhs) == this`, no effects;
otherwise releases any shared state and assigns the contents of `rhs` to
`*this`, so that `*this` refers to the same shared state as `rhs` (if any).
Postcondition: `valid() == rhs.valid()`. -/
def sharedFutureCopyAssign : MemberSpec ((FutureSys R × SharedFuture R) × SharedFuture R) Unit (SharedFuture R × SharedFuture R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun ((sys, sf), rhs) _ =>
      if rhs.state == sf.state ∧ sf.state.isSome then
        (((sys, sf), rhs), (sf, rhs))
      else
        let sf' := (⟨rhs.state⟩ : SharedFuture R)
        let sys' := (sys.releaseIf sf.state).acquireIf rhs.state
        (((sys', sf'), rhs), (sf', rhs)))
    (effects := fun ((sys, sf), rhs) _ ((sys', sf'), rhs') r =>
      rhs.state == sf.state ∧ sf.state.isSome = true ∧ sys' = sys ∧ sf' = sf ∧ rhs' = rhs ∧ r = (sf, rhs) ∨
      (sys' = (sys.releaseIf sf.state).acquireIf rhs.state ∧ sf' = (⟨rhs.state⟩ : SharedFuture R) ∧
        rhs' = rhs ∧ r = (⟨rhs.state⟩, rhs)))
    (h := by
      intro ((sys, sf), rhs) _
      by_cases h : rhs.state == sf.state ∧ sf.state.isSome = true
      · simp only [if_pos h]
        exact Or.inl ⟨h.1, h.2, trivial, trivial, trivial, trivial⟩
      · simp only [if_neg h]
        exact Or.inr ⟨trivial, trivial, trivial, trivial⟩)
    (hexp := fun _ _ => trivial)


/-- [futures.shared.future]/17: after copy assignment `*this` refers to the
same shared state as `rhs` (if any), so `valid() == rhs.valid()`. -/
theorem sharedFutureCopyAssign_post (sys : FutureSys R) (sf rhs : SharedFuture R)
    (hne : ¬ (rhs.state == sf.state ∧ sf.state.isSome = true)) (sys' : FutureSys R) (sf' rhs' sf'' rhs'' : SharedFuture R) :
    MemberSpec.run sharedFutureCopyAssign ((sys, sf), rhs) () = Except.ok (((sys', sf'), rhs'), (sf'', rhs'')) →
    sf'.state = rhs.state ∧ rhs' = rhs ∧ sf'' = sf' := by
  intro h
  unfold sharedFutureCopyAssign MemberSpec.total at h
  simp only [if_neg hne] at h
  have hp := Except.ok.inj h
  injection hp with hs hrr
  injection hs with hsf hr
  injection hsf with _ hf'
  injection hrr with hf'' hr''
  rw [← hf', ← hf'']
  exact ⟨rfl, hr.symm, rfl⟩

/-! ## [futures.shared.future]/18–23: `get`, `valid` -/

/-- The precondition of the waiting functions of `shared_future`
([futures.shared.future]/3, /24–29): `*this` refers to a shared state, and the
environment supplied to the model is acceptable for that state. -/
def futureWaitPreShared (sys env : FutureSys R) (sf : SharedFuture R) : Bool :=
  match sf.state with
  | some s => FutureSys.waitEnvOk sys env s
  | none => false

theorem futureWaitPreShared_of_state (sys env : FutureSys R) (sf : SharedFuture R) (s : StateId)
    (hf : sf.state = some s) (he : FutureSys.waitEnvOk sys env s = true) :
    futureWaitPreShared sys env sf = true := by
  simp only [futureWaitPreShared, hf, he]

theorem futureWaitPreShared_true_iff (sys env : FutureSys R) (sf : SharedFuture R) :
    futureWaitPreShared sys env sf = true ↔ ∃ s, sf.state = some s ∧ FutureSys.waitEnvOk sys env s = true := by
  cases hs : sf.state with
  | none => simp [futureWaitPreShared, hs]
  | some s => simp [futureWaitPreShared, hs]

/-- The reference to the value stored in the shared state returned by
`shared_future::get()` ([futures.shared.future]/20). -/
structure GetReference (R : Type) where
  /-- The shared state whose value is referenced. -/
  state : StateId
  /-- The stored value (for the primary template, accessed through a
  `const R&`; for `shared_future<R&>` the stored reference; for
  `shared_future<void>` nothing). -/
  value : Outcome R

/-- `const R& get() const; R& shared_future<R&>::get() const; void shared_future<void>::get() const;`
([futures.shared.future]/18–22): `wait()`s until the shared state is ready,
then retrieves the value stored in the shared state; returns a reference to
that value without releasing the shared state (so `valid()` is unchanged).
Throws the stored exception. On an invalid `shared_future` the behaviour
is undefined; the model throws the recommended `no_state` error. -/
def sharedFutureGet (impl : FuturesImpl) (t : ThreadId) :
    MemberSpec (FutureSys R × SharedFuture R) (FutureSys R) (GetResult R) :=
  MemberSpec.guarded
    (pre := fun (sys, sf) env => futureWaitPreShared sys env sf)
    (e := fun _ _ => promiseError impl FutureErrc.no_state)
    (f := fun (sys, sf) env =>
      match sf.state with
      | some s =>
        let sys' := FutureSys.finishWait t sys s (WaitOutcome.becameReady env)
        ((sys', sf), (sys'.find? s).bind (fun st => st.result.readyOutcome))
      | none => ((sys, sf), none))
    (effects := fun (sys, sf) env (sys', sf') r =>
      match sf.state with
      | some s =>
        sys' = FutureSys.finishWait t sys s (WaitOutcome.becameReady env) ∧ sf' = sf ∧
        r = ((FutureSys.finishWait t sys s (WaitOutcome.becameReady env)).find? s).bind (fun st => st.result.readyOutcome) ∧
        ((FutureSys.finishWait t sys s (WaitOutcome.becameReady env)).find? s).map SharedState.isReady = some true
      | none => sys' = sys ∧ sf' = sf ∧ r = none)
    (mayThrow := fun (sys, sf) env _ =>
      futureWaitPreShared sys env sf = false ∨
      ∃ p, ((FutureSys.finishWait t sys (sf.state.getD 0) (WaitOutcome.becameReady env)).find? (sf.state.getD 0)).map (fun st => st.result) = some (Stored.exception p))
    (h := by
      intro (sys, sf) env hpre
      dsimp only at hpre ⊢
      obtain ⟨s, hs, he⟩ := futureWaitPreShared_true_iff sys env sf |>.mp hpre
      simp only [hs]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [finishWait_ready t sys env s he])
    (hth := by
      intro (sys, sf) env hpre
      dsimp only at hpre ⊢
      exact Or.inl hpre)

/-- [futures.shared.future]/21: `shared_future::get()` returns a reference to
the value stored in the shared state; the shared state is not released and
`valid()` is unchanged. -/
theorem sharedFutureGet_value (impl : FuturesImpl) (t : ThreadId) (sys env : FutureSys R) (sf : SharedFuture R)
    (s : StateId) (st : SharedState R) (v : R) (hf : sf.state = some s) (hl : sys.find? s = some st)
    (hr : st.result = Stored.value v) (hle : env.find? s = some st) :
    MemberSpec.run (sharedFutureGet (R := R) impl t) (sys, sf) env =
      Except.ok ((env, sf), some (Outcome.value v)) := by
  have he : FutureSys.waitEnvOk sys env s = true := by
    simp [FutureSys.waitEnvOk, hl, hr, SharedState.isDeferred, Stored.isDeferred, SharedState.isReady, Stored.isReady, hle]
  simp only [sharedFutureGet, MemberSpec.guarded]
  rw [if_pos (show futureWaitPreShared sys env sf = true from futureWaitPreShared_of_state sys env sf s hf he)]
  simp only [hf]
  rw [finishWait_becameReady t sys s st hl (by show st.result.isDeferred = false; rw [hr]; rfl) env]
  simp only [hle, Option.bind_some, hr, Stored.readyOutcome]

/-- [futures.shared.future]/19 (note): access to a value object stored in the
shared state through the reference returned by `get()` is unsynchronized, so
operations on `R` might introduce a data race: a modification of the stored
value by one thread and any access to it by another thread that are not
ordered by happens-before form a data race. -/
theorem sharedFutureGet_unsynchronized (seq : Event → Event → Prop) (tr : Trace) (s : StateId) (a b : Access)
    (hs : a.state = s) (hsb : b.state = s) (ho : a.object = b.object)
    (hm : a.kind = AccessKind.modify) (ht : a.thread ≠ b.thread)
    (hnb : ¬ HappensBefore seq tr (Event.access a) (Event.access b) ∧
      ¬ HappensBefore seq tr (Event.access b) (Event.access a)) : DataRace seq tr a b :=
  ⟨⟨ho, Or.inl hm⟩, ht, hnb.1, hnb.2⟩

/-- [futures.shared.future]/21 (note): access through the reference returned
by `get()` after the shared state has been destroyed produces undefined
behaviour; this is avoided by not storing the reference in storage with a
lifetime greater than the `shared_future` object that returned it. -/
def accessAfterDestruction (sys : FutureSys R) (r : GetReference R) : BehaviorClass :=
  if sys.find? r.state = none then BehaviorClass.undefined else BehaviorClass.defined

/-- The invariant maintained by the reference-counting model: a state with a
positive reference count exists, so a live `shared_future` keeps the value
its `get()` refers to alive. -/
def FutureSys.RefInvariant (sys : FutureSys R) : Prop :=
  ∀ s, sys.refCount s ≥ 1 → sys.find? s ≠ none

/-- [futures.shared.future]/21 (note): while the `shared_future` that returned
the reference exists (the reference count of its state is positive), access
through the reference is to a live shared state. -/
theorem accessAfterDestruction_live (sys : FutureSys R) (r : GetReference R)
    (hinv : sys.RefInvariant) (h : sys.refCount r.state ≥ 1) :
    accessAfterDestruction sys r = BehaviorClass.defined := by
  simp only [accessAfterDestruction, if_neg (hinv r.state h)]

/-- `bool valid() const noexcept;` ([futures.shared.future]/23): returns true
only if `*this` refers to a shared state. -/
def sharedFutureValid : MemberSpec (FutureSys R × SharedFuture R) Unit Bool :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, sf) _ => ((sys, sf), sf.state.isSome))
    (effects := fun _ _ sys' r => (r = true ↔ sys'.2.state.isSome = true) ∧ sys'.2.state = sys'.2.state)
    (h := fun _ _ => ⟨Iff.rfl, rfl⟩)
    (hexp := fun _ _ => trivial)

/-- [futures.shared.future]/23: `valid()` returns true exactly when the
`shared_future` refers to a shared state, and it has no effect. -/
theorem sharedFutureValid_iff (sys : FutureSys R) (sf : SharedFuture R) :
    MemberSpec.run sharedFutureValid (sys, sf) () = Except.ok ((sys, sf), sf.state.isSome) ∧
      ∀ (sys' : FutureSys R) (sf' : SharedFuture R) (r : Bool),
        MemberSpec.run sharedFutureValid (sys, sf) () = Except.ok ((sys', sf'), r) →
          (r = true ↔ sf.state.isSome = true) ∧ sys' = sys ∧ sf' = sf := by
  refine ⟨by unfold sharedFutureValid MemberSpec.total; rfl, fun sys' sf' r h => ?_⟩
  have h0 : (Except.ok ((sys, sf), sf.state.isSome) : Except Exception ((FutureSys R × SharedFuture R) × Bool)) =
      Except.ok ((sys', sf'), r) := h
  injection h0 with hp
  injection hp with h1 h2
  rw [← h2]
  injection h1 with ha hb
  rw [← ha, ← hb]
  exact ⟨Iff.rfl, rfl, rfl⟩

/-! ## [futures.shared.future]/24–29: waiting functions -/

/-- `void wait() const;` ([futures.shared.future]/24): blocks until the
shared state is ready. -/
def sharedFutureWait (impl : FuturesImpl) (t : ThreadId) : MemberSpec (FutureSys R × SharedFuture R) (FutureSys R) Unit :=
  MemberSpec.guarded
    (pre := fun (sys, sf) env => futureWaitPreShared sys env sf)
    (e := fun _ _ => promiseError impl FutureErrc.no_state)
    (f := fun (sys, sf) env =>
      match sf.state with
      | some s => ((FutureSys.finishWait t sys s (WaitOutcome.becameReady env), sf), ())
      | none => ((sys, sf), ()))
    (effects := fun (sys, sf) env (sys', _) _ =>
      match sf.state with
      | some s => sys' = FutureSys.finishWait t sys s (WaitOutcome.becameReady env) ∧
        (sys'.find? s).map SharedState.isReady = some true
      | none => sys' = sys)
    (mayThrow := fun _ _ _ => True)
    (h := by
      intro (sys, sf) env hpre
      dsimp only at hpre ⊢
      obtain ⟨s, hs, he⟩ := futureWaitPreShared_true_iff sys env sf |>.mp hpre
      simp only [hs]
      refine ⟨?_, finishWait_ready t sys env s he⟩ <;> simp)
    (hth := fun _ _ _ => trivial)

/-- [futures.shared.future]/24: after `wait` returns the shared state is
ready. -/
theorem sharedFutureWait_ready (impl : FuturesImpl) (t : ThreadId) (sys env : FutureSys R) (sf : SharedFuture R)
    (s : StateId) (hf : sf.state = some s) (he : FutureSys.waitEnvOk sys env s = true) :
    MemberSpec.run (sharedFutureWait (R := R) impl t) (sys, sf) env =
      Except.ok ((FutureSys.finishWait t sys s (WaitOutcome.becameReady env), sf), ()) ∧
      ((FutureSys.finishWait t sys s (WaitOutcome.becameReady env)).find? s).map SharedState.isReady = some true := by
  have hpre : futureWaitPreShared sys env sf = true := futureWaitPreShared_of_state sys env sf s hf he
  refine ⟨?_, finishWait_ready t sys env s he⟩
  simp only [sharedFutureWait, MemberSpec.guarded]
  rw [if_pos (show futureWaitPreShared sys env sf = true from futureWaitPreShared_of_state sys env sf s hf he)]
  simp only [hf]

/-- `template<class Rep, class Period> future_status wait_for(const chrono::duration<Rep, Period>& rel_time) const;`
([futures.shared.future]/25–27): none if the shared state contains a
deferred function, otherwise blocks until the state is ready or the relative
timeout expires; returns `deferred`, `ready` or `timeout` accordingly. -/
def sharedFutureWaitFor (impl : FuturesImpl) : MemberSpec (FutureSys R × SharedFuture R) (WaitOutcome R) FutureStatus :=
  MemberSpec.guarded
    (pre := fun (sys, sf) w =>
      match w with
      | WaitOutcome.becameReady env => futureWaitPreShared sys env sf
      | WaitOutcome.timedOut => sf.state.isSome)
    (e := fun _ _ => promiseError impl FutureErrc.no_state)
    (f := fun (sys, sf) w =>
      match sf.state with
      | some s =>
        let r := FutureSys.timedWaitStep sys s w
        ((r.1, sf), r.2)
      | none => ((sys, sf), FutureStatus.timeout))
    (effects := fun (sys, sf) w (sys', _) r =>
      match sf.state with
      | some s => sys' = (FutureSys.timedWaitStep sys s w).1 ∧ r = (FutureSys.timedWaitStep sys s w).2
      | none => sys' = sys ∧ r = FutureStatus.timeout)
    (mayThrow := fun _ _ _ => True)
    (h := by
      intro (sys, sf) w hpre
      dsimp only at hpre ⊢
      cases w with
      | becameReady env =>
        obtain ⟨s, hs, he⟩ := futureWaitPreShared_true_iff sys env sf |>.mp hpre
        simp only [hs]
        exact ⟨trivial, trivial⟩
      | timedOut =>
        cases hs : sf.state with
        | none => rw [hs] at hpre; simp at hpre
        | some s =>
          simp only [hs]
          exact ⟨trivial, trivial⟩)
    (hth := fun _ _ _ => trivial)

/-- [futures.shared.future]/25: `wait_for` on a shared state holding a
deferred function returns `deferred` and has no effect. -/
theorem sharedFutureWaitFor_pre_ready (sys env : FutureSys R) (sf : SharedFuture R) :
    (match WaitOutcome.becameReady env with
      | WaitOutcome.becameReady env => futureWaitPreShared sys env sf
      | WaitOutcome.timedOut => sf.state.isSome) = futureWaitPreShared sys env sf := rfl

theorem sharedFutureWaitFor_pre_timeout (sys : FutureSys R) (sf : SharedFuture R) :
    (match WaitOutcome.timedOut with
      | WaitOutcome.becameReady env => futureWaitPreShared sys env sf
      | WaitOutcome.timedOut => sf.state.isSome) = sf.state.isSome := rfl

theorem sharedFutureWaitFor_deferred (impl : FuturesImpl) (sys env : FutureSys R) (sf : SharedFuture R) (s : StateId)
    (st : SharedState R) (g : Deferred R) (hf : sf.state = some s) (hl : sys.find? s = some st)
    (hg : st.result = Stored.deferred g) :
    MemberSpec.run (sharedFutureWaitFor (R := R) impl) (sys, sf) (WaitOutcome.becameReady env) =
      Except.ok ((sys, sf), FutureStatus.deferred) := by
  simp only [sharedFutureWaitFor, MemberSpec.guarded, sharedFutureWaitFor_pre_ready,
    futureWaitPreShared_of_state sys env sf s hf (waitEnvOk_deferred sys env s st g hl hg), ite_true, hf]
  rw [timedWaitStep_deferred sys s st g hl hg _]

/-- [futures.shared.future]/26: when the state became ready, `wait_for`
returns `ready`. -/
theorem sharedFutureWaitFor_ready (impl : FuturesImpl) (sys env : FutureSys R) (sf : SharedFuture R) (s : StateId)
    (st : SharedState R) (v : R) (hf : sf.state = some s) (hl : sys.find? s = some st)
    (hr : st.result = Stored.value v) (hle : env.find? s = some st) :
    MemberSpec.run (sharedFutureWaitFor (R := R) impl) (sys, sf) (WaitOutcome.becameReady env) =
      Except.ok ((env, sf), FutureStatus.ready) := by
  have he : FutureSys.waitEnvOk sys env s = true := by
    simp [FutureSys.waitEnvOk, hl, hr, SharedState.isDeferred, Stored.isDeferred, SharedState.isReady,
      Stored.isReady, hle]
  simp only [sharedFutureWaitFor, MemberSpec.guarded, sharedFutureWaitFor_pre_ready,
    futureWaitPreShared_of_state sys env sf s hf he, ite_true, hf]
  rw [timedWaitStep_ready sys env s st v hl hr]

/-- [futures.shared.future]/26: on timeout `wait_for` returns `timeout` and
has no effect. -/
theorem sharedFutureWaitFor_timeout (impl : FuturesImpl) (sys : FutureSys R) (sf : SharedFuture R) (s : StateId)
    (hf : sf.state = some s) (st : SharedState R) (hl : sys.find? s = some st) (hnd : st.isDeferred = false) :
    MemberSpec.run (sharedFutureWaitFor (R := R) impl) (sys, sf) WaitOutcome.timedOut =
      Except.ok ((sys, sf), FutureStatus.timeout) := by
  simp only [sharedFutureWaitFor, MemberSpec.guarded, sharedFutureWaitFor_pre_timeout, hf, ite_true, hf]
  rw [timedWaitStep_timeout sys s st hl hnd]
  simp

/-- `template<class Clock, class Duration> future_status wait_until(const chrono::time_point<Clock, Duration>& abs_time) const;`
([futures.shared.future]/28–29): as `wait_for`, with an absolute timeout. -/
def sharedFutureWaitUntil (impl : FuturesImpl) : MemberSpec (FutureSys R × SharedFuture R) (WaitOutcome R) FutureStatus :=
  sharedFutureWaitFor impl

theorem sharedFutureWaitUntil_eq_waitFor (impl : FuturesImpl) (sys : FutureSys R) (sf : SharedFuture R) (w : WaitOutcome R) :
    MemberSpec.run (sharedFutureWaitUntil (R := R) impl) (sys, sf) w =
      MemberSpec.run (sharedFutureWaitFor (R := R) impl) (sys, sf) w := rfl

end CppStd.Threads.Part07
