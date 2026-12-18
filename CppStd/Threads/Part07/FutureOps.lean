import CppStd.Threads.Part07.UniqueFuture

/-!
# [futures.unique.future]/12–16: `get`, `valid` and the waiting functions
-/

namespace CppStd.Threads.Part07

/-- The value returned by `get`: the stored outcome, if the shared state
was ready ([futures.unique.future]/12). -/
abbrev GetResult (R : Type) := Option (Outcome R)

/-- The environment supplied to a waiting function is acceptable
([futures.state]/8): either the shared state holds a deferred function, which
the waiting function evaluates itself, or the environment's system has the
state ready. -/
def FutureSys.waitEnvOk (sys env : FutureSys R) (s : StateId) : Bool :=
  match (sys.find? s).map SharedState.isDeferred with
  | some true => true
  | _ => (env.find? s).map SharedState.isReady == some true

theorem waitEnvOk_deferred (sys env : FutureSys R) (s : StateId) (st : SharedState R) (g : Deferred R)
    (hl : sys.find? s = some st) (hg : st.result = Stored.deferred g) :
    FutureSys.waitEnvOk sys env s = true := by
  simp [FutureSys.waitEnvOk, hl, hg, SharedState.isDeferred, Stored.isDeferred]

theorem waitEnvOk_ready (sys env : FutureSys R) (s : StateId) (st : SharedState R)
    (hl : sys.find? s = some st) (hnd : st.isDeferred = false)
    (he : FutureSys.waitEnvOk sys env s = true) :
    (env.find? s).map SharedState.isReady = some true := by
  simp only [FutureSys.waitEnvOk, hl, hnd, Option.map_some, Bool.not_true, Bool.false_or] at he
  simpa using he

theorem Stored.ofOutcome_hasStored (o : Outcome R) : (Stored.ofOutcome o).hasStored = true := by
  cases o <;> rfl

theorem SharedState.storeAndReady_hasStored (st : SharedState R) (o : Outcome R) :
    (st.storeAndReady o).hasStored = true := by
  cases o <;> simp [SharedState.storeAndReady, SharedState.makeReady, SharedState.markReady,
    SharedState.unblock, SharedState.hasStored, Stored.ofOutcome, Stored.makeReady, Stored.hasStored]

theorem SharedState.storeAndReady_isReady (st : SharedState R) (o : Outcome R) :
    (st.storeAndReady o).isReady = true := by
  cases o <;> simp [SharedState.storeAndReady, SharedState.makeReady, SharedState.markReady,
    SharedState.unblock, SharedState.isReady, Stored.ofOutcome, Stored.makeReady, Stored.isReady]

theorem waitEnvOk_none (sys env : FutureSys R) (s : StateId) (hl : sys.find? s = none)
    (he : FutureSys.waitEnvOk sys env s = true) :
    (env.find? s).map SharedState.isReady = some true := by
  simp only [FutureSys.waitEnvOk, hl, Option.map_none] at he
  simpa using he

theorem finishWait_ready (t : ThreadId) (sys env : FutureSys R) (s : StateId)
    (he : FutureSys.waitEnvOk sys env s = true) :
    ((FutureSys.finishWait t sys s (WaitOutcome.becameReady env)).find? s).map SharedState.isReady = some true := by
  cases hl : sys.find? s with
  | none =>
    simp only [FutureSys.finishWait, hl, FutureSys.finishTimedWait]
    exact waitEnvOk_none sys env s hl he
  | some st =>
    cases hr : st.result with
    | deferred g =>
      simp only [FutureSys.finishWait, hl, hr, FutureSys.modify_find? _ _ _ _ hl, Option.map_some]
      simpa using SharedState.storeAndReady_isReady st (g t)
    | _ =>
      have hnd : st.isDeferred = false := by show st.result.isDeferred = false; rw [hr]; rfl
      simp only [FutureSys.finishWait, hl, hr, FutureSys.finishTimedWait]
      exact waitEnvOk_ready sys env s st hl hnd he

/-- [futures.unique.future]/14, /12: the effect of `wait` followed by the
retrieval of the stored result and the release of the shared state performed by
`get`. -/
def FutureSys.waitAndGet (t : ThreadId) (sys env : FutureSys R) (s : StateId) : FutureSys R × GetResult R :=
  let sys' := FutureSys.finishWait t sys s (WaitOutcome.becameReady env)
  ((sys'.release s).1, (sys'.find? s).bind (fun st => st.result.readyOutcome))

theorem waitAndGet_release (t : ThreadId) (sys env : FutureSys R) (s : StateId) :
    ((FutureSys.waitAndGet t sys env s).1).refCount s =
      (FutureSys.finishWait t sys s (WaitOutcome.becameReady env)).refCount s - 1 :=
  FutureSys.release_givesUpReference _ s

/-- `bool valid() const noexcept;` ([futures.unique.future]/13): returns true
only if `*this` refers to a shared state. -/
def futureValid : MemberSpec (FutureSys R × Future R) Unit Bool :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, f) _ => ((sys, f), f.state.isSome))
    (effects := fun _ _ sys' r => (r = true ↔ sys'.2.state.isSome = true) ∧ sys'.2.state = sys'.2.state)
    (h := fun _ _ => ⟨Iff.rfl, rfl⟩)
    (hexp := fun _ _ => trivial)

/-- [futures.unique.future]/13: `valid()` returns true exactly when the
future refers to a shared state, and it has no effect. -/
theorem futureValid_iff (sys : FutureSys R) (f : Future R) :
    MemberSpec.run futureValid (sys, f) () = Except.ok ((sys, f), f.state.isSome) ∧
      ∀ (sys' : FutureSys R) (f' : Future R) (r : Bool),
        MemberSpec.run futureValid (sys, f) () = Except.ok ((sys', f'), r) →
          (r = true ↔ f.state.isSome = true) ∧ sys' = sys ∧ f' = f := by
  refine ⟨by unfold futureValid MemberSpec.total; rfl, fun sys' f' r h => ?_⟩
  have h0 : (Except.ok ((sys, f), f.state.isSome) : Except Exception ((FutureSys R × Future R) × Bool)) =
      Except.ok ((sys', f'), r) := h
  injection h0 with hp
  injection hp with h1 h2
  rw [← h2]
  injection h1 with ha hb
  rw [← ha, ← hb]
  exact ⟨Iff.rfl, rfl, rfl⟩

/-- The precondition of the waiting functions of `future`
([futures.unique.future]/14–16, /3): `*this` refers to a shared state, and
the environment supplied to the model is acceptable for that state. -/
def futureWaitPre (sys env : FutureSys R) (f : Future R) : Bool :=
  match f.state with
  | some s => FutureSys.waitEnvOk sys env s
  | none => false

theorem futureWaitPre_of_state (sys env : FutureSys R) (f : Future R) (s : StateId) (hf : f.state = some s)
    (he : FutureSys.waitEnvOk sys env s = true) : futureWaitPre sys env f = true := by
  simp only [futureWaitPre, hf, he]

theorem futureWaitPre_noState (sys env : FutureSys R) (f : Future R) (hf : f.state = none) :
    futureWaitPre sys env f = false := by rw [futureWaitPre, hf]

theorem futureWaitPre_true_iff (sys env : FutureSys R) (f : Future R) :
    futureWaitPre sys env f = true ↔ ∃ s, f.state = some s ∧ FutureSys.waitEnvOk sys env s = true := by
  cases hs : f.state with
  | none => simp [futureWaitPre, hs]
  | some s => simp [futureWaitPre, hs]

/-- `void wait() const;` ([futures.unique.future]/14): a non-timed waiting
function on the shared state referred to by `*this`; blocks until that state
is ready. Calling it on a future with no shared state is undefined; the
model throws the recommended `future_error(no_state)`. -/
def futureWait (impl : FuturesImpl) (t : ThreadId) : MemberSpec (FutureSys R × Future R) (FutureSys R) Unit :=
  MemberSpec.guarded
    (pre := fun (sys, f) env => futureWaitPre sys env f)
    (e := fun _ _ => promiseError impl FutureErrc.no_state)
    (f := fun (sys, f) env =>
      match f.state with
      | some s => ((FutureSys.finishWait t sys s (WaitOutcome.becameReady env), f), ())
      | none => ((sys, f), ()))
    (effects := fun (sys, f) env (sys', _) _ =>
      match f.state with
      | some s => sys' = FutureSys.finishWait t sys s (WaitOutcome.becameReady env) ∧
        (sys'.find? s).map SharedState.isReady = some true
      | none => sys' = sys)
    (mayThrow := fun _ _ _ => True)
    (h := by
      intro (sys, f) env hpre
      dsimp only at hpre ⊢
      obtain ⟨s, hs, he⟩ := futureWaitPre_true_iff sys env f |>.mp hpre
      simp only [hs]
      refine ⟨?_, finishWait_ready t sys env s he⟩ <;> simp)
    (hth := fun _ _ _ => trivial)

/-- [futures.unique.future]/14, [futures.state]/8: after `wait` returns the
shared state referred to by `*this` is ready. -/
theorem futureWait_ready (impl : FuturesImpl) (t : ThreadId) (sys env : FutureSys R) (f : Future R) (s : StateId)
    (hf : f.state = some s) (he : FutureSys.waitEnvOk sys env s = true) :
    MemberSpec.run (futureWait (R := R) impl t) (sys, f) env =
      Except.ok ((FutureSys.finishWait t sys s (WaitOutcome.becameReady env), f), ()) ∧
      ((FutureSys.finishWait t sys s (WaitOutcome.becameReady env)).find? s).map SharedState.isReady = some true := by
  refine ⟨?_, finishWait_ready t sys env s he⟩
  simp only [futureWait, MemberSpec.guarded, futureWaitPre_of_state sys env f s hf he, hf, ite_true]

/-- [futures.state]/8: `wait` on a shared state holding a deferred function
evaluates that function on the calling thread and makes the state ready with
its result. -/
theorem futureWait_deferred (impl : FuturesImpl) (t : ThreadId) (sys env : FutureSys R) (f : Future R) (s : StateId)
    (st : SharedState R) (g : Deferred R) (hf : f.state = some s) (hl : sys.find? s = some st)
    (hg : st.result = Stored.deferred g) :
    MemberSpec.run (futureWait (R := R) impl t) (sys, f) env =
      Except.ok ((sys.modify s (fun _ => st.storeAndReady (g t)), f), ()) := by
  rw [(futureWait_ready impl t sys env f s hf (waitEnvOk_deferred sys env s st g hl hg)).1,
    finishWait_deferred t sys s st g hl hg _]

/-- [futures.unique.future]/14, /3: `wait` on a future without shared state
is undefined; the model reports the recommended `no_state` error. -/
theorem futureWait_noState (impl : FuturesImpl) (t : ThreadId) (sys env : FutureSys R) (f : Future R)
    (hf : f.state = none) :
    MemberSpec.run (futureWait (R := R) impl t) (sys, f) env =
      Except.error (promiseError impl FutureErrc.no_state) := by
  simp only [futureWait, MemberSpec.guarded, futureWaitPre_noState sys env f hf]
  simp

/-- [futures.unique.future]/15: one step of a timed waiting function: a
deferred shared state is left untouched and reported as `deferred`; otherwise
the environment's system is adopted if the state became ready and the state is
unchanged on timeout. -/
def FutureSys.timedWaitStep (sys : FutureSys R) (s : StateId) (w : WaitOutcome R) : FutureSys R × FutureStatus :=
  match sys.find? s with
  | some st => if st.isDeferred then (sys, FutureStatus.deferred)
              else (FutureSys.finishTimedWait sys s w, waitStatus st w)
  | none => (sys, FutureStatus.timeout)

theorem timedWaitStep_deferred (sys : FutureSys R) (s : StateId) (st : SharedState R) (g : Deferred R)
    (hl : sys.find? s = some st) (hg : st.result = Stored.deferred g) (w : WaitOutcome R) :
    FutureSys.timedWaitStep sys s w = (sys, FutureStatus.deferred) := by
  simp only [FutureSys.timedWaitStep, hl, hg, SharedState.isDeferred, Stored.isDeferred, if_true]

theorem timedWaitStep_ready (sys env : FutureSys R) (s : StateId) (st : SharedState R) (v : R)
    (hl : sys.find? s = some st) (hr : st.result = Stored.value v) :
    FutureSys.timedWaitStep sys s (WaitOutcome.becameReady env) = (env, FutureStatus.ready) := by
  simp [FutureSys.timedWaitStep, hl, hr, SharedState.isDeferred, Stored.isDeferred,
    FutureSys.finishTimedWait, waitStatus]

theorem timedWaitStep_timeout (sys : FutureSys R) (s : StateId) (st : SharedState R)
    (hl : sys.find? s = some st) (hnd : st.isDeferred = false) :
    FutureSys.timedWaitStep sys s WaitOutcome.timedOut = (sys, FutureStatus.timeout) := by
  simp [FutureSys.timedWaitStep, hl, hnd, FutureSys.finishTimedWait, waitStatus]

/-- `template<class Rep, class Period> future_status wait_for(const chrono::duration<Rep, Period>& rel_time) const;`
([futures.unique.future]/15): a timed waiting function; returns `deferred`
if the shared state holds a deferred function (with no effect), `ready` if the
state is ready when it returns, and `timeout` if the timeout expired. -/
def futureWaitFor (impl : FuturesImpl) : MemberSpec (FutureSys R × Future R) (WaitOutcome R) FutureStatus :=
  MemberSpec.guarded
    (pre := fun (sys, f) w =>
      match w with
      | WaitOutcome.becameReady env => futureWaitPre sys env f
      | WaitOutcome.timedOut => f.state.isSome)
    (e := fun _ _ => promiseError impl FutureErrc.no_state)
    (f := fun (sys, f) w =>
      match f.state with
      | some s =>
        let r := FutureSys.timedWaitStep sys s w
        ((r.1, f), r.2)
      | none => ((sys, f), FutureStatus.timeout))
    (effects := fun (sys, f) w (sys', _) r =>
      match f.state with
      | some s => sys' = (FutureSys.timedWaitStep sys s w).1 ∧ r = (FutureSys.timedWaitStep sys s w).2
      | none => sys' = sys ∧ r = FutureStatus.timeout)
    (mayThrow := fun _ _ _ => True)
    (h := by
      intro (sys, f) w hpre
      dsimp only at hpre ⊢
      cases w with
      | becameReady env =>
        obtain ⟨s, hs, he⟩ := futureWaitPre_true_iff sys env f |>.mp hpre
        simp only [hs]
        exact ⟨trivial, trivial⟩
      | timedOut =>
        cases hs : f.state with
        | none => rw [hs] at hpre; simp at hpre
        | some s =>
          simp only [hs]
          exact ⟨trivial, trivial⟩)
    (hth := fun _ _ _ => trivial)

theorem futureWaitFor_pre_ready (sys env : FutureSys R) (f : Future R) :
    (match WaitOutcome.becameReady env with
      | WaitOutcome.becameReady env => futureWaitPre sys env f
      | WaitOutcome.timedOut => f.state.isSome) = futureWaitPre sys env f := rfl

theorem futureWaitFor_pre_timeout (sys : FutureSys R) (f : Future R) :
    (match WaitOutcome.timedOut with
      | WaitOutcome.becameReady env => futureWaitPre sys env f
      | WaitOutcome.timedOut => f.state.isSome) = f.state.isSome := rfl

/-- [futures.unique.future]/15: `wait_for` on a shared state holding a
deferred function returns `deferred` and has no effect. -/
theorem futureWaitFor_deferred (impl : FuturesImpl) (sys env : FutureSys R) (f : Future R) (s : StateId)
    (st : SharedState R) (g : Deferred R) (hf : f.state = some s) (hl : sys.find? s = some st)
    (hg : st.result = Stored.deferred g) :
    MemberSpec.run (futureWaitFor (R := R) impl) (sys, f) (WaitOutcome.becameReady env) =
      Except.ok ((sys, f), FutureStatus.deferred) := by
  simp [futureWaitFor, MemberSpec.guarded, futureWaitFor_pre_ready,
    futureWaitPre_of_state sys env f s hf (waitEnvOk_deferred sys env s st g hl hg), hf, ite_true]
  rw [timedWaitStep_deferred sys s st g hl hg _]
  simp

/-- [futures.unique.future]/15: when the state became ready, `wait_for`
returns `ready` and the system is the environment's. -/
theorem futureWaitFor_ready (impl : FuturesImpl) (sys env : FutureSys R) (f : Future R) (s : StateId)
    (st : SharedState R) (v : R) (hf : f.state = some s) (hl : sys.find? s = some st)
    (hr : st.result = Stored.value v) (he : FutureSys.waitEnvOk sys env s = true) :
    MemberSpec.run (futureWaitFor (R := R) impl) (sys, f) (WaitOutcome.becameReady env) =
      Except.ok ((env, f), FutureStatus.ready) := by
  simp [futureWaitFor, MemberSpec.guarded, futureWaitFor_pre_ready, futureWaitPre_of_state sys env f s hf he, hf, ite_true]
  rw [timedWaitStep_ready sys env s st v hl hr]
  simp

/-- [futures.unique.future]/15: on timeout `wait_for` returns `timeout` and
has no effect. -/
theorem futureWaitFor_timeout (impl : FuturesImpl) (sys : FutureSys R) (f : Future R) (s : StateId)
    (hf : f.state = some s) (st : SharedState R) (hl : sys.find? s = some st) (hnd : st.isDeferred = false) :
    MemberSpec.run (futureWaitFor (R := R) impl) (sys, f) WaitOutcome.timedOut =
      Except.ok ((sys, f), FutureStatus.timeout) := by
  simp [futureWaitFor, MemberSpec.guarded, futureWaitFor_pre_timeout, hf, ite_true]
  rw [timedWaitStep_timeout sys s st hl hnd]
  simp

/-- `template<class Clock, class Duration> future_status wait_until(const chrono::time_point<Clock, Duration>& abs_time) const;`
([futures.unique.future]/16): behaves like `wait_for` with an absolute
timeout; the two overloads differ only in the time argument, which the
model takes as the observed `WaitOutcome`. -/
def futureWaitUntil (impl : FuturesImpl) : MemberSpec (FutureSys R × Future R) (WaitOutcome R) FutureStatus :=
  futureWaitFor impl

theorem futureWaitUntil_eq_waitFor (impl : FuturesImpl) (sys : FutureSys R) (f : Future R) (w : WaitOutcome R) :
    MemberSpec.run (futureWaitUntil (R := R) impl) (sys, f) w =
      MemberSpec.run (futureWaitFor (R := R) impl) (sys, f) w := rfl

/-- `R get();` ([futures.unique.future]/12): a non-timed waiting function on
the shared state of `*this`; when it is ready, retrieves the stored value
(moved, for the primary template), releases the shared state and destroys
`*this` (postcondition `valid() == false`). Throws the stored exception. On
an invalid future the behaviour is undefined. -/
def futureGet (impl : FuturesImpl) (t : ThreadId) : MemberSpec (FutureSys R × Future R) (FutureSys R) (GetResult R) :=
  MemberSpec.guarded
    (pre := fun (sys, f) env => futureWaitPre sys env f)
    (e := fun _ _ => promiseError impl FutureErrc.no_state)
    (f := fun (sys, f) env =>
      match f.state with
      | some s =>
        let r := FutureSys.waitAndGet t sys env s
        ((r.1, ⟨none⟩), r.2)
      | none => ((sys, f), none))
    (effects := fun (sys, f) env (sys', f') r =>
      match f.state with
      | some s =>
        sys' = (FutureSys.finishWait t sys s (WaitOutcome.becameReady env)).releaseIf (some s) ∧
        f' = ⟨none⟩ ∧
        r = ((FutureSys.finishWait t sys s (WaitOutcome.becameReady env)).find? s).bind (fun st => st.result.readyOutcome) ∧
        ((FutureSys.finishWait t sys s (WaitOutcome.becameReady env)).find? s).map SharedState.isReady = some true
      | none => sys' = sys ∧ f' = f ∧ r = none)
    (mayThrow := fun (sys, f) env _ =>
      futureWaitPre sys env f = false ∨
      ∃ p, ((FutureSys.finishWait t sys (f.state.getD 0) (WaitOutcome.becameReady env)).find? (f.state.getD 0)).map (fun st => st.result) = some (Stored.exception p))
    (h := by
      intro (sys, f) env hpre
      dsimp only at hpre ⊢
      obtain ⟨s, hs, he⟩ := futureWaitPre_true_iff sys env f |>.mp hpre
      simp only [hs, FutureSys.waitAndGet]
      refine ⟨rfl, ?_, ?_, finishWait_ready t sys env s he⟩ <;> first | rfl | simp)
    (hth := by
      intro (sys, f) env hpre
      dsimp only at hpre ⊢
      exact Or.inl hpre)

/-- [futures.unique.future]/12: `get` on a ready shared state holding the
value `v` returns `v`, releases the shared state and leaves `valid() == false`. -/
theorem futureGet_value (impl : FuturesImpl) (t : ThreadId) (sys env : FutureSys R) (f : Future R) (s : StateId)
    (st : SharedState R) (v : R) (hf : f.state = some s) (hl : sys.find? s = some st)
    (hr : st.result = Stored.value v) (hle : env.find? s = some st) :
    MemberSpec.run (futureGet (R := R) impl t) (sys, f) env =
      Except.ok (((env.release s).1, ⟨none⟩), some (Outcome.value v)) := by
  have he : FutureSys.waitEnvOk sys env s = true := by
    simp only [FutureSys.waitEnvOk, hl, hr, SharedState.isDeferred, Stored.isDeferred, Bool.not_true]
    simp [SharedState.isDeferred, Stored.isDeferred, hr, SharedState.isReady, Stored.isReady, hle]
  simp only [futureGet, MemberSpec.guarded, futureWaitPre_of_state sys env f s hf he, hf, ite_true]
  simp only [FutureSys.waitAndGet, FutureSys.releaseIf]
  rw [finishWait_becameReady t sys s st hl (by show st.result.isDeferred = false; rw [hr]; rfl) env]
  simp only [hle, Option.bind_some, hr, Stored.readyOutcome]

/-- [futures.unique.future]/12, [futures.state]/9: `get` rethrows the
exception stored in the shared state. -/
theorem futureGet_exception (impl : FuturesImpl) (t : ThreadId) (sys env : FutureSys R) (f : Future R) (s : StateId)
    (st : SharedState R) (p : ExceptionPtr) (hf : f.state = some s) (hl : sys.find? s = some st)
    (hr : st.result = Stored.exception p) (hle : env.find? s = some st) :
    MemberSpec.run (futureGet (R := R) impl t) (sys, f) env =
      Except.ok (((env.release s).1, ⟨none⟩), some (Outcome.exception p)) := by
  have he : FutureSys.waitEnvOk sys env s = true := by
    simp only [FutureSys.waitEnvOk, hl, hr, SharedState.isDeferred, Stored.isDeferred, Bool.not_true]
    simp [SharedState.isDeferred, Stored.isDeferred, hr, SharedState.isReady, Stored.isReady, hle]
  simp only [futureGet, MemberSpec.guarded, futureWaitPre_of_state sys env f s hf he, hf, ite_true]
  simp only [FutureSys.waitAndGet, FutureSys.releaseIf]
  rw [finishWait_becameReady t sys s st hl (by show st.result.isDeferred = false; rw [hr]; rfl) env]
  simp only [hle, Option.bind_some, hr, Stored.readyOutcome]

/-- [futures.unique.future]/12, /3: `get` on a future without shared state is
undefined; the model reports the recommended `no_state` error. -/
theorem futureGet_noState (impl : FuturesImpl) (t : ThreadId) (sys env : FutureSys R) (f : Future R)
    (hf : f.state = none) :
    MemberSpec.run (futureGet (R := R) impl t) (sys, f) env =
      Except.error (promiseError impl FutureErrc.no_state) := by
  simp only [futureGet, MemberSpec.guarded, futureWaitPre_noState sys env f hf]
  simp

end CppStd.Threads.Part07
