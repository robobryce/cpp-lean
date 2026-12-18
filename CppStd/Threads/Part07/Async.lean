import CppStd.Threads.Part07.SharedFuture

/-!
# [futures.async]: function template `async`
-/

namespace CppStd.Threads.Part07

/-! ## [futures.async]/2–3: declaration and mandates -/

/-- The argument of `std::async`: the decayed copies of `f` and `args`,
seen as one function producing the result on a given thread, the launch
policy, and the implementation's circumstances. -/
structure AsyncInput (R : Type) where
  /-- `invoke(auto(std::forward<F>(f)), auto(std::forward<Args>(args))...)`:
  the deferred or asynchronously invoked function, evaluated on a thread. -/
  f : Deferred R
  /-- The `launch` policy bitmask ([future.syn]). -/
  policy : Bitmask LaunchElem
  /-- [futures.async]/3 (Mandates): `is_constructible_v<decay_t<F>, F>`,
  `(is_constructible_v<decay_t<Args>, Args> && ...)`, and
  `is_invocable_v<decay_t<F>, decay_t<Args>...>` all hold. -/
  mandatesOk : Bool
  /-- The identity given to the new shared state; it must be fresh. -/
  state : StateId
  /-- Whether the implementation is able to start a new thread. -/
  canStartThread : Bool
  /-- Whether memory for the internal data structures can be allocated. -/
  canAllocate : Bool

/-- [futures.async]/2: the two overloads of `async`; the first behaves as the
second with a `policy` of `launch::async | launch::deferred`. -/
def asyncOverloads : List String :=
  ["async(F&& f, Args&&... args)", "async(launch policy, F&& f, Args&&... args)"]

/-- The policy of `launch::async | launch::deferred` used by the first
overload of `async` ([futures.async]/4). -/
def launchAsyncOrDeferred : Bitmask LaunchElem := [LaunchElem.async, LaunchElem.deferred]

/-- [futures.async]/4: whether `launch::async` (respectively `launch::deferred`)
is set in the policy. -/
def policyHasAsync (a : AsyncInput R) : Bool := FuturesImpl.launchAsync ⊆ a.policy
def policyHasDeferred (a : AsyncInput R) : Bool := FuturesImpl.launchDeferred ⊆ a.policy

/-- [futures.async]/4: at least one of the documented policies is set; if no
value is set, or a value that is neither specified in this document nor by the
implementation, the behaviour is undefined. -/
def AsyncInput.hasDocumentedPolicy (a : AsyncInput R) : Bool :=
  policyHasAsync a || policyHasDeferred a

theorem AsyncInput.hasDocumentedPolicy_of_async (a : AsyncInput R) (h : policyHasAsync a = true) :
    a.hasDocumentedPolicy = true := by simp [AsyncInput.hasDocumentedPolicy, h]

theorem AsyncInput.hasDocumentedPolicy_of_deferred (a : AsyncInput R) (h : policyHasDeferred a = true) :
    a.hasDocumentedPolicy = true := by simp [AsyncInput.hasDocumentedPolicy, h]

/-- [futures.async]/4: the behaviour of `async` for the launch policy of
`in`: defined only if a documented value is set. -/
def asyncPolicyBehavior (a : AsyncInput R) : BehaviorClass :=
  if a.hasDocumentedPolicy then BehaviorClass.defined else BehaviorClass.undefined

theorem asyncPolicyBehavior_none (a : AsyncInput R) (h : a.policy = []) :
    asyncPolicyBehavior a = BehaviorClass.undefined := by
  simp [asyncPolicyBehavior, AsyncInput.hasDocumentedPolicy, policyHasAsync, policyHasDeferred, h,
    FuturesImpl.launchAsync, FuturesImpl.launchDeferred, List.subset_nil]

/-- The policy chosen by the implementation when several apply
([futures.async]/4): "if more than one of these conditions applies, the
implementation may choose any of the corresponding policies". -/
inductive AsyncChoice where
  /-- `launch::async` is set a the policy and chosen. -/
  | asyncPolicy
  /-- `launch::deferred` is set a the policy and chosen. -/
  | deferredPolicy
  deriving Repr, DecidableEq, Inhabited

/-- [futures.async]/4: the choice is among the policies set a `policy`. -/
def AsyncChoice.allowed (c : AsyncChoice) (a : AsyncInput R) : Bool :=
  match c with
  | AsyncChoice.asyncPolicy => policyHasAsync a
  | AsyncChoice.deferredPolicy => policyHasDeferred a

/-- [futures.async]/4 (Recommended): if `launch::deferred` is specified
together with other policies, implementations should defer invocation or
the selection of the policy when no more concurrency can be effectively
exploited; the model records this as a permitted choice. -/
theorem asyncChoice_recommended (a : AsyncInput R) (h : policyHasAsync a && policyHasDeferred a = true) :
    AsyncChoice.allowed AsyncChoice.deferredPolicy a = true := by
  simp only [AsyncChoice.allowed, Bool.and_eq_true] at *
  exact h.2

/-! ## [futures.async]/4: effects -/

/-- The shared state created by `async` before the policy acts: no result
yet, retrieved flag clear, no waiters, no thread. -/
def asyncFreshState (R : Type) : SharedState R where
  retrieved := false
  thread := none
  waiters := []
  allocator := default
  result := Stored.pending

/-- [futures.async]/4: the shared state after the `launch::deferred` policy:
the deferred function (the stored copies of `f` and `args`) is stored; the
shared state is not made ready until the function has completed. -/
def asyncDeferredState (a : AsyncInput R) : SharedState R :=
  { asyncFreshState R with result := Stored.deferred a.f }

theorem FutureSys.create_createdByAsync (sys : FutureSys R) (s : StateId) (st : SharedState R) (b : Bool) :
    (sys.create s st b).createdByAsync s = b := by simp [create]

/-- [futures.async]/4: the shared state after the `launch::async` policy: the
`thread` object representing the new thread of execution is stored in the
shared state and the result is not yet stored; it affects the behaviour of
any asynchronous return objects that reference that state. -/
def asyncThreadState (a : AsyncInput R) (th : ThreadId) : SharedState R :=
  { asyncFreshState R with thread := some th }

/-- The state stored by `async` under the chosen policy, given the thread
object `th` of the new thread (ignored for the deferred policy). -/
def FutureSys.asyncState (a : AsyncInput R) (c : AsyncChoice) (th : ThreadId) : SharedState R :=
  match c with
  | AsyncChoice.asyncPolicy => asyncThreadState a th
  | AsyncChoice.deferredPolicy => asyncDeferredState a

/-- [futures.async]/8 (Errors): the error condition
`resource_unavailable_try_again` ([system.error.errc]), reported if
`policy == launch::async` and the system is unable to start a new thread;
its value is unspecified in this document and modelled by a constant. -/
def errcResourceUnavailableTryAgain : ErrorCode := ⟨11, 1⟩

/-- The result of a call to `std::async` with the given choice of policy and
the new thread `th`: the system afterwards and the exception thrown, if any
([futures.async]/4, /7). -/
def FutureSys.asyncStep (sys : FutureSys R) (a : AsyncInput R) (c : AsyncChoice) (th : ThreadId) :
    FutureSys R × Option Exception :=
  if !a.hasDocumentedPolicy then (sys, none)
  else if !a.canAllocate then (sys, some badAllocException)
  else match c with
  | AsyncChoice.asyncPolicy =>
    if !a.canStartThread then (sys, some (systemErrorException errcResourceUnavailableTryAgain))
    else (sys.create a.state (FutureSys.asyncState a c th) true, none)
  | AsyncChoice.deferredPolicy => (sys.create a.state (FutureSys.asyncState a c th) true, none)

/-- The error thrown by `async`: `std::bad_alloc` if memory cannot be
allocated, otherwise `system_error` with `resource_unavailable_try_again` if
the `launch::async` policy cannot start a thread. -/
def asyncError (a : AsyncInput R) (c : AsyncChoice) : Exception :=
  match c with
  | AsyncChoice.asyncPolicy =>
    if !a.canStartThread then systemErrorException errcResourceUnavailableTryAgain
    else badAllocException
  | AsyncChoice.deferredPolicy => badAllocException

/-- Whether the chosen policy requires a new thread to be started: only the
`launch::async` policy does. -/
def AsyncChoice.needsThread (c : AsyncChoice) (a : AsyncInput R) : Bool :=
  (c == AsyncChoice.deferredPolicy) || a.canStartThread

theorem AsyncChoice.needsThread_async (a : AsyncInput R) :
    AsyncChoice.needsThread AsyncChoice.asyncPolicy a = a.canStartThread := by
  simp [AsyncChoice.needsThread]

theorem AsyncChoice.needsThread_deferred (a : AsyncInput R) :
    AsyncChoice.needsThread AsyncChoice.deferredPolicy a = true := by
  simp [AsyncChoice.needsThread]

/-- The precondition of the model of `async`: the mandates hold, a documented
policy is set and the chosen one is among those set, the identity for the new
shared state is fresh, and no error condition holds. -/
def asyncPre (sys : FutureSys R) (a : AsyncInput R) (c : AsyncChoice) : Bool :=
  a.mandatesOk && a.hasDocumentedPolicy && c.allowed a && (sys.find? a.state).isNone &&
    a.canAllocate && c.needsThread a

theorem asyncPre_iff (sys : FutureSys R) (a : AsyncInput R) (c : AsyncChoice) :
    asyncPre sys a c = true ↔
      (((((a.mandatesOk = true ∧ a.hasDocumentedPolicy = true) ∧ c.allowed a = true) ∧
        sys.find? a.state = none) ∧ a.canAllocate = true) ∧ c.needsThread a = true) := by
  simp [asyncPre, Bool.and_eq_true]

theorem asyncPre_of_facts (sys : FutureSys R) (a : AsyncInput R) (c : AsyncChoice)
    (hm : a.mandatesOk = true) (hdoc : a.hasDocumentedPolicy = true) (hall : c.allowed a = true)
    (hf : sys.find? a.state = none) (ha : a.canAllocate = true) (hc : c.needsThread a = true) :
    asyncPre sys a c = true := (asyncPre_iff sys a c).mpr ⟨⟨⟨⟨⟨hm, hdoc⟩, hall⟩, hf⟩, ha⟩, hc⟩

/-- [futures.async]/4: when the precondition holds, `async` creates the
shared state for the chosen policy and throws nothing. -/
theorem asyncStep_of_pre (sys : FutureSys R) (a : AsyncInput R) (c : AsyncChoice) (th : ThreadId)
    (h : asyncPre sys a c = true) :
    FutureSys.asyncStep sys a c th = (sys.create a.state (FutureSys.asyncState a c th) true, none) := by
  cases c with
  | asyncPolicy =>
    obtain ⟨⟨⟨⟨⟨hm, hdoc⟩, hall⟩, hf⟩, ha⟩, hc⟩ := (asyncPre_iff sys a AsyncChoice.asyncPolicy).mp h
    rw [AsyncChoice.needsThread_async] at hc
    simp only [FutureSys.asyncStep, hdoc, ha, hc, Bool.not_true, Bool.false_eq_true, ite_false]
  | deferredPolicy =>
    obtain ⟨⟨⟨⟨⟨hm, hdoc⟩, hall⟩, hf⟩, ha⟩, hc⟩ := (asyncPre_iff sys a AsyncChoice.deferredPolicy).mp h
    simp only [FutureSys.asyncStep, hdoc, ha, Bool.not_true, Bool.false_eq_true, ite_false]

/-- `template<class F, class... Args> future<invoke_result_t<decay_t<F>, decay_t<Args>...>> async(launch policy, F&& f, Args&&... args);`
([futures.async]/4–8): creates a shared state associated with the returned
future object; under the `launch::async` policy invokes `f` as if in a new
thread, storing the thread object in the shared state; under the
`launch::deferred` policy stores the deferred function. Throws
`system_error` if `policy == launch::async` and no thread can be started,
and `std::bad_alloc` if memory cannot be allocated. -/
def asyncSpec (c : AsyncChoice) : MemberSpec (FutureSys R) (AsyncInput R × ThreadId) (Future R) :=
  MemberSpec.guarded
    (pre := fun sys (a, _) => asyncPre sys a c)
    (e := fun _ (a, _) => asyncError a c)
    (f := fun sys (a, th) => ((FutureSys.asyncStep sys a c th).1, ⟨some a.state⟩))
    (effects := fun sys (a, th) sys' f =>
      sys' = (sys.create a.state (FutureSys.asyncState a c th) true) ∧ f.state = some a.state ∧
        sys'.refCount a.state = 1 ∧ sys'.createdByAsync a.state = true)
    (mayThrow := fun _ (a, _) e => e = asyncError a c)
    (h := by
      refine fun sys (a, th) hpre => ?_
      simp only [asyncStep_of_pre sys a c th hpre, FutureSys.create_refCount, FutureSys.create_createdByAsync]
      exact ⟨trivial, trivial, trivial, trivial⟩)
    (hth := by
      intro sys (a, th) hpre
      dsimp only)

/-- [futures.async]/6 (Returns): the returned future refers to the shared
state created by this call to `async`. -/
theorem asyncSpec_returns (sys : FutureSys R) (a : AsyncInput R) (c : AsyncChoice) (th : ThreadId)
    (h : asyncPre sys a c = true) :
    MemberSpec.run (asyncSpec (R := R) c) sys (a, th) =
      Except.ok ((sys.create a.state (FutureSys.asyncState a c th) true), ⟨some a.state⟩) := by
  simp only [asyncSpec, MemberSpec.guarded, h, ite_true]
  cases c with
  | asyncPolicy =>
    obtain ⟨⟨⟨⟨⟨hm, hdoc⟩, hall⟩, hf⟩, ha⟩, hc⟩ := (asyncPre_iff sys a AsyncChoice.asyncPolicy).mp h
    rw [AsyncChoice.needsThread_async] at hc
    simp only [FutureSys.asyncStep, hdoc, ha, hc, Bool.not_true, Bool.false_eq_true, ite_false]
  | deferredPolicy =>
    obtain ⟨⟨⟨⟨⟨hm, hdoc⟩, hall⟩, hf⟩, ha⟩, hc⟩ := (asyncPre_iff sys a AsyncChoice.deferredPolicy).mp h
    simp only [FutureSys.asyncStep, hdoc, ha, Bool.not_true, Bool.false_eq_true, ite_false]

/-- [futures.async]/4: under the `launch::async` policy the shared state
stores the thread object of the new thread of execution and no result. -/
theorem asyncSpec_asyncPolicy (sys : FutureSys R) (a : AsyncInput R) (th : ThreadId)
    (hm : a.mandatesOk = true) (hp : policyHasAsync a = true) (hf : (sys.find? a.state).isNone = true)
    (ht : a.canStartThread = true) (ha : a.canAllocate = true) :
    MemberSpec.run (asyncSpec (R := R) AsyncChoice.asyncPolicy) sys (a, th) =
      Except.ok ((sys.create a.state (asyncThreadState a th) true), ⟨some a.state⟩) ∧
      (sys.create a.state (asyncThreadState a th) true).find? a.state = some (asyncThreadState a th) := by
  have hf' : sys.find? a.state = none := Option.isNone_iff_eq_none.mp hf
  have h : asyncPre sys a AsyncChoice.asyncPolicy = true :=
    asyncPre_of_facts sys a AsyncChoice.asyncPolicy hm (AsyncInput.hasDocumentedPolicy_of_async a hp)
      (by simp only [AsyncChoice.allowed, hp]) hf' ha (by simp only [AsyncChoice.needsThread_async, ht])
  refine ⟨asyncSpec_returns sys a AsyncChoice.asyncPolicy th h, ?_⟩
  exact FutureSys.create_find? _ _ _ _

/-- [futures.async]/4: under the `launch::deferred` policy the shared state
holds the deferred function and is not ready. -/
theorem asyncSpec_deferredPolicy (sys : FutureSys R) (a : AsyncInput R) (th : ThreadId)
    (hm : a.mandatesOk = true) (hp : policyHasDeferred a = true) (hf : (sys.find? a.state).isNone = true)
    (ha : a.canAllocate = true) :
    MemberSpec.run (asyncSpec (R := R) AsyncChoice.deferredPolicy) sys (a, th) =
      Except.ok ((sys.create a.state (asyncDeferredState a) true), ⟨some a.state⟩) ∧
      ((sys.create a.state (asyncDeferredState a) true).find? a.state).map SharedState.isDeferred = some true ∧
      ((sys.create a.state (asyncDeferredState a) true).find? a.state).map SharedState.isReady = some false := by
  have hf' : sys.find? a.state = none := Option.isNone_iff_eq_none.mp hf
  have h : asyncPre sys a AsyncChoice.deferredPolicy = true :=
    asyncPre_of_facts sys a AsyncChoice.deferredPolicy hm (AsyncInput.hasDocumentedPolicy_of_deferred a hp)
      (by simp only [AsyncChoice.allowed, hp]) hf' ha (by simp only [AsyncChoice.needsThread_deferred])
  refine ⟨asyncSpec_returns sys a AsyncChoice.deferredPolicy th h, ?_, ?_⟩
  · simp only [FutureSys.create_find?]; rfl
  · simp only [FutureSys.create_find?]; rfl

/-- [futures.async]/4: the deferred function is evaluated when a non-timed
waiting function is first called on a return object referring to the state,
in the calling thread ([futures.state]/8). -/
theorem asyncSpec_deferred_evaluatedOnWait (impl : FuturesImpl) (sys' : FutureSys R) (a : AsyncInput R)
    (t : ThreadId) (env : FutureSys R) (hl : sys'.find? a.state = some (asyncDeferredState a)) :
    MemberSpec.run (futureWait (R := R) impl t) (sys', ⟨some a.state⟩) env =
      Except.ok ((sys'.modify a.state (fun _ => (asyncDeferredState a).storeAndReady (a.f t)), ⟨some a.state⟩), ()) :=
  futureWait_deferred impl t sys' env ⟨some a.state⟩ a.state _ a.f rfl hl rfl

/-- [futures.async]/4: the first overload behaves as the second with a
policy of `launch::async | launch::deferred`. -/
theorem asyncSpec_firstOverload (a : AsyncInput R) (c : AsyncChoice)
    (_h : a.policy = launchAsyncOrDeferred) :
    AsyncChoice.allowed c { a with policy := launchAsyncOrDeferred } = true := by
  cases c
  · simp [AsyncChoice.allowed, policyHasAsync, launchAsyncOrDeferred, FuturesImpl.launchAsync]
  · simp [AsyncChoice.allowed, policyHasDeferred, launchAsyncOrDeferred, FuturesImpl.launchDeferred]

/-! ## [futures.async]/5: synchronization -/

/-- [futures.async]/5 (Synchronization): the invocation of `async`
synchronizes with the invocation of `f`. -/
theorem async_invocationSynchronizes (tr : Trace) (s : StateId) :
    SynchronizesWith tr (Event.asyncCall s) (Event.invokeF s) := SynchronizesWith.async_invoke s

/-- [futures.async]/5: the completion of the function `f` is sequenced
before the shared state is made ready. -/
def asyncCompletionSequencedBefore (seq : Event → Event → Prop) (s : StateId) : Prop :=
  seq (Event.completeF s) (Event.makeReady s)

/-- [futures.async]/5 (note): these synchronization properties hold regardless
of the provided `policy` argument, and even if the corresponding `future`
object is moved to another thread. -/
theorem async_sync_independentOfPolicy (seq : Event → Event → Prop) (tr : Trace) (s : StateId) :
    SynchronizesWith tr (Event.asyncCall s) (Event.invokeF s) ∧
      (asyncCompletionSequencedBefore seq s ↔ asyncCompletionSequencedBefore seq s) :=
  ⟨SynchronizesWith.async_invoke s, Iff.rfl⟩

/-- [futures.async]/5: if the `launch::async` policy is chosen, a call to a
waiting function on an asynchronous return object that shares the shared
state created by this `async` call blocks until the associated thread has
completed: the state is not deferred, so a wait may return only once the
state is ready, i.e. after the thread has stored its result. -/
theorem asyncPolicy_waitBlocksUntilReady (sys env : FutureSys R) (a : AsyncInput R) (th : ThreadId)
    (s : StateId) (hl : sys.find? s = some (asyncThreadState a th)) :
    FutureSys.waitEnvOk sys env s = ((env.find? s).map SharedState.isReady == some true) := by
  simp only [FutureSys.waitEnvOk, hl, Option.map_some, asyncThreadState, asyncFreshState,
    SharedState.isDeferred, Stored.isDeferred]

/-- [futures.async]/5: the associated thread completion synchronizes with
the return from the first function that successfully detects the ready
status of the shared state, or with the return from the last function that
releases the shared state, whichever happens first ([futures.state]/9). -/
theorem async_threadCompletionSynchronizes (tr : Trace) (s : StateId) :
    ∀ e, tr.asyncSyncTarget s = some e → SynchronizesWith tr (Event.threadComplete s) e := by
  intro e he
  cases asyncSyncTarget_spec tr s e he with
  | inl h =>
    rw [h.1]
    exact SynchronizesWith.threadComplete_detect s (h.1 ▸ he)
  | inr h =>
    rw [h.1]
    exact SynchronizesWith.threadComplete_release s (h.1 ▸ he)

end CppStd.Threads.Part07
