import CppStd.Threads.Part07.Promise

/-!
# [futures.promise]/11–21: setting the result
-/

namespace CppStd.Threads.Part07

/-- [futures.promise]/13, /15, /18, /21: the error conditions of the
result-setting members: `promise_already_satisfied` and `no_state`. -/
def promiseSetErrors (impl : FuturesImpl) : List Exception :=
  [promiseError impl FutureErrc.promise_already_satisfied, promiseError impl FutureErrc.no_state]

/-- The argument of `set_value` / `set_value_at_thread_exit` of a promise
whose shared state holds values of type `V` (`R`, `R&` modelled by `R`, or
`void`): the value and the exception (if any) thrown by the constructor
selected to copy or move an object of `R` ([futures.promise]/12, /17). -/
structure SetArg (V : Type) where
  /-- The value `r`. -/
  value : V
  /-- The exception thrown by the copy or move constructor, if any. -/
  ctorException : Option Exception

/-- The effect of a result-setting member of `promise`: stores `o` in the
shared state of `p`, making it ready when `ready` is true (`set_value`,
`set_exception`) or not (`*_at_thread_exit`). A `promise` with no shared
state is unchanged. -/
def Promise.store (ready : Bool) (sys : FutureSys R) (p : Promise R) (o : Outcome R) : FutureSys R :=
  match p.state with
  | some s => sys.modify s (fun st => if ready then st.storeAndReady o else st.storePending o)
  | none => sys

theorem Promise.store_find? (ready : Bool) (sys : FutureSys R) (p : Promise R) (s : StateId)
    (st : SharedState R) (hp : p.state = some s) (hl : sys.find? s = some st) (o : Outcome R) :
    (Promise.store ready sys p o).find? s =
      some (if ready then st.storeAndReady o else st.storePending o) := by
  simp only [Promise.store, hp, FutureSys.modify_find? _ _ _ _ hl]

theorem Promise.store_refCount (ready : Bool) (sys : FutureSys R) (p : Promise R) (o : Outcome R) (s : StateId) :
    (Promise.store ready sys p o).refCount s = sys.refCount s := by
  cases hp : p.state with
  | none => simp [Promise.store, hp]
  | some t => simp only [Promise.store, hp, FutureSys.modify_refCount]

/-- The shared relation of the four result-setting members
([futures.promise]/11, /15, /16, /19): the state `s` of `p` afterwards holds
`o`, ready or not, and the reference counts are unchanged. -/
def PromiseStoreEffects (ready : Bool) (sys : FutureSys R) (p : Promise R) (o : Outcome R)
    (sys' : FutureSys R) : Prop :=
  ∃ s st, p.state = some s ∧ sys.find? s = some st ∧
    sys'.find? s = some (if ready then st.storeAndReady o else st.storePending o) ∧
    sys'.refCount s = sys.refCount s

theorem PromiseStoreEffects_store (ready : Bool) (sys : FutureSys R) (p : Promise R) (o : Outcome R)
    (h : promiseCanSet sys p = true) : PromiseStoreEffects ready sys p o (Promise.store ready sys p o) := by
  obtain ⟨s, st, ps, hl, _⟩ := promiseCanSet_true sys p h
  exact ⟨s, st, ps, hl, Promise.store_find? ready sys p s st ps hl o, Promise.store_refCount ready sys p o s⟩

/-! ## [futures.promise]/11: `set_value` -/

/-- `void promise::set_value(const R& r); void promise::set_value(R&& r);
void promise<R&>::set_value(R& r); void promise<void>::set_value();`
([futures.promise]/11–14): atomically stores the value `r` in the shared
state and makes that state ready. Throws `future_error` if the shared state
already has a stored value or exception, or any exception thrown by the
constructor selected to copy or move an object of `R`. -/
def promiseSetValue (impl : FuturesImpl) (V : Type) :
    MemberSpec (FutureSys V × Promise V) (SetArg V) Unit :=
  MemberSpec.guarded
    (pre := fun (sys, p) v => promiseCanSet sys p && v.ctorException.isNone)
    (e := fun (sys, p) v =>
      match v.ctorException with
      | some ex => ex
      | none => promiseSetError impl sys p)
    (f := fun (sys, p) v => ((Promise.store true sys p (Outcome.value v.value), p), ()))
    (effects := fun (sys, p) v (sys', _) _ =>
      PromiseStoreEffects true sys p (Outcome.value v.value) sys')
    (mayThrow := fun (sys, p) v e => v.ctorException = some e ∨ e = promiseSetError impl sys p)
    (h := fun (sys, p) v hp => by
      rw [Bool.and_eq_true] at hp
      exact PromiseStoreEffects_store true sys p _ hp.1)
    (hth := by
      intro (sys, p) v hp
      cases hce : v.ctorException with
      | some ex => exact Or.inl (by simpa using hce)
      | none => exact Or.inr rfl)

/-- [futures.promise]/11: after `set_value` the shared state is ready and
holds the value. -/
theorem promiseSetValue_ready (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R) (s : StateId)
    (st : SharedState R) (hp : p.state = some s) (hl : sys.find? s = some st)
    (hns : st.hasStored = false) (v : SetArg R) (hce : v.ctorException = none) :
    MemberSpec.run (promiseSetValue (V := R) impl) (sys, p) v =
      Except.ok ((Promise.store true sys p (Outcome.value v.value), p), ()) ∧
      (Promise.store true sys p (Outcome.value v.value)).find? s = some (st.storeAndReady (Outcome.value v.value)) := by
  constructor
  · simp [promiseSetValue, MemberSpec.guarded, promiseCanSet_of_facts sys p s st hp hl hns, hce]
  · rw [Promise.store_find? true sys p s st hp hl _]
    rfl

/-- [futures.promise]/13: `set_value` on a promise whose shared state already
has a stored value or exception throws `future_error` with
`promise_already_satisfied`. -/
theorem promiseSetValue_alreadySatisfied (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R)
    (s : StateId) (st : SharedState R) (hp : p.state = some s) (hl : sys.find? s = some st)
    (hs : st.hasStored = true) (v : SetArg R) (hce : v.ctorException = none) :
    MemberSpec.run (promiseSetValue (V := R) impl) (sys, p) v =
      Except.error (promiseError impl FutureErrc.promise_already_satisfied) := by
  simp [promiseSetValue, MemberSpec.guarded, promiseCanSet_alreadySatisfied sys p s st hp hl hs, hce]

/-- [futures.promise]/13: `set_value` on a promise without shared state throws
`future_error` with `no_state`. -/
theorem promiseSetValue_noState (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R)
    (hp : p.state = none) (v : SetArg R) (hce : v.ctorException = none) :
    MemberSpec.run (promiseSetValue (V := R) impl) (sys, p) v =
      Except.error (promiseError impl FutureErrc.no_state) := by
  simp [promiseSetValue, MemberSpec.guarded, promiseCanSet_noState impl sys p hp, hce]

/-- [futures.promise]/12: if the constructor selected to copy or move an object
of `R` throws, the exception propagates and the shared state is unchanged. -/
theorem promiseSetValue_ctorThrows (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R)
    (s : StateId) (st : SharedState R) (hp : p.state = some s) (hl : sys.find? s = some st)
    (hns : st.hasStored = false) (v : SetArg R) (ex : Exception) (hce : v.ctorException = some ex) :
    MemberSpec.run (promiseSetValue (V := R) impl) (sys, p) v = Except.error ex := by
  simp [promiseSetValue, MemberSpec.guarded, promiseCanSet_of_facts sys p s st hp hl hns, hce]

/-- [futures.promise]/12: the two overloads of `set_value` for the primary
template differ only in whether the value is copied or moved; both store the
value and make the state ready. -/
theorem promiseSetValue_copyOrMove (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R)
    (v w : SetArg R) (hv : v.value = w.value) (hce : v.ctorException = none) (hce2 : w.ctorException = none) :
    MemberSpec.run (promiseSetValue (V := R) impl) (sys, p) v =
      MemberSpec.run (promiseSetValue (V := R) impl) (sys, p) w := by
  simp [promiseSetValue, MemberSpec.guarded, hce, hce2, hv]

/-! ## [futures.promise]/15: `set_exception` -/

/-- `void set_exception(exception_ptr p);` ([futures.promise]/15–19):
precondition: `p` is not null. Atomically stores the exception pointer `p`
in the shared state and makes that state ready. -/
def promiseSetException (impl : FuturesImpl) (V : Type) :
    MemberSpec (FutureSys V × Promise V) ExceptionPtr Unit :=
  MemberSpec.guarded
    (pre := fun (sys, p) ep => promiseCanSet sys p && ep.isSome)
    (e := fun (sys, p) _ => promiseSetError impl sys p)
    (f := fun (sys, p) ep => ((Promise.store true sys p (Outcome.exception ep), p), ()))
    (effects := fun (sys, p) ep (sys', _) _ =>
      PromiseStoreEffects true sys p (Outcome.exception ep) sys')
    (mayThrow := fun (sys, p) _ e => e = promiseSetError impl sys p)
    (h := fun (sys, p) ep hp => by
      rw [Bool.and_eq_true] at hp
      exact PromiseStoreEffects_store true sys p _ hp.1)
    (hth := by
      intro (sys, p) ep hp
      simp only)

/-- [futures.promise]/15: `set_exception` stores the exception and makes the
state ready. -/
theorem promiseSetException_ready (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R) (s : StateId)
    (st : SharedState R) (hp : p.state = some s) (hl : sys.find? s = some st)
    (hns : st.hasStored = false) (ep : ExceptionPtr) (hep : ep.isSome = true) :
    MemberSpec.run (promiseSetException (V := R) impl) (sys, p) ep =
      Except.ok ((Promise.store true sys p (Outcome.exception ep), p), ()) ∧
      (Promise.store true sys p (Outcome.exception ep)).find? s = some (st.storeAndReady (Outcome.exception ep)) := by
  constructor
  · simp [promiseSetException, MemberSpec.guarded, promiseCanSet_of_facts sys p s st hp hl hns, hep]
  · rw [Promise.store_find? true sys p s st hp hl _]
    rfl

/-- [futures.promise]/17: `set_exception` with a null `exception_ptr` violates
the precondition, so no behaviour is specified; the model throws the
`future_error` of an unspecified setting. -/
theorem promiseSetException_null (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R)
    (s : StateId) (st : SharedState R) (hp : p.state = some s) (hl : sys.find? s = some st)
    (hns : st.hasStored = false) :
    MemberSpec.run (promiseSetException (V := R) impl) (sys, p) none =
      Except.error (promiseSetError impl sys p) := by
  simp [promiseSetException, MemberSpec.guarded, promiseCanSet_of_facts sys p s st hp hl hns]

/-! ## [futures.promise]/16–21: deferred notification -/

/-- `void promise::set_value_at_thread_exit(const R& r);
void promise::set_value_at_thread_exit(R&& r); void promise<R&>::set_value_at_thread_exit(R& r);
void promise<void>::set_value_at_thread_exit();` ([futures.promise]/16–18): stores the
value `r` in the shared state without making that state ready immediately;
the state is made ready when the current thread exits, after all objects with
thread storage duration associated with the current thread have been
destroyed. -/
def promiseSetValueAtThreadExit (impl : FuturesImpl) (V : Type) :
    MemberSpec (FutureSys V × Promise V) (SetArg V) Unit :=
  MemberSpec.guarded
    (pre := fun (sys, p) v => promiseCanSet sys p && v.ctorException.isNone)
    (e := fun (sys, p) v =>
      match v.ctorException with
      | some ex => ex
      | none => promiseSetError impl sys p)
    (f := fun (sys, p) v => ((Promise.store false sys p (Outcome.value v.value), p), ()))
    (effects := fun (sys, p) v (sys', _) _ =>
      PromiseStoreEffects false sys p (Outcome.value v.value) sys')
    (mayThrow := fun (sys, p) v e => v.ctorException = some e ∨ e = promiseSetError impl sys p)
    (h := fun (sys, p) v hp => by
      rw [Bool.and_eq_true] at hp
      exact PromiseStoreEffects_store false sys p _ hp.1)
    (hth := by
      intro (sys, p) v hp
      cases hce : v.ctorException with
      | some ex => exact Or.inl (by simpa using hce)
      | none => exact Or.inr rfl)

/-- [futures.promise]/16: after `set_value_at_thread_exit` the state holds the
value but is not ready: its readiness is scheduled at thread exit
([futures.state]/10), and making it ready yields the stored value. -/
theorem promiseSetValueAtThreadExit_scheduled (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R)
    (s : StateId) (st : SharedState R) (hp : p.state = some s) (hl : sys.find? s = some st)
    (hns : st.hasStored = false) (v : SetArg R) (hce : v.ctorException = none) :
    MemberSpec.run (promiseSetValueAtThreadExit (V := R) impl) (sys, p) v =
      Except.ok ((Promise.store false sys p (Outcome.value v.value), p), ()) ∧
      ((Promise.store false sys p (Outcome.value v.value)).find? s).map (fun st => st.ScheduledAtThreadExit) = some True ∧
      ((Promise.store false sys p (Outcome.value v.value)).makeReady s).find? s =
        some (st.storeAndReady (Outcome.value v.value)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [promiseSetValueAtThreadExit, MemberSpec.guarded, promiseCanSet_of_facts sys p s st hp hl hns, hce]
  · rw [Promise.store_find? false sys p s st hp hl _]
    simp [SharedState.ScheduledAtThreadExit, SharedState.storePending, SharedState.hasStored,
      SharedState.isReady, Stored.hasStored, Stored.isReady, Stored.ofOutcomePending]
  · simp only [FutureSys.makeReady]
    rw [FutureSys.modify_find? _ _ _ _ (Promise.store_find? false sys p s st hp hl _)]
    rfl

/-- `void set_exception_at_thread_exit(exception_ptr p);`
([futures.promise]/19–21). -/
def promiseSetExceptionAtThreadExit (impl : FuturesImpl) (V : Type) :
    MemberSpec (FutureSys V × Promise V) ExceptionPtr Unit :=
  MemberSpec.guarded
    (pre := fun (sys, p) ep => promiseCanSet sys p && ep.isSome)
    (e := fun (sys, p) _ => promiseSetError impl sys p)
    (f := fun (sys, p) ep => ((Promise.store false sys p (Outcome.exception ep), p), ()))
    (effects := fun (sys, p) ep (sys', _) _ =>
      PromiseStoreEffects false sys p (Outcome.exception ep) sys')
    (mayThrow := fun (sys, p) _ e => e = promiseSetError impl sys p)
    (h := fun (sys, p) ep hp => by
      rw [Bool.and_eq_true] at hp
      exact PromiseStoreEffects_store false sys p _ hp.1)
    (hth := by
      intro (sys, p) ep hp
      simp only)

/-- [futures.promise]/19: after `set_exception_at_thread_exit` the state is
scheduled at thread exit and becomes ready with the stored exception. -/
theorem promiseSetExceptionAtThreadExit_scheduled (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R)
    (s : StateId) (st : SharedState R) (hp : p.state = some s) (hl : sys.find? s = some st)
    (hns : st.hasStored = false) (ep : ExceptionPtr) (hep : ep.isSome = true) :
    MemberSpec.run (promiseSetExceptionAtThreadExit (V := R) impl) (sys, p) ep =
      Except.ok ((Promise.store false sys p (Outcome.exception ep), p), ()) ∧
      ((Promise.store false sys p (Outcome.exception ep)).find? s).map (fun st => st.ScheduledAtThreadExit) = some True := by
  constructor
  · simp [promiseSetExceptionAtThreadExit, MemberSpec.guarded, promiseCanSet_of_facts sys p s st hp hl hns, hep]
  · rw [Promise.store_find? false sys p s st hp hl _]
    simp [SharedState.ScheduledAtThreadExit, SharedState.storePending, SharedState.hasStored,
      SharedState.isReady, Stored.hasStored, Stored.isReady, Stored.ofOutcomePending]

/-- The members that behave as though they acquire the promise's mutex
([futures.promise]/3) are exactly the four result-setting members of the
class. -/
theorem promiseMutexMembers_are_resultSetting :
    promiseMutexMembers = [FutureMember.setValue, FutureMember.setException,
      FutureMember.setValueAtThreadExit, FutureMember.setExceptionAtThreadExit] := rfl

/-- [futures.promise]/17, /20: both `*_at_thread_exit` members throw the same
exceptions as their immediate counterparts. -/
theorem promiseAtThreadExit_sameErrors (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R) (v : SetArg R)
    (e : Exception) :
    (promiseSetValueAtThreadExit (V := R) impl).mayThrow (sys, p) v e ↔
      (promiseSetValue (V := R) impl).mayThrow (sys, p) v e := Iff.rfl

end CppStd.Threads.Part07
