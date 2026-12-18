import CppStd.Threads.Part07.Errors
import CppStd.Threads.Part07.Classes

/-!
# [futures.promise]: class template `promise`
-/

namespace CppStd.Threads.Part07

/-! ## [futures.promise]/1–4: the class -/

/-- The type-trait results of the core language that the library clauses
use; a parameter of this unit ([meta.unary.prop]). -/
structure TypeTraits where
  /-- `is_destructible_v<R>` ([concept.destructible]/1). -/
  isDestructible : CppType → Bool
  /-- `is_invocable_r_v<R, decay_t<F>&, ArgTypes...>` ([invocable]/2). -/
  isInvocableR : CppType → List CppType → Bool

/-- [futures.promise]/1: for the primary template, `R` shall be an object type
that meets the Cpp17Destructible requirements. -/
def RRequirement (tt : TypeTraits) (R : CppType) : Prop :=
  R.isObjectType = true ∧ tt.isDestructible R = true

/-- [futures.promise]/2: the implementation provides the template `promise` and
the two specializations `promise<R&>` and `promise<void>`. -/
def promiseSpecializations : List TemplateSpecialization :=
  [TemplateSpecialization.primary, TemplateSpecialization.reference, TemplateSpecialization.void]

/-- [futures.promise]/2: the type of the `set_value` argument of a
specialization: the specializations differ only in the argument type of
`set_value` and `set_value_at_thread_exit`. -/
theorem promiseSpecializations_setValueArg (spec : TemplateSpecialization) (R : Type)
    (h : spec ∈ promiseSpecializations) : ValueType spec R = R ∨ spec = TemplateSpecialization.void := by
  cases spec <;> simp [ValueType]

def promiseSpecializationDependentMembers : List FutureMember :=
  [FutureMember.setValue, FutureMember.setValueAtThreadExit]

/-- [futures.promise]/3: `set_value`, `set_exception`, `set_value_at_thread_exit`
and `set_exception_at_thread_exit` behave as though they acquire a single mutex
associated with the promise object while updating the promise object: each
is one atomic step of the system. -/
def promiseMutexMembers : List FutureMember :=
  [FutureMember.setValue, FutureMember.setException, FutureMember.setValueAtThreadExit,
    FutureMember.setExceptionAtThreadExit]

theorem promiseMutexMembers_nodup : promiseMutexMembers.Nodup := by decide

/-- [futures.promise]/8: `get_future` is not one of the mutex-acquiring
members ("such calls need not synchronize with each other"). -/
theorem getFuture_not_mutexMember : FutureMember.getFuture ∉ promiseMutexMembers := by decide

/-! ## Helpers on `promise` objects -/

/-- A fresh shared state whose stored allocator is `a` ([futures.promise]/5). -/
def newSharedState (R : Type) (a : Option Allocator) : SharedState R := { allocator := a }

/-- The shared state of `p`, if live. -/
def Promise.stateSt (sys : FutureSys R) (p : Promise R) : Option (SharedState R) :=
  p.state.bind sys.find?

/-- [futures.promise]/11: the exception object `future_error(e)`. -/
def promiseError (impl : FuturesImpl) (e : FutureErrc) : Exception :=
  futureErrorException impl e

/-- [futures.promise]/11: the error condition reported when `set_value` and
friends are called: `no_state` if `*this` has no shared state, otherwise
`promise_already_satisfied`. -/
def promiseSetError (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R) : Exception :=
  promiseError impl (if p.stateSt sys = none then FutureErrc.no_state
    else FutureErrc.promise_already_satisfied)

/-- The precondition of `set_value`, `set_exception`, `set_value_at_thread_exit`
and `set_exception_at_thread_exit`: `*this` has a shared state that has no
stored value or exception. -/
def promiseCanSet (sys : FutureSys R) (p : Promise R) : Bool :=
  (p.stateSt sys).map (fun st => !st.hasStored) |>.getD false

/-- [futures.promise]/11: when `promiseCanSet` fails the exception is
`future_error` with `no_state` or `promise_already_satisfied`. -/
theorem promiseSetError_of_not_canSet (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R)
    (h : ¬ promiseCanSet sys p = true) :
    promiseSetError impl sys p = promiseError impl FutureErrc.no_state ∨
      promiseSetError impl sys p = promiseError impl FutureErrc.promise_already_satisfied := by
  by_cases hs : p.stateSt sys = none
  · simp [promiseSetError, hs]
  · simp [promiseSetError, hs, Option.ne_none_iff_isSome]

/-- When the precondition holds, the promise has a live shared state with no
stored result. -/
theorem promiseCanSet_true (sys : FutureSys R) (p : Promise R) (h : promiseCanSet sys p = true) :
    ∃ s st, p.state = some s ∧ sys.find? s = some st ∧ st.hasStored = false := by
  cases ps : p.state with
  | none => simp only [ps, promiseCanSet, Promise.stateSt, Option.bind_none, Option.map_none, Option.getD_none] at h; simp at h
  | some s =>
    simp only [ps, promiseCanSet, Promise.stateSt, Option.bind_some] at h
    cases hl : sys.find? s with
    | none => simp only [hl, Option.map_none, Option.getD_none] at h; simp at h
    | some st =>
      simp only [hl, Option.map_some, Option.getD_some, Bool.not_eq_true'] at h
      exact ⟨s, st, rfl, hl, h⟩

/-- When the precondition fails, the error is `no_state` (no live shared
state) or `promise_already_satisfied` (a stored result). -/
theorem promiseCanSet_false (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R)
    (h : promiseCanSet sys p = false) :
    promiseSetError impl sys p = promiseError impl FutureErrc.no_state ∨
      promiseSetError impl sys p = promiseError impl FutureErrc.promise_already_satisfied := by
  cases ps : p.state with
  | none =>
    left
    simp [ps, promiseSetError, Promise.stateSt]
  | some s =>
    simp only [ps, promiseCanSet, Promise.stateSt, Option.bind_some] at h
    cases hl : sys.find? s with
    | none =>
      left
      simp [ps, promiseSetError, Promise.stateSt, hl]
    | some st =>
      simp only [hl, Option.map_some, Option.getD_some, Bool.not_eq_true'] at h
      right
      simp only [ps, promiseSetError, Promise.stateSt, Option.bind_some, hl, Option.map_some,
        Option.getD_some, Option.some_ne_none, Bool.false_eq_true, ite_false]

/-- Exchanges the shared states of `x` and `y` ([futures.promise]/9). -/
def Promise.swapStates (x y : Promise R) : Promise R × Promise R := (y, x)

/-- Releases (abandons) the shared state of `p` ([futures.promise]/7). -/
def Promise.release (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R) : FutureSys R :=
  match p.state with
  | some s => FutureSys.abandon impl sys s
  | none => sys

/-! ## [futures.promise]/5: constructors -/

/-- `promise(); template<class Allocator> promise(allocator_arg_t, const
Allocator& a);` ([futures.promise]/5): creates a shared state; the second
constructor uses the allocator `a` to allocate memory for the shared state.
The identity of the new state is an argument; it must not name a live state. -/
def promiseCtor : MemberSpec (FutureSys R) (StateId × Option Allocator) (Promise R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun sys (s, a) => (sys.create s (newSharedState R a) false, ⟨some s⟩))
    (effects := fun sys (s, a) sys' p =>
      p.state = some s ∧ sys' = sys.create s (newSharedState R a) false)
    (h := fun sys (s, a) => ⟨rfl, rfl⟩)
    (hexp := fun _ _ => trivial)

/-- The shared state of a newly constructed `promise` is live, has one
reference ([futures.state]/5) and stores the allocator. -/
theorem promiseCtor_state (sys : FutureSys R) (s : StateId) (a : Option Allocator) :
    MemberSpec.run promiseCtor sys (s, a) = Except.ok (sys.create s (newSharedState R a) false, ⟨some s⟩) ∧
      (sys.create s (newSharedState R a) false).find? s = some (newSharedState R a) ∧
      (sys.create s (newSharedState R a) false).refCount s = 1 := by
  refine ⟨rfl, FutureSys.create_find? _ _ _ _, FutureSys.create_refCount _ _ _ _⟩

/-- `promise(promise&& rhs) noexcept;` ([futures.promise]/6): transfers
ownership of the shared state of `rhs` (if any) to the newly-constructed
object; postcondition: `rhs` has no shared state. -/
def promiseMoveCtor : MemberSpec (FutureSys R × Promise R) Unit (Promise R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, rhs) _ => ((sys, ⟨none⟩), rhs))
    (effects := fun (sys, rhs) _ (sys', rhs') p =>
      p.state = rhs.state ∧ rhs'.state = none ∧ sys' = sys)
    (h := fun (sys, rhs) _ => ⟨rfl, rfl, rfl⟩)
    (hexp := fun _ _ => trivial)

/-- `~promise();` ([futures.promise]/7): abandons any shared state. -/
def promiseDtor (impl : FuturesImpl) : MemberSpec (FutureSys R × Promise R) Unit Unit :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, p) _ => ((Promise.release impl sys p, p), ()))
    (effects := fun (sys, p) _ (sys', _) _ =>
      match p.state with
      | none => sys' = sys
      | some s => sys' = FutureSys.abandon impl sys s)
    (h := fun (sys, p) => by
      cases p with | mk st => cases st <;> simp [Promise.release])
    (hexp := fun _ _ => trivial)

/-- [futures.promise]/7: after the destructor of a `promise` with a live
shared state, that state has been released (its reference count decreased). -/
theorem promiseDtor_releases (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R) (s : StateId)
    (st : SharedState R) (hp : p.state = some s) (hl : sys.find? s = some st) :
    (MemberSpec.run (promiseDtor (R := R) impl) (sys, p) ()).map (fun r => r.1.1.refCount s) =
      Except.ok (sys.refCount s - 1) := by
  simp only [promiseDtor, MemberSpec.total, Promise.release, hp]
  rw [show Except.map (fun r => r.fst.fst.refCount s)
      (Except.ok ((FutureSys.abandon impl sys s, p), ())) =
      Except.ok ((FutureSys.abandon impl sys s).refCount s) from rfl]
  rw [FutureSys.abandon_releases impl sys s st hl]

/-! ## [futures.promise]/8–9: assignment and `swap` -/

/-- `void swap(promise& other) noexcept;` ([futures.promise]/9): exchanges the
shared state of `*this` and `other`. -/
def promiseSwap : MemberSpec (FutureSys R × Promise R × Promise R) Unit (Promise R × Promise R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, x, y) _ => ((sys, y, x), (y, x)))
    (effects := fun (sys, x, y) _ sys' r => r = (y, x) ∧ sys' = (sys, y, x))
    (h := fun (sys, x, y) _ => ⟨rfl, rfl⟩)
    (hexp := fun _ _ => trivial)

/-- [futures.promise]/9: postcondition of `swap`: `*this` has the shared state
(if any) that `other` had prior to the call, and vice versa. -/
theorem promiseSwap_post (sys : FutureSys R) (x y : Promise R) :
    MemberSpec.run promiseSwap (sys, x, y) () = Except.ok ((sys, y, x), (y, x)) := rfl

/-- The result of a move assignment of a `promise`: the system afterwards,
`*this` and `rhs`. -/
structure MoveAssignResult (R : Type) where
  /-- The system after the assignment. -/
  sys : FutureSys R
  /-- `*this` afterwards. -/
  this : Promise R
  /-- `rhs` afterwards. -/
  rhs : Promise R

/-- `promise& operator=(promise&& rhs) noexcept;` ([futures.promise]/8):
equivalent to `promise(std::move(rhs)).swap(*this)`, followed by the
destruction of the temporary (which abandons `*this`'s old shared state);
returns `*this`. -/
def promiseMoveAssignStep (impl : FuturesImpl) (sys : FutureSys R) (p rhs : Promise R) :
    MoveAssignResult R :=
  let tmp := ⟨rhs.state⟩                        -- promise(std::move(rhs))
  let (x, tmp') := Promise.swapStates p tmp     -- tmp.swap(*this)
  ⟨Promise.release impl sys tmp', x, ⟨none⟩⟩

theorem promiseMoveAssignStep_eq_composition (impl : FuturesImpl) (sys : FutureSys R) (p rhs : Promise R) :
    promiseMoveAssignStep impl sys p rhs =
      ⟨Promise.release impl sys ⟨p.state⟩, ⟨rhs.state⟩, ⟨none⟩⟩ := by
  simp only [promiseMoveAssignStep, Promise.swapStates]

def promiseMoveAssign (impl : FuturesImpl) :
    MemberSpec ((FutureSys R × Promise R) × Promise R) Unit (Promise R × Promise R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun ((sys, p), rhs) _ =>
      let r := promiseMoveAssignStep impl sys p rhs
      (((r.sys, r.this), r.rhs), (r.this, r.rhs)))
    (effects := fun ((sys, p), rhs) _ ((sys', _), _) r =>
      r.1 = ⟨rhs.state⟩ ∧ r.2 = ⟨none⟩ ∧ sys' = Promise.release impl sys ⟨p.state⟩)
    (h := fun ((sys, p), rhs) _ => by
      simp only [promiseMoveAssignStep_eq_composition, and_self])
    (hexp := fun _ _ => trivial)

/-- [futures.promise]/8: after move assignment `*this` has `rhs`'s former
shared state, `rhs` has no shared state, and the former shared state of
`*this` is abandoned. -/
theorem promiseMoveAssign_post (impl : FuturesImpl) (sys : FutureSys R) (p rhs : Promise R) :
    MemberSpec.run (promiseMoveAssign (R := R) impl) ((sys, p), rhs) () =
      Except.ok ((((Promise.release impl sys ⟨p.state⟩, ⟨rhs.state⟩), ⟨none⟩),
        (⟨rhs.state⟩, ⟨none⟩))) := by
  simp only [promiseMoveAssign, MemberSpec.total]
  rw [promiseMoveAssignStep_eq_composition]

/-- `template<class R> void swap(promise<R>& x, promise<R>& y) noexcept;`
([futures.promise]/22): as if by `x.swap(y)`. -/
def promiseSwapFree : MemberSpec (FutureSys R × Promise R × Promise R) Unit Unit :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, x, y) _ => ((sys, y, x), ()))
    (effects := fun (sys, x, y) _ sys' _ => sys' = (sys, y, x))
    (h := fun (sys, x, y) _ => rfl)
    (hexp := fun _ _ => trivial)

/-- [futures.promise]/22: the free `swap` behaves as the member `swap`. -/
theorem promiseSwapFree_asMember (sys : FutureSys R) (x y : Promise R) :
    (MemberSpec.run promiseSwapFree (sys, x, y) ()).map (·.1) =
      (MemberSpec.run promiseSwap (sys, x, y) ()).map (fun r => (r.1.1, r.1.2.1, r.1.2.2)) := rfl

end CppStd.Threads.Part07
namespace CppStd.Threads.Part07

/-! ## [futures.promise]/10: `get_future` -/

/-- [futures.promise]/13–14: the errors of `get_future`: `future_already_retrieved`
if `get_future` has already been called on a `promise` with the same shared
state, `no_state` if `*this` has no shared state. -/
def promiseGetFutureErrors (impl : FuturesImpl) : List Exception :=
  [promiseError impl FutureErrc.future_already_retrieved, promiseError impl FutureErrc.no_state]

/-- [futures.promise]/10: whether `get_future` has already been called on a
promise with the same shared state as `p`. -/
def promiseAlreadyRetrieved (sys : FutureSys R) (p : Promise R) : Bool :=
  (p.stateSt sys).map (fun st => st.retrieved) |>.getD false

/-- `future<R> get_future();` ([futures.promise]/10–14): returns a `future<R>`
with the same shared state as `*this`; the shared state records that the
future has been retrieved. -/
def promiseGetFuture (impl : FuturesImpl) : MemberSpec (FutureSys R × Promise R) Unit (Future R) :=
  MemberSpec.guarded
    (pre := fun (sys, p) _ => (p.stateSt sys).map (fun st => !st.retrieved) |>.getD false)
    (e := fun (sys, p) _ =>
      promiseError impl (if p.stateSt sys = none then FutureErrc.no_state
        else FutureErrc.future_already_retrieved))
    (f := fun (sys, p) _ =>
      match p.state with
      | some s => (((sys.acquire s).modify s (fun st => { st with retrieved := true }), p), ⟨some s⟩)
      | none => ((sys, p), ⟨none⟩))
    (effects := fun (sys, p) _ (sys', _) f =>
      ∃ s st, p.state = some s ∧ sys.find? s = some st ∧ f.state = some s ∧
        sys'.find? s = some { st with retrieved := true } ∧ sys'.refCount s = sys.refCount s + 1)
    (mayThrow := fun _ _ e => e ∈ promiseGetFutureErrors impl)
    (h := by
      intro (sys, p) _ hp
      cases ps : p.state with
      | none => simp only [ps, Promise.stateSt, Option.bind_none] at hp; exact absurd hp (by simp)
      | some s =>
        simp only [ps, Promise.stateSt, Option.bind_some] at hp
        cases hl : sys.find? s with
        | none => simp only [hl, Option.map_none, Option.getD_none] at hp; exact absurd hp (by simp)
        | some st =>
          simp only [hl, Option.map_some, Option.getD_some] at hp
          simp only [Bool.not_eq_true'] at hp
          simp only [ps]
          refine ⟨s, st, rfl, hl, rfl, ?_, ?_⟩
          · rw [FutureSys.modify_find? _ _ _ _ (FutureSys.acquire_find? _ _ ▸ hl)]
          · rw [FutureSys.modify_refCount, FutureSys.acquire_refCount])
    (hth := by
      intro (sys, p) _ hp
      cases ps : p.state with
      | none =>
        simp [promiseGetFutureErrors, ps, Promise.stateSt]
      | some s =>
        cases hl : sys.find? s with
        | none =>
          simp [promiseGetFutureErrors, ps, Promise.stateSt, hl]
        | some st =>
          simp only [ps, Promise.stateSt, Option.bind_some, hl, Option.getD_some,
            Option.some_ne_none, ite_false]
          exact List.mem_cons_self ..)

/-- [futures.promise]/10: the returned future refers to the same shared state
as `*this`. -/
theorem promiseGetFuture_sameState (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R) (s : StateId)
    (st : SharedState R) (hp : p.state = some s) (hl : sys.find? s = some st) (hr : st.retrieved = false) :
    MemberSpec.run (promiseGetFuture (R := R) impl) (sys, p) () =
      Except.ok ((((sys.acquire s).modify s (fun st => { st with retrieved := true }), p), ⟨some s⟩)) := by
  simp only [promiseGetFuture, MemberSpec.guarded, hp, Promise.stateSt, Option.bind_some, hl,
    Option.map_some, Option.getD_some, hr]
  rw [Bool.not_false]
  simp only [if_pos]

/-- [futures.promise]/14: after a successful `get_future`, a second call
throws `future_error` with `future_already_retrieved`. -/
theorem promiseGetFuture_secondCall (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R) (s : StateId)
    (st : SharedState R) (hp : p.state = some s) (hl : sys.find? s = some st) :
    MemberSpec.run (promiseGetFuture (R := R) impl)
      (((sys.acquire s).modify s (fun st => { st with retrieved := true })), p) () =
      Except.error (promiseError impl FutureErrc.future_already_retrieved) := by
  simp only [promiseGetFuture, MemberSpec.guarded, hp, Promise.stateSt, Option.bind_some]
  rw [FutureSys.modify_find? _ _ _ _ (FutureSys.acquire_find? _ _ ▸ hl)]
  simp

/-- [futures.promise]/12: calls to `get_future` do not introduce data races
with calls to `set_value`, `set_exception`, `set_value_at_thread_exit` or
`set_exception_at_thread_exit`: `get_future` only changes the `retrieved` part
of the state information, never the stored result or the waiting agents. -/
theorem promiseGetFuture_preservesResult (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R) (s : StateId)
    (st : SharedState R) (hp : p.state = some s) (hl : sys.find? s = some st) (hr : st.retrieved = false) :
    ∃ sys' f, MemberSpec.run (promiseGetFuture (R := R) impl) (sys, p) () = Except.ok ((sys', p), f) ∧
      f.state = some s ∧ sys'.find? s = some { st with retrieved := true } ∧
      (sys'.find? s).map (fun st => st.result) = some st.result ∧
      (sys'.find? s).map (fun st => st.waiters) = some st.waiters := by
  refine ⟨(sys.acquire s).modify s (fun st => { st with retrieved := true }), ⟨some s⟩,
    promiseGetFuture_sameState impl sys p s st hp hl hr, rfl, ?_, ?_, ?_⟩
  · rw [FutureSys.modify_find? _ _ _ _ (FutureSys.acquire_find? _ _ ▸ hl)]
  · rw [FutureSys.modify_find? _ _ _ _ (FutureSys.acquire_find? _ _ ▸ hl)]; rfl
  · rw [FutureSys.modify_find? _ _ _ _ (FutureSys.acquire_find? _ _ ▸ hl)]; rfl

end CppStd.Threads.Part07

namespace CppStd.Threads.Part07

/-- A live shared state without a stored result makes `promiseCanSet` hold. -/
theorem promiseCanSet_of_facts (sys : FutureSys R) (p : Promise R) (s : StateId) (st : SharedState R)
    (hp : p.state = some s) (hl : sys.find? s = some st) (hns : st.hasStored = false) :
    promiseCanSet sys p = true := by
  simp [promiseCanSet, Promise.stateSt, hp, hl, hns]

/-- A live shared state with a stored result makes `promiseCanSet` fail and
the error `promise_already_satisfied`. -/
theorem promiseCanSet_alreadySatisfied (sys : FutureSys R) (p : Promise R) (s : StateId) (st : SharedState R)
    (hp : p.state = some s) (hl : sys.find? s = some st) (hs : st.hasStored = true) :
    promiseCanSet sys p = false ∧ promiseSetError impl sys p = promiseError impl FutureErrc.promise_already_satisfied := by
  simp [promiseCanSet, Promise.stateSt, promiseSetError, hp, hl, hs]

/-- No shared state makes `promiseCanSet` fail and the error `no_state`. -/
theorem promiseCanSet_noState (impl : FuturesImpl) (sys : FutureSys R) (p : Promise R) (hp : p.state = none) :
    promiseCanSet sys p = false ∧ promiseSetError impl sys p = promiseError impl FutureErrc.no_state := by
  simp [promiseCanSet, Promise.stateSt, promiseSetError, hp]

end CppStd.Threads.Part07
