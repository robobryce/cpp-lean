import CppStd.Threads.Part07.PromiseSet

/-!
# [futures.unique.future]: class template `future`
-/

namespace CppStd.Threads.Part07

/-! ## [futures.unique.future]/1–6: the class -/

/-- [futures.unique.future]/3: the members that may be called on a `future`
for which `valid() == false`: the destructor, the move assignment operator,
`share` and `valid`. -/
def futureMembersDefinedOnInvalid : List FutureMember :=
  [FutureMember.dtor, FutureMember.moveAssign, FutureMember.share, FutureMember.valid]

/-- [futures.unique.future]/3: the effect of calling any other member on a
`future` for which `valid() == false` is undefined. -/
def futureInvalidUseBehavior (m : FutureMember) : BehaviorClass :=
  if m ∈ futureMembersDefinedOnInvalid then BehaviorClass.defined else BehaviorClass.undefined

/-- [futures.unique.future]/3: every member is either one of the four or has
undefined behaviour on an invalid future. -/
theorem futureInvalidUseBehavior_cases (m : FutureMember) :
    m ∈ futureMembersDefinedOnInvalid ∧ futureInvalidUseBehavior m = BehaviorClass.defined ∨
      m ∉ futureMembersDefinedOnInvalid ∧ futureInvalidUseBehavior m = BehaviorClass.undefined := by
  by_cases h : m ∈ futureMembersDefinedOnInvalid
  · exact Or.inl ⟨h, by simp [futureInvalidUseBehavior, h]⟩
  · exact Or.inr ⟨h, by simp [futureInvalidUseBehavior, h]⟩

/-- [futures.unique.future]/3 (note): it is valid to move from a future object
for which `valid() == false`: the move constructor is defined on such an
object (it is a `noexcept` member whose precondition does not require a
shared state), while `get`, `wait`, `wait_for`, `wait_until` are not. -/
theorem futureInvalidUse_moveCtor_get : futureInvalidUseBehavior FutureMember.moveCtor = BehaviorClass.undefined ∧
    futureInvalidUseBehavior FutureMember.get = BehaviorClass.undefined := by
  decide

/-- [futures.unique.future]/4: the members of `future` in the order of the
synopsis. -/
def futureSynopsisMembers : List FutureMember :=
  [FutureMember.defaultCtor, FutureMember.moveCtor, FutureMember.copyCtor, FutureMember.dtor,
    FutureMember.copyAssign, FutureMember.moveAssign, FutureMember.share, FutureMember.get,
    FutureMember.valid, FutureMember.wait, FutureMember.waitFor, FutureMember.waitUntil]

/-- [futures.unique.future]/4: the copy constructor and copy assignment are
deleted. -/
def futureDeletedMembers : List FutureMember := [FutureMember.copyCtor, FutureMember.copyAssign]

theorem futureDeletedMembers_subset : ∀ m ∈ futureDeletedMembers, m ∈ futureSynopsisMembers := by decide

/-- [futures.unique.future]/2 (note): member functions of `future` do not
synchronize with one another; only the shared state's own synchronization
([futures.state]/9) applies. -/
theorem future_noSelfSynchronization (tr : Trace) (a b : Event)
    (h1 : ¬ ∃ s, a = Event.setResult s ∧ b = Event.detectReady s)
    (h2 : ¬ ∃ s, a = Event.storeResult s ∧ b = Event.waitReturn s)
    (h3 : ¬ ∃ s, a = Event.asyncCall s ∧ b = Event.invokeF s)
    (h4 : ¬ ∃ s, a = Event.threadComplete s ∧ (b = Event.detectReady s ∨ b = Event.release s)) :
    ¬ SynchronizesWith tr a b := by
  intro hsync
  cases hsync with
  | @set_detect set det h =>
    obtain ⟨s, hs, hd, _, _⟩ := h
    exact h1 ⟨s, hs, hd⟩
  | store_waitReturn s => exact h2 ⟨s, rfl, rfl⟩
  | async_invoke s => exact h3 ⟨s, rfl, rfl⟩
  | threadComplete_detect s _ => exact h4 ⟨s, rfl, Or.inl rfl⟩
  | threadComplete_release s _ => exact h4 ⟨s, rfl, Or.inr rfl⟩

/-- [futures.unique.future]/6: the implementation provides `future` and the
specializations `future<R&>` and `future<void>`; they differ only in the
return type and return value of `get`. -/
def futureSpecializationDependentMembers : List FutureMember := [FutureMember.get]

theorem futureSpecializations_differOnlyInGet : futureSpecializationDependentMembers = [FutureMember.get] := rfl

/-! ## Waiting -/

/-- What a blocking wait observes ([futures.state]/3, /8): the shared state
became ready — the environment supplies the system in which the provider
made it ready — or the wait gave up because of a timeout. -/
inductive WaitOutcome (R : Type) where
  /-- The shared state became ready; `sys'` is the system afterwards. -/
  | becameReady (sys' : FutureSys R)
  /-- The relative or absolute timeout ([thread.req.timing]) expired. -/
  | timedOut

/-- The status returned by a timed waiting function
([futures.unique.future]/15–16). -/
def waitStatus (st : SharedState R) (w : WaitOutcome R) : FutureStatus :=
  if st.isDeferred then FutureStatus.deferred
  else match w with
    | WaitOutcome.becameReady _ => FutureStatus.ready
    | WaitOutcome.timedOut => FutureStatus.timeout

/-- [futures.state]/8: a timed waiting function does not evaluate a deferred
function: it returns the environment's system if the state became ready, and
has no effect on a timeout. -/
def FutureSys.finishTimedWait (sys : FutureSys R) (s : StateId) (w : WaitOutcome R) : FutureSys R :=
  match w with
  | WaitOutcome.becameReady sys' => sys'
  | WaitOutcome.timedOut => sys

/-- [futures.state]/8: a non-timed waiting function on a shared state `s`:
a deferred function is invoked on the waiting thread `t` and its result
stored and made ready; otherwise the environment's ready system is returned. -/
def FutureSys.finishWait (t : ThreadId) (sys : FutureSys R) (s : StateId) (w : WaitOutcome R) : FutureSys R :=
  match sys.find? s with
  | some st =>
    match st.result with
    | .deferred f => sys.modify s (fun _ => st.storeAndReady (f t))
    | _ => FutureSys.finishTimedWait sys s w
  | none => FutureSys.finishTimedWait sys s w

theorem finishWait_deferred (t : ThreadId) (sys : FutureSys R) (s : StateId) (st : SharedState R)
    (f : Deferred R) (hl : sys.find? s = some st) (hr : st.result = Stored.deferred f) (w : WaitOutcome R) :
    FutureSys.finishWait t sys s w =
      sys.modify s (fun _ => st.storeAndReady (f t)) := by
  simp only [FutureSys.finishWait, hl, hr]

theorem finishWait_deferred_ready (t : ThreadId) (sys : FutureSys R) (s : StateId) (st : SharedState R)
    (f : Deferred R) (hl : sys.find? s = some st) (hr : st.result = Stored.deferred f) (w : WaitOutcome R) :
    ((FutureSys.finishWait t sys s w).find? s).map (fun st => st.isReady) = some true ∧
    (FutureSys.finishWait t sys s w).find? s = some (st.storeAndReady (f t)) := by
  constructor
  · rw [finishWait_deferred t sys s st f hl hr w, FutureSys.modify_find? _ _ _ _ hl]
    cases hfo : f t <;> rfl
  · rw [finishWait_deferred t sys s st f hl hr w, FutureSys.modify_find? _ _ _ _ hl]

theorem finishWait_becameReady (t : ThreadId) (sys : FutureSys R) (s : StateId) (st : SharedState R)
    (hl : sys.find? s = some st) (hnd : st.isDeferred = false) (sys' : FutureSys R) :
    FutureSys.finishWait t sys s (WaitOutcome.becameReady sys') = sys' := by
  simp only [FutureSys.finishWait, hl]
  cases hr : st.result with
  | deferred f => simp [SharedState.isDeferred, Stored.isDeferred, hr] at hnd
  | _ => rfl

theorem finishWait_timedOut (t : ThreadId) (sys : FutureSys R) (s : StateId) (st : SharedState R)
    (hl : sys.find? s = some st) (hnd : st.isDeferred = false) :
    FutureSys.finishWait t sys s WaitOutcome.timedOut = sys := by
  simp only [FutureSys.finishWait, hl]
  cases hr : st.result with
  | deferred f => simp [SharedState.isDeferred, Stored.isDeferred, hr] at hnd
  | _ => rfl

theorem finishWait_none (t : ThreadId) (sys : FutureSys R) (_s : StateId) (hl : sys.find? _s = none)
    (w : WaitOutcome R) : FutureSys.finishWait t sys _s w = FutureSys.finishTimedWait sys _s w := by
  simp only [FutureSys.finishWait, hl]

/-- The waiting functions of `future` and `shared_future` as waiting functions
([futures.state]/3): `wait`, `get` are non-timed, `wait_for`, `wait_until`
are timed; the other members are not waiting functions. -/
def futureWaitingFunction : FutureMember → Option WaitingFunction
  | FutureMember.wait => some ⟨true, false⟩
  | FutureMember.get => some ⟨true, false⟩
  | FutureMember.waitFor => some ⟨true, true⟩
  | FutureMember.waitUntil => some ⟨true, true⟩
  | _ => none

theorem futureWaitingFunction_wait : futureWaitingFunction FutureMember.wait = some ⟨true, false⟩ := rfl
theorem futureWaitingFunction_get : futureWaitingFunction FutureMember.get = some ⟨true, false⟩ := rfl
theorem futureWaitingFunction_waitFor : futureWaitingFunction FutureMember.waitFor = some ⟨true, true⟩ := rfl
theorem futureWaitingFunction_waitUntil : futureWaitingFunction FutureMember.waitUntil = some ⟨true, true⟩ := rfl

/-- [futures.state]/3: `wait` and `get` are non-timed waiting functions. -/
theorem futureWaitingFunction_nonTimed : WaitingFunction.IsNonTimedWaitingFunction ⟨true, false⟩ := ⟨rfl, rfl⟩

/-- [futures.state]/3: `wait_for` and `wait_until` are timed waiting functions. -/
theorem futureWaitingFunction_timed : WaitingFunction.IsTimedWaitingFunction ⟨true, true⟩ := ⟨rfl, rfl⟩

theorem futureWaitingFunction_notWaiting (m : FutureMember) (h : m ∈ [FutureMember.valid, FutureMember.share]) :
    futureWaitingFunction m = none := by cases m <;> simp [futureWaitingFunction] at *

/-! ## [futures.unique.future]/7–10: construction, destruction, assignment -/

/-- `future() noexcept;` ([futures.unique.future]/7): the object does not refer
to a shared state; postcondition `valid() == false`. -/
def futureDefaultCtor : MemberSpec (FutureSys R) Unit (Future R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun sys _ => (sys, ⟨none⟩))
    (effects := fun sys _ sys' f => sys' = sys ∧ f.state = none)
    (h := fun _ _ => ⟨rfl, rfl⟩)
    (hexp := fun _ _ => trivial)

/-- `future(future&& rhs) noexcept;` ([futures.unique.future]/8): move
constructs a `future` that refers to the shared state originally referred to
by `rhs` (if any); postcondition: `rhs.valid() == false`. -/
def futureMoveCtor : MemberSpec (FutureSys R × Future R) Unit (Future R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, rhs) _ => ((sys, ⟨none⟩), rhs))
    (effects := fun (sys, rhs) _ (sys', rhs') f =>
      f.state = rhs.state ∧ rhs'.state = none ∧ sys' = sys)
    (h := fun _ _ => ⟨rfl, rfl, rfl⟩)
    (hexp := fun _ _ => trivial)

/-- [futures.unique.future]/1: a `future` does not share its shared state with
other asynchronous return objects: the only member that yields another
return object on the same state, `share`, leaves `*this` without a shared
state, as does the move constructor. -/
theorem future_moveCtor_leavesNoSharedState (sys : FutureSys R) (f : Future R) :
    (MemberSpec.run futureMoveCtor (sys, f) ()).map (fun p : (FutureSys R × Future R) × Future R => p.1.2.state) = Except.ok none := by
  unfold futureMoveCtor MemberSpec.total
  rfl

/-- Releases the shared state `st` (if any) of an object: the effect of the
destructor of a return object ([futures.state]/5). -/
def FutureSys.releaseIf (sys : FutureSys R) (st : Option StateId) : FutureSys R :=
  match st with
  | some s => (sys.release s).1
  | none => sys

/-- `~future();` ([futures.unique.future]/9): releases any shared state and
destroys `*this`. -/
def futureDtor : MemberSpec (FutureSys R × Future R) Unit Unit :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, f) _ => ((sys.releaseIf f.state, f), ()))
    (effects := fun (sys, f) _ (sys', _) _ => sys' = sys.releaseIf f.state)
    (h := fun _ _ => rfl)
    (hexp := fun _ _ => trivial)

/-- [futures.unique.future]/9 and [futures.state]/5: the destructor releases
the shared state: one reference fewer, and it may block only if this was the
last reference to a state created by `std::async` that is not yet ready. -/
theorem futureDtor_releases (sys : FutureSys R) (f : Future R) (s : StateId) (hf : f.state = some s) :
    MemberSpec.run futureDtor (sys, f) () = Except.ok (((sys.release s).1, f), ()) ∧
      ((sys.release s).1).refCount s = sys.refCount s - 1 := by
  refine ⟨by simp [futureDtor, MemberSpec.total, hf, FutureSys.releaseIf], FutureSys.release_givesUpReference sys s⟩


/-- `future& operator=(future&& rhs) noexcept;` ([futures.unique.future]/10):
if `addressof(rhs) == this`, no effects; otherwise releases any shared state
and move assigns the contents of `rhs` to `*this`, leaving `rhs` without a
shared state. Returns `*this`. -/
def futureMoveAssign : MemberSpec ((FutureSys R × Future R) × Future R) Unit (Future R × Future R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun ((sys, f), rhs) _ =>
      if rhs.state == f.state ∧ f.state.isSome then
        (((sys, f), rhs), (f, rhs))
      else
        (((sys.releaseIf f.state, ⟨rhs.state⟩), ⟨none⟩), (⟨rhs.state⟩, ⟨none⟩)))
    (effects := fun ((sys, f), rhs) _ ((sys', f'), rhs') r =>
      rhs.state == f.state ∧ f.state.isSome = true ∧ sys' = sys ∧ f' = f ∧ rhs' = rhs ∧ r = (f, rhs) ∨
      sys' = sys.releaseIf f.state ∧ f' = ⟨rhs.state⟩ ∧ rhs' = ⟨none⟩ ∧ r = (⟨rhs.state⟩, ⟨none⟩))
    (h := by
      intro ((sys, f), rhs) _
      by_cases h : rhs.state == f.state ∧ f.state.isSome = true
      · dsimp only
        rw [if_pos h]
        exact Or.inl ⟨h.1, h.2, rfl, rfl, rfl, rfl⟩
      · dsimp only
        simp only [if_neg h]
        exact Or.inr (by simp))
    (hexp := fun _ _ => trivial)

theorem futureMoveAssign_post (sys : FutureSys R) (f rhs : Future R)
    (hne : ¬ (rhs.state == f.state ∧ f.state.isSome = true)) :
    MemberSpec.run futureMoveAssign ((sys, f), rhs) () =
      Except.ok (((sys.releaseIf f.state, ⟨rhs.state⟩), ⟨none⟩), (⟨rhs.state⟩, ⟨none⟩)) := by
  unfold futureMoveAssign MemberSpec.total
  simp only [if_neg hne]

/-- [futures.unique.future]/10: postconditions: `valid()` returns the same
value as `rhs.valid()` prior to the assignment, and unless `rhs` is `*this`,
`rhs.valid() == false`. -/
theorem futureMoveAssign_post_valid (sys : FutureSys R) (f rhs : Future R)
    (hne : ¬ (rhs.state == f.state ∧ f.state.isSome = true)) (sys' : FutureSys R) (f' rhs' : Future R) :
    MemberSpec.run futureMoveAssign ((sys, f), rhs) () = Except.ok (((sys', f'), rhs'), (f', rhs')) →
    f'.state = rhs.state ∧ rhs'.state = none := by
  intro h
  have hp := (h.symm.trans (futureMoveAssign_post sys f rhs hne))
  have hp := Except.ok.inj hp
  injection hp with _ hp2
  injection hp2 with h1 h2
  rw [h1, h2]
  simp

/-! ## [futures.unique.future]/11: `share` -/

/-- `shared_future<R> share() noexcept;` ([futures.unique.future]/11):
postcondition `valid() == false`; returns `shared_future<R>(std::move*this)`,
which refers to the same shared state. -/
def futureShare : MemberSpec (FutureSys R × Future R) Unit (SharedFuture R) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, f) _ =>
      match f.state with
      | some s => ((sys.acquire s, ⟨none⟩), ⟨some s⟩)
      | none => ((sys, ⟨none⟩), ⟨none⟩))
    (effects := fun (sys, f) _ (sys', f') r =>
      f'.state = none ∧ r.state = f.state ∧ sys' = (match f.state with
        | some s => sys.acquire s
        | none => sys))
    (h := fun (sys, f) => by
      cases f with | mk st => cases st <;> simp [FutureSys.acquire])
    (hexp := fun _ _ => trivial)

/-- [futures.unique.future]/11: after `share`, `valid()` is false and the
`shared_future` refers to the former shared state of `*this`, which has
one more reference. -/
theorem futureShare_post (sys : FutureSys R) (f : Future R) (s : StateId) (hf : f.state = some s) :
    MemberSpec.run futureShare (sys, f) () = Except.ok ((sys.acquire s, ⟨none⟩), ⟨some s⟩) ∧
      (⟨none⟩ : Future R).state.isSome = false ∧ (sys.acquire s).refCount s = sys.refCount s + 1 := by
  simp [futureShare, MemberSpec.total, hf, FutureSys.acquire_refCount]

end CppStd.Threads.Part07
