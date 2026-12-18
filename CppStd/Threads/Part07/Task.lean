import CppStd.Threads.Part07.PromiseSet

/-!
# [futures.task]: class template `packaged_task`
-/

namespace CppStd.Threads.Part07

/-! ## [futures.task.general]: general -/

/-- [futures.task.general]/2: the members of `packaged_task<R(ArgTypes...)>`
listed in the synopsis. -/
def packagedTaskSynopsisMembers : List String :=
  ["packaged_task() noexcept", "packaged_task(F&& f)", "packaged_task(allocator_arg_t, const Allocator&, F&& f)",
    "~packaged_task()", "packaged_task(const packaged_task&) = delete",
    "packaged_task& operator=(const packaged_task&) = delete", "packaged_task(packaged_task&&) noexcept",
    "packaged_task& operator=(packaged_task&&) noexcept", "swap(packaged_task&)", "valid()",
    "get_future()", "operator()(ArgTypes...)", "make_ready_at_thread_exit(ArgTypes...)", "reset()"]

/-- [futures.task.general]/2: the two deduction guides of `packaged_task`. -/
def packagedTaskDeductionGuides : List String :=
  ["packaged_task(R (*)(ArgTypes...)) -> packaged_task<R(ArgTypes...)>", "packaged_task(F) -> packaged_task<see below>"]

/-- [futures.task.general]/2: the primary template is not defined; only the
specialization `packaged_task<R(ArgTypes...)>` is defined. -/
def packagedTaskSpecialization : TemplateSpecialization := TemplateSpecialization.primary

/-- [futures.task.members]/9 (Constraints, deduction guide): the shape of
`&F::operator()` from which `packaged_task<R(A...)>` is deduced: a non-static
member function `R(G::*)(A...) cv & noexcept`, a static member function
`R(*)(A...) noexcept`, or (for the first form) a free-function form `R(*)(G, A...)`. -/
inductive CallableShape (R G : Type) where
  /-- `R(G::*)(A...) cv & noexcept`, or `R(*)(G, A...) noexcept`. -/
  | member (cv : String) (isNoexcept : Bool)
  /-- `R(*)(A...) noexcept`, a static member function. -/
  | static (isNoexcept : Bool)
  deriving Repr

/-- [futures.task.members]/9 (Constraints): `&F::operator()` is well-formed and
has one of the shapes above. -/
def deductionConstraint (F : Type) (shape : Option (CallableShape R G)) : Bool :=
  shape.isSome

/-- [futures.task.members]/5 (Mandates): `is_invocable_r_v<R, decay_t<F>&, ArgTypes...>`
is `true`. -/
def taskInvocable (tt : TypeTraits) (R : CppType) (F : CppType) (args : List CppType) : Prop :=
  tt.isInvocableR R (F :: args) = true

/-- [futures.task.members]/4 (Constraints): `remove_cvref_t<F>` is not the
same type as `packaged_task<R(ArgTypes...)>`. -/
def taskCtorConstraint (F : String) : Prop := F ≠ "packaged_task<R(ArgTypes...)>"

theorem taskCtorConstraint_notSelf : ¬ taskCtorConstraint "packaged_task<R(ArgTypes...)>" := by
  simp [taskCtorConstraint]

theorem taskCtorConstraint_of_ne (F : String) (h : F ≠ "packaged_task<R(ArgTypes...)>") :
    taskCtorConstraint F := h

/-! ## Shared state and stored task of a `packaged_task` -/

/-- The shared state of `t`, if live. -/
def PackagedTask.stateSt (sys : FutureSys R) (t : PackagedTask R Args) : Option (SharedState R) :=
  t.state.bind sys.find?

/-- [futures.task.members]/17, /19: the stored task has already been invoked
iff the shared state already holds a result (ready or scheduled at thread exit). -/
def SharedState.taskInvoked (st : SharedState R) : Bool := st.result.hasStored

/-- [futures.task.members]/17: `operator()` and `make_ready_at_thread_exit`
can be called only if `*this` has a shared state whose stored task has not
already been invoked. -/
def taskCanInvoke (sys : FutureSys R) (t : PackagedTask R Args) : Bool :=
  (t.stateSt sys).map (fun st => !st.taskInvoked) |>.getD false

/-- [futures.task.members]/17 (Errors): the error condition reported by the
invocation members: `no_state` if `*this` has no shared state, otherwise
`promise_already_satisfied`. -/
def taskError (impl : FuturesImpl) (sys : FutureSys R) (t : PackagedTask R Args) : Exception :=
  promiseError impl (if t.stateSt sys = none then FutureErrc.no_state
    else FutureErrc.promise_already_satisfied)

theorem taskCanInvoke_true_iff (sys : FutureSys R) (t : PackagedTask R Args) :
    taskCanInvoke sys t = true ↔ ∃ s st, t.state = some s ∧ sys.find? s = some st ∧ st.taskInvoked = false := by
  simp only [taskCanInvoke, PackagedTask.stateSt]
  cases hs : t.state with
  | none => simp
  | some s =>
    simp only [Option.bind_some, Option.map_some, Option.getD_some]
    cases hl : sys.find? s with
    | none =>
      simp only [Option.bind_some, Option.map_none, Option.getD_none]
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨s', st', hs', hl', h⟩
        cases hs'
        rw [hl] at hl'
        exact absurd hl' (by simp)
    | some st =>
      constructor
      · intro h; exact ⟨s, st, rfl, hl, by simpa using h⟩
      · rintro ⟨s', st', hs', hl', h⟩
        cases hs'
        rw [hl] at hl'
        cases hl'
        simpa using h

theorem taskCanInvoke_noState (sys : FutureSys R) (t : PackagedTask R Args) (h : t.state = none) :
    taskCanInvoke sys t = false := by simp [taskCanInvoke, PackagedTask.stateSt, h]

/-- The effect of an invocation member of `packaged_task`: stores the outcome
`o` of the stored task in the shared state of `t`, making it ready (and
unblocking any waiting threads) when `ready` is true, or only scheduling it
([futures.state]/10) otherwise. -/
def PackagedTask.store (ready : Bool) (sys : FutureSys R) (t : PackagedTask R Args) (o : Outcome R) :
    FutureSys R :=
  match t.state with
  | some s => sys.modify s (fun st => if ready then st.storeAndReady o else st.storePending o)
  | none => sys

theorem PackagedTask.store_find? (ready : Bool) (sys : FutureSys R) (t : PackagedTask R Args) (s : StateId)
    (st : SharedState R) (ht : t.state = some s) (hl : sys.find? s = some st) (o : Outcome R) :
    (PackagedTask.store ready sys t o).find? s =
      some (if ready then st.storeAndReady o else st.storePending o) := by
  simp only [PackagedTask.store, ht, FutureSys.modify_find? _ _ _ _ hl]

theorem PackagedTask.store_refCount (ready : Bool) (sys : FutureSys R) (t : PackagedTask R Args) (s : StateId) :
    (PackagedTask.store ready sys t o).refCount s = sys.refCount s := by
  cases ht : t.state with
  | none => simp [PackagedTask.store, ht]
  | some s' => simp only [PackagedTask.store, ht, FutureSys.modify_refCount]

/-- The shared relation of the invocation members ([futures.task.members]/17, /19):
the state `s` of `t` afterwards holds `o`, ready or not, and the reference
counts are unchanged. -/
def TaskStoreEffects (ready : Bool) (sys : FutureSys R) (t : PackagedTask R Args) (o : Outcome R)
    (sys' : FutureSys R) : Prop :=
  ∃ s st, t.state = some s ∧ sys.find? s = some st ∧
    sys'.find? s = some (if ready then st.storeAndReady o else st.storePending o) ∧
    sys'.refCount s = sys.refCount s

theorem TaskStoreEffects_store (ready : Bool) (sys : FutureSys R) (t : PackagedTask R Args) (o : Outcome R)
    (h : taskCanInvoke sys t = true) : TaskStoreEffects ready sys t o (PackagedTask.store ready sys t o) := by
  obtain ⟨s, st, ht, hl, _⟩ := taskCanInvoke_true_iff sys t |>.mp h
  exact ⟨s, st, ht, hl, PackagedTask.store_find? ready sys t s st ht hl o,
    PackagedTask.store_refCount ready sys t s⟩

/-! ## [futures.task.members]/1: default constructor -/

/-- `packaged_task() noexcept;` ([futures.task.members]/1–2): the object has
no shared state and no stored task. -/
def packagedTaskDefaultCtor : MemberSpec Unit Unit (PackagedTask R Args) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun _ _ => ((), (⟨none, none⟩ : PackagedTask R Args)))
    (effects := fun _ _ _ t' => t'.state = none ∧ t'.task = none)
    (h := fun _ _ => ⟨rfl, rfl⟩)
    (hexp := fun _ _ => trivial)

/-! ## [futures.task.members]/3–8: constructors with a stored task -/

/-- The argument of `packaged_task(allocator_arg_t, const Allocator& a, F&& f)`:
the callable, its initialization exception (if any), the allocator, the
identity of the new shared state and whether storage can be allocated. -/
structure TaskCtorInput (R Args : Type) where
  /-- The stored task `decay_t<F>` initialized from `std::forward<F>(f)`. -/
  task : Task R Args
  /-- The exception thrown by the initialization of the stored task, if any. -/
  initException : Option Exception
  /-- The allocator `a`. -/
  allocator : Option Allocator
  /-- The identity given to the new shared state. -/
  state : StateId
  /-- Whether storage for the shared state can be allocated. -/
  canAllocate : Bool
  /-- [futures.task.members]/6 (Mandates): `is_invocable_r_v<R, decay_t<F>&, ArgTypes...>`. -/
  mandatesOk : Bool

/-- The exception thrown by the constructor: the exception thrown by the
initialization of the stored task, or the exception thrown by `A2::allocate`. -/
def taskCtorError (i : TaskCtorInput R Args) : Exception :=
  match i.initException with
  | some ex => ex
  | none => badAllocException

/-- The precondition of the model of the constructor with an allocator: the
mandates hold, the stored task initializes without throwing, storage can be
allocated and the identity for the shared state is fresh. -/
def taskCtorPre (sys : FutureSys R) (i : TaskCtorInput R Args) : Bool :=
  i.mandatesOk && i.initException.isNone && i.canAllocate && (sys.find? i.state).isNone

theorem taskCtorPre_iff (sys : FutureSys R) (i : TaskCtorInput R Args) :
    taskCtorPre sys i = true ↔
      ((i.mandatesOk = true ∧ i.initException = none) ∧ i.canAllocate = true) ∧ sys.find? i.state = none := by
  simp [taskCtorPre, Bool.and_eq_true]

/-- `template<class F, class Allocator> explicit packaged_task(allocator_arg_t, const Allocator& a, F&& f);`
([futures.task.members]/3–8): constructs a `packaged_task` with a stored task
of type `decay_t<F>`, initialized with `std::forward<F>(f)`, and a shared
state allocated with `a2`, in which a copy of `a2` is stored. Throws any
exception thrown by the initialization of the stored task, or by
`A2::allocate`. -/
def packagedTaskCtor : MemberSpec (FutureSys R) (TaskCtorInput R Args) (PackagedTask R Args) :=
  MemberSpec.guarded
    (pre := taskCtorPre)
    (e := fun _ i => taskCtorError i)
    (f := fun sys i => (sys.create i.state (newSharedState R i.allocator) false, ⟨some i.state, some i.task⟩))
    (effects := fun sys i sys' t =>
      t.state = some i.state ∧ t.task = some i.task ∧
        sys' = sys.create i.state (newSharedState R i.allocator) false)
    (mayThrow := fun _ i e => e = taskCtorError i)
    (h := by
      intro sys i hpre
      obtain ⟨⟨⟨hm, hex⟩, ha⟩, hf⟩ := (taskCtorPre_iff sys i).mp hpre
      exact ⟨rfl, rfl, rfl⟩)
    (hth := fun _ i _ => rfl)

/-- [futures.task.members]/7–8: the constructor without an allocator behaves
as the one with `allocator<int>()`. -/
theorem packagedTaskCtor_noAllocator (sys : FutureSys R) (i : TaskCtorInput R Args)
    (h : taskCtorPre sys i = true) :
    MemberSpec.run (packagedTaskCtor (R := R) (Args := Args)) sys i =
      Except.ok ((sys.create i.state (newSharedState R i.allocator) false), ⟨some i.state, some i.task⟩) := by
  simp only [packagedTaskCtor, MemberSpec.guarded, h, ite_true]

/-- [futures.task.members]/6 (Effects): the shared state stores a copy of
`a2` and is not ready. -/
theorem packagedTaskCtor_sharedState (sys : FutureSys R) (i : TaskCtorInput R Args)
    (h : taskCtorPre sys i = true) :
    (sys.create i.state (newSharedState R i.allocator) false).find? i.state = some (newSharedState R i.allocator) ∧
      (newSharedState R i.allocator).allocator = i.allocator ∧ (newSharedState R i.allocator).isReady = false := by
  exact ⟨FutureSys.create_find? _ _ _ _, rfl, by simp [SharedState.isReady, Stored.isReady, newSharedState]⟩

/-! ## [futures.task.members]/11: move constructor -/

/-- `packaged_task(packaged_task&& rhs) noexcept;` ([futures.task.members]/11–12):
transfers ownership of `rhs`'s shared state to `*this`, leaving `rhs` with
no shared state, and moves the stored task from `rhs` to `*this`. -/
def packagedTaskMoveCtor : MemberSpec (FutureSys R × PackagedTask R Args) Unit (PackagedTask R Args) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, rhs) _ => ((sys, (⟨none, none⟩ : PackagedTask R Args)), ⟨rhs.state, rhs.task⟩))
    (effects := fun (sys, rhs) _ (sys', rhs') t =>
      t.state = rhs.state ∧ t.task = rhs.task ∧ rhs'.state = none ∧ rhs'.task = none ∧ sys' = sys)
    (h := fun (sys, rhs) _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (hexp := fun _ _ => trivial)

/-! ## [futures.task.members]/13–14: move assignment -/

/-- Exchanges the shared states and stored tasks of two `packaged_task`
objects. -/
def PackagedTask.swapStates (x y : PackagedTask R Args) : PackagedTask R Args × PackagedTask R Args := (y, x)

/-- Releases (abandons) the shared state of `t`. -/
def PackagedTask.release (impl : FuturesImpl) (sys : FutureSys R) (t : PackagedTask R Args) : FutureSys R :=
  match t.state with
  | some s => FutureSys.abandon impl sys s
  | none => sys

/-- [futures.task.members]/14 (Effects): `*this = rhs` is equivalent to
`packaged_task(std::move(rhs)).swap(*this)`: the temporary takes `rhs`'s state
and task, exchanges them with `*this`, and the temporary is destroyed,
abandoning the old shared state of `*this`. -/
def PackagedTask.moveAssignStep (impl : FuturesImpl) (sys : FutureSys R) (p rhs : PackagedTask R Args) :
    FutureSys R × PackagedTask R Args × PackagedTask R Args :=
  let tmp := ⟨rhs.state, rhs.task⟩
  let (x, tmp') := PackagedTask.swapStates p tmp
  (PackagedTask.release impl sys tmp', x, ⟨none, none⟩)

/-- [futures.task.members]/14 (Effects): the move assignment abandons the old
shared state of `*this` (the temporary's destructor, [futures.state]/7). -/
theorem PackagedTask.moveAssignStep_release (impl : FuturesImpl) (sys : FutureSys R) (p rhs : PackagedTask R Args) :
    (PackagedTask.moveAssignStep impl sys p rhs).1 = PackagedTask.release impl sys p := by
  simp only [PackagedTask.moveAssignStep, PackagedTask.swapStates, PackagedTask.release]

/-! ## [futures.task.members]/15: destructor -/

/-- `~packaged_task();` ([futures.task.members]/15–16): abandons any shared
state ([futures.state]/7). -/
def packagedTaskDtor (impl : FuturesImpl) : MemberSpec (FutureSys R × PackagedTask R Args) Unit Unit :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, t) _ => ((PackagedTask.release impl sys t, t), ()))
    (effects := fun (sys, t) _ (sys', _) _ => sys' = PackagedTask.release impl sys t)
    (h := fun (sys, t) _ => rfl)
    (hexp := fun _ _ => trivial)

/-- [futures.task.members]/15: if the state was not ready, the destructor
stores `broken_promise` and makes the state ready ([futures.state]/7). -/
theorem packagedTaskDtor_abandons (impl : FuturesImpl) (sys : FutureSys R) (t : PackagedTask R Args) (s : StateId)
    (st : SharedState R) (ht : t.state = some s) (hl : sys.find? s = some st) (hr : st.isReady = false) :
    MemberSpec.run (packagedTaskDtor (R := R) (Args := Args) impl) (sys, t) () =
      Except.ok ((FutureSys.abandon impl sys s, t), ()) := by
  simp only [packagedTaskDtor, MemberSpec.total, PackagedTask.release, ht]

/-- [futures.task.members]/17–18: `bool valid() const noexcept;` returns `true`
only if `*this` has a shared state. -/
def packagedTaskValid (t : PackagedTask R Args) : Bool := t.state.isSome

@[simp] theorem packagedTaskValid_iff (t : PackagedTask R Args) : packagedTaskValid t = true ↔ t.state ≠ none := by
  simp only [packagedTaskValid]
  cases hs : t.state with
  | none => simp
  | some s => simp

/-! ## [futures.task.members]/17: `swap` -/

/-- `void swap(packaged_task& other) noexcept;` ([futures.task.members]/21–22):
exchanges the shared states and stored tasks of `*this` and `other`. -/
def packagedTaskSwap : MemberSpec (FutureSys R × PackagedTask R Args × PackagedTask R Args) Unit Unit :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, x, y) _ => ((sys, y, x), ()))
    (effects := fun (sys, x, y) _ sys' _ => sys' = (sys, y, x))
    (h := fun (sys, x, y) _ => rfl)
    (hexp := fun _ _ => trivial)

/-! ## [futures.task.members]/23–28: `get_future` -/

/-- [futures.task.members]/23–28: whether `get_future` has already been called
on a `packaged_task` with the same shared state as `t`. -/
def taskAlreadyRetrieved (sys : FutureSys R) (t : PackagedTask R Args) : Bool :=
  (t.stateSt sys).map (fun st => st.retrieved) |>.getD false

/-- `future<R> get_future();` ([futures.task.members]/23–28): returns a
`future` sharing the shared state of `*this`; calls do not introduce data
races with `operator()` or `make_ready_at_thread_exit`. Throws
`future_error` with `future_already_retrieved` or `no_state`. -/
def packagedTaskGetFuture (impl : FuturesImpl) :
    MemberSpec (FutureSys R × PackagedTask R Args) Unit (Future R) :=
  MemberSpec.guarded
    (pre := fun (sys, t) _ => (t.stateSt sys).map (fun st => !st.retrieved) |>.getD false)
    (e := fun (sys, t) _ =>
      promiseError impl (if t.stateSt sys = none then FutureErrc.no_state
        else FutureErrc.future_already_retrieved))
    (f := fun (sys, t) _ =>
      match t.state with
      | some s => (((sys.acquire s).modify s (fun st => { st with retrieved := true }), t), ⟨some s⟩)
      | none => ((sys, t), ⟨none⟩))
    (effects := fun (sys, t) _ (sys', _) f =>
      ∃ s st, t.state = some s ∧ sys.find? s = some st ∧ f.state = some s ∧
        sys'.find? s = some { st with retrieved := true } ∧ sys'.refCount s = sys.refCount s + 1)
    (mayThrow := fun (sys, t) _ e => e = promiseError impl (if t.stateSt sys = none then FutureErrc.no_state
        else FutureErrc.future_already_retrieved))
    (h := by
      intro (sys, t) _ hp
      cases ht : t.state with
      | none => simp only [ht, PackagedTask.stateSt, Option.bind_none] at hp; exact absurd hp (by simp)
      | some s =>
        simp only [ht, PackagedTask.stateSt, Option.bind_some] at hp
        cases hl : sys.find? s with
        | none => simp only [hl, Option.map_none, Option.getD_none] at hp; exact absurd hp (by simp)
        | some st =>
          simp only [hl, Option.map_some, Option.getD_some] at hp
          simp only [Bool.not_eq_true'] at hp
          simp only [ht]
          refine ⟨s, st, rfl, hl, rfl, ?_, ?_⟩
          · rw [FutureSys.modify_find? _ _ _ _ (FutureSys.acquire_find? _ _ ▸ hl)]
          · rw [FutureSys.modify_refCount, FutureSys.acquire_refCount])
    (hth := by
      intro (sys, t) _ hp
      cases ht : t.state with
      | none => simp [ht, PackagedTask.stateSt]
      | some s =>
        cases hl : sys.find? s with
        | none => simp [ht, PackagedTask.stateSt, hl]
        | some st =>
          simp only [ht, PackagedTask.stateSt, Option.bind_some, hl, Option.getD_some,
            Option.some_ne_none, ite_false])

/-- [futures.task.members]/27 (Returns): after `get_future`, the returned future
shares the shared state of `*this`, whose retrieved flag is set. -/
theorem packagedTaskGetFuture_shares (impl : FuturesImpl) (sys : FutureSys R) (t : PackagedTask R Args) (s : StateId)
    (st : SharedState R) (ht : t.state = some s) (hl : sys.find? s = some st) (hr : st.retrieved = false) :
    MemberSpec.run (packagedTaskGetFuture (R := R) (Args := Args) impl) (sys, t) () =
      Except.ok ((((sys.acquire s).modify s (fun st => { st with retrieved := true })), t), ⟨some s⟩) := by
  simp only [packagedTaskGetFuture, MemberSpec.guarded, ht, PackagedTask.stateSt, Option.bind_some, hl,
    Option.map_some, Option.getD_some, hr, Bool.not_false]
  rw [if_pos trivial]

/-- [futures.task.members]/28 (Errors): a second call throws `future_error`
with `future_already_retrieved`. -/
theorem packagedTaskGetFuture_secondCall (impl : FuturesImpl) (sys : FutureSys R) (t : PackagedTask R Args)
    (s : StateId) (st : SharedState R) (ht : t.state = some s) (hl : sys.find? s = some st) :
    MemberSpec.run (packagedTaskGetFuture (R := R) (Args := Args) impl)
      (((sys.acquire s).modify s (fun st => { st with retrieved := true })), t) () =
      Except.error (promiseError impl FutureErrc.future_already_retrieved) := by
  simp only [packagedTaskGetFuture, MemberSpec.guarded, ht, PackagedTask.stateSt, Option.bind_some]
  rw [FutureSys.modify_find? _ _ _ _ (FutureSys.acquire_find? _ _ ▸ hl)]
  simp only [Option.map_some, Option.some_ne_none, Bool.false_eq_true, ite_false, Bool.not_true,
    Option.getD_some]

/-- [futures.task.members]/28 (Errors): with no shared state, `get_future`
throws `future_error` with `no_state`. -/
theorem packagedTaskGetFuture_noState (impl : FuturesImpl) (sys : FutureSys R) (t : PackagedTask R Args)
    (ht : t.state = none) :
    MemberSpec.run (packagedTaskGetFuture (R := R) (Args := Args) impl) (sys, t) () =
      Except.error (promiseError impl FutureErrc.no_state) := by
  simp [packagedTaskGetFuture, MemberSpec.guarded, ht, PackagedTask.stateSt]

/-! ## [futures.task.members]/17–18: `operator()` and `make_ready_at_thread_exit` -/

/-- [futures.task.members]/29 (`operator()`): the outcome of invoking the
stored task `f` with the values in `args...`, as if by `INVOKE<R>(f, t1, ..., tN)`. -/
def taskOutcome (f : Task R Args) (a : Args) : Outcome R := f a

/-- `void operator()(ArgTypes... args);` ([futures.task.members]/29–31): invokes
the stored task with the values in `args...` as if by `INVOKE<R>(f, t1, ..., tN)`;
if the task returns normally the return value is stored as the asynchronous
result in the shared state of `*this`, otherwise the exception thrown by the
task is stored; the shared state is made ready and any threads waiting for it
are unblocked. Throws `future_error` with `promise_already_satisfied` or
`no_state`. -/
def packagedTaskInvoke (impl : FuturesImpl) :
    MemberSpec (FutureSys R × PackagedTask R Args) (Args × ThreadId) Unit :=
  MemberSpec.guarded
    (pre := fun (sys, t) _ => taskCanInvoke sys t)
    (e := fun (sys, t) _ => taskError impl sys t)
    (f := fun (sys, t) (a, _) =>
      match t.task with
      | some f => ((PackagedTask.store true sys t (taskOutcome f a), t), ())
      | none => ((sys, t), ()))
    (effects := fun (sys, t) (a, _) (sys', _) _ =>
      match t.task with
      | some f => TaskStoreEffects true sys t (taskOutcome f a) sys'
      | none => sys' = sys)
    (mayThrow := fun (sys, t) _ e => e = taskError impl sys t)
    (h := by
      intro (sys, t) x hpre
      obtain ⟨s, st, ht, hl, hr⟩ := taskCanInvoke_true_iff sys t |>.mp hpre
      cases ht' : t.task with
      | some f =>
        simp only [ht']
        refine ⟨s, st, ht, hl, ?_, ?_⟩
        · simp only [PackagedTask.store, ht, FutureSys.modify_find? _ _ _ _ hl]
        · exact PackagedTask.store_refCount true sys t s
      | none => simp only [ht'])
    (hth := by
      intro (sys, t) x _
      rfl)

/-- [futures.task.members]/30 (Effects): after `operator()` the shared state
of `*this` holds the outcome of the stored task and is ready; any waiting
threads have been unblocked. -/
theorem packagedTaskInvoke_ready (impl : FuturesImpl) (sys : FutureSys R) (t : PackagedTask R Args) (a : Args)
    (th : ThreadId) (s : StateId) (st : SharedState R) (ht : t.state = some s) (hl : sys.find? s = some st)
    (hr : st.taskInvoked = false) (hf : t.task = some f) :
    MemberSpec.run (packagedTaskInvoke (R := R) (Args := Args) impl) (sys, t) (a, th) =
      Except.ok ((sys.modify s (fun st => st.storeAndReady (f a)), t), ()) ∧
      (sys.modify s (fun st => st.storeAndReady (f a))).find? s = some (st.storeAndReady (f a)) ∧
      ((sys.modify s (fun st => st.storeAndReady (f a))).find? s).map SharedState.isReady = some true ∧
      ((sys.modify s (fun st => st.storeAndReady (f a))).find? s).map (fun st => st.waiters) = some [] := by
  have hpre : taskCanInvoke sys t = true := (taskCanInvoke_true_iff sys t).mpr ⟨s, st, ht, hl, hr⟩
  refine ⟨by
    simp only [packagedTaskInvoke, MemberSpec.guarded, hpre, ite_true, hf, taskOutcome, PackagedTask.store, ht], ?_, ?_, ?_⟩
  · simp only [FutureSys.modify_find? _ _ _ _ hl]
  · simp only [FutureSys.modify_find? _ _ _ _ hl, SharedState.storeAndReady, SharedState.makeReady,
    SharedState.markReady, SharedState.unblock, SharedState.isReady, Stored.isReady, Stored.ofOutcome]
    cases f a <;> rfl
  · simp only [FutureSys.modify_find? _ _ _ _ hl]
    rfl

/-- [futures.task.members]/31 (Errors): once the stored task has been invoked,
a second invocation throws `future_error` with `promise_already_satisfied`. -/
theorem packagedTaskInvoke_alreadyInvoked (impl : FuturesImpl) (sys : FutureSys R) (t : PackagedTask R Args)
    (s : StateId) (st : SharedState R) (ht : t.state = some s) (hl : sys.find? s = some st)
    (hi : st.taskInvoked = true) (a : Args) (th : ThreadId) :
    MemberSpec.run (packagedTaskInvoke (R := R) (Args := Args) impl) (sys, t) (a, th) =
      Except.error (promiseError impl FutureErrc.promise_already_satisfied) := by
  simp only [packagedTaskInvoke, MemberSpec.guarded, taskCanInvoke, PackagedTask.stateSt, ht,
    Option.bind_some, hl, Option.map_some, hi, Bool.not_true, Option.getD_some, Bool.false_eq_true, ite_false,
    taskError, PackagedTask.stateSt, ht, Option.bind_some, hl, Option.some_ne_none, ite_false]

/-- [futures.task.members]/31 (Errors): with no shared state, `operator()`
throws `future_error` with `no_state`. -/
theorem packagedTaskInvoke_noState (impl : FuturesImpl) (sys : FutureSys R) (t : PackagedTask R Args)
    (ht : t.state = none) (a : Args) (th : ThreadId) :
    MemberSpec.run (packagedTaskInvoke (R := R) (Args := Args) impl) (sys, t) (a, th) =
      Except.error (promiseError impl FutureErrc.no_state) := by
  simp only [packagedTaskInvoke, MemberSpec.guarded, taskCanInvoke_noState _ _ ht, taskError,
    PackagedTask.stateSt, ht, Option.bind_none]
  rfl

/-- `void make_ready_at_thread_exit(ArgTypes... args);` ([futures.task.members]/32–35):
invokes the stored task as `operator()` does, but stores the outcome without
making the shared state ready; the shared state is scheduled to be made ready
when the current thread exits, after all objects with thread storage duration
associated with the current thread have been destroyed. Throws
`future_error` with `promise_already_satisfied` or `no_state`. -/
def packagedTaskMakeReadyAtThreadExit (impl : FuturesImpl) :
    MemberSpec (FutureSys R × PackagedTask R Args) (Args × ThreadId) Unit :=
  MemberSpec.guarded
    (pre := fun (sys, t) _ => taskCanInvoke sys t)
    (e := fun (sys, t) _ => taskError impl sys t)
    (f := fun (sys, t) (a, _) =>
      match t.task with
      | some f => ((PackagedTask.store false sys t (taskOutcome f a), t), ())
      | none => ((sys, t), ()))
    (effects := fun (sys, t) (a, _) (sys', _) _ =>
      match t.task with
      | some f => TaskStoreEffects false sys t (taskOutcome f a) sys' ∧
        ∀ s st', t.state = some s → sys'.find? s = some st' → st'.ScheduledAtThreadExit
      | none => sys' = sys)
    (mayThrow := fun (sys, t) _ e => e = taskError impl sys t)
    (h := by
      intro (sys, t) x hpre
      obtain ⟨s, st, ht, hl, hr⟩ := taskCanInvoke_true_iff sys t |>.mp hpre
      cases ht' : t.task with
      | some f =>
        simp only [ht']
        refine ⟨⟨s, st, ht, hl, ?_, ?_⟩, ?_⟩
        · simp only [PackagedTask.store, ht, FutureSys.modify_find? _ _ _ _ hl]
        · exact PackagedTask.store_refCount false sys t s
        · intro s' st' hs' hfind
          rw [ht] at hs'
          cases hs'
          simp only [PackagedTask.store, ht, FutureSys.modify_find? _ _ _ _ hl, Option.some.injEq] at hfind
          subst hfind
          simp only [taskOutcome]
          cases f x.fst <;>
            exact ⟨rfl, by simp [SharedState.isReady, Stored.isReady, SharedState.storePending,
              Stored.ofOutcomePending]⟩
      | none => simp only [ht'])
    (hth := by
      intro (sys, t) x _
      rfl)

/-- [futures.task.members]/33 (Effects): after `make_ready_at_thread_exit` the
shared state holds the outcome and is not ready: its readiness is scheduled
at thread exit ([futures.state]/10). -/
theorem packagedTaskMakeReadyAtThreadExit_scheduled (impl : FuturesImpl) (sys : FutureSys R)
    (t : PackagedTask R Args) (a : Args) (th : ThreadId) (s : StateId) (st : SharedState R)
    (ht : t.state = some s) (hl : sys.find? s = some st) (hr : st.taskInvoked = false) (hf : t.task = some f) :
    MemberSpec.run (packagedTaskMakeReadyAtThreadExit (R := R) (Args := Args) impl) (sys, t) (a, th) =
      Except.ok ((sys.modify s (fun st => st.storePending (f a)), t), ()) ∧
      ((sys.modify s (fun st => st.storePending (f a))).find? s = some (st.storePending (f a)) ∧
        ((sys.modify s (fun st => st.storePending (f a))).find? s).map SharedState.isReady = some false) := by
  have hpre : taskCanInvoke sys t = true := (taskCanInvoke_true_iff sys t).mpr ⟨s, st, ht, hl, hr⟩
  refine ⟨by
    simp only [packagedTaskMakeReadyAtThreadExit, MemberSpec.guarded, hpre, ite_true, hf, taskOutcome,
      PackagedTask.store, ht, Bool.false_eq_true, ite_false], ?_⟩
  simp only [FutureSys.modify_find? _ _ _ _ hl, SharedState.isReady, Stored.isReady]
  cases f a <;>
    simp [SharedState.isReady, Stored.isReady, SharedState.storePending, Stored.ofOutcomePending]

/-! ## [futures.task.members]/32–35: `reset` -/

/-- The argument of `reset()`: the allocator stored in the shared state (if
any) and the identity of the new shared state. -/
structure TaskResetInput (R Args : Type) where
  /-- The allocator stored in the shared state of `*this`. -/
  allocator : Option Allocator
  /-- The identity given to the new shared state. -/
  state : StateId
  /-- Whether storage for the new shared state can be allocated. -/
  canAllocate : Bool
  /-- The exception thrown by the `packaged_task` constructor, if any. -/
  ctorException : Option Exception

/-- `void reset();` ([futures.task.members]/32–35): if `*this` has no shared
state, throws `future_error(future_errc::no_state)`; otherwise equivalent to
`*this = packaged_task(allocator_arg, a, std::move(f))`, where `f` is the
stored task and `a` the allocator stored in the shared state: the old
state is abandoned and a new shared state is created for the stored task. -/
def packagedTaskReset (impl : FuturesImpl) :
    MemberSpec (FutureSys R × PackagedTask R Args) (TaskResetInput R Args) (PackagedTask R Args) :=
  MemberSpec.guarded
    (pre := fun (_, t) _ => packagedTaskValid t)
    (e := fun _ _ => promiseError impl FutureErrc.no_state)
    (f := fun (sys, t) i =>
      match t.state with
      | some s =>
        (((FutureSys.abandon impl sys s).create i.state (newSharedState R i.allocator) false, ⟨some i.state, t.task⟩),
          ⟨some i.state, t.task⟩)
      | none => ((sys, t), t))
    (effects := fun (sys, t) i (sys', t') r =>
      r = t' ∧ t'.task = t.task ∧ ∃ s, t.state = some s ∧
        sys' = (FutureSys.abandon impl sys s).create i.state (newSharedState R i.allocator) false ∧
        t'.state = some i.state)
    (mayThrow := fun _ _ e => e = promiseError impl FutureErrc.no_state)
    (h := by
      intro (sys, t) i hpre
      dsimp only at hpre
      cases hs : t.state with
      | none => rw [packagedTaskValid, hs] at hpre; exact absurd hpre (by simp)
      | some s => simp only [hs] at hpre ⊢; exact ⟨trivial, ⟨trivial, ⟨s, rfl, rfl, trivial⟩⟩⟩)
    (hth := fun _ _ _ => rfl)

/-- [futures.task.members]/34 (Note): `reset()` constructs a new shared
state for `*this` and abandons the old one. -/
theorem packagedTaskReset_newState (impl : FuturesImpl) (sys : FutureSys R) (t : PackagedTask R Args)
    (i : TaskResetInput R Args) (s : StateId) (hs : t.state = some s) :
    MemberSpec.run (packagedTaskReset (R := R) (Args := Args) impl) (sys, t) i =
      Except.ok (((FutureSys.abandon impl sys s).create i.state (newSharedState R i.allocator) false,
        ⟨some i.state, t.task⟩), ⟨some i.state, t.task⟩) := by
  simp only [packagedTaskReset, MemberSpec.guarded, packagedTaskValid, hs, Option.isSome_some, ite_true]

/-- [futures.task.members]/33 (Throws): `reset()` on an object with no shared
state throws `future_error` with `no_state`. -/
theorem packagedTaskReset_noState (impl : FuturesImpl) (sys : FutureSys R) (t : PackagedTask R Args)
    (i : TaskResetInput R Args) (hs : t.state = none) :
    MemberSpec.run (packagedTaskReset (R := R) (Args := Args) impl) (sys, t) i =
      Except.error (promiseError impl FutureErrc.no_state) := by
  simp [packagedTaskReset, MemberSpec.guarded, packagedTaskValid, hs]

/-! ## [futures.task.nonmembers]/1: `swap` -/

/-- `template<class R, class... ArgTypes> void swap(packaged_task<R(ArgTypes...)>& x, packaged_task<R(ArgTypes...)>& y) noexcept;`
([futures.task.nonmembers]/1–2): as if by `x.swap(y)`. -/
def packagedTaskSwapFree : MemberSpec (FutureSys R × PackagedTask R Args × PackagedTask R Args) Unit Unit :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun (sys, x, y) _ => ((sys, y, x), ()))
    (effects := fun (sys, x, y) _ sys' _ => sys' = (sys, y, x))
    (h := fun (sys, x, y) _ => rfl)
    (hexp := fun _ _ => trivial)

/-- [futures.task.nonmembers]/2: the free `swap` behaves as `x.swap(y)`. -/
theorem packagedTaskSwapFree_eq_member (sys : FutureSys R) (x y : PackagedTask R Args) :
    MemberSpec.run (packagedTaskSwapFree (R := R) (Args := Args)) (sys, x, y) () =
      MemberSpec.run (packagedTaskSwap (R := R) (Args := Args)) (sys, x, y) () := rfl

/-! ## Deleted copy members ([futures.task.general]/2) -/

/-- Whether an access is a call to `get_future` ([futures.task.members]/23). -/
def Access.getFuture (a : Access) : Bool := a.kind == AccessKind.read

/-- Whether an access is a call to `operator()` or `make_ready_at_thread_exit`
([futures.task.members]/29, /32). -/
def Access.invokes (a : Access) : Bool := a.kind == AccessKind.modify

/-- [futures.task.members]/25 (Synchronization): a call to `get_future` on
`t` does not introduce a data race with a call to `operator()` or
`make_ready_at_thread_exit` on `t`: for no pair of such accesses in a trace is
`DataRace` predicate relevant. -/
def getFutureNoDataRace (seq : Event → Event → Prop) (tr : Trace) (t : PackagedTask R Args) : Prop :=
  ∀ (g i : Access), g.state = i.state → g.object = i.object →
    Access.getFuture g = true → Access.invokes i = true → ¬ DataRace seq tr g i

/-- [futures.task.members]/13: `packagedTask& operator=(packagedTask&& rhs) noexcept;`
is equivalent to `packaged_task(std::move(rhs)).swap(*this)` and returns
`*this`. -/
def packagedTaskMoveAssign (impl : FuturesImpl) :
    MemberSpec ((FutureSys R × PackagedTask R Args) × PackagedTask R Args) Unit (PackagedTask R Args) :=
  MemberSpec.total
    (expects := fun _ _ => True)
    (f := fun ((sys, p), rhs) _ =>
      let r := PackagedTask.moveAssignStep impl sys p rhs
      (((r.1, r.2.1), (⟨none, none⟩ : PackagedTask R Args)), r.2.1))
    (effects := fun ((sys, p), rhs) _ ((sys', p'), rhs') r =>
      p'.state = rhs.state ∧ p'.task = rhs.task ∧ rhs'.state = none ∧ rhs'.task = none ∧ r = p' ∧
        sys' = PackagedTask.release impl sys p)
    (h := by
      intro ((sys, p), rhs) _
      exact ⟨rfl, rfl, rfl, rfl, rfl, PackagedTask.moveAssignStep_release impl sys p rhs⟩)
    (hexp := fun _ _ => trivial)

/-- [futures.task.members]/14 (Returns): the move assignment returns `*this`,
which now refers to the shared state and stored task formerly of `rhs`. -/
theorem packagedTaskMoveAssign_returns (impl : FuturesImpl) (sys : FutureSys R) (p rhs : PackagedTask R Args) :
    ∃ p' sys', MemberSpec.run (packagedTaskMoveAssign (R := R) (Args := Args) impl) ((sys, p), rhs) () =
      Except.ok (((sys', p'), ⟨none, none⟩), p') ∧ p'.state = rhs.state ∧ p'.task = rhs.task :=
  ⟨_, _, rfl, rfl, rfl⟩

end CppStd.Threads.Part07
